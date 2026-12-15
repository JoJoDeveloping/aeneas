/-
  High-Level `ExternFunCharon` / `dropGlueFnSpec` / `shallowBoxDropFnSpec` Bridges for `Box<T, Global>`
  (`Aeneas.Stdlib.BoxOpsWP`).

  Wave-4B module (`M67`) connecting `BoxOpsWPCore` (`M67a`) directly to `OwnStateSpecs` (`M47`):
  - **Section 1**: Shallow `<Box<T, Global> as Drop>::drop(&mut self)` (`shallowBoxDropCoreSpec` →
      `shallowBoxDropFnSpec`) and ready-to-register `CrateShallowBoxDropEntry` soundness.
  - **Section 2**: Full `<Box<T, Global> as Destruct>::drop_glue` (`boxDropGlueCoreSpec` → `dropGlueFnSpec`),
      covering both `[HiPureDrop H_T]` leaf types and recursive inner `CrateDropGlueEntry`s via
      `□ ▷ CrateFnSpecsCharon`.
  - **Section 3**: `Box<T, Global>::new(x) -> Box<T, Global>` (`boxNewPolyITreeModel`, `box_new_itree`
      with `R4-P1-3` ZST/layout abort guard, `boxNewCoreSpec` → `aeneasPolyFnSpec`, and
      `mkBoxNewExternFunCharon`).
  - **Section 4**: `<Box<T, Global> as Deref>::deref` and `<Box<T, Global> as DerefMut>::deref_mut`
      (`boxDerefShrLFnSpec`, `boxDerefMutLFnSpec`, `boxDerefShrPolyITreeModel`,
      `boxDerefMutPolyITreeModel`, `aeneasPolyFnSpec` bridges, and `mkBoxDerefExternFunCharon` /
      `mkBoxDerefMutExternFunCharon`).
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens, strictly projection-only on
      `ValidHiInst`).
-/
import Proofs.Aeneas.Stdlib.BoxOpsWPCore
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

/-! ## Local `ParamTuple` / `ReturnAndBackTuple` & Heap Extraction Helpers -/

section BoxLocalHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem box_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x
  unfold PolyTyCtx.carrier
  rw [hadt]

private theorem box_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple
  rw [hinf]
  dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (box_carrier_adtMap_eq hvalid hadt)

private theorem box_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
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
  have hc := congrFun (box_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢
  rw [hadt]

private theorem sized_layout_of_isSized {prog : Program} {rty : ResolvedTy}
    (hwf : LLBC.Poly.ResolvedTyWf T prog rty) (hsized : rty.pointee.layout.isSized = true) :
    ∃ sz al, rty.pointee.layout = .Sized sz al ∧ rty.ty.layout? T = some (.Sized sz al) := by
  cases hl : rty.pointee.layout with
  | Sized sz al => exact ⟨sz, al, rfl, hl ▸ hwf.layout_eq⟩
  | _ => simp [hl, LayoutStrategy.isSized] at hsized

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem evalHiCarrier_box_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (inner : SymTy) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.box inner) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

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

/-- Extract `PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b`. -/
theorem placeInboundsFor_boxHiTyRelWithSem
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (p_b : MrPlace) :
    PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b =
      iprop(⌜SizedPlaceAddrBounds T p_b (Target.ptrSize T) (Target.ptrAlign T)⌝ ∗
        live_place_inbounds T p_b (Target.ptrSize T)) := by
  obtain ⟨innerPi, hty, hlay_pi⟩ := br.box_ty_eq
  obtain ⟨sz, al, hpl, _⟩ := sized_layout_of_isSized H_T.semInterp.tyWf br.innerSized
  have hmk : innerPi.layout.metaKind = .None := by
    rw [hlay_pi, hpl]; rfl
  have hlay_bx : (boxHiTyRelWithSem H_T boxSem br).semInterp.resolvedTy.ty.layout? T =
      some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    dsimp only [boxHiTyRelWithSem]
    rw [hty]
    exact box_ptr_layout?_none (.Box innerPi) hmk
  exact PlaceInboundsFor_sized hlay_bx

theorem placeInboundsFor_boxHiTyRelWithSem_live
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (p_b : MrPlace) :
    PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b ⊢@{IProp GF}
      live_place_inbounds T p_b (Target.ptrSize T) := by
  rw [placeInboundsFor_boxHiTyRelWithSem]; iintro ⟨_, #H⟩; iexact H

omit [LLBCBaseGS GF] in
private theorem extract_ptr_meta_nz_of_frame_args
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (argLoc : LocalName)
    (arg_ptr : ThinPointer (BasicProvenance Unit)) (p_b : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_b.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p_b.ptr.metadata = none ∧ p_b.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_b.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts
  simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩
  iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p_b.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  icases (ptr_addr_ne_zero_of_val_valid_ref pc.env rk pi p_b.ptr) $$ Hv with %hnz
  have h_meta_only :
      val_valid T pc.env (.Ptr p_b.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p_b.ptr.metadata = none⌝ := by
    unfold val_valid ptr_valid
    dsimp only [PtrType.metaKind]
    rw [hmk]
    iintro ⟨_, %hnone, _⟩
    rcases hme : p_b.ptr.metadata with _ | _
    · ipureintro; rfl
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_only $$ Hv with %hmeta_b
  let hm : p_b.ptr.metadata = none ∧ p_b.ptr.thin_pointer.addr ≠ 0 := ⟨hmeta_b, hnz⟩
  isplitr
  · ipureintro; exact hm
  · isplitl [Htok Hpts']
    · iunfold live_frame_arg_pts
      iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      iframe Htok Hpts'
    · iexact Hnil

private theorem unpackRightProd_singleton {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a : rightProdType (xs.map ctx.carrier)) :
    unpackRightProd ctx xs a = [⟨τ₀, cast (by rw [h_in]; rfl) a⟩] := by
  subst h_in; rfl

private theorem popCallValListBindsVal_singleton_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a₀ : ctx.carrier τ₀) (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt false xs [⟨τ₀, a₀⟩] cur₀ =
      popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ cur₀ := by
  subst h_in
  rw [popCallValListBindsVal_cons]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ cur₀; simp

private theorem popCallValBindsVal_congr_ty {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool)
    {τ₁ τ₂ : SymTy} (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂)
    (ha : HEq a₁ a₂) (cur : CallBindCursor T GF Eff pc) :
    popCallValBindsVal ctx opaqueSpec γt underMut τ₁ a₁ cur =
      popCallValBindsVal ctx opaqueSpec γt underMut τ₂ a₂ cur := by
  subst hτ; cases ha; rfl

private theorem ownCallValListCore_singleton_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀])
    (a₀ : ctx.carrier τ₀) (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false xs [⟨τ₀, a₀⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false [τ₀] [⟨τ₀, a₀⟩] args cur₀ := by
  subst h_in; rfl

private theorem ownCallValCore_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

private theorem ownCallValCore_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared))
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
            ⌜mv = .Ptr b.place.ptr ∧
              ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
              b.place.aligned = true ∧
              b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
              b.innerTy.hasBorrows = false ∧
              bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
            (b.loan ↦addr b.place) ∗
            b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
            PlaceInboundsFor b.H_in b.place) := by
  have h_sh : (SymTy.ref ρ inner .Shared).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
  rw [ownCallValCore.eq_def]; simp [h_sh, hnb]
  cases popCallShrBind cur ρ; rfl

private theorem ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (b : ShrPlaceBind T GF Eff pc)
    (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ hH : b.H_in = H_in,
        ⌜mv = .Ptr b.place.ptr ∧
          ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧
          b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗
        b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
        PlaceInboundsFor b.H_in b.place) := by
  rw [ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]
  dsimp only
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

private theorem ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(⌜False⌝) := by
  rw [ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]

private theorem ownCallValCore_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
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

private theorem ownCallValCore_ref_mut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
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
  rw [ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]
  dsimp only
  split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

private theorem ownCallValCore_ref_mut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur cur₁ : CallBindCursor T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(⌜False⌝) := by
  rw [ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]

private theorem ownBorrowFreeArg_elim {krate : Crate} {fd : FunDecl}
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

private theorem ownCallArgs_singleton_args {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀]) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv : MrValue) (ty_mr : _root_.MiniRust.Ty),
        ⌜args = [(mv, ty_mr)]⌝ ∗
        (let a₀ : ctx.carrier τ₀ := cast (by rw [h_in]; rfl) binds.a_args
         let (ok, cur_rem) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
         iprop(⌜ok = true ∧ ∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
             cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
             cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []⌝ ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ a₀ mv ty_mr binds.toCursor)) := by
  unfold OwnCallArgs
  dsimp only
  rw [unpackRightProd_singleton ctx h_in binds.a_args,
      popCallValListBindsVal_singleton_eq ctx opaqueSpec γt h_in _ binds.toCursor,
      ownCallValListCore_singleton_eq env ctx bridge opaqueSpec γt τ₀ h_in]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rw [h_in]; rfl) binds.a_args) binds.toCursor with
  | mk ok cur_rem =>
    dsimp only
    iintro ⟨%hrem, Hcore⟩
    cases args with
    | nil =>
      irevert Hcore
      rw [ownCallValListCore.eq_def]
      dsimp only
      iintro %hf; exact False.elim hf
    | cons p₀ rest =>
      cases rest with
      | cons _ _ =>
        rcases p₀ with ⟨mv, ty_mr⟩
        irevert Hcore
        rw [ownCallValListCore.eq_def]
        dsimp only
        split
        · rw [ownCallValListCore.eq_def]
          dsimp only
          iintro ⟨_, %hf⟩; exact False.elim hf
        · iintro %hf; exact False.elim hf
      | nil =>
        rcases p₀ with ⟨mv, ty_mr⟩
        irevert Hcore
        rw [ownCallValListCore.eq_def]
        dsimp only
        split
        · rename_i heq_τ
          rw [ownCallValListCore.eq_def]
          dsimp only
          rw [cast_eq]
          iintro ⟨Hc, _⟩
          iexists mv, ty_mr
          isplitr; · ipureintro; rfl
          isplitr; · ipureintro; exact hrem
          iexact Hc
        · iintro %hf; exact False.elim hf

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cast_fun_pure_app {A B C D : Type} (hAB : A = B) (hCD : C = D)
    (hfn : (A → _root_.ITree.ITree (termE ⊕ₑ Eff) C) = (B → _root_.ITree.ITree (termE ⊕ₑ Eff) D))
    (f : A → _root_.ITree.ITree (termE ⊕ₑ Eff) C) (b : B) :
    cast hfn f b = cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hCD) (f (cast hAB.symm b)) := by
  cases hAB; cases hCD; rfl

private theorem ownCallRetAndBacks_false_iff {krate : Crate} {fd : FunDecl}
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
  unfold OwnCallRetAndBacks
  split
  · rename_i ht; rw [hnoMut] at ht; contradiction
  · rfl

private theorem ownCallRetAndBacks_true_iff {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hmut : info.sig.hasNonStaticMutSignature = true)
    (res :
      if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output)
    (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt res rv =
      let pair : ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap :=
        cast (by rw [hmut]; rfl) res
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt pair.1 rv ∗
        BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt pair.2 ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks
  split
  · rfl
  · rename_i hf; rw [hmut] at hf; contradiction

private theorem shrHiPlace_congr_H {H₁ H₂ : HiTyRel T GF Eff pc} (hH : H₁ = H₂)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H₁.HiTy) (w : H₁.ShrWit) (u : LLBCVal) :
    H₁.shrHiPlace γt q p a w u = H₂.shrHiPlace γt q p (hH ▸ a) (hH ▸ w) u := by
  subst hH; rfl

private theorem pair_cast_heq {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (a : A) (b : B) : HEq (a, b) (cast hA a, cast hB b) := by
  subst hA; subst hB; rfl

private theorem ownCallRet_ref_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (b_ret : MutPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (h_out : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut)
    (h_b_in : b_ret.innerTy = .typeVar 0) (h_b_H : b_ret.H_in = H_T)
    (v_in : LLBCVal) (a_hi : H_T.HiTy)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel (.typeVar 0) H_T hres_T
        (cast (by rw [h_out]; exact ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_ret) a_hi) :
    (b_ret.loan ↦addr b_ret.place) ∗
      H_T.ownHiPlace γt b_ret.place a_hi v_in ∗
      PlaceInboundsFor H_T b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { mutBinds := fun r => if r == .free 0 then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet
  iintro ⟨#Haddr, Hown, #Hinb⟩
  iexists (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hpop_ret : popCallMutBind false retCur (.free 0) = (some b_ret, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind retCur
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r
    split <;> simp_all
  have h_pop_eq :
      popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
        (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [popCallValBindsVal_congr_ty ctx opaqueSpec γt false h_out a_ret (cast (by rw [h_out]) a_ret)
          (cast_heq _ _).symm retCur,
        popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_tv, hpop_ret]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he
    subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false (.free 0)
        (.typeVar 0) _ rv _ retCur hne0 hb_tv, hpop_ret]
  dsimp only
  split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'
    have hH_eq : H' = H_T := by rw [hres_T] at h'; cases h'; rfl
    subst hH_eq
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists v_in, a_hi
    isplitr
    · ipureintro
      refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hb_tv, h_b_H, ?_⟩
      simpa using hp.2.2
    · isplitr; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      iexact Hinb

private theorem boxHiTyRel_hiOwnVal_ent (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (a : H_T.HiTy) (mv : MrValue) :
    (boxHiTyRelWithSem H_T (boxSemTyInterp pc H_T.semInterp hsized)
        (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)).hiOwnVal γt a mv ⊢@{IProp GF}
      (boxHiTyRel H_T hsized).hiOwnVal γt a mv := .rfl

private theorem boxHiTyRel_shrHiPlace_ent (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H_T.HiTy) (w : H_T.ShrWit) (u : LLBCVal) :
    (boxHiTyRel H_T hsized).shrHiPlace γt q p a w u ⊢@{IProp GF}
      (boxHiTyRelWithSem H_T (boxSemTyInterp pc H_T.semInterp hsized)
        (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)).shrHiPlace γt q p a w u := .rfl

private theorem boxHiTyRel_placeInbounds_ent (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) (p : MrPlace) :
    PlaceInboundsFor (boxHiTyRel H_T hsized) p ⊢@{IProp GF}
      PlaceInboundsFor (boxHiTyRelWithSem H_T (boxSemTyInterp pc H_T.semInterp hsized)
        (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)) p := .rfl

private theorem boxHiTyRel_ownHiPlace_ent (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (a : H_T.HiTy) (v : LLBCVal) :
    (boxHiTyRelWithSem H_T (boxSemTyInterp pc H_T.semInterp hsized)
        (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)).ownHiPlace γt p a v ⊢@{IProp GF}
      (boxHiTyRel H_T hsized).ownHiPlace γt p a v := .rfl

private theorem boxHiTyRelWithSem_shrHiPlace_ent (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : H_T.HiTy) (w : H_T.ShrWit) (u : LLBCVal) :
    (boxHiTyRelWithSem H_T (boxSemTyInterp pc H_T.semInterp hsized)
        (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)).shrHiPlace γt q p a w u ⊢@{IProp GF}
      (boxHiTyRel H_T hsized).shrHiPlace γt q p a w u := .rfl

private theorem ownCallRet_box_typeVar0_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_bx : env.resolve? (.box (.typeVar 0)) = some (boxHiTyRel H_T hsized))
    (h_out : info.sig.output = .box (.typeVar 0))
    (a_hi : H_T.HiTy)
    (hrel : bridge.rel (.box (.typeVar 0)) (boxHiTyRel H_T hsized) hres_bx
      (cast (by rw [h_out]) a_ret) a_hi) :
    (boxHiTyRel H_T hsized).hiOwnVal γt a_hi rv ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec {} γt a_ret rv := by
  unfold OwnCallRet
  iintro Hbx
  iexists (boxHiTyRel H_T hsized).semInterp.resolvedTy.ty
  have hbx_nb : (SymTy.box (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have h_pop_eq :
      popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret ({} : CallBindCursor T GF Eff pc) = (true, {}) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false info.sig.output a_ret {} (by rw [h_out]; exact hbx_nb)
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (boxHiTyRel H_T hsized).semInterp.resolvedTy.ty {} =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (boxHiTyRel H_T hsized).semInterp.resolvedTy.ty {} := by
    intro τ₁ τ₂ hτ a₁ a₂ he
    subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false (.box (.typeVar 0)) _ rv _ {} hbx_nb]
  dsimp only
  isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold OwnBorrowFreeArg
  split
  · rename_i hnone; rw [hres_bx] at hnone; cases hnone
  · rename_i H' h'
    have hH_eq : H' = boxHiTyRel H_T hsized := by rw [hres_bx] at h'; cases h'; rfl
    subst hH_eq
    iexists a_hi
    isplitr; · ipureintro; exact ⟨rfl, hrel⟩
    iexact Hbx

private theorem ownCallRet_ref_shr_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (ρ : RegionVar) (b_ret : ShrPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (h_out : info.sig.output = .ref ρ (.typeVar 0) .Shared)
    (h_b_in : b_ret.innerTy = .typeVar 0) (h_b_H : b_ret.H_in = H_T)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel (.typeVar 0) H_T hres_T
        (cast (ctx.carrier_ref ρ (.typeVar 0) .Shared) (cast (by rw [h_out]) a_ret))
        (h_b_H ▸ b_ret.a_hi)) :
    (b_ret.loan ↦addr b_ret.place) ∗
      b_ret.H_in.shrHiPlace γt b_ret.q b_ret.place b_ret.a_hi b_ret.w b_ret.u ∗
      PlaceInboundsFor b_ret.H_in b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec
        { shrBinds := fun r => if r == ρ then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { shrBinds := fun r => if r == ρ then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet
  iintro ⟨#Haddr, Hshr, #Hinb⟩
  iexists (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee))
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_ret : popCallShrBind retCur ρ = (some b_ret, { shrBinds := fun _ => [] }) := by
    unfold popCallShrBind retCur
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 2; funext r
    split <;> simp_all
  have h_pop_eq :
      popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
        (true, ({ shrBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [popCallValBindsVal_congr_ty ctx opaqueSpec γt false h_out a_ret (cast (by rw [h_out]) a_ret)
          (cast_heq _ _).symm retCur,
        popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_tv, hpop_ret]; rfl
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
        HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv
            (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv
            (.Ptr (.Ref .Immutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he
    subst hτ; cases he; rfl
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ (.typeVar 0) _ rv _ retCur hb_tv,
      hpop_ret]
  dsimp only
  split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'
    have hH_eq : H' = H_T := by rw [hres_T] at h'; cases h'; rfl
    subst hH_eq
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists h_b_H
    isplitr
    · ipureintro; exact ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], by rw [h_b_in]; exact hb_tv, hp.2.2⟩
    · isplitr; · iexact Haddr
      isplitl [Hshr]; · iexact Hshr
      iexact Hinb

private theorem ownMutBindPlace_typeVar0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b_ret : MutPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (h_in : b_ret.innerTy = .typeVar 0) (a_t : ctx.carrier (.typeVar 0))
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    OwnMutBindPlace env ctx bridge γt b_ret (.typeVar 0) a_t shrPool mutNestedTicket opaqueSpec =
      iprop(∃ (v_in : LLBCVal) (a_hi : H_T.HiTy),
        ⌜b_ret.place.aligned = true ∧ bridge.rel (.typeVar 0) H_T hres_T a_t a_hi⌝ ∗
        (b_ret.loan ↦addr b_ret.place) ∗
        H_T.ownHiPlace γt b_ret.place a_hi v_in ∗
        PlaceInboundsFor H_T b_ret.place) := by
  rcases b_ret with ⟨b_in, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at h_in ⊢
  subst h_in
  unfold OwnMutBindPlace
  dsimp only
  split
  · rename_i H' h'
    have hH_eq : H' = H_T := by rw [hres_T] at h'; cases h'; rfl
    subst hH_eq
    have her0 : (SymTy.typeVar 0).eraseSlotTy = (SymTy.typeVar 0).eraseSlotTy := rfl
    rw [dite_eq_left her0]
    simp [cast_eq]
  · rename_i hnone; rw [hres_T] at hnone; cases hnone

private theorem backTupleSpec_singleton_free0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId)
    (hdag : info.outlivesDagOrder = [.free 0])
    (hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false)
    (backs : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) ctx.adtMap)
    (hcl : backs = cast (by
        dsimp only [BackClosureTuple]
        rw [hdag]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm) cl) :
    MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (.free 0) cl ⊢@{IProp GF}
      BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt backs := by
  unfold BackTupleSpec
  subst hcl
  have h_aux :
      ∀ (regs : List RegionVar) (h_r : regs = [.free 0])
        (h_eq :
          BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
            (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) ctx.adtMap =
          rightProdType (regs.map
            (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap))),
        BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs (cast h_eq cl) =
          MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt (.free 0) cl := by
    intro regs h_r h_eq
    subst h_r
    conv => lhs; rw [BackTupleSpecAux.eq_def]
    dsimp only
    split
    · rename_i h_true; rw [hno_ni] at h_true; contradiction
    · congr 1
      exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  rw [h_aux info.outlivesDagOrder hdag]

end BoxLocalHelpers

/-! ## Section 1: Shallow `Box::drop` (`shallowBoxDropCoreSpec` → `shallowBoxDropFnSpec`) -/

section ShallowBoxDropSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Definitional identity between `OwnStateSpecs.shallowBoxDropFnSpec` and
    `BoxOpsWPCore.shallowBoxDropCoreSpec`. -/
theorem shallowBoxDropFnSpec_eq_coreSpec (boxPointee : PointeeInfo)
    (boxTy innerTy : _root_.MiniRust.Ty) (p_b : MrPlace) :
    shallowBoxDropFnSpec (GF := GF) pc boxPointee boxTy innerTy p_b =
      shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b :=
  rfl

/-- Lift `lfn_wp` for `shallowBoxDropCoreSpec` into `shallowBoxDropFnSpec`. -/
theorem shallowBoxDropFnSpec_lfn_wp_of_core (TermPost : TerminationInfo → IProp GF)
    (func : Function) (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty)
    (p_b : MrPlace) :
    lfn_wp pc TermPost func (shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b) ⊢@{IProp GF}
      lfn_wp pc TermPost func (shallowBoxDropFnSpec pc boxPointee boxTy innerTy p_b) := by
  rw [shallowBoxDropFnSpec_eq_coreSpec]

/-- Lift `lfn_spec` for `shallowBoxDropCoreSpec` into `shallowBoxDropFnSpec`. -/
theorem shallowBoxDropFnSpec_of_core (TermPost : TerminationInfo → IProp GF)
    (func : Function) (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty)
    (p_b : MrPlace) :
    lfn_spec pc TermPost func (shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropFnSpec pc boxPointee boxTy innerTy p_b) := by
  rw [shallowBoxDropFnSpec_eq_coreSpec]

/-- Lift `shallowBoxDropLiveSpec` directly into `shallowBoxDropFnSpec`. -/
theorem shallowBoxDropFnSpec_of_live (TermPost : TerminationInfo → IProp GF)
    (func : Function) (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty)
    (p_b : MrPlace) :
    (∀ p_heap : MrPlace,
      lfn_spec pc TermPost func (shallowBoxDropLiveSpec pc boxPointee boxTy innerTy p_b p_heap)) ⊢@{IProp GF}
      lfn_spec pc TermPost func (shallowBoxDropFnSpec pc boxPointee boxTy innerTy p_b) :=
  (shallowBoxDropCoreSpec_of_liveSpec TermPost func boxPointee boxTy innerTy p_b).trans
    (shallowBoxDropFnSpec_of_core TermPost func boxPointee boxTy innerTy p_b)

/-- Ready-to-register `lfn_wp` soundness bridge for any `CrateShallowBoxDropEntry` inside
    `CrateFnSpecsCharon_loeb`: delegates directly to `shallowBoxDropCore_lfn_spec` via
    `shallowBoxDropFnSpec_eq_coreSpec`. -/
theorem crateShallowBoxDropEntry_lfn_wp_of_core (TermPost : TerminationInfo → IProp GF)
    (e : CrateShallowBoxDropEntry) (mfn : Function) (p_b : MrPlace) :
    lfn_spec pc TermPost mfn
        (shallowBoxDropCoreSpec pc e.boxPointee e.boxTy e.innerTy p_b) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn (shallowBoxDropFnSpec pc e.boxPointee e.boxTy e.innerTy p_b) := by
  rw [shallowBoxDropFnSpec_eq_coreSpec]
  unfold lfn_spec
  exact intuitionistically_elim

end ShallowBoxDropSection

/-! ## Section 2: Full `Box<T>` `drop_glue` (`boxDropGlueCoreSpec` → `dropGlueFnSpec`) -/

section BoxDropGlueSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `boxDropGlueCoreSpec` (at `.Raw .None`) directly into `OwnStateSpecs.dropGlueFnSpec`
    for `(boxHiTyRelWithSem H_T boxSem br)`. -/
theorem dropGlueFnSpec_lfn_wp_of_boxDropGlueCoreSpec
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) :
    lfn_wp pc TermPost func (boxDropGlueCoreSpec H_T boxSem br (.Raw .None) MSpecs TermPost p_b x Ψ) ⊢@{IProp GF}
      lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRelWithSem H_T boxSem br) .None p_b x Ψ) := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold dropGlueFnSpec at Hpre
  icases Hpre with ⟨%v, %⟨ha, hmeta, hal, hnz⟩, Hown, #Hinb, Hpool_u, Hwp_it⟩
  have hmeta' : p_b.ptr.metadata = none := (placeMetaOkFor_none_iff p_b).mp hmeta
  have h_inb_ent :
      PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b ⊢@{IProp GF}
        live_place_inbounds T p_b (Target.ptrSize T) :=
    placeInboundsFor_boxHiTyRelWithSem_live H_T boxSem br p_b
  icases h_inb_ent $$ Hinb with #Hinb'
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hown Hpool_u Hwp_it Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold boxDropGlueCoreSpec
      iexists v
      isplitr; · ipureintro; exact ⟨ha, hmeta', hal, hnz⟩
      iframe Hown Hinb' Hpool_u Hwp_it
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold boxDropGlueCoreSpec at Hpost
    iapply Hcont $$ %rv %cth [] [Hpost Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · iunfold dropGlueFnSpec; iexact Hpost
      · iexact Hpool'

theorem dropGlueFnSpec_of_boxDropGlueCoreSpec
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) :
    lfn_spec pc TermPost func (boxDropGlueCoreSpec H_T boxSem br (.Raw .None) MSpecs TermPost p_b x Ψ) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRelWithSem H_T boxSem br) .None p_b x Ψ) := by
  unfold lfn_spec
  iintro #Hspec
  imodintro
  iapply (dropGlueFnSpec_lfn_wp_of_boxDropGlueCoreSpec H_T boxSem br MSpecs TermPost func p_b x Ψ)
  iexact Hspec

/-- Specialization of `dropGlueFnSpec_of_boxDropGlueCoreSpec` directly to `boxHiTyRel H_T hsized`. -/
theorem dropGlueFnSpec_of_boxHiTyRelCoreSpec
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) :
    lfn_spec pc TermPost func (boxDropGlueBoxHiTyRelSpec H_T hsized (.Raw .None) MSpecs TermPost p_b x Ψ) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRel H_T hsized) .None p_b x Ψ) :=
  dropGlueFnSpec_of_boxDropGlueCoreSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
    (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps) MSpecs TermPost func p_b x Ψ

/-- Pure-drop `[HiPureDrop H_T]` `<Box<T, Global> as Destruct>::drop_glue` `lfn_wp` bridge inside
    `CrateFnSpecsCharon_loeb`: looks up `e_shallow ∈ fnEnv.shallowBoxDrops` under `□ ▷ CrateFnSpecsCharon`
    and feeds `▷ lfn_spec` into `func`'s `boxDropGlue` step. -/
theorem boxDropGlue_pureDrop_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (boxSem : SemTyInterp T GF pc) (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func shallowDropFn : Function)
    {e_shallow : CrateShallowBoxDropEntry} (he_shallow : e_shallow ∈ fnEnv.shallowBoxDrops)
    {boxPointee : PointeeInfo}
    (hbp : e_shallow.boxPointee = boxPointee)
    (hbx : e_shallow.boxTy = boxSem.resolvedTy.ty)
    (hin : e_shallow.innerTy = H_T.semInterp.resolvedTy.ty)
    (hfn_shallow : pc.env.prog.functions.get e_shallow.fnName = some shallowDropFn)
    (hBody :
      ∀ (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF),
        (∀ p_b',
          ▷ lfn_spec pc TermPost shallowDropFn
            (shallowBoxDropFnSpec pc boxPointee boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty p_b')) -∗
        lfn_wp pc TermPost func (boxDropGlueCoreSpec H_T boxSem br (.Raw .None) MSpecs TermPost p_b x Ψ)) :
    ∀ (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRelWithSem H_T boxSem br) .None p_b x Ψ) := by
  intro p_b x Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_boxDropGlueCoreSpec H_T boxSem br MSpecs TermPost func p_b x Ψ)
  iapply (hBody p_b x Ψ)
  iintro %p_b'
  inext
  have hlook := CrateFnSpecsCharon.lookup_shallowBoxDrop pc tbl TermPost MSpecs krate fnEnv he_shallow p_b' hfn_shallow
  rw [hbp, hbx, hin] at hlook
  iapply hlook
  iexact Hspecs

/-- Recursive `<Box<T, Global> as Destruct>::drop_glue` `lfn_wp` combinator inside `CrateFnSpecsCharon_loeb`:
    looks up BOTH the inner element destructor `e_elem ∈ fnEnv.dropGlues` (`e_elem.H = H_T`) AND
    `e_shallow ∈ fnEnv.shallowBoxDrops` under `□ ▷ CrateFnSpecsCharon`, combining them via
    `boxDropGlue_compose_step` (`BoxOpsWPCore`). -/
theorem boxDropGlue_recursive_crate_lfn_wp
    {tbl : MonoTables} {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func elemDropFn shallowDropFn : Function)
    {e_elem : CrateDropGlueEntry T GF Eff pc} (he_elem : e_elem ∈ fnEnv.dropGlues)
    (hH_elem : e_elem.H = H_T) (hmk_elem : e_elem.metaKind = .None)
    (hfn_elem : pc.env.prog.functions.get e_elem.fnName = some elemDropFn)
    {e_shallow : CrateShallowBoxDropEntry} (he_shallow : e_shallow ∈ fnEnv.shallowBoxDrops)
    {boxPointee : PointeeInfo}
    (hbp : e_shallow.boxPointee = boxPointee)
    (hbx : e_shallow.boxTy = boxSem.resolvedTy.ty)
    (hin : e_shallow.innerTy = H_T.semInterp.resolvedTy.ty)
    (hfn_shallow : pc.env.prog.functions.get e_shallow.fnName = some shallowDropFn)
    (hBody :
      ∀ (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF),
        (∀ p_heap Ψ',
          ▷ lfn_spec pc TermPost elemDropFn (dropGlueFnSpec pc MSpecs TermPost H_T .None p_heap x Ψ')) -∗
        (∀ p_b',
          ▷ lfn_spec pc TermPost shallowDropFn
            (shallowBoxDropFnSpec pc boxPointee boxSem.resolvedTy.ty H_T.semInterp.resolvedTy.ty p_b')) -∗
        lfn_wp pc TermPost func (boxDropGlueCoreSpec H_T boxSem br (.Raw .None) MSpecs TermPost p_b x Ψ)) :
    ∀ (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF),
      □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        lfn_wp pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRelWithSem H_T boxSem br) .None p_b x Ψ) := by
  intro p_b x Ψ
  iintro #Hspecs
  iapply (dropGlueFnSpec_lfn_wp_of_boxDropGlueCoreSpec H_T boxSem br MSpecs TermPost func p_b x Ψ)
  iapply (hBody p_b x Ψ)
  · iintro %p_heap %Ψ'
    inext
    have hlook := CrateFnSpecsCharon.lookup_dropGlue pc tbl TermPost MSpecs krate fnEnv he_elem p_heap (hH_elem ▸ x) Ψ' hfn_elem
    rcases e_elem with ⟨_fn_e, H_e, mk_e⟩
    dsimp only at hH_elem hmk_elem hlook
    subst hH_elem; subst hmk_elem
    iapply hlook
    iexact Hspecs
  · iintro %p_b'
    inext
    have hlook := CrateFnSpecsCharon.lookup_shallowBoxDrop pc tbl TermPost MSpecs krate fnEnv he_shallow p_b' hfn_shallow
    rw [hbp, hbx, hin] at hlook
    iapply hlook
    iexact Hspecs

end BoxDropGlueSection

/-! ## Section 3: `Box<T, Global>::new(x)` (`boxNewCoreSpec` → `aeneasPolyFnSpec` & `ExternFunCharon`) -/

section BoxNewSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic Layer-1 `ITree` model for `Box::<T, Global>::new(x : T) -> Box<T, Global>`
    (`R4-P1-3`): uses `box_new_itree (layouts ⟨0, hnt⟩)`, deterministically emitting
    `TermE.term .Abort` when `validNonZstBoxLayout (layouts ⟨0, hnt⟩) = false` (ZST or overflow)
    and returning `pure x` otherwise. -/
noncomputable def boxNewPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers _constVals layouts _dicts param =>
    let x : tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsigIn, rightProdType, evalHiCarrier_typeVar_adt hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩) :=
      box_new_itree (layouts ⟨0, hnt⟩) x
    cast (by
      simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_box_adt,
        evalHiCarrier_typeVar_adt hnt]) it

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cast_itree_eq_term {α β : Type}
    (h : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h_ty : α = β) (t : TerminationInfo) :
    cast h (MiniRust.Iris.TermE.term t) = MiniRust.Iris.TermE.term t := by
  cases h_ty; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cast_itree_eq_pure {α β : Type}
    (h : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h_ty : α = β) (x : α) :
    cast h (pure x) = pure (cast h_ty x) := by
  cases h_ty; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem boxNew_itree_eq_core_of_valid
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (lay_T : RustLayout) (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = lay_T)
    (a_args : rightProdType (info.sig.inputs.map hvalid.ctx.carrier)) :
    (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
      (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt
        hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
        (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
    (if validNonZstBoxLayout lay_T then
      pure (cast (by
        simp [hnoMut, hsigIn, hsigOut, rightProdType, PolyTyCtx.carrier_box] :
        rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output)) a_args)
    else MiniRust.Iris.TermE.term .Abort) := by
  have hT0 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_box_adt, evalHiCarrier_typeVar_adt hnt]
  have hT : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (box_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  cases hvl : validNonZstBoxLayout lay_T
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold boxNewPolyITreeModel
    dsimp only
    rw [hlay_ctx, box_new_itree_eq_abort _ hvl]
    rw [cast_itree_eq_term _ hT0, cast_itree_eq_term _ hT]
  · simp only [↓reduceIte]
    unfold boxNewPolyITreeModel
    dsimp only
    rw [hlay_ctx, box_new_itree_eq_pure _ hvl]
    rw [cast_itree_eq_pure _ hT0, cast_itree_eq_pure _ hT]
    refine congrArg _root_.Pure.pure ?_
    exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem boxNew_valid_ret_cast_eq
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (lay_T : RustLayout) (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = lay_T)
    (hvl : validNonZstBoxLayout lay_T = true)
    (a_args : rightProdType (info.sig.inputs.map hvalid.ctx.carrier)) :
    (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
      (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt
        hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
        (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) =
    pure (cast (by
      simp [hnoMut, hsigIn, hsigOut, rightProdType, PolyTyCtx.carrier_box] :
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output)) a_args) := by
  have he := boxNew_itree_eq_core_of_valid hvalid info hinf hsigIn hsigOut hnoMut hnt hadt lay_T hlay_ctx a_args
  simpa [hvl] using he

/-- Lift `boxNewCoreSpec` (for valid non-ZST `lay_T = boxRustLayoutOfSized sz al`) directly
    into `OwnStateSpecs.aeneasPolyFnSpec` for `boxNewPolyITreeModel`.
    Takes `hvalid : ValidHiInst` strictly as a parameter and projects fields (`hvalid.env`,
    `hvalid.ctx`, `hvalid.bridge`). -/
theorem boxNew_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hactNil : info.sig.activeRegions = [])
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    {sz : Size} {al : Align}
    (_hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = boxRustLayoutOfSized sz al)
    (hvl : validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (x : H_T.HiTy) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (boxNewBoxHiTyRelSpec H_T hsized MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt) binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  -- Unpack `OwnCallArgs` on `[.typeVar 0]`
  have hnb0 : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  icases (ownCallArgs_singleton_args hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.typeVar 0) hsigIn) $$ HownArgs with
    ⟨%in_mv, %ty_in, %hargs_eq, %_hrem, Harg_hd⟩
  subst hargs_eq
  irevert Harg_hd
  rw [ownCallValCore_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt false
      (.typeVar 0) _ in_mv ty_in binds.toCursor hnb0]
  iintro Harg_hd
  icases (ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt (.typeVar 0) _ in_mv ty_in hres_T) $$ Harg_hd with
    ⟨%a_hi, %⟨hty_eq, hrel⟩, Hhi_in⟩
  subst hty_eq
  -- Target `res_val` returned by `pure` on valid non-ZST `Box::new`
  let res_val := cast (by
    simp [hnoMut, hsigIn, hsigOut, rightProdType, PolyTyCtx.carrier_box] :
    rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
    (if info.sig.hasNonStaticMutSignature then
      hvalid.ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
    else hvalid.ctx.carrier info.sig.output)) binds.a_args
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
          (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
        binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (box_new_itree (Eff := Eff) (boxRustLayoutOfSized sz al) a_hi)
        (fun _ => binds.Ψ res_val) := by
    rw [boxNew_valid_ret_cast_eq hvalid info hinf hsigIn hsigOut hnoMut hnt hadt
      (boxRustLayoutOfSized sz al) hlay_ctx hvl binds.a_args]
    rw [wpWith_pure, wpWith_box_new_itree_valid_eq a_hi hvl]
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hbx := Hcore $$ %a_hi %(fun _ => binds.Ψ res_val)
  iapply Hbx $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(in_mv, H_T.semInterp.resolvedTy.ty)]) %callee_ret_ty
    [] [Hhi_in Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold boxNewBoxHiTyRelSpec boxNewCoreSpec
      iexists in_mv
      isplitr; · ipureintro; rfl
      iframe Hhi_in Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    irevert Hpost
    unfold boxNewBoxHiTyRelSpec boxNewCoreSpec
    iintro Hpost
    icases Hpost with ⟨Hbx_val, Hpool_u', Hψ⟩
    iapply Hcont $$ %rv %cth [] [Hbx_val Hpool_u' Hψ Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec
        iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        rw [ownCallRetAndBacks_false_iff _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hbx_val]
        · have hres_bx : hvalid.env.resolve? (.box (.typeVar 0)) = some (boxHiTyRel H_T hsized) := by
            dsimp only [HiTypeEnv.resolve?] at hres_T ⊢
            rw [resolveSymHiTyRel?_box, hres_T]
            simp [hsized, boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp]
          have hrel_bx : hvalid.bridge.rel (.box (.typeVar 0)) (boxHiTyRel H_T hsized) hres_bx
              (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) a_hi := by
            refine (hvalid.bridge.rel_box (.typeVar 0) H_T hsized hres_T hres_bx _ a_hi).mpr ?_
            have h_eq :
                cast (hvalid.ctx.carrier_box (.typeVar 0))
                  (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) =
                cast (by rw [hsigIn]; rfl) binds.a_args := by
              apply eq_of_heq
              dsimp only [res_val]
              exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
            rw [h_eq]
            exact hrel
          iapply (ownCallRet_box_typeVar0_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
            _ rv H_T hsized hres_bx hsigOut a_hi hrel_bx)
          iapply boxHiTyRel_hiOwnVal_ent
          iexact Hbx_val
        · unfold ShrReturnWands
          rw [hactNil]
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
          itrivial
      · iexact Hpool'

/-- Package `Box::<T, Global>::new` as an `ExternFunCharon`, combining the non-ZST valid
    case (`boxNewBoxHiTyRelSpec`) and the ZST / invalid-layout `.Abort` case (`R4-P1-3`). -/
noncomputable def mkBoxNewExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hactNil : info.sig.activeRegions = [])
    (hnt : 0 < fd.generics.numTypes)
    (hCoreValid :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (sz : Size) (al : Align),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) ∧
            hvalid.ctx.layouts ⟨0, hnt⟩ = boxRustLayoutOfSized sz al ∧
            validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true⌝ -∗
          ∀ (x : H_T.HiTy) (Ψ : H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (boxNewBoxHiTyRelSpec H_T hsized MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ))
    (hAbortBranch :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
          (H_T : HiTyRel T GF Eff pc)
          (sz : Size) (al : Align),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) ∧
            hvalid.ctx.layouts ⟨0, hnt⟩ = boxRustLayoutOfSized sz al ∧
            validNonZstBoxLayout (boxRustLayoutOfSized sz al) = false⌝ -∗
          lfn_wp pc TermPost mfn
            (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
              (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt) binds hadt fnEnv.opaqueSpec))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_ : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (sz : Size) (al : Align),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧
          H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) ∧
          hvalid.ctx.layouts ⟨0, hnt⟩ = boxRustLayoutOfSized sz al) :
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
  fModel    := boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, sz, al, hres_T, hlay_el, hlay_ctx⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    cases hvl : validNonZstBoxLayout (boxRustLayoutOfSized sz al)
    · iapply hAbortBranch $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %binds %H_T %sz %al []
      · isplitr; · iexact Hsglob
        iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn, hres_T, hlay_el, hlay_ctx, hvl⟩
    · iapply (boxNew_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsigIn hsigOut
          hnoMut hactNil hnt hadt hres_T hsized hlay_el hlay_ctx hvl binds mfn fnEnv.opaqueSpec)
      iapply hCoreValid $$ [Hsglob Hspecs] %hvalid %hinst %fnName %mfn %H_T %hsized %sz %al []
      · isplitr; · iexact Hsglob
        iexact Hspecs
      · ipureintro; exact ⟨hkey, hfn, hres_T, hlay_el, hlay_ctx, hvl⟩

end BoxNewSection

/-! ## Section 4: `<Box<T> as Deref>::deref` & `<Box<T> as DerefMut>::deref_mut` -/

section BoxDerefSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- High-level `LFnSpec GF` for `<Box<T, Global> as Deref>::deref(&b) -> &T`, parameterized
    explicitly over `(p_b, q, x, w, u_box, Ψ)` so caller place, fraction, and snapshot stay
    pinned identically across `Pre` and `Post`. -/
noncomputable def boxDerefShrLFnSpec
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (boxPointee : PointeeInfo)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (q : Qp) (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal)
    (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_b.ptr, .Ptr (.Ref .Immutable boxPointee))] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_b.ptr.thin_pointer.addr ≠ 0⌝ ∗
    (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box ∗
    PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (box_deref_itree x) Ψ)
  Post γt rv := iprop(∃ (p_heap : MrPlace) (u_in : LLBCVal),
    ⌜rv = .Ptr p_heap.ptr ∧
      u_box = .box p_heap u_in ∧
      p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
      p_heap.ptr.thin_pointer.addr ≠ 0⌝ ∗
    H_T.shrHiPlace γt q p_heap x w u_in ∗
    PlaceInboundsFor H_T p_heap ∗
    (H_T.shrHiPlace γt q p_heap x w u_in -∗
      (boxHiTyRelWithSem H_T boxSem br).shrHiPlace γt q p_b x w u_box) ∗
    NaPool γt (↑unsyncN) ∗
    Ψ x)

/-- High-level `LFnSpec GF` for `<Box<T, Global> as DerefMut>::deref_mut(&mut b) -> &mut T`,
    parameterized explicitly over `(p_b, x, Ψ)` with polymorphic give-back restoration wand. -/
noncomputable def boxDerefMutLFnSpec
    (H_T : HiTyRel T GF Eff pc) (boxSem : SemTyInterp T GF pc)
    (br : BoxSemBridge pc H_T.semInterp boxSem) (boxPointee : PointeeInfo)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_b : MrPlace) (x : H_T.HiTy)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) H_T.HiTy)) → IProp GF) :
    LFnSpec GF where
  Pre γt args := iprop(∃ (v_box : LLBCVal),
    ⌜args = [(.Ptr p_b.ptr, .Ptr (.Ref .Mutable boxPointee))] ∧
      p_b.ptr.metadata = none ∧ p_b.aligned = true ∧
      p_b.ptr.thin_pointer.addr ≠ 0⌝ ∗
    (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x v_box ∗
    PlaceInboundsFor (boxHiTyRelWithSem H_T boxSem br) p_b ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (box_deref_mut_itree x) Ψ)
  Post γt rv := iprop(∃ (p_heap : MrPlace) (v_in : LLBCVal),
    ⌜rv = .Ptr p_heap.ptr ∧
      p_heap.ptr.metadata = none ∧ p_heap.aligned = true ∧
      p_heap.ptr.thin_pointer.addr ≠ 0⌝ ∗
    H_T.ownHiPlace γt p_heap x v_in ∗
    PlaceInboundsFor H_T p_heap ∗
    (∀ (x' : H_T.HiTy) (v_in' : LLBCVal),
      H_T.ownHiPlace γt p_heap x' v_in' -∗
      (boxHiTyRelWithSem H_T boxSem br).ownHiPlace γt p_b x' (.box p_heap v_in')) ∗
    NaPool γt (↑unsyncN) ∗
    Ψ (x, fun x' => pure x'))

/-- Polymorphic Layer-1 `ITree` model for `<Box<T, Global> as Deref>::deref(&'0 b) -> &'0 T`. -/
noncomputable def boxDerefShrPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar)
    (hsigIn : info.sig.inputs = [.ref ρ (.box (.typeVar 0)) .Shared])
    (hsigOut : info.sig.output = .ref ρ (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers _constVals _layouts _dicts param =>
    let x : tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsigIn, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_box_adt,
          evalHiCarrier_typeVar_adt hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩) := box_deref_itree x
    cast (by
      simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_ref_adt,
        evalHiCarrier_typeVar_adt hnt]) it

private def boxDerefMutSig : SymFunSig :=
  { regions := [.free 0],
    inputs := [.ref (.free 0) (.box (.typeVar 0)) .Mut],
    output := .ref (.free 0) (.typeVar 0) .Mut,
    outlives := [] }

private theorem boxDerefMutSig_hasNonStaticMut :
    boxDerefMutSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature boxDerefMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]
  simp

private theorem collectNestedOuterRegions_self_mut (inner : SymTy)
    (h : SymTy.collectNestedOuterRegions (.free 0) inner = []) :
    SymTy.collectNestedOuterRegions (.free 0) (.ref (.free 0) inner .Mut) = [] := by
  rw [SymTy.collectNestedOuterRegions.eq_def]
  simp [h]

private theorem boxDerefMutSig_nestedInnerRegions :
    boxDerefMutSig.nestedInnerRegions = [] := by
  have h1 : SymTy.collectNestedOuterRegions (.free 0) (.typeVar 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have h2 : SymTy.collectNestedOuterRegions (.free 0) (.box (.typeVar 0)) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; exact h1
  have h3 := collectNestedOuterRegions_self_mut _ h2
  have h4 := collectNestedOuterRegions_self_mut _ h1
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion
    SymFunSig.outerRegionsOfInner
  rw [show boxDerefMutSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, boxDerefMutSig, List.flatMap_cons, List.flatMap_nil]
  rw [h3, h4]
  simp

private theorem boxDerefMut_outlivesDagOrder :
    (inferSigSlots boxDerefMutSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show boxDerefMutSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor boxDerefMutSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor boxDerefMutSig; rfl]
  rfl

private theorem boxDerefMut_directIn :
    (boxDerefMutSig.output.directMutSlotTysAt (.free 0)) = [.typeVar 0] := by
  unfold boxDerefMutSig; dsimp only
  rw [SymTy.directMutSlotTysAt.eq_def]
  simp [SymTy.eraseSlotTy.eq_def]

private theorem boxDerefMut_projIn :
    (boxDerefMutSig.output.projMutSlotTysAt (.free 0)) = [] := by
  unfold boxDerefMutSig; dsimp only
  rw [SymTy.projMutSlotTysAt.eq_def]

private theorem boxDerefMut_directOut :
    (boxDerefMutSig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))) = [.box (.typeVar 0)] := by
  unfold boxDerefMutSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.directMutSlotTysAt.eq_def]
  simp [SymTy.eraseSlotTy.eq_def]

private theorem boxDerefMut_projOut :
    (boxDerefMutSig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))) = [] := by
  unfold boxDerefMutSig; dsimp only [List.flatMap, List.map, List.flatten]
  rw [SymTy.projMutSlotTysAt.eq_def]
  simp

private theorem boxDerefMut_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots boxDerefMutSig) (.free 0) = [.typeVar 0] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots boxDerefMutSig).sig = boxDerefMutSig from rfl,
    boxDerefMut_directIn, boxDerefMut_projIn]
  simp only [boxDerefMutSig_nestedInnerRegions, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    List.append_nil]
  simp [boxDerefMutSig]

private theorem boxDerefMut_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots boxDerefMutSig) (.free 0) = [.box (.typeVar 0)] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots boxDerefMutSig).sig = boxDerefMutSig from rfl,
    boxDerefMut_directOut, boxDerefMut_projOut]
  simp only [boxDerefMutSig_nestedInnerRegions, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.filter_nil, List.flatMap_nil]
  simp [boxDerefMutSig]

/-- Polymorphic Layer-1 `ITree` model for `<Box<T, Global> as DerefMut>::deref_mut(&'0 mut b) -> &'0 mut T`
    over standard normalized region `ρ := .free 0`. -/
noncomputable def boxDerefMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.box (.typeVar 0)) .Mut],
      output := .ref (.free 0) (.typeVar 0) .Mut,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers _constVals _layouts _dicts param =>
    let x : tyCarriers ⟨0, hnt⟩ :=
      cast (by
        simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_box_adt,
          evalHiCarrier_typeVar_adt hnt]) param
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (tyCarriers ⟨0, hnt⟩ × (tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (tyCarriers ⟨0, hnt⟩))) :=
      box_deref_mut_itree x
    cast (by
      simp only [ReturnAndBackTuple, hinf]
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if boxDerefMutSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers _constVals _dicts boxDerefMutSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers _constVals _dicts (inferSigSlots boxDerefMutSig) adtMap
          else evalHiCarrier krate fd tyCarriers _constVals _dicts boxDerefMutSig.output adtMap)
      rw [boxDerefMutSig_hasNonStaticMut]
      dsimp only [↓reduceIte, BackClosureTuple]
      rw [boxDerefMut_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots boxDerefMutSig).sig.nestedInnerRegions = [] from boxDerefMutSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [boxDerefMut_mainInSlotTys, boxDerefMut_mainOutSlotTys]
      simp [boxDerefMutSig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_box_adt,
        evalHiCarrier_typeVar_adt hnt]) it

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem eq_box_typeVar_of_eraseSlotTy_hasBorrows_false
    (τ : SymTy) (vid : TypeVarId)
    (hb : τ.hasBorrows = false)
    (her : τ.eraseSlotTy = (SymTy.box (.typeVar vid)).eraseSlotTy) :
    τ = .box (.typeVar vid) := by
  cases τ with
  | box inner =>
    rw [SymTy.hasBorrows.eq_def] at hb; dsimp only at hb
    simp only [SymTy.eraseSlotTy, SymTy.box.injEq] at her
    exact congrArg SymTy.box
      (symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hb
        (by simpa [SymTy.eraseSlotTy] using her))
  | ref _ _ _ => simp [SymTy.hasBorrows] at hb
  | _ => simp [SymTy.eraseSlotTy] at her

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ownMutBindPlace_box_typeVar_of_boxHiTyRel
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hres_T : env.resolve? (.typeVar 0) = some H_T)
    (hres_bx : env.resolve? (.box (.typeVar 0)) = some (boxHiTyRel H_T hsized))
    (b : MutPlaceBind T GF Eff pc)
    (her_b : b.innerTy.eraseSlotTy = (SymTy.box (.typeVar 0)).eraseSlotTy)
    (hb_b : b.innerTy.hasBorrows = false)
    (hal_b : b.place.aligned = true)
    (p_heap : MrPlace) (v_in' : LLBCVal)
    (a_t : ctx.carrier (.typeVar 0)) (a_hi' : H_T.HiTy)
    (hrel' : bridge.rel (.typeVar 0) H_T hres_T a_t a_hi')
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) :
    (b.loan ↦addr b.place) ∗
      (boxHiTyRel H_T hsized).ownHiPlace γt b.place a_hi' (.box p_heap v_in') ∗
      PlaceInboundsFor (boxHiTyRel H_T hsized) b.place ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.box (.typeVar 0))
        (cast (ctx.carrier_box (.typeVar 0)).symm a_t)
        shrPool mutNestedTicket opaqueSpec := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at her_b hb_b hal_b ⊢
  have hbt_eq : b_inner = .box (.typeVar 0) :=
    eq_box_typeVar_of_eraseSlotTy_hasBorrows_false b_inner 0 hb_b her_b
  subst hbt_eq
  unfold OwnMutBindPlace
  dsimp only
  split
  · rename_i H_in hres_b
    have hH_eq : H_in = boxHiTyRel H_T hsized := by
      rw [hres_bx] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he_rfl : (SymTy.box (.typeVar 0)).eraseSlotTy = (SymTy.box (.typeVar 0)).eraseSlotTy := rfl
    rw [dite_eq_left he_rfl]
    iintro ⟨Haddr, Hbx, #Hinb⟩
    iexists (.box p_heap v_in'), a_hi'
    isplitr
    · ipureintro
      refine ⟨hal_b, ?_⟩
      exact (bridge.rel_box (.typeVar 0) H_T hsized hres_T hres_b _ a_hi').mpr (by simpa using hrel')
    · isplitl [Haddr]; · iexact Haddr
      isplitl [Hbx]; · iexact Hbx
      iexact Hinb
  · rename_i hres_b
    rw [hres_bx] at hres_b; cases hres_b

/-- Lift `boxDerefShrLFnSpec` directly into `OwnStateSpecs.aeneasPolyFnSpec` (quantifying
    `∃ retCur wirePreds` inside `Post` and freshly allocating `loanAddrTok_alloc p_heap` for the
    returned `&'ρ T`). -/
theorem boxDerefShr_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    {ρ : RegionVar} (_hne : ρ ≠ .erased)
    (hsigIn : info.sig.inputs = [.ref ρ (.box (.typeVar 0)) .Shared])
    (hsigOut : info.sig.output = .ref ρ (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_b : MrPlace) (q : Qp) (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal)
        (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (boxDerefShrLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
          (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
          (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b q x w u_box Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (boxDerefShrPolyITreeModel info hinf ρ hsigIn hsigOut hnoMut hnt) binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (ownCallArgs_singleton_args hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref ρ (.box (.typeVar 0)) .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩
  subst hargs_eq
  have hb_bx : (SymTy.box (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ
          (.box (.typeVar 0)) _ mv_arg ty_arg binds.toCursor cur₁ hb_bx hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      have hres_bx : hvalid.env.resolve? (.box (.typeVar 0)) = some (boxHiTyRel H_T hsized) := by
        dsimp only [HiTypeEnv.resolve?] at hres_T ⊢
        rw [resolveSymHiTyRel?_box, hres_T]
        simp [hsized, boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp]
      icases (ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt ρ
          (.box (.typeVar 0)) _ mv_arg ty_arg binds.toCursor cur₁ b hb_bx hpop hres_bx) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _her_b, _hb_b, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_bx, hpop] at hrem_pop
        exact hrem_pop.2
      have hcomp_nil : ∀ r, binds.compoundShrBinds r = [] := by
        intro r
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop
        dsimp only at hpop
        cases hlist : binds.shrBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons _ _ =>
          rw [hlist] at hpop; injection hpop with _ hcur₁
          have := (hrem r).2.2.2.1
          rw [← hcur₁] at this
          exact this
      have hshr_eq : binds.shrBinds ρ = [b] := by
        unfold popCallShrBind AeneasCallBinds.toCursor at hpop
        dsimp only at hpop
        cases hlist : binds.shrBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop
          dsimp only at hpop; injection hpop with hb' hcur₁
          have htl_nil : tl = [] := by
            have := (hrem ρ).2.2.1
            rw [← hcur₁] at this
            simpa using this
          cases hb'; subst htl_nil; rfl
      -- Extract `metadata = none` & `addr ≠ 0` from `live_frame_args_pts` without consuming it
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_bx : (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp, boxResolvedTy]
        obtain ⟨sz_i, al_i, hpl_i, _⟩ := sized_layout_of_isSized H_T.semInterp.tyWf hsized
        simp [hpl_i]; rfl
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args .Immutable
          (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee hmk_bx
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      -- Bridge `wpWith` on `boxDerefShrPolyITreeModel` to `box_deref_itree (hH ▸ b.a_hi)`
      let a_hi_b : H_T.HiTy := show (boxHiTyRel H_T hsized).HiTy from hH ▸ b.a_hi
      let w_b : H_T.ShrWit := show (boxHiTyRel H_T hsized).ShrWit from hH ▸ b.w
      let res_val := cast (by
        simp [hnoMut, hsigIn, hsigOut, rightProdType, PolyTyCtx.carrier_ref, PolyTyCtx.carrier_box] :
        rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output)) binds.a_args
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (boxDerefShrPolyITreeModel info hinf ρ hsigIn hsigOut hnoMut hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (box_deref_itree (Eff := Eff) a_hi_b)
            (fun _ => binds.Ψ res_val) := by
        rw [box_deref_itree, wpWith_pure]
        have he_it :
            (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (boxDerefShrPolyITreeModel info hinf ρ hsigIn hsigOut hnoMut hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            pure res_val := by
          unfold boxDerefShrPolyITreeModel box_deref_itree
          dsimp only
          have hT0 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
              ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
            simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt]
          have hT : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            unfold ReturnAndBackTuple; rw [hinf]; dsimp only
            have hc := congrFun (box_carrier_adtMap_eq hvalid hadt) info.sig.output
            unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
          rw [cast_itree_eq_pure _ hT0, cast_itree_eq_pure _ hT]
          refine congrArg _root_.Pure.pure ?_
          exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))))
        rw [he_it, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imodintro
      ihave Hds := Hcore $$ %b.place %b.q %a_hi_b %w_b %b.u %(fun _ => binds.Ψ res_val)
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      have hshr_b_conv :
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
            (boxHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_b w_b b.u := by
        dsimp only [a_hi_b, w_b]
        rw [shrHiPlace_congr_H hH]
      have hinb_b_conv :
          PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} PlaceInboundsFor (boxHiTyRel H_T hsized) b.place := by
        rw [hH]
      have hshr_back_conv :
          (boxHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_b w_b b.u ⊢@{IProp GF}
            b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [a_hi_b, w_b]
        rw [shrHiPlace_congr_H hH]
      icases hshr_b_conv $$ Hshr_b with Hshr_b'
      icases hinb_b_conv $$ Hinb_b with #Hinb_b'
      iapply Hds $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hshr_b' Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold boxDerefShrLFnSpec
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
          isplitl [Hshr_b']; · iapply boxHiTyRel_shrHiPlace_ent; iexact Hshr_b'
          isplitr; · iapply boxHiTyRel_placeInbounds_ent; iexact Hinb_b'
          isplitl [Hpool_u]; · iexact Hpool_u
          iexact Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        unfold boxDerefShrLFnSpec
        icases Hpost with ⟨%p_heap, %u_in, %⟨hrv, hu_eq, hhp_m, hhp_al, hhp_nz⟩, Hshr_in, #Hinb_hp, Hwand, Hpool_u', Hψ⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_heap) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : ShrPlaceBind T GF Eff pc :=
          { innerTy := .typeVar 0, H_in := H_T, place := p_heap, loan := ℓ_ret,
            q := b.q, a_hi := a_hi_b, w := w_b, u := u_in }
        let retCur : CallBindCursor T GF Eff pc :=
          { shrBinds := fun r => if r == ρ then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_in Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [ownCallRetAndBacks_false_iff _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hshr_in]
            · have h_rel_out :
                  hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (hvalid.ctx.carrier_ref ρ (.typeVar 0) .Shared)
                      (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)))
                    a_hi_b := by
                have hcar_eq :
                    cast (hvalid.ctx.carrier_ref ρ (.typeVar 0) .Shared)
                      (cast (by rw [hsigOut]) (cast (by rw [hnoMut]; rfl) res_val : hvalid.ctx.carrier info.sig.output)) =
                    cast (hvalid.ctx.carrier_box (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref ρ (.box (.typeVar 0)) .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args)) := by
                  apply eq_of_heq
                  dsimp only [res_val]
                  exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
                    ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm).symm)).symm))
                rw [hcar_eq]
                exact (hvalid.bridge.rel_box (.typeVar 0) H_T hsized hres_T hres_bx _ a_hi_b).mp hrel_b
              iapply (ownCallRet_ref_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                _ rv ρ b_ret H_T hres_T hsigOut rfl rfl ⟨hrv, hhp_al, h_rel_out⟩)
              isplitr; · iexact Haddr_ret
              isplitl [Hshr_in]; · iexact Hshr_in
              iexact Hinb_hp
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (fun r _ => hcomp_nil r))
              rw [hact]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hlist
              have hlist_ret : retCur.shrBinds ρ = [b_ret] := by simp [retCur]
              rw [hlist_ret, hshr_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
              isplitr; · iexact Haddr_b
              iapply hshr_back_conv
              rw [hu_eq]
              iapply boxHiTyRelWithSem_shrHiPlace_ent
              iapply Hwand
              iexact Hshr_ret
          · iexact Hpool'

/-- Lift `boxDerefMutLFnSpec` directly into `OwnStateSpecs.aeneasPolyFnSpec` (quantifying
    `∃ retMutBinds` inside `Post` and allocating `loanAddrTok_alloc p_heap` for `&'0 mut T`). -/
theorem boxDerefMut_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.box (.typeVar 0)) .Mut],
      output := .ref (.free 0) (.typeVar 0) .Mut,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_b : MrPlace) (x : H_T.HiTy)
        (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) H_T.HiTy)) → IProp GF),
      lfn_wp pc TermPost func
        (boxDerefMutLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
          (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
          (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b x Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (boxDerefMutPolyITreeModel info hinf hsig hinfo_eq hnt) binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact boxDerefMutSig_hasNonStaticMut
  have hact_eq : info.sig.activeRegions = [.free 0] := by
    rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact boxDerefMut_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change boxDerefMutSig.nestedInnerRegions.contains (.free 0) = false
    rw [boxDerefMutSig_nestedInnerRegions]; rfl
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  have hsigIn_mut : info.sig.inputs = [.ref (.free 0) (.box (.typeVar 0)) .Mut] := by
    rw [hsig]
  icases (ownCallArgs_singleton_args hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) (.box (.typeVar 0)) .Mut) hsigIn_mut) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩
  subst hargs_eq
  have hb_bx : (SymTy.box (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt (.free 0)
          (.box (.typeVar 0)) _ mv_arg ty_arg binds.toCursor cur₁ hne0 hb_bx hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      have hres_bx : hvalid.env.resolve? (.box (.typeVar 0)) = some (boxHiTyRel H_T hsized) := by
        dsimp only [HiTypeEnv.resolve?] at hres_T ⊢
        rw [resolveSymHiTyRel?_box, hres_T]
        simp [hsized, boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp]
      icases (ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt (.free 0)
          (.box (.typeVar 0)) _ mv_arg ty_arg binds.toCursor cur₁ b hne0 hb_bx hpop hres_bx) $$ Harg_hd with
        ⟨%v_in_bx, %a_hi, %⟨hmv, hty_mr, hal_b, her_b, hb_b, _hH, hrel_b⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_bx, hpop] at hrem_pop
        exact hrem_pop.2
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
          rw [hlist] at hpop
          dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem' (.free 0)).1
          rw [← hcur₁] at this
          have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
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
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_bx : (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        dsimp only [boxHiTyRel, boxHiTyRelWithSem, boxSemTyInterp, boxResolvedTy]
        obtain ⟨sz_i, al_i, hpl_i, _⟩ := sized_layout_of_isSized H_T.semInterp.tyWf hsized
        simp [hpl_i]; rfl
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (extract_ptr_meta_nz_of_frame_args .Mutable
          (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee hmk_bx
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      -- Build matching `res_val` and transport `wpWith` across `box_deref_mut_itree`
      let x_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ :=
        cast (by
          simp [ParamTuple, hinf, hsig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_box_adt,
            evalHiCarrier_typeVar_adt hnt])
          (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have h_a_ty : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsig]; unfold PolyTyCtx.carrier; rw [hadt, evalHiCarrier_ref_adt, evalHiCarrier_typeVar_adt hnt]
      have h_cl_ty :
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) =
          BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
            (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap := by
        rw [hinfo_eq, hsig]
        change _ = BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          (mainInSlotTysAt (inferSigSlots boxDerefMutSig) (.free 0))
          (mainOutSlotTysAt (inferSigSlots boxDerefMutSig) (.free 0)) hvalid.ctx.adtMap
        dsimp only [BackSlotClosure]
        rw [boxDerefMut_mainInSlotTys, boxDerefMut_mainOutSlotTys]
        simp [rightProdType, evalHiCarrier_box_adt, evalHiCarrier_typeVar_adt hnt]
      let cl_raw : BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
          (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap :=
        cast h_cl_ty
          (fun (a' : hvalid.ctx.tyCarriers ⟨0, hnt⟩) => (pure a' : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))
      have h_dag_cast :
          BackSlotClosure Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
            (mainInSlotTysAt info (.free 0)) (mainOutSlotTysAt info (.free 0)) hvalid.ctx.adtMap =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        unfold BackClosureTuple
        rw [hdag_eq]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        exact (ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)).symm
      let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
        cast h_dag_cast cl_raw
      let a_out0 : hvalid.ctx.carrier info.sig.output := cast h_a_ty x_l1
      let res_val :
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) :=
        cast (by rw [hmut_true]; rfl) (a_out0, bk_raw)
      have h_retback_ty :
          ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only
        have hc := congrFun (box_carrier_adtMap_eq hvalid hadt) info.sig.output
        unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
      have h_mut_raw_ty :
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ ×
            (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
        simp only [ReturnAndBackTuple, hinf]
        rw [hinfo_eq, hsig]
        change _ =
          (if boxDerefMutSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts boxDerefMutSig.output adtMap ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (inferSigSlots boxDerefMutSig) adtMap
          else evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts boxDerefMutSig.output adtMap)
        rw [boxDerefMutSig_hasNonStaticMut]
        dsimp only [↓reduceIte, BackClosureTuple]
        rw [boxDerefMut_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots boxDerefMutSig).sig.nestedInnerRegions = [] from boxDerefMutSig_nestedInnerRegions]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [boxDerefMut_mainInSlotTys, boxDerefMut_mainOutSlotTys]
        simp [boxDerefMutSig, rightProdType, evalHiCarrier_ref_adt, evalHiCarrier_box_adt,
          evalHiCarrier_typeVar_adt hnt]
      let a_hi_t : H_T.HiTy := a_hi
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (boxDerefMutPolyITreeModel info hinf hsig hinfo_eq hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)))
            binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (box_deref_mut_itree (Eff := Eff) a_hi_t)
            (fun _ => binds.Ψ res_val) := by
        rw [box_deref_mut_itree, wpWith_pure]
        have he_it :
            (cast (box_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (boxDerefMutPolyITreeModel info hinf hsig hinfo_eq hnt
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (box_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            pure res_val := by
          unfold boxDerefMutPolyITreeModel box_deref_mut_itree
          dsimp only
          rw [cast_itree_eq_pure _ h_mut_raw_ty, cast_itree_eq_pure _ h_retback_ty]
          refine congrArg _root_.Pure.pure ?_
          apply eq_of_heq
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          have h_fn_eq :
              (cast (h_cl_ty.trans h_dag_cast)
                (fun (a' : hvalid.ctx.tyCarriers ⟨0, hnt⟩) => (pure a' : _root_.ITree.ITree (termE ⊕ₑ Eff) (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
                bk_raw := by
            dsimp only [bk_raw, cl_raw]
            rw [← cast_cast]
          dsimp only [res_val, a_out0]
          rw [← h_fn_eq]
          exact (pair_cast_heq h_a_ty (h_cl_ty.trans h_dag_cast) x_l1 _).trans (cast_heq _ _).symm
        rw [he_it, wpWith_pure]
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      imodintro
      ihave Hdm := Hcore $$ %b.place %a_hi_t %(fun _ => binds.Ψ res_val)
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      iapply Hdm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_b Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold boxDerefMutLFnSpec
          iexists v_in_bx
          isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
          dsimp only [boxHiTyRel]
          isplitl [Hown_b]; · iexact Hown_b
          isplitr; · iexact Hinb_b
          isplitl [Hpool_u]; · iexact Hpool_u
          iexact Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        unfold boxDerefMutLFnSpec
        icases Hpost with ⟨%p_heap, %v_in, %⟨hrv, hhp_m, hhp_al, hhp_nz⟩, Hown_in, #Hinb_hp, Hwand, Hpool_u', Hψ⟩
        iapply threadWP_fupd
        imod (loanAddrTok_alloc p_heap) with ⟨%ℓ_ret, #Haddr_ret⟩
        imodintro
        let b_ret : MutPlaceBind T GF Eff pc :=
          { innerTy := .typeVar 0, H_in := H_T, place := p_heap, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc :=
          { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_in Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec
            iunfold aeneasSigFnSpec
            iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            rw [ownCallRetAndBacks_true_iff _ _ _ _ _ _ _ _ _ _ hmut_true]
            dsimp only
            isplitl [Hown_in]
            · have h_out_mut : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut := by rw [hsig]
              iapply (ownCallRet_ref_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
                  _ rv b_ret H_T hres_T h_out_mut rfl rfl v_in a_hi ?_)
              · refine ⟨hrv, hhp_al, ?_⟩
                have hrel_box := (hvalid.bridge.rel_box (.typeVar 0) H_T hsized hres_T hres_bx _ a_hi).mp hrel_b
                have h_car_eq :
                    cast (by rw [h_out_mut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut)
                      (cast (by rw [hmut_true]; rfl) res_val :
                        hvalid.ctx.carrier info.sig.output ×
                        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap).fst =
                    cast (hvalid.ctx.carrier_box (.typeVar 0))
                      (cast (hvalid.ctx.carrier_ref (.free 0) (.box (.typeVar 0)) .Mut)
                        (cast (by rw [hsigIn_mut]; rfl) binds.a_args)) := by
                  apply eq_of_heq
                  have h_fst :
                      (cast (by rw [hmut_true]; rfl) res_val :
                        hvalid.ctx.carrier info.sig.output ×
                        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap).fst =
                        a_out0 := by
                    dsimp only [res_val]
                    rw [cast_cast, cast_eq]
                  rw [h_fst]
                  dsimp only [a_out0, x_l1]
                  exact (cast_heq _ _).trans ((cast_heq _ _).trans
                    ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
                      ((cast_heq _ _).trans (cast_heq _ _).symm).symm)).symm))
                rw [h_car_eq]
                exact hrel_box
              · isplitr; · iexact Haddr_ret
                isplitl [Hown_in]; · iexact Hown_in
                iexact Hinb_hp
            isplitl [Hwand]
            · have h_snd_eq :
                  (cast (by rw [hmut_true]; rfl) res_val :
                    hvalid.ctx.carrier info.sig.output ×
                    BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap).snd =
                    bk_raw := by
                dsimp only [res_val]
                rw [cast_cast, cast_eq]
              iapply (backTupleSpec_singleton_free0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec MSpecs TermPost
                  binds retCur ({} : DagWirePreds T GF Eff pc hvalid.ctx) γt hdag_eq hno_ni _ cl_raw h_snd_eq)
              unfold MainBackClosureSpec
              iintro %_TermPost' %a_in %Ψ_back Hpool_b Hmain_in Hk_back
              have hret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
              have hret_proj : retCur.projMutBinds (.free 0) = [] := rfl
              have hret_nest : retCur.nestedMutBinds (.free 0) = [] := rfl
              have hret_nproj : retCur.nestedProjMutBinds (.free 0) = [] := rfl
              have hmi : mainInSlotTysAt info (.free 0) = [.typeVar 0] := by
                rw [hinfo_eq, hsig]; exact boxDerefMut_mainInSlotTys
              have hmo : mainOutSlotTysAt info (.free 0) = [.box (.typeVar 0)] := by
                rw [hinfo_eq, hsig]; exact boxDerefMut_mainOutSlotTys
              have hdir_in : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                rw [hsig]; change (boxDerefMutSig.output.directMutSlotTysAt (.free 0)).length = 1
                rw [boxDerefMut_directIn]; rfl
              have hproj_in : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                rw [hsig]; change (boxDerefMutSig.output.projMutSlotTysAt (.free 0)).length = 0
                rw [boxDerefMut_projIn]; rfl
              have hprojOrig_in : info.sig.output.projMutOrigAdtTysAt (.free 0) = [] := by
                rw [hsig]; change boxDerefMutSig.output.projMutOrigAdtTysAt (.free 0) = []
                unfold boxDerefMutSig; dsimp only; rw [SymTy.projMutOrigAdtTysAt.eq_def]
              have hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                rw [hsig]; change (boxDerefMutSig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1
                rw [boxDerefMut_directOut]; rfl
              have hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                rw [hsig]; change (boxDerefMutSig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0
                rw [boxDerefMut_projOut]; rfl
              have hprojOrig_out : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] := by
                rw [hsig]; change boxDerefMutSig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = []
                unfold boxDerefMutSig; dsimp only [List.flatMap, List.map, List.flatten]
                rw [SymTy.projMutOrigAdtTysAt.eq_def]; rfl
              have hu_in :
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
                    OwnMutBindPlace hvalid.env hvalid.ctx hvalid.bridge γt b_ret (.typeVar 0)
                      (cast (by rw [hmi]; rfl) a_in) (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                rw [hdir_in, hproj_in, hprojOrig_in, hno_ni, hret_mut, hret_proj, hret_nest, hret_nproj,
                  unpackRightProd_singleton hvalid.ctx hmi a_in]
                dsimp only [OwnMainSlotTuple, List.take, List.drop, OwnMutBindSlotsExact]
                iintro ⟨⟨Hp, _⟩, _⟩
                iexact Hp
              let a_t : hvalid.ctx.carrier (.typeVar 0) := cast (by rw [hmi]; rfl) a_in
              icases hu_in $$ Hmain_in with Hpl_t
              irevert Hpl_t
              rw [ownMutBindPlace_typeVar0 _ _ _ _ _ H_T hres_T rfl]
              iintro Hpl_t
              icases Hpl_t with ⟨%v_in', %a_hi', %⟨_, hrel'⟩, _, Hown_t', _⟩
              irevert Hown_t'; dsimp only [b_ret]; iintro Hown_t'
              ihave Hbx' := Hwand $$ %a_hi' %v_in' Hown_t'
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType, PolyTyCtx.carrier_box]) a_t
              have h_AB : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
                  rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) := by
                rw [hmi]; dsimp only [List.map, rightProdType]
                unfold PolyTyCtx.carrier; rw [hadt, evalHiCarrier_typeVar_adt hnt]
              have h_CD : hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
                  rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) := by
                rw [hmo]; dsimp only [List.map, rightProdType]
                unfold PolyTyCtx.carrier; rw [hadt, evalHiCarrier_box_adt, evalHiCarrier_typeVar_adt hnt]
              have hcl_eq : cl_raw a_in = pure a_out := by
                dsimp only [cl_raw]
                rw [cast_fun_pure_app h_AB h_CD]
                rw [cast_itree_eq_pure _ h_CD]
                refine congrArg _root_.Pure.pure ?_
                exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
              irevert Hk_back; rw [hcl_eq, wpWith_pure]; iintro Hψ_fupd
              imod Hψ_fupd with Hψ_back
              imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_back]
              · rw [unpackRightProd_singleton hvalid.ctx hmo a_out]
                dsimp only [OwnMainSlotTuple]
                rw [hdir_out, hproj_out, hprojOrig_out, hno_ni, hmut_eq, hproj_b_eq, hnest_eq, hnproj_b_eq]
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
                dsimp only [List.take, List.drop, OwnMutBindSlotsExact, OwnProjAdtSlotsExact,
                  OwnNestedMutSlotsExact]
                isplitl [Hbx']
                · isplitl [Hbx']
                  · have h_cast_box :
                        cast (by rw [hmo]; rfl) a_out =
                          cast (hvalid.ctx.carrier_box (.typeVar 0)).symm a_t := by
                      dsimp only [a_out]
                      rw [cast_cast]
                    rw [h_cast_box]
                    iapply (ownMutBindPlace_box_typeVar_of_boxHiTyRel hvalid.env hvalid.ctx hvalid.bridge γt
                      H_T hsized hres_T hres_bx b her_b hb_b hal_b p_heap v_in' a_t a_hi' hrel')
                    isplitr; · iexact Haddr_b
                    isplitl [Hbx']; · iapply boxHiTyRel_ownHiPlace_ent; iexact Hbx'
                    iexact Hinb_b
                  · itrivial
                · isplitr; · itrivial
                  isplitr; · itrivial
                  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
              · iexact Hψ_back
            · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                rw [hact_eq]; intro r hr; simp at hr; subst hr; exact hcomp_eq))
              rw [hact_eq]
              iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _
              rw [hshr_eq]
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr
              itrivial
          · iexact Hpool'

/-- Package `<Box<T, Global> as Deref>::deref` as an `ExternFunCharon`. -/
noncomputable def mkBoxDerefExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (hne : ρ ≠ .erased)
    (hsigIn : info.sig.inputs = [.ref ρ (.box (.typeVar 0)) .Shared])
    (hsigOut : info.sig.output = .ref ρ (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            ∃ argLoc, mfn.args = [argLoc]⌝ -∗
          ∀ (p_b : MrPlace) (q : Qp) (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal)
            (Ψ : H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn
              (boxDerefShrLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
                (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
                (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b q x w u_box Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_ : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (argLoc : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [argLoc]) :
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
  fModel    := boxDerefShrPolyITreeModel info hinf ρ hsigIn hsigOut hnoMut hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, argLoc, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (boxDerefShr_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hne
      hsigIn hsigOut hnoMut hact hnt hadt hres_T hsized binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %fnName %mfn %H_T %hsized []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hres_T, argLoc, hargs_fn⟩

/-- Package `<Box<T, Global> as DerefMut>::deref_mut` as an `ExternFunCharon`. -/
noncomputable def mkBoxDerefMutExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.box (.typeVar 0)) .Mut],
      output := .ref (.free 0) (.typeVar 0) .Mut,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            ∃ argLoc, mfn.args = [argLoc]⌝ -∗
          ∀ (p_b : MrPlace) (x : H_T.HiTy)
            (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) H_T.HiTy)) → IProp GF),
            lfn_wp pc TermPost mfn
              (boxDerefMutLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
                (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
                (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b x Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_ : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (argLoc : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [argLoc]) :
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
  fModel    := boxDerefMutPolyITreeModel info hinf hsig hinfo_eq hnt
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, argLoc, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (boxDerefMut_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsig hinfo_eq
      hnt hadt hres_T hsized binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %fnName %mfn %H_T %hsized []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, hres_T, argLoc, hargs_fn⟩

end BoxDerefSection

/-! ## Section 5: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx T}
    (boxPointee : PointeeInfo) (boxTy innerTy : _root_.MiniRust.Ty) (p_b : MrPlace) :
    shallowBoxDropFnSpec (GF := GF) pc boxPointee boxTy innerTy p_b =
      shallowBoxDropCoreSpec pc boxPointee boxTy innerTy p_b :=
  shallowBoxDropFnSpec_eq_coreSpec boxPointee boxTy innerTy p_b

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_b : MrPlace) (x : H_T.HiTy) (Ψ : Unit → IProp GF) :
    lfn_spec pc TermPost func (boxDropGlueBoxHiTyRelSpec H_T hsized (.Raw .None) MSpecs TermPost p_b x Ψ) ⊢@{IProp GF}
      lfn_spec pc TermPost func (dropGlueFnSpec pc MSpecs TermPost (boxHiTyRel H_T hsized) .None p_b x Ψ) :=
  dropGlueFnSpec_of_boxHiTyRelCoreSpec H_T hsized MSpecs TermPost func p_b x Ψ

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.typeVar 0])
    (hsigOut : info.sig.output = .box (.typeVar 0))
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hactNil : info.sig.activeRegions = [])
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    {sz : Size} {al : Align}
    (hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hlay_ctx : hvalid.ctx.layouts ⟨0, hnt⟩ = boxRustLayoutOfSized sz al)
    (hvl : validNonZstBoxLayout (boxRustLayoutOfSized sz al) = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) :
    (∀ (x : H_T.HiTy) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (boxNewBoxHiTyRelSpec H_T hsized MSpecs TermPost x (boxRustLayoutOfSized sz al) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (boxNewPolyITreeModel info hinf hsigIn hsigOut hnoMut hnt) binds hadt) :=
  boxNew_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hsigIn hsigOut hnoMut
    hactNil hnt hadt hres_T hsized hlay_el hlay_ctx hvl binds func

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    {ρ : RegionVar} (hne : ρ ≠ .erased)
    (hsigIn : info.sig.inputs = [.ref ρ (.box (.typeVar 0)) .Shared])
    (hsigOut : info.sig.output = .ref ρ (.typeVar 0) .Shared)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ argLoc, func.args = [argLoc]) :
    (∀ (p_b : MrPlace) (q : Qp) (x : H_T.HiTy) (w : H_T.ShrWit) (u_box : LLBCVal)
        (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func
        (boxDerefShrLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
          (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
          (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b q x w u_box Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (boxDerefShrPolyITreeModel info hinf ρ hsigIn hsigOut hnoMut hnt) binds hadt) :=
  boxDerefShr_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf hne hsigIn hsigOut
    hnoMut hact hnt hadt hres_T hsized binds func hargs_fn

private noncomputable def boxDerefMutCharonSanity {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (info : InferredSigSlots) (hinf : inferSigSlots? krate 64 fd = some info)
    (hsig : info.sig = {
      regions := [.free 0],
      inputs := [.ref (.free 0) (.box (.typeVar 0)) .Mut],
      output := .ref (.free 0) (.typeVar 0) .Mut,
      outlives := [] })
    (hinfo_eq : info = inferSigSlots info.sig) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function) (H_T : HiTyRel T GF Eff pc)
          (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T ∧
            ∃ argLoc, mfn.args = [argLoc]⌝ -∗
          ∀ (p_b : MrPlace) (x : H_T.HiTy)
            (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) H_T.HiTy)) → IProp GF),
            lfn_wp pc TermPost mfn
              (boxDerefMutLFnSpec H_T (boxSemTyInterp pc H_T.semInterp hsized)
                (boxSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)
                (boxHiTyRel H_T hsized).semInterp.resolvedTy.pointee MSpecs TermPost p_b x Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (_hinst : fnEnv.instValid hvalid)
        (_hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        ∃ (H_T : HiTyRel T GF Eff pc) (_ : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (argLoc : LocalName),
          hvalid.env.resolve? (.typeVar 0) = some H_T ∧ mfn.args = [argLoc]) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkBoxDerefMutExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind (fun _ _ _ => none) 64 {}
    info hinf hsig hinfo_eq hnt hCore hResolved

end SanityCanaries

end Aeneas.Stdlib
