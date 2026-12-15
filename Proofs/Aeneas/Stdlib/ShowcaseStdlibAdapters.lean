/-
  Wave-5B Showcase Stdlib Adapters & Shared `PrintE` Harness
  (`Aeneas.Stdlib.ShowcaseStdlibAdapters`).

  Closes cross-wave stdlib seams ahead of `M80..M83` atop locked `.olean`s:
  - **Section 1 (`Vec::new` & `Vec::len` `ExternFunCharon`)**:
    `mkVecNewExternFunCharon` and `mkVecLenExternFunCharon` lifting
    `VecCoreWPCore.{lfn_spec_vecNew, lfn_spec_vecLen}` into `OwnStateSpecs.ExternFunCharon`.
  - **Section 2 (`SpinMutexGuardWP` ↔ `OwnStateSpecs` Adapters & Mode-2 `'static` `SpinMutex::lock`)**:
    `SmgOpaqueBorrowAdtSpec.toOpaqueBorrowAdtSpec`, `SmgExternFunSpec.toExternFunCharon`
    (for `hnoMut = false` `SmgExternFunSpec`s such as `SpinMutexGuard::deref`),
    `mkSpinMutexGuardDerefMutExternFunCharon`, and `mkSpinMutexLockStaticMode2Entry` / `_sound`.
  - **Section 3 (`PrintE` + `minirust_print(x: u64)` Harness)**:
    `printMagicSpecs` (`MagicSpecs.ofHoare` over `output_is`), `wpWith_printStdout`, and
    `mkMinirustPrintExternFunCharon`.
-/
import Proofs.Aeneas.Stdlib.VecPopIndexDropWP
import Proofs.Aeneas.Stdlib.VecCoreWPCore
import Proofs.Aeneas.Stdlib.SpinMutexGuardWP
import Proofs.Aeneas.Std.AeneasStdBridge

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

/-! ## Shared Helpers -/

section AdapterHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x; unfold PolyTyCtx.carrier; rw [hadt]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple; rw [hinf]; dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (adp_carrier_adtMap_eq hvalid hadt)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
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
  have hc := congrFun (adp_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_evalHiCarrier_ref {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_evalHiCarrier_typeVar {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {vid : TypeVarId} (h : vid < fd.generics.numTypes) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar vid) adtMap = tyCarriers ⟨vid, h⟩ := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_evalHiCarrier_uint {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (uty : UIntTy) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.scalar (.Integer (.Unsigned uty))) adtMap =
      UScalar 64 uty := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_evalHiCarrier_unit {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts .unit adtMap = Unit := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
  simp only [List.attach_nil, List.map_nil, rightProdType]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_itree_cast_pure {E : _root_.ITree.Effect.{0}} {α β : Type}
    (h : α = β) (a : α) :
    cast (congrArg (_root_.ITree.ITree E) h) (Pure.pure a) = Pure.pure (cast h a) := by
  subst h; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_itree_cast_pure_any {E : _root_.ITree.Effect.{0}} {α β : Type}
    (h_it : _root_.ITree.ITree E α = _root_.ITree.ITree E β) (h : α = β) (a : α) :
    cast h_it (Pure.pure a) = Pure.pure (cast h a) := by
  subst h; rfl

omit [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_wpWith_cast_eq {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α β : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h2 : α = β) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h1 t) Ψ = wpWith MSpecs M TermPost t (fun a => Ψ (cast h2 a)) := by
  subst h2; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_ownCallRet_borrowFree_intro {krate : Crate} {fd : FunDecl}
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

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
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

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_ownCallRetAndBacks_true {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId)
    (hmut : info.sig.hasNonStaticMutSignature = true)
    (a_ret : ctx.carrier info.sig.output)
    (bk : BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap)
    (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hmut]) (a_ret, bk)) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt bk ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · simp [cast_cast]
  · rename_i hf; rw [hmut] at hf; cases hf

private theorem adp_lfn_wp_mono (TermPost : TerminationInfo → IProp GF)
    (mfn : Function) (S₁ S₂ : LFnSpec GF)
    (hPre : ∀ γt args, S₂.Pre γt args ⊢@{IProp GF} S₁.Pre γt args)
    (hPost : ∀ γt rv, S₁.Post γt rv ⊢@{IProp GF} S₂.Post γt rv) :
    lfn_wp pc TermPost mfn S₁ ⊢@{IProp GF} lfn_wp pc TermPost mfn S₂ := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; · { iapply (hPre γt args); iexact Hpre }; iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iapply Hcont $$ %rv %cth [] [Hpost Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · { iapply (hPost γt rv); iexact Hpost }; iexact Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem adp_extract_ptr_meta_nz_of_frame_args1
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
    · dsimp only; iintro ⟨_, %hnone, _⟩; exact False.elim hnone
  icases h_meta_nz $$ Hv with %hm
  isplitr; · ipureintro; exact hm
  · isplitl [Htok Hpts']
    · iunfold live_frame_arg_pts; iexists id, sz, al, cty
      isplitr; · ipureintro; exact hp
      iframe Htok Hpts'
    · iexact Hnil

end AdapterHelpers

/-! ## Section 1: `Vec<T, Global>::new` & `Vec<T, Global>::len` `ExternFunCharon` Packagers (Seam 2) -/

section VecNewAndLenAdapters

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Projection-only `ValidHiInst` resolution bundle for `Vec<T, Global>::new` & `Vec<T, Global>::len`. -/
structure VecCoreInstResolved {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel X86_64 GF Eff pc
  H_vec    : HiTyRel X86_64 GF Eff pc
  hres_T   : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec : hvalid.env.resolve? vecTy = some H_vec
  elemSz   : Size
  elemAl   : Align
  vecSem   : SemTyInterp X86_64 GF pc
  br       : VecSemBridge pc vecSem
  hZst     : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec   : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl    : Align
  hlay_vec : vecSem.resolvedTy.ty.layout? X86_64 = some (.Sized ((Target.ptrSize X86_64).mulNat 3) vecAl)
  hbr_vec  : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
    (by
      have htv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
        unfold PolyTyCtx.carrier; rw [hadt, adp_evalHiCarrier_typeVar hnt]
      rw [htv]; unfold PolyTyCtx.carrier; rw [hadt]
      exact hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_vec_ownCallArgs_0 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv X86_64 GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds X86_64 GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (hinp : info.sig.inputs = []) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF} ⌜args = []⌝ := by
  unfold OwnCallArgs
  have hunp : unpackRightProd ctx info.sig.inputs binds.a_args = [] := by
    have h1 : ∀ (ins : List SymTy), ins = [] → ∀ (v : rightProdType (ins.map ctx.carrier)),
        unpackRightProd ctx ins v = [] := by
      rintro _ rfl _; rfl
    exact h1 info.sig.inputs hinp binds.a_args
  rw [hunp]; dsimp only
  cases args with
  | nil => iintro _; ipureintro; rfl
  | cons hd tl =>
    have hcore : ownCallValListCore env ctx bridge opaqueSpec γt 32 false info.sig.inputs [] (hd :: tl) binds.toCursor =
        iprop(⌜False⌝) := by
      rw [hinp, ownCallValListCore.eq_def]
    rw [hcore]; iintro ⟨_, %hf⟩; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_vec_ownCallArgs_1_shr {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv X86_64 GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds X86_64 GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (ρ : RegionVar) (vecTy : SymTy) (hsigIn : info.sig.inputs = [.ref ρ vecTy .Shared])
    (hvec_nobor : vecTy.hasBorrows = false) {H_vec : HiTyRel X86_64 GF Eff pc}
    (hres_vec : env.resolve? vecTy = some H_vec) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (b : ShrPlaceBind X86_64 GF Eff pc) (hH : b.H_in = H_vec),
        ⌜args = [(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee))] ∧
          binds.shrBinds ρ = [b] ∧ binds.compoundShrBinds ρ = [] ∧ b.place.aligned = true ∧
          bridge.rel vecTy H_vec hres_vec
            (cast (ctx.carrier_ref ρ vecTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))
            (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗
        PlaceInboundsFor b.H_in b.place := by
  unfold OwnCallArgs
  let a₀ : ctx.carrier (.ref ρ vecTy .Shared) := cast (by rw [hsigIn]; rfl) binds.a_args
  have hunp : unpackRightProd ctx info.sig.inputs binds.a_args = [⟨.ref ρ vecTy .Shared, a₀⟩] := by
    have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ vecTy .Shared]) (v : rightProdType (ins.map ctx.carrier)),
        unpackRightProd ctx ins v = [⟨.ref ρ vecTy .Shared, cast (by rw [h]; rfl) v⟩] := by
      rintro _ rfl v; rfl
    exact h1 info.sig.inputs hsigIn binds.a_args
  rw [hunp]; dsimp only
  have hpop_eq :
      popCallValListBindsVal ctx opaqueSpec γt false info.sig.inputs [⟨.ref ρ vecTy .Shared, a₀⟩] binds.toCursor =
        let (ob, cur₁) := popCallShrBind binds.toCursor ρ
        (ob.isSome, cur₁) := by
    have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ vecTy .Shared])
        (as' : List (Σ τ : SymTy, ctx.carrier τ)),
        HEq as' ([⟨.ref ρ vecTy .Shared, a₀⟩] : List (Σ τ : SymTy, ctx.carrier τ)) →
        popCallValListBindsVal ctx opaqueSpec γt false ins as' binds.toCursor =
        popCallValListBindsVal ctx opaqueSpec γt false [.ref ρ vecTy .Shared] [⟨.ref ρ vecTy .Shared, a₀⟩] binds.toCursor := by
      rintro _ rfl _ he; cases he; rfl
    rw [h1 info.sig.inputs hsigIn [⟨.ref ρ vecTy .Shared, a₀⟩] HEq.rfl]
    rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
    rw [popCallValBindsVal.eq_def]
    simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hvec_nobor, Bool.not_false]
    cases popCallShrBind binds.toCursor ρ with | mk ob cur₁ =>
    rw [popCallValListBindsVal.eq_def]; simp [Bool.and_true]
  have hlist_eq :
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false info.sig.inputs
          [⟨.ref ρ vecTy .Shared, a₀⟩] args binds.toCursor =
        ownCallValListCore env ctx bridge opaqueSpec γt 32 false [.ref ρ vecTy .Shared]
          [⟨.ref ρ vecTy .Shared, a₀⟩] args binds.toCursor := by
    have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ vecTy .Shared]),
        ownCallValListCore env ctx bridge opaqueSpec γt 32 false ins [⟨.ref ρ vecTy .Shared, a₀⟩] args binds.toCursor =
        ownCallValListCore env ctx bridge opaqueSpec γt 32 false [.ref ρ vecTy .Shared] [⟨.ref ρ vecTy .Shared, a₀⟩] args binds.toCursor := by
      rintro _ rfl; rfl
    exact h1 info.sig.inputs hsigIn
  rw [hpop_eq, hlist_eq]
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none => dsimp only; iintro ⟨%⟨hbad, _⟩, _⟩; exact False.elim (by cases hbad)
    | some b =>
      dsimp only
      cases args with
      | nil =>
        rw [ownCallValListCore.eq_def]
        iintro ⟨_, %hf⟩; exact False.elim hf
      | cons hd tl =>
        cases tl with
        | cons _ _ =>
          rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
          rw [ownCallValListCore.eq_def]
          iintro ⟨_, _, %hf⟩; exact False.elim hf
        | nil =>
          rcases hd with ⟨mv₀, ty₀⟩
          rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
          rw [ownCallValListCore.eq_def]
          rw [ownCallValCore.eq_def]
          simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hvec_nobor, Bool.not_false, hpop]
          split
          · rename_i hnone; rw [hres_vec] at hnone; cases hnone
          · rename_i H' h'
            have hH' : H' = H_vec := by rw [hres_vec] at h'; cases h'; rfl
            subst hH'
            iintro ⟨%⟨_, hrem⟩, ⟨%hH, %⟨hmv, hty, hal, _, _, hrel⟩, #Haddr, Hshr, #Hinb⟩, _⟩
            have hshr_eq : binds.shrBinds ρ = [b] := by
              unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
              cases hl : binds.shrBinds ρ with
              | nil => rw [hl] at hpop; cases hpop
              | cons b' tl =>
                rw [hl] at hpop; dsimp only at hpop; injection hpop with hb hcur
                have hrem_r := (hrem ρ).2.2.1; rw [← hcur] at hrem_r
                have htl : tl = [] := by simpa using hrem_r
                cases hb; subst htl; rfl
            have hcomp_eq : binds.compoundShrBinds ρ = [] := by
              have hrem_c := (hrem ρ).2.2.2.1
              unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
              cases hl : binds.shrBinds ρ <;> rw [hl] at hpop <;> cases hpop; exact hrem_c
            subst hmv; subst hty
            iexists b, hH
            isplitr
            · ipureintro; exact ⟨rfl, hshr_eq, hcomp_eq, hal, hrel⟩
            · isplitr; · iexact Haddr
              isplitl [Hshr]; · iexact Hshr
              iexact Hinb

/-- Polymorphic Layer-1 `ITree` model for `Vec<T, Global>::new() -> Vec<T, Global>`. -/
noncomputable def vecNewPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (hsigOut : info.sig.output = vecTy) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts _param =>
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        hvec_car tyCarriers constVals layouts dicts])
      (Pure.pure ([] : List (tyCarriers ⟨0, hnt⟩)) :
        _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt⟩)))

/-- Lift `VecCoreBaseWPCore.vecNewLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem vecNew_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = vecTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel X86_64 GF Eff pc}
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)))
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (hbr_vec : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
      hres_T hres_vec hcar_vec hHi_vec)
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    lfn_wp pc TermPost func (vecNewLFnSpec H_T elemSz elemAl vecSem br hZst) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecNewPolyITreeModel info hinf vecTy hsigOut hnoMut hnt hvec_car)
          binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (adp_vec_ownCallArgs_0 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args hsigIn) $$
    HownArgs with %hargs_eq
  subst hargs_eq
  have hT0 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, hvec_car]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (adp_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  have hnil_it :
      cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (vecNewPolyITreeModel info hinf vecTy hsigOut hnoMut hnt hvec_car
          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
      Pure.pure (cast (hT0.trans hT_out) ([] : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) := by
    unfold vecNewPolyITreeModel
    rw [adp_itree_cast_pure hT0, adp_itree_cast_pure hT_out]
    refine congrArg Pure.pure ?_; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq (hT0.trans hT_out) _).symm)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (vecNewPolyITreeModel info hinf vecTy hsigOut hnoMut hnt hvec_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost
        (Pure.pure (cast (hT0.trans hT_out) ([] : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) binds.Ψ := by
    dsimp only; rw [hnil_it]
  irevert Hwp; rw [hwp_eq, wpWith_pure]; iintro Hwp
  iapply threadWP_fupd; imod Hwp with Hψ; imodintro
  iapply Hcore $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([] : SpecList (MrValue × _root_.MiniRust.Ty)) %callee_ret_ty [] [Hpool_u Hpool] Hret Hargs Hdst [Hcont Hψ]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold vecNewLFnSpec; isplitr; · ipureintro; rfl
      iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold vecNewLFnSpec at Hpost
    icases Hpost with ⟨Hown_nil, Hpool_u'⟩
    let res_val := cast (hT0.trans hT_out) ([] : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_nil Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor X86_64 GF Eff pc), ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        rw [adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
        let res_vec : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
        isplitl [Hown_nil]
        · have hcar_tv : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier (.typeVar 0) := by
            unfold PolyTyCtx.carrier; rw [hadt, adp_evalHiCarrier_typeVar hnt]
          have hnil_eq :
              cast hcar_vec (cast (by rw [hsigOut]) res_vec) = ([] : List (hvalid.ctx.carrier (.typeVar 0))) := by
            have h1 : ∀ {α β : Type} (h : α = β), cast (congrArg List h) ([] : List α) = ([] : List β) := by
              rintro _ _ rfl; rfl
            rw [← h1 hcar_tv]; apply eq_of_heq
            exact (cast_heq hcar_vec _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq (hT0.trans hT_out) _).trans (cast_heq (congrArg List hcar_tv) _).symm)))
          have hhi_nil : cast hHi_vec (cast hHi_vec.symm ([] : List H_T.HiTy)) = [] := by
            rw [cast_cast, cast_eq]
          have hrel_nil : hvalid.bridge.rel vecTy H_vec hres_vec (cast (by rw [hsigOut]) res_vec)
              (cast hHi_vec.symm ([] : List H_T.HiTy)) := by
            apply (hbr_vec _ _).mpr; rw [hnil_eq, hhi_nil]; exact .nil
          have hown_conv :
              (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ⊢@{IProp GF}
                H_vec.hiOwnVal γt (cast hHi_vec.symm ([] : List H_T.HiTy)) rv := by
            subst hH_vec; exact BI.entails_refl
          iapply (adp_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
            res_vec rv vecTy hsigOut hvec_nobor hres_vec (cast hHi_vec.symm ([] : List H_T.HiTy)) hrel_nil)
          iapply hown_conv; iexact Hown_nil
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Package `Vec<T, Global>::new() -> Vec<T, Global>` as an `ExternFunCharon`. -/
noncomputable def mkVecNewExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (hsigIn : info.sig.inputs = []) (hsigOut : info.sig.output = vecTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecCoreInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some rw.H_T ∧
            hvalid.env.resolve? vecTy = some rw.H_vec⌝ -∗
          lfn_wp pc TermPost mfn (vecNewLFnSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecCoreInstResolved vecTy hnt hvec_car hvalid hadt) :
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
  fModel    := vecNewPolyITreeModel info hinf vecTy hsigOut hnoMut hnt hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by
      have htv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
        unfold PolyTyCtx.carrier; rw [hadt, adp_evalHiCarrier_typeVar hnt]
      rw [htv]; unfold PolyTyCtx.carrier; rw [hadt]
      exact hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    iapply (vecNew_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf vecTy hsigIn hsigOut hnoMut hact
      hvec_nobor hnt hadt hvec_car rw.hres_T rw.hres_vec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst rw.hH_vec
      hcar_vec (by rw [rw.hH_vec]; rfl) rw.hbr_vec binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_vec⟩

/-- Polymorphic Layer-1 `ITree` model for `Vec<T, Global>::len(&self) -> usize` via `vec_len_itree`. -/
noncomputable def vecLenPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ vecTy .Shared])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .Usize)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let xs : List (tyCarriers ⟨0, hnt⟩) := cast (hvec_car tyCarriers constVals layouts dicts)
      (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, adp_evalHiCarrier_ref]) param)
    cast (by
      simp only [ReturnAndBackTuple, hinf, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut,
        adp_evalHiCarrier_uint])
      (vec_len_itree (Eff := Eff) xs)

/-- Lift `VecCoreBaseWPCore.vecLenLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec`. -/
theorem vecLen_aeneasPolyFnSpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ vecTy .Shared])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .Usize)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    {H_T H_vec : HiTyRel X86_64 GF Eff pc}
    (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hres_vec : hvalid.env.resolve? vecTy = some H_vec)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hH_vec : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst)
    (vecAl : Align) (hlay_vec : vecSem.resolvedTy.ty.layout? X86_64 = some (.Sized ⟨24⟩ vecAl))
    (hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)))
    (hHi_vec : H_vec.HiTy = List H_T.HiTy)
    (hbr_vec : VecPopIdxBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec
      hres_T hres_vec hcar_vec hHi_vec)
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ a0, func.args = [a0])
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal),
      lfn_wp pc TermPost func
        (vecLenLFnSpec H_T elemSz elemAl vecSem br hZst
          (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee) q p_vec xs ws u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecLenPolyITreeModel info hinf ρ vecTy hsigIn hsigOut hnoMut hnt hvec_car)
          binds hadt opaqueSpec) := by
  obtain ⟨a0, hfa0⟩ := hargs_fn
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (adp_vec_ownCallArgs_1_shr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      ρ vecTy hsigIn hvec_nobor hres_vec) $$ HownArgs with
    ⟨%b, %hH_b, %⟨hargs_eq, hshr_eq, hcomp_eq, hal_b, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
  subst hargs_eq
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, tl⟩⟩
  · have hlen := hp.2.2.2.2.2.2.2.2.2.1; simp at hlen
  · have hargs_to :
        live_frame_args_pts (GF := GF) X86_64 pc.env callee_fr func.args [p0]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee))] =
        live_frame_args_pts (GF := GF) X86_64 pc.env callee_fr [a0] [p0]
          [(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee))] := by
      rw [hfa0]
    irevert Hargs; rw [hargs_to]; iintro Hargs
    have hmk_vec : H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
      have hl := H_vec.semInterp.tyWf.layout_eq
      have hl2 : H_vec.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized ⟨24⟩ vecAl) := by
        rw [hH_vec]; exact hlay_vec
      rw [hl2] at hl; injection hl with hl'; rw [← hl']; rfl
    icases (adp_extract_ptr_meta_nz_of_frame_args1 .Immutable H_vec.semInterp.resolvedTy.pointee
        hmk_vec callee_fr a0 p0 b.place) $$ Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
    irevert Hargs; rw [← hargs_to]; iintro Hargs
    let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) :=
      cast hcar_vec (cast (hvalid.ctx.carrier_ref ρ vecTy .Shared) (cast (by rw [hsigIn]; rfl) binds.a_args))
    let xs_hi : List H_T.HiTy := cast hHi_vec (hH_b ▸ b.a_hi)
    have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T) xs_l1_tv xs_hi :=
      (hbr_vec _ _).mp hrel_b
    have hlen_xs : xs_l1_tv.length = xs_hi.length := List.Forall₂.length_eq hrel_f2
    let ws_hi : List (LLBCVal × H_T.ShrWit) := cast (by rw [hH_b, hH_vec]; rfl) b.w
    have ha_hi_heq : HEq b.a_hi xs_hi := by
      dsimp only [xs_hi]
      refine HEq.trans ?_ (cast_heq hHi_vec (hH_b ▸ b.a_hi)).symm
      cases hH_b; exact .rfl
    have Hshr_vec : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs_hi ws_hi b.u := by
      have : ∀ (H₁ H₂ : HiTyRel X86_64 GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy) (w : H₁.ShrWit)
          (a' : H₂.HiTy) (w' : H₂.ShrWit), HEq a a' → HEq w w' →
          H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF} H₂.shrHiPlace γt b.q b.place a' w' b.u := by
        rintro _ _ rfl _ _ _ _ ha hw; cases eq_of_heq ha; cases eq_of_heq hw; exact BI.entails_refl
      exact this b.H_in (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) (hH_b.trans hH_vec)
        b.a_hi b.w xs_hi ws_hi ha_hi_heq
        (by dsimp only [ws_hi]; exact (cast_heq _ _).symm)
    icases Hshr_vec $$ Hshr_b with Hshr_vec
    have Hinb_vec : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds X86_64 b.place ⟨24⟩ := by
      rw [hH_b, hH_vec]
      exact placeInboundsFor_vecHiTyRelWithSem_wp H_T elemSz elemAl vecSem br hZst vecAl hlay_vec b.place
    icases Hinb_vec $$ Hinb_b with #Hinb_vec
    ihave Hc := Hcore $$ %b.q %b.place %xs_hi %ws_hi %b.u
    irevert Hc; try unfold lfn_wp live_fn_wp
    iintro Hc
    iapply Hc $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %([p0]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable H_vec.semInterp.resolvedTy.pointee))])
      %callee_ret_ty [] [Hpool_u Hshr_vec Hpool] Hret Hargs Hdst [Hcont Hwp]
    · ipureintro; exact hp
    · isplitr [Hpool]
      · unfold vecLenLFnSpec
        isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
        iframe Hpool_u Hshr_vec Hinb_vec
      · iexact Hpool
    · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
      iunfold vecLenLFnSpec at Hpost
      icases Hpost with ⟨%n, %⟨hrv, hn_toNat, hn_val⟩, Hpool_u', Hshr_vec', _⟩
      have hlt_hi : xs_hi.length < 2^64 := by rw [← hn_toNat]; exact n.bv.isLt
      have hlt_l1 : xs_l1_tv.length < 2^64 := by rw [hlen_xs]; exact hlt_hi
      have hT0 : Usize64 =
          ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
        simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, adp_evalHiCarrier_uint]
      have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only
        have hc := congrFun (adp_carrier_adtMap_eq hvalid hadt) info.sig.output
        unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
      let res_val := cast (hT0.trans hT_out) (usize64OfNat xs_l1_tv.length hlt_l1)
      have hit_eq :
          cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (vecLenPolyITreeModel info hinf ρ vecTy hsigIn hsigOut hnoMut hnt hvec_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
          Pure.pure res_val := by
        unfold vecLenPolyITreeModel; dsimp only
        let xs_arg := cast (hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, adp_evalHiCarrier_ref])
            (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))
        have hxs_heq : HEq xs_arg xs_l1_tv := by
          dsimp only [xs_arg, xs_l1_tv]
          exact ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).trans
            ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))).symm
        have hlen_eq_l1 : xs_arg.length = xs_l1_tv.length := by
          have hcar_tv : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier (.typeVar 0) := by
            unfold PolyTyCtx.carrier; rw [hadt, adp_evalHiCarrier_typeVar hnt]
          have : ∀ {α β : Type} (h : α = β) (l₁ : List α) (l₂ : List β), HEq l₁ l₂ → l₁.length = l₂.length := by
            rintro _ _ rfl _ _ he; cases he; rfl
          exact this hcar_tv _ _ hxs_heq
        have hlt_arg : xs_arg.length < 2^64 := by rw [hlen_eq_l1]; exact hlt_l1
        have h_vlen : vec_len_itree (Eff := Eff) xs_arg = Pure.pure (usize64OfNat xs_arg.length hlt_arg) :=
          vec_len_itree_ok hlt_arg
        dsimp only [xs_arg] at h_vlen
        rw [h_vlen, adp_itree_cast_pure_any _ hT0, adp_itree_cast_pure_any _ hT_out]
        refine congrArg Pure.pure ?_; dsimp only [res_val]; apply eq_of_heq
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
        have hus : usize64OfNat xs_arg.length hlt_arg = usize64OfNat xs_l1_tv.length hlt_l1 := by
          simp [hlen_eq_l1]
        rw [hus]; exact (cast_heq (hT0.trans hT_out) _).symm
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            ((fun a_args =>
              cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (vecLenPolyITreeModel info hinf ρ vecTy hsigIn hsigOut hnoMut hnt hvec_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (Pure.pure res_val) binds.Ψ := by
        dsimp only; rw [hit_eq]
      iapply threadWP_fupd
      irevert Hwp; rw [hwp_eq, wpWith_pure]; iintro Hwp
      imod Hwp with Hψ; imodintro
      iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_vec' Hpool'] Hpts
      · ipureintro; exact hjmp
      · isplitr [Hpool']
        · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
          iexists res_val, ({} : CallBindCursor X86_64 GF Eff pc), ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
          isplitl [Hψ]; · iexact Hψ
          isplitl [Hpool_u']; · iexact Hpool_u'
          rw [adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
          let res_us : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
          isplitr [Hshr_vec']
          · let al_u : Align := ⟨(UIntTy.toMiniIntType X86_64 .Usize).size.bytesNat.log2⟩
            have hsz_u := UIntTy.toMiniIntType_validSize_x86_64 .Usize
            have hal_u := UIntTy.toMiniIntType_align?_x86_64 .Usize
            have hres_us : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .Usize))) =
                some (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) := by
              dsimp only [HiTypeEnv.resolve?]
              rw [resolveSymHiTyRel?_uint, resolveUScalarHiTyRel?_x86_64]
            have hus_nb : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by
              simp [SymTy.hasBorrows]
            let n_hi : UScalar ((Target.ptrSize X86_64).bytesNat * 8) .Usize :=
              cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64.symm)
                (usize64OfNat xs_l1_tv.length hlt_l1)
            have hbits_val : n_hi.val = Int.ofNat xs_l1_tv.length := by
              dsimp only [n_hi]
              have hv : ∀ {m k : Nat} (h : m = k) (x : UScalar m .Usize),
                  (cast (congrArg (fun d => UScalar d .Usize) h) x).val = x.val := by
                rintro _ _ rfl _; rfl
              rw [hv hvalid.bridge.hptr64.symm, usize64OfNat_val hlt_l1]
            have hrel_us : hvalid.bridge.rel (.scalar (.Integer (.Unsigned .Usize)))
                (uScalarHiTyRel pc .Usize al_u hsz_u hal_u) hres_us
                (cast (by rw [hsigOut]) res_us) n_hi := by
              rw [hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_us]
              have hc : cast (hvalid.ctx.carrier_uint .Usize) (cast (by rw [hsigOut]) res_us) =
                  usize64OfNat xs_l1_tv.length hlt_l1 := by
                dsimp only [res_us, res_val]; apply eq_of_heq
                exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq (hT0.trans hT_out) _)))
              rw [hc, usize64OfNat_val hlt_l1, hbits_val]
            iapply (adp_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
              res_us rv (.scalar (.Integer (.Unsigned .Usize))) hsigOut hus_nb hres_us n_hi hrel_us)
            iapply (uScalarHiTyRel_hiOwnVal_iff pc .Usize al_u hsz_u hal_u γt n_hi rv).mpr
            ipureintro; rw [hrv, hbits_val, hlen_xs]
          · unfold ShrReturnWands; rw [hact]
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
            iintro Hpool_s _
            have hret_s : ({} : CallBindCursor X86_64 GF Eff pc).shrBinds ρ = [] := rfl
            have hret_c : ({} : CallBindCursor X86_64 GF Eff pc).compoundShrBinds ρ = [] := rfl
            rw [hret_s, hret_c, hshr_eq, hcomp_eq]
            have h_inp_emp : OwnOpaqueShrAdtInputs hvalid.ctx opaqueSpec binds γt ρ = iprop(emp) := by
              unfold OwnOpaqueShrAdtInputs; rw [hcomp_eq]; rfl
            rw [h_inp_emp]; imodintro
            isplitl [Hpool_s]; · iexact Hpool_s
            isplitl [Hshr_vec']
            · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              have Hshr_back :
                  (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt b.q b.place xs_hi ws_hi b.u ⊢@{IProp GF}
                    b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                have : ∀ (H₁ H₂ : HiTyRel X86_64 GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy) (w : H₁.ShrWit)
                    (a' : H₂.HiTy) (w' : H₂.ShrWit), HEq a a' → HEq w w' →
                    H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF} H₂.shrHiPlace γt b.q b.place a' w' b.u := by
                  rintro _ _ rfl _ _ _ _ ha hw; cases eq_of_heq ha; cases eq_of_heq hw; exact BI.entails_refl
                exact this (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) b.H_in (hH_b.trans hH_vec).symm
                  xs_hi ws_hi b.a_hi b.w ha_hi_heq.symm
                  (by dsimp only [ws_hi]; exact (cast_heq _ _))
              iapply Hshr_back; iexact Hshr_vec'
            · isplitr <;> (try iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr) <;> itrivial
        · iexact Hpool'
  · have hlen := hp.2.2.2.2.2.2.2.2.2.1; simp at hlen

/-- Package `Vec<T, Global>::len(&self) -> usize` as an `ExternFunCharon`. -/
noncomputable def mkVecLenExternFunCharon
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (vecTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ vecTy .Shared])
    (hsigOut : info.sig.output = .scalar (.Integer (.Unsigned .Usize)))
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hvec_nobor : vecTy.hasBorrows = false) (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts vecTy adtMap 64 = List (tyCarriers ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecCoreInstResolved vecTy hnt hvec_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some rw.H_T ∧
            hvalid.env.resolve? vecTy = some rw.H_vec⌝ -∗
          ∀ (q : Qp) (p_vec : MrPlace) (xs : List rw.H_T.HiTy) (ws : List (LLBCVal × rw.H_T.ShrWit)) (u : LLBCVal),
            lfn_wp pc TermPost mfn
              (vecLenLFnSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
                (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee) q p_vec xs ws u))
    (hResolved :
      ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecCoreInstResolved vecTy hnt hvec_car hvalid hadt × { a0 : LocalName // mfn.args = [a0] }) :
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
  fModel    := vecLenPolyITreeModel info hinf ρ vecTy hsigIn hsigOut hnoMut hnt hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨a0, hfa0⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by
      have htv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ := by
        unfold PolyTyCtx.carrier; rw [hadt, adp_evalHiCarrier_typeVar hnt]
      rw [htv]; unfold PolyTyCtx.carrier; rw [hadt]
      exact hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
    iapply (vecLen_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf ρ vecTy hsigIn hsigOut hnoMut hact
      hvec_nobor hnt hadt hvec_car rw.hres_T rw.hres_vec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst rw.hH_vec
      rw.vecAl rw.hlay_vec hcar_vec (by rw [rw.hH_vec]; rfl) rw.hbr_vec binds mfn ⟨a0, hfa0⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_vec⟩

end VecNewAndLenAdapters

/-! ## Section 2: `SpinMutexGuardWP` ↔ `OwnStateSpecs` Adapters & `mkSpinMutexLockStaticMode2Entry` (Seam 4) -/

section SpinMutexOwnStateAdapters

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private def compoundBindToTuple6 (b : CompoundShrPlaceBind T) :
    MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy :=
  (b.place, b.loan, b.q, b.mv_in, b.ty_in, b.innerTy)

private def callBindCursorToSmg (c : CallBindCursor T GF Eff pc) :
    SmgCallBindCursor T GF Eff pc where
  mutBinds         := c.mutBinds
  nestedMutBinds   := c.nestedMutBinds
  shrBinds         := c.shrBinds
  compoundShrBinds := fun r => (c.compoundShrBinds r).map compoundBindToTuple6
  projMutBinds     := c.projMutBinds

private def tuple6ToCompoundBind (t : MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy) :
    CompoundShrPlaceBind T where
  place    := t.1
  loan     := t.2.1
  q        := t.2.2.1
  mv_in    := t.2.2.2.1
  ty_in    := t.2.2.2.2.1
  innerTy  := t.2.2.2.2.2
  boxHeap? := none

private def callBindCursorMergeFromSmg (c₀ : CallBindCursor T GF Eff pc)
    (s : SmgCallBindCursor T GF Eff pc) : CallBindCursor T GF Eff pc where
  mutBinds           := s.mutBinds
  nestedMutBinds     := s.nestedMutBinds
  shrBinds           := s.shrBinds
  compoundShrBinds   := fun r => (s.compoundShrBinds r).map tuple6ToCompoundBind
  projMutBinds       := s.projMutBinds
  nestedProjMutBinds := c₀.nestedProjMutBinds

private def callBindCursorOfSmg (s : SmgCallBindCursor T GF Eff pc) :
    CallBindCursor T GF Eff pc where
  mutBinds           := s.mutBinds
  nestedMutBinds     := s.nestedMutBinds
  shrBinds           := s.shrBinds
  compoundShrBinds   := fun r => (s.compoundShrBinds r).map tuple6ToCompoundBind
  projMutBinds       := s.projMutBinds
  nestedProjMutBinds := fun _ => []

private def smgBindsOfOwn {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info) :
    SmgCallBinds T GF Eff pc ctx info where
  a_args           := binds.a_args
  mutBinds         := binds.mutBinds
  nestedMutBinds   := binds.nestedMutBinds
  shrBinds         := binds.shrBinds
  compoundShrBinds := fun r => (binds.compoundShrBinds r).map compoundBindToTuple6
  projMutBinds     := binds.projMutBinds
  Ψ                := binds.Ψ

/-- Convert a `SpinMutexGuardWP.SmgOpaqueBorrowAdtSpec` directly into `OwnStateSpecs.OpaqueBorrowAdtSpec`.
    Rejects non-empty `boxHeap?` in `ownShrAdt?` so `compoundShrPlaceBindRes` reduces to
    `(b.loan ↦addr b.place) ∗ live_place_pts`. Definitionally equal to `smgToOwnOpaqueSpec`. -/
noncomputable def SmgOpaqueBorrowAdtSpec.toOpaqueBorrowAdtSpec
    (s : SmgOpaqueBorrowAdtSpec T GF Eff pc) : OpaqueBorrowAdtSpec T GF Eff pc :=
  smgToOwnOpaqueSpec s

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem toOpaque_ownShrAdt_someBox {krate : Crate} {fd : FunDecl}
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (ρ : RegionVar) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt id rs ts cs trs)) (b : CompoundShrPlaceBind T)
    (cur : CallBindCursor T GF Eff pc) (hbx : b.boxHeap?.isSome = true) :
    smgOp.toOpaqueBorrowAdtSpec.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 b cur =
      some (iprop(⌜False⌝), cur) := by
  change (if b.boxHeap?.isSome then some (iprop(⌜False⌝), cur) else _) = _
  rw [hbx]; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem toOpaque_ownShrAdt_noBox {krate : Crate} {fd : FunDecl}
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (ρ : RegionVar) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt id rs ts cs trs)) (b : CompoundShrPlaceBind T)
    (cur : CallBindCursor T GF Eff pc) (hbx : b.boxHeap?.isSome = false) :
    smgOp.toOpaqueBorrowAdtSpec.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 b cur =
      (smgOp.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 (compoundBindToTuple6 b)
        (callBindCursorToSmg cur)).map (fun (P, s₁) => (P, callBindCursorMergeFromSmg cur s₁)) := by
  change (if b.boxHeap?.isSome then some (iprop(⌜False⌝), cur) else
    (smgOp.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 (compoundBindToTuple6 b)
      (callBindCursorToSmg cur)).map (fun (P, s₁) => (P, callBindCursorMergeFromSmg cur s₁))) = _
  rw [hbx]; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem toOpaque_ownAdt {krate : Crate} {fd : FunDecl}
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt id rs ts cs trs)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) :
    smgOp.toOpaqueBorrowAdtSpec.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur =
      (smgOp.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr
        (callBindCursorToSmg cur)).map (fun (P, s₁) => (P, callBindCursorMergeFromSmg cur s₁)) :=
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem toOpaque_popAdt {krate : Crate} {fd : FunDecl}
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt id rs ts cs trs)) (cur : CallBindCursor T GF Eff pc) :
    smgOp.toOpaqueBorrowAdtSpec.popAdt? ctx id rs ts cs trs a_l1 cur =
      (smgOp.popAdt? ctx id rs ts cs trs a_l1 (callBindCursorToSmg cur)).map
        (callBindCursorMergeFromSmg cur) :=
  rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem callBindCursorToSmg_ofSmg (s : SmgCallBindCursor T GF Eff pc) :
    callBindCursorToSmg (callBindCursorOfSmg s) = s := by
  cases s with
  | mk mb nmb sb csb pmb =>
    dsimp only [callBindCursorToSmg, callBindCursorOfSmg]
    congr 1; funext r
    induction csb r with
    | nil => rfl
    | cons t tl ih =>
      rcases t with ⟨_, _, _, _, _, _⟩
      exact congrArg (_ :: ·) ih

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem callBindCursorMergeFromSmg_ofSmg
    (s₀ s₁ : SmgCallBindCursor T GF Eff pc) :
    callBindCursorMergeFromSmg (callBindCursorOfSmg s₀) s₁ = callBindCursorOfSmg s₁ :=
  rfl

/-- Convenience conversion of `SpinMutexGuardWP.spinMutexOpaqueHooks` to `OwnStateSpecs.OpaqueBorrowAdtSpec`. -/
noncomputable def spinMutexOpaqueHooksToOwn {Val : Type} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hHi_T : H_T.HiTy = Val) (guardId optGuardId : TypeDeclId)
    (decodeGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (useLater : Bool := false) :
    OpaqueBorrowAdtSpec T GF Eff pc :=
  (spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId
    decodeGuard? decodeOptGuard? useLater).toOpaqueBorrowAdtSpec

/-- Structural input-signature shape predicate for adapting `SmgExternFunSpec` (`hnoMut = false`)
    to `OwnStateSpecs.ExternFunCharon`, covering `SpinMutex::{lock, try_lock}` (`'static` or
    borrow-free `&'ρ SpinMutex<T>`) and `SpinMutexGuard::deref` (`&'ρ_g SpinMutexGuard<'a, T>`). -/
def SmgShrInputShape (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) : SymTy → Prop
  | .ref ρ inner .Shared =>
    inner.hasBorrows = false ∨
    ∃ id rs ts cs trs,
      ρ ≠ .erased ∧
      inner = .adt id rs ts cs trs ∧
      (SymTy.adt id rs ts cs trs).canUnfoldShared = false ∧
      (SymTy.adt id rs ts cs trs).hasBorrows = true ∧
      ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) γt a_adt b cur P c₁,
        smgOp.ownShrAdt? ctx γt ρ id rs ts cs trs a_adt b cur = some (P, c₁) →
        c₁.compoundShrBinds = cur.compoundShrBinds ∧
        (P ⊢@{IProp GF} ⌜∃ al, b.2.2.2.2.1.layout? T = some (.Sized (Target.ptrSize T) al)⌝ ∗ P)
  | _ => False

/-- Structural output-signature shape predicate for `SmgExternFunSpec.toExternFunCharon`
    (`&'ρ T` with `T.hasBorrows = false`, any `.adt` handled by `smgOp` or borrow-free, or borrow-free `τ`). -/
def SmgPureOutputShape : SymTy → Prop
  | .ref _ inner .Shared => inner.hasBorrows = false
  | .adt _ _ _ _ _ => True
  | τ => τ.hasBorrows = false

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownCallArgs_to_smg1 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (γt : LLBCThreadId)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (τ₀ : SymTy) (h_in : info.sig.inputs = [τ₀])
    (hIn : SmgShrInputShape T smgOp τ₀) :
    OwnCallArgs env ctx bridge smgOp.toOpaqueBorrowAdtSpec binds γt args ⊢@{IProp GF}
      SmgOwnCallArgs1 env ctx bridge smgOp (smgBindsOfOwn binds) γt args τ₀ h_in := by
  unfold OwnCallArgs SmgOwnCallArgs1
  let a₀ : ctx.carrier τ₀ := cast (by rw [h_in]; rfl) binds.a_args
  have hunp : unpackRightProd ctx info.sig.inputs binds.a_args = [⟨τ₀, a₀⟩] := by
    have h1 : ∀ (ins : List SymTy) (h : ins = [τ₀]) (v : rightProdType (ins.map ctx.carrier)),
        unpackRightProd ctx ins v = [⟨τ₀, cast (by rw [h]; rfl) v⟩] := by
      rintro _ rfl v; rfl
    exact h1 info.sig.inputs h_in binds.a_args
  rw [hunp]; dsimp only
  have hcur_eq : callBindCursorToSmg binds.toCursor = (smgBindsOfOwn binds).toCursor := by
    rfl
  cases τ₀ with
  | ref ρ inner k =>
    cases k with
    | Mut => simp [SmgShrInputShape] at hIn
    | Shared =>
      dsimp only [SmgShrInputShape] at hIn
      rcases hIn with hnb | ⟨id, rs, ts, cs, trs, hne, rfl, hcu, hbor, hSz⟩
      · -- Case 1: `inner.hasBorrows = false`
        have hpop_eq :
            popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false info.sig.inputs
                [⟨.ref ρ inner .Shared, a₀⟩] binds.toCursor =
              let (ob, cur₁) := popCallShrBind binds.toCursor ρ
              (ob.isSome, cur₁) := by
          have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ inner .Shared])
              (as' : List (Σ τ : SymTy, ctx.carrier τ)),
              HEq as' ([⟨.ref ρ inner .Shared, a₀⟩] : List (Σ τ : SymTy, ctx.carrier τ)) →
              popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false ins as' binds.toCursor =
              popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false [.ref ρ inner .Shared] [⟨.ref ρ inner .Shared, a₀⟩] binds.toCursor := by
            rintro _ rfl _ he; cases he; rfl
          rw [h1 info.sig.inputs h_in [⟨.ref ρ inner .Shared, a₀⟩] HEq.rfl]
          rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
          rw [popCallValBindsVal.eq_def]
          simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hnb, Bool.not_false]
          cases popCallShrBind binds.toCursor ρ with | mk ob cur₁ =>
          rw [popCallValListBindsVal.eq_def]; simp [Bool.and_true]
        have hsmg_pop :
            smgPopCallValBindsVal ctx smgOp γt false (.ref ρ inner .Shared) a₀ (smgBindsOfOwn binds).toCursor =
              let (ob, cur₁) := smgPopCallShrBind (smgBindsOfOwn binds).toCursor ρ
              (ob.isSome, cur₁) := by
          rw [smgPopCallValBindsVal.eq_def]; simp [SymTy.hasBorrows, hnb]
        have hlist_eq :
            ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false info.sig.inputs
                [⟨.ref ρ inner .Shared, a₀⟩] args binds.toCursor =
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false [.ref ρ inner .Shared]
                [⟨.ref ρ inner .Shared, a₀⟩] args binds.toCursor := by
          have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ inner .Shared]),
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false ins [⟨.ref ρ inner .Shared, a₀⟩] args binds.toCursor =
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false [.ref ρ inner .Shared] [⟨.ref ρ inner .Shared, a₀⟩] args binds.toCursor := by
            rintro _ rfl; rfl
          exact h1 info.sig.inputs h_in
        have ha₀_smg : (cast (by rw [h_in]; rfl) (smgBindsOfOwn binds).a_args : ctx.carrier (.ref ρ inner .Shared)) = a₀ := rfl
        rw [ha₀_smg, hpop_eq, hlist_eq, hsmg_pop]
        have hshr_pop : smgPopCallShrBind (smgBindsOfOwn binds).toCursor ρ =
            let (ob, c₁) := popCallShrBind binds.toCursor ρ
            (ob, callBindCursorToSmg c₁) := by
          unfold smgPopCallShrBind popCallShrBind smgBindsOfOwn AeneasCallBinds.toCursor SmgCallBinds.toCursor
          dsimp only
          cases binds.shrBinds ρ with
          | nil => rfl
          | cons b rest => unfold callBindCursorToSmg; rfl
        rw [hshr_pop]
        cases hpop : popCallShrBind binds.toCursor ρ with
        | mk ob cur₁ =>
          cases ob with
          | none => dsimp only; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
          | some b =>
            cases args with
            | nil => rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
            | cons hd tl =>
              cases tl with
              | cons _ _ =>
                rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
              | nil =>
                rcases hd with ⟨mv₀, ty₀⟩
                rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                rw [ownCallValListCore.eq_def]
                rw [ownCallValCore.eq_def]
                simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  hnb, Bool.not_false, hpop]
                iintro ⟨%⟨_, hrem⟩, Hcore, _⟩
                iexists mv₀, ty₀
                isplitr
                · ipureintro; refine ⟨rfl, rfl, fun r => ?_⟩
                  have hr := hrem r
                  dsimp only [callBindCursorToSmg]
                  exact ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1], hr.2.2.2.2.1⟩
                · rw [smgOwnCallValCore.eq_def]
                  simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnb, Bool.not_false]
                  have hsp : smgPopCallShrBind (smgBindsOfOwn binds).toCursor ρ = (some b, callBindCursorToSmg cur₁) := by
                    rw [hshr_pop, hpop]
                  rw [hsp]; iexact Hcore
      · -- Case 2: `inner = .adt id rs ts cs trs` (`canUnfoldShared = false`, `hasBorrows = true`)
        have hne_b : (ρ != .erased) = true := bne_iff_ne.mpr hne
        have ha₀_smg : (cast (by rw [h_in]; rfl) (smgBindsOfOwn binds).a_args : ctx.carrier (.ref ρ (.adt id rs ts cs trs) .Shared)) = a₀ := rfl
        have hpop_eq :
            popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false info.sig.inputs
                [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] binds.toCursor =
              popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false (.ref ρ (.adt id rs ts cs trs) .Shared) a₀ binds.toCursor := by
          have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ (.adt id rs ts cs trs) .Shared])
              (as' : List (Σ τ : SymTy, ctx.carrier τ)),
              HEq as' ([⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] : List (Σ τ : SymTy, ctx.carrier τ)) →
              popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false ins as' binds.toCursor =
              popCallValListBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false [.ref ρ (.adt id rs ts cs trs) .Shared]
                [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] binds.toCursor := by
            rintro _ rfl _ he; cases he; rfl
          rw [h1 info.sig.inputs h_in [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] HEq.rfl]
          rw [popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
          cases popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false (.ref ρ (.adt id rs ts cs trs) .Shared) a₀ binds.toCursor with
          | mk ok cur₁ => rw [popCallValListBindsVal.eq_def]; simp [Bool.and_true]
        have hlist_eq :
            ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false info.sig.inputs
                [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] args binds.toCursor =
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false [.ref ρ (.adt id rs ts cs trs) .Shared]
                [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] args binds.toCursor := by
          have h1 : ∀ (ins : List SymTy) (h : ins = [.ref ρ (.adt id rs ts cs trs) .Shared]),
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false ins [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] args binds.toCursor =
              ownCallValListCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false [.ref ρ (.adt id rs ts cs trs) .Shared] [⟨.ref ρ (.adt id rs ts cs trs) .Shared, a₀⟩] args binds.toCursor := by
            rintro _ rfl; rfl
          exact h1 info.sig.inputs h_in
        rw [ha₀_smg, hpop_eq, hlist_eq]
        rw [popCallValBindsVal.eq_def]
        simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbor, hne_b, hcu, Bool.and_false]
        rw [smgPopCallValBindsVal.eq_def]
        simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor, hne_b]
        have hcomp_pop :
            smgPopCallCompoundShrBind (smgBindsOfOwn binds).toCursor ρ =
              let (ob, c₁) := popCallCompoundShrBind binds.toCursor ρ
              (ob.map compoundBindToTuple6, callBindCursorToSmg c₁) := by
          unfold smgPopCallCompoundShrBind popCallCompoundShrBind smgBindsOfOwn AeneasCallBinds.toCursor SmgCallBinds.toCursor
          dsimp only
          cases binds.compoundShrBinds ρ with
          | nil => rfl
          | cons b rest =>
            dsimp only [List.map, Option.map]; congr 1; unfold callBindCursorToSmg; dsimp only
            congr 1; funext r; split <;> rfl
        rw [hcomp_pop]
        cases hpop : popCallCompoundShrBind binds.toCursor ρ with
        | mk ob cur₁ =>
          cases ob with
          | none => dsimp only; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
          | some b =>
            dsimp only [Option.map]
            by_cases hbx : b.boxHeap?.isSome = true
            · rw [toOpaque_ownShrAdt_someBox smgOp ctx γt ρ id rs ts cs trs _ b cur₁ hbx]
              cases args with
              | nil => rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
              | cons hd tl =>
                cases tl with
                | cons _ _ =>
                  rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                  rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
                | nil =>
                  rcases hd with ⟨mv₀, ty₀⟩
                  rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                  rw [ownCallValListCore.eq_def]
                  rw [ownCallValCore.eq_def]
                  simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    hbor, hne_b, hcu, Bool.and_false, hpop]
                  rw [toOpaque_ownShrAdt_someBox smgOp ctx γt ρ id rs ts cs trs _ b cur₁ hbx]
                  dsimp only
                  iintro ⟨_, ⟨%pt, _, _, _, _, %hf⟩, _⟩; exact False.elim hf
            · have hbx_f : b.boxHeap?.isSome = false := Bool.eq_false_iff.mpr hbx
              rw [toOpaque_ownShrAdt_noBox smgOp ctx γt ρ id rs ts cs trs _ b cur₁ hbx_f]
              cases hop : smgOp.ownShrAdt? ctx γt ρ id rs ts cs trs (cast (ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a₀)
                  (compoundBindToTuple6 b) (callBindCursorToSmg cur₁) with
              | none =>
                dsimp only [Option.map]; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
              | some p_op =>
                rcases p_op with ⟨P_op, s_rem⟩
                dsimp only [Option.map]
                cases args with
                | nil => rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
                | cons hd tl =>
                  cases tl with
                  | cons _ _ =>
                    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                    rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
                  | nil =>
                    rcases hd with ⟨mv₀, ty₀⟩
                    rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                    rw [ownCallValListCore.eq_def]
                    rw [ownCallValCore.eq_def]
                    simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      hbor, hne_b, hcu, Bool.and_false, hpop]
                    rw [toOpaque_ownShrAdt_noBox smgOp ctx γt ρ id rs ts cs trs _ b cur₁ hbx_f, hop]
                    dsimp only [Option.map]
                    iintro ⟨%⟨_, hrem⟩, ⟨%pt, %⟨hmv0, hty0, _hbox_none, hlay_b, hal_b, her_b, hbor_b⟩, #Haddr_b, Hpts_b, #Hinb_b, HP⟩, _⟩
                    iexists mv₀, ty₀
                    have ⟨_hs_comp, hSz_P⟩ := hSz ctx γt _ (compoundBindToTuple6 b) (callBindCursorToSmg cur₁) P_op s_rem hop
                    isplitr
                    · ipureintro; refine ⟨rfl, by simp, fun r => ?_⟩
                      have hr := hrem r
                      dsimp only [callBindCursorMergeFromSmg] at hr
                      exact ⟨hr.1, hr.2.1, hr.2.2.1, List.map_eq_nil_iff.mp hr.2.2.2.1, hr.2.2.2.2.1⟩
                    · icases hSz_P $$ HP with
                        ⟨%⟨al_ptr, hlay_ptr⟩, HP⟩
                      have hinb_ptr : PlaceInboundsForTy T b.ty_in b.place ⊢@{IProp GF}
                          live_place_inbounds T b.place (Target.ptrSize T) := by
                        have h1 : b.ty_in.layout? T = some (.Sized (Target.ptrSize T) al_ptr) := hlay_ptr
                        unfold PlaceInboundsForTy; rw [h1]; iintro ⟨_, #Hi⟩; iexact Hi
                      icases hinb_ptr $$ Hinb_b with #Hinb_ptr
                      rw [smgOwnCallValCore.eq_def]
                      simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor, hne_b]
                      have hsp : smgPopCallCompoundShrBind (smgBindsOfOwn binds).toCursor ρ =
                          (some (compoundBindToTuple6 b), callBindCursorToSmg cur₁) := by
                        rw [hcomp_pop, hpop]; rfl
                      rw [hsp]; dsimp only
                      rw [hop]; dsimp only [compoundBindToTuple6]
                      iexists pt
                      isplitr; · ipureintro; exact ⟨hmv0, hty0, hlay_b, hal_b, her_b, hbor_b⟩
                      isplitr; · iexact Haddr_b
                      isplitl [Hpts_b]; · iexact Hpts_b
                      isplitr; · iexact Hinb_ptr
                      iexact HP
  | _ => simp [SmgShrInputShape] at hIn

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem smg_ownCallRetAndBacks_to_own_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : SmgCallBindCursor T GF Eff pc)
    (wirePreds : DagWirePreds T GF Eff pc ctx) (γt : LLBCThreadId)
    (hnomut : info.sig.hasNonStaticMutSignature = false)
    (hIn : SmgShrInputShape T smgOp (match info.sig.inputs with | [τ] => τ | _ => .unit))
    (hIn_shape : ∃ τ₀, info.sig.inputs = [τ₀])
    (hOut : SmgPureOutputShape info.sig.output)
    (res : if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) (rv : MrValue) :
    (∀ ρ, ∀ b ∈ binds.compoundShrBinds ρ, b.boxHeap? = none) →
    SmgOwnCallRetAndBacks env ctx bridge smgOp MSpecs TermPost (smgBindsOfOwn binds) retCur wirePreds γt res rv ⊢@{IProp GF}
      OwnCallRetAndBacks env ctx bridge smgOp.toOpaqueBorrowAdtSpec MSpecs TermPost binds
        (callBindCursorOfSmg retCur) wirePreds γt res rv := by
  intro hbox
  let a_ret : ctx.carrier info.sig.output := cast (by rw [hnomut]; rfl) res
  have hsmg_eq :
      SmgOwnCallRetAndBacks env ctx bridge smgOp MSpecs TermPost (smgBindsOfOwn binds) retCur wirePreds γt res rv =
        iprop(SmgOwnCallRet env ctx bridge smgOp retCur γt a_ret rv ∗
          SmgShrReturnWands ctx smgOp (smgBindsOfOwn binds) retCur γt) := by
    unfold SmgOwnCallRetAndBacks; split
    · rename_i hf; rw [hnomut] at hf; contradiction
    · rfl
  rw [hsmg_eq, adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnomut]
  iintro ⟨Hret, Hwands⟩
  isplitl [Hret]
  · iunfold SmgOwnCallRet at Hret; unfold OwnCallRet
    icases Hret with ⟨%ty_ret, %⟨hok, hrem⟩, Hcore⟩
    iexists ty_ret
    by_cases hnb_out : info.sig.output.hasBorrows = false
    · have hpop1 : popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false info.sig.output a_ret (callBindCursorOfSmg retCur) =
          (true, callBindCursorOfSmg retCur) := by
        rw [popCallValBindsVal.eq_def]; simp [hnb_out]
      have hpop2 : smgPopCallValBindsVal ctx smgOp γt false info.sig.output a_ret retCur = (true, retCur) := by
        rw [smgPopCallValBindsVal.eq_def]; simp [hnb_out]
      rw [hpop2] at hok hrem; dsimp only at hok hrem; rw [hpop1]
      isplitr
      · ipureintro; refine ⟨rfl, fun r => ?_⟩
        have hr := hrem r; dsimp only [callBindCursorOfSmg]
        exact ⟨hr.1, hr.2.1, hr.2.2.1, by rw [hr.2.2.2.1]; rfl, hr.2.2.2.2, rfl⟩
      · irevert Hcore
        rw [ownCallValCore.eq_def, smgOwnCallValCore.eq_def]
        simp only [hnb_out, Option.isSome, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte]
        iintro Hcore; iexact Hcore
    · have hbor_out : info.sig.output.hasBorrows = true := by
        cases h : info.sig.output.hasBorrows <;> simp_all
      obtain ⟨τ_out, hout_eq⟩ : ∃ τ_out, info.sig.output = τ_out := ⟨info.sig.output, rfl⟩
      cases τ_out with
      | ref ρ_o inner_o k_o =>
        cases k_o with
        | Mut => rw [hout_eq] at hOut; simp [SmgPureOutputShape, SymTy.hasBorrows] at hOut
        | Shared =>
          rw [hout_eq] at hOut; dsimp only [SmgPureOutputShape] at hOut
          have hpop_eq :
              popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false info.sig.output a_ret (callBindCursorOfSmg retCur) =
                let (ob, s₁) := smgPopCallShrBind retCur ρ_o
                (ob.isSome, callBindCursorOfSmg s₁) := by
            have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₁ v₁ (callBindCursorOfSmg retCur) =
                popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₂ v₂ (callBindCursorOfSmg retCur) := by
              rintro _ _ rfl _ _ he; cases he; rfl
            rw [h1 _ _ hout_eq a_ret (cast (by rw [hout_eq]) a_ret) (cast_heq _ _).symm, popCallValBindsVal.eq_def]
            simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOut, Bool.not_false]
            unfold popCallShrBind smgPopCallShrBind callBindCursorOfSmg; dsimp only
            cases retCur.shrBinds ρ_o <;> rfl
          have hpop_smg :
              smgPopCallValBindsVal ctx smgOp γt false info.sig.output a_ret retCur =
                let (ob, s₁) := smgPopCallShrBind retCur ρ_o
                (ob.isSome, s₁) := by
            have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                smgPopCallValBindsVal ctx smgOp γt false τ₁ v₁ retCur =
                smgPopCallValBindsVal ctx smgOp γt false τ₂ v₂ retCur := by
              rintro _ _ rfl _ _ he; cases he; rfl
            rw [h1 _ _ hout_eq a_ret (cast (by rw [hout_eq]) a_ret) (cast_heq _ _).symm, smgPopCallValBindsVal.eq_def]
            simp [SymTy.hasBorrows, hOut]
          rw [hpop_smg] at hok hrem
          rw [hpop_eq]
          cases hsp : smgPopCallShrBind retCur ρ_o with
          | mk ob s₁ =>
            rw [hsp] at hok hrem; dsimp only at hok hrem
            isplitr
            · ipureintro; refine ⟨hok, fun r => ?_⟩
              have hr := hrem r
              dsimp only [callBindCursorOfSmg]
              exact ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1], hr.2.2.2.2, rfl⟩
            · have hc1 :
                  ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                    ownCallValCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₁ v₁ rv ty_ret (callBindCursorOfSmg retCur) =
                    ownCallValCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₂ v₂ rv ty_ret (callBindCursorOfSmg retCur) := by
                rintro _ _ rfl _ _ he; cases he; rfl
              have hc2 :
                  ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                    smgOwnCallValCore env ctx bridge smgOp γt false τ₁ v₁ rv ty_ret retCur =
                    smgOwnCallValCore env ctx bridge smgOp γt false τ₂ v₂ rv ty_ret retCur := by
                rintro _ _ rfl _ _ he; cases he; rfl
              have hpop_eq2 : popCallShrBind (callBindCursorOfSmg retCur) ρ_o =
                  (ob, callBindCursorOfSmg s₁) := by
                unfold popCallShrBind callBindCursorOfSmg; dsimp only; unfold smgPopCallShrBind at hsp
                cases hl : retCur.shrBinds ρ_o with
                | nil => rw [hl] at hsp; cases hsp; rfl
                | cons b rest => rw [hl] at hsp; cases hsp; rfl
              irevert Hcore
              rw [hc1 _ _ hout_eq a_ret (cast (by rw [hout_eq]) a_ret) (cast_heq _ _).symm, ownCallValCore.eq_def]
              rw [hc2 _ _ hout_eq a_ret (cast (by rw [hout_eq]) a_ret) (cast_heq _ _).symm, smgOwnCallValCore.eq_def]
              simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hOut, Bool.not_false,
                hpop_eq2, hsp]
              iintro Hcore; iexact Hcore
      | adt id_o rs_o ts_o cs_o trs_o =>
        let a_adt_o : ctx.carrier (.adt id_o rs_o ts_o cs_o trs_o) := cast (by rw [hout_eq]) a_ret
        have hbor_adt : (SymTy.adt id_o rs_o ts_o cs_o trs_o).hasBorrows = true := hout_eq ▸ hbor_out
        have hpop_smg :
            smgPopCallValBindsVal ctx smgOp γt false info.sig.output a_ret retCur =
              match smgOp.popAdt? ctx id_o rs_o ts_o cs_o trs_o a_adt_o retCur with
              | some s₁ => (true, s₁)
              | none => (false, retCur) := by
          have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
              smgPopCallValBindsVal ctx smgOp γt false τ₁ v₁ retCur =
              smgPopCallValBindsVal ctx smgOp γt false τ₂ v₂ retCur := by
            rintro _ _ rfl _ _ he; cases he; rfl
          rw [h1 _ _ hout_eq a_ret a_adt_o (cast_heq _ _).symm, smgPopCallValBindsVal.eq_def]
          simp only [hbor_adt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hpop_smg] at hok hrem
        cases hpa : smgOp.popAdt? ctx id_o rs_o ts_o cs_o trs_o a_adt_o retCur with
        | none => rw [hpa] at hok; cases hok
        | some s₁ =>
          rw [hpa] at hok hrem; dsimp only at hok hrem
          have hpop_own :
              popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false info.sig.output a_ret (callBindCursorOfSmg retCur) =
                (true, callBindCursorOfSmg s₁) := by
            have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₁ v₁ (callBindCursorOfSmg retCur) =
                popCallValBindsVal ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₂ v₂ (callBindCursorOfSmg retCur) := by
              rintro _ _ rfl _ _ he; cases he; rfl
            rw [h1 _ _ hout_eq a_ret a_adt_o (cast_heq _ _).symm, popCallValBindsVal.eq_def]
            simp only [hbor_adt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              toOpaque_popAdt, callBindCursorToSmg_ofSmg, hpa, Option.map, callBindCursorMergeFromSmg_ofSmg]
          rw [hpop_own]
          isplitr
          · ipureintro; refine ⟨rfl, fun r => ?_⟩
            have hr := hrem r; dsimp only [callBindCursorOfSmg]
            exact ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1], hr.2.2.2.2, rfl⟩
          · have hc1 :
                ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                  ownCallValCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₁ v₁ rv ty_ret (callBindCursorOfSmg retCur) =
                  ownCallValCore env ctx bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₂ v₂ rv ty_ret (callBindCursorOfSmg retCur) := by
              rintro _ _ rfl _ _ he; cases he; rfl
            have hc2 :
                ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : ctx.carrier τ₁) (v₂ : ctx.carrier τ₂), HEq v₁ v₂ →
                  smgOwnCallValCore env ctx bridge smgOp γt false τ₁ v₁ rv ty_ret retCur =
                  smgOwnCallValCore env ctx bridge smgOp γt false τ₂ v₂ rv ty_ret retCur := by
              rintro _ _ rfl _ _ he; cases he; rfl
            irevert Hcore
            rw [hc1 _ _ hout_eq a_ret a_adt_o (cast_heq _ _).symm, ownCallValCore.eq_def]
            rw [hc2 _ _ hout_eq a_ret a_adt_o (cast_heq _ _).symm, smgOwnCallValCore.eq_def]
            simp only [hbor_adt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              toOpaque_ownAdt, callBindCursorToSmg_ofSmg]
            cases hoa : smgOp.ownAdt? ctx γt id_o rs_o ts_o cs_o trs_o a_adt_o rv ty_ret retCur with
            | none => dsimp only [Option.map]; iintro %hf; exact False.elim hf
            | some pr => rcases pr with ⟨P_op, s'⟩; dsimp only [Option.map]; iintro Hcore; iexact Hcore
      | _ =>
        all_goals
          (rw [hout_eq] at hOut hbor_out; dsimp only [SmgPureOutputShape] at hOut; rw [hOut] at hbor_out; cases hbor_out)
  · unfold SmgShrReturnWands ShrReturnWands
    apply BigSepL.bigSepL_mono
    intro _ ρ _
    dsimp only [callBindCursorOfSmg, smgBindsOfOwn]
    iintro Hwand Hpool ⟨Hshr_ret, Hcomp_ret⟩
    have hcomp_ret_eq :
        ∀ ts : List (MrPlace × LLBC.Loan × Qp × MrValue × _root_.MiniRust.Ty × SymTy),
          ([∗list] b_ret ∈ ts.map tuple6ToCompoundBind, compoundShrPlaceBindRes pc b_ret) ⊢@{IProp GF}
            ([∗list] b_ret ∈ ts,
              (b_ret.2.1 ↦addr b_ret.1) ∗ live_place_pts T pc.env b_ret.1 (.own b_ret.2.2.1) b_ret.2.2.2.1 b_ret.2.2.2.2.1) := by
      intro ts; induction ts with
      | nil => simp only [List.map_nil]; exact BI.entails_refl
      | cons t rest ih =>
        simp only [List.map_cons]
        have hhd : compoundShrPlaceBindRes pc (tuple6ToCompoundBind t) =
            iprop((t.2.1 ↦addr t.1) ∗ live_place_pts T pc.env t.1 (.own t.2.2.1) t.2.2.2.1 t.2.2.2.2.1 : IProp GF) := rfl
        iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hhd]
        · irevert Hhd; rw [hhd]; iintro Hhd; iexact Hhd
        · iapply ih; iexact Htl
    icases (hcomp_ret_eq (retCur.compoundShrBinds ρ)) $$ Hcomp_ret with Hcomp_ret'
    imod Hwand $$ Hpool [Hshr_ret Hcomp_ret'] with ⟨Hpool', Hshr_in, Hcomp_in, Hinp⟩
    · isplitl [Hshr_ret]; · iexact Hshr_ret
      iexact Hcomp_ret'
    imodintro
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hshr_in]; · iexact Hshr_in
    isplitl [Hcomp_in]
    · have hcomp_in_eq :
          ∀ bs : List (CompoundShrPlaceBind T),
            (∀ b ∈ bs, b.boxHeap? = none) →
            ([∗list] b_in ∈ bs.map compoundBindToTuple6,
              (b_in.2.1 ↦addr b_in.1) ∗ live_place_pts T pc.env b_in.1 (.own b_in.2.2.1) b_in.2.2.2.1 b_in.2.2.2.2.1) ⊢@{IProp GF}
              ([∗list] b_in ∈ bs, compoundShrPlaceBindRes pc b_in) := by
        intro bs hbs; induction bs with
        | nil => simp only [List.map_nil]; exact BI.entails_refl
        | cons b rest ih =>
          have hb := hbs b List.mem_cons_self
          simp only [List.map_cons]
          have hhd : compoundShrPlaceBindRes pc b =
              iprop((b.loan ↦addr b.place) ∗ live_place_pts T pc.env b.place (.own b.q) b.mv_in b.ty_in : IProp GF) := by
            unfold compoundShrPlaceBindRes; rw [hb]
          iintro H
          icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hhd]
          · rw [hhd]; dsimp only [compoundBindToTuple6]; iexact Hhd
          · iapply (ih fun x hx => hbs x (List.mem_cons_of_mem _ hx)); iexact Htl
      iapply (hcomp_in_eq (binds.compoundShrBinds ρ) (hbox ρ)); iexact Hcomp_in
    · rcases hIn_shape with ⟨τ₀, h_in⟩
      rw [h_in] at hIn
      dsimp only at hIn
      unfold OwnOpaqueShrAdtInputs
      by_cases hcb : (binds.compoundShrBinds ρ).isEmpty = true
      · simp only [hcb, ↓reduceIte]; itrivial
      · have hcb_f : (binds.compoundShrBinds ρ).isEmpty = false := Bool.eq_false_iff.mpr hcb
        simp only [hcb_f, Bool.false_eq_true, ↓reduceIte]
        cases τ₀ with
        | ref ρ' inner' k' =>
          cases k' with
          | Mut => simp [SmgShrInputShape] at hIn
          | Shared =>
            let a₀ : ctx.carrier (.ref ρ' inner' .Shared) := cast (by rw [h_in]; rfl) binds.a_args
            have h1_list :
                ownOpaqueShrAdtInputsList ctx smgOp.toOpaqueBorrowAdtSpec γt ρ false info.sig.inputs
                    (unpackRightProd ctx info.sig.inputs binds.a_args) binds.toCursor =
                  iprop(ownOpaqueShrAdtInputsVal ctx smgOp.toOpaqueBorrowAdtSpec γt ρ false
                    (.ref ρ' inner' .Shared) a₀ binds.toCursor none ∗ emp) := by
              have h_unp : ∀ (ins : List SymTy) (h : ins = [.ref ρ' inner' .Shared])
                  (v : rightProdType (ins.map ctx.carrier)),
                  unpackRightProd ctx ins v =
                    [⟨.ref ρ' inner' .Shared, cast (by rw [h]; rfl) v⟩] := by
                rintro _ rfl v; rfl
              rw [h_unp info.sig.inputs h_in binds.a_args]
              have h_lst : ∀ (ins : List SymTy) (h : ins = [.ref ρ' inner' .Shared]),
                  ownOpaqueShrAdtInputsList ctx smgOp.toOpaqueBorrowAdtSpec γt ρ false ins
                      [⟨.ref ρ' inner' .Shared, a₀⟩] binds.toCursor =
                    iprop(ownOpaqueShrAdtInputsVal ctx smgOp.toOpaqueBorrowAdtSpec γt ρ false
                      (.ref ρ' inner' .Shared) a₀ binds.toCursor none ∗ emp) := by
                rintro _ rfl
                rw [ownOpaqueShrAdtInputsList.eq_def]; simp only [↓reduceDIte, cast_eq]
                rw [ownOpaqueShrAdtInputsList.eq_def]
              exact h_lst info.sig.inputs h_in
            rw [h1_list]
            dsimp only [SmgShrInputShape] at hIn
            rcases hIn with hnb | ⟨id, rs, ts, cs, trs, hne, rfl, hcu, hbor, _⟩
            · rw [ownOpaqueShrAdtInputsVal.eq_def]
              simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                hnb, Bool.not_false]
              isplitr <;> itrivial
            · have hne_er : (ρ' != .erased) = true := bne_iff_ne.mpr hne
              rw [ownOpaqueShrAdtInputsVal.eq_def]
              simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                hbor, hne_er, hcu, Bool.and_false]
              by_cases hrr : ρ' = ρ
              · subst hrr
                simp only [beq_self_eq_true, ↓reduceIte]
                cases hpc : popCallCompoundShrBind binds.toCursor ρ' with
                | mk ob cur₁ =>
                  cases ob with
                  | none => dsimp only; isplitr <;> itrivial
                  | some b =>
                    dsimp only
                    have hmem_b : b ∈ binds.compoundShrBinds ρ' := by
                      unfold popCallCompoundShrBind AeneasCallBinds.toCursor at hpc; dsimp only at hpc
                      cases hl : binds.compoundShrBinds ρ' with
                      | nil => rw [hl] at hpc; cases hpc
                      | cons b' _ =>
                        rw [hl] at hpc; injection hpc with hb' _; injection hb' with hb''; subst hb''
                        exact List.mem_cons_self
                    have hbx_f : b.boxHeap?.isSome = false := by
                      rw [hbox ρ' b hmem_b]; rfl
                    rw [toOpaque_ownShrAdt_noBox smgOp ctx γt ρ' id rs ts cs trs _ b cur₁ hbx_f]
                    cases hop : smgOp.ownShrAdt? ctx γt ρ' id rs ts cs trs
                        (cast (ctx.carrier_ref ρ' (.adt id rs ts cs trs) .Shared) a₀)
                        (compoundBindToTuple6 b) (callBindCursorToSmg cur₁) with
                    | none => dsimp only [Option.map]; isplitr <;> itrivial
                    | some p_op =>
                      rcases p_op with ⟨P_op, s_rem⟩
                      dsimp only [Option.map]
                      have h_smg_ent :
                          smgOwnOpaqueShrAdtInputs ctx smgOp (smgBindsOfOwn binds) γt ρ' ⊢@{IProp GF} P_op := by
                        unfold smgOwnOpaqueShrAdtInputs
                        split
                        · rename_i ρ₁ inner₁ h_m
                          have hinj := h_in.symm.trans h_m
                          injection hinj with h_hd
                          injection h_hd with hρ hinner _
                          subst hρ; subst hinner
                          simp only [hbor, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            beq_self_eq_true, hne_er, Bool.and_true]
                          have hpop_c : smgPopCallCompoundShrBind (smgBindsOfOwn binds).toCursor ρ' =
                              (some (compoundBindToTuple6 b), callBindCursorToSmg cur₁) := by
                            have hc : smgPopCallCompoundShrBind (smgBindsOfOwn binds).toCursor ρ' =
                                let (ob', c₁') := popCallCompoundShrBind binds.toCursor ρ'
                                (ob'.map compoundBindToTuple6, callBindCursorToSmg c₁') := by
                              unfold smgPopCallCompoundShrBind popCallCompoundShrBind smgBindsOfOwn
                                AeneasCallBinds.toCursor SmgCallBinds.toCursor
                              dsimp only
                              cases binds.compoundShrBinds ρ' with
                              | nil => rfl
                              | cons b0 rest =>
                                dsimp only [List.map, Option.map]; congr 1; unfold callBindCursorToSmg; dsimp only
                                congr 1; funext r; split <;> rfl
                            rw [hc, hpc]; rfl
                          have ha_eq :
                              cast (congrArg ctx.carrier rfl)
                                (cast (ctx.carrier_ref ρ' (.adt id rs ts cs trs) .Shared)
                                  (cast (by rw [h_m]; rfl) (smgBindsOfOwn binds).a_args)) =
                              cast (ctx.carrier_ref ρ' (.adt id rs ts cs trs) .Shared) a₀ := rfl
                          rw [ha_eq, hpop_c]; dsimp only; rw [hop]
                        · rename_i h_not
                          exact False.elim (h_not ρ' (.adt id rs ts cs trs) h_in)
                      dsimp only [smgBindsOfOwn] at h_smg_ent
                      isplitl [Hinp]
                      · iapply h_smg_ent; iexact Hinp
                      · itrivial
              · have hne_rr : (ρ' == ρ) = false := beq_false_of_ne hrr
                cases popCallCompoundShrBind binds.toCursor ρ' with
                | mk ob cur₁ =>
                  cases ob with
                  | none => dsimp only; isplitr <;> itrivial
                  | some _ => dsimp only; simp only [hne_rr, Bool.false_eq_true, ↓reduceIte]; isplitr <;> itrivial
        | _ => simp [SmgShrInputShape] at hIn

/-- Lift any `hnoMut = false` `SpinMutexGuardWP.SmgExternFunSpec` (`SpinMutexGuard::deref`,
    and Mode-1 / `'static` `SpinMutex::{lock, try_lock}`) into `OwnStateSpecs.ExternFunCharon`. -/
noncomputable def SmgExternFunSpec.toExternFunCharon
    {sglob : StaticGlobalEnv T GF Eff pc} {tbl : MonoTables}
    {TermPost : TerminationInfo → IProp GF} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    {smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc}
    (s : SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv smgOp)
    (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hnoMut : s.info.sig.hasNonStaticMutSignature = false)
    (hIn : ∀ (hvalid : ValidHiInst T GF Eff pc krate s.fd s.adtMap s.aliasFuel s.l1Env),
      fnEnv.instValid hvalid →
      hvalid.ctx.adtMap = s.adtMap →
      ∀ (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := s.funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        SmgShrInputShape T smgOp s.τ₀)
    (hOut : SmgPureOutputShape s.info.sig.output) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := s.funId; fd := s.fd; hfind := s.hfind; adtMap := s.adtMap; aliasFuel := s.aliasFuel
  l1Env := s.l1Env; info := s.info; hinf := s.hinf; pureShrOk := true; fModel := s.fModel
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    have hIn₀ : SmgShrInputShape T smgOp s.τ₀ := hIn hvalid hinst hadt fnName mfn hkey hfn
    ihave Hs_wp := s.hSound $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %(smgBindsOfOwn binds) []
    · { isplitr; · { iexact Hsglob }; iexact Hspecs }
    · { ipureintro; exact ⟨hkey, hfn⟩ }
    by_cases hbox : ∀ ρ, ∀ b ∈ binds.compoundShrBinds ρ, b.boxHeap? = none
    · iapply (adp_lfn_wp_mono TermPost mfn
        (smgB3aPolyFnSpec MSpecs TermPost hvalid s.info s.hinf s.τ₀ s.h_in s.fModel (smgBindsOfOwn binds) hadt smgOp)
        (aeneasPolyFnSpec MSpecs TermPost hvalid s.info s.hinf s.fModel binds hadt fnEnv.opaqueSpec))
      · intro γt args
        unfold aeneasPolyFnSpec aeneasSigFnSpec smgB3aPolyFnSpec smgB3aSigFnSpec; dsimp only [smgBindsOfOwn]
        iintro ⟨Hown, Hpool, Hwp⟩
        isplitl [Hown]
        · rw [hopaque]
          exact smg_ownCallArgs_to_smg1 hvalid.env hvalid.ctx hvalid.bridge smgOp binds γt args s.τ₀ s.h_in hIn₀
        · isplitl [Hpool]; · { iexact Hpool }; iexact Hwp
      · intro γt rv
        unfold aeneasPolyFnSpec aeneasSigFnSpec smgB3aPolyFnSpec smgB3aSigFnSpec; dsimp only [smgBindsOfOwn]
        iintro ⟨%res, %retCur, %wirePreds, Hψ, Hpool, Hret⟩
        iexists res, (callBindCursorOfSmg retCur), wirePreds
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool]; · iexact Hpool
        rw [hopaque]
        exact smg_ownCallRetAndBacks_to_own_false hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
          binds retCur wirePreds γt hnoMut (by rw [s.h_in]; exact hIn₀) ⟨s.τ₀, s.h_in⟩ hOut res rv hbox
      · iexact Hs_wp
    · unfold lfn_wp live_fn_wp
      iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, _⟩ _ _ _ _
      iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
      icases Hpre with ⟨HownArgs, _, _⟩
      have hfalse : OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec binds γt args ⊢@{IProp GF} ⌜False⌝ := by
        rw [hopaque]
        have hIn := hIn₀
        have h1 :
            OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec binds γt args ⊢@{IProp GF}
              ⌜∀ ρ, ∀ b ∈ binds.compoundShrBinds ρ, b.boxHeap? = none⌝ := by
          unfold OwnCallArgs
          let a₀ : hvalid.ctx.carrier s.τ₀ := cast (by rw [s.h_in]; rfl) binds.a_args
          have hunp : unpackRightProd hvalid.ctx s.info.sig.inputs binds.a_args = [⟨s.τ₀, a₀⟩] := by
            have h_u : ∀ (ins : List SymTy) (h : ins = [s.τ₀]) (v : rightProdType (ins.map hvalid.ctx.carrier)),
                unpackRightProd hvalid.ctx ins v = [⟨s.τ₀, cast (by rw [h]; rfl) v⟩] := by
              rintro _ rfl v; rfl
            exact h_u s.info.sig.inputs s.h_in binds.a_args
          rw [hunp]; dsimp only
          have hpop_eq :
              popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.info.sig.inputs
                  [⟨s.τ₀, a₀⟩] binds.toCursor =
                popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.τ₀ a₀ binds.toCursor := by
            have h_p : ∀ (ins : List SymTy) (h : ins = [s.τ₀]) (as' : List (Σ τ : SymTy, hvalid.ctx.carrier τ)),
                HEq as' ([⟨s.τ₀, a₀⟩] : List (Σ τ : SymTy, hvalid.ctx.carrier τ)) →
                popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false ins as' binds.toCursor =
                popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false [s.τ₀] [⟨s.τ₀, a₀⟩] binds.toCursor := by
              rintro _ rfl _ he; cases he; rfl
            rw [h_p s.info.sig.inputs s.h_in [⟨s.τ₀, a₀⟩] HEq.rfl, popCallValListBindsVal.eq_def]
            simp only [↓reduceDIte, cast_eq]
            cases popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.τ₀ a₀ binds.toCursor with
            | mk ok cur₁ => rw [popCallValListBindsVal.eq_def]; simp [Bool.and_true]
          have hlist_eq :
              ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                  s.info.sig.inputs [⟨s.τ₀, a₀⟩] args binds.toCursor =
                ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                  [s.τ₀] [⟨s.τ₀, a₀⟩] args binds.toCursor := by
            have h_l : ∀ (ins : List SymTy) (h : ins = [s.τ₀]),
                ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                    ins [⟨s.τ₀, a₀⟩] args binds.toCursor =
                  ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                    [s.τ₀] [⟨s.τ₀, a₀⟩] args binds.toCursor := by
              rintro _ rfl; rfl
            exact h_l s.info.sig.inputs s.h_in
          rw [hpop_eq, hlist_eq]
          obtain ⟨τ_in, hτ⟩ : ∃ τ_in, s.τ₀ = τ_in := ⟨s.τ₀, rfl⟩
          cases τ_in with
          | ref ρ inner k =>
            cases k with
            | Mut => rw [hτ] at hIn; simp [SmgShrInputShape] at hIn
            | Shared =>
              rw [hτ] at hIn; dsimp only [SmgShrInputShape] at hIn
              let a_sh : hvalid.ctx.carrier (.ref ρ inner .Shared) := cast (by rw [hτ]) a₀
              have hp_cast :
                  popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.τ₀ a₀ binds.toCursor =
                    popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false (.ref ρ inner .Shared) a_sh binds.toCursor := by
                have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                    popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₁ v₁ binds.toCursor =
                    popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₂ v₂ binds.toCursor := by
                  rintro _ _ rfl _ _ he; cases he; rfl
                exact h1 _ _ hτ a₀ a_sh (cast_heq _ _).symm
              rw [hp_cast]
              rcases hIn with hnb | ⟨id, rs, ts, cs, trs, hne, rfl, hcu, hbor, hSz⟩
              · rw [popCallValBindsVal.eq_def]
                simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  hnb, Bool.not_false]
                cases hpop : popCallShrBind binds.toCursor ρ with
                | mk ob cur₁ =>
                  dsimp only; iintro ⟨%⟨_, hrem⟩, _⟩; ipureintro
                  intro r b hb
                  have hrc := (hrem r).2.2.2.1
                  have hcomp_eq : cur₁.compoundShrBinds r = binds.compoundShrBinds r := by
                    unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                    cases hl : binds.shrBinds ρ <;> rw [hl] at hpop <;> cases hpop <;> rfl
                  rw [hcomp_eq] at hrc; rw [hrc] at hb; cases hb
              · have hne_b : (ρ != .erased) = true := bne_iff_ne.mpr hne
                rw [popCallValBindsVal.eq_def]
                simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  hbor, hne_b, hcu, Bool.and_false]
                cases hpop : popCallCompoundShrBind binds.toCursor ρ with
                | mk ob cur₁ =>
                  cases ob with
                  | none => dsimp only; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
                  | some b₀ =>
                    dsimp only
                    by_cases hbx0 : b₀.boxHeap?.isSome = true
                    · rw [toOpaque_ownShrAdt_someBox smgOp hvalid.ctx γt ρ id rs ts cs trs _ b₀ cur₁ hbx0]
                      cases args with
                      | nil => rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
                      | cons hd tl =>
                        cases tl with
                        | cons _ _ =>
                          rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                          rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
                        | nil =>
                          rcases hd with ⟨mv₀, ty₀⟩
                          rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
                          rw [ownCallValListCore.eq_def]
                          have hc_cast :
                              ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                                  s.τ₀ a₀ mv₀ ty₀ binds.toCursor =
                                ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
                                  (.ref ρ (.adt id rs ts cs trs) .Shared) a_sh mv₀ ty₀ binds.toCursor := by
                            have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                                ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₁ v₁ mv₀ ty₀ binds.toCursor =
                                ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₂ v₂ mv₀ ty₀ binds.toCursor := by
                              rintro _ _ rfl _ _ he; cases he; rfl
                            exact h1 _ _ hτ a₀ a_sh (cast_heq _ _).symm
                          rw [hc_cast, ownCallValCore.eq_def]
                          simp only [SymTy.hasBorrows, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                            hbor, hne_b, hcu, Bool.and_false, hpop]
                          rw [toOpaque_ownShrAdt_someBox smgOp hvalid.ctx γt ρ id rs ts cs trs _ b₀ cur₁ hbx0]
                          dsimp only
                          iintro ⟨_, ⟨%pt, _, _, _, _, %hf⟩, _⟩; exact False.elim hf
                    · have hbx0_f : b₀.boxHeap?.isSome = false := Bool.eq_false_iff.mpr hbx0
                      rw [toOpaque_ownShrAdt_noBox smgOp hvalid.ctx γt ρ id rs ts cs trs _ b₀ cur₁ hbx0_f]
                      cases hop : smgOp.ownShrAdt? hvalid.ctx γt ρ id rs ts cs trs
                          (cast (hvalid.ctx.carrier_ref ρ (.adt id rs ts cs trs) .Shared) a_sh)
                          (compoundBindToTuple6 b₀) (callBindCursorToSmg cur₁) with
                      | none =>
                        dsimp only [Option.map]; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
                      | some p_op =>
                        rcases p_op with ⟨P_op, s_rem⟩
                        dsimp only [Option.map]; iintro ⟨%⟨_, hrem⟩, _⟩; ipureintro
                        intro r b hb
                        have hrc := (hrem r).2.2.2.1
                        unfold popCallCompoundShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                        cases hl : binds.compoundShrBinds ρ with
                        | nil => rw [hl] at hpop; cases hpop
                        | cons b' tl =>
                          rw [hl] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
                          have ⟨hs_comp, _⟩ := hSz hvalid.ctx γt _ (compoundBindToTuple6 b₀) (callBindCursorToSmg cur₁) P_op s_rem hop
                          have hrc_s : s_rem.compoundShrBinds r = [] := List.map_eq_nil_iff.mp hrc
                          have hrc' : cur₁.compoundShrBinds r = [] :=
                            List.map_eq_nil_iff.mp ((congrFun hs_comp r).symm.trans hrc_s)
                          by_cases hrr : r = ρ
                          · subst hrr; simp only [← hcur₁, beq_self_eq_true, ↓reduceIte] at hrc'
                            injection hb' with hb''
                            rw [hl, hrc'] at hb; simp at hb; subst hb; subst hb''
                            cases hbh : b.boxHeap? with
                            | none => rfl
                            | some _ => rw [hbh] at hbx0_f; cases hbx0_f
                          · have hne_rr : (r == ρ) = false := beq_false_of_ne hrr
                            simp only [← hcur₁, hne_rr, Bool.false_eq_true, ↓reduceIte] at hrc'
                            rw [hrc'] at hb; cases hb
          | _ => rw [hτ] at hIn; simp [SmgShrInputShape] at hIn
        iintro H; icases h1 $$ H with %ht; exact False.elim (hbox ht)
      icases hfalse $$ HownArgs with %hf; exact False.elim hf

/-! ### Direct `OwnStateSpecs.ExternFunCharon` Packagers for Mode-1 `lock`, `try_lock`, `deref`, `deref_mut` (`[P1-1..3]`) -/

/-- Direct Mode-1 `OwnStateSpecs.ExternFunCharon` packager for `SpinMutex<T>::lock(&'0 self) -> SpinMutexGuard<'0, T>` (`[P1-1]`, `[P1-3]`). -/
noncomputable def mkSpinMutexLockMode1ExternFunCharon {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared]) (hsigOut : info.sig.output = .adt guardId [ρ] [elemTy] [] guardTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ]) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay), evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 = SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt) (subVal : SpinMutexE rw.Val -< Eff),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧ hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : SpinMutexGuardVal rw.H_T.HiTy → IProp GF)
          (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧ SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
          lfn_wp pc TermPost mfn (spinMutexLockWpSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName → pc.env.prog.functions.get fnName = some mfn →
      Σ' (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
          (subVal : SpinMutexE rw.Val -< Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff rw.Val (MSpecs γt)),
        dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
          some ⟨rw.Val, ⟨(congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el⟩, subVal⟩ ∧
        smgOp = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  (mkSpinMutexLockMode1PostB3aExternSpec sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env info hinf
    dispatch ρ hne elemTy mtxTy guardId optGuardId hsigIn hsigOut hnoMut hact hmtx_nb hmtx_car hgd_car smgOp hCore hResolved).toExternFunCharon
    hopaque hnoMut (fun _ _ _ _ _ _ _ => Or.inl hmtx_nb) (by change SmgPureOutputShape info.sig.output; rw [hsigOut]; trivial)
/-- Direct Mode-1 `OwnStateSpecs.ExternFunCharon` packager for `SpinMutex<T>::try_lock(&'0 self) -> Option<SpinMutexGuard<'0, T>>` (`[P1-1]`, `[P1-3]`). -/
noncomputable def mkSpinMutexTryLockMode1ExternFunCharon {guardTrs optTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId) (hne_ids : optGuardId ≠ guardId)
    (hsigIn : info.sig.inputs = [.ref ρ mtxTy .Shared])
    (hsigOut : info.sig.output = .adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ]) (hmtx_nb : mtxTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay), evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hopt_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs) adtMap 64 =
        Option (SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)))
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt) (subVal : SpinMutexE rw.Val -< Eff),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧ hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (γt_call : LLBCThreadId) (Φ : Option (SpinMutexGuardVal rw.H_T.HiTy) → IProp GF)
          (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧ SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
          lfn_wp pc TermPost mfn (spinMutexTryLockWpSpec rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName → pc.env.prog.functions.get fnName = some mfn →
      Σ' (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
          (subVal : SpinMutexE rw.Val -< Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff rw.Val (MSpecs γt)),
        dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
          some ⟨rw.Val, ⟨(congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el⟩, subVal⟩ ∧
        smgOp = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_o : hvalid.ctx.carrier (.adt optGuardId [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs)),
          rw.decodeOptGuard? hvalid.ctx [] [.adt guardId [ρ] [elemTy] [] guardTrs] [] optTrs a_o =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hopt_car]; exact congrArg (fun X => Option (SpinMutexGuardVal X)) ((congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_o)) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  (mkSpinMutexTryLockMode1PostB3aExternSpec sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env info hinf
    dispatch ρ hne elemTy mtxTy guardId optGuardId hne_ids hsigIn hsigOut hnoMut hact hmtx_nb hmtx_car hopt_car smgOp hCore hResolved).toExternFunCharon
    hopaque hnoMut (fun _ _ _ _ _ _ _ => Or.inl hmtx_nb) (by change SmgPureOutputShape info.sig.output; rw [hsigOut]; trivial)
omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_spinMutexOpaqueHooks_shrInputShape_guard {Val : Type} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg) (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId) (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hHi_T : H_T.HiTy = Val) (guardId optGuardId : TypeDeclId)
    (decodeGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (useLater : Bool) (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy : SymTy) (guardTrs : List SymTraitRef) :
    SmgShrInputShape T (spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId decodeGuard? decodeOptGuard? useLater)
      (.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared) := by
  refine Or.inr ⟨guardId, [ρ_a], [elemTy], [], guardTrs, hne_g, rfl, by rw [SymTy.canUnfoldShared.eq_def], by simp [SymTy.hasBorrows], ?_⟩
  intro krate fd ctx γt a_adt b cur P c₁ hop; simp only [spinMutexOpaqueHooks, ↓reduceDIte, cast_eq] at hop
  cases hdec : decodeGuard? ctx [ρ_a] [elemTy] [] guardTrs a_adt <;> rw [hdec] at hop <;> rcases Prod.mk.inj (Option.some.inj hop) with ⟨rfl, rfl⟩
  · exact ⟨rfl, by iintro %hf; exact False.elim hf⟩
  · refine ⟨rfl, ?_⟩; iintro ⟨%q, %p_mtx, %a, %u, %x, %⟨hg, hbq, hsb, hbmv, hbty⟩, Hrel⟩
    isplitr; · { ipureintro; exact ⟨Target.ptrAlign T, hbty ▸ gcfg.hguard_lay⟩ }
    iexists q, p_mtx, a, u, x; isplitr; · { ipureintro; exact ⟨hg, hbq, hsb, hbmv, hbty⟩ }; iexact Hrel
/-- Direct Mode-1 `OwnStateSpecs.ExternFunCharon` packager for `<SpinMutexGuard<'a, T> as Deref>::deref(&'0 self) -> &'0 T` (`[P1-1]`). -/
noncomputable def mkSpinMutexGuardDerefExternFunCharon {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased) (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Shared) (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ_g] ∨ (ρ_a ≠ ρ_g ∧ info.sig.activeRegions = [ρ_a, ρ_g])) (helem_nb : elemTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay), evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 = SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧ hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : rw.H_T.HiTy)
          (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧ p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
            p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧ SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          lfn_wp pc TermPost mfn (spinMutexGuardDerefAuthSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br gdPt q p_gd p_mtx a u x))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName → pc.env.prog.functions.get fnName = some mfn →
      Σ' rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt,
        smgOp = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  (mkSpinMutexGuardDerefPostB3aExternSpec sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel l1Env info hinf
    ρ_g ρ_a hne_g elemTy mtxTy guardId optGuardId hsigIn hsigOut hnoMut hact helem_nb hmtx_car hgd_car smgOp hCore hResolved).toExternFunCharon
    hopaque hnoMut
    (fun hvalid hinst hadt fnName mfn hkey hfn => by
      obtain ⟨rw, hsmg_eq, _⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
      exact Eq.ndrec (motive := fun op => SmgShrInputShape T op (.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Shared))
        (adp_spinMutexOpaqueHooks_shrInputShape_guard rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ρ_g ρ_a hne_g elemTy guardTrs)
        hsmg_eq.symm)
    (by change SmgPureOutputShape info.sig.output; rw [hsigOut]; exact helem_nb)

/-- Lift a 1-region or 2-region `&'ρ_g mut ADT(...) -> &'ρ_g mut elemTy` `SmgExternFunSpec`
    (such as `mkSpinMutexGuardDerefMutPostB3aExternSpec`) directly into `OwnStateSpecs.ExternFunCharon` (`[P1-2]`). -/
noncomputable def SmgExternFunSpec.toExternFunCharon_derefMut
    {sglob : StaticGlobalEnv T GF Eff pc} {tbl : MonoTables}
    {TermPost : TerminationInfo → IProp GF} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {krate : Crate} {fnEnv : CrateFnEnv T GF Eff pc krate}
    {smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc}
    (s : SmgExternFunSpec T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv smgOp)
    (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (elemTy : SymTy)
    (hτ₀ : s.τ₀ = .ref ρ_g (.adt id rs ts cs trs) .Mut)
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true)
    (hown_some :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate s.fd s.adtMap s.aliasFuel s.l1Env),
        fnEnv.instValid hvalid →
        hvalid.ctx.adtMap = s.adtMap →
        ∀ (fnName : FnName) (mfn : MiniRust.Function),
          tbl.fnOfKey { funId := s.funId, env := hvalid.hκ.monoEnv } = some fnName →
          pc.env.prog.functions.get fnName = some mfn →
          ∀ γt a_adt mv ty cur,
            (smgOp.ownAdt? hvalid.ctx γt id rs ts cs trs a_adt mv ty cur).isSome = true)
    (hsigOut : s.info.sig.output = .ref ρ_g elemTy .Mut)
    (helem_nb : elemTy.hasBorrows = false)
    (hmut : s.info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape s.info ρ_a ρ_g (.adt id rs ts cs trs))
    (hno_ni : s.info.sig.nestedInnerRegions.contains ρ_g = false) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := s.funId; fd := s.fd; hfind := s.hfind; adtMap := s.adtMap; aliasFuel := s.aliasFuel
  l1Env := s.l1Env; info := s.info; hinf := s.hinf; pureShrOk := true; fModel := s.fModel
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    ihave Hs_wp := s.hSound $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %(smgBindsOfOwn binds) []
    · { isplitr; · { iexact Hsglob }; iexact Hspecs }
    · { ipureintro; exact ⟨hkey, hfn⟩ }
    unfold lfn_wp live_fn_wp
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
    iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
    icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
    have hne_er : (ρ_g == .erased) = false := beq_false_of_ne hne_g
    have h_in_adt : s.info.sig.inputs = [.ref ρ_g (.adt id rs ts cs trs) .Mut] := s.h_in.trans (by rw [hτ₀])
    have hArgs_conv :
        OwnCallArgs hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec binds γt args ⊢@{IProp GF}
          ⌜(∀ r, binds.nestedProjMutBinds r = []) ∧ (∀ r, binds.compoundShrBinds r = [])⌝ ∗
          SmgOwnCallArgs1 hvalid.env hvalid.ctx hvalid.bridge smgOp (smgBindsOfOwn binds) γt args s.τ₀ s.h_in := by
      rw [hopaque]; unfold OwnCallArgs SmgOwnCallArgs1
      let a₀ : hvalid.ctx.carrier s.τ₀ := cast (by rw [s.h_in]; rfl) binds.a_args
      have ha₀_smg : (cast (by rw [s.h_in]; rfl) (smgBindsOfOwn binds).a_args : hvalid.ctx.carrier s.τ₀) = a₀ := rfl
      have hunp : unpackRightProd hvalid.ctx s.info.sig.inputs binds.a_args = [⟨s.τ₀, a₀⟩] := by
        have h1 : ∀ (ins : List SymTy) (h : ins = [s.τ₀]) (v : rightProdType (ins.map hvalid.ctx.carrier)),
            unpackRightProd hvalid.ctx ins v = [⟨s.τ₀, cast (by rw [h]; rfl) v⟩] := by
          rintro _ rfl v; rfl
        exact h1 s.info.sig.inputs s.h_in binds.a_args
      rw [hunp, ha₀_smg]; dsimp only
      let a_adt_ref : hvalid.ctx.carrier (.ref ρ_g (.adt id rs ts cs trs) .Mut) := cast (by rw [hτ₀]) a₀
      have hpop_eq :
          popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.info.sig.inputs
              [⟨s.τ₀, a₀⟩] binds.toCursor =
            let (ob, c₁) := popCallMutBind false binds.toCursor ρ_g
            (ob.isSome, c₁) := by
        have h1 : ∀ (ins : List SymTy) (h : ins = [s.τ₀]) (as' : List (Σ τ : SymTy, hvalid.ctx.carrier τ)),
            HEq as' ([⟨s.τ₀, a₀⟩] : List (Σ τ : SymTy, hvalid.ctx.carrier τ)) →
            popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false ins as' binds.toCursor =
            popCallValListBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false [s.τ₀] [⟨s.τ₀, a₀⟩] binds.toCursor := by
          rintro _ rfl _ he; cases he; rfl
        rw [h1 s.info.sig.inputs s.h_in [⟨s.τ₀, a₀⟩] HEq.rfl, popCallValListBindsVal.eq_def]; simp only [↓reduceDIte, cast_eq]
        cases hp0 : popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.τ₀ a₀ binds.toCursor with
        | mk ok₀ cmid =>
          rw [popCallValListBindsVal.eq_def]; simp only [Bool.and_true]
          rw [← hp0]
          have h2 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
              popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₁ v₁ binds.toCursor =
              popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₂ v₂ binds.toCursor := by
            rintro _ _ rfl _ _ he; cases he; rfl
          rw [h2 _ _ hτ₀ a₀ a_adt_ref (cast_heq _ _).symm, popCallValBindsVal.eq_def]
          simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbor]
          cases popCallMutBind false binds.toCursor ρ_g with
          | mk ob c₁ =>
            cases ob with
            | none => rfl
            | some _ =>
              dsimp only; rw [popCallValBindsVal.eq_def]
              have hop_u : (smgOp.toOpaqueBorrowAdtSpec.ownAdt? hvalid.ctx γt id rs ts cs trs
                  (cast (hvalid.ctx.carrier_ref ρ_g (.adt id rs ts cs trs) .Mut) a_adt_ref)
                  (.Tuple []) MiniRust.unitTy c₁).isSome = true := by
                rw [toOpaque_ownAdt]
                have hs := hown_some hvalid hinst hadt fnName mfn hkey hfn γt
                  (cast (hvalid.ctx.carrier_ref ρ_g (.adt id rs ts cs trs) .Mut) a_adt_ref)
                  (.Tuple []) MiniRust.unitTy (callBindCursorToSmg c₁)
                cases h : smgOp.ownAdt? hvalid.ctx γt id rs ts cs trs
                  (cast (hvalid.ctx.carrier_ref ρ_g (.adt id rs ts cs trs) .Mut) a_adt_ref)
                  (.Tuple []) MiniRust.unitTy (callBindCursorToSmg c₁) with
                | none => rw [h] at hs; cases hs
                | some p => rcases p with ⟨_, _⟩; rfl
              simp only [hbor, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hop_u]; rfl
      have hlist_eq :
          ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
              s.info.sig.inputs [⟨s.τ₀, a₀⟩] args binds.toCursor =
            ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
              [s.τ₀] [⟨s.τ₀, a₀⟩] args binds.toCursor := by
        have h1 : ∀ (ins : List SymTy) (h : ins = [s.τ₀]),
            ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
              ins [⟨s.τ₀, a₀⟩] args binds.toCursor =
            ownCallValListCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false
              [s.τ₀] [⟨s.τ₀, a₀⟩] args binds.toCursor := by
          rintro _ rfl; rfl
        exact h1 s.info.sig.inputs s.h_in
      have hsmg_pop :
          smgPopCallValBindsVal hvalid.ctx smgOp γt false s.τ₀ a₀ (smgBindsOfOwn binds).toCursor =
            let (ob, s₁) := smgPopCallMutBind false (smgBindsOfOwn binds).toCursor ρ_g
            (ob.isSome, s₁) := by
        have h2 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
            smgPopCallValBindsVal hvalid.ctx smgOp γt false τ₁ v₁ (smgBindsOfOwn binds).toCursor =
            smgPopCallValBindsVal hvalid.ctx smgOp γt false τ₂ v₂ (smgBindsOfOwn binds).toCursor := by
          rintro _ _ rfl _ _ he; cases he; rfl
        rw [h2 _ _ hτ₀ a₀ a_adt_ref (cast_heq _ _).symm, smgPopCallValBindsVal.eq_def]
        simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor]
        cases smgPopCallMutBind false (smgBindsOfOwn binds).toCursor ρ_g with
        | mk ob s₁ =>
          cases ob
          · rfl
          · dsimp only; rw [smgPopCallValBindsVal.eq_def]; simp [hbor]
      have hmut_pop :
          smgPopCallMutBind false (smgBindsOfOwn binds).toCursor ρ_g =
            let (ob, c₁) := popCallMutBind false binds.toCursor ρ_g
            (ob, callBindCursorToSmg c₁) := by
        unfold smgPopCallMutBind popCallMutBind smgBindsOfOwn AeneasCallBinds.toCursor SmgCallBinds.toCursor
        dsimp only
        cases binds.mutBinds ρ_g with
        | nil => rfl
        | cons b rest => unfold callBindCursorToSmg; rfl
      rw [hpop_eq, hlist_eq, hsmg_pop, hmut_pop]
      cases hpop : popCallMutBind false binds.toCursor ρ_g with
      | mk ob cur₁ =>
        cases ob with
        | none => dsimp only; iintro ⟨%⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
        | some b_gd =>
          dsimp only
          cases args with
          | nil => rw [ownCallValListCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
          | cons hd tl =>
            cases tl with
            | cons _ _ =>
              rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
              rw [ownCallValListCore.eq_def]; iintro ⟨_, _, %hf⟩; exact False.elim hf
            | nil =>
              rcases hd with ⟨mv₀, ty₀⟩
              rw [ownCallValListCore.eq_def]; simp only [↓reduceDIte, cast_eq]
              rw [ownCallValListCore.eq_def]
              have hc1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                  ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₁ v₁ mv₀ ty₀ binds.toCursor =
                  ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₂ v₂ mv₀ ty₀ binds.toCursor := by
                rintro _ _ rfl _ _ he; cases he; rfl
              have hc2 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                  smgOwnCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp γt false τ₁ v₁ mv₀ ty₀ (smgBindsOfOwn binds).toCursor =
                  smgOwnCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp γt false τ₂ v₂ mv₀ ty₀ (smgBindsOfOwn binds).toCursor := by
                rintro _ _ rfl _ _ he; cases he; rfl
              rw [hc1 _ _ hτ₀ a₀ a_adt_ref (cast_heq _ _).symm, ownCallValCore.eq_def]
              have hmp : smgPopCallMutBind false (smgBindsOfOwn binds).toCursor ρ_g = (some b_gd, callBindCursorToSmg cur₁) := by
                rw [hmut_pop, hpop]
              simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbor, hpop]
              iintro ⟨%⟨_, hrem⟩, ⟨%pt, %mv_in, %hp_in, #Ha, Hpts, #Hi, Hop⟩, _⟩
              irevert Hop
              rw [ownCallValCore.eq_def]
              simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hbor]
              rw [toOpaque_ownAdt smgOp hvalid.ctx γt id rs ts cs trs _ _ b_gd.ty_mr cur₁]
              iintro Hop
              have hnp_all : ∀ r, binds.nestedProjMutBinds r = [] := fun r => by
                unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                cases hl : binds.mutBinds ρ_g <;> rw [hl] at hpop <;> cases hpop; exact (hrem r).2.2.2.2.2
              have hcp_all : ∀ r, binds.compoundShrBinds r = [] := fun r => by
                unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
                cases hl : binds.mutBinds ρ_g <;> rw [hl] at hpop <;> cases hpop; exact (hrem r).2.2.2.1
              isplitr; · ipureintro; exact ⟨hnp_all, hcp_all⟩
              iexists mv₀, ty₀
              isplitr
              · ipureintro; refine ⟨rfl, by simp, fun r => ?_⟩
                have hr := hrem r; dsimp only [callBindCursorToSmg]
                exact ⟨hr.1, hr.2.1, hr.2.2.1, by rw [hr.2.2.2.1]; rfl, hr.2.2.2.2.1⟩
              · rw [hc2 _ _ hτ₀ a₀ a_adt_ref (cast_heq _ _).symm, smgOwnCallValCore.eq_def]
                simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbor, hmp]
                iexists pt, mv_in
                isplitr; · { ipureintro; exact hp_in }
                isplitr; · { iexact Ha }
                isplitl [Hpts]; · { iexact Hpts }
                isplitr; · { iexact Hi }
                have hsome_adt := hown_some hvalid hinst hadt fnName mfn hkey hfn γt
                  (cast (hvalid.ctx.carrier_ref ρ_g (.adt id rs ts cs trs) .Mut) a_adt_ref)
                  mv_in b_gd.ty_mr (callBindCursorToSmg cur₁)
                cases hop2 : smgOp.ownAdt? hvalid.ctx γt id rs ts cs trs
                    (cast (hvalid.ctx.carrier_ref ρ_g (.adt id rs ts cs trs) .Mut) a_adt_ref) mv_in b_gd.ty_mr (callBindCursorToSmg cur₁) with
                | none => rw [hop2] at hsome_adt; exact False.elim (Bool.noConfusion hsome_adt)
                | some pr =>
                  rcases pr with ⟨P_op, s_op⟩
                  irevert Hop; dsimp only [Option.map]; iintro Hop; iexact Hop
    icases hArgs_conv $$ HownArgs with ⟨%⟨hnp_in, hcp_in⟩, HsmgArgs⟩
    iapply Hs_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [HsmgArgs Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
    · ipureintro; exact hp
    · isplitr [Hpool]
      · unfold smgB3aPolyFnSpec smgB3aSigFnSpec; dsimp only [smgBindsOfOwn]
        isplitl [HsmgArgs]; · { iexact HsmgArgs }
        isplitl [Hpool_u]; · { iexact Hpool_u }
        iexact Hwp
      · iexact Hpool
    · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
      iunfold smgB3aPolyFnSpec at Hpost; iunfold smgB3aSigFnSpec at Hpost
      icases Hpost with ⟨%res, %retCur, %wirePreds, Hψ, Hpu', HretBacks⟩
      have hψ_eq : (smgBindsOfOwn binds).Ψ res = binds.Ψ res := rfl
      iapply Hcont $$ %rv %cth [] [Hψ Hpu' HretBacks Hpool'] Hpts
      · ipureintro; exact hjmp
      · isplitr [Hpool']
        · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
          iexists res, (callBindCursorOfSmg retCur), wirePreds
          isplitl [Hψ]; · { rw [← hψ_eq]; iexact Hψ }
          isplitl [Hpu']; · { iexact Hpu' }
          rw [hopaque]
          let pair : hvalid.ctx.carrier s.info.sig.output ×
              BackClosureTuple Eff krate s.fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts s.info hvalid.ctx.adtMap :=
            cast (by simp [hmut]) res
          have hres_eq : res = cast (by simp [hmut]) (pair.1, pair.2) := by
            dsimp only [pair]; rw [Prod.eta, cast_cast, cast_eq]
          rw [hres_eq, smg_ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut,
              adp_ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut]
          icases HretBacks with ⟨Hret, Hback, Hshr⟩
          have hret_extract :
              SmgOwnCallRet hvalid.env hvalid.ctx hvalid.bridge smgOp retCur γt pair.1 rv ⊢@{IProp GF}
                ⌜∀ r, retCur.compoundShrBinds r = []⌝ ∗
                OwnCallRet hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec (callBindCursorOfSmg retCur) γt pair.1 rv := by
            unfold SmgOwnCallRet OwnCallRet
            let a_el_ref : hvalid.ctx.carrier (.ref ρ_g elemTy .Mut) := cast (by rw [hsigOut]) pair.1
            have hp_smg : smgPopCallValBindsVal hvalid.ctx smgOp γt false s.info.sig.output pair.1 retCur =
                let (ob, s₁) := smgPopCallMutBind false retCur ρ_g
                (ob.isSome, s₁) := by
              have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                  smgPopCallValBindsVal hvalid.ctx smgOp γt false τ₁ v₁ retCur =
                  smgPopCallValBindsVal hvalid.ctx smgOp γt false τ₂ v₂ retCur := by
                rintro _ _ rfl _ _ he; cases he; rfl
              rw [h1 _ _ hsigOut pair.1 a_el_ref (cast_heq _ _).symm, smgPopCallValBindsVal.eq_def]
              simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, helem_nb]
              cases smgPopCallMutBind false retCur ρ_g with
              | mk ob s₁ => cases ob <;> rfl
            have hp_own : popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false s.info.sig.output pair.1 (callBindCursorOfSmg retCur) =
                let (ob, s₁) := smgPopCallMutBind false retCur ρ_g
                (ob.isSome, callBindCursorOfSmg s₁) := by
              have h1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                  popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₁ v₁ (callBindCursorOfSmg retCur) =
                  popCallValBindsVal hvalid.ctx smgOp.toOpaqueBorrowAdtSpec γt false τ₂ v₂ (callBindCursorOfSmg retCur) := by
                rintro _ _ rfl _ _ he; cases he; rfl
              rw [h1 _ _ hsigOut pair.1 a_el_ref (cast_heq _ _).symm, popCallValBindsVal.eq_def]
              simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte, helem_nb]
              unfold popCallMutBind smgPopCallMutBind callBindCursorOfSmg; dsimp only
              cases retCur.mutBinds ρ_g <;> rfl
            rw [hp_smg, hp_own]
            cases hpm : smgPopCallMutBind false retCur ρ_g with
            | mk ob s₁ =>
              cases ob with
              | none => dsimp only; iintro ⟨%ty_r, %⟨hf, _⟩, _⟩; exact False.elim (by cases hf)
              | some b_ret =>
                dsimp only
                iintro ⟨%ty_r, %⟨_, hrem_r⟩, Hcore_r⟩
                have hrc0 : ∀ r, retCur.compoundShrBinds r = [] := fun r => by
                  have h0 := (hrem_r r).2.2.2.1
                  unfold smgPopCallMutBind at hpm
                  cases hl : retCur.mutBinds ρ_g <;> rw [hl] at hpm <;> cases hpm; exact h0
                isplitr; · { ipureintro; exact hrc0 }
                iexists ty_r
                isplitr
                · ipureintro; refine ⟨rfl, fun r => ?_⟩
                  have hr := hrem_r r; dsimp only [callBindCursorOfSmg]
                  exact ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2.1], hr.2.2.2.2, rfl⟩
                · have hc1 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                      ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₁ v₁ rv ty_r (callBindCursorOfSmg retCur) =
                      ownCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec γt 32 false τ₂ v₂ rv ty_r (callBindCursorOfSmg retCur) := by
                    rintro _ _ rfl _ _ he; cases he; rfl
                  have hc2 : ∀ (τ₁ τ₂ : SymTy) (h : τ₁ = τ₂) (v₁ : hvalid.ctx.carrier τ₁) (v₂ : hvalid.ctx.carrier τ₂), HEq v₁ v₂ →
                      smgOwnCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp γt false τ₁ v₁ rv ty_r retCur =
                      smgOwnCallValCore hvalid.env hvalid.ctx hvalid.bridge smgOp γt false τ₂ v₂ rv ty_r retCur := by
                    rintro _ _ rfl _ _ he; cases he; rfl
                  have hpm_own : popCallMutBind false (callBindCursorOfSmg retCur) ρ_g = (some b_ret, callBindCursorOfSmg s₁) := by
                    unfold popCallMutBind callBindCursorOfSmg; dsimp only; unfold smgPopCallMutBind at hpm
                    cases hl : retCur.mutBinds ρ_g with
                    | nil => rw [hl] at hpm; cases hpm
                    | cons b rest => rw [hl] at hpm; cases hpm; rfl
                  irevert Hcore_r
                  rw [hc1 _ _ hsigOut pair.1 a_el_ref (cast_heq _ _).symm, ownCallValCore.eq_def]
                  rw [hc2 _ _ hsigOut pair.1 a_el_ref (cast_heq _ _).symm, smgOwnCallValCore.eq_def]
                  simp only [SymTy.hasBorrows, hne_er, Bool.not_true, Bool.false_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte, helem_nb, hpm, hpm_own]
                  iintro Hcore_r; iexact Hcore_r
          icases hret_extract $$ Hret with ⟨%hrc_empty, Hret_own⟩
          isplitl [Hret_own]; · { iexact Hret_own }
          isplitl [Hback]
          · have hbk_eq :
                SmgBackTupleSpec hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
                  (smgBindsOfOwn binds) retCur wirePreds γt pair.2 =
                BackTupleSpec hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec MSpecs TermPost
                  binds (callBindCursorOfSmg retCur) wirePreds γt pair.2 := by
              cases hShape with
              | oneReg _ hdag =>
                rw [smg_backTupleSpec_single hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
                    (smgBindsOfOwn binds) retCur wirePreds γt hdag hno_ni pair.2]
                unfold BackTupleSpec
                rw [sm_backTupleSpecAux_single hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec
                    MSpecs TermPost binds (callBindCursorOfSmg retCur) wirePreds γt s.info.outlivesDagOrder hdag hno_ni pair.2]
                unfold SmgMainBackClosureSpec MainBackClosureSpec
                dsimp only [smgBindsOfOwn, callBindCursorOfSmg, SmgOpaqueBorrowAdtSpec.toOpaqueBorrowAdtSpec]
                rw [hnp_in ρ_g]
              | twoReg _ _ _ hdag hni_a _ _ _ _ _ _ _ _ =>
                have hbinds_eq : smgBindsToOwn (smgBindsOfOwn binds) = binds := by
                  cases binds with
                  | mk a_b mb_b nmb_b sb_b csb_b pmb_b npmb_b ψ_b =>
                    dsimp only at hcp_in hnp_in
                    dsimp only [smgBindsToOwn, smgBindsOfOwn]
                    congr 1
                    · funext r; rw [hcp_in r]; rfl
                    · funext r; exact (hnp_in r).symm
                let retCur₀ : SmgCallBindCursor T GF Eff pc :=
                  { retCur with compoundShrBinds := fun _ => [] }
                have hrc_eq : retCur = retCur₀ := by
                  cases retCur; dsimp only [retCur₀] at hrc_empty ⊢
                  congr 1; funext r; exact hrc_empty r
                rw [hrc_eq]
                unfold SmgBackTupleSpec BackTupleSpec
                let p2 : BackRegionClosure Eff krate s.fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts s.info ρ_a hvalid.ctx.adtMap ×
                    BackRegionClosure Eff krate s.fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts s.info ρ_g hvalid.ctx.adtMap :=
                  cast (by unfold BackClosureTuple; rw [hdag]; rfl) pair.2
                have hp2_eq : pair.2 = cast (by unfold BackClosureTuple; rw [hdag]; rfl) (p2.1, p2.2) := by
                  dsimp only [p2]; rw [Prod.eta, cast_cast, cast_eq]
                have hsmg2 : ∀ (regs : List RegionVar) (h : regs = [ρ_a, ρ_g]),
                    SmgBackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
                      (smgBindsOfOwn binds) retCur₀ wirePreds γt regs (cast (by rw [h]; rfl) (p2.1, p2.2)) =
                    iprop(SmgBackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
                        (smgBindsOfOwn binds) retCur₀ wirePreds γt [ρ_a] p2.1 ∗
                      SmgBackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp MSpecs TermPost
                        (smgBindsOfOwn binds) retCur₀ wirePreds γt [ρ_g] p2.2) := by
                  rintro _ rfl; rw [cast_eq, SmgBackTupleSpecAux.eq_def]
                have hown2 : ∀ (regs : List RegionVar) (h : regs = [ρ_a, ρ_g]),
                    BackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec MSpecs TermPost
                      binds (callBindCursorOfSmg retCur₀) wirePreds γt regs (cast (by rw [h]; rfl) (p2.1, p2.2)) =
                    iprop(BackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec MSpecs TermPost
                        binds (callBindCursorOfSmg retCur₀) wirePreds γt [ρ_a] p2.1 ∗
                      BackTupleSpecAux hvalid.env hvalid.ctx hvalid.bridge smgOp.toOpaqueBorrowAdtSpec MSpecs TermPost
                        binds (callBindCursorOfSmg retCur₀) wirePreds γt [ρ_g] p2.2) := by
                  rintro _ rfl; rw [cast_eq, BackTupleSpecAux.eq_def]
                rw [hp2_eq, hsmg2 s.info.outlivesDagOrder hdag, hown2 s.info.outlivesDagOrder hdag]
                rw [SmgBackTupleSpecAux.eq_def, SmgBackTupleSpecAux.eq_def,
                    BackTupleSpecAux.eq_def, BackTupleSpecAux.eq_def]
                simp only [hni_a, hno_ni, Bool.false_eq_true, ↓reduceDIte, hbinds_eq]
                unfold SmgMainBackClosureSpec MainBackClosureSpec
                dsimp only [smgBindsOfOwn, callBindCursorOfSmg, SmgOpaqueBorrowAdtSpec.toOpaqueBorrowAdtSpec, retCur₀]
                rw [hnp_in ρ_g]; rfl
            rw [← hbk_eq]; iexact Hback
          · iapply (by
              unfold SmgShrReturnWands ShrReturnWands
              apply BigSepL.bigSepL_mono
              intro _ ρ _
              iintro Hw Hpool_s ⟨Hshr_r, _⟩
              have hbi_map : (smgBindsOfOwn binds).compoundShrBinds ρ = [] := by
                dsimp only [smgBindsOfOwn]; rw [hcp_in ρ]; rfl
              have hinp1 : smgOwnOpaqueShrAdtInputs hvalid.ctx smgOp (smgBindsOfOwn binds) γt ρ = iprop(emp) := by
                unfold smgOwnOpaqueShrAdtInputs
                split
                · rename_i ρ₁ inner₁ hm
                  have hbad := h_in_adt.symm.trans hm
                  cases hbad
                · rfl
              have hinp2 : OwnOpaqueShrAdtInputs hvalid.ctx smgOp.toOpaqueBorrowAdtSpec binds γt ρ = iprop(emp) := by
                unfold OwnOpaqueShrAdtInputs; rw [hcp_in ρ]; rfl
              irevert Hw; rw [hrc_empty ρ, hbi_map, hinp1]; dsimp only [smgBindsOfOwn]; iintro Hw
              irevert Hshr_r; dsimp only [callBindCursorOfSmg]; iintro Hshr_r
              rw [hcp_in ρ, hinp2]
              imod Hw $$ Hpool_s [Hshr_r] with ⟨Hpool_s', Hshr_in, _, _⟩
              · isplitl [Hshr_r]; · { iexact Hshr_r }; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
              imodintro
              isplitl [Hpool_s']; · { iexact Hpool_s' }
              isplitl [Hshr_in]; · { iexact Hshr_in }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
              itrivial :
              SmgShrReturnWands hvalid.ctx smgOp (smgBindsOfOwn binds) retCur γt ⊢@{IProp GF}
                ShrReturnWands smgOp.toOpaqueBorrowAdtSpec binds (callBindCursorOfSmg retCur) γt)
            iexact Hshr
        · iexact Hpool'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_spinMutexOpaqueHooks_ownAdt_guard_isSome
    {Val : Type} {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (ocfg : SpinMutexOptionGuardLayoutCfg T cfg gcfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    (hHi_T : H_T.HiTy = Val) (guardId optGuardId : TypeDeclId)
    (decodeGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt guardId rs ts cs trs) → Option (SpinMutexGuardVal Val))
    (decodeOptGuard? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt optGuardId rs ts cs trs) → Option (Option (SpinMutexGuardVal Val)))
    (useLater : Bool)
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_adt : ctx.carrier (.adt guardId rs ts cs trs)) (mv : MrValue) (ty : _root_.MiniRust.Ty)
    (cur : SmgCallBindCursor T GF Eff pc) :
    ((spinMutexOpaqueHooks cfg gcfg ocfg Inv γt_canon mtxSem br hHi_T guardId optGuardId
      decodeGuard? decodeOptGuard? useLater).ownAdt?
      ctx γt guardId rs ts cs trs a_adt mv ty cur).isSome = true := by
  simp only [spinMutexOpaqueHooks, ↓reduceDIte, cast_eq]
  cases decodeGuard? ctx rs ts cs trs a_adt <;> rfl

/-- Direct `OwnStateSpecs.ExternFunCharon` packager for `<SpinMutexGuard<'a, T> as DerefMut>::deref_mut` (`[P1-1]`, `[P1-2]`). -/
noncomputable def mkSpinMutexGuardDerefMutExternFunCharon
    {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ_g ρ_a : RegionVar) (hne_g : ρ_g ≠ .erased)
    (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.ref ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs) .Mut])
    (hsigOut : info.sig.output = .ref ρ_g elemTy .Mut) (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hShape : SmgDerefMutRegShape info ρ_a ρ_g (.adt guardId [ρ_a] [elemTy] [] guardTrs))
    (hno_ni : info.sig.nestedInnerRegions.contains ρ_g = false)
    (hmi_eq : mainInSlotTysAt info ρ_g = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ_g = [(SymTy.adt guardId [ρ_a] [elemTy] [] guardTrs).eraseSlotTy])
    (helem_nb : elemTy.hasBorrows = false)
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ_a] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc)
    (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
          pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧
          hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (gdPt : PointeeInfo) (q : Qp) (p_gd p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : rw.H_T.HiTy)
          (_ : gdPt.layout = .Sized (Target.ptrSize T) (Target.ptrAlign T) ∧
            p_gd.aligned = true ∧ p_gd.ptr.metadata = none ∧
            p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
            SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
          lfn_wp pc TermPost mfn (spinMutexGuardDerefMutAuthSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br gdPt q p_gd p_mtx a u x))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
      pc.env.prog.functions.get fnName = some mfn →
      Σ' rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt,
        (∀ y : rw.H_T.HiTy, ⊢@{IProp GF} rw.Inv y) ∧
        smgOp = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ_a] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ_a] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd)) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  (mkSpinMutexGuardDerefMutPostB3aExternSpec sglob tbl TermPost MSpecs krate fnEnv funId fd hfind
    adtMap aliasFuel l1Env info hinf ρ_g ρ_a hne_g elemTy mtxTy guardId optGuardId
    hsigIn hsigOut hmut_true hShape hno_ni hmi_eq hmo_eq helem_nb hmtx_car hgd_car smgOp hCore hResolved).toExternFunCharon_derefMut
    hopaque ρ_g ρ_a hne_g guardId [ρ_a] [elemTy] [] guardTrs elemTy rfl (by simp [SymTy.hasBorrows])
    (fun hvalid hinst hadt fnName mfn hkey hfn γt a_adt mv ty cur => by
      obtain ⟨rw, _, hsmg_eq, _⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
      exact Eq.ndrec
        (motive := fun op : SmgOpaqueBorrowAdtSpec T GF Eff pc =>
          (op.ownAdt? hvalid.ctx γt guardId [ρ_a] [elemTy] [] guardTrs a_adt mv ty cur).isSome = true)
        (adp_spinMutexOpaqueHooks_ownAdt_guard_isSome rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon
          rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false
          hvalid.ctx γt [ρ_a] [elemTy] [] guardTrs a_adt mv ty cur)
        hsmg_eq.symm)
    hsigOut helem_nb hmut_true hShape hno_ni

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private noncomputable def mkSpinMutexLockStaticMode2Entry_fModel {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (sig_poly : SymFunSig) (gs : Gen.GenSubst)
    (callerOutlives : List (RegionVar × RegionVar)) (mtxTy guardSymTy : SymTy)
    (hsigIn : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs =
      [.ref .erased mtxTy .Shared])
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output =
      guardSymTy)
    (hnoMut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.hasNonStaticMutSignature =
      false)
    (hcar_mtx : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_gd : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d guardSymTy adtMap 64 = SpinMutexGuardVal Val)
    (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
    (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay) :
    let info := mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
    rightProdType (info.sig.inputs.map (evalHiCarrier krate fd_inst tc cv d · adtMap 64)) →
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        evalHiCarrier krate fd_inst tc cv d info.sig.output adtMap 64 ×
        BackClosureTuple Eff krate fd_inst tc cv d info adtMap
      else evalHiCarrier krate fd_inst tc cv d info.sig.output adtMap 64) :=
  fun a_args =>
    have hcar_mtx' : evalHiCarrier krate fd_inst tc cv d (.ref .erased mtxTy .Shared) adtMap 64 = MutexId := by
      rw [adp_evalHiCarrier_ref]; exact hcar_mtx tc cv lay d
    let mid : MutexId := cast hcar_mtx' (cast (by simp [hsigIn, rightProdType]) a_args)
    cast (by
      simp only [hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut]
      exact congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hcar_gd tc cv lay d).symm)
      (@spin_mutex_lock_itree Eff Val subVal mid)

/-- Canonical `CrateMode2FnEntry` builder for `'static` (`ρ = .erased`) `SpinMutex<T>::lock`. -/
@[reducible] noncomputable def mkSpinMutexLockStaticMode2Entry {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl)
    (adtMap : AdtCarrierMap) (sig_poly : SymFunSig) (gs : Gen.GenSubst)
    (callerOutlives : List (RegionVar × RegionVar)) (fnName : FnName)
    (mtxTy guardSymTy : SymTy)
    (hsigIn : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs =
      [.ref .erased mtxTy .Shared])
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output =
      guardSymTy)
    (hnoMut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.hasNonStaticMutSignature =
      false)
    (hcar_mtx : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_gd : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d guardSymTy adtMap 64 = SpinMutexGuardVal Val) :
    CrateMode2FnEntry Eff krate where
  polyFunId      := polyFunId
  fd_poly        := fd_poly
  fd_inst        := fd_inst
  adtMap         := adtMap
  sig_poly       := sig_poly
  gs             := gs
  callerOutlives := callerOutlives
  fnName         := fnName
  fModel         := mkSpinMutexLockStaticMode2Entry_fModel fd_poly fd_inst adtMap sig_poly gs
    callerOutlives mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd

/-- Per-instantiation resolution bundle for Mode-2 `'static` `SpinMutex<T>::lock`. -/
structure SpinMutexStaticMode2InstResolved (Val : Type)
    {krate : Crate} {fd_poly fd_inst : FunDecl} {adtMap : AdtCarrierMap}
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (mtxTy guardSymTy : SymTy)
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output = guardSymTy)
    (hcar_mtx : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_gd : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d guardSymTy adtMap 64 = SpinMutexGuardVal Val)
    (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap 64 ({} : CrateL1Env Eff krate fd_inst adtMap 64))
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  H_T      : HiTyRel T GF Eff pc
  H_mtx    : HiTyRel T GF Eff pc
  hres_mtx : hvalid.env.resolve? mtxTy = some H_mtx
  cfg      : SpinMutexLayoutCfg T pc H_T
  gcfg     : SpinMutexGuardLayoutCfg T cfg
  Inv      : H_T.HiTy → IProp GF
  γt_canon : LLBCThreadId
  mtxSem   : SemTyInterp T GF pc
  br       : SpinMutexSemBridge cfg mtxSem
  hpt_mtx  : H_mtx.semInterp.resolvedTy.pointee = gcfg.mtxPointee
  hH_mtx   : H_mtx = spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br
  hHi_T    : H_T.HiTy = Val
  hbr_mtx  : SpinMutexBridgeRel hvalid.env hvalid.ctx hvalid.bridge mtxTy H_mtx hres_mtx
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_mtx _ _ _ _) (by rw [hH_mtx]; rfl)
  hRet     : ∀ (γt : LLBCThreadId) (a_gd : hvalid.ctx.carrier guardSymTy) (rv : MrValue) (q : Qp)
      (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy),
    p_mtx.aligned = true ∧ SizedPlaceAddrBounds T p_mtx cfg.head.headSizeAndAlign.1 cfg.head.align →
    cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_gd _ _ _ _) a_gd =
      (⟨a.mutexId, cast hHi_T x⟩ : SpinMutexGuardVal Val) →
    rv = .Tuple [.Ptr p_mtx.ptr] →
    spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ⊢@{IProp GF}
      OwnCallRet hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec {} γt (cast (by rw [hsigOut]) a_gd) rv

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem adp_crateMode2FnEntry_evalWith_heq {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap)
    (a : rightProdType ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map hvalid.ctx.carrier)) :
    let h1 : rightProdType ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map hvalid.ctx.carrier) =
        rightProdType ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map
          (evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts · e.adtMap 64)) :=
      (congrArg (fun f => rightProdType ((mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives).sig.inputs.map f))
        (adp_carrier_adtMap_eq hvalid hadt)).symm
    HEq (e.evalWith pc hvalid hadt a)
      (e.fModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts (cast h1 a)) := by
  intro h1
  unfold CrateMode2FnEntry.evalWith
  exact cast_heq _ _

/-- Soundness theorem discharging `CrateFnSpecsCharon_loeb`'s `mode2Fns` obligation for
    `mkSpinMutexLockStaticMode2Entry` (threading `p_mtx.aligned` and `SizedPlaceAddrBounds` from
    `PlaceInboundsFor H_mtx p_mtx` into `rw.hRet` so `spinMutexOpaqueHooksToOwn` discharges directly). -/
theorem mkSpinMutexLockStaticMode2Entry_sound {Val : Type} [subVal : SpinMutexE Val -< Eff]
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (_ms : ∀ γt, SpinMutexMagicSub GF Eff Val (MSpecs γt))
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (polyFunId : FunDeclId) (fd_poly fd_inst : FunDecl) (adtMap : AdtCarrierMap)
    (sig_poly : SymFunSig) (gs : Gen.GenSubst) (callerOutlives : List (RegionVar × RegionVar))
    (fnName : FnName) (mtxTy guardSymTy : SymTy)
    (hsigIn : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.inputs =
      [.ref .erased mtxTy .Shared])
    (hsigOut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.output =
      guardSymTy)
    (hnoMut : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.hasNonStaticMutSignature =
      false)
    (hact : (mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives).sig.activeRegions = [])
    (hmtx_nb : mtxTy.hasBorrows = false)
    (hcar_mtx : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d mtxTy adtMap 64 = MutexId)
    (hcar_gd : ∀ (tc : Fin fd_inst.generics.numTypes → Type) (cv : Fin fd_inst.generics.numConsts → Int)
      (lay : Fin fd_inst.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd_inst tc cv lay),
      evalHiCarrier krate fd_inst tc cv d guardSymTy adtMap 64 = SpinMutexGuardVal Val)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap 64 ({} : CrateL1Env Eff krate fd_inst adtMap 64))
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (mfn : Function)
          (rw : SpinMutexStaticMode2InstResolved Val fnEnv sig_poly gs callerOutlives mtxTy guardSymTy hsigOut hcar_mtx hcar_gd hvalid hadt),
          ⌜pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
          ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal)
            (γt_call : LLBCThreadId) (Φ : SpinMutexGuardVal rw.H_T.HiTy → IProp GF)
            (_ : p_mtx.aligned = true ∧ p_mtx.ptr.metadata = none ∧
              SizedPlaceAddrBounds T p_mtx rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align),
            letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
            lfn_wp pc TermPost mfn (spinMutexLockWpSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd_inst adtMap 64 ({} : CrateL1Env Eff krate fd_inst adtMap 64))
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (mfn : Function),
        pc.env.prog.functions.get fnName = some mfn →
        SpinMutexStaticMode2InstResolved Val fnEnv sig_poly gs callerOutlives mtxTy guardSymTy hsigOut hcar_mtx hcar_gd hvalid hadt)
    (e : CrateMode2FnEntry Eff krate)
    (he : e = mkSpinMutexLockStaticMode2Entry (subVal := subVal) polyFunId fd_poly fd_inst adtMap sig_poly gs
      callerOutlives fnName mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd) :
    sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = e.adtMap) (mfn : Function)
        (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)),
        ⌜pc.env.prog.functions.get e.fnName = some mfn⌝ -∗
        lfn_wp pc TermPost mfn
          (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
            e.callerOutlives (e.evalWith pc hvalid hadt) binds fnEnv.opaqueSpec) := by
  subst he
  iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %mfn %binds %hfn
  let rw := hResolved hvalid hinst hadt mfn hfn
  have hcar_mtx' : hvalid.ctx.carrier mtxTy = MutexId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_mtx _ _ _ _
  have hcar_gd' : hvalid.ctx.carrier guardSymTy = SpinMutexGuardVal Val := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcar_gd _ _ _ _
  let info := mode2SigInfo sig_poly gs fd_poly.generics.numTraitClauses callerOutlives
  have h_in_res : rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
      hvalid.ctx.carrier (.ref .erased mtxTy .Shared) := by
    dsimp only [info]; rw [hsigIn]; rfl
  have h_ty_res : SpinMutexGuardVal Val =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    simp only [info, hnoMut, Bool.false_eq_true, ↓reduceIte, hsigOut, hcar_gd']
  have hev_pt :
      (mkSpinMutexLockStaticMode2Entry (subVal := subVal) polyFunId fd_poly fd_inst adtMap sig_poly gs
        callerOutlives fnName mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd).evalWith pc hvalid hadt binds.a_args =
        cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res)
          (@spin_mutex_lock_itree Eff Val subVal
            (cast hcar_mtx' (cast (hvalid.ctx.carrier_ref .erased mtxTy .Shared) (cast h_in_res binds.a_args)))) := by
    apply eq_of_heq
    refine (adp_crateMode2FnEntry_evalWith_heq
      (mkSpinMutexLockStaticMode2Entry (subVal := subVal) polyFunId fd_poly fd_inst adtMap sig_poly gs
        callerOutlives fnName mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd)
      hvalid hadt binds.a_args).trans ?_
    dsimp only [mkSpinMutexLockStaticMode2Entry, mkSpinMutexLockStaticMode2Entry_fModel]
    refine (cast_heq _ _).trans ?_
    refine HEq.trans ?_ (cast_heq _ _).symm
    apply heq_of_eq; congr 1; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
  ihave Hc := hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %mfn %rw []
  · isplitr; · { iexact Hsglob }; iexact Hspecs
  · ipureintro; exact ⟨hfn, rw.hres_mtx⟩
  unfold lfn_wp live_fn_wp
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasMode2FnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec binds γt args (.ref .erased mtxTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, _, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor .erased with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (sm_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec γt .erased mtxTy _ mv0 ty0
          binds.toCursor cur₁ hmtx_nb hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (sm_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec γt .erased mtxTy _ mv0 ty0
          binds.toCursor cur₁ b hmtx_nb hpop rw.hres_mtx) $$ Harg_hd with
        ⟨%hH, %⟨hmv0, hty0, hal_b, _, _, hrel⟩, _, Hshr, #Hinb⟩
      subst hmv0; subst hty0
      rcases b with ⟨b_in, b_H, b_pl, b_ln, b_q, b_ahi, b_w, b_u⟩
      dsimp only at hH hal_b hrel ⊢
      let a_mtx : rw.H_mtx.HiTy := hH ▸ b_ahi
      let a_id : SpinMutexId := cast (by rw [rw.hH_mtx]; rfl) a_mtx
      have hmid_eq : a_id.mutexId = cast hcar_mtx' (cast (hvalid.ctx.carrier_ref .erased mtxTy .Shared) (cast h_in_res binds.a_args)) :=
        (rw.hbr_mtx _ a_mtx).mp hrel
      have hshr_conv : b_H.shrHiPlace γt b_q b_pl b_ahi b_w b_u ⊢@{IProp GF}
          (spinMutexHiTyRelWithSem rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br).shrHiPlace γt b_q b_pl a_id () b_u := by
        have : ∀ (H₁ H₂ : HiTyRel T GF Eff pc) (h : H₁ = H₂) (a₁ : H₁.HiTy) (w₁ : H₁.ShrWit)
            (a₂ : H₂.HiTy) (w₂ : H₂.ShrWit), HEq a₁ a₂ → HEq w₁ w₂ →
            H₁.shrHiPlace γt b_q b_pl a₁ w₁ b_u ⊢@{IProp GF} H₂.shrHiPlace γt b_q b_pl a₂ w₂ b_u := by
          rintro _ _ rfl _ _ _ _ ha hw; cases eq_of_heq ha; cases eq_of_heq hw; exact BI.entails_refl
        have hw_heq : HEq b_w () := by
          have : ∀ (H₁ : HiTyRel T GF Eff pc) (h : H₁ = spinMutexHiTyRelWithSem rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br)
              (w₁ : H₁.ShrWit), HEq w₁ () := by
            rintro _ rfl ⟨⟩; exact .rfl
          exact this b_H (hH.trans rw.hH_mtx) b_w
        exact this b_H (spinMutexHiTyRelWithSem rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br)
          (hH.trans rw.hH_mtx) b_ahi b_w a_id ()
          (by dsimp only [a_id, a_mtx]; refine HEq.trans ?_ (cast_heq _ (hH ▸ b_ahi)).symm; cases hH; exact .rfl) hw_heq
      have hinb_conv : PlaceInboundsFor b_H b_pl ⊢@{IProp GF}
          ⌜SizedPlaceAddrBounds T b_pl rw.cfg.head.headSizeAndAlign.1 rw.cfg.head.align⌝ ∗
          live_place_inbounds T b_pl rw.cfg.head.headSizeAndAlign.1 := by
        subst hH; rw [rw.hH_mtx, placeInboundsFor_spinMutex rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br b_pl]
      icases hinb_conv $$ Hinb with ⟨%hb_mtx, #Hinb_live⟩
      icases hshr_conv $$ Hshr with Hshr_m
      let h_cast_hi : _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal Val) =
          _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal rw.H_T.HiTy) :=
        congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal X)) rw.hHi_T.symm
      let Φ_hi : SpinMutexGuardVal rw.H_T.HiTy → IProp GF := fun g_hi =>
        binds.Ψ (cast h_ty_res ⟨g_hi.mutexId, cast rw.hHi_T g_hi.val⟩)
      letI subHi : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost
            ((mkSpinMutexLockStaticMode2Entry (subVal := subVal) polyFunId fd_poly fd_inst adtMap sig_poly gs
              callerOutlives fnName mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd).evalWith pc hvalid hadt binds.a_args) binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost
            (@spin_mutex_lock_itree Eff rw.H_T.HiTy subHi a_id.mutexId) Φ_hi := by
        refine (congrArg (fun t => wpWith (MSpecs γt) ⊤ TermPost t binds.Ψ) hev_pt).trans ?_
        rw [adp_wpWith_cast_eq (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) h_ty_res) h_ty_res, ← hmid_eq]
        have h_lock_cast : cast h_cast_hi (@spin_mutex_lock_itree Eff Val subVal a_id.mutexId) =
            @spin_mutex_lock_itree Eff rw.H_T.HiTy subHi a_id.mutexId := by
          have : ∀ (X : Type) (h : X = Val),
              cast (congrArg (fun Y => _root_.ITree.ITree (termE ⊕ₑ Eff) (SpinMutexGuardVal Y)) h.symm)
                (@spin_mutex_lock_itree Eff Val subVal a_id.mutexId) =
              @spin_mutex_lock_itree Eff X (sm_cast_subeff h subVal) a_id.mutexId := by
            rintro _ rfl; rfl
          exact this rw.H_T.HiTy rw.hHi_T
        rw [← h_lock_cast]
        have h_sym := (sm_wpWith_cast_eq (MSpecs := MSpecs γt) (M := ⊤) (TermPost := TermPost)
          h_cast_hi (congrArg SpinMutexGuardVal rw.hHi_T.symm) (@spin_mutex_lock_itree Eff Val subVal a_id.mutexId) Φ_hi).symm
        refine Eq.trans ?_ h_sym
        congr 1; funext ⟨m, v⟩; dsimp only [Φ_hi]
        have hg_eq : (⟨m, v⟩ : SpinMutexGuardVal Val) =
            ⟨(cast (congrArg SpinMutexGuardVal rw.hHi_T.symm) ⟨m, v⟩).mutexId,
             cast rw.hHi_T (cast (congrArg SpinMutexGuardVal rw.hHi_T.symm) ⟨m, v⟩).val⟩ := by
          have : ∀ (X : Type) (h : X = Val),
              (⟨m, v⟩ : SpinMutexGuardVal Val) =
                ⟨(cast (congrArg SpinMutexGuardVal h.symm) ⟨m, v⟩).mutexId,
                 cast h (cast (congrArg SpinMutexGuardVal h.symm) ⟨m, v⟩).val⟩ := by
            rintro _ rfl; rfl
          exact this rw.H_T.HiTy rw.hHi_T
        rw [← hg_eq]
      have hwp_ent :
          wpWith (MSpecs γt) ⊤ TermPost
            ((mkSpinMutexLockStaticMode2Entry (subVal := subVal) polyFunId fd_poly fd_inst adtMap sig_poly gs
              callerOutlives fnName mtxTy guardSymTy hsigIn hsigOut hnoMut hcar_mtx hcar_gd).evalWith pc hvalid hadt binds.a_args) binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost
            (@spin_mutex_lock_itree Eff rw.H_T.HiTy subHi a_id.mutexId) Φ_hi :=
        hwp_cast ▸ BI.entails_refl
      icases hwp_ent $$ Hwp with Hwp
      irevert Hargs; rw [rw.hpt_mtx]; iintro Hargs
      icases (sm_extract_ptr_meta_of_frame_args1_any .Immutable rw.gcfg.mtxPointee
          (by rw [rw.gcfg.hmtx_pt_lay]; rfl) callee_fr mfn.args arg_ptrs b_pl hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1) $$ Hargs with
        ⟨%⟨hmeta_m, _⟩, Hargs⟩
      ihave Hcall := Hc $$ %b_q %b_pl %a_id %b_u %γt %Φ_hi %(⟨hal_b, hmeta_m, hb_mtx⟩)
      irevert Hcall; try unfold lfn_wp live_fn_wp
      iintro Hcall
      iapply Hcall $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %([(.Ptr b_pl.ptr, .Ptr (.Ref .Immutable rw.gcfg.mtxPointee))]) %callee_ret_ty
        [] [Hshr_m Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexLockWpSpec spinMutexUnsyncSpec
          isplitl [Hshr_m Hwp]
          · isplitr; · { ipureintro; rfl }
            isplitl [Hshr_m]; · { iexact Hshr_m }
            isplitr; · { iexact Hinb_live }
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        irevert Hpost; unfold spinMutexLockWpSpec spinMutexUnsyncSpec
        iintro ⟨⟨%hrv, %x, Hgd, HΦ⟩, Hpu'⟩
        iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hgd Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasMode2FnSpec; iunfold aeneasSigFnSpec
            let h_no : hvalid.ctx.carrier info.sig.output =
                (if info.sig.hasNonStaticMutSignature then
                  hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
                else hvalid.ctx.carrier info.sig.output) := by simp [info, hnoMut]
            let a_gd : hvalid.ctx.carrier guardSymTy := cast hcar_gd'.symm ⟨a_id.mutexId, cast rw.hHi_T x⟩
            let a_out : hvalid.ctx.carrier info.sig.output := cast (by rw [hsigOut]) a_gd
            let res_out := cast h_no a_out
            iexists res_out, {}, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [HΦ]
            · have hfx : cast h_ty_res ⟨a_id.mutexId, cast rw.hHi_T x⟩ = res_out := by
                dsimp only [res_out, a_out, a_gd]; apply eq_of_heq
                exact (cast_heq _ _).trans ((cast_heq h_no _).trans ((cast_heq _ _).trans (cast_heq hcar_gd'.symm _))).symm
              irevert HΦ; dsimp only [Φ_hi]; rw [hfx]; iintro HΦ; iexact HΦ
            isplitl [Hpu']; · { iexact Hpu' }
            rw [adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
            have ha_res : cast h_no.symm res_out = a_out := by
              dsimp only [res_out]; rw [cast_cast, cast_eq]
            rw [ha_res]
            isplitl [Hgd]
            · have ha_gd_eq : cast hcar_gd' a_gd = ⟨a_id.mutexId, cast rw.hHi_T x⟩ := by
                dsimp only [a_gd]; rw [cast_cast, cast_eq]
              iapply (rw.hRet γt a_gd rv b_q b_pl a_id b_u x ⟨hal_b, hb_mtx⟩ ha_gd_eq hrv); iexact Hgd
            · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hpool'

/-- Operational `LFnSpec` for `SpinMutex<T>::unlock(g: SpinMutexGuard<'a, T>)` consuming `g` by value,
    releasing the atomic spinlock via `spin_mutex_guard_drop_itree`, and returning `shrHiPlace` of `&'a SpinMutex<T>`. -/
noncomputable def spinMutexUnlockWpSpec {H_T : HiTyRel T GF Eff pc}
    (cfg : SpinMutexLayoutCfg T pc H_T) (gcfg : SpinMutexGuardLayoutCfg T cfg)
    (Inv : H_T.HiTy → IProp GF) (γt_canon : LLBCThreadId)
    (mtxSem : SemTyInterp T GF pc) (br : SpinMutexSemBridge cfg mtxSem)
    {Eff' : _root_.ITree.Effect.{0}} [SpinMutexE H_T.HiTy -< Eff']
    (MSpecs : MagicSpecs GF Eff') (TermPost : TerminationInfo → IProp GF)
    (Φ : Unit → IProp GF) (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : H_T.HiTy) :
    LFnSpec GF :=
  spinMutexUnsyncSpec
    (fun γt args => iprop(
      ⌜args = [(.Tuple [.Ptr p_mtx.ptr], gcfg.guardTy)]⌝ ∗
      spinMutexGuardRel cfg Inv γt_canon γt q a u p_mtx x (.Tuple [.Ptr p_mtx.ptr]) ∗
      wpWith MSpecs ⊤ TermPost (spin_mutex_guard_drop_itree (Eff := Eff') ⟨a.mutexId, x⟩) Φ))
    (fun γt rv => iprop(
      ⌜rv = unitValue⌝ ∗
      (spinMutexHiTyRelWithSem cfg Inv γt_canon mtxSem br).shrHiPlace γt q p_mtx a () u ∗
      Φ ()))

/-- Layer-1 `PolyFnITreeModel` for Mode-1 `SpinMutex<T>::unlock(g: SpinMutexGuard<'a, T>)` via `SpinMutexEffDispatch`. -/
noncomputable def spinMutexUnlockMode1PolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat} {guardTrs : List SymTraitRef}
    (dispatch : SpinMutexEffDispatch Eff) (info : InferredSigSlots)
    (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy : SymTy) (guardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.adt guardId [ρ] [elemTy] [] guardTrs])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 =
        SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tc cv lay d param =>
    match dispatch (evalHiCarrier krate fd tc cv d elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported SpinMutex<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : SpinMutexE Val -< Eff := subVal
      let g : SpinMutexGuardVal Val :=
        cast (congrArg SpinMutexGuardVal hEq)
          (cast (hgd_car tc cv lay d) (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param))
      cast (by simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, adp_evalHiCarrier_unit])
        (@spin_mutex_guard_drop_itree Eff Val subVal g)

/-- Direct Mode-1 `OwnStateSpecs.ExternFunCharon` packager for `SpinMutex<T>::unlock(g: SpinMutexGuard<'a, T>)` (`[P1-4]`). -/
noncomputable def mkSpinMutexUnlockMode1ExternFunCharon {guardTrs : List SymTraitRef}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables) (TermPost : TerminationInfo → IProp GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : SpinMutexEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased)
    (elemTy mtxTy : SymTy) (guardId optGuardId : TypeDeclId)
    (hsigIn : info.sig.inputs = [.adt guardId [ρ] [elemTy] [] guardTrs])
    (hsigOut : info.sig.output = .unit) (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (hmtx_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay), evalHiCarrier krate fd tc cv d mtxTy adtMap 64 = MutexId)
    (hgd_car : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
      (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      evalHiCarrier krate fd tc cv d (.adt guardId [ρ] [elemTy] [] guardTrs) adtMap 64 = SpinMutexGuardVal (evalHiCarrier krate fd tc cv d elemTy adtMap 64))
    (smgOp : SmgOpaqueBorrowAdtSpec T GF Eff pc) (hopaque : fnEnv.opaqueSpec = smgOp.toOpaqueBorrowAdtSpec)
    (hCore : sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function) (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt) (subVal : SpinMutexE rw.Val -< Eff),
        ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧ pc.env.prog.functions.get fnName = some mfn ∧
          hvalid.env.resolve? elemTy = some rw.H_T ∧ hvalid.env.resolve? mtxTy = some rw.H_mtx⌝ -∗
        ∀ (q : Qp) (p_mtx : MrPlace) (a : SpinMutexId) (u : LLBCVal) (x : rw.H_T.HiTy) (γt_call : LLBCThreadId) (Φ : Unit → IProp GF),
          letI : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
          lfn_wp pc TermPost mfn (spinMutexUnlockWpSpec rw.cfg rw.gcfg rw.Inv rw.γt_canon rw.mtxSem rw.br (MSpecs γt_call) TermPost Φ q p_mtx a u x))
    (hResolved : ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env) (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
      tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName → pc.env.prog.functions.get fnName = some mfn →
      Σ' (rw : SpinMutexGuardConcreteResolved elemTy mtxTy guardId optGuardId hmtx_car hvalid hadt)
          (subVal : SpinMutexE rw.Val -< Eff) (_ms : ∀ γt, SpinMutexMagicSub GF Eff rw.Val (MSpecs γt)),
        dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64) =
          some ⟨rw.Val, ⟨(congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el⟩, subVal⟩ ∧
        smgOp = spinMutexOpaqueHooks rw.cfg rw.gcfg rw.ocfg rw.Inv rw.γt_canon rw.mtxSem rw.br rw.hHi_T guardId optGuardId rw.decodeGuard? rw.decodeOptGuard? false ∧
        ∀ (a_gd : hvalid.ctx.carrier (.adt guardId [ρ] [elemTy] [] guardTrs)),
          rw.decodeGuard? hvalid.ctx [ρ] [elemTy] [] guardTrs a_gd =
            some (cast (by unfold PolyTyCtx.carrier; rw [hadt, hgd_car]; exact congrArg SpinMutexGuardVal ((congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el)) a_gd))
    (hcodec_none : ∀ (tc : Fin fd.generics.numTypes → Type) (cv : Fin fd.generics.numConsts → Int)
        (lay : Fin fd.generics.numTypes → RustLayout) (d : TraitDictTuple Eff krate fd tc cv lay),
      (∀ ft a, (l1Env.adtCodecOf tc cv lay d).unpackStruct? guardId [ρ] [elemTy] [] guardTrs ft a = none) ∧
      (∀ a, (l1Env.adtCodecOf tc cv lay d).unpackVariant? guardId [ρ] [elemTy] [] guardTrs a = none) := by
      intro _ _ _ _; exact ⟨fun _ _ => rfl, fun _ => rfl⟩) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel; l1Env := l1Env
  info := info; hinf := hinf; pureShrOk := true
  fModel := spinMutexUnlockMode1PolyITreeModel dispatch info hinf ρ elemTy guardId hsigIn hsigOut hnoMut hgd_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, subVal, _ms, hdisp, hop, hdec_gd⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    ihave Hc := hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw %subVal []
    · isplitr; · { iexact Hsglob }; iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn, rw.hres_T, rw.hres_mtx⟩
    unfold lfn_wp live_fn_wp
    iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
      %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
    iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
    icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
    let guardSymTy := SymTy.adt guardId [ρ] [elemTy] [] guardTrs
    have hbor_gd : (SymTy.adt guardId [ρ] [elemTy] [] guardTrs).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hne_b : (ρ != .erased) = true := bne_iff_ne.mpr hne
    icases (sm_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec binds γt args guardSymTy hsigIn) $$ HownArgs with
      ⟨%mv0, %ty0, %hargs_eq, %⟨hok, hrem⟩, Harg_hd⟩
    subst hargs_eq
    rw [hopaque, hop, popCallValBindsVal.eq_def] at hok hrem; dsimp only [guardSymTy] at hok hrem
    simp only [hbor_gd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
      toOpaque_popAdt, spinMutexOpaqueHooks, hne_b] at hok hrem
    unfold smgPopCallShrBind callBindCursorToSmg AeneasCallBinds.toCursor at hok hrem; dsimp only at hok hrem
    cases hsb : binds.shrBinds ρ with
    | nil =>
      rw [hsb] at hok; dsimp only [Option.map] at hok
      have huns' : ∀ ft a, hvalid.ctx.adtCodec.unpackStruct? guardId [ρ] [elemTy] [] guardTrs ft a = none := by
        rw [hvalid.hstd]; exact (hcodec_none _ _ _ _).1
      have hunv' : ∀ a, hvalid.ctx.adtCodec.unpackVariant? guardId [ρ] [elemTy] [] guardTrs a = none := by
        rw [hvalid.hstd]; exact (hcodec_none _ _ _ _).2
      rw [popProjAdtBinds.eq_def] at hok
      simp only [hbor_gd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hok
      split at hok <;> simp only [huns', hunv', Bool.and_false] at hok <;> exact False.elim (Bool.noConfusion hok)
    | cons b_mtx rest =>
      rw [hsb] at hok hrem; dsimp only [Option.map, callBindCursorMergeFromSmg] at hok hrem
      have hrest_nil : rest = [] := by simpa using (hrem ρ).2.2.1
      subst hrest_nil
      have hcomp_nil : binds.compoundShrBinds ρ = [] := List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp (hrem ρ).2.2.2.1)
      have hpop_smg : smgPopCallShrBind (callBindCursorToSmg binds.toCursor) ρ =
          (some b_mtx, { callBindCursorToSmg binds.toCursor with shrBinds := fun r => if r == ρ then [] else binds.shrBinds r }) := by
        unfold smgPopCallShrBind callBindCursorToSmg AeneasCallBinds.toCursor; dsimp only; rw [hsb]
      have harg_ent : ∀ (a0 : hvalid.ctx.carrier guardSymTy),
          ownCallValCore hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec γt 32 false guardSymTy a0 mv0 ty0 binds.toCursor ⊢@{IProp GF} _ :=
        fun a0 => by
          conv =>
            lhs
            rw [hopaque, hop, ownCallValCore.eq_def]
            dsimp only [guardSymTy]
            simp only [hbor_gd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
              toOpaque_ownAdt, spinMutexOpaqueHooks, cast_eq, hne_b, hpop_smg, hdec_gd a0, Option.map,
              smgOptShrBindMatchesMtx, smgGuardRelOpt]
      icases (harg_ent _) $$ Harg_hd with ⟨%q, %p_mtx, %a_id, %u, %x, %⟨hg_eq, _hsb_mtx, hmv0, hty0⟩, ⟨%⟨hb_pl, hb_q, hb_u, hH_b, ha_b⟩, #Haddr_b⟩, Hgd⟩
      subst hmv0; subst hty0
      have hEl : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap 64 = rw.Val :=
        (congrFun (adp_carrier_adtMap_eq hvalid hadt) elemTy).trans rw.hcar_el
      have hT0 : Unit = ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
        simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, adp_evalHiCarrier_unit]
      have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output × BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        unfold ReturnAndBackTuple; rw [hinf]; dsimp only; unfold PolyTyCtx.carrier; rw [hadt]
      let res_val := cast (hT0.trans hT_out) ()
      let Φ_hi : Unit → IProp GF := fun u_ret => binds.Ψ (cast (hT0.trans hT_out) u_ret)
      letI subHi : SpinMutexE rw.H_T.HiTy -< Eff := sm_cast_subeff rw.hHi_T subVal
      have hit_eq :
          cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (spinMutexUnlockMode1PolyITreeModel dispatch info hinf ρ elemTy guardId hsigIn hsigOut hnoMut hgd_car
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
          cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hT0.trans hT_out))
            (@spin_mutex_guard_drop_itree Eff rw.H_T.HiTy subHi ⟨a_id.mutexId, x⟩) := by
        unfold spinMutexUnlockMode1PolyITreeModel; rw [hdisp]; dsimp only
        have hg_val :
            cast (congrArg SpinMutexGuardVal hEl)
              (cast (hgd_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
                (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
                  (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
            (⟨a_id.mutexId, cast rw.hHi_T x⟩ : SpinMutexGuardVal rw.Val) := by
          refine Eq.trans ?_ hg_eq; apply eq_of_heq
          exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
        rw [hg_val]
        have hdrop_hi :
            (@spin_mutex_guard_drop_itree Eff rw.Val subVal ⟨a_id.mutexId, cast rw.hHi_T x⟩) =
            (@spin_mutex_guard_drop_itree Eff rw.H_T.HiTy subHi ⟨a_id.mutexId, x⟩) := by
          have : ∀ (X : Type) (h : X = rw.Val) (v : X),
              @spin_mutex_guard_drop_itree Eff rw.Val subVal ⟨a_id.mutexId, cast h v⟩ =
              @spin_mutex_guard_drop_itree Eff X (sm_cast_subeff h subVal) ⟨a_id.mutexId, v⟩ := by rintro _ rfl _; rfl
          exact this rw.H_T.HiTy rw.hHi_T x
        rw [hdrop_hi]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hwp_ent :
          wpWith (MSpecs γt) ⊤ TermPost
            ((fun a_args =>
              cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
                (spinMutexUnlockMode1PolyITreeModel dispatch info hinf ρ elemTy guardId hsigIn hsigOut hnoMut hgd_car
                  hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                  (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ ⊢@{IProp GF}
          wpWith (MSpecs γt) ⊤ TermPost (@spin_mutex_guard_drop_itree Eff rw.H_T.HiTy subHi ⟨a_id.mutexId, x⟩) Φ_hi := by
        dsimp only; rw [hit_eq, adp_wpWith_cast_eq _ (hT0.trans hT_out)]
      icases hwp_ent $$ Hwp with Hwp'
      ihave Hcall := Hc $$ %q %p_mtx %a_id %u %x %γt %Φ_hi
      iapply Hcall $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs %([(.Tuple [.Ptr p_mtx.ptr], rw.gcfg.guardTy)]) %callee_ret_ty
        [] [Hgd Hwp' Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold spinMutexUnlockWpSpec spinMutexUnsyncSpec
          isplitl [Hgd Hwp']; · { isplitr; · { ipureintro; rfl }; isplitl [Hgd]; · { iexact Hgd }; iexact Hwp' }; iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold spinMutexUnlockWpSpec at Hpost; iunfold spinMutexUnsyncSpec at Hpost
        icases Hpost with ⟨⟨%hrv, Hshr_m, HΦ⟩, Hpu'⟩
        iapply Hcont $$ %rv %cth [] [HΦ Hpu' Hshr_m Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
            iexists res_val, ({} : CallBindCursor T GF Eff pc), ({} : DagWirePreds T GF Eff pc hvalid.ctx)
            isplitl [HΦ]; · { iexact HΦ }; isplitl [Hpu']; · { iexact Hpu' }
            rw [adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
            let res_u : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
            isplitr [Hshr_m]
            · have hunit_nb : SymTy.unit.hasBorrows = false := by simp [SymTy.hasBorrows]
              have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_unit]
              have hrel_u : hvalid.bridge.rel .unit (unitHiTyRel pc) hres_u (cast (by rw [hsigOut]) res_u) () :=
                (hvalid.bridge.rel_unit hres_u (cast (by rw [hsigOut]) res_u) ()).mpr True.intro
              iapply (adp_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge fnEnv.opaqueSpec γt info res_u rv .unit hsigOut hunit_nb hres_u () hrel_u)
              iapply (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () rv).mpr; ipureintro; exact hrv
            · have hshr_b : (spinMutexHiTyRelWithSem rw.cfg rw.Inv rw.γt_canon rw.mtxSem rw.br).shrHiPlace γt q p_mtx a_id () u ⊢@{IProp GF}
                  b_mtx.H_in.shrHiPlace γt b_mtx.q b_mtx.place b_mtx.a_hi b_mtx.w b_mtx.u := by
                rcases b_mtx with ⟨bi, bH, bpl, bln, bq, ba, bw, bu⟩; dsimp only at hb_pl hb_q hb_u hH_b ha_b ⊢
                subst hb_pl; subst hb_q; subst hb_u; subst hH_b; subst ha_b; cases bw; exact BI.entails_refl
              icases hshr_b $$ Hshr_m with Hshr_b
              unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro Hpool_s _
              have hinp : OwnOpaqueShrAdtInputs hvalid.ctx fnEnv.opaqueSpec binds γt ρ = iprop(emp) := by unfold OwnOpaqueShrAdtInputs; rw [hcomp_nil]; rfl
              rw [hsb, hcomp_nil, hinp]; imodintro
              isplitl [Hpool_s]; · { iexact Hpool_s }
              isplitl [Hshr_b]; · { iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; isplitr; · { iexact Haddr_b }; iexact Hshr_b }
              isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }; itrivial
          · iexact Hpool'

end SpinMutexOwnStateAdapters

/-! ## Section 3: Shared `PrintE` + `minirust_print(x: u64)` Harness (§2.1) -/

section PrintEHarness

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- `MagicSpecs GF PrintE` built via `MagicSpecs.ofHoare` over `output_is stdout` (zero extra ghost
    functors required inside closed `AeneasGF`). -/
noncomputable def printMagicSpecs (stdout : Specr.DynWrite := .Stdout) : MagicSpecs GF PrintE :=
  MagicSpecs.ofHoare fun q =>
    match q with
    | .printStdout text =>
      some {
        Idx  := String
        Pre  := fun s_prev => output_is stdout s_prev
        Post := fun s_prev _ => output_is stdout (s_prev ++ text)
      }
    | .printStderr _ => none

omit [BasicMemGS X86_64 GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Step rule for `PrintE.printStdout text` in any effect stack `[PrintE -< Eff]` backed by
    `printMagicSpecs stdout`. -/
theorem wpWith_printStdout {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    {MSpecs : MagicSpecs GF Eff} {TermPost : TerminationInfo → IProp GF}
    {stdout : Specr.DynWrite}
    (hsub : ∀ (s : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (printMagicSpecs (GF := GF) stdout).run (.printStdout s) M Ψ ⊢@{IProp GF}
        MSpecs.run (sub.map (.printStdout s)).1 M (fun o => Ψ ((sub.map (.printStdout s)).2 o)))
    (s_prev text : String) (Φ : Unit → IProp GF) :
    output_is stdout s_prev ∗ (output_is stdout (s_prev ++ text) -∗ Φ ()) ⊢@{IProp GF}
      wpWith MSpecs ⊤ TermPost (PrintE.printStdout (E := termE ⊕ₑ Eff) text) Φ := by
  iintro ⟨Hout, Hk⟩
  have htr : (PrintE.printStdout (E := termE ⊕ₑ Eff) text : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) =
      _root_.ITree.ITree.vis (Sum.inr (sub.map (.printStdout text)).1)
        (fun o => _root_.ITree.ITree.ret ((sub.map (.printStdout text)).2 o)) := rfl
  rw [htr, wpWith_vis_eff]; simp only [wpWith_ret, MagicSpecs.run_fupd]
  iapply (hsub text ⊤ Φ)
  unfold printMagicSpecs MagicSpecs.ofHoare
  dsimp only
  imodintro
  isplitr; · ipureintro; exact LawfulSet.empty_subset
  iexists s_prev
  isplitl [Hout]; · iexact Hout
  iintro %_ Hout'
  imodintro
  iapply Hk; iexact Hout'

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `extern "C" fn minirust_print(x: u64)` matching
    `Gcd.lean`'s `printSpec`. -/
noncomputable def minirustPrintLFnSpec (stdout : Specr.DynWrite) (x : U64) (s_prev : String) :
    LFnSpec GF where
  Pre _ args := iprop(⌜args = [(.Int x.val, .Int ⟨.Unsigned, ⟨8⟩⟩)]⌝ ∗ output_is stdout s_prev)
  Post _ rv := iprop(⌜rv = unitValue⌝ ∗ output_is stdout (s_prev ++ toString x.toNat ++ "\n"))

/-- Layer-1 `ITree` model for `minirust_print(x: u64)` over `[PrintE -< Eff]`. -/
noncomputable def minirustPrintPolyITreeModel {Eff : _root_.ITree.Effect.{0}} [PrintE -< Eff]
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    let x : U64 := cast (by
      simp [ParamTuple, hinf, hsigIn, rightProdType, adp_evalHiCarrier_uint]) param
    cast (by
      simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, adp_evalHiCarrier_unit])
      (PrintE.printStdout (E := termE ⊕ₑ Eff) (toString x.toNat ++ "\n"))

omit [BasicMemGS X86_64 GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Consuming-polarity elimination coupling for `PrintE -< Eff` (`printMagicSpecs` + `.sum`). -/
theorem printMagicSpecs_elim (stdout : Specr.DynWrite) (text : String) (M : CoPset)
    (Ψ : Unit → IProp GF) :
    (printMagicSpecs (GF := GF) stdout).run (.printStdout text) M Ψ ⊢@{IProp GF}
      |={M}=> ∃ s_prev : String, output_is stdout s_prev ∗
        (output_is stdout (s_prev ++ text) ={M}=∗ Ψ ()) := by
  unfold printMagicSpecs MagicSpecs.ofHoare; dsimp only
  iintro H; imod H with ⟨%_, %s_prev, Hout, Hk⟩; imodintro
  iexists s_prev; isplitl [Hout]; · { iexact Hout }
  iintro Hout'; imod Hk $$ %() Hout' with HΨ; imodintro; iexact HΨ

/-- Lift `minirustPrintLFnSpec` into `OwnStateSpecs.aeneasPolyFnSpec` over `[PrintE -< Eff]`. -/
theorem minirustPrint_aeneasPolyFnSpec_of_core {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    {pc : ProgCtx X86_64}
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hPrintElim : ∀ (γt : LLBCThreadId) (text : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (MSpecs γt).run (sub.map (.printStdout text)).1 M
        (fun o => Ψ ((sub.map (.printStdout text)).2 o)) ⊢@{IProp GF}
        |={M}=> ∃ s_prev : String, output_is pc.env.stdout s_prev ∗
          (output_is pc.env.stdout (s_prev ++ text) ={M}=∗ Ψ ()))
    (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (binds : AeneasCallBinds X86_64 GF Eff pc hvalid.ctx info)
    (mfn : MiniRust.Function)
    (opaqueSpec : OpaqueBorrowAdtSpec X86_64 GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (x : U64) (s_prev : String),
      lfn_wp pc TermPost mfn (minirustPrintLFnSpec pc.env.stdout x s_prev)) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (minirustPrintPolyITreeModel info hinf hsigIn hsigOut hnoMut)
          binds hadt opaqueSpec) := by
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (sm_ownCallArgs_1 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.scalar (.Integer (.Unsigned .U64))) hsigIn) $$ HownArgs with
    ⟨%mv₀, %ty₀, %hargs_eq, _, Hcore_arg⟩
  subst hargs_eq
  let a₀ : hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .U64))) := cast (by rw [hsigIn]; rfl) binds.a_args
  have hnb_u64 : (SymTy.scalar (.Integer (.Unsigned .U64))).hasBorrows = false := by simp [SymTy.hasBorrows]
  irevert Hcore_arg
  rw [sm_ownCallValCore_borrowFree hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt false
      (.scalar (.Integer (.Unsigned .U64))) a₀ mv₀ ty₀ binds.toCursor hnb_u64]
  iintro Hbf
  let al64 : Align := ⟨(UIntTy.toMiniIntType X86_64 .U64).size.bytesNat.log2⟩
  have hsz64 := UIntTy.toMiniIntType_validSize_x86_64 .U64
  have hal64 := UIntTy.toMiniIntType_align?_x86_64 .U64
  have hres64 : hvalid.env.resolve? (.scalar (.Integer (.Unsigned .U64))) =
      some (uScalarHiTyRel pc .U64 al64 hsz64 hal64) := by
    dsimp only [HiTypeEnv.resolve?]
    rw [resolveSymHiTyRel?_uint, resolveUScalarHiTyRel?_x86_64]
  icases (sm_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
      (.scalar (.Integer (.Unsigned .U64))) a₀ mv₀ ty₀ hres64) $$ Hbf with
    ⟨%x_hi, %⟨hty₀, hrel64⟩, Hmv₀⟩
  icases (uScalarHiTyRel_hiOwnVal_iff pc .U64 al64 hsz64 hal64 γt x_hi mv₀).mp $$ Hmv₀ with %hmv₀
  have hty_mr : ty₀ = .Int ⟨.Unsigned, ⟨8⟩⟩ := by
    rw [hty₀, uScalarHiTyRel_resolvedTy]; rfl
  let x_u64 : U64 := cast (hvalid.ctx.carrier_uint .U64) a₀
  have hx_val : x_u64.val = x_hi.val :=
    (hvalid.bridge.rel_uint .U64 al64 hsz64 hal64 hres64 a₀ x_hi).mp hrel64
  have hmv_u64 : mv₀ = Value.Int x_u64.val :=
    hmv₀.trans (congrArg Value.Int hx_val.symm)
  have hargs_mr : ([(mv₀, ty₀)] : List (MrValue × _root_.MiniRust.Ty)) =
      [(Value.Int x_u64.val, _root_.MiniRust.Ty.Int ⟨.Unsigned, ⟨8⟩⟩)] :=
    congrArg (fun p => [p]) (Prod.ext hmv_u64 hty_mr)
  have hargs_ent :
      live_frame_args_pts X86_64 pc.env callee_fr mfn.args arg_ptrs [(mv₀, ty₀)] ⊢@{IProp GF}
      live_frame_args_pts X86_64 pc.env callee_fr mfn.args arg_ptrs
        [(Value.Int x_u64.val, _root_.MiniRust.Ty.Int ⟨.Unsigned, ⟨8⟩⟩)] :=
    hargs_mr ▸ BI.entails_refl
  have hx_eq_param :
      cast (by simp [ParamTuple, hinf, hsigIn, rightProdType, adp_evalHiCarrier_uint])
        (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args) = x_u64 := by
    dsimp only [x_u64, a₀]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  have hT0 : Unit =
      ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel := by
    simp [ReturnAndBackTuple, hinf, hnoMut, hsigOut, adp_evalHiCarrier_unit]
  have hT_out : ReturnAndBackTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      (if info.sig.hasNonStaticMutSignature then
        hvalid.ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
      else hvalid.ctx.carrier info.sig.output) := by
    unfold ReturnAndBackTuple; rw [hinf]; dsimp only
    have hc := congrFun (adp_carrier_adtMap_eq hvalid hadt) info.sig.output
    unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]
  let res_val : (if info.sig.hasNonStaticMutSignature then
      hvalid.ctx.carrier info.sig.output ×
      BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
    else hvalid.ctx.carrier info.sig.output) := cast (hT0.trans hT_out) ()
  let text := toString x_u64.toNat ++ "\n"
  have hit_eq :
      cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
        (minirustPrintPolyITreeModel info hinf hsigIn hsigOut hnoMut
          hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
          (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)) =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) (hT0.trans hT_out))
        (PrintE.printStdout (E := termE ⊕ₑ Eff) text) := by
    unfold minirustPrintPolyITreeModel; dsimp only
    rw [hx_eq_param]; apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  have hwp_print :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (minirustPrintPolyITreeModel info hinf hsigIn hsigOut hnoMut
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ =
      (MSpecs γt).run (sub.map (.printStdout text)).1 ⊤
        (fun o => binds.Ψ (cast (hT0.trans hT_out) ((sub.map (.printStdout text)).2 o))) := by
    dsimp only
    rw [hit_eq, adp_wpWith_cast_eq _ (hT0.trans hT_out)]
    have htr : (PrintE.printStdout (E := termE ⊕ₑ Eff) text : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) =
        _root_.ITree.ITree.vis (Sum.inr (sub.map (.printStdout text)).1)
          (fun o => _root_.ITree.ITree.ret ((sub.map (.printStdout text)).2 o)) := rfl
    rw [htr, wpWith_vis_eff]; simp only [wpWith_ret, MagicSpecs.run_fupd]
  have hwp_ent :
      wpWith (MSpecs γt) ⊤ TermPost
        ((fun a_args =>
          cast (adp_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
            (minirustPrintPolyITreeModel info hinf hsigIn hsigOut hnoMut
              hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (adp_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args))) binds.a_args) binds.Ψ ⊢@{IProp GF}
      (MSpecs γt).run (sub.map (.printStdout text)).1 ⊤
        (fun o => binds.Ψ (cast (hT0.trans hT_out) ((sub.map (.printStdout text)).2 o))) :=
    hwp_print ▸ BI.entails_refl
  icases hwp_ent $$ Hwp with Hrun
  iapply threadWP_fupd
  imod (hPrintElim γt text ⊤ (fun u => binds.Ψ (cast (hT0.trans hT_out) u))) $$ Hrun with ⟨%s_prev, Hout, Hk_print⟩
  imodintro
  icases hargs_ent $$ Hargs with Hargs'
  have hp' := hargs_mr ▸ hp
  iapply Hcore $$ %x_u64 %s_prev %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(.Int x_u64.val, .Int ⟨.Unsigned, ⟨8⟩⟩)])
    %callee_ret_ty [] [Hout Hpool] Hret Hargs' Hdst [Hcont Hk_print Hpool_u]
  · ipureintro; exact hp'
  · isplitl [Hout]
    · unfold minirustPrintLFnSpec; isplitr; · { ipureintro; rfl }; iexact Hout
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold minirustPrintLFnSpec at Hpost
    icases Hpost with ⟨%hrv, Hout'⟩
    have hout_assoc :
        output_is (GF := GF) pc.env.stdout (s_prev ++ toString x_u64.toNat ++ "\n") =
        output_is (GF := GF) pc.env.stdout (s_prev ++ text) := by
      dsimp only [text]; rw [String.append_assoc]
    have hout_ent :
        output_is (GF := GF) pc.env.stdout (s_prev ++ toString x_u64.toNat ++ "\n") ⊢@{IProp GF}
        output_is (GF := GF) pc.env.stdout (s_prev ++ text) :=
      hout_assoc ▸ BI.entails_refl
    icases hout_ent $$ Hout' with Hout''
    iapply threadWP_fupd
    imod Hk_print $$ Hout'' with Hψ
    imodintro
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
        iexists res_val, ({} : CallBindCursor X86_64 GF Eff pc), ({} : DagWirePreds X86_64 GF Eff pc hvalid.ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u]; · iexact Hpool_u
        rw [adp_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]; dsimp only
        let res_u : hvalid.ctx.carrier info.sig.output := cast (by rw [hnoMut]; rfl) res_val
        isplitr
        · have hunit_nb : SymTy.unit.hasBorrows = false := by simp [SymTy.hasBorrows]
          have hres_u : hvalid.env.resolve? .unit = some (unitHiTyRel pc) := by
            dsimp only [HiTypeEnv.resolve?]; rw [resolveSymHiTyRel?_unit]
          have hrel_u : hvalid.bridge.rel .unit (unitHiTyRel pc) hres_u (cast (by rw [hsigOut]) res_u) () :=
            (hvalid.bridge.rel_unit hres_u (cast (by rw [hsigOut]) res_u) ()).mpr True.intro
          iapply (adp_ownCallRet_borrowFree_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec γt info
            res_u rv .unit hsigOut hunit_nb hres_u () hrel_u)
          iapply (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () rv).mpr
          ipureintro; exact hrv
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Package `extern "C" fn minirust_print(x: u64)` as an `ExternFunCharon` over `[PrintE -< Eff]`. -/
noncomputable def mkMinirustPrintExternFunCharon {Eff : _root_.ITree.Effect.{0}} [sub : PrintE -< Eff]
    {pc : ProgCtx X86_64} (sglob : StaticGlobalEnv X86_64 GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (hPrintElim : ∀ (γt : LLBCThreadId) (text : String) (M : CoPset) (Ψ : Unit → IProp GF),
      (MSpecs γt).run (sub.map (.printStdout text)).1 M
        (fun o => Ψ ((sub.map (.printStdout text)).2 o)) ⊢@{IProp GF}
        |={M}=> ∃ s_prev : String, output_is pc.env.stdout s_prev ∗
          (output_is pc.env.stdout (s_prev ++ text) ={M}=∗ Ψ ()))
    (krate : Crate) (fnEnv : CrateFnEnv X86_64 GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .U64))])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (fnName : FnName) (mfn : MiniRust.Function),
          ⌜tbl.fnOfKey { funId := funId, env := { tyArgs := [], constArgs := [], traitArgs := [] } } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (x : U64) (s_prev : String),
            lfn_wp pc TermPost mfn (minirustPrintLFnSpec pc.env.stdout x s_prev))
    (hMonoEmp : ∀ (hvalid : ValidHiInst X86_64 GF Eff pc krate fd adtMap aliasFuel l1Env),
      hvalid.hκ.monoEnv = { tyArgs := [], constArgs := [], traitArgs := [] }) :
    ExternFunCharon X86_64 GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := minirustPrintPolyITreeModel info hinf hsigIn hsigOut hnoMut
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %_hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    rw [hMonoEmp hvalid] at hkey
    iapply (minirustPrint_aeneasPolyFnSpec_of_core MSpecs TermPost hPrintElim hvalid hadt info hinf
      hsigIn hsigOut hnoMut hact binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %fnName %mfn
    · { isplitr; · { iexact Hsglob }; iexact Hspecs }
    · { ipureintro; exact ⟨hkey, hfn⟩ }

end PrintEHarness

end Aeneas.Stdlib
