/-
  High-Level `aeneasSigFnSpec`, `aeneasPolyFnSpec`, & `ExternFunCharon` Bridges for `core::cell::Cell<T>`
  (`Aeneas.Stdlib.CellOpsWP`, Milestone `M72`).

  Wave-4A Part A companion module connecting `CellAndArcOpsWPCore` (`M72a1`) directly to
  `OwnStateSpecs` (`M47`):
  - **Section 1**: `PolyTyCtx` / `ParamTuple` / `ReturnAndBackTuple` / `PlaceInboundsFor` / `CellE`
      subeffect helpers, `CellBridgeRel` / `CellEraseCompat`, `CellInstResolved` (strictly
      projection-only on `ValidHiInst`), and `OwnCallArgs` / `OwnCallRet` helpers.
  - **Section 2**: `Cell<T>::new(val) -> Cell<T>` (`aeneasSigFnSpec`, `aeneasPolyFnSpec`,
      `mkCellNewExternFunCharon`).
  - **Section 3**: `Cell<T>::get(&self) -> T` (`[HiCopy H_T]`, `aeneasSigFnSpec`,
      `aeneasPolyFnSpec`, `mkCellGetExternFunCharon`).
  - **Section 4**: `Cell<T>::set(&self, val)` (`aeneasSigFnSpec`, `aeneasPolyFnSpec`,
      `mkCellSetExternFunCharon`).
  - **Section 5**: `Cell<T>::replace(&self, val) -> T` (`aeneasSigFnSpec`, `aeneasPolyFnSpec`,
      `mkCellReplaceExternFunCharon`).
  - **Section 6**: `Cell<T>::into_inner(self) -> T` (`aeneasSigFnSpec`, `aeneasPolyFnSpec`,
      `mkCellIntoInnerExternFunCharon`).
  - **Section 7**: `Cell<T>::get_mut(&'0 mut self) -> &'0 mut T` (`cellGetMut_ownSpec_of_core`,
      `cellGetMutPolyITreeModel`, `cellGetMut_polySpec_of_core`, `mkCellGetMutExternFunCharon`).
  - **Section 8**: Silent kernel sanity canaries (`0` banned tokens, guarded `hResolved`).
-/
import Proofs.Aeneas.Stdlib.CellAndArcOpsWPCore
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
open _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `OwnStateSpecs` / `CellE` Helpers & `CellInstResolved` -/

section CellOpsWPHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
@[instance_reducible] def cell_cast_subeff {Eff : _root_.ITree.Effect.{0}} {α β : Type}
    (h : α = β) (s : CellE β -< Eff) : CellE α -< Eff := by
  subst h; exact s

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_evalHiCarrier_ref_adt {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (ρ : RegionVar) (inner : SymTy) (k : RefKind) (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) adtMap =
      evalHiCarrier krate fd tyCarriers constVals dicts inner adtMap := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_evalHiCarrier_unit_adt {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    (adtMap : AdtCarrierMap) :
    evalHiCarrier krate fd tyCarriers constVals dicts .unit adtMap = Unit := by
  unfold SymTy.unit; rw [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_heq_pair_fst {A A' B B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 := by
  subst hA hB; cases h; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_heq_pair_snd {A A' B B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.2 q.2 := by
  subst hA hB; cases h; rfl

variable {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_unpackRightProd_2 {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₀ τ₁ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a : rightProdType (xs.map ctx.carrier)) :
    unpackRightProd ctx xs a =
      [⟨τ₀, (cast (by rw [h_in]; rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).1⟩,
       ⟨τ₁, (cast (by rw [h_in]; rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).2⟩] := by
  subst h_in; rfl

private theorem cell_popCallValListBindsVal_2 {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {τ₀ τ₁ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a : rightProdType (xs.map ctx.carrier)) (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt false xs (unpackRightProd ctx xs a) cur₀ =
      (let a_p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [h_in]; rfl) a
       let (ok₁, cur₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a_p.1 cur₀
       let (ok₂, cur₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ a_p.2 cur₁
       (ok₁ && ok₂, cur₂)) := by
  rw [cell_unpackRightProd_2 ctx h_in a]
  subst h_in
  simp only [popCallValListBindsVal_cons, popCallValListBindsVal_nil]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).1 cur₀ with
  | mk ok₁ cur₁ =>
    cases popCallValBindsVal ctx opaqueSpec γt false τ₁ (cast (by rfl) a : ctx.carrier τ₀ × ctx.carrier τ₁).2 cur₁ with
    | mk ok₂ cur₂ => simp

private theorem cell_ownCallValListCore_2_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ τ₁ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀, τ₁])
    (a₀ : ctx.carrier τ₀) (a₁ : ctx.carrier τ₁)
    (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false xs [⟨τ₀, a₀⟩, ⟨τ₁, a₁⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false [τ₀, τ₁] [⟨τ₀, a₀⟩, ⟨τ₁, a₁⟩] args cur₀ := by
  subst h_in; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem cell_unpackRightProd_1 {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a : rightProdType (xs.map ctx.carrier)) :
    unpackRightProd ctx xs a = [⟨τ₀, cast (by rw [h_in]; rfl) a⟩] := by
  subst h_in; rfl

private theorem cell_popCallValListBindsVal_1 {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) {τ₀ : SymTy} {xs : List SymTy} (h_in : xs = [τ₀])
    (a : rightProdType (xs.map ctx.carrier)) (cur₀ : CallBindCursor T GF Eff pc) :
    popCallValListBindsVal ctx opaqueSpec γt false xs (unpackRightProd ctx xs a) cur₀ =
      popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rw [h_in]; rfl) a) cur₀ := by
  rw [cell_unpackRightProd_1 ctx h_in a]
  subst h_in
  simp only [popCallValListBindsVal_cons, popCallValListBindsVal_nil]
  cases popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rfl) a) cur₀; simp

private theorem cell_ownCallValListCore_1_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (τ₀ : SymTy) {xs : List SymTy} (h_in : xs = [τ₀])
    (a₀ : ctx.carrier τ₀) (args : SpecList (MrValue × _root_.MiniRust.Ty)) (cur₀ : CallBindCursor T GF Eff pc) :
    ownCallValListCore env ctx bridge opaqueSpec γt 32 false xs [⟨τ₀, a₀⟩] args cur₀ =
      ownCallValListCore env ctx bridge opaqueSpec γt 32 false [τ₀] [⟨τ₀, a₀⟩] args cur₀ := by
  subst h_in; rfl

theorem cell_ownCallValCore_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    (hnb : τ.hasBorrows = false) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 underMut τ a_l1 mv ty_mr cur =
      OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr := by
  rw [ownCallValCore.eq_def]; simp [hnb]

theorem cell_ownBorrowFreeArg_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) :
    OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv ty_mr ⊢@{IProp GF}
      iprop(∃ a_hi : H.HiTy, ⌜ty_mr = H.semInterp.resolvedTy.ty ∧ bridge.rel τ H hres a_l1 a_hi⌝ ∗ H.hiOwnVal γt a_hi mv) := by
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

theorem cell_ownBorrowFreeArg_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (τ : SymTy) (a_l1 : ctx.carrier τ) (mv : MrValue)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) (a_hi : H.HiTy)
    (hrel : bridge.rel τ H hres a_l1 a_hi) :
    H.hiOwnVal γt a_hi mv ⊢@{IProp GF} OwnBorrowFreeArg env ctx bridge γt τ a_l1 mv H.semInterp.resolvedTy.ty := by
  unfold OwnBorrowFreeArg; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; iintro Hval; iexists a_hi; isplitr; · { ipureintro; exact ⟨rfl, hrel⟩ }; iexact Hval

theorem cell_ownCallArgs_1 {krate : Crate} {fd : FunDecl}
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
           ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ a₀ mv0 ty0 binds.toCursor)) := by
  unfold OwnCallArgs; dsimp only
  rw [cell_popCallValListBindsVal_1 ctx opaqueSpec γt h_in binds.a_args binds.toCursor,
      cell_unpackRightProd_1 ctx h_in binds.a_args,
      cell_ownCallValListCore_1_eq env ctx bridge opaqueSpec γt τ₀ h_in]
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
        rcases p0 with ⟨mv, ty_mr⟩; irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only
        split
        · rw [ownCallValListCore.eq_def]; dsimp only; rw [cast_eq]
          iintro ⟨Hc, _⟩; iexists mv, ty_mr; isplitr; { ipureintro; rfl }; isplitr; { ipureintro; exact hrem }; iexact Hc
        · iintro %hf; exact False.elim hf

theorem cell_ownCallRet_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (τ_out : SymTy) (h_out : info.sig.output = τ_out) (hnb : τ_out.hasBorrows = false)
    {H_out : HiTyRel T GF Eff pc} (hres : env.resolve? τ_out = some H_out)
    (a_hi : H_out.HiTy)
    (hrel : bridge.rel τ_out H_out hres (cast (by rw [h_out]) a_ret) a_hi) :
    H_out.hiOwnVal γt a_hi rv ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec {} γt a_ret rv := by
  unfold OwnCallRet; iintro Hval; iexists H_out.semInterp.resolvedTy.ty
  have hpop_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ {} =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ {} := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have hpop : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret ({} : CallBindCursor T GF Eff pc) = (true, {}) := by
    rw [hpop_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_borrowFree ctx opaqueSpec γt false τ_out _ {} hnb]
  have hcore_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv H_out.semInterp.resolvedTy.ty {} =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv H_out.semInterp.resolvedTy.ty {} := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  rw [hpop, hcore_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      cell_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false τ_out _ rv _ {} hnb]
  dsimp only; isplitr; { ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ }
  iapply (cell_ownBorrowFreeArg_intro env ctx bridge γt τ_out _ rv hres a_hi hrel); iexact Hval

theorem cell_ownCallValCore_ref_shr_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false) :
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

theorem cell_ownCallValCore_ref_shr_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ hH : b.H_in = H_in,
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Immutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Shared) a_l1) (hH ▸ b.a_hi)⌝ ∗
        (b.loan ↦addr b.place) ∗ b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ∗ PlaceInboundsFor b.H_in b.place) := by
  rw [cell_ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]
  dsimp only; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

theorem cell_ownCallValCore_ref_shr_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Shared)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hnb : inner.hasBorrows = false)
    (hpop : popCallShrBind cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Shared) a_l1 mv ty_mr cur ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [cell_ownCallValCore_ref_shr_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hnb, hpop]

theorem cell_ownCallRetAndBacks_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (hno : info.sig.hasNonStaticMutSignature = false)
    (a_ret : ctx.carrier info.sig.output) (rv : MrValue) :
    OwnCallRetAndBacks env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (by simp [hno]) a_ret) rv =
      iprop(OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv ∗
        ShrReturnWands opaqueSpec binds retCur γt) := by
  unfold OwnCallRetAndBacks; split
  · rename_i ht; rw [hno] at ht; cases ht
  · simp [cast_cast]

theorem cell_carrier_adtMap_eq {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    (fun x => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts x adtMap 64) =
      hvalid.ctx.carrier := by
  funext x; unfold PolyTyCtx.carrier; rw [hadt]

theorem cell_paramTuple_eq_of_hinf {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    {info : InferredSigSlots} (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap) :
    ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) := by
  unfold ParamTuple; rw [hinf]; dsimp only
  exact congrArg (fun f => rightProdType (info.sig.inputs.map f)) (cell_carrier_adtMap_eq hvalid hadt)

theorem cell_itree_returnAndBack_eq_of_hinf {krate : Crate} {fd : FunDecl}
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
  have hc := congrFun (cell_carrier_adtMap_eq hvalid hadt) info.sig.output
  unfold PolyTyCtx.carrier at hc ⊢; rw [hadt]

omit [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem cell_wpWith_cast_eq {α β : Type} {MSpecs : MagicSpecs GF Eff}
    {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (h_it : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h_ty : α = β) (it : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h_it it) Ψ =
      wpWith MSpecs M TermPost it (fun a => Ψ (cast h_ty a)) := by
  subst h_ty; rfl

theorem placeInboundsFor_cellHiTyRelWithSem {H_T : HiTyRel T GF Eff pc} [hc : HiCopy H_T]
    [CellLibGS GF] (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (p_cell : MrPlace) :
    PlaceInboundsFor (cellHiTyRelWithSem H_T cellSem br) p_cell =
      iprop(⌜SizedPlaceAddrBounds T p_cell br.sz br.al⌝ ∗ live_place_inbounds T p_cell br.sz) :=
  PlaceInboundsFor_sized (H := cellHiTyRelWithSem H_T cellSem br) br.hCellLay

theorem placeInboundsFor_cellHiTyRelWithSem_live {H_T : HiTyRel T GF Eff pc} [hc : HiCopy H_T]
    [CellLibGS GF] (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (p_cell : MrPlace) :
    PlaceInboundsFor (cellHiTyRelWithSem H_T cellSem br) p_cell ⊢@{IProp GF}
      live_place_inbounds T p_cell br.sz :=
  PlaceInboundsFor_sized_live (H := cellHiTyRelWithSem H_T cellSem br) br.hCellLay

theorem cellSem_metaKind_none {I_T cellSem : SemTyInterp T GF pc}
    (br : CellSemBridge pc I_T cellSem) :
    cellSem.resolvedTy.pointee.layout.metaKind = .None := by
  have h := cellSem.tyWf.layout_eq
  rw [br.hCellLay] at h
  rw [← Option.some.inj h]; rfl

theorem cellPt_metaKind_none {I_T cellSem : SemTyInterp T GF pc}
    (br : CellSemBridge pc I_T cellSem) (cellPt : PointeeInfo)
    (hCellPt : cellPt.layout = .Sized br.sz br.al) :
    cellPt.layout.metaKind = .None := by
  rw [hCellPt]; rfl

/-- `HiCarrierBridge` compatibility for `Cell<T>`: relates Layer-1 `_root_.Aeneas.ITree.CellId`
    with `cellHiTyRelWithSem.HiTy` (`_root_.Aeneas.ITree.CellId`). -/
def CellBridgeRel [CellLibGS GF] {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (cellTy : SymTy) (H_cell : HiTyRel T GF Eff pc) (hres_cell : env.resolve? cellTy = some H_cell)
    (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    (hHi_cell : H_cell.HiTy = _root_.Aeneas.ITree.CellId) : Prop :=
  ∀ (a_l1 : ctx.carrier cellTy) (a_hi : H_cell.HiTy),
    bridge.rel cellTy H_cell hres_cell a_l1 a_hi ↔ cast hHi_cell a_hi = cast hcar_cell a_l1

/-- Unpack `OwnCallArgs` for a 2-argument call `[τ₀, τ₁]`. -/
theorem cell_ownCallArgs_2 {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (γt : LLBCThreadId) (args : SpecList (MrValue × _root_.MiniRust.Ty))
    (τ₀ τ₁ : SymTy) (h_in : info.sig.inputs = [τ₀, τ₁]) :
    OwnCallArgs env ctx bridge opaqueSpec binds γt args ⊢@{IProp GF}
      ∃ (mv0 mv1 : MrValue) (ty0 ty1 : _root_.MiniRust.Ty),
        ⌜args = [(mv0, ty0), (mv1, ty1)]⌝ ∗
        (let a_p : ctx.carrier τ₀ × ctx.carrier τ₁ := cast (by rw [h_in]; rfl) binds.a_args
         let cur₁ := (popCallValBindsVal ctx opaqueSpec γt false τ₀ a_p.1 binds.toCursor).2
         let (ok₁, _) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a_p.1 binds.toCursor
         let (ok₂, cur₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ a_p.2 cur₁
         iprop(⌜ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, cur₂.mutBinds ρ = [] ∧ cur₂.nestedMutBinds ρ = [] ∧
             cur₂.shrBinds ρ = [] ∧ cur₂.compoundShrBinds ρ = [] ∧
             cur₂.projMutBinds ρ = [] ∧ cur₂.nestedProjMutBinds ρ = []⌝ ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₀ a_p.1 mv0 ty0 binds.toCursor ∗
           ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a_p.2 mv1 ty1 cur₁)) := by
  unfold OwnCallArgs
  dsimp only
  have hunp := cell_unpackRightProd_2 ctx h_in binds.a_args
  have hpop := cell_popCallValListBindsVal_2 ctx opaqueSpec γt h_in binds.a_args binds.toCursor
  have hlist := cell_ownCallValListCore_2_eq env ctx bridge opaqueSpec γt τ₀ τ₁ h_in (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).1 (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).2 args binds.toCursor
  rw [hpop, hunp, hlist]
  dsimp only
  cases h1 : popCallValBindsVal ctx opaqueSpec γt false τ₀ (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).1 binds.toCursor with
  | mk ok₁ cur₁ =>
    cases h2 : popCallValBindsVal ctx opaqueSpec γt false τ₁ (cast (by rw [h_in]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier τ₀ × ctx.carrier τ₁)) binds.a_args).2 cur₁ with
    | mk ok₂ cur₂ =>
      dsimp only
      iintro ⟨%⟨hband, hrem⟩, Hcore⟩
      have hoks : ok₁ = true ∧ ok₂ = true := Bool.and_eq_true_iff.mp hband
      cases args with
      | nil =>
        irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only; iintro %hf; exact False.elim hf
      | cons p0 rest1 =>
        cases rest1 with
        | nil =>
          rcases p0 with ⟨mv0, ty0⟩
          irevert Hcore; rw [ownCallValListCore.eq_def]; dsimp only
          split
          · rw [ownCallValListCore.eq_def]; dsimp only; iintro ⟨_, %hf⟩; exact False.elim hf
          · iintro %hf; exact False.elim hf
        | cons p1 rest2 =>
          cases rest2 with
          | cons _ _ =>
            rcases p0 with ⟨mv0, ty0⟩; rcases p1 with ⟨mv1, ty1⟩
            irevert Hcore
            rw [ownCallValListCore.eq_def]; dsimp only
            split
            · rw [ownCallValListCore.eq_def]; dsimp only
              split
              · rw [ownCallValListCore.eq_def]; dsimp only; iintro ⟨_, _, %hf⟩; exact False.elim hf
              · iintro ⟨_, %hf⟩; exact False.elim hf
            · iintro %hf; exact False.elim hf
          | nil =>
            rcases p0 with ⟨mv0, ty0⟩; rcases p1 with ⟨mv1, ty1⟩
            irevert Hcore
            rw [ownCallValListCore.eq_def]; dsimp only
            split
            · rw [ownCallValListCore.eq_def]; dsimp only
              split
              · rw [ownCallValListCore.eq_def]; dsimp only
                rw [cast_eq, cast_eq]
                iintro ⟨H0, H1, _⟩
                iexists mv0, mv1, ty0, ty1
                isplitr; · ipureintro; rfl
                isplitr; · ipureintro; exact ⟨hoks.1, hoks.2, hrem⟩
                isplitl [H0]; · iexact H0
                rw [h1]; iexact H1
              · iintro ⟨_, %hf⟩; exact False.elim hf
            · iintro %hf; exact False.elim hf

theorem cell_popCallValBindsVal_ref_shr_eq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    {ρ : RegionVar} {inner : SymTy} (a_l1 : ctx.carrier (.ref ρ inner .Shared))
    (cur : CallBindCursor T GF Eff pc) (b : ShrPlaceBind T GF Eff pc) (cur₁ : CallBindCursor T GF Eff pc)
    (hnb : inner.hasBorrows = false) (hpop : popCallShrBind cur ρ = (some b, cur₁)) :
    popCallValBindsVal ctx opaqueSpec γt false (.ref ρ inner .Shared) a_l1 cur = (true, cur₁) := by
  rw [popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ inner a_l1 cur hnb, hpop]; rfl

theorem cell_shrHiPlace_extract_params [CellLibGS GF] {H_T : HiTyRel T GF Eff pc} [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (a : _root_.Aeneas.ITree.CellId) (w : GName)
    (u : LLBCVal) :
    (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a
        (cast (rfl : GName = (cellHiTyRelWithSem H_T cellSem br).ShrWit) w) u ⊢@{IProp GF}
      (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt q p a w u := .rfl

omit [LLBCBaseGS GF] in
theorem cell_extract_ptr_meta_nz_of_frame_args1
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 : LocalName)
    (ap0 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩; iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_meta_nz : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]; rw [hmk]
    iintro ⟨_, %hnone, %sz', %al', %⟨_, _, _, hnz, _, _⟩⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; exact ⟨rfl, hnz⟩
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_nz $$ Hv with %hm; isplitr; · ipureintro; exact hm
  isplitl [Htok Hpts']; · iunfold live_frame_arg_pts; iexists id, sz, al, cty; isplitr; { ipureintro; exact hp }; iframe Htok Hpts'
  iexact Hnil

omit [LLBCBaseGS GF] in
theorem cell_extract_ptr_meta_nz_of_frame_args2
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 a1 : LocalName)
    (ap0 ap1 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace) (mv1 : MrValue) (ty1 : _root_.MiniRust.Ty) :
    live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1] [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), (mv1, ty1)] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1] [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), (mv1, ty1)] := by
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg0, Harg1, Hnil⟩; iunfold live_frame_arg_pts at Harg0
  icases Harg0 with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_meta_nz : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF} ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]; rw [hmk]
    iintro ⟨_, %hnone, %sz', %al', %⟨_, _, _, hnz, _, _⟩⟩
    rcases hme : p0.ptr.metadata with _ | _
    · ipureintro; exact ⟨rfl, hnz⟩
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_nz $$ Hv with %hm; isplitr; · ipureintro; exact hm
  isplitl [Htok Hpts']; · iunfold live_frame_arg_pts; iexists id, sz, al, cty; isplitr; { ipureintro; exact hp }; iframe Htok Hpts'
  isplitl [Harg1]; { iexact Harg1 }; iexact Hnil

theorem cell_ownCallRet_unit {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots)
    (a_ret : ctx.carrier info.sig.output)
    (h_out : info.sig.output = .unit)
    {H_u : HiTyRel T GF Eff pc} (hres_u : env.resolve? .unit = some H_u)
    (hH_u : H_u = unitHiTyRel (Eff := Eff) pc) :
    ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec {} γt a_ret (.Tuple []) := by
  subst hH_u
  have hnb : (SymTy.unit).hasBorrows = false := by unfold SymTy.unit; rw [SymTy.hasBorrows.eq_def]; simp
  have hrel : bridge.rel .unit (unitHiTyRel (Eff := Eff) pc) hres_u (cast (by rw [h_out]) a_ret) () :=
    (bridge.rel_unit hres_u _ ()).mpr trivial
  have hval : ⊢@{IProp GF} (unitHiTyRel (Eff := Eff) pc).hiOwnVal γt () (.Tuple []) := by
    iunfold HiTyRel.hiOwnVal
    dsimp only [unitHiTyRel, mkPrimHiTyRelOfSpec, mkNoSafePtrHiTyRel, mkPureLeafHiTyRel, mkPrimSemTyInterp]
    iexists .unit
    isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitr; · { ipureintro; exact ⟨.Tuple [], rfl, rfl⟩ }
    ipureintro; rfl
  iapply (cell_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info a_ret (.Tuple []) .unit h_out hnb hres_u () hrel)
  iapply hval

/-- Effect dispatcher mapping a Layer-1 element carrier `α : Type` to an erased `Val : Type`,
    type equality `PLift (α = Val)`, and subeffect proof `CellE Val -< Eff`. Enables polymorphic
    `Cell<T>` models (`elemTy = .typeVar 0`) without vacuous `∀ tyCarriers, ... = Val`. -/
abbrev CellEffDispatch (Eff : _root_.ITree.Effect.{0}) :=
  ∀ α : Type, Option (Σ Val : Type, PLift (α = Val) × (CellE Val -< Eff))

/-- Per-instantiation resolution witness bundle for `Cell<T>` operations (projection-only on `ValidHiInst`). -/
structure CellInstResolved [CellLibGS GF]
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap) : Type 2 where
  Val       : Type
  subVal    : CellE Val -< Eff
  hcar_el   : hvalid.ctx.carrier elemTy = Val
  hdisp     : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
      hvalid.ctx.dicts elemTy adtMap 64) =
    some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩
  H_T       : HiTyRel T GF Eff pc
  hc_T      : HiCopy H_T
  H_cell    : HiTyRel T GF Eff pc
  hres_T    : hvalid.env.resolve? elemTy = some H_T
  hres_cell : hvalid.env.resolve? cellTy = some H_cell
  cellSem   : SemTyInterp T GF pc
  br        : CellSemBridge pc H_T.semInterp cellSem
  hH_cell   : H_cell = cellHiTyRelWithSem H_T cellSem br
  hHi_T     : H_T.HiTy = Val
  hbr_T     : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
    hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔
      cast hHi_T a_hi = cast hcar_el a_l1
  hbr_cell  : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
    (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl)

end CellOpsWPHelpers

/-! ## Section 2: `Cell<T>::new(val : T) -> Cell<T>` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section CellNewSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `cellNewWpSpec` into `aeneasSigFnSpec` for any `(elemTy, cellTy)` whose Layer-1 carriers
    match `(Val, CellId)` (`[CellE Val -< Eff]`). -/
theorem cellNew_aeneasSigFnSpec_of_wp {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy])
    (hsigOut : info.sig.output = cellTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi → cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (x : H_T.HiTy) (mv_in : MrValue)
        (Φ : _root_.Aeneas.ITree.CellId → IProp GF),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellNewWpSpec H_T cellSem br (MSpecs γt_call) TermPost Φ x mv_in)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let x_val : Val := cast hcar_el (cast (by simp [hsigIn]) a_args)
            cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl)
              (cell_new_itree (Eff := Eff) x_val))
          binds opaqueSpec) := by
  let _ := hc_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args elemTy hsigIn) $$ HownArgs with
    ⟨%mv_in, %ty_in, %hargs_eq, %_hrem_pop, Harg_hd⟩
  subst hargs_eq
  irevert Harg_hd
  rw [cell_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false elemTy _ mv_in ty_in binds.toCursor helem_nb]
  iintro Harg_hd
  icases (cell_ownBorrowFreeArg_elim env ctx bridge γt elemTy _ mv_in ty_in hres_T) $$ Harg_hd with
    ⟨%a_x, %⟨hty_in, hrel_x⟩, Hval_x⟩
  subst hty_in
  have hval_eq : cast hHi_T a_x = cast hcar_el (cast (by simp [hsigIn]) binds.a_args) := hbr_T _ a_x hrel_x
  have h_it_cast :
      cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl :
          _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId =
          _root_.ITree.ITree (termE ⊕ₑ Eff)
            (if info.sig.hasNonStaticMutSignature then
              ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
            else ctx.carrier info.sig.output))
        (cell_new_itree (Eff := Eff) (cast hcar_el (cast (by simp [hsigIn]) binds.a_args))) =
      cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl)
        (cell_new_itree (Eff := Eff) (cast hHi_T a_x)) := by
    rw [hval_eq]
  let Φ_mid : _root_.Aeneas.ITree.CellId → IProp GF := fun a =>
    binds.Ψ (cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl :
      _root_.Aeneas.ITree.CellId = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) a)
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl) (cell_new_itree (Eff := Eff) (cast hHi_T a_x))) binds.Ψ =
        wpWith (MSpecs γt) ⊤ TermPost (cell_new_itree (Eff := Eff) (cast hHi_T a_x)) Φ_mid :=
    cell_wpWith_cast_eq _ _ _ binds.Ψ
  irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
  ihave Hnew := Hcore $$ %γt %a_x %mv_in %Φ_mid
  iapply Hnew $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv_in, H_T.semInterp.resolvedTy.ty)]) %callee_ret_ty [] [Hval_x Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold cellNewWpSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
      · isplitr; · ipureintro; rfl
        isplitl [Hval_x]; · iexact Hval_x
        iexact Hwp
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold cellNewWpSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨%a, Hhi_cell, HΦ⟩, Hpool_u'⟩
    let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, hcar_cell]) a
    let res_val : (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
    have hΦ_eq : Φ_mid a = binds.Ψ res_val := by
      dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    irevert HΦ; rw [hΦ_eq]; iintro HΦ
    iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_cell Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec; iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; · iexact HΦ
        isplitl [Hpool_u']; · iexact Hpool_u'
        dsimp only [res_val]; rw [cell_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hhi_cell]
        · subst hH_cell
          have hrel_c : bridge.rel cellTy (cellHiTyRelWithSem H_T cellSem br) hres_cell (cast (by rw [hsigOut]) a_out) a := by
            apply (hbr_cell _ a).mpr; dsimp only [a_out]; symm; exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _))
          iapply (cell_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info _ rv cellTy hsigOut hcell_nb hres_cell a hrel_c); iexact Hhi_cell
        · unfold ShrReturnWands; rw [hact]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::new(val : T) -> Cell<T>` via `CellEffDispatch`. -/
noncomputable def cellNewPolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = cellTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let x_val : Val := cast hEq (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap =
            _root_.Aeneas.ITree.CellId := by
          rw [hsigOut]; exact hcell_car tyCarriers constVals layouts dicts
        simp [hnoMut, hc])
        (cell_new_itree (Eff := Eff) x_val)

/-- Lift `cellNewWpSpec` into `aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellNew_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = cellTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (x : H_T.HiTy) (mv_in : MrValue)
        (Φ : _root_.Aeneas.ITree.CellId → IProp GF),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellNewWpSpec H_T cellSem br (MSpecs γt_call) TermPost Φ x mv_in)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellNewPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellNew_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcar_el hcar_cell
    hc_T hres_T hres_cell cellSem br hH_cell hHi_T (fun a b h => (hbr_T a b).mp h) hbr_cell binds func opaqueSpec
  refine hSig.trans ?_
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let x_val : Val := cast hcar_el (cast (by simp [hsigIn]) a_args)
          cast (by rw [hnoMut, hsigOut, hcar_cell]; rfl) (cell_new_itree (Eff := Eff) x_val))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (cellNewPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec cellNewPolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hx : cast ((congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_el (cast (by simp [hsigIn]) a_args) := by
      apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    rw [hx]
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]

/-- Package `Cell<T>::new(val) -> Cell<T>` as an `ExternFunCharon` with `CellEffDispatch` and guarded `hResolved`. -/
noncomputable def mkCellNewExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = cellTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (x : rw.H_T.HiTy) (mv_in : MrValue)
            (Φ : _root_.Aeneas.ITree.CellId → IProp GF),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellNewWpSpec rw.H_T rw.cellSem rw.br (MSpecs γt_call) TermPost Φ x mv_in))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel    := cellNewPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellNew_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf
      dispatch elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hadt hcell_car
      rw.subVal rw.hcar_el rw.hdisp rw.hc_T rw.hres_T rw.hres_cell rw.cellSem rw.br
      rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellNewSection

/-! ## Section 3: `Cell<T>::get(&self) -> T` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section CellGetSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `cellGetWpSpec` into `aeneasSigFnSpec` (`[CellE Val -< Eff]`). -/
theorem cellGet_aeneasSigFnSpec_of_wp {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared])
    (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellGetWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let a_id : _root_.Aeneas.ITree.CellId :=
              cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) a_args))
            cast (by rw [hnoMut, hsigOut, hcar_el]; rfl)
              (cell_get_itree (α := Val) (Eff := Eff) a_id))
          binds opaqueSpec) := by
  let _ := hc_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args (.ref ρ cellTy .Shared) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false env ctx bridge opaqueSpec γt ρ cellTy _ mv_arg ty_arg
          binds.toCursor cur₁ hcell_nb hpop) $$ Harg_hd with %hf
      exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim env ctx bridge opaqueSpec γt ρ cellTy _ mv_arg ty_arg
          binds.toCursor cur₁ b hcell_nb hpop hres_cell) $$ Harg_hd with
        ⟨%hH, %⟨hmv, hty_mr, hal_b, _her_b, _hb_nb, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        rw [popCallValBindsVal_ref_shr_borrowFree ctx opaqueSpec γt false ρ cellTy _ binds.toCursor hcell_nb, hpop] at hrem_pop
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
          have := (hrem ρ).2.2.1; rw [← hcur₁] at this
          have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_cell : H_cell.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_cell]; dsimp only [cellHiTyRelWithSem]; exact cellSem_metaKind_none br
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args1 .Immutable H_cell.semInterp.resolvedTy.pointee hmk_cell
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b⟩, Hargs⟩
      imodintro
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let a_hi_c : _root_.Aeneas.ITree.CellId := cast (by rw [hH_cell]; rfl) (hH ▸ b.a_hi)
      let w_cell : GName := cast (by rw [hH_cell]; rfl) (hH ▸ b.w)
      have ha_eq : a_hi_c = cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) binds.a_args)) := by
        exact (hbr_cell _ (hH ▸ b.a_hi)).mp hrel_b
      have hshr_conv : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hshr_back : (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u ⊢@{IProp GF}
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place br.sz := by
        rw [hH, hH_cell]; exact placeInboundsFor_cellHiTyRelWithSem_live cellSem br b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'; icases hinb_conv $$ Hinb_b with #Hinb_b'
      have h_it_cast :
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl : _root_.ITree.ITree (termE ⊕ₑ Eff) Val =
              _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output))
            (cell_get_itree (α := Val) (Eff := Eff) (cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) binds.a_args)))) =
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_get_itree (α := Val) (Eff := Eff) a_hi_c) := by rw [← ha_eq]
      let Φ_mid : Val → IProp GF := fun x_val =>
        binds.Ψ (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl :
          Val = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) x_val)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_get_itree (α := Val) (Eff := Eff) a_hi_c)) binds.Ψ =
            wpWith (MSpecs γt) ⊤ TermPost (cell_get_itree (α := Val) (Eff := Eff) a_hi_c) Φ_mid :=
        cell_wpWith_cast_eq _ _ _ binds.Ψ
      irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
      ihave Hget := Hcore $$ %γt %Φ_mid %b.place %b.q %a_hi_c %w_cell %b.u
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_cell.semInterp.resolvedTy.pointee) = .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee) := by rw [hH_cell]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hget $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee))]) %callee_ret_ty [] [Hshr_b' Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold cellGetWpSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold cellGetWpSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%x_hi, Hhi_x, Hshr', _, HΦ⟩, Hpool_u'⟩
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, hcar_el]) x_hi
        let res_val : (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
        have hΦ_eq : Φ_mid x_hi = binds.Ψ res_val := by
          dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
          exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        irevert HΦ; rw [hΦ_eq]; iintro HΦ
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_x Hshr' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec; iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [res_val]; rw [cell_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hhi_x]
            · have hrel_x : bridge.rel elemTy H_T hres_T (cast (by rw [hsigOut]) a_out) x_hi := by
                apply (hbr_T _ x_hi).mpr; dsimp only [a_out]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
              iapply (cell_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info _ rv elemTy hsigOut helem_nb hres_T x_hi hrel_x); iexact Hhi_x
            · iapply (ShrReturnWands_of_noCompound binds _ γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              iapply hshr_back; iexact Hshr'
          · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::get(&self) -> T` via `CellEffDispatch`. -/
noncomputable def cellGetPolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let a_id : _root_.Aeneas.ITree.CellId :=
        cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car tyCarriers constVals layouts dicts :
            evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap = Val := by
          rw [hsigOut]; exact hEq
        simp [hnoMut, hc])
        (cell_get_itree (α := Val) (Eff := Eff) a_id)

/-- Lift `cellGetWpSpec` into `aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellGet_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellGetWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellGetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellGet_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcar_el hcar_cell
    hc_T hres_T hres_cell cellSem br hH_cell hHi_T hbr_T hbr_cell binds func hargs_fn opaqueSpec
  refine hSig.trans ?_
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let a_id : _root_.Aeneas.ITree.CellId :=
            cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) a_args))
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_get_itree (α := Val) (Eff := Eff) a_id))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (cellGetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec cellGetPolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have ha : cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) a_args)) := by
      apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
        ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
    rw [ha]
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]

/-- Package `Cell<T>::get(&self) -> T` as an `ExternFunCharon` with `CellEffDispatch` and guarded `hResolved`. -/
noncomputable def mkCellGetExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellGetWpSpec rw.H_T rw.cellSem rw.br rw.cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt × { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel    := cellGetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellGet_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf
      dispatch ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hadt hcell_car
      rw.subVal rw.hcar_el rw.hdisp rw.hc_T rw.hres_T rw.hres_cell rw.cellSem rw.br
      rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellGetSection

/-! ## Section 4: `Cell<T>::set(&self, val)` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section CellSetSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `cellSetWpSpec` into `aeneasSigFnSpec` (`[CellE Val -< Eff]`). -/
theorem cellSet_aeneasSigFnSpec_of_wp {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy])
    (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell H_u : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (hres_u : env.resolve? .unit = some H_u)
    (hH_u : H_u = unitHiTyRel pc)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi → cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : Unit → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
        (x_new : H_T.HiTy) (mv_new : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellSetWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let pair : ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy :=
              cast (by simp [hsigIn]) a_args
            let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) pair.1)
            let x_val : Val := cast hcar_el pair.2
            cast (by rw [hnoMut, hsigOut, ctx.carrier_unit]; rfl)
              (cell_set_itree (Eff := Eff) a_id x_val))
          binds opaqueSpec) := by
  let _ := hc_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_2 env ctx bridge opaqueSpec binds γt args (.ref ρ cellTy .Shared) elemTy hsigIn) $$ HownArgs with
    ⟨%mv0, %mv1, %ty0, %ty1, %hargs_eq, %hrem_pop, Harg0, Harg1⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false env ctx bridge opaqueSpec γt ρ cellTy _ mv0 ty0
          binds.toCursor cur₁ hcell_nb hpop) $$ Harg0 with %hf
      exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim env ctx bridge opaqueSpec γt ρ cellTy _ mv0 ty0
          binds.toCursor cur₁ b hcell_nb hpop hres_cell) $$ Harg0 with
        ⟨%hH, %⟨hmv0, hty0, hal_b, _her_b, _hb_nb, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hcur₁_eq : (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ cellTy .Shared)
          (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) =
            (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1
          binds.toCursor).2 = cur₁ := by
        rw [cell_popCallValBindsVal_ref_shr_eq ctx opaqueSpec γt _ binds.toCursor b cur₁ hcell_nb hpop]
      irevert Harg1
      rw [hcur₁_eq, cell_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false elemTy _ mv1 ty1 cur₁ helem_nb]
      iintro Harg1
      icases (cell_ownBorrowFreeArg_elim env ctx bridge γt elemTy _ mv1 ty1 hres_T) $$ Harg1 with
        ⟨%x_new, %⟨hty1, hrel_x⟩, Hval_new⟩
      subst hty1
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        have h2 := hrem_pop.2.2
        rw [hcur₁_eq, popCallValBindsVal_borrowFree ctx opaqueSpec γt false elemTy _ _ helem_nb] at h2
        exact h2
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
          have := (hrem ρ).2.2.1; rw [← hcur₁] at this
          have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_cell : H_cell.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_cell]; dsimp only [cellHiTyRelWithSem]; exact cellSem_metaKind_none br
      rcases hargs_fn with ⟨a0Loc, a1Loc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args2 .Immutable H_cell.semInterp.resolvedTy.pointee hmk_cell
          callee_fr a0Loc a1Loc ap0 ap1 b.place mv1 H_T.semInterp.resolvedTy.ty) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b⟩, Hargs⟩
      imodintro
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let a_hi_c : _root_.Aeneas.ITree.CellId := cast (by rw [hH_cell]; rfl) (hH ▸ b.a_hi)
      let w_cell : GName := cast (by rw [hH_cell]; rfl) (hH ▸ b.w)
      have ha_eq : a_hi_c = cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1) :=
        (hbr_cell _ (hH ▸ b.a_hi)).mp hrel_b
      have hx_eq : cast hHi_T x_new = cast hcar_el (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).2 :=
        hbr_T _ x_new hrel_x
      have hshr_conv : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hshr_back : (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u ⊢@{IProp GF}
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place br.sz := by
        rw [hH, hH_cell]; exact placeInboundsFor_cellHiTyRelWithSem_live cellSem br b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'; icases hinb_conv $$ Hinb_b with #Hinb_b'
      have h_it_cast :
          cast (by rw [hnoMut, hsigOut, ctx.carrier_unit]; rfl : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit =
              _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output))
            (cell_set_itree (Eff := Eff)
              (cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1))
              (cast hcar_el (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).2)) =
          cast (by rw [hnoMut, hsigOut, ctx.carrier_unit]; rfl) (cell_set_itree (Eff := Eff) a_hi_c (cast hHi_T x_new)) := by
        rw [← ha_eq, ← hx_eq]
      let Φ_mid : Unit → IProp GF := fun u_val =>
        binds.Ψ (cast (by rw [hnoMut, hsigOut, ctx.carrier_unit]; rfl :
          Unit = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) u_val)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, ctx.carrier_unit]; rfl) (cell_set_itree (Eff := Eff) a_hi_c (cast hHi_T x_new))) binds.Ψ =
            wpWith (MSpecs γt) ⊤ TermPost (cell_set_itree (Eff := Eff) a_hi_c (cast hHi_T x_new)) Φ_mid :=
        cell_wpWith_cast_eq _ _ _ binds.Ψ
      irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
      ihave Hset := Hcore $$ %γt %Φ_mid %b.place %b.q %a_hi_c %w_cell %b.u %x_new %mv1
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_cell.semInterp.resolvedTy.pointee) = .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee) := by rw [hH_cell]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hset $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([ap0, ap1]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee)), (mv1, H_T.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hshr_b' Hval_new Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold cellSetWpSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            isplitl [Hval_new]; · iexact Hval_new
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold cellSetWpSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%hrv, Hshr', _, HΦ⟩, Hpool_u'⟩; subst hrv
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_unit]) ()
        let res_val : (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
        have hΦ_eq : Φ_mid () = binds.Ψ res_val := by
          dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
          exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        irevert HΦ; rw [hΦ_eq]; iintro HΦ
        iapply Hcont $$ %(.Tuple []) %cth [] [HΦ Hpool_u' Hshr' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec; iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [res_val]; rw [cell_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitr
            · iapply (cell_ownCallRet_unit env ctx bridge opaqueSpec γt info _ hsigOut hres_u hH_u)
            · iapply (ShrReturnWands_of_noCompound binds _ γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              iapply hshr_back; iexact Hshr'
          · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::set(&self, val)` via `CellEffDispatch`. -/
noncomputable def cellSetPolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let pair : evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ cellTy .Shared) adtMap ×
          evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap :=
        cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param
      let a_id : _root_.Aeneas.ITree.CellId :=
        cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car tyCarriers constVals layouts dicts :
          evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId) pair.1
      let x_val : Val := cast hEq pair.2
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap = Unit := by
          rw [hsigOut]; exact cell_evalHiCarrier_unit_adt adtMap
        simp [hnoMut, hc])
        (cell_set_itree (Eff := Eff) a_id x_val)

/-- Lift `cellSetWpSpec` into `aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellSet_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell H_u : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (hres_u : hvalid.env.resolve? .unit = some H_u)
    (hH_u : H_u = unitHiTyRel pc)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : Unit → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
        (x_new : H_T.HiTy) (mv_new : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellSetWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellSetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellSet_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcar_el hcar_cell
    hc_T hres_T hres_cell hres_u hH_u cellSem br hH_cell hHi_T (fun a b h => (hbr_T a b).mp h) hbr_cell binds func hargs_fn opaqueSpec
  refine hSig.trans ?_
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let pair : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy :=
            cast (by simp [hsigIn]) a_args
          let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) pair.1)
          let x_val : Val := cast hcar_el pair.2
          cast (by rw [hnoMut, hsigOut, hvalid.ctx.carrier_unit]; rfl)
            (cell_set_itree (Eff := Eff) a_id x_val))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (cellSetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec cellSetPolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hp : HEq
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap)
        (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy) :=
      (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    have h1 : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap =
        hvalid.ctx.carrier (.ref ρ cellTy .Shared) := by unfold PolyTyCtx.carrier; rw [hadt]
    have h2 : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap =
        hvalid.ctx.carrier elemTy := by unfold PolyTyCtx.carrier; rw [hadt]
    have hp1 :
        cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap).1 =
        cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy).1) := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cell_heq_pair_fst h1 h2 hp).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
    have hp2 :
        cast ((congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap).2 =
        cast hcar_el (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy).2 := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cell_heq_pair_snd h1 h2 hp).trans (cast_heq _ _).symm)
    rw [hp1, hp2]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]

/-- Package `Cell<T>::set(&self, val)` as an `ExternFunCharon` with `CellEffDispatch` and guarded `hResolved`. -/
noncomputable def mkCellSetExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = .unit)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : Unit → IProp GF)
              (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
              (x_new : rw.H_T.HiTy) (mv_new : MrValue),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellSetWpSpec rw.H_T rw.cellSem rw.br rw.cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt ×
          { H_u : HiTyRel T GF Eff pc // hvalid.env.resolve? .unit = some H_u ∧ H_u = unitHiTyRel pc } ×
          { p : LocalName × LocalName // mfn.args = [p.1, p.2] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel    := cellSetPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨H_u, hres_u, hH_u⟩, ⟨⟨a0Loc, a1Loc⟩, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellSet_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf
      dispatch ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hadt hcell_car
      rw.subVal rw.hcar_el rw.hdisp rw.hc_T rw.hres_T rw.hres_cell hres_u hH_u rw.cellSem rw.br
      rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell binds mfn ⟨a0Loc, a1Loc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellSetSection

/-! ## Section 5: `Cell<T>::replace(&self, val) -> T` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section CellReplaceSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `cellReplaceWpSpec` into `aeneasSigFnSpec` (`[CellE Val -< Eff]`). -/
theorem cellReplace_aeneasSigFnSpec_of_wp {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy])
    (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
        (x_new : H_T.HiTy) (mv_new : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellReplaceWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let pair : ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy :=
              cast (by simp [hsigIn]) a_args
            let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) pair.1)
            let x_val : Val := cast hcar_el pair.2
            cast (by rw [hnoMut, hsigOut, hcar_el]; rfl)
              (cell_replace_itree (Eff := Eff) a_id x_val))
          binds opaqueSpec) := by
  let _ := hc_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_2 env ctx bridge opaqueSpec binds γt args (.ref ρ cellTy .Shared) elemTy hsigIn) $$ HownArgs with
    ⟨%mv0, %mv1, %ty0, %ty1, %hargs_eq, %hrem_pop, Harg0, Harg1⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_shr_none_false env ctx bridge opaqueSpec γt ρ cellTy _ mv0 ty0
          binds.toCursor cur₁ hcell_nb hpop) $$ Harg0 with %hf
      exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_shr_elim env ctx bridge opaqueSpec γt ρ cellTy _ mv0 ty0
          binds.toCursor cur₁ b hcell_nb hpop hres_cell) $$ Harg0 with
        ⟨%hH, %⟨hmv0, hty0, hal_b, _her_b, _hb_nb, hrel_b⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hcur₁_eq : (popCallValBindsVal ctx opaqueSpec γt false (.ref ρ cellTy .Shared)
          (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) =
            (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1
          binds.toCursor).2 = cur₁ := by
        rw [cell_popCallValBindsVal_ref_shr_eq ctx opaqueSpec γt _ binds.toCursor b cur₁ hcell_nb hpop]
      irevert Harg1
      rw [hcur₁_eq, cell_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false elemTy _ mv1 ty1 cur₁ helem_nb]
      iintro Harg1
      icases (cell_ownBorrowFreeArg_elim env ctx bridge γt elemTy _ mv1 ty1 hres_T) $$ Harg1 with
        ⟨%x_new, %⟨hty1, hrel_x⟩, Hval_new⟩
      subst hty1
      have hrem : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        have h2 := hrem_pop.2.2
        rw [hcur₁_eq, popCallValBindsVal_borrowFree ctx opaqueSpec γt false elemTy _ _ helem_nb] at h2
        exact h2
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
          have := (hrem ρ).2.2.1; rw [← hcur₁] at this
          have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hmk_cell : H_cell.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
        rw [hH_cell]; dsimp only [cellHiTyRelWithSem]; exact cellSem_metaKind_none br
      rcases hargs_fn with ⟨a0Loc, a1Loc, hfloc_eq⟩
      irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_nz_of_frame_args2 .Immutable H_cell.semInterp.resolvedTy.pointee hmk_cell
          callee_fr a0Loc a1Loc ap0 ap1 b.place mv1 H_T.semInterp.resolvedTy.ty) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b⟩, Hargs⟩
      imodintro
      irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let a_hi_c : _root_.Aeneas.ITree.CellId := cast (by rw [hH_cell]; rfl) (hH ▸ b.a_hi)
      let w_cell : GName := cast (by rw [hH_cell]; rfl) (hH ▸ b.w)
      have ha_eq : a_hi_c = cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1) :=
        (hbr_cell _ (hH ▸ b.a_hi)).mp hrel_b
      have hx_eq : cast hHi_T x_new = cast hcar_el (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).2 :=
        (hbr_T _ x_new).mp hrel_x
      have hshr_conv : b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u ⊢@{IProp GF}
          (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hshr_back : (cellHiTyRelWithSem H_T cellSem br).shrHiPlace γt b.q b.place a_hi_c w_cell b.u ⊢@{IProp GF}
          b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
        dsimp only [a_hi_c, w_cell]; subst hH_cell; rcases b with ⟨_, _, _, _, _, _, _, _⟩; dsimp only at hH ⊢; subst hH; exact .rfl
      have hinb_conv : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} live_place_inbounds T b.place br.sz := by
        rw [hH, hH_cell]; exact placeInboundsFor_cellHiTyRelWithSem_live cellSem br b.place
      icases hshr_conv $$ Hshr_b with Hshr_b'; icases hinb_conv $$ Hinb_b with #Hinb_b'
      have h_it_cast :
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl : _root_.ITree.ITree (termE ⊕ₑ Eff) Val =
              _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output))
            (cell_replace_itree (Eff := Eff)
              (cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Shared) (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).1))
              (cast hcar_el (cast (by rw [hsigIn]; rfl : rightProdType (info.sig.inputs.map ctx.carrier) = (ctx.carrier (.ref ρ cellTy .Shared) × ctx.carrier elemTy)) binds.a_args).2)) =
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_replace_itree (Eff := Eff) a_hi_c (cast hHi_T x_new)) := by
        rw [← ha_eq, ← hx_eq]
      let Φ_mid : Val → IProp GF := fun x_old =>
        binds.Ψ (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl :
          Val = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) x_old)
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_replace_itree (Eff := Eff) a_hi_c (cast hHi_T x_new))) binds.Ψ =
            wpWith (MSpecs γt) ⊤ TermPost (cell_replace_itree (Eff := Eff) a_hi_c (cast hHi_T x_new)) Φ_mid :=
        cell_wpWith_cast_eq _ _ _ binds.Ψ
      irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
      ihave Hrep := Hcore $$ %γt %Φ_mid %b.place %b.q %a_hi_c %w_cell %b.u %x_new %mv1
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Immutable H_cell.semInterp.resolvedTy.pointee) = .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee) := by rw [hH_cell]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hrep $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([ap0, ap1]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable cellSem.resolvedTy.pointee)), (mv1, H_T.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hshr_b' Hval_new Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold cellReplaceWpSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
          · isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b⟩
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_b'
            isplitl [Hval_new]; · iexact Hval_new
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold cellReplaceWpSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%x_old, Hhi_old, Hshr', _, HΦ⟩, Hpool_u'⟩
        let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, hcar_el]) x_old
        let res_val : (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
        have hΦ_eq : Φ_mid x_old = binds.Ψ res_val := by
          dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
          exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        irevert HΦ; rw [hΦ_eq]; iintro HΦ
        iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_old Hshr' Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec; iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΦ]; · iexact HΦ
            isplitl [Hpool_u']; · iexact Hpool_u'
            dsimp only [res_val]; rw [cell_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
            isplitl [Hhi_old]
            · have hrel_old : bridge.rel elemTy H_T hres_T (cast (by rw [hsigOut]) a_out) x_old := by
                apply (hbr_T _ x_old).mpr; dsimp only [a_out]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
              iapply (cell_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info _ rv elemTy hsigOut helem_nb hres_T x_old hrel_old); iexact Hhi_old
            · iapply (ShrReturnWands_of_noCompound binds _ γt (by
                intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_nil))
              rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
              isplitr; · iexact Haddr_b
              iapply hshr_back; iexact Hshr'
          · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::replace(&self, val) -> T` via `CellEffDispatch`. -/
noncomputable def cellReplacePolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let pair : evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ cellTy .Shared) adtMap ×
          evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap :=
        cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param
      let a_id : _root_.Aeneas.ITree.CellId :=
        cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car tyCarriers constVals layouts dicts :
          evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId) pair.1
      let x_val : Val := cast hEq pair.2
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap = Val := by
          rw [hsigOut]; exact hEq
        simp [hnoMut, hc])
        (cell_replace_itree (Eff := Eff) a_id x_val)

/-- Lift `cellReplaceWpSpec` into `aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellReplace_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
        (x_new : H_T.HiTy) (mv_new : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellReplaceWpSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellReplacePolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellReplace_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcar_el hcar_cell
    hc_T hres_T hres_cell cellSem br hH_cell hHi_T hbr_T hbr_cell binds func hargs_fn opaqueSpec
  refine hSig.trans ?_
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let pair : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy :=
            cast (by simp [hsigIn]) a_args
          let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) pair.1)
          let x_val : Val := cast hcar_el pair.2
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl)
            (cell_replace_itree (Eff := Eff) a_id x_val))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (cellReplacePolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec cellReplacePolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have hp : HEq
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
          evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap)
        (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy) :=
      (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    have h1 : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap =
        hvalid.ctx.carrier (.ref ρ cellTy .Shared) := by unfold PolyTyCtx.carrier; rw [hadt]
    have h2 : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap =
        hvalid.ctx.carrier elemTy := by unfold PolyTyCtx.carrier; rw [hadt]
    have hp1 :
        cast (by rw [cell_evalHiCarrier_ref_adt]; exact hcell_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap = _root_.Aeneas.ITree.CellId)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap).1 =
        cast hcar_cell (cast (hvalid.ctx.carrier_ref ρ cellTy .Shared) (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy).1) := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cell_heq_pair_fst h1 h2 hp).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
    have hp2 :
        cast ((congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args) :
            evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts (.ref ρ cellTy .Shared) adtMap × evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts elemTy adtMap).2 =
        cast hcar_el (cast (by simp [hsigIn]) a_args : hvalid.ctx.carrier (.ref ρ cellTy .Shared) × hvalid.ctx.carrier elemTy).2 := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cell_heq_pair_snd h1 h2 hp).trans (cast_heq _ _).symm)
    rw [hp1, hp2]; apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]

/-- Package `Cell<T>::replace(&self, val) -> T` as an `ExternFunCharon` with `CellEffDispatch` and guarded `hResolved`. -/
noncomputable def mkCellReplaceExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Shared, elemTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [ρ])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (p : MrPlace) (q : Qp) (a : _root_.Aeneas.ITree.CellId) (γ_na : GName) (u : LLBCVal)
              (x_new : rw.H_T.HiTy) (mv_new : MrValue),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellReplaceWpSpec rw.H_T rw.cellSem rw.br rw.cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p q a γ_na u x_new mv_new))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt ×
          { p : LocalName × LocalName // mfn.args = [p.1, p.2] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel    := cellReplacePolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hnoMut hcell_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨⟨a0Loc, a1Loc⟩, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellReplace_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf
      dispatch ρ elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hadt hcell_car
      rw.subVal rw.hcar_el rw.hdisp rw.hc_T rw.hres_T rw.hres_cell rw.cellSem rw.br
      rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell binds mfn ⟨a0Loc, a1Loc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellReplaceSection

/-! ## Section 6: `Cell<T>::into_inner(self) -> T` (`aeneasPolyFnSpec` & `ExternFunCharon`) -/

section CellIntoInnerSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Lift `cellIntoInnerWpSpec` into `aeneasSigFnSpec` (`[CellE Val -< Eff]`). -/
theorem cellIntoInner_aeneasSigFnSpec_of_wp {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [cellTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T) (hres_cell : env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellIntoInnerWpSpec H_T cellSem br (MSpecs γt_call) TermPost Φ a mv_cell)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (fun a_args =>
            let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (by simp [hsigIn]) a_args)
            cast (by rw [hnoMut, hsigOut, hcar_el]; rfl)
              (cell_into_inner_itree (α := Val) (Eff := Eff) a_id))
          binds opaqueSpec) := by
  let _ := hc_T
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args cellTy hsigIn) $$ HownArgs with
    ⟨%mv_cell, %ty_cell, %hargs_eq, %_hrem_pop, Harg_hd⟩
  subst hargs_eq
  irevert Harg_hd
  rw [cell_ownCallValCore_borrowFree env ctx bridge opaqueSpec γt false cellTy _ mv_cell ty_cell binds.toCursor hcell_nb]
  iintro Harg_hd
  icases (cell_ownBorrowFreeArg_elim env ctx bridge γt cellTy _ mv_cell ty_cell hres_cell) $$ Harg_hd with
    ⟨%a_hi, %⟨hty_cell, hrel_c⟩, Hval_cell⟩
  subst hty_cell
  let a_c : _root_.Aeneas.ITree.CellId := cast (by rw [hH_cell]; rfl) a_hi
  have ha_eq : a_c = cast hcar_cell (cast (by simp [hsigIn]) binds.a_args) := (hbr_cell _ a_hi).mp hrel_c
  have hval_conv : H_cell.hiOwnVal γt a_hi mv_cell ⊢@{IProp GF}
      (cellHiTyRelWithSem H_T cellSem br).hiOwnVal γt a_c mv_cell := by
    dsimp only [a_c]; subst hH_cell; exact .rfl
  icases hval_conv $$ Hval_cell with Hval_cell'
  have h_it_cast :
      cast (by rw [hnoMut, hsigOut, hcar_el]; rfl : _root_.ITree.ITree (termE ⊕ₑ Eff) Val =
          _root_.ITree.ITree (termE ⊕ₑ Eff) (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output))
        (cell_into_inner_itree (α := Val) (Eff := Eff) (cast hcar_cell (cast (by simp [hsigIn]) binds.a_args))) =
      cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_into_inner_itree (α := Val) (Eff := Eff) a_c) := by rw [← ha_eq]
  let Φ_mid : Val → IProp GF := fun x_val =>
    binds.Ψ (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl :
      Val = if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) x_val)
  have hwp_cast :
      wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_into_inner_itree (α := Val) (Eff := Eff) a_c)) binds.Ψ =
        wpWith (MSpecs γt) ⊤ TermPost (cell_into_inner_itree (α := Val) (Eff := Eff) a_c) Φ_mid :=
    cell_wpWith_cast_eq _ _ _ binds.Ψ
  irevert Hwp; dsimp only; rw [h_it_cast, hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
  ihave Hii := Hcore $$ %γt %Φ_mid %a_c %mv_cell
  have harg_ty_eq : H_cell.semInterp.resolvedTy.ty = cellSem.resolvedTy.ty := by rw [hH_cell]; rfl
  irevert Hargs; rw [harg_ty_eq]; iintro Hargs
  iapply Hii $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv_cell, cellSem.resolvedTy.ty)]) %callee_ret_ty [] [Hval_cell' Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold cellIntoInnerWpSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
      · isplitr; · ipureintro; rfl
        isplitl [Hval_cell']; · iexact Hval_cell'
        iexact Hwp
      · iexact Hpool_u
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold cellIntoInnerWpSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
    icases Hpost with ⟨⟨%x_hi, Hhi_x, HΦ⟩, Hpool_u'⟩
    let a_out : ctx.carrier info.sig.output := cast (by rw [hsigOut, hcar_el]) x_hi
    let res_val : (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) := cast (by simp [hnoMut]) a_out
    have hΦ_eq : Φ_mid x_hi = binds.Ψ res_val := by
      dsimp only [Φ_mid, res_val, a_out]; congr 1; apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    irevert HΦ; rw [hΦ_eq]; iintro HΦ
    iapply Hcont $$ %rv %cth [] [HΦ Hpool_u' Hhi_x Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        iexists res_val, {}, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [HΦ]; · iexact HΦ
        isplitl [Hpool_u']; · iexact Hpool_u'
        dsimp only [res_val]
        rw [cell_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ hnoMut]
        isplitl [Hhi_x]
        · have hrel_x : bridge.rel elemTy H_T hres_T (cast (by rw [hsigOut]) a_out) x_hi := by
            apply (hbr_T _ x_hi).mpr
            dsimp only [a_out]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
          iapply (cell_ownCallRet_borrowFree env ctx bridge opaqueSpec γt info _ rv elemTy hsigOut helem_nb hres_T x_hi hrel_x)
          iexact Hhi_x
        · unfold ShrReturnWands; rw [hact]
          iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      · iexact Hpool'

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::into_inner(self) -> T` via `CellEffDispatch`. -/
noncomputable def cellIntoInnerPolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [cellTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let a_id : _root_.Aeneas.ITree.CellId := cast (hcell_car tyCarriers constVals layouts dicts)
        (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType]) param)
      cast (by
        simp only [ReturnAndBackTuple, hinf]
        have hc : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap = Val := by
          rw [hsigOut]; exact hEq
        simp [hnoMut, hc])
        (cell_into_inner_itree (α := Val) (Eff := Eff) a_id)

/-- Lift `cellIntoInnerWpSpec` into `aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellIntoInner_aeneasPolyFnSpec_of_wp
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [cellTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T)
    (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId) (Φ : H_T.HiTy → IProp GF)
        (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellIntoInnerWpSpec H_T cellSem br (MSpecs γt_call) TermPost Φ a mv_cell)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellIntoInnerPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellIntoInner_aeneasSigFnSpec_of_wp hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcar_el hcar_cell
    hc_T hres_T hres_cell cellSem br hH_cell hHi_T hbr_T hbr_cell binds func opaqueSpec
  refine hSig.trans ?_
  have heq :
      aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info
        (fun a_args =>
          let a_id : _root_.Aeneas.ITree.CellId := cast hcar_cell (cast (by simp [hsigIn]) a_args)
          cast (by rw [hnoMut, hsigOut, hcar_el]; rfl) (cell_into_inner_itree (α := Val) (Eff := Eff) a_id))
        binds opaqueSpec =
      aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
        (cellIntoInnerPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car)
        binds hadt opaqueSpec := by
    unfold aeneasPolyFnSpec cellIntoInnerPolyITreeModel; congr 1; funext a_args; dsimp only
    rw [hdisp]; dsimp only
    have ha : cast (hcell_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts)
          (cast (by simp [ParamTuple, hinf, hsigIn, rightProdType])
            (cast (cell_paramTuple_eq_of_hinf hvalid hinf hadt).symm a_args)) =
        cast hcar_cell (cast (by simp [hsigIn]) a_args) := by
      apply eq_of_heq
      exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    rw [ha]
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  rw [heq]

/-- Package `Cell<T>::into_inner(self) -> T` as an `ExternFunCharon` with `CellEffDispatch` and guarded `hResolved`. -/
noncomputable def mkCellIntoInnerExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [cellTy]) (hsigOut : info.sig.output = elemTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (Φ : rw.H_T.HiTy → IProp GF)
              (a : _root_.Aeneas.ITree.CellId) (mv_cell : MrValue),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellIntoInnerWpSpec rw.H_T rw.cellSem rw.br (MSpecs γt_call) TermPost Φ a mv_cell))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel    := cellIntoInnerPolyITreeModel dispatch info hinf elemTy cellTy hsigIn hsigOut hnoMut hcell_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellIntoInner_aeneasPolyFnSpec_of_wp MSpecs TermPost hvalid info hinf
      dispatch elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hadt hcell_car
      rw.subVal rw.hcar_el rw.hdisp rw.hc_T rw.hres_T rw.hres_cell rw.cellSem rw.br
      rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell binds mfn fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellIntoInnerSection

/-! ## Section 7: `Cell<T>::get_mut(&'0 mut self) -> &'0 mut T` (`CellGetMutMainBackSpec` & `cellGetMut_ownSpec_of_core`) -/

section CellGetMutOwnSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF] in
private theorem cell_extract_ptr_meta_align_of_frame_args1
    (pi : PointeeInfo) (sz : Size) (al : Align) (hpi : pi.layout = .Sized sz al)
    (callee_fr : StackFrame (BasicMem T)) (a0 : LocalName)
    (ap0 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref .Mutable pi))] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0 ∧ al.isAligned p0.ptr.thin_pointer.addr = true⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0] [ap0] [(.Ptr p0.ptr, .Ptr (.Ref .Mutable pi))] := by
  have hmk : pi.layout.metaKind = .None := by rw [hpi]; rfl
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩; iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz', %al', %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr) (.Ptr (.Ref .Mutable pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_meta_al : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref .Mutable pi)) ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0 ∧ al.isAligned p0.ptr.thin_pointer.addr = true⌝ := by
    unfold val_valid ptr_valid PtrType.safePointee; dsimp only [PtrType.metaKind]; rw [hmk]
    iintro ⟨_, %hnone, %sz'', %al'', %⟨_, hal_c, _, hnz, hal_addr, _⟩⟩
    rcases hme : p0.ptr.metadata with _ | _
    · have hal_c' : pc.env.computeAlign (.Sized sz al) none = .ret al := rfl
      rw [hpi, hme, hal_c'] at hal_c; cases Specr.ITree.ret.inj hal_c
      ipureintro; exact ⟨rfl, hnz, hal_addr⟩
    · rw [hme] at hnone; exact False.elim hnone
  icases h_meta_al $$ Hv with %hm; isplitr; · ipureintro; exact hm
  isplitl [Htok Hpts']; · iunfold live_frame_arg_pts; iexists id, sz', al', cty; isplitr; { ipureintro; exact hp }; iframe Htok Hpts'
  iexact Hnil

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownCallValCore_ref_mut_borrowFree {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (underMut : Bool) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false) :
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

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownCallValCore_ref_mut_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (b : MutPlaceBind T GF Eff pc)
    (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (some b, cur₁))
    {H_in : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_in) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF}
      iprop(∃ (v_in : LLBCVal) (a_hi : H_in.HiTy),
        ⌜mv = .Ptr b.place.ptr ∧ ty_mr = .Ptr (.Ref .Mutable H_in.semInterp.resolvedTy.pointee) ∧
          b.place.aligned = true ∧ b.innerTy.eraseSlotTy = inner.eraseSlotTy ∧
          b.innerTy.hasBorrows = false ∧ b.H_in = H_in ∧
          bridge.rel inner H_in hres (cast (ctx.carrier_ref ρ inner .Mut) a_l1) a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗ H_in.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_in b.place) := by
  rw [cell_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]
  dsimp only; split
  · rename_i hnone; rw [hres] at hnone; cases hnone
  · rename_i H' h'; rw [hres] at h'; cases h'; exact .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownCallValCore_ref_mut_none_false {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (ρ : RegionVar) (inner : SymTy)
    (a_l1 : ctx.carrier (.ref ρ inner .Mut)) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (cur cur₁ : CallBindCursor T GF Eff pc) (hne : ρ ≠ .erased) (hnb : inner.hasBorrows = false)
    (hpop : popCallMutBind false cur ρ = (none, cur₁)) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false (.ref ρ inner .Mut) a_l1 mv ty_mr cur ⊢@{IProp GF} iprop(⌜False⌝) := by
  rw [cell_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ inner a_l1 mv ty_mr cur hne hnb, hpop]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownCallRet_ref_mut_intro {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (info : InferredSigSlots) (a_ret : ctx.carrier info.sig.output) (rv : MrValue)
    (b_ret : MutPlaceBind T GF Eff pc) (elemTy : SymTy) (helem_nb : elemTy.hasBorrows = false)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? elemTy = some H_T)
    (ρ : RegionVar) (hne : ρ ≠ .erased) (h_out : info.sig.output = .ref ρ elemTy .Mut)
    (h_b_in : b_ret.innerTy = elemTy) (h_b_H : b_ret.H_in = H_T)
    (v_in : LLBCVal) (a_hi : H_T.HiTy)
    (hp : rv = .Ptr b_ret.place.ptr ∧ b_ret.place.aligned = true ∧
      bridge.rel elemTy H_T hres_T (cast (by rw [h_out]; exact ctx.carrier_ref ρ elemTy .Mut) a_ret) a_hi) :
    (b_ret.loan ↦addr b_ret.place) ∗ H_T.ownHiPlace γt b_ret.place a_hi v_in ∗ PlaceInboundsFor H_T b_ret.place ⊢@{IProp GF}
      OwnCallRet env ctx bridge opaqueSpec { mutBinds := fun r => if r == ρ then [b_ret] else [] } γt a_ret rv := by
  let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b_ret] else [] }
  change _ ⊢@{IProp GF} OwnCallRet env ctx bridge opaqueSpec retCur γt a_ret rv
  unfold OwnCallRet; iintro ⟨#Haddr, Hown, #Hinb⟩; iexists (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee))
  have hpop_ret : popCallMutBind false retCur ρ = (some b_ret, { mutBinds := fun _ => [] }) := by
    unfold popCallMutBind retCur; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    congr 2; funext r; split <;> simp_all
  have hpop_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ retCur =
          popCallValBindsVal ctx opaqueSpec γt false τ₂ a₂ retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have h_pop_eq : popCallValBindsVal ctx opaqueSpec γt false info.sig.output a_ret retCur =
      (true, ({ mutBinds := fun _ => [] } : CallBindCursor T GF Eff pc)) := by
    rw [hpop_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
        popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false ρ elemTy _ retCur hne helem_nb, hpop_ret]
  have h_core_eq :
      ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂), HEq a₁ a₂ →
        ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ a₁ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur =
          ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ a₂ rv (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)) retCur := by
    intro τ₁ τ₂ hτ a₁ a₂ he; subst hτ; cases he; rfl
  have hb_nb : b_ret.innerTy.hasBorrows = false := by rw [h_b_in]; exact helem_nb
  rw [h_pop_eq, h_core_eq _ _ h_out a_ret (cast (by rw [h_out]) a_ret) (cast_heq _ _).symm,
      cell_ownCallValCore_ref_mut_borrowFree env ctx bridge opaqueSpec γt false ρ elemTy _ rv _ retCur hne helem_nb, hpop_ret]
  dsimp only; split
  · rename_i hnone; rw [hres_T] at hnone; cases hnone
  · rename_i H' h'; rw [hres_T] at h'; cases h'
    isplitr; · ipureintro; exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    iexists v_in, a_hi; isplitr; · ipureintro; refine ⟨hp.1, rfl, hp.2.1, by rw [h_b_in], hb_nb, h_b_H, by simpa using hp.2.2⟩
    isplitr; · iexact Haddr
    isplitl [Hown]; · iexact Hown
    iexact Hinb

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_ownMutBindPlace_elim {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (elemTy : SymTy) (b : MutPlaceBind T GF Eff pc)
    (H_T : HiTyRel T GF Eff pc) (hres_T : env.resolve? elemTy = some H_T)
    (h_in : b.innerTy = elemTy) (a_t : ctx.carrier elemTy)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    OwnMutBindPlace env ctx bridge γt b elemTy a_t shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      ∃ (v_in : LLBCVal) (a_hi : H_T.HiTy),
        ⌜b.place.aligned = true ∧ bridge.rel elemTy H_T hres_T a_t a_hi⌝ ∗
        (b.loan ↦addr b.place) ∗ H_T.ownHiPlace γt b.place a_hi v_in ∗ PlaceInboundsFor H_T b.place := by
  rcases b with ⟨b_in, b_H, b_pl, b_ln, b_ty⟩; dsimp only at h_in ⊢; subst h_in
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i H' h'; rw [hres_T] at h'; cases h'
    rw [dite_eq_left rfl]; simp [cast_eq]
  · rename_i hnone; rw [hres_T] at hnone; cases hnone

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem cell_ownMutBindPlace_cell {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (cellTy : SymTy) {H_T : HiTyRel T GF Eff pc} [HiCopy H_T]
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    {H_cell : HiTyRel T GF Eff pc}
    (b : MutPlaceBind T GF Eff pc)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (her_b : b.innerTy.eraseSlotTy = cellTy.eraseSlotTy) (hH_b : b.H_in = H_cell) (hal_b : b.place.aligned = true)
    (heq_cell : b.innerTy = cellTy)
    (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (hbounds : SizedPlaceAddrBounds T b.place br.sz br.al)
    (a_c : _root_.Aeneas.ITree.CellId) (v_new : LLBCVal)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc) := fun _ => [])
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF := fun _ _ _ _ => iprop(emp))
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (b.loan ↦addr b.place) ∗ (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt b.place a_c v_new ∗
      live_place_inbounds T b.place br.sz ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b cellTy (cast hcar_cell.symm a_c) shrPool mutNestedTicket opaqueSpec := by
  subst hH_cell
  rcases b with ⟨b_in, b_H, b_pl, b_ln, b_ty⟩; dsimp only at her_b hH_b hal_b heq_cell hbounds ⊢
  subst heq_cell
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i H' h'; rw [hres_cell] at h'; cases h'
    rw [dite_eq_left rfl]; iintro ⟨#Haddr, Hown, #Hinb⟩
    let a_hi : (cellHiTyRelWithSem H_T cellSem br).HiTy := a_c
    iexists v_new, a_hi
    isplitr
    · ipureintro; refine ⟨hal_b, ?_⟩
      apply (hbr_cell _ a_hi).mpr
      exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    · isplitr; · iexact Haddr
      isplitl [Hown]; · iexact Hown
      rw [PlaceInboundsFor_sized (H := cellHiTyRelWithSem H_T cellSem br) br.hCellLay]
      isplitr; · ipureintro; exact hbounds
      iexact Hinb
  · rename_i hnone; rw [hres_cell] at hnone; cases hnone

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF] in
private theorem cell_ndrec_cast_cancel {A B : Type} (h1 : A = B) (h2 : B = A) (b : B) :
    (h1 ▸ cast h2 b) = b := by
  subst h1; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF] in
private theorem cell_backClosureTuple_eq_single {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots) (ρ : RegionVar)
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false) :
    BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap =
      BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap := by
  unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
  exact ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [CellLibGS GF] in
private theorem cell_backTupleSpec_single {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    {info : InferredSigSlots} (binds : AeneasCallBinds T GF Eff pc ctx info)
    (retCur : CallBindCursor T GF Eff pc) (wirePreds : DagWirePreds T GF Eff pc ctx)
    (γt : LLBCThreadId) (ρ : RegionVar)
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
      (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap) :
    BackTupleSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt
      (cast (cell_backClosureTuple_eq_single ctx info ρ hdag hno_ni).symm cl) =
      MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl := by
  unfold BackTupleSpec
  have h_aux : ∀ (regs : List RegionVar) (hregs : regs = [ρ])
      (b : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      (hb : HEq b cl),
      BackTupleSpecAux env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt regs b =
        MainBackClosureSpec env ctx bridge opaqueSpec MSpecs TermPost binds retCur wirePreds γt ρ cl := by
    intro regs hregs b hb; subst hregs
    rw [BackTupleSpecAux.eq_def]; dsimp only; rw [dite_eq_right (by rw [hno_ni]; decide)]
    congr 1; exact eq_of_heq ((cast_heq _ _).trans hb)
  exact h_aux info.outlivesDagOrder hdag _ (cast_heq _ _)

/-- Consuming-`wpWith` `Cell::get_mut(&'ρ mut self) -> &'ρ mut T` specification bridge directly
    over `cellGetMutBackOwnSpec` (`CellMagicSub`, `0` extra `CellSetStep` assumptions), targeting
    `OwnStateSpecs.aeneasSigFnSpec` (`MainBackClosureSpec`) 1-for-1! -/
theorem cellGetMut_ownSpec_of_core {Val : Type} [subVal : CellE Val -< Eff]
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Mut])
    (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ])
    (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy])
    (hmo_eq : mainOutSlotTysAt info ρ = [cellTy.eraseSlotTy])
    (hdir_in : (info.sig.output.directMutSlotTysAt ρ).length = 1)
    (hproj_in : (info.sig.output.projMutSlotTysAt ρ).length = 0)
    (hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length = 1)
    (hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0)
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (helem_er : elemTy.eraseSlotTy = elemTy) (hcell_er : cellTy.eraseSlotTy = cellTy)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_cell : env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br)
    (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : ctx.carrier elemTy) (a_hi : H_T.HiTy),
      bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel env ctx bridge cellTy H_cell hres_cell hcar_cell (by rw [hH_cell]; rfl))
    (hb_cell_eq : ∀ b : MutPlaceBind T GF Eff pc,
      b.innerTy.eraseSlotTy = cellTy.eraseSlotTy → b.innerTy.hasBorrows = false → b.H_in = H_cell → b.innerTy = cellTy)
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    let hdag_eq := cell_backClosureTuple_eq_single ctx info ρ hdag hno_ni
    let f_itree :
        rightProdType (info.sig.inputs.map ctx.carrier) →
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
          else ctx.carrier info.sig.output) :=
      fun a_args =>
        let a_id : _root_.Aeneas.ITree.CellId :=
          cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
        let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
            (ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :=
          (cell_get_mut_back_itree (Eff := Eff) a_id).bind fun (x_old, k_back) =>
            let x_ret : ctx.carrier info.sig.output :=
              cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
            let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
                (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
              fun a_in =>
                let x_new : Val := cast (by
                  have hc : ctx.carrier elemTy.eraseSlotTy = ctx.carrier elemTy :=
                    ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy helem_er)
                  rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                (k_back x_new).bind fun a_c =>
                  pure (cast (by
                    have hc : ctx.carrier cellTy.eraseSlotTy = ctx.carrier cellTy :=
                      ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er)
                    rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_c)
            pure (x_ret, cast hdag_eq.symm cl)
        cast (by rw [hmut_true]; rfl) it_raw
    (∀ (γt_call : LLBCThreadId)
        (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
        (p : MrPlace) (v : LLBCVal),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellGetMutBackOwnSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p v)) ⊢@{IProp GF}
      lfn_wp pc TermPost func (aeneasSigFnSpec env ctx bridge MSpecs TermPost info f_itree binds opaqueSpec) := by
  intro hdag_eq f_itree; let _ := hc_T; unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (cell_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args (.ref ρ cellTy .Mut) hsigIn) $$ HownArgs with
    ⟨%mv_arg, %ty_arg, %hargs_eq, %hrem_pop, Harg_hd⟩; subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor ρ with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (cell_ownCallValCore_ref_mut_none_false env ctx bridge opaqueSpec γt ρ cellTy _ mv_arg ty_arg
          binds.toCursor cur₁ hne hcell_nb hpop) $$ Harg_hd with %hf; exact False.elim hf
    | some b =>
      icases (cell_ownCallValCore_ref_mut_elim env ctx bridge opaqueSpec γt ρ cellTy _ mv_arg ty_arg
          binds.toCursor cur₁ b hne hcell_nb hpop hres_cell) $$ Harg_hd with
        ⟨%v_cell, %a_hi, %⟨hmv, hty_mr, hal_b, her_b, hb_nb, hH_b, hrel_b⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv; subst hty_mr
      have hrem' : ∀ r, cur₁.mutBinds r = [] ∧ cur₁.nestedMutBinds r = [] ∧
          cur₁.shrBinds r = [] ∧ cur₁.compoundShrBinds r = [] ∧
          cur₁.projMutBinds r = [] ∧ cur₁.nestedProjMutBinds r = [] := by
        have hp_rw : popCallValBindsVal ctx opaqueSpec γt false (.ref ρ cellTy .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args) binds.toCursor = (true, cur₁) := by
          rw [popCallValBindsVal_ref_mut_borrowFree ctx opaqueSpec γt false ρ cellTy _ binds.toCursor hne hcell_nb, hpop]
        rw [hp_rw] at hrem_pop; exact hrem_pop.2
      have hcur₁_other : cur₁.nestedMutBinds = binds.nestedMutBinds ∧ cur₁.shrBinds = binds.shrBinds ∧
          cur₁.compoundShrBinds = binds.compoundShrBinds ∧ cur₁.projMutBinds = binds.projMutBinds ∧
          cur₁.nestedProjMutBinds = binds.nestedProjMutBinds := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons _ _ => rw [hlist] at hpop; dsimp only at hpop; injection hpop with _ hc; rw [← hc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hmut_eq : binds.mutBinds ρ = [b] := by
        unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
        cases hlist : binds.mutBinds ρ with
        | nil => rw [hlist] at hpop; cases hpop
        | cons b' tl =>
          rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
          have := (hrem' ρ).1; rw [← hcur₁] at this; have htl_nil : tl = [] := by simpa using this
          cases hb'; subst htl_nil; rfl
      have hnest_eq : binds.nestedMutBinds ρ = [] := by rw [← hcur₁_other.1]; exact (hrem' ρ).2.1
      have hshr_eq : binds.shrBinds ρ = [] := by rw [← hcur₁_other.2.1]; exact (hrem' ρ).2.2.1
      have hcomp_eq : binds.compoundShrBinds ρ = [] := by rw [← hcur₁_other.2.2.1]; exact (hrem' ρ).2.2.2.1
      have hproj_eq : binds.projMutBinds ρ = [] := by rw [← hcur₁_other.2.2.2.1]; exact (hrem' ρ).2.2.2.2.1
      have hnest_proj_eq : binds.nestedProjMutBinds ρ = [] := by rw [← hcur₁_other.2.2.2.2]; exact (hrem' ρ).2.2.2.2.2
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      have hpt_cell : H_cell.semInterp.resolvedTy.pointee.layout = .Sized br.sz br.al := by
        rw [hH_cell]; dsimp only [cellHiTyRelWithSem]; have h := cellSem.tyWf.layout_eq; rw [br.hCellLay] at h; exact (Option.some.inj h).symm
      rcases hargs_fn with ⟨argLoc, hfloc_eq⟩; irevert Hargs; rw [hfloc_eq]; iintro Hargs
      rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
      iapply threadWP_fupd
      icases (cell_extract_ptr_meta_align_of_frame_args1 H_cell.semInterp.resolvedTy.pointee br.sz br.al hpt_cell
          callee_fr argLoc arg_ptr b.place) $$ Hargs with ⟨%⟨hmeta_b, _hnz_b, hal_addr_b⟩, Hargs⟩
      imodintro; irevert Hargs; rw [← hfloc_eq]; iintro Hargs
      let a_hi_c : _root_.Aeneas.ITree.CellId := cast (by rw [hH_cell]; rfl) a_hi
      have ha_eq : a_hi_c = cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Mut) (cast (by rw [hsigIn]; rfl) binds.a_args)) := (hbr_cell _ a_hi).mp hrel_b
      have hown_conv : H_cell.ownHiPlace γt b.place a_hi v_cell ⊢@{IProp GF}
          (cellHiTyRelWithSem H_T cellSem br).ownHiPlace γt b.place a_hi_c v_cell := by dsimp only [a_hi_c]; subst hH_cell; exact .rfl
      have hinb_conv : PlaceInboundsFor H_cell b.place ⊢@{IProp GF}
          iprop(⌜SizedPlaceAddrBounds T b.place br.sz br.al⌝ ∗ live_place_inbounds T b.place br.sz) := by
        rw [hH_cell, placeInboundsFor_cellHiTyRelWithSem]
      icases hown_conv $$ Hown_b with Hown_b'
      icases hinb_conv $$ Hinb_b with ⟨%Hbounds_b, #Hinb_b'⟩
      let mkRes : Val → (Val → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId) →
          (if info.sig.hasNonStaticMutSignature then ctx.carrier info.sig.output × BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap else ctx.carrier info.sig.output) :=
        fun x_old k_back =>
          let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
          let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap := fun a_in =>
            let x_new : Val := cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy helem_er); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
            (k_back x_new).bind fun a_c => pure (cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_c)
          cast (by rw [hmut_true]; rfl) (x_ret, cast hdag_eq.symm cl)
      let Φ_mid : (Val × (Val → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF := fun p_it => iprop(|={⊤}=> binds.Ψ (mkRes p_it.1 p_it.2))
      have hwp_cast :
          wpWith (MSpecs γt) ⊤ TermPost (f_itree binds.a_args) binds.Ψ = wpWith (MSpecs γt) ⊤ TermPost (cell_get_mut_back_itree (Eff := Eff) a_hi_c) Φ_mid := by
        dsimp only [f_itree]; rw [← ha_eq]
        change wpWith (MSpecs γt) ⊤ TermPost (cast (by rw [hmut_true]; rfl) ((cell_get_mut_back_itree (Eff := Eff) a_hi_c).bind _)) binds.Ψ = _
        rw [cell_wpWith_cast_eq (by rw [hmut_true]; rfl) (by rw [hmut_true]; rfl) _ binds.Ψ]
        change wpWith (MSpecs γt) ⊤ TermPost ((cell_get_mut_back_itree (Eff := Eff) a_hi_c) >>= _) _ = _
        rw [wpWith_bind_eq]; congr 1; funext ⟨x_o, kb⟩; rw [wpWith_pure]
      irevert Hwp; rw [hwp_cast]; subst hHi_T; dsimp only [cast]; iintro Hwp
      ihave Hgm := Hcore $$ %γt %Φ_mid %b.place %v_cell
      have harg_ty_eq : _root_.MiniRust.Ty.Ptr (.Ref .Mutable H_cell.semInterp.resolvedTy.pointee) = .Ptr (.Ref .Mutable cellSem.resolvedTy.pointee) := by rw [hH_cell]; rfl
      irevert Hargs; rw [harg_ty_eq]; iintro Hargs
      iapply Hgm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %([arg_ptr]) %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable cellSem.resolvedTy.pointee))])
        %callee_ret_ty [] [Hown_b' Hwp Hpool_u Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold cellGetMutBackOwnSpec mkUnsyncLFnSpec; isplitr [Hpool_u]
          · iexists a_hi_c; isplitr; · ipureintro; exact ⟨rfl, hal_b, hmeta_b, hal_addr_b⟩
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_b'
            iexact Hwp
          · iexact Hpool_u
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold cellGetMutBackOwnSpec at Hpost; iunfold mkUnsyncLFnSpec at Hpost
        icases Hpost with ⟨⟨%a_res, %x_old, %v_in, %hrv, HΦ, Hown_in, #Hinb_in, Hwand⟩, Hpool_u'⟩
        iapply threadWP_fupd; dsimp only [Φ_mid]; imod HΦ with HΨ
        imod (loanAddrTok_alloc b.place) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
        let b_ret : MutPlaceBind T GF Eff pc := { innerTy := elemTy, H_in := H_T, place := b.place, loan := ℓ_ret }
        let retCur : CallBindCursor T GF Eff pc := { mutBinds := fun r => if r == ρ then [b_ret] else [] }
        let res_val := mkRes x_old (fun x_new => do CellE.set (E := termE ⊕ₑ Eff) a_res x_new; pure a_res)
        iapply Hcont $$ %rv %cth [] [HΨ Hpool_u' Hown_in Hwand Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec; iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [HΨ]; · iexact HΨ
            isplitl [Hpool_u']; · iexact Hpool_u'
            unfold OwnCallRetAndBacks; split
            · rename_i hmt; dsimp only
              isplitl [Hown_in]
              · dsimp only [res_val, mkRes]; rw [cast_cast, cast_eq]
                have hrel_out : bridge.rel elemTy H_T hres_T
                    (cast (by rw [hsigOut]; exact ctx.carrier_ref ρ elemTy .Mut)
                      (cast (by rw [hsigOut, ctx.carrier_ref, hcar_el] : H_T.HiTy = ctx.carrier info.sig.output) x_old)) x_old := by
                  apply (hbr_T _ x_old).mpr; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
                iapply (cell_ownCallRet_ref_mut_intro env ctx bridge opaqueSpec γt info _ rv b_ret
                  elemTy helem_nb H_T hres_T ρ hne hsigOut rfl rfl v_in x_old ⟨hrv, hal_b, hrel_out⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_in]; · iexact Hown_in
                have hlay_el : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized br.sz br.al) := br.hInnerLay ▸ H_T.semInterp.tyWf.layout_eq
                rw [PlaceInboundsFor_sized hlay_el]
                isplitr; · ipureintro; exact Hbounds_b
                iexact Hinb_in
              isplitl [Hwand]
              · dsimp only [res_val, mkRes]; rw [cast_cast, cast_eq]
                rw [cell_backTupleSpec_single env ctx bridge opaqueSpec MSpecs TermPost binds retCur ({} : DagWirePreds T GF Eff pc ctx) γt ρ hdag hno_ni]
                unfold MainBackClosureSpec
                iintro %TermPost' %a_in %Ψ_back Hpool_b Hmain_in Hwp_back
                have hret_mut : retCur.mutBinds ρ = [b_ret] := by simp [retCur]
                have hret_proj : retCur.projMutBinds ρ = [] := rfl
                have hret_nest : retCur.nestedMutBinds ρ = [] := rfl
                have hret_nproj : retCur.nestedProjMutBinds ρ = [] := rfl
                have hin_proj_orig : info.sig.output.projMutOrigAdtTysAt ρ = [] :=
                  List.eq_nil_of_length_eq_zero ((SymTy.projMutOrigAdtTysAt_length ρ info.sig.output).trans hproj_in)
                have hout_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt ρ) = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  have h0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0 := hproj_out
                  simp only [List.length_flatMap] at h0 ⊢
                  simpa [SymTy.projMutOrigAdtTysAt_length] using h0
                have h_in_unp := cell_unpackRightProd_1 ctx hmi_eq a_in
                have hown_m_in :
                    OwnMainSlotTuple env ctx bridge opaqueSpec γt ρ
                      (info.sig.output.directMutSlotTysAt ρ).length
                      (info.sig.output.projMutSlotTysAt ρ).length
                      (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ else []).length
                      (info.sig.output.projMutOrigAdtTysAt ρ)
                      (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutOrigInnerTysAt ρ else [])
                      (retCur.mutBinds ρ) (retCur.projMutBinds ρ)
                      (retCur.nestedMutBinds ρ) (retCur.nestedProjMutBinds ρ)
                      (fun _ _ _ => iprop(emp))
                      (unpackRightProd ctx (mainInSlotTysAt info ρ) a_in) ⊢@{IProp GF}
                      OwnMutBindPlace env ctx bridge γt b_ret elemTy
                        (cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy helem_er); rw [hmi_eq]; simp [rightProdType]; exact hc) a_in)
                        (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                  rw [hdir_in, hproj_in, hno_ni, hin_proj_orig, hret_mut, hret_proj, hret_nest, hret_nproj, h_in_unp]
                  dsimp only [OwnMainSlotTuple, List.take, List.drop, OwnMutBindSlotsExact]; iintro ⟨⟨Hp, _⟩, _⟩
                  have h_slot_eq : ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (x₁ : ctx.carrier τ₁) (x₂ : ctx.carrier τ₂), HEq x₁ x₂ →
                      OwnMutBindPlace env ctx bridge γt b_ret τ₁ x₁ (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec =
                        OwnMutBindPlace env ctx bridge γt b_ret τ₂ x₂ (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                    intro τ₁ τ₂ hτ x₁ x₂ he; subst hτ; cases he; rfl
                  irevert Hp; rw [h_slot_eq elemTy.eraseSlotTy elemTy helem_er (cast (by rw [hmi_eq]; rfl) a_in) _ ((cast_heq _ _).trans (cast_heq _ _).symm)]
                  iintro Hp; iexact Hp
                icases hown_m_in $$ Hmain_in with Hpl_t
                icases (cell_ownMutBindPlace_elim env ctx bridge γt elemTy b_ret H_T hres_T rfl _ (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec) $$ Hpl_t with ⟨%v_new_in, %a_hi', %⟨_, hrel'⟩, _, Hown_t', _⟩
                irevert Hown_t'; dsimp only [b_ret]; iintro Hown_t'
                let x_new : H_T.HiTy := cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy helem_er); rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
                have hx_hi_eq : a_hi' = x_new := ((hbr_T _ a_hi').mp hrel').trans (by dsimp only [x_new]; exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
                subst hx_hi_eq
                have hwp_back_eq :
                    wpWith (MSpecs γt) ⊤ TermPost'
                        ((do CellE.set (E := termE ⊕ₑ Eff) a_res x_new; pure a_res).bind fun a_c =>
                          pure (cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_c)) Ψ_back =
                      wpWith (MSpecs γt) ⊤ TermPost (do CellE.set (E := termE ⊕ₑ Eff) a_res x_new; pure a_res)
                        (fun a_c => iprop(|={⊤}=> Ψ_back (cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_c))) := by
                  let subH : CellE H_T.HiTy -< Eff := cell_cast_subeff rfl subVal
                  have htrig : ∀ (TP : TerminationInfo → IProp GF) (Q : _root_.Aeneas.ITree.CellId → IProp GF),
                      wpWith (MSpecs γt) ⊤ TP ((CellE.set (E := termE ⊕ₑ Eff) a_res x_new) >>= fun _ => pure a_res) Q =
                        (MSpecs γt).run (subH.map (.set a_res x_new)).1 ⊤ (fun _ => iprop(|={⊤}=> Q a_res)) := by
                    intro TP Q; rw [wpWith_bind_eq]
                    have ht : (CellE.set (E := termE ⊕ₑ Eff) a_res x_new : _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) =
                        _root_.ITree.ITree.vis (E := termE ⊕ₑ Eff) (Sum.inr (subH.map (.set a_res x_new)).1)
                          (fun o => _root_.ITree.ITree.ret ((subH.map (.set a_res x_new)).2 o)) := rfl
                    rw [ht, wpWith_vis_eff]; simp only [wpWith_ret, wpWith_pure, MagicSpecs.run_fupd]
                  change wpWith (MSpecs γt) ⊤ TermPost' (((CellE.set (E := termE ⊕ₑ Eff) a_res x_new) >>= fun _ => pure a_res) >>= _) _ = _
                  rw [wpWith_bind_eq, htrig TermPost', htrig TermPost]; simp only [wpWith_pure]
                irevert Hwp_back; rw [hwp_back_eq]; iintro Hwp_back'
                icases Hwand $$ %x_new %v_new_in %_ Hown_t' Hwp_back' with >⟨%v_new, Hcell_new, #Hinb_new, Hψb⟩
                imod Hψb with Hψb'; imodintro
                let a_out : rightProdType ((mainOutSlotTysAt info ρ).map ctx.carrier) :=
                  cast (by have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er); rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_res
                iexists a_out; isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψb']
                · rw [cell_unpackRightProd_1 ctx hmo_eq a_out]; dsimp only [OwnMainSlotTuple]
                  rw [hdir_out, hproj_out, hno_ni, hout_proj_orig, hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  dsimp only [List.length_nil, List.take, List.drop, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
                  isplitl [Hcell_new]
                  · isplitl [Hcell_new]
                    · have h_slot_eq : ∀ (τ₁ τ₂ : SymTy) (hτ : τ₁ = τ₂) (x₁ : ctx.carrier τ₁) (x₂ : ctx.carrier τ₂), HEq x₁ x₂ →
                          OwnMutBindPlace env ctx bridge γt b τ₁ x₁ (fun r => binds.shrBinds r ++ retCur.shrBinds r) (fun _ _ _ _ => iprop(emp)) opaqueSpec =
                            OwnMutBindPlace env ctx bridge γt b τ₂ x₂ (fun r => binds.shrBinds r ++ retCur.shrBinds r) (fun _ _ _ _ => iprop(emp)) opaqueSpec := by
                        intro τ₁ τ₂ hτ x₁ x₂ he; subst hτ; cases he; rfl
                      rw [h_slot_eq cellTy.eraseSlotTy cellTy hcell_er _ (cast hcar_cell.symm a_res) (by dsimp only [a_out]; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))]
                      iapply (cell_ownMutBindPlace_cell env ctx bridge γt cellTy cellSem br b hres_cell hH_cell her_b hH_b hal_b (hb_cell_eq b her_b hb_nb hH_b) hcar_cell hbr_cell Hbounds_b a_res v_new (fun r => binds.shrBinds r ++ retCur.shrBinds r) (fun _ _ _ _ => iprop(emp)) opaqueSpec)
                      isplitr; · iexact Haddr_b
                      isplitl [Hcell_new]; · iexact Hcell_new
                      iexact Hinb_new
                    · itrivial
                  · isplitr; · itrivial
                    isplitr; · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, List.take]; unfold OwnNestedMutSlotsExact; itrivial
                    · itrivial
                · iexact Hψb'
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro r hr; simp only [hact, List.mem_singleton] at hr; subst hr; exact hcomp_eq))
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · rename_i hmf; rw [hmut_true] at hmf; cases hmf
          · iexact Hpool'

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF] in
private theorem cell_backClosureTuple_eq_single_raw {krate : Crate} {fd : FunDecl}
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap) (info : InferredSigSlots) (ρ : RegionVar)
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false) :
    BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap =
      BackSlotClosure Eff krate fd tyCarriers constVals dicts
        (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) adtMap := by
  unfold BackClosureTuple; rw [hdag]; dsimp only [List.map, rightProdType, BackRegionClosure]
  exact ite_eq_right_of_eq_false _ _ (by rw [hno_ni]; decide)

/-- Polymorphic Layer-1 `ITree` model for `Cell<T>::get_mut(&'ρ mut self) -> &'ρ mut T` via `CellEffDispatch`. -/
noncomputable def cellGetMutPolyITreeModel
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [cellTy.eraseSlotTy])
    (helem_er : elemTy.eraseSlotTy = elemTy) (hcell_er : cellTy.eraseSlotTy = cellTy)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    match dispatch (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap 64) with
    | none => _root_.Aeneas.ITree.ub "unsupported Cell<T> carrier"
    | some ⟨Val, ⟨hEq⟩, subVal⟩ =>
      letI : CellE Val -< Eff := subVal
      let a_id : _root_.Aeneas.ITree.CellId :=
        cast (by
          simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]
          rw [cell_evalHiCarrier_ref_adt]; exact hcell_car tyCarriers constVals layouts dicts) param
      let hdag_eq := cell_backClosureTuple_eq_single_raw tyCarriers constVals dicts adtMap info ρ hdag hno_ni
      let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
          (evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap) :=
        (cell_get_mut_back_itree (Eff := Eff) a_id).bind fun (x_old, k_back) =>
          let x_ret : evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap :=
            cast (by rw [hsigOut, cell_evalHiCarrier_ref_adt]; exact hEq.symm) x_old
          let cl : BackSlotClosure Eff krate fd tyCarriers constVals dicts
              (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) adtMap :=
            fun a_in =>
              let x_new : Val :=
                cast (by rw [hmi_eq, helem_er]; simp only [List.map, rightProdType]; exact hEq) a_in
              (k_back x_new).bind fun a_c =>
                pure (cast (by
                  rw [hmo_eq, hcell_er]; simp only [List.map, rightProdType]
                  exact (hcell_car tyCarriers constVals layouts dicts).symm) a_c)
          pure (x_ret, cast hdag_eq.symm cl)
      cast (by simp [ReturnAndBackTuple, hinf, hmut_true]) it_raw

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] [CellLibGS GF] in
private theorem cellGetMut_f_itree_eq_poly
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd) (hadt : ctx.adtMap = adtMap)
    (dispatch : CellEffDispatch Eff)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (ρ : RegionVar) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true)
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [cellTy.eraseSlotTy])
    (helem_er : elemTy.eraseSlotTy = elemTy) (hcell_er : cellTy.eraseSlotTy = cellTy)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff)
    (hcar_el : ctx.carrier elemTy = Val) (hcar_cell : ctx.carrier cellTy = _root_.Aeneas.ITree.CellId)
    (hEq_disp : evalHiCarrier krate fd ctx.tyCarriers ctx.constVals ctx.dicts elemTy adtMap 64 = Val)
    (hdisp : dispatch (evalHiCarrier krate fd ctx.tyCarriers ctx.constVals ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨hEq_disp⟩, subVal⟩)
    (h_param_eq : ParamTuple krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel =
      rightProdType (info.sig.inputs.map ctx.carrier))
    (h_ret_eq : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (ReturnAndBackTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts adtMap aliasFuel) =
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
        else ctx.carrier info.sig.output)) :
    (letI : CellE Val -< Eff := subVal
     let hdag_eq := cell_backClosureTuple_eq_single ctx info ρ hdag hno_ni
     fun (a_args : rightProdType (info.sig.inputs.map ctx.carrier)) =>
       let a_id : _root_.Aeneas.ITree.CellId :=
         cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Mut) (cast (by rw [hsigIn]; rfl) a_args))
       let it_raw : _root_.ITree.ITree (termE ⊕ₑ Eff)
           (ctx.carrier info.sig.output ×
             BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap) :=
         (cell_get_mut_back_itree (Eff := Eff) a_id).bind fun (x_old, k_back) =>
           let x_ret : ctx.carrier info.sig.output := cast (by rw [hsigOut, ctx.carrier_ref, hcar_el]) x_old
           let cl : BackSlotClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
               (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) ctx.adtMap :=
             fun a_in =>
               let x_new : Val := cast (by
                 have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy helem_er)
                 rw [hmi_eq]; simp [rightProdType]; exact hc.trans hcar_el) a_in
               (k_back x_new).bind fun a_c =>
                 pure (cast (by
                   have hc := ctx.carrier_eq_of_eraseSlotTy_eq (congrArg SymTy.eraseSlotTy hcell_er)
                   rw [hmo_eq]; simp [rightProdType]; exact (hc.trans hcar_cell).symm) a_c)
           pure (x_ret, cast hdag_eq.symm cl)
       cast (by rw [hmut_true]; rfl) it_raw) =
    (fun a_args =>
      cast h_ret_eq
        (cellGetMutPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hmut_true
          hdag hno_ni hmi_eq hmo_eq helem_er hcell_er hcell_car
          ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts (cast h_param_eq.symm a_args))) := by
  subst hadt; funext a_args; unfold cellGetMutPolyITreeModel; dsimp only; rw [hdisp]; dsimp only
  have ha_id :
      cast hcar_cell (cast (ctx.carrier_ref ρ cellTy .Mut) (cast (by rw [hsigIn]; rfl) a_args)) =
      cast (by
        simp only [ParamTuple, hinf, hsigIn, List.map, rightProdType]
        rw [cell_evalHiCarrier_ref_adt]; exact hcell_car ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts)
        (cast h_param_eq.symm a_args) :=
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
  rw [ha_id]
  exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))

/-- Lift `cellGetMutBackOwnSpec` into `OwnStateSpecs.aeneasPolyFnSpec` via `CellEffDispatch`. -/
theorem cellGetMut_polySpec_of_core
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [cellTy.eraseSlotTy])
    (hdir_in : (info.sig.output.directMutSlotTysAt ρ).length = 1)
    (hproj_in : (info.sig.output.projMutSlotTysAt ρ).length = 0)
    (hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length = 1)
    (hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0)
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (helem_er : elemTy.eraseSlotTy = elemTy) (hcell_er : cellTy.eraseSlotTy = cellTy)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    {Val : Type} (subVal : CellE Val -< Eff) (hcar_el : hvalid.ctx.carrier elemTy = Val)
    (hdisp : dispatch (evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
        hvalid.ctx.dicts elemTy adtMap 64) =
      some ⟨Val, ⟨(congrFun (cell_carrier_adtMap_eq hvalid hadt) elemTy).trans hcar_el⟩, subVal⟩)
    {H_T H_cell : HiTyRel T GF Eff pc} (hc_T : HiCopy H_T)
    (hres_T : hvalid.env.resolve? elemTy = some H_T) (hres_cell : hvalid.env.resolve? cellTy = some H_cell)
    (cellSem : SemTyInterp T GF pc) (br : CellSemBridge pc H_T.semInterp cellSem)
    (hH_cell : H_cell = cellHiTyRelWithSem H_T cellSem br) (hHi_T : H_T.HiTy = Val)
    (hbr_T : ∀ (a_l1 : hvalid.ctx.carrier elemTy) (a_hi : H_T.HiTy),
      hvalid.bridge.rel elemTy H_T hres_T a_l1 a_hi ↔ cast hHi_T a_hi = cast hcar_el a_l1)
    (hbr_cell : CellBridgeRel hvalid.env hvalid.ctx hvalid.bridge cellTy H_cell hres_cell
      (by unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _) (by rw [hH_cell]; rfl))
    (hb_cell_eq : ∀ b : MutPlaceBind T GF Eff pc,
      b.innerTy.eraseSlotTy = cellTy.eraseSlotTy → b.innerTy.hasBorrows = false → b.H_in = H_cell → b.innerTy = cellTy)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (hargs_fn : ∃ argLoc, func.args = [argLoc])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (γt_call : LLBCThreadId)
        (Φ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
        (p : MrPlace) (v : LLBCVal),
      letI : CellE H_T.HiTy -< Eff := cell_cast_subeff hHi_T subVal
      lfn_wp pc TermPost func
        (cellGetMutBackOwnSpec H_T cellSem br cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p v)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (cellGetMutPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hmut_true
            hdag hno_ni hmi_eq hmo_eq helem_er hcell_er hcell_car)
          binds hadt opaqueSpec) := by
  letI : CellE Val -< Eff := subVal
  let hcar_cell : hvalid.ctx.carrier cellTy = _root_.Aeneas.ITree.CellId := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hcell_car _ _ _ _
  have hSig := cellGetMut_ownSpec_of_core hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
    info ρ hne elemTy cellTy hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq
    hdir_in hproj_in hdir_out hproj_out helem_nb hcell_nb helem_er hcell_er hcar_el hcar_cell
    hc_T hres_T hres_cell cellSem br hH_cell hHi_T hbr_T hbr_cell hb_cell_eq binds func hargs_fn opaqueSpec
  refine hSig.trans ?_
  unfold aeneasPolyFnSpec
  rw [cellGetMut_f_itree_eq_poly hvalid.ctx hadt dispatch info hinf ρ elemTy cellTy
    hsigIn hsigOut hmut_true hdag hno_ni hmi_eq hmo_eq helem_er hcell_er hcell_car
    subVal hcar_el hcar_cell _ hdisp (cell_paramTuple_eq_of_hinf hvalid hinf hadt)
    (cell_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)]

/-- Package `Cell<T>::get_mut(&'ρ mut self) -> &'ρ mut T` as an `ExternFunCharon` with `CellEffDispatch`
    and guarded `hResolved`. -/
noncomputable def mkCellGetMutExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (dispatch : CellEffDispatch Eff) (ρ : RegionVar) (hne : ρ ≠ .erased) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [.ref ρ cellTy .Mut]) (hsigOut : info.sig.output = .ref ρ elemTy .Mut)
    (hmut_true : info.sig.hasNonStaticMutSignature = true) (hact : info.sig.activeRegions = [ρ])
    (hdag : info.outlivesDagOrder = [ρ]) (hno_ni : info.sig.nestedInnerRegions.contains ρ = false)
    (hmi_eq : mainInSlotTysAt info ρ = [elemTy.eraseSlotTy]) (hmo_eq : mainOutSlotTysAt info ρ = [cellTy.eraseSlotTy])
    (hdir_in : (info.sig.output.directMutSlotTysAt ρ).length = 1)
    (hproj_in : (info.sig.output.projMutSlotTysAt ρ).length = 0)
    (hdir_out : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ)).length = 1)
    (hproj_out : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)).length = 0)
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (helem_er : elemTy.eraseSlotTy = elemTy) (hcell_er : cellTy.eraseSlotTy = cellTy)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy adtMap 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId)
              (Φ : (rw.H_T.HiTy × (rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) _root_.Aeneas.ITree.CellId)) → IProp GF)
              (p : MrPlace) (v : LLBCVal),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellGetMutBackOwnSpec rw.H_T rw.cellSem rw.br rw.cellSem.resolvedTy.pointee (MSpecs γt_call) TermPost Φ p v))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = adtMap) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        Σ (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          PLift (∀ b : MutPlaceBind T GF Eff pc,
            b.innerTy.eraseSlotTy = cellTy.eraseSlotTy → b.innerTy.hasBorrows = false → b.H_in = rw.H_cell → b.innerTy = cellTy) ×
          { argLoc : LocalName // mfn.args = [argLoc] }) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv where
  funId := funId; fd := fd; hfind := hfind; adtMap := adtMap; aliasFuel := aliasFuel
  l1Env := l1Env; info := info; hinf := hinf; pureShrOk := true
  fModel := cellGetMutPolyITreeModel dispatch info hinf ρ elemTy cellTy hsigIn hsigOut hmut_true
    hdag hno_ni hmi_eq hmo_eq helem_er hcell_er hcell_car
  hSound := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨rw, ⟨hb_cell_eq⟩, ⟨argLoc, hargs_fn⟩⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    letI : HiCopy rw.H_T := rw.hc_T
    iapply (cellGetMut_polySpec_of_core MSpecs TermPost hvalid info hinf dispatch ρ hne elemTy cellTy
      hsigIn hsigOut hmut_true hact hdag hno_ni hmi_eq hmo_eq hdir_in hproj_in hdir_out hproj_out
      helem_nb hcell_nb helem_er hcell_er hadt hcell_car rw.subVal rw.hcar_el rw.hdisp rw.hc_T
      rw.hres_T rw.hres_cell rw.cellSem rw.br rw.hH_cell rw.hHi_T rw.hbr_T rw.hbr_cell hb_cell_eq
      binds mfn ⟨argLoc, hargs_fn⟩ fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end CellGetMutOwnSection

/-! ## Section 8: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section CellSanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {pc : ProgCtx T}
    {I_T cellSem : SemTyInterp T GF pc} (br : CellSemBridge pc I_T cellSem) :
    cellSem.resolvedTy.pointee.layout.metaKind = .None :=
  cellSem_metaKind_none br

private noncomputable def cellNewCharonSanity {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (info : InferredSigSlots) (hinf : inferSigSlots? krate 64 fd = some info)
    (dispatch : CellEffDispatch Eff) (elemTy cellTy : SymTy)
    (hsigIn : info.sig.inputs = [elemTy]) (hsigOut : info.sig.output = cellTy)
    (hnoMut : info.sig.hasNonStaticMutSignature = false) (hact : info.sig.activeRegions = [])
    (helem_nb : elemTy.hasBorrows = false) (hcell_nb : cellTy.hasBorrows = false)
    (hcell_car : ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
      (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
      evalHiCarrier krate fd tyCarriers constVals dicts cellTy (fun _ _ _ => none) 64 = _root_.Aeneas.ITree.CellId)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
          (_hinst : fnEnv.instValid hvalid)
          (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function)
          (rw : CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (γt_call : LLBCThreadId) (x : rw.H_T.HiTy) (mv_in : MrValue)
            (Φ : _root_.Aeneas.ITree.CellId → IProp GF),
            letI : HiCopy rw.H_T := rw.hc_T
            letI : CellE rw.H_T.HiTy -< Eff := cell_cast_subeff rw.hHi_T rw.subVal
            lfn_wp pc TermPost mfn
              (cellNewWpSpec rw.H_T rw.cellSem rw.br (MSpecs γt_call) TermPost Φ x mv_in))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd (fun _ _ _ => none) 64 {})
        (_hinst : fnEnv.instValid hvalid)
        (hadt : hvalid.ctx.adtMap = (fun _ _ _ => none)) (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        CellInstResolved dispatch elemTy cellTy hcell_car hvalid hadt) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkCellNewExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind (fun _ _ _ => none) 64 {}
    info hinf dispatch elemTy cellTy hsigIn hsigOut hnoMut hact helem_nb hcell_nb hcell_car hCore hResolved

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} :
    @mkCellGetMutExternFunCharon T _ GF hlc _ _ _ _ _ _ _ Eff pc =
      @mkCellGetMutExternFunCharon T _ GF hlc _ _ _ _ _ _ _ Eff pc := rfl

private theorem cell_uint32_ne_bool : UInt32 ≠ Bool := fun h => by
  have hc : ∀ (A B : Type) (hAB : A = B) {x y : A}, cast hAB x = cast hAB y → x = y := by
    rintro _ _ rfl _ _ heq; exact heq
  have h01 : (0 : UInt32) ≠ 1 := by decide
  have h02 : (0 : UInt32) ≠ 2 := by decide
  have h12 : (1 : UInt32) ≠ 2 := by decide
  cases h0 : cast h (0 : UInt32) <;>
    cases h1 : cast h (1 : UInt32) <;>
    cases h2 : cast h (2 : UInt32)
  all_goals first
    | exact h01 (hc _ _ h (h0.trans h1.symm))
    | exact h02 (hc _ _ h (h0.trans h2.symm))
    | exact h12 (hc _ _ h (h1.trans h2.symm))

private noncomputable def cellTwoCarrierDispatch (Eff : _root_.ITree.Effect.{0})
    (subU32 : CellE UInt32 -< Eff) (subBool : CellE Bool -< Eff) :
    CellEffDispatch Eff := fun α =>
  letI := Classical.propDecidable
  if h1 : α = UInt32 then some ⟨UInt32, ⟨h1⟩, subU32⟩
  else if h2 : α = Bool then some ⟨Bool, ⟨h2⟩, subBool⟩
  else none

private example {Eff : _root_.ITree.Effect.{0}}
    (subU32 : CellE UInt32 -< Eff) (subBool : CellE Bool -< Eff)
    (krate : Crate) (fd : FunDecl) (hnt : 0 < fd.generics.numTypes)
    (cv : Fin fd.generics.numConsts → Int) (l : Fin fd.generics.numTypes → RustLayout)
    (d1 : TraitDictTuple Eff krate fd (fun _ => UInt32) cv l)
    (d2 : TraitDictTuple Eff krate fd (fun _ => Bool) cv l) :
    cellTwoCarrierDispatch Eff subU32 subBool
        (evalHiCarrier krate fd (fun _ => UInt32) cv d1 (.typeVar 0) (fun _ _ _ => none) 64) =
      some ⟨UInt32, ⟨by simp [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]⟩, subU32⟩ ∧
    cellTwoCarrierDispatch Eff subU32 subBool
        (evalHiCarrier krate fd (fun _ => Bool) cv d2 (.typeVar 0) (fun _ _ _ => none) 64) =
      some ⟨Bool, ⟨by simp [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]⟩, subBool⟩ := by
  have h1 : ∀ (α : Type) (h : α = UInt32),
      cellTwoCarrierDispatch Eff subU32 subBool α = some ⟨UInt32, ⟨h⟩, subU32⟩ := by
    rintro _ rfl; simp [cellTwoCarrierDispatch]
  have h2 : ∀ (α : Type) (h : α = Bool),
      cellTwoCarrierDispatch Eff subU32 subBool α = some ⟨Bool, ⟨h⟩, subBool⟩ := by
    rintro _ rfl; simp [cellTwoCarrierDispatch, dite_eq_right cell_uint32_ne_bool.symm]
  exact ⟨h1 _ _, h2 _ _⟩

end CellSanityCanaries

end Aeneas.Stdlib
