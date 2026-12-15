/-
  Wave-6A Advent of Code Group-1 `Vec` & `SliceIndex` Standard Library Adapters
  (`Aeneas.Stdlib.VecAndSliceAocAdapters`, Batch 151 Add-On).

  Thin `ExternFunCharon` adapter module bridging locked Wave-4A `SliceIndexOpsWP` and
  `VecPopIndexDropWP` specifications to Charon `0.1.341`'s real AoC `.llbc` signatures:
  1. **`[P1-B151-3]`**: Swapped-argument `<usize as SliceIndex<[T0]>>::index{,_mut}` (`FD[4], FD[5]`)
     (`fn<'r0>(usize, &'r0 [T0]) -> &'r0 T0` and `fn<'r0>(usize, &'r0 mut [T0]) -> &'r0 mut T0`),
     plus `CoreSliceIndexMethods` / `usizeSliceIndexMethods` / `packUsizeSliceIndexClauseDict`.
  2. **`[P1-B151-1]`**: Generic `<Vec<T0, T2> as Index<T1>>::index` (`Day09` `FD[20]`, `Day03` `FD[22]`)
     and `<Vec<T0, T2> as IndexMut<T1>>::index_mut` (`Day09` `FD[24]`) dispatching via `SliceIndex<T1, [T0]>`
     in `dicts` (`inputs = [.ref (.free 0) vecTy .Shared/.Mut, .typeVar 1]`,
     `output = .ref (.free 0) (.traitType (.clause cid) aid) .Shared/.Mut`), instantiated at `T1 = usize`.
  3. **`[P1-B151-2]`**: `mkVecPopCrateOptionExternFunCharon` (`Day03` `Vec::pop`) adapting
     `VecPopIndexDropWPCore.vecPopSpec` to `CrateOptionCarrier (tyCarriers ⟨0, hnt⟩)` (`EnumCarrier [Unit, α]`).
-/

import Proofs.Aeneas.Stdlib.SliceAndIterOpsWP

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

/-! ## Section 1: `[P1-B151-3]` Swapped-Arg `<usize as SliceIndex<[T0]>>::index{,_mut}` & `CoreSliceIndexMethods` -/

/-- Layer-1 trait-dictionary method table for `core::slice::index::SliceIndex<I, [T]>`
    with associated type `Output = Out`. -/
structure CoreSliceIndexMethods (Eff : _root_.ITree.Effect.{0}) (I T Out : Type) : Type where
  indexItree : I → List T → _root_.ITree.ITree (termE ⊕ₑ Eff) Out
  indexMutItree : I → List T →
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Out × (Out → _root_.ITree.ITree (termE ⊕ₑ Eff) (List T)))

/-- Safe `.Abort` fallback `CoreSliceIndexMethods` table for unresolved dictionary slots. -/
def coreSliceIndexFallback {Eff : _root_.ITree.Effect.{0}} {I T Out : Type} :
    CoreSliceIndexMethods Eff I T Out where
  indexItree := fun _ _ => TermE.term .Abort
  indexMutItree := fun _ _ => TermE.term .Abort

/-- Canonical `CoreSliceIndexMethods` instance for `TI[4]`: `usize : SliceIndex<[T]>` (`Output = T`). -/
def usizeSliceIndexMethods {Eff : _root_.ITree.Effect.{0}} (T : Type) :
    CoreSliceIndexMethods Eff Usize64 T T where
  indexItree := fun idx xs => slice_index_shr_itree (Eff := Eff) xs idx
  indexMutItree := fun idx xs => slice_index_mut_itree (Eff := Eff) xs idx

/-- Pack `usizeSliceIndexMethods T` into a `TraitClauseDict` with `assocTy _ = T`. -/
def packUsizeSliceIndexClauseDict {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    (T : Type) (traitDeclId : Option TraitDeclId := none) :
    TraitClauseDict Eff krate tyCarriers constVals layouts :=
  TraitClauseDict.packMethods (usizeSliceIndexMethods (Eff := Eff) T)
    traitDeclId (fun _ => T)

@[simp] theorem packUsizeSliceIndexClauseDict_assocTyOf
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    (T : Type) (tid : Option TraitDeclId) (aid : AssocTypeId) :
    (packUsizeSliceIndexClauseDict (Eff := Eff) (krate := krate)
      (tyCarriers := tyCarriers) (constVals := constVals) (layouts := layouts) T tid).assocTyOf aid = T := rfl

@[simp] theorem extractMethods_packUsizeSliceIndexClauseDict
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    (T : Type) (tid : Option TraitDeclId)
    (fb : CoreSliceIndexMethods Eff Usize64 T T) :
    TraitClauseDict.extractMethods (CoreSliceIndexMethods Eff Usize64 T T) fb
      (packUsizeSliceIndexClauseDict (Eff := Eff) (krate := krate)
        (tyCarriers := tyCarriers) (constVals := constVals) (layouts := layouts) T tid) =
      usizeSliceIndexMethods (Eff := Eff) T :=
  TraitClauseDict.extractMethods_packMethods fb _ tid (fun _ => T) _ _

section UsizeSliceIndexSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Swapped-argument `LFnSpec` for `<usize as SliceIndex<[T]>>::index(usize, &'r0 [T]) -> &'r0 T` (`FD[4]`). -/
noncomputable def usizeSliceIndexShrLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
    (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ).Pre γt args.reverse
  Post := (sliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ).Post

/-- Swapped-argument `LFnSpec` for `<usize as SliceIndex<[T]>>::index_mut(usize, &'r0 mut [T]) -> &'r0 mut T` (`FD[5]`). -/
noncomputable def usizeSliceIndexMutLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args := (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ).Pre γt args.reverse
  Post := (sliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ).Post

/-- Symbolic signature for `<usize as SliceIndex<[T0]>>::index<'r0>(usize, &'r0 [T0]) -> &'r0 T0`. -/
def usizeSliceIndexShrSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.scalar (.Integer (.Unsigned .Usize)), .ref (.free 0) (.slice (.typeVar 0)) .Shared]
  output   := .ref (.free 0) (.typeVar 0) .Shared
  outlives := []

theorem usizeSliceIndexShrSig_hasNonStaticMut :
    usizeSliceIndexShrSig.hasNonStaticMutSignature = false := by
  unfold SymFunSig.hasNonStaticMutSignature SymFunSig.activeRegions
  simp [usizeSliceIndexShrSig, SymTy.hasMutBorrowIn.eq_def]

/-- Symbolic signature for `<usize as SliceIndex<[T0]>>::index_mut<'r0>(usize, &'r0 mut [T0]) -> &'r0 mut T0`. -/
def usizeSliceIndexMutSig : SymFunSig where
  regions  := [.free 0]
  inputs   := [.scalar (.Integer (.Unsigned .Usize)), .ref (.free 0) (.slice (.typeVar 0)) .Mut]
  output   := .ref (.free 0) (.typeVar 0) .Mut
  outlives := []

theorem usizeSliceIndexMutSig_hasNonStaticMut :
    usizeSliceIndexMutSig.hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature usizeSliceIndexMutSig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def, SymTy.hasMutBorrowIn.eq_def]; simp

theorem usizeSliceIndexMutSig_nestedInnerRegions :
    usizeSliceIndexMutSig.nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show usizeSliceIndexMutSig.activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, usizeSliceIndexMutSig, List.flatMap_cons, List.flatMap_nil]
  rw [SymTy.collectNestedOuterRegions.eq_def, SymTy.collectNestedOuterRegions.eq_def,
      SymTy.collectNestedOuterRegions.eq_def]
  simp [SymTy.collectNestedOuterRegions.eq_def]

theorem usizeSliceIndexMut_outlivesDagOrder :
    (inferSigSlots usizeSliceIndexMutSig).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show usizeSliceIndexMutSig.activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor usizeSliceIndexMutSig = fun _ => [] from by
    funext r; unfold outlivesChildrenFor usizeSliceIndexMutSig; rfl]
  rfl

theorem usizeSliceIndexMut_mainInSlotTys :
    mainInSlotTysAt (inferSigSlots usizeSliceIndexMutSig) (.free 0) = [.typeVar 0] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots usizeSliceIndexMutSig).sig = usizeSliceIndexMutSig from rfl,
      show usizeSliceIndexMutSig.nestedInnerRegions = [] from usizeSliceIndexMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, usizeSliceIndexMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def]; simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def]; simp

theorem usizeSliceIndexMut_mainOutSlotTys :
    mainOutSlotTysAt (inferSigSlots usizeSliceIndexMutSig) (.free 0) = [.slice (.typeVar 0)] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots usizeSliceIndexMutSig).sig = usizeSliceIndexMutSig from rfl,
      show usizeSliceIndexMutSig.nestedInnerRegions = [] from usizeSliceIndexMutSig_nestedInnerRegions]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, usizeSliceIndexMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]
  simp only [beq_self_eq_true, ↓reduceIte, SymTy.eraseSlotTy.eq_def]
  rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def usizeSliceIndexShrPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexShrSig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : Usize64 × List (tyCarriers ⟨0, hnt⟩) :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [usizeSliceIndexShrSig, List.map, rightProdType]
        rw [slice_evalHiCarrier_usize_adt, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt]) a_args
    cast (by
      dsimp only [ReturnAndBackTuple]; rw [hinf]; dsimp only
      rw [hsig, usizeSliceIndexShrSig_hasNonStaticMut]
      simp only [Bool.false_eq_true, ↓reduceIte, usizeSliceIndexShrSig]
      rw [mem_evalHiCarrier_ref_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_shr_itree (Eff := Eff) pair.2 pair.1)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def usizeSliceIndexMutPolyITreeModel {krate : Crate} (fd : FunDecl)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (hnt : 0 < fd.generics.numTypes)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals _ dicts a_args =>
    let pair : Usize64 × List (tyCarriers ⟨0, hnt⟩) :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [usizeSliceIndexMutSig, List.map, rightProdType]
        rw [slice_evalHiCarrier_usize_adt, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt]) a_args
    cast (by
      simp only [ReturnAndBackTuple, hinf]; rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if usizeSliceIndexMutSig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts usizeSliceIndexMutSig.output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts (inferSigSlots usizeSliceIndexMutSig) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts usizeSliceIndexMutSig.output adtMap)
      rw [usizeSliceIndexMutSig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [usizeSliceIndexMut_outlivesDagOrder]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots usizeSliceIndexMutSig).sig.nestedInnerRegions = [] from usizeSliceIndexMutSig_nestedInnerRegions]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [usizeSliceIndexMut_mainInSlotTys, usizeSliceIndexMut_mainOutSlotTys]
      simp [usizeSliceIndexMutSig, rightProdType,
        mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
        mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt])
      (slice_index_mut_itree (Eff := Eff) pair.2 pair.1)

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_popCallShrBind_swapped_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {a₀ : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    {τ₁ : SymTy} {a₁ : ctx.carrier τ₁}
    {b : ShrPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep2 : popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ binds.toCursor = (true, cur₁))
    (hpop : popCallShrBind binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.shrBinds (.free 0) = [b] ∧ binds.compoundShrBinds (.free 0) = [] := by
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_u : popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₀ binds.toCursor = (true, binds.toCursor) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₀ binds.toCursor hb_u
  rw [hpop_u] at hpop_ok; dsimp only at hpop_ok
  rw [hstep2] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hs : binds.shrBinds (.free 0) with
  | nil => rw [hs] at hpop; cases hpop
  | cons b' tl =>
    rw [hs] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
    have htl := hrem0.2.2.1; rw [← hcur₁] at htl; simp only [beq_self_eq_true, ↓reduceIte] at htl
    have hcomp := hrem0.2.2.2.1; rw [← hcur₁] at hcomp
    cases hb'; subst htl; exact ⟨rfl, hcomp⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_popCallMutBind_swapped_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {a₀ : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))}
    {τ₁ : SymTy} {a₁ : ctx.carrier τ₁}
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep2 : popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ binds.toCursor = (true, cur₁))
    (hpop : popCallMutBind false binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false τ₁ a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.mutBinds (.free 0) = [b] ∧
    binds.nestedMutBinds (.free 0) = [] ∧
    binds.shrBinds (.free 0) = [] ∧
    binds.compoundShrBinds (.free 0) = [] ∧
    binds.projMutBinds (.free 0) = [] ∧
    binds.nestedProjMutBinds (.free 0) = [] := by
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_u : popCallValBindsVal ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize))) a₀ binds.toCursor = (true, binds.toCursor) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₀ binds.toCursor hb_u
  rw [hpop_u] at hpop_ok; dsimp only at hpop_ok
  rw [hstep2] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  have hf1 := popCallMutBind_false_fields hpop
  refine ⟨?_,
    (congrFun hf1.1 (.free 0)).symm.trans hrem0.2.1,
    (congrFun hf1.2.1 (.free 0)).symm.trans hrem0.2.2.1,
    (congrFun hf1.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.1,
    (congrFun hf1.2.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.2.1,
    (congrFun hf1.2.2.2.2 (.free 0)).symm.trans hrem0.2.2.2.2.2⟩
  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hlist : binds.mutBinds (.free 0) with
  | nil => rw [hlist] at hpop; cases hpop
  | cons b' tl =>
    rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb'_s hcur₁; injection hb'_s with hb'
    have htl_nil : tl = [] := by
      have h0 := hrem0.1; rw [← hcur₁] at h0; simp only [beq_self_eq_true, ↓reduceIte] at h0; exact h0
    subst hb'; subst htl_nil; rfl

theorem usizeSliceIndexShr_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexShrSig) (hnt : 0 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
        (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
      lfn_wp pc TermPost func (usizeSliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (usizeSliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig) binds hadt opaqueSpec) := by
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by rw [hsig]; exact usizeSliceIndexShrSig_hasNonStaticMut
  have hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .Usize)), .ref (.free 0) (.slice (.typeVar 0)) .Shared] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Shared := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hres_sl := resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  let al_u := sliceUsizeAl T
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.scalar (.Integer (.Unsigned .Usize))) (.ref (.free 0) (.slice (.typeVar 0)) .Shared) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  have hstep0 :
      popCallValBindsVal hvalid.ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize)))
        (cast (by rw [hsigIn]; rfl) binds.a_args :
          hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).1 binds.toCursor =
      (true, binds.toCursor) :=
    popCallValBindsVal_borrowFree _ _ _ _ _ _ _ hb_u
  irevert Hhd; rw [mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Hhd
  icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
      (.scalar (.Integer (.Unsigned .Usize))) _ mv0 ty0 hres_u) $$ Hhd with
    ⟨%idx_raw, %⟨hty0, hrel_idx⟩, Hown_idx⟩
  subst hty0
  icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv0).mp $$ Hown_idx with ⟨%hmv0, _⟩
  subst hmv0
  irevert Htl; rw [hstep0]; iintro Htl
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (slice_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv1 ty1 binds.toCursor cur₁ hb_sl hpop) $$ Htl with %hf
      exact False.elim hf
    | some b =>
      icases (slice_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv1 ty1 binds.toCursor cur₁ b hb_sl hpop hres_sl) $$ Htl with
        ⟨%hH, %⟨hmv1, hty1, hal_b, _her_b, hrel_sl⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv1; subst hty1
      have hstep2 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).2 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hb_sl, hpop]; rfl
      obtain ⟨hshr_eq, hcomp_eq⟩ := vac_popCallShrBind_swapped_eq binds hstep2 hpop hpop_ok
      let a_hi_sl : List H_T.HiTy := cast (congrArg HiTyRel.HiTy hH) b.a_hi
      let w_sl : List H_T.ShrWit := cast (congrArg HiTyRel.ShrWit hH) b.w
      have hinb_b_conv :
          PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
            SlicePlaceInboundsFor (sliceElemSz H_T hsized) b.place :=
        (by rw [hH] : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF} PlaceInboundsFor (sliceHiTyRel H_T hsized) b.place).trans
          (hSliceInb b.place)
      icases (slice_shrHiPlace_congr_H_slice H_T hsized hH γt b.q b.place b.a_hi b.w b.u) $$ Hshr_b with Hshr_b'
      icases hinb_b_conv $$ Hinb_b with #Hinb_sl
      icases (sliceShrHiPlace_val_eq_slice H_T hsized γt b.q b.place a_hi_sl w_sl b.u) $$ Hshr_b' with
        ⟨%us_b, %hu_b, Hshr_b'⟩
      icases slice_shrHiPlace_pure_meta H_T hsized γt b.q b.place a_hi_sl w_sl us_b $$ Hshr_b' with
        ⟨%⟨_hwlen, _hus_len, hsp_b⟩, Hshr_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_sl.length hsp_b.1 $$ Hinb_sl with
        ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (Usize64 × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [usizeSliceIndexShrSig, List.map, rightProdType]
        rw [slice_evalHiCarrier_usize_adt, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)) := by rw [hsigIn]; rfl
      have h_comp1 : Usize64 = hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := by
        unfold PolyTyCtx.carrier; rw [hadt, slice_evalHiCarrier_usize_adt]
      have h_comp2 :
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared) := by
        rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
      let pair_l1 : Usize64 × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have h_p2_eq :
          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2 =
          cast (hvalid.ctx.carrier_slice (.typeVar 0))
            (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).2) := by
        have h2 := hc_pair.2
        have he1 : HEq (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2)
            (cast h_comp2 pair_l1.2) := (cast_heq _ _).trans (cast_heq _ _).symm
        have he2 : HEq (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2
            (cast (hvalid.ctx.carrier_slice (.typeVar 0))
              (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                  hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).2)) := by
          have h_p_eq :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).2 := by rw [cast_cast]
          rw [h_p_eq]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        exact eq_of_heq (he1.trans ((heq_of_eq h2).trans he2))
      have hrel_sl' : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
          (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).2) a_hi_sl := by
        have h_rec_heq : ∀ {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂) (a : H₁.HiTy),
            HEq (h ▸ a) a := fun h _ => by subst h; rfl
        have h_eq : @Eq ((sliceHiTyRel H_T hsized).HiTy) (hH ▸ b.a_hi) a_hi_sl :=
          eq_of_heq ((h_rec_heq hH b.a_hi).trans (cast_heq _ _).symm)
        exact (congrArg (hvalid.bridge.rel _ _ hres_sl _) h_eq).mp hrel_sl
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2) a_hi_sl := by
        rw [h_p2_eq]; exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ _).mp hrel_sl'
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.2 a_hi_sl hrel_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      have hidx_eq : idx64 = pair_l1.1 := by
        apply usize64_eq_of_val_eq
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw]
        have hrel_v := (hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_u _ _).mp hrel_idx
        have h1 := hc_pair.1
        have hp1_eq :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).1 := by rw [cast_cast]
        have h_c_eq : cast (hvalid.ctx.carrier_uint .Usize)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Shared)).1 = pair_l1.1 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp1_eq.symm).trans ((heq_of_eq h1.symm).trans (cast_heq _ _)))
        rw [← hrel_v, h_c_eq]
      rcases hargs_fn with ⟨a0, a1, _hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      have h_ty_it :
          hvalid.ctx.tyCarriers ⟨0, hnt⟩ =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        rw [hnoMut, hsigOut]
        exact (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm.trans
          ((mem_evalHiCarrier_ref_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap (.free 0) (.typeVar 0) .Shared).symm.trans
            (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.ref (.free 0) (.typeVar 0) .Shared)))
      have h_arg_eq_m :
          ((Value.Int idx_raw.val : MrValue),
            (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
          ((Value.Int idx64.val : MrValue), Ty.Int (IntType.usizeTy T)) :=
        slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw
      by_cases hix : idx64.toNat < a_hi_sl.length
      · have hix_l1 : pair_l1.1.toNat < pair_l1.2.length := by rw [← hidx_eq, hlen_l1]; exact hix
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast (by
            rw [hsigOut]
            exact (mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt).symm.trans
              ((mem_evalHiCarrier_ref_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap (.free 0) (.typeVar 0) .Shared).symm.trans
                (congrFun (mem_carrier_adtMap_eq hvalid hadt) (.ref (.free 0) (.typeVar 0) .Shared))))
            (pair_l1.2[pair_l1.1.toNat]'hix_l1)
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hnoMut]) a_out0
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (usizeSliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              pure res_val := by
          unfold usizeSliceIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_left hix_l1, cast_cast]
          refine slice_cast_itree_pure _ h_ty_it _ res_val ?_
          dsimp only [res_val, a_out0]
          exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        iapply threadWP_fupd; imod Hwp with Hψ; imodintro
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %idx64
          %(fun x_el => iprop(⌜x_el = a_hi_sl[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Int idx64.val, .Int (IntType.usizeTy T)),
             (.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold usizeSliceIndexShrLFnSpec sliceIndexShrLFnSpec; dsimp only [List.reverse, List.reverseAux]
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_shr_itree_eq_pure a_hi_sl idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold usizeSliceIndexShrLFnSpec at Hpost; iunfold sliceIndexShrLFnSpec at Hpost
          icases Hpost with ⟨%hix', %hiw', %hiu', %hrv, Hpool_u', Hshr_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := sliceElemPlace b.place (sliceElemSz H_T hsized) idx64.toNat
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
          let b_ret : ShrPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret,
              q := b.q, a_hi := a_hi_sl[idx64.toNat]'hix,
              w := w_sl[idx64.toNat]'hiw', u := us_b[idx64.toNat]'hiu' }
          let retCur : CallBindCursor T GF Eff pc :=
            { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hshr_el Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [slice_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ _ _ hnoMut]
              isplitl [Hshr_el]
              · have h_rel_el : hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared) (cast (by rw [hsigOut]) a_out0))
                    (a_hi_sl[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Shared) (cast (by rw [hsigOut]) a_out0) =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.2[pair_l1.1.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                  rw [h_eq_car]
                  have h_idx_get : a_hi_sl[idx64.toNat]'hix = a_hi_sl[pair_l1.1.toNat]'(hidx_eq ▸ hix) := by
                    simp only [hidx_eq]
                  rw [h_idx_get]; exact hrel_get pair_l1.1.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by
                  dsimp only [b_ret, p_elem, sliceElemPlace, placeOffset]; exact hsp_b.2.1
                iapply (slice_ownCallRet_ref_inner_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info _ rv (.free 0) (.typeVar 0) b_ret H_T hb_tv hres_T hsigOut rfl rfl ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hshr_el]; · rw [← hx_eq]; iexact Hshr_el
                · rw [placeInboundsFor_sized_eq hsized]
                  isplitr
                  · ipureintro; exact sizedPlaceAddrBounds_sliceElemPlace H_T hsized haddr_b hsp_b.2.2.1 hix
                  · iexact Hinb_el
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hlist
                have hlist_ret : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
                rw [hlist_ret, hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
                isplitr; · iexact Haddr_b
                have hshr_back_conv :
                    (sliceHiTyRel H_T hsized).shrHiPlace γt b.q b.place a_hi_sl w_sl (.slice us_b) ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  rw [hu_b]; exact slice_shrHiPlace_congr_H_slice_symm H_T hsized hH γt b.q b.place b.a_hi b.w (.slice us_b)
                iapply hshr_back_conv; iapply Hwand; dsimp only [b_ret]; rw [hx_eq]; iexact Hshr_ret
            · iexact Hpool'
      · have hix_l1 : ¬ (pair_l1.1.toNat < pair_l1.2.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (usizeSliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold usizeSliceIndexShrPolyITreeModel slice_index_shr_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]; exact slice_cast_itree_abort _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        iapply threadWP_fupd; imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree (Eff := Eff) a_hi_sl idx64) (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_shr_itree_eq_abort a_hi_sl idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        ihave Hix_wp := Hcore $$ %b.q %b.place %a_hi_sl %w_sl %us_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Int idx64.val, .Int (IntType.usizeTy T)),
             (.Ptr b.place.ptr, .Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
          %callee_ret_ty [] [Hshr_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold usizeSliceIndexShrLFnSpec sliceIndexShrLFnSpec; dsimp only [List.reverse, List.reverseAux]
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hshr_b']; · iexact Hshr_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [usizeSliceIndexShrLFnSpec, sliceIndexShrLFnSpec]
          iintro ⟨%_, %_, %_, %_, _, _, _, _, Hfalse⟩; iexfalso; iexact Hfalse

/-- Package `<usize as SliceIndex<[T0]>>::index(usize, &'r0 [T0]) -> &'r0 T0` (`FD[4]`, `[P1-B151-3]`). -/
noncomputable def mkUsizeSliceIndexExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexShrSig) (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (q : Qp) (p_slice : MrPlace) (xs : List H_T.HiTy) (ws : List H_T.ShrWit)
          (us : List LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (usizeSliceIndexShrLFnSpec MSpecs TermPost H_T hsized q p_slice xs ws us idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (_hadt : hvalid.ctx.adtMap = adtMap)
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
  fModel    := usizeSliceIndexShrPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (usizeSliceIndexShr_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hnt hadt
      hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %q %p_slice %xs %ws %us %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %q %p_slice %xs %ws %us %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

theorem usizeSliceIndexMut_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes) (hadt : hvalid.ctx.adtMap = adtMap)
    {H_T : HiTyRel T GF Eff pc} (hres_T : hvalid.env.resolve? (.typeVar 0) = some H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hSliceInb : ∀ p, PlaceInboundsFor (sliceHiTyRel H_T hsized) p ⊢@{IProp GF}
      SlicePlaceInboundsFor (sliceElemSz H_T hsized) p)
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (func : Function) (hargs_fn : ∃ a0 a1, func.args = [a0, a1])
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
        (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost func (usizeSliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (usizeSliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq)
          binds hadt opaqueSpec) := by
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact usizeSliceIndexMutSig_hasNonStaticMut
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact usizeSliceIndexMut_outlivesDagOrder
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change usizeSliceIndexMutSig.nestedInnerRegions.contains (.free 0) = false
    rw [usizeSliceIndexMutSig_nestedInnerRegions]; rfl
  have hsigIn : info.sig.inputs = [.scalar (.Integer (.Unsigned .Usize)), .ref (.free 0) (.slice (.typeVar 0)) .Mut] := by
    rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.typeVar 0) .Mut := by rw [hsig]; rfl
  have hres_sl := resolveSymHiTyRel?_slice_typeVar0 hvalid.env hres_T hsized
  have hb_sl : (SymTy.slice (.typeVar 0)).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTy.hasBorrows.eq_def]
  have hb_tv : (SymTy.typeVar 0).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_u : (SymTy.scalar (.Integer (.Unsigned .Usize))).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  let al_u := sliceUsizeAl T
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  have hres_u := resolveSymHiTyRel?_usize hptr8 hvalid.env
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.scalar (.Integer (.Unsigned .Usize))) (.ref (.free 0) (.slice (.typeVar 0)) .Mut) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  have hstep0 :
      popCallValBindsVal hvalid.ctx opaqueSpec γt false (.scalar (.Integer (.Unsigned .Usize)))
        (cast (by rw [hsigIn]; rfl) binds.a_args :
          hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).1 binds.toCursor =
      (true, binds.toCursor) :=
    popCallValBindsVal_borrowFree _ _ _ _ _ _ _ hb_u
  irevert Hhd; rw [mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_u]; iintro Hhd
  icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
      (.scalar (.Integer (.Unsigned .Usize))) _ mv0 ty0 hres_u) $$ Hhd with
    ⟨%idx_raw, %⟨hty0, hrel_idx⟩, Hown_idx⟩
  subst hty0
  icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv0).mp $$ Hown_idx with ⟨%hmv0, _⟩
  subst hmv0
  irevert Htl; rw [hstep0]; iintro Htl
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv1 ty1 binds.toCursor cur₁ hne0 hb_sl hpop) $$ Htl with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) (.slice (.typeVar 0)) _ mv1 ty1 binds.toCursor cur₁ b hne0 hb_sl hpop hres_sl) $$ Htl with
        ⟨%v_b, %a_hi_sl, %⟨hmv1, hty1, hal_b, her_b, hb_nb, _hH, hrel_sl⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv1; subst hty1
      have hstep2 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) (.slice (.typeVar 0)) .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).2 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hb_sl, hpop]
      obtain ⟨hmut_eq, hnest_eq, hshr_eq, hcomp_eq, hproj_eq, hnest_proj_eq⟩ :=
        vac_popCallMutBind_swapped_eq binds hstep2 hpop hpop_ok
      let a_hi_list : List H_T.HiTy := a_hi_sl
      icases (hSliceInb b.place) $$ Hinb_b with #Hinb_sl
      icases (sliceOwnHiPlace_val_eq_slice H_T hsized γt b.place a_hi_list v_b) $$ Hown_b with
        ⟨%vs_b, %_hv_b, Hown_b'⟩
      icases slice_ownHiPlace_pure_meta H_T hsized γt b.place a_hi_list vs_b $$ Hown_b' with
        ⟨%⟨hvlen, hsp_b⟩, Hown_b'⟩
      icases slicePlaceInboundsFor_elim (sliceElemSz H_T hsized) b.place a_hi_list.length (hvlen ▸ hsp_b.1) $$ Hinb_sl with
        ⟨#Hinb_sz, %haddr_b⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (Usize64 × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [usizeSliceIndexMutSig, List.map, rightProdType]
        rw [slice_evalHiCarrier_usize_adt, mem_evalHiCarrier_ref_adt, slice_evalHiCarrier_slice_adt,
          mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap hnt]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
           hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)) := by rw [hsigIn]; rfl
      have h_comp1 : Usize64 = hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) := by
        unfold PolyTyCtx.carrier; rw [hadt, slice_evalHiCarrier_usize_adt]
      have h_comp2 :
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) =
          hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut) := by
        rw [hvalid.ctx.carrier_ref, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt]
      let pair_l1 : Usize64 × List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have h_p2_eq :
          cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2 =
          cast (hvalid.ctx.carrier_slice (.typeVar 0))
            (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).2) := by
        have h2 := hc_pair.2
        have he1 : HEq (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2)
            (cast h_comp2 pair_l1.2) := (cast_heq _ _).trans (cast_heq _ _).symm
        have he2 : HEq (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2
            (cast (hvalid.ctx.carrier_slice (.typeVar 0))
              (cast (hvalid.ctx.carrier_ref (.free 0) (.slice (.typeVar 0)) .Mut)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                  hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).2)) := by
          have h_p_eq :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
                hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).2 := by rw [cast_cast]
          rw [h_p_eq]; exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        exact eq_of_heq (he1.trans ((heq_of_eq h2).trans he2))
      have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) H_T hres_T)
          (cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm) pair_l1.2) a_hi_list := by
        rw [h_p2_eq]; exact (hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl _ a_hi_sl).mp hrel_sl
      obtain ⟨hlen_l1, hrel_get⟩ := list_forall2_cast_left _ (mem_carrier_typeVar hvalid.ctx hnt).symm
        pair_l1.2 a_hi_list hrel_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      have hidx_eq : idx64 = pair_l1.1 := by
        apply usize64_eq_of_val_eq
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw]
        have hrel_v := (hvalid.bridge.rel_uint .Usize al_u hsz_u hal_u hres_u _ _).mp hrel_idx
        have h1 := hc_pair.1
        have hp1_eq :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).1 := by rw [cast_cast]
        have h_c_eq : cast (hvalid.ctx.carrier_uint .Usize)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.scalar (.Integer (.Unsigned .Usize))) ×
              hvalid.ctx.carrier (.ref (.free 0) (.slice (.typeVar 0)) .Mut)).1 = pair_l1.1 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp1_eq.symm).trans ((heq_of_eq h1.symm).trans (cast_heq _ _)))
        rw [← hrel_v, h_c_eq]
      rcases hargs_fn with ⟨a0, a1, _hfloc_eq⟩
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨ap0, _ | ⟨ap1, _ | _⟩⟩ <;> simp at hlen_ap
      have h_bk_eq :
          (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        rw [hinfo_eq, show info.sig = usizeSliceIndexMutSig from hsig]
        dsimp only [BackClosureTuple]; rw [usizeSliceIndexMut_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots usizeSliceIndexMutSig).sig.nestedInnerRegions = [] from usizeSliceIndexMutSig_nestedInnerRegions]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [usizeSliceIndexMut_mainInSlotTys, usizeSliceIndexMut_mainOutSlotTys, hadt]
        simp [rightProdType, slice_evalHiCarrier_slice_adt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt]
      have h_out_eq : hvalid.ctx.tyCarriers ⟨0, hnt⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref]; exact (mem_carrier_typeVar hvalid.ctx hnt).symm
      have h_arg_eq_m :
          ((Value.Int idx_raw.val : MrValue),
            (uScalarHiTyRel (GF := GF) (Eff := Eff) pc UIntTy.Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty) =
          ((Value.Int idx64.val : MrValue), Ty.Int (IntType.usizeTy T)) :=
        slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw
      by_cases hix : idx64.toNat < a_hi_list.length
      · have hix_l1 : pair_l1.1.toNat < pair_l1.2.length := by rw [← hidx_eq, hlen_l1]; exact hix
        let a_out0 : hvalid.ctx.carrier info.sig.output := cast h_out_eq (pair_l1.2[pair_l1.1.toNat]'hix_l1)
        let bk_fn : hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) :=
          fun el' => pure (pair_l1.2.set pair_l1.1.toNat el')
        let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
          cast h_bk_eq bk_fn
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hmut_true]) (a_out0, bk_raw)
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (usizeSliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              pure res_val := by
          unfold usizeSliceIndexMutPolyITreeModel slice_index_mut_itree
          dsimp only; rw [dite_eq_left hix_l1, cast_cast]
          exact mem_cast_itree_pair_eq _ h_out_eq h_bk_eq (by simp [hmut_true]) _ _ a_out0 bk_raw rfl rfl
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        iapply threadWP_fupd; imod Hwp with Hψ; imodintro
        ihave Hix_wp := Hcore $$ %b.place %a_hi_list %vs_b %idx64
          %(fun p => iprop(⌜p.1 = a_hi_list[idx64.toNat]'hix⌝ ∗ binds.Ψ res_val))
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Int idx64.val, .Int (IntType.usizeTy T)),
             (.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hψ Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold usizeSliceIndexMutLFnSpec sliceIndexMutLFnSpec; dsimp only [List.reverse, List.reverseAux]
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            rw [slice_index_mut_itree_eq_pure a_hi_list idx64 hix, wpWith_pure]
            imodintro; isplitr; · ipureintro; rfl
            iexact Hψ
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
          iunfold usizeSliceIndexMutLFnSpec at Hpost; iunfold sliceIndexMutLFnSpec at Hpost
          icases Hpost with ⟨%hix', %v_i, %hrv, Hpool_u', Hown_el, #Hinb_el, Hwand, %hx_eq, Hψ⟩
          iapply threadWP_fupd
          let p_elem := sliceElemPlace b.place (sliceElemSz H_T hsized) idx64.toNat
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
          let b_ret : MutPlaceBind T GF Eff pc :=
            { innerTy := .typeVar 0, H_in := H_T, place := p_elem, loan := ℓ_ret }
          let retCur : CallBindCursor T GF Eff pc :=
            { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_el Hwand Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ]; · iexact Hψ
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
              isplitl [Hown_el]
              · have h_rel_el : hvalid.bridge.rel (.typeVar 0) H_T hres_T
                    (cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0)
                    (a_hi_list[idx64.toNat]'hix) := by
                  have h_eq_car :
                      cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.typeVar 0) .Mut) a_out0 =
                      cast (mem_carrier_typeVar hvalid.ctx hnt).symm (pair_l1.2[pair_l1.1.toNat]'hix_l1) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                  rw [h_eq_car]
                  have h_idx_get : a_hi_list[idx64.toNat]'hix = a_hi_list[pair_l1.1.toNat]'(hidx_eq ▸ hix) := by
                    simp only [hidx_eq]
                  rw [h_idx_get]; exact hrel_get pair_l1.1.toNat hix_l1 (hidx_eq ▸ hix)
                have hal_el : b_ret.place.aligned = true := by
                  dsimp only [b_ret, p_elem, sliceElemPlace, placeOffset]; exact hsp_b.2.1
                iapply (slice_ownCallRet_ref_inner_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv b_ret (.typeVar 0) H_T hb_tv hres_T hsigOut rfl rfl
                  v_i (a_hi_list[idx64.toNat]'hix) ⟨hrv, hal_el, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_el]; · rw [← hx_eq]; iexact Hown_el
                · rw [placeInboundsFor_sized_eq hsized]
                  isplitr
                  · ipureintro; exact sizedPlaceAddrBounds_sliceElemPlace H_T hsized haddr_b hsp_b.2.2.1 hix
                  · iexact Hinb_el
              isplitl [Hwand]
              · unfold BackTupleSpec; rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
                unfold MainBackClosureSpec
                iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
                have hmi : mainInSlotTysAt info (.free 0) = [.typeVar 0] := by
                  rw [hinfo_eq, hsig]; exact usizeSliceIndexMut_mainInSlotTys
                have hmo : mainOutSlotTysAt info (.free 0) = [.slice (.typeVar 0)] := by
                  rw [hinfo_eq, hsig]; exact usizeSliceIndexMut_mainOutSlotTys
                have h_ret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
                have h_in_dir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                  rw [hsigOut]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                  rw [hsigOut]; simp [SymTy.projMutSlotTysAt.eq_def]
                have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                  rw [hno_ni]; rfl
                let a_in_tv : hvalid.ctx.carrier (.typeVar 0) := cast (by rw [hmi]; rfl) a_in'
                irevert Hwire; rw [h_ret_mut, mem_unpackRightProd_singleton hvalid.ctx hmi a_in']; iintro Hwire
                icases (ownMainSlotTuple_direct_singleton_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ h_in_dir1 h_in_proj0 h_in_nest0 b_ret (.typeVar 0) a_in_tv) $$
                  Hwire with Hmut_ret
                icases (ownMutBindPlace_elim_typeVar hvalid.env hvalid.ctx hvalid.bridge γt b_ret 0
                  hsized hres_T rfl a_in_tv) $$ Hmut_ret with ⟨%v_in', %a'_hi, %⟨_, hrel_a'⟩, _, Hown_ret, _⟩
                icases Hwand $$ %a'_hi %v_in' Hown_ret with ⟨%vs', Hsl_upd⟩
                let a'_l1 : hvalid.ctx.tyCarriers ⟨0, hnt⟩ := cast (mem_carrier_typeVar hvalid.ctx hnt) a_in_tv
                let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                  cast (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
                    mem_carrier_typeVar hvalid.ctx hnt]) (pair_l1.2.set pair_l1.1.toNat a'_l1)
                have h_f2_ty :
                    BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap =
                    (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                      _root_.ITree.ITree (termE ⊕ₑ Eff)
                        (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                  dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                have hcl_eq := slice_cast_closure1_app (Eff := Eff)
                  (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (B_in := hvalid.ctx.tyCarriers ⟨0, hnt⟩)
                  (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
                  (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap)
                  h_bk_eq h_f2_ty
                  (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt])
                  (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt])
                  bk_fn a_in'
                have h_arg_cast : cast (by rw [hmi]; simp [rightProdType, mem_carrier_typeVar hvalid.ctx hnt] :
                    (hvalid.ctx.tyCarriers ⟨0, hnt⟩ = rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))).symm a_in' =
                    a'_l1 := by
                  apply eq_of_heq; dsimp only [a'_l1, a_in_tv]
                  exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = pure a_out := by
                  dsimp only [bk_raw]; rw [hcl_eq, h_arg_cast]; dsimp only [bk_fn]
                  exact slice_cast_itree_pure _ (by rw [hmo]; simp [rightProdType, hvalid.ctx.carrier_slice,
                    mem_carrier_typeVar hvalid.ctx hnt]) _ a_out (cast_heq _ _).symm
                irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                imod Hwp_back with Hψ_back; imodintro
                iexists a_out
                isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψ_back]
                · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  let a_out_sl : hvalid.ctx.carrier (.slice (.typeVar 0)) :=
                    cast (by rw [hvalid.ctx.carrier_slice, mem_carrier_typeVar hvalid.ctx hnt])
                      (pair_l1.2.set pair_l1.1.toNat a'_l1)
                  have h_aout_eq : a_out = cast (by rw [hmo]; simp [rightProdType]) a_out_sl := by
                    apply eq_of_heq; dsimp only [a_out, a_out_sl]
                    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                  rw [h_aout_eq, mem_unpackRightProd_singleton_cast hvalid.ctx hmo a_out_sl]
                  have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]; simp
                  have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                  have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                    rw [hno_ni]; rfl
                  have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                    rw [hno_ni]; rfl
                  iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                    γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                    b (.slice (.typeVar 0)) a_out_sl
                    (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                    (fun r => binds.shrBinds r ++ retCur.shrBinds r)
                    ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                  have hrel_upd : hvalid.bridge.rel (.slice (.typeVar 0)) (sliceHiTyRel H_T hsized) hres_sl
                      a_out_sl (a_hi_list.set idx64.toNat a'_hi) := by
                    rw [hvalid.bridge.rel_slice (.typeVar 0) H_T hsized hres_T hres_sl]
                    have h_cast_list :
                        cast (hvalid.ctx.carrier_slice (.typeVar 0)) a_out_sl =
                        cast (congrArg List (mem_carrier_typeVar hvalid.ctx hnt).symm)
                          (pair_l1.2.set pair_l1.1.toNat a'_l1) := by
                      apply eq_of_heq; dsimp only [a_out_sl]
                      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                    rw [h_cast_list, ← hidx_eq]
                    have h_map_set : ∀ {A B : Type} (h : A = B) (l : List A) (i : Nat) (x : A),
                        cast (congrArg List h) (l.set i x) = (cast (congrArg List h) l).set i (cast h x) := by
                      intro A B h l i x; subst h; rfl
                    rw [h_map_set (mem_carrier_typeVar hvalid.ctx hnt).symm pair_l1.2 idx64.toNat a'_l1]
                    have h_a'_eq : cast (mem_carrier_typeVar hvalid.ctx hnt).symm a'_l1 = a_in_tv := by
                      apply eq_of_heq; dsimp only [a'_l1]; exact (cast_heq _ _).trans (cast_heq _ _)
                    rw [h_a'_eq]; exact forall2_rel_set hrel_f2 idx64.toNat hrel_a'
                  iapply (ownMutBindPlace_restore_slice_typeVar0 hvalid.bridge γt b hsized hres_T
                    hb_nb her_b a_out_sl (a_hi_list.set idx64.toNat a'_hi) (.slice vs') hal_b hrel_upd)
                  isplitr; · iexact Haddr_b
                  isplitl [Hsl_upd]; · iexact Hsl_upd
                  iexact Hinb_b
                · iexact Hψ_back
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · iexact Hpool'
      · have hix_l1 : ¬ (pair_l1.1.toNat < pair_l1.2.length) := by rw [← hidx_eq, hlen_l1]; exact hix
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (usizeSliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold usizeSliceIndexMutPolyITreeModel slice_index_mut_itree
          dsimp only; rw [dite_eq_right hix_l1, cast_cast]
          have h_ty_it :
              (hvalid.ctx.tyCarriers ⟨0, hnt⟩ ×
                (hvalid.ctx.tyCarriers ⟨0, hnt⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)))) =
              (if info.sig.hasNonStaticMutSignature then
                hvalid.ctx.carrier info.sig.output ×
                BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
              else hvalid.ctx.carrier info.sig.output) := by
            rw [hmut_true]; simp only [↓reduceIte]; rw [h_bk_eq, ← h_out_eq]
          exact slice_cast_itree_abort _ h_ty_it
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        iapply threadWP_fupd; imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree (Eff := Eff) a_hi_list idx64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [slice_index_mut_itree_eq_abort a_hi_list idx64 (Nat.le_of_not_lt hix), wpWith_term_eq]
          iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        irevert Hargs; rw [h_arg_eq_m]; iintro Hargs
        ihave Hix_wp := Hcore $$ %b.place %a_hi_list %vs_b %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hix_wp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([ap0, ap1])
          %([(.Int idx64.val, .Int (IntType.usizeTy T)),
             (.Ptr b.place.ptr, .Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee))])
          %callee_ret_ty [] [Hown_b' Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · unfold usizeSliceIndexMutLFnSpec sliceIndexMutLFnSpec; dsimp only [List.reverse, List.reverseAux]
            isplitr; · ipureintro; exact ⟨rfl, haddr_b, hvlen ▸ hsp_b.1, hsp_b.2.1⟩
            isplitl [Hpool_u]; · iexact Hpool_u
            isplitl [Hown_b']; · iexact Hown_b'
            isplitr; · iexact Hinb_sz
            iexact Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          irevert Hpost; dsimp only [usizeSliceIndexMutLFnSpec, sliceIndexMutLFnSpec]
          iintro ⟨%_, %_, %_, _, _, _, _, %hf⟩; exact False.elim hf

/-- Package `<usize as SliceIndex<[T0]>>::index_mut(usize, &'r0 mut [T0]) -> &'r0 mut T0` (`FD[5]`, `[P1-B151-3]`). -/
noncomputable def mkUsizeSliceIndexMutExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hsig : info.sig = usizeSliceIndexMutSig) (hinfo_eq : info = inferSigSlots info.sig)
    (hnt : 0 < fd.generics.numTypes)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid)
          (fnName : FnName) (mfn : MiniRust.Function)
          (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
          (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) (idx : Usize64)
          (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn ∧
            hvalid.env.resolve? (.typeVar 0) = some H_T⌝ -∗
          lfn_wp pc TermPost mfn (usizeSliceIndexMutLFnSpec MSpecs TermPost H_T hsized p_slice xs vs idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (_hadt : hvalid.ctx.adtMap = adtMap)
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
  fModel    := usizeSliceIndexMutPolyITreeModel fd adtMap aliasFuel hnt info hinf hsig hinfo_eq
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    obtain ⟨H_T, hsized, a0, a1, hres_T, hargs_fn⟩ := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (usizeSliceIndexMut_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf hsig hinfo_eq hnt hadt
      hres_T hsized (placeInboundsFor_slice_to_slicePlaceInboundsFor H_T hsized)
      binds mfn ⟨a0, a1, hargs_fn⟩ fnEnv.opaqueSpec)
    iintro %p_slice %xs %vs %idx %Ψ
    ihave Hc := hCore $$ [Hsglob Hspecs]
    · isplitr; · iexact Hsglob
      iexact Hspecs
    iapply Hc $$ %hvalid %hinst %fnName %mfn %H_T %hsized %p_slice %xs %vs %idx %Ψ []
    ipureintro; exact ⟨hkey, hfn, hres_T⟩

end UsizeSliceIndexSection

/-! ## Section 2: `[P1-B151-2]` `CrateOptionCarrier` Wrapper for `Vec::pop` (`mkVecPopCrateOptionExternFunCharon`) -/

/-- Carrier-adapted `Vec::pop` `ITree` model (`OCar` = `CrateOptionCarrier α` or `Option α`). -/
def vec_pop_carrier_itree {Eff : _root_.ITree.Effect.{0}} {α OCar : Type}
    (ofOption : Option α → OCar) (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (OCar × List α) :=
  vec_pop_itree (Eff := Eff) xs >>= fun p => Pure.pure (ofOption p.1, p.2)

@[simp] theorem vec_pop_carrier_itree_nil {Eff : _root_.ITree.Effect.{0}} {α OCar : Type}
    (ofOption : Option α → OCar) :
    vec_pop_carrier_itree (Eff := Eff) ofOption ([] : List α) = Pure.pure (ofOption none, []) := by
  unfold vec_pop_carrier_itree vec_pop_itree; dsimp only [List.reverse, List.reverseAux]; rw [LawfulMonad.pure_bind]

@[simp] theorem vec_pop_carrier_itree_snoc {Eff : _root_.ITree.Effect.{0}} {α OCar : Type}
    (ofOption : Option α → OCar) (init : List α) (last : α) :
    vec_pop_carrier_itree (Eff := Eff) ofOption (init ++ [last]) =
      Pure.pure (ofOption (some last), init) := by
  unfold vec_pop_carrier_itree; rw [vec_pop_itree_snoc, LawfulMonad.pure_bind]

section VecPopCrateOptionSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem wpWith_vec_pop_carrier {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α OCar : Type}
    (ofOption : Option α → OCar) (xs : List α) (Φ : (OCar × List α) → IProp GF) :
    wpWith MSpecs M TermPost (vec_pop_itree (Eff := Eff) xs) (fun p => Φ (ofOption p.1, p.2)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_pop_carrier_itree ofOption xs) Φ := by
  unfold vec_pop_carrier_itree; rw [wpWith_bind_eq]
  refine wpWith_mono (fun p => ?_); rw [wpWith_pure]; iintro H; imodintro; iexact H

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_ownHiPlace_congr_H {H₁ H₂ : HiTyRel T GF Eff pc} (h : H₁ = H₂)
    (γt : LLBCThreadId) (p : MrPlace) (a : H₁.HiTy) (v : LLBCVal) :
    H₁.ownHiPlace γt p a v = H₂.ownHiPlace γt p (cast (congrArg HiTyRel.HiTy h) a) v := by
  subst h; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vac_extract_vec_ptr_meta_nz_args1
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (argLoc : LocalName)
    (arg_ptr : ThinPointer (BasicProvenance Unit)) (p_v : MrPlace) :
    live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_v.ptr, .Ptr (.Ref rk pi))] ⊢@{IProp GF}
      ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [argLoc] [arg_ptr]
        [(.Ptr p_v.ptr, .Ptr (.Ref rk pi))] := by
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg, Hnil⟩; iunfold live_frame_arg_pts at Harg
  icases Harg with ⟨%id, %sz, %al, %cty, %hp, Htok, Hpts⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p_v.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts with ⟨Hpts', #Hv⟩
  have h_mn : val_valid T pc.env (.Ptr p_v.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF}
      ⌜p_v.ptr.metadata = none ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only; rw [hmk]
    rcases p_v.ptr.metadata with _ | _
    · dsimp only; iintro ⟨_, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩; ipureintro; exact ⟨rfl, hnz⟩
    · dsimp only; iintro ⟨_, %hnone, _⟩; exact False.elim hnone
  icases h_mn $$ Hv with %hm
  isplitr; · ipureintro; exact hm
  isplitl [Htok Hpts']
  · iunfold live_frame_arg_pts; iexists id, sz, al, cty; isplitr; { ipureintro; exact hp }; iframe Htok Hpts'
  · iexact Hnil

/-- Resolution witness for `mkVecPopCrateOptionExternFunCharon` (`[P1-B151-2]`). -/
structure VecPopCrateOptInstResolved
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy optTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (tyC ⟨0, hnt⟩) → OptCar tyC cV d)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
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
  vecSem   : SemTyInterp T GF pc
  br       : VecSemBridge pc vecSem
  hZst     : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec   : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl    : Align
  hlay_vec : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl)
  hbr_vec  : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
    (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)
  her_vec  : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec
  hbr_opt  : ∀ (o_l1 : Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) (res : Option H_T.HiTy),
    (match o_l1, res with
     | none, none => True
     | some a, some b =>
       hvalid.bridge.rel (.typeVar 0) H_T hres_T
         (cast (mem_carrier_typeVar hvalid.ctx hnt).symm a) b
     | _, _ => False) →
    hvalid.bridge.rel optTy H_opt hres_opt
      (cast (show OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts =
          hvalid.ctx.carrier optTy from by
        unfold PolyTyCtx.carrier; rw [hadt]; exact (hopt_car _ _ _).symm)
        (ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts o_l1))
      (optSpec.toOpt res)
  argLoc   : LocalName
  hargs_fn : mfn.args = [argLoc]

private theorem vac_forall2_rev_inv {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact forall2_rel_append ih (.cons hxy .nil)

private theorem vac_cast_list_eq_map {α β : Type} (h : α = β) (l : List β) :
    cast (congrArg List h.symm) l = l.map (cast h.symm) := by
  subst h
  have hci : (fun x : α => cast (Eq.symm (rfl : α = α)) x) = id := funext (fun _ => rfl)
  change cast (congrArg List (Eq.symm (rfl : α = α))) l = l.map (fun x => cast (Eq.symm (rfl : α = α)) x)
  rw [hci, List.map_id, cast_eq]

private theorem vac_vec_pop_rel_pair {A A' B : Type} (hcar : A = A') (R : A' → B → Prop)
    (xs_l1 : List A) (xs_hi : List B)
    (hrel_f2 : List.Forall₂ R (cast (congrArg List hcar) xs_l1) xs_hi) :
    ∃ (p_hi : Option B × List B),
      vec_pop_itree (Eff := Eff) xs_hi = Pure.pure p_hi ∧
      (match (match xs_l1.reverse with | [] => none | last :: _ => some last), p_hi.1 with
       | none, none => True
       | some a, some b => R (cast hcar a) b
       | _, _ => False) ∧
      List.Forall₂ R
        (cast (congrArg List hcar) (match xs_l1.reverse with | [] => [] | _ :: revInit => revInit.reverse))
        p_hi.2 := by
  have hrev := vac_forall2_rev_inv hrel_f2
  rw [vac_cast_list_eq_map hcar.symm xs_l1, ← List.map_reverse] at hrev
  unfold vec_pop_itree
  cases hrl : xs_l1.reverse with
  | nil =>
    rw [hrl, List.map_nil] at hrev
    cases hrh : xs_hi.reverse with
    | nil =>
      refine ⟨(none, []), rfl, trivial, ?_⟩
      rw [vac_cast_list_eq_map hcar.symm []]; exact .nil
    | cons _ _ => rw [hrh] at hrev; cases hrev
  | cons last_l1 revInit_l1 =>
    rw [hrl, List.map_cons] at hrev
    cases hrh : xs_hi.reverse with
    | nil => rw [hrh] at hrev; cases hrev
    | cons last_hi revInit_hi =>
      rw [hrh] at hrev
      cases hrev with
      | cons hlast hrest =>
        refine ⟨(some last_hi, revInit_hi.reverse), rfl, by simpa using hlast, ?_⟩
        rw [vac_cast_list_eq_map hcar.symm revInit_l1.reverse, List.map_reverse]
        simpa using vac_forall2_rev_inv hrest

/-- Lift `vecPopSpec` (`VecPopIndexDropWPCore`) to `oneMutBorrowStateLFnSpec` over any `OptCar` (`CrateOptionCarrier`). -/
theorem oneMutBorrowState_lfn_wp_of_vecPopSpec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (vecTy optTy : SymTy) (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (tyC ⟨0, hnt⟩) → OptCar tyC cV d)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (mfn : MiniRust.Function)
    (rw : VecPopCrateOptInstResolved vecTy optTy hnt OptCar ofOption hvec_car hopt_car hvalid hadt mfn)
    (p_st : MrPlace)
    (xs_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩))
    (xs_hi_raw : rw.H_vec.HiTy) (v_st : LLBCVal)
    (hrel : hvalid.bridge.rel vecTy rw.H_vec rw.hres_vec
      (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hvec_car _ _ _).symm) xs_l1) xs_hi_raw)
    (Ψ : (OptCar hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts ×
          List (hvalid.ctx.tyCarriers ⟨0, hnt⟩)) → IProp GF) :
    (∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (Ψ_hi : Option rw.H_T.HiTy × List rw.H_T.HiTy → IProp GF),
      lfn_wp pc TermPost mfn (vecPopSpec rw.H_T rw.H_opt rw.optSpec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
        (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
        MSpecs TermPost p_v xs Ψ_hi)) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (oneMutBorrowStateLFnSpec rw.H_vec rw.H_opt MSpecs TermPost p_st xs_hi_raw v_st
          (vec_pop_carrier_itree (ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) xs_l1)
          (fun xs'_l1 xs'_hi => hvalid.bridge.rel vecTy rw.H_vec rw.hres_vec
            (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hvec_car _ _ _).symm) xs'_l1) xs'_hi)
          (fun o_l1 o_hi => hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
            (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hopt_car _ _ _).symm) o_l1) o_hi)
          Ψ) := by
  have hmk_vec : rw.H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hpt : rw.H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) rw.vecAl := by
      rw [rw.hH_vec]; exact (Option.some.inj (rw.hlay_vec.symm.trans rw.vecSem.tyWf.layout_eq)).symm
    rw [hpt]; rfl
  have hHi_vec : rw.H_vec.HiTy = List rw.H_T.HiTy := by rw [rw.hH_vec]; rfl
  have hcar_tv : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt⟩ :=
    mem_carrier_typeVar hvalid.ctx hnt
  have hcar_vec_ctx : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) = hvalid.ctx.carrier vecTy := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact (hvec_car _ _ _).symm
  let xs_hi : List rw.H_T.HiTy := cast hHi_vec xs_hi_raw
  have hrel_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T)
      (cast (congrArg List hcar_tv.symm) xs_l1) xs_hi := by
    have hc := (rw.hbr_vec (cast hcar_vec_ctx xs_l1) xs_hi_raw).mp hrel
    have hcast_l :
        cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt] using
            hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
          (cast hcar_vec_ctx xs_l1) =
        cast (congrArg List hcar_tv.symm) xs_l1 := by
      apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    rw [hcast_l] at hc; exact hc
  let o_res : Option (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
    match xs_l1.reverse with | [] => none | last :: _ => some last
  let xs'_res : List (hvalid.ctx.tyCarriers ⟨0, hnt⟩) :=
    match xs_l1.reverse with | [] => [] | _ :: revInit => revInit.reverse
  let ofOpt := ofOption hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
  have hit_l1 : vec_pop_carrier_itree (Eff := Eff) ofOpt xs_l1 = Pure.pure (ofOpt o_res, xs'_res) := by
    dsimp only [vec_pop_carrier_itree, vec_pop_itree, o_res, xs'_res]
    cases xs_l1.reverse <;> rw [LawfulMonad.pure_bind]
  obtain ⟨p_hi, hit_hi, hm_o0, hm_xs0⟩ :=
    vac_vec_pop_rel_pair (Eff := Eff) hcar_tv.symm (hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T)
      xs_l1 xs_hi hrel_f2
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold oneMutBorrowStateLFnSpec at Hpre
  icases Hpre with ⟨%⟨hargs_eq, hal_st⟩, Hown_st, #Hinb_st, Hpool_u, Hwp⟩
  subst hargs_eq
  have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
  rcases arg_ptrs with _ | ⟨arg_ptr, _ | _⟩ <;> simp at hlen_ap
  irevert Hargs; rw [rw.hargs_fn]; iintro Hargs
  icases (vac_extract_vec_ptr_meta_nz_args1 .Mutable rw.H_vec.semInterp.resolvedTy.pointee hmk_vec
      callee_fr rw.argLoc arg_ptr p_st) $$ Hargs with ⟨%⟨hmeta_st, hnz_st⟩, Hargs⟩
  irevert Hargs; rw [← rw.hargs_fn]; iintro Hargs
  irevert Hwp; rw [hit_l1, wpWith_pure]; iintro Hwp
  iapply threadWP_fupd; imod Hwp with Hψ; imodintro
  let Ψ_hi : Option rw.H_T.HiTy × List rw.H_T.HiTy → IProp GF := fun pair_hi =>
    iprop(⌜pair_hi = p_hi⌝ ∗ Ψ (ofOpt o_res, xs'_res))
  have Hwp_hi_ent : Ψ (ofOpt o_res, xs'_res) ⊢@{IProp GF}
      wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) xs_hi) Ψ_hi := by
    rw [hit_hi, wpWith_pure]; iintro H; imodintro; isplitr; { ipureintro; rfl }; iexact H
  ihave Hwp_hi := Hwp_hi_ent $$ Hψ
  have Hown_conv : rw.H_vec.ownHiPlace γt p_st xs_hi_raw v_st ⊢@{IProp GF}
      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_st xs_hi v_st := by
    rw [vac_ownHiPlace_congr_H rw.hH_vec]; exact .rfl
  have Hinb_conv : PlaceInboundsFor rw.H_vec p_st ⊢@{IProp GF}
      live_place_inbounds T p_st ((Target.ptrSize T).mulNat 3) := by
    rw [rw.hH_vec]
    exact placeInboundsFor_vecHiTyRelWithSem_live rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst rw.vecAl rw.hlay_vec p_st
  icases Hown_conv $$ Hown_st with Hown_vec
  icases Hinb_conv $$ Hinb_st with #Hinb_vec
  ihave Hpop := Hcore $$ %p_st %xs_hi %Ψ_hi
  iapply Hpop $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %([arg_ptr])
    %([(.Ptr p_st.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee))])
    %callee_ret_ty [] [Hown_vec Hpool_u Hwp_hi Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · iunfold vecPopSpec; iexists v_st
      isplitr; · ipureintro; exact ⟨rfl, hmeta_st, hal_st, hnz_st⟩
      iframe Hown_vec Hinb_vec Hpool_u Hwp_hi
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold vecPopSpec at Hpost
    icases Hpost with ⟨%res_hi, %xs_hi', %v_vec', Hopt_ret, Hown_vec', #_Hinb_vec', Hpool_u', %hp_eq, Hψ⟩
    have hres_eq : p_hi.1 = res_hi := (congrArg Prod.fst hp_eq).symm
    have hxs_eq : p_hi.2 = xs_hi' := (congrArg Prod.snd hp_eq).symm
    rw [hres_eq] at hm_o0; rw [hxs_eq] at hm_xs0
    let xs'_hi_raw : rw.H_vec.HiTy := cast hHi_vec.symm xs_hi'
    have Hown_back :
        (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt p_st xs_hi' v_vec' ⊢@{IProp GF}
          rw.H_vec.ownHiPlace γt p_st xs'_hi_raw v_vec' := by
      have hc_xs : cast (congrArg HiTyRel.HiTy rw.hH_vec) xs'_hi_raw = xs_hi' := by
        dsimp only [xs'_hi_raw]; rw [cast_cast]; exact eq_of_heq (cast_heq _ _)
      rw [vac_ownHiPlace_congr_H rw.hH_vec, hc_xs]
    icases Hown_back $$ Hown_vec' with Hown_st'
    have hrel_st' : hvalid.bridge.rel vecTy rw.H_vec rw.hres_vec
        (cast hcar_vec_ctx xs'_res) xs'_hi_raw := by
      refine (rw.hbr_vec (cast hcar_vec_ctx xs'_res) xs'_hi_raw).mpr ?_
      have hc1 :
          cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt] using
              hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
            (cast hcar_vec_ctx xs'_res) =
          cast (congrArg List hcar_tv.symm) xs'_res := by
        apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hc2 : cast (by rw [rw.hH_vec]; rfl) xs'_hi_raw = xs_hi' := by
        dsimp only [xs'_hi_raw]; rw [cast_cast]; exact eq_of_heq (cast_heq _ _)
      rw [hc1, hc2]; dsimp only [xs'_res]; cases hrl : xs_l1.reverse <;> simpa [hrl] using hm_xs0
    have hrel_out : hvalid.bridge.rel optTy rw.H_opt rw.hres_opt
        (cast (by unfold PolyTyCtx.carrier; rw [hadt]; exact (hopt_car _ _ _).symm) (ofOpt o_res))
        (rw.optSpec.toOpt res_hi) :=
      rw.hbr_opt o_res res_hi
        (by dsimp only [o_res]; cases hrl : xs_l1.reverse <;> cases res_hi <;> simp_all)
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hopt_ret Hown_st' Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · unfold oneMutBorrowStateLFnSpec
        iexists (ofOpt o_res), xs'_res, (rw.optSpec.toOpt res_hi), xs'_hi_raw, v_vec'
        isplitr; · ipureintro; exact ⟨hrel_out, hrel_st'⟩
        iframe Hopt_ret Hown_st' Hpool_u' Hψ
      · iexact Hpool'

/-- Carrier-parametric `Vec<T0, T1>::pop(&'r0 mut Vec<T0, T1>) -> Option<T0>` `ExternFunCharon` builder. -/
noncomputable def mkVecPopCarrierExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig vecTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false) (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (OptCar : (tyCarriers : Fin fd.generics.numTypes → Type) →
      (constVals : Fin fd.generics.numConsts → Int) →
      {layouts : Fin fd.generics.numTypes → RustLayout} →
      TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type)
    (ofOption : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      Option (tyC ⟨0, hnt⟩) → OptCar tyC cV d)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = OptCar tyC cV d)
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPopCrateOptInstResolved vecTy optTy hnt OptCar ofOption hvec_car hopt_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (Ψ : Option rw.H_T.HiTy × List rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (vecPopSpec rw.H_T rw.H_opt rw.optSpec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
              MSpecs TermPost p_v xs Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPopCrateOptInstResolved vecTy optTy hnt OptCar ofOption hvec_car hopt_car hvalid hadt mfn) :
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
  fModel    := oneMutBorrowStatePolyITreeModel info hinf vecTy optTy hsig hinfo_eq hnb_vec hnb_opt
    (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩)) OptCar hvec_car hopt_car
    (fun tyC cV _lay d xs => vec_pop_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (oneMutBorrowState_aeneasPolyFnSpec_of_core MSpecs TermPost hvalid info hinf
      vecTy optTy hsig hinfo_eq hnb_vec hnb_opt hadt
      (fun tyC _ {_lay} _ => List (tyC ⟨0, hnt⟩)) OptCar hvec_car hopt_car
      (fun tyC cV _lay d xs => vec_pop_carrier_itree (Eff := Eff) (ofOption tyC cV d) xs)
      rw.hres_vec rw.hres_opt rw.her_vec binds mfn fnEnv.opaqueSpec)
    iintro %p_st %xs_l1 %xs_hi %v_st %hrel %Ψ
    iapply (oneMutBorrowState_lfn_wp_of_vecPopSpec MSpecs TermPost hvalid hadt vecTy optTy hnt
      OptCar ofOption hvec_car hopt_car mfn rw p_st xs_l1 xs_hi v_st hrel Ψ)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Default `mkCrateAdtCarrierMap`-compatible (`CrateOptionCarrier` = `EnumCarrier [Unit, α]`,
    closing `hopt_car` by `rfl`, `[P1-B151-2]`) `Vec::pop` `ExternFunCharon` builder. -/
noncomputable def mkVecPopCrateOptionExternFunCharon
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy optTy : SymTy)
    (hsig : info.sig = oneMutBorrowSig vecTy optTy)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false) (hnb_opt : optTy.hasBorrows = false)
    (hnt : 0 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, hnt⟩))
    (hopt_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d optTy adtMap = CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecPopCrateOptInstResolved vecTy optTy hnt
            (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩))
            (fun _ _ {_lay} _ => optionToCrateOption) hvec_car hopt_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (Ψ : Option rw.H_T.HiTy × List rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (vecPopSpec rw.H_T rw.H_opt rw.optSpec rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
              MSpecs TermPost p_v xs Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecPopCrateOptInstResolved vecTy optTy hnt
          (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩))
          (fun _ _ {_lay} _ => optionToCrateOption) hvec_car hopt_car hvalid hadt mfn) :
    ExternFunCharon T GF Eff pc sglob tbl TermPost MSpecs krate fnEnv :=
  mkVecPopCarrierExternFunCharon sglob tbl TermPost MSpecs krate fnEnv funId fd hfind adtMap aliasFuel
    l1Env info hinf vecTy optTy hsig hinfo_eq hnb_vec hnb_opt hnt
    (fun tyC _ {_lay} _ => CrateOptionCarrier (tyC ⟨0, hnt⟩))
    (fun _ _ {_lay} _ => optionToCrateOption) hvec_car hopt_car hCore hResolved

end VecPopCrateOptionSection

/-! ## Section 3: `[P1-B151-1]` Generic `<Vec<T0, T2> as Index<T1>>::index{,_mut}` via `SliceIndex<T1, [T0]>` -/

/-- Layer-1 carrier for `.traitType (.clause cid) aid` under `dicts`. -/
def clauseAssocCarrier {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (cid : TraitClauseId) (aid : AssocTypeId := 0) : Type :=
  match TraitDictTupleAux.get? fd.generics.numTraitClauses dicts cid with
  | some d => d.assocTyOf aid
  | none => Unit

theorem evalHiCarrier_traitType_clause_adt {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap) (cid : TraitClauseId) (aid : AssocTypeId) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.traitType (.clause cid) aid) adtMap =
      clauseAssocCarrier tyCarriers constVals dicts cid aid := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
  dsimp only [resolveTraitDict?, clauseAssocCarrier]
  cases TraitDictTupleAux.get? fd.generics.numTraitClauses dicts cid <;> rfl

mutual
  private theorem vac_traitRef_hasMutBorrowIn_false_of_hasBorrows_false (R : List RegionVar) :
      ∀ tr : SymTraitRef, tr.hasBorrows = false → tr.hasMutBorrowIn R = false
    | .clause _, _ | .selfId, _ => by rw [SymTraitRef.hasMutBorrowIn.eq_def]
    | .parentClause b _, h | .itemClause b _ _, h => by
      rw [SymTraitRef.hasMutBorrowIn.eq_def]
      exact vac_traitRef_hasMutBorrowIn_false_of_hasBorrows_false R b
        (by simpa [SymTraitRef.hasBorrows] using h)
    | .traitImpl id rs ts cs trs, h => by
      simp only [SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
        List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      rw [SymTraitRef.hasMutBorrowIn.eq_def]; dsimp only
      rw [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false]
      refine ⟨fun ⟨t, ht⟩ _ => ?_, fun ⟨r, hr⟩ _ => ?_⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        simp [vac_hasMutBorrowIn_false_of_hasBorrows_false R t (h.1.2 ⟨t, ht⟩)]
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        simp [vac_traitRef_hasMutBorrowIn_false_of_hasBorrows_false R r (h.2 ⟨r, hr⟩)]
    | .builtinOrAuto tid assocTys, h => by
      simp only [SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      rw [SymTraitRef.hasMutBorrowIn.eq_def]; dsimp only
      rw [List.any_eq_false]; rintro ⟨⟨aid, t⟩, ht⟩ _
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      simp [vac_hasMutBorrowIn_false_of_hasBorrows_false R t (h ⟨(aid, t), ht⟩)]
  termination_by tr => sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTraitRef.traitImpl.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec] at *
    all_goals omega

  private theorem vac_hasMutBorrowIn_false_of_hasBorrows_false (R : List RegionVar) :
      ∀ τ : SymTy, τ.hasBorrows = false → τ.hasMutBorrowIn R = false
    | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _ => by
      rw [SymTy.hasMutBorrowIn.eq_def]
    | .traitType tr _, h => by
      rw [SymTy.hasMutBorrowIn.eq_def]
      exact vac_traitRef_hasMutBorrowIn_false_of_hasBorrows_false R tr
        (by simpa [SymTy.hasBorrows] using h)
    | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
    | .box inner, h | .pattern inner _, h | .array inner _, h | .slice inner, h => by
      rw [SymTy.hasMutBorrowIn.eq_def]
      exact vac_hasMutBorrowIn_false_of_hasBorrows_false R inner (by simpa [SymTy.hasBorrows] using h)
    | .tuple elems, h => by
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      rw [SymTy.hasMutBorrowIn.eq_def]; dsimp only
      rw [List.any_eq_false]; rintro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      simp [vac_hasMutBorrowIn_false_of_hasBorrows_false R e (h ⟨e, he⟩)]
    | .adt id rs ts cs trs, h => by
      simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
        List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      rw [SymTy.hasMutBorrowIn.eq_def]; dsimp only
      rw [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false]
      refine ⟨fun ⟨e, he⟩ _ => ?_, fun ⟨r, hr⟩ _ => ?_⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        simp [vac_hasMutBorrowIn_false_of_hasBorrows_false R e (h.1.2 ⟨e, he⟩)]
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        simp [vac_traitRef_hasMutBorrowIn_false_of_hasBorrows_false R r (h.2 ⟨r, hr⟩)]
  termination_by τ => sizeOf τ
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [SymTy.tuple.sizeOf_spec, SymTy.adt.sizeOf_spec] at *
    all_goals omega
end

/-- Symbolic signature for `<Vec<T0, T2> as Index<T1>>::index<'r0>(&'r0 Vec<T0, T2>, T1) -> &'r0 <T1 as SliceIndex<[T0]>>::Output`. -/
def vecIndexViaSliceIndexShrSig (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) vecTy .Shared, .typeVar 1]
  output   := .ref (.free 0) (.traitType (.clause cid) aid) .Shared
  outlives := []

theorem vecIndexViaSliceIndexShrSig_hasNonStaticMut
    (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) (hnb_vec : vecTy.hasBorrows = false) :
    (vecIndexViaSliceIndexShrSig vecTy cid aid).hasNonStaticMutSignature = false := by
  unfold SymFunSig.hasNonStaticMutSignature
  simp only [vecIndexViaSliceIndexShrSig, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def, SymTy.hasMutBorrowIn.eq_def, SymTy.hasMutBorrowIn.eq_def]; dsimp only
  rw [vac_hasMutBorrowIn_false_of_hasBorrows_false _ vecTy hnb_vec,
      SymTy.hasMutBorrowIn.eq_def]; dsimp only
  rw [SymTraitRef.hasMutBorrowIn.eq_def]
  simp [SymFunSig.activeRegions]

/-- Symbolic signature for `<Vec<T0, T2> as IndexMut<T1>>::index_mut<'r0>(&'r0 mut Vec<T0, T2>, T1) -> &'r0 mut <T1 as SliceIndex<[T0]>>::Output`. -/
def vecIndexViaSliceIndexMutSig (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) vecTy .Mut, .typeVar 1]
  output   := .ref (.free 0) (.traitType (.clause cid) aid) .Mut
  outlives := []

theorem vecIndexViaSliceIndexMutSig_activeRegions (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) :
    (vecIndexViaSliceIndexMutSig vecTy cid aid).activeRegions = [.free 0] := rfl

theorem vecIndexViaSliceIndexMutSig_hasNonStaticMut (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) :
    (vecIndexViaSliceIndexMutSig vecTy cid aid).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature; rw [vecIndexViaSliceIndexMutSig_activeRegions]
  simp only [List.isEmpty_cons, Bool.not_false, List.any_cons, Bool.true_and, vecIndexViaSliceIndexMutSig]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

private theorem vac_collectNestedOuterRegions_nil (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ .Mut, h => by simp [SymTy.hasBorrows] at h
  | .ref _ inner .Shared, h | .box inner, h | .pattern inner _, h => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact vac_collectNestedOuterRegions_nil ρ inner (by simp [SymTy.hasBorrows] at h; try exact h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymTy.collectNestedOuterRegions.eq_def]
    have hem : (elems.attach.flatMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact vac_collectNestedOuterRegions_nil ρ e (h ⟨e, he⟩)
    simp [hem]
termination_by τ => sizeOf τ

theorem vecIndexViaSliceIndexMutSig_nestedInnerRegions
    (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) (hnb_vec : vecTy.hasBorrows = false) :
    (vecIndexViaSliceIndexMutSig vecTy cid aid).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [vecIndexViaSliceIndexMutSig_activeRegions]
  simp only [List.filter_cons, List.filter_nil, vecIndexViaSliceIndexMutSig]
  have hv := vac_collectNestedOuterRegions_nil (.free 0) vecTy hnb_vec
  have h0 : (SymTy.ref (.free 0) vecTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]; simp [hv, hnb_vec]
  have h1 : (SymTy.typeVar 1).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have ha : (SymTy.traitType (.clause cid) aid).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have hout : (SymTy.ref (.free 0) (.traitType (.clause cid) aid) .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [ha, show (SymTy.traitType (.clause cid) aid).hasBorrows = false by
      rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTraitRef.hasBorrows.eq_def]]
  simp [h0, h1, hout]

theorem vecIndexViaSliceIndexMutSig_outlivesDagOrder (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) :
    (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)).outlivesDagOrder = [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]; rw [vecIndexViaSliceIndexMutSig_activeRegions]
  rw [show outlivesChildrenFor (vecIndexViaSliceIndexMutSig vecTy cid aid) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor vecIndexViaSliceIndexMutSig; rfl]
  rfl

theorem vecIndexViaSliceIndexMutSig_mainInSlotTys
    (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) (hnb_vec : vecTy.hasBorrows = false) :
    mainInSlotTysAt (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)) (.free 0) =
      [.traitType (.clause cid) aid] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)).sig = vecIndexViaSliceIndexMutSig vecTy cid aid from rfl,
      vecIndexViaSliceIndexMutSig_nestedInnerRegions vecTy cid aid hnb_vec]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, vecIndexViaSliceIndexMutSig]
  rw [SymTy.directMutSlotTysAt.eq_def]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [SymTy.eraseSlotTy.eq_def]; dsimp only
  rw [SymTraitRef.eraseSlotRegions.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

theorem vecIndexViaSliceIndexMutSig_mainOutSlotTys
    (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId) (hnb_vec : vecTy.hasBorrows = false) :
    mainOutSlotTysAt (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)) (.free 0) =
      [vecTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)).sig = vecIndexViaSliceIndexMutSig vecTy cid aid from rfl,
      vecIndexViaSliceIndexMutSig_nestedInnerRegions vecTy cid aid hnb_vec]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, vecIndexViaSliceIndexMutSig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]
  simp only [beq_self_eq_true, ↓reduceIte, List.append_nil]
  rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]
  simp

section VecIndexViaSliceIndexSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for `<Vec<T0, T2> as Index<T1>>::index(&'r0 Vec<T0, T2>, T1) -> &'r0 Assoc`
    dispatching through `CoreSliceIndexMethods` in clause `cid` with `R4-P1-3` non-ZST guard (`0 < elemSize`). -/
noncomputable def vecIndexViaSliceIndexShrPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexShrSig vecTy cid aid)
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt1 : 1 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  let hnt0 : 0 < fd.generics.numTypes := Nat.lt_trans Nat.zero_lt_one hnt1
  fun tyCarriers constVals layouts dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt0⟩) × tyCarriers ⟨1, hnt1⟩ :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [vecIndexViaSliceIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hvec_car tyCarriers constVals dicts,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt1]) a_args
    let Out := clauseAssocCarrier tyCarriers constVals dicts cid aid
    let m := TraitDictTuple.extractClauseMethods
      (CoreSliceIndexMethods Eff (tyCarriers ⟨1, hnt1⟩) (tyCarriers ⟨0, hnt0⟩) Out)
      coreSliceIndexFallback cid dicts
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff) Out :=
      if 0 < (layouts ⟨0, hnt0⟩).size then m.indexItree pair.2 pair.1
      else TermE.term .Abort
    cast (by
      dsimp only [ReturnAndBackTuple]; rw [hinf]; dsimp only
      rw [hsig, vecIndexViaSliceIndexShrSig_hasNonStaticMut vecTy cid aid hnb_vec]
      simp only [Bool.false_eq_true, ↓reduceIte, vecIndexViaSliceIndexShrSig]
      rw [mem_evalHiCarrier_ref_adt, evalHiCarrier_traitType_clause_adt]) it

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF] in
/-- Polymorphic Layer-1 `ITree` model for `<Vec<T0, T2> as IndexMut<T1>>::index_mut(&'r0 mut Vec<T0, T2>, T1) -> &'r0 mut Assoc`
    dispatching through `CoreSliceIndexMethods` in clause `cid` with `R4-P1-3` non-ZST guard (`0 < elemSize`). -/
noncomputable def vecIndexViaSliceIndexMutPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexMutSig vecTy cid aid)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false)
    (hnt1 : 1 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  let hnt0 : 0 < fd.generics.numTypes := Nat.lt_trans Nat.zero_lt_one hnt1
  fun tyCarriers constVals layouts dicts a_args =>
    let pair : List (tyCarriers ⟨0, hnt0⟩) × tyCarriers ⟨1, hnt1⟩ :=
      cast (by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [vecIndexViaSliceIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hvec_car tyCarriers constVals dicts,
          mem_evalHiCarrier_typeVar_adt tyCarriers constVals dicts adtMap hnt1]) a_args
    let Out := clauseAssocCarrier tyCarriers constVals dicts cid aid
    let m := TraitDictTuple.extractClauseMethods
      (CoreSliceIndexMethods Eff (tyCarriers ⟨1, hnt1⟩) (tyCarriers ⟨0, hnt0⟩) Out)
      coreSliceIndexFallback cid dicts
    let it : _root_.ITree.ITree (termE ⊕ₑ Eff)
        (Out × (Out → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (tyCarriers ⟨0, hnt0⟩)))) :=
      if 0 < (layouts ⟨0, hnt0⟩).size then m.indexMutItree pair.2 pair.1
      else TermE.term .Abort
    let hcar_er : evalHiCarrier krate fd tyCarriers constVals dicts vecTy.eraseSlotTy adtMap =
        List (tyCarriers ⟨0, hnt0⟩) :=
      (sio_evalHiCarrier_eq_of_eraseSlotTy_eq tyCarriers constVals dicts adtMap
        (sio_symTy_eraseSlotTy_idem vecTy)).trans (hvec_car tyCarriers constVals dicts)
    cast (by
      simp only [ReturnAndBackTuple, hinf]; rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (vecIndexViaSliceIndexMutSig vecTy cid aid).hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts (vecIndexViaSliceIndexMutSig vecTy cid aid).output adtMap ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts
              (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)) adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts (vecIndexViaSliceIndexMutSig vecTy cid aid).output adtMap)
      rw [vecIndexViaSliceIndexMutSig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [vecIndexViaSliceIndexMutSig_outlivesDagOrder]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (vecIndexViaSliceIndexMutSig vecTy cid aid)).sig.nestedInnerRegions = [] from
        vecIndexViaSliceIndexMutSig_nestedInnerRegions vecTy cid aid hnb_vec]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [vecIndexViaSliceIndexMutSig_mainInSlotTys vecTy cid aid hnb_vec,
          vecIndexViaSliceIndexMutSig_mainOutSlotTys vecTy cid aid hnb_vec]
      simp [Out, vecIndexViaSliceIndexMutSig, rightProdType, mem_evalHiCarrier_ref_adt,
        evalHiCarrier_traitType_clause_adt, hcar_er]) it

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vac_extract_vec_ptr_meta_nz_args2_fst
    (rk : Mutability) (pi : PointeeInfo) (hmk : pi.layout.metaKind = .None)
    (callee_fr : StackFrame (BasicMem T)) (a0 a1 : LocalName)
    (ap0 ap1 : ThinPointer (BasicProvenance Unit)) (p0 : MrPlace)
    (v1 : MrValue × _root_.MiniRust.Ty) :
    live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), v1] ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ ∗
      live_frame_args_pts T pc.env callee_fr [a0, a1] [ap0, ap1]
        [(.Ptr p0.ptr, .Ptr (.Ref rk pi)), v1] := by
  unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Harg0, Hrest⟩; iunfold live_frame_arg_pts at Harg0
  icases Harg0 with ⟨%id0, %sz0, %al0, %cty0, %hp0, Htok0, Hpts0⟩
  icases live_place_pts_extract_val_valid pc.env _ (.own 1) (.Ptr p0.ptr)
      (.Ptr (.Ref rk pi)) $$ Hpts0 with ⟨Hpts0', #Hv0⟩
  have h_mn : val_valid T pc.env (.Ptr p0.ptr) (.Ptr (.Ref rk pi)) ⊢@{IProp GF}
      ⌜p0.ptr.metadata = none ∧ p0.ptr.thin_pointer.addr ≠ 0⌝ := by
    unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only; rw [hmk]
    rcases p0.ptr.metadata with _ | _
    · dsimp only; iintro ⟨_, _, %_, %_, %⟨_, _, _, hnz, _, _⟩⟩; ipureintro; exact ⟨rfl, hnz⟩
    · dsimp only; iintro ⟨_, %hnone, _⟩; exact False.elim hnone
  icases h_mn $$ Hv0 with %hm
  isplitr; · ipureintro; exact hm
  isplitl [Htok0 Hpts0']
  · iunfold live_frame_arg_pts; iexists id0, sz0, al0, cty0; isplitr; { ipureintro; exact hp0 }; iframe Htok0 Hpts0'
  · iexact Hrest

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_elemPlace_sizedBounds_of_header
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

/-- Per-instantiation resolution witness for `<Vec<T0, T2> as Index<T1>>::index{,_mut}`
    at `T1 = usize` (`SliceIndex<usize, [T0]>`, `Output = T0`, `[P1-B151-1]`). -/
structure VecIndexViaSliceIndexInstResolved
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (vecTy : SymTy) (cid : TraitClauseId) (aid : AssocTypeId)
    (hnt1 : 1 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (mfn : MiniRust.Function) : Type 2 where
  H_T          : HiTyRel T GF Eff pc
  H_vec        : HiTyRel T GF Eff pc
  hres_T       : hvalid.env.resolve? (.typeVar 0) = some H_T
  hres_vec     : hvalid.env.resolve? vecTy = some H_vec
  hres_T1      : hvalid.env.resolve? (.typeVar 1) =
    some (uScalarHiTyRel pc .Usize (sliceUsizeAl T) (sliceUsize_validSize pc) (sliceUsize_align? hptr8))
  hres_assoc   : hvalid.env.resolve? (.traitType (.clause cid) aid) = some H_T
  hT1_eq       : hvalid.ctx.tyCarriers ⟨1, hnt1⟩ = Usize64
  hOut_eq      : clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid =
    hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩
  hrel_T1      : ∀ (x_l1 : hvalid.ctx.carrier (.typeVar 1))
    (x_hi : UScalar ((Target.ptrSize T).bytesNat * 8) .Usize),
    hvalid.bridge.rel (.typeVar 1) _ hres_T1 x_l1 x_hi →
    (cast ((mem_carrier_typeVar hvalid.ctx hnt1).trans hT1_eq) x_l1).val = x_hi.val
  hrel_assoc   : ∀ (a_assoc : hvalid.ctx.carrier (.traitType (.clause cid) aid)) (a_hi : H_T.HiTy),
    hvalid.bridge.rel (.traitType (.clause cid) aid) H_T hres_assoc a_assoc a_hi ↔
    hvalid.bridge.rel (.typeVar 0) H_T hres_T
      (cast (by
        unfold PolyTyCtx.carrier
        rw [evalHiCarrier_traitType_clause_adt, hOut_eq,
          ← mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
              hvalid.ctx.adtMap (Nat.lt_trans Nat.zero_lt_one hnt1)]) a_assoc)
      a_hi
  hDict_shr    : ∀ (idx : hvalid.ctx.tyCarriers ⟨1, hnt1⟩)
    (xs : List (hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)),
    (TraitDictTuple.extractClauseMethods
      (CoreSliceIndexMethods Eff (hvalid.ctx.tyCarriers ⟨1, hnt1⟩)
        (hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)
        (clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid))
      coreSliceIndexFallback cid hvalid.ctx.dicts).indexItree idx xs =
    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hOut_eq.symm)
      (slice_index_shr_itree (Eff := Eff) xs (cast hT1_eq idx))
  hDict_mut    : ∀ (idx : hvalid.ctx.tyCarriers ⟨1, hnt1⟩)
    (xs : List (hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)),
    (TraitDictTuple.extractClauseMethods
      (CoreSliceIndexMethods Eff (hvalid.ctx.tyCarriers ⟨1, hnt1⟩)
        (hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩)
        (clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid))
      coreSliceIndexFallback cid hvalid.ctx.dicts).indexMutItree idx xs =
    cast (congrArg (fun X => _root_.ITree.ITree (termE ⊕ₑ Eff)
        (X × (X → _root_.ITree.ITree (termE ⊕ₑ Eff)
          (List (hvalid.ctx.tyCarriers ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))))) hOut_eq.symm)
      (slice_index_mut_itree (Eff := Eff) xs (cast hT1_eq idx))
  elemSz       : Size
  elemAl       : Align
  hlay_ctx_sz  : (hvalid.ctx.layouts ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩).size = elemSz.bytesNat
  hlay_el      : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl)
  vecSem       : SemTyInterp T GF pc
  br           : VecSemBridge pc vecSem
  hZst         : elemSz.bytesNat = 0 → VecZstShareSpec H_T
  hH_vec       : H_vec = vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst
  vecAl        : Align
  hlay_vec     : vecSem.resolvedTy.ty.layout? T = some (.Sized ((Target.ptrSize T).mulNat 3) vecAl)
  hbr_vec      : VecBridgeRel hvalid.env hvalid.ctx hvalid.bridge vecTy (.typeVar 0) H_T H_vec hres_T hres_vec
    (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ (Nat.lt_trans Nat.zero_lt_one hnt1)] using
      hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
    (by rw [hH_vec]; rfl)
  her_vec      : SymEraseCompat hvalid.env hvalid.ctx hvalid.bridge vecTy H_vec
  a0           : LocalName
  a1           : LocalName
  hargs_fn     : mfn.args = [a0, a1]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_popCallShrBind_vec2_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    {a₁ : ctx.carrier (.typeVar 1)}
    {b : ShrPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep1 : popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor = (true, cur₁))
    (hpop : popCallShrBind binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false (.typeVar 1) a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.shrBinds (.free 0) = [b] ∧ binds.compoundShrBinds (.free 0) = [] := by
  have hb_tv1 : (SymTy.typeVar 1).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_tv1 : popCallValBindsVal ctx opaqueSpec γt false (.typeVar 1) a₁ cur₁ = (true, cur₁) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₁ cur₁ hb_tv1
  rw [hstep1] at hpop_ok; dsimp only at hpop_ok
  rw [hpop_tv1] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  unfold popCallShrBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hs : binds.shrBinds (.free 0) with
  | nil => rw [hs] at hpop; cases hpop
  | cons b' tl =>
    rw [hs] at hpop; dsimp only at hpop; injection hpop with hb' hcur₁
    have htl := hrem0.2.2.1; rw [← hcur₁] at htl; simp only [beq_self_eq_true, ↓reduceIte] at htl
    have hcomp := hrem0.2.2.2.1; rw [← hcur₁] at hcomp
    cases hb'; subst htl; exact ⟨rfl, hcomp⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_popCallMutBind_vec2_eq {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {γt : LLBCThreadId} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info)
    {τ₀ : SymTy} {a₀ : ctx.carrier τ₀}
    {a₁ : ctx.carrier (.typeVar 1)}
    {b : MutPlaceBind T GF Eff pc} {cur₁ : CallBindCursor T GF Eff pc}
    (hstep1 : popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor = (true, cur₁))
    (hpop : popCallMutBind false binds.toCursor (.free 0) = (some b, cur₁))
    (hpop_ok :
      let (ok₁, c₁) := popCallValBindsVal ctx opaqueSpec γt false τ₀ a₀ binds.toCursor
      let (ok₂, c₂) := popCallValBindsVal ctx opaqueSpec γt false (.typeVar 1) a₁ c₁
      ok₁ = true ∧ ok₂ = true ∧ ∀ ρ, c₂.mutBinds ρ = [] ∧ c₂.nestedMutBinds ρ = [] ∧
        c₂.shrBinds ρ = [] ∧ c₂.compoundShrBinds ρ = [] ∧
        c₂.projMutBinds ρ = [] ∧ c₂.nestedProjMutBinds ρ = []) :
    binds.mutBinds (.free 0) = [b] ∧
    binds.nestedMutBinds (.free 0) = [] ∧
    binds.shrBinds (.free 0) = [] ∧
    binds.compoundShrBinds (.free 0) = [] ∧
    binds.projMutBinds (.free 0) = [] ∧
    binds.nestedProjMutBinds (.free 0) = [] := by
  have hb_tv1 : (SymTy.typeVar 1).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hpop_tv1 : popCallValBindsVal ctx opaqueSpec γt false (.typeVar 1) a₁ cur₁ = (true, cur₁) :=
    popCallValBindsVal_borrowFree ctx opaqueSpec γt false _ a₁ cur₁ hb_tv1
  rw [hstep1] at hpop_ok; dsimp only at hpop_ok
  rw [hpop_tv1] at hpop_ok; dsimp only at hpop_ok
  have hrem0 := hpop_ok.2.2 (.free 0)
  have hf1 := popCallMutBind_false_fields hpop
  refine ⟨?_,
    (congrFun hf1.1 (.free 0)).symm.trans hrem0.2.1,
    (congrFun hf1.2.1 (.free 0)).symm.trans hrem0.2.2.1,
    (congrFun hf1.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.1,
    (congrFun hf1.2.2.2.1 (.free 0)).symm.trans hrem0.2.2.2.2.1,
    (congrFun hf1.2.2.2.2 (.free 0)).symm.trans hrem0.2.2.2.2.2⟩
  unfold popCallMutBind AeneasCallBinds.toCursor at hpop; dsimp only at hpop
  cases hlist : binds.mutBinds (.free 0) with
  | nil => rw [hlist] at hpop; cases hpop
  | cons b' tl =>
    rw [hlist] at hpop; dsimp only at hpop; injection hpop with hb'_s hcur₁; injection hb'_s with hb'
    have htl_nil : tl = [] := by
      have h0 := hrem0.1; rw [← hcur₁] at h0; simp only [beq_self_eq_true, ↓reduceIte] at h0; exact h0
    subst hb'; subst htl_nil; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vac_ownMutBindPlace_elim_inner {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (b : MutPlaceBind T GF Eff pc) (inner : SymTy)
    {H_T : HiTyRel T GF Eff pc} (hres : env.resolve? inner = some H_T)
    (hb_in : b.innerTy = inner)
    (a_slot : ctx.carrier inner)
    {shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc)}
    {mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF}
    {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc} :
    OwnMutBindPlace env ctx bridge γt b inner a_slot shrPool mutNestedTicket opaqueSpec ⊢@{IProp GF}
      ∃ (v_in : LLBCVal) (a_hi : H_T.HiTy),
        ⌜bridge.rel inner H_T hres a_slot a_hi⌝ ∗ H_T.ownHiPlace γt b.place a_hi v_in := by
  rcases b with ⟨b_inner, b_H, b_pl, b_ln, b_ty⟩
  dsimp only at hb_in ⊢; subst hb_in
  unfold OwnMutBindPlace; dsimp only
  split
  · rename_i H_b hres_b
    have hH_eq : H_b = H_T := by rw [hres] at hres_b; cases hres_b; rfl
    subst hH_eq
    have he : b_inner.eraseSlotTy = b_inner.eraseSlotTy := rfl
    rw [dite_eq_left he]
    iintro ⟨%v_in, %a_hi, %⟨_, hrel⟩, _, Hown, _⟩
    iexists v_in, a_hi; isplitr; · { ipureintro; simpa using hrel }; iexact Hown
  · rename_i hnone; rw [hres] at hnone; cases hnone

/-- Lift `vecIndexShrSpec` (`VecPopIndexDropWPCore`) into `aeneasPolyFnSpec` for
    `vecIndexViaSliceIndexShrPolyITreeModel` (`[P1-B151-1]`). -/
theorem vecIndexViaSliceIndexShr_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexShrSig vecTy cid aid)
    (hnb_vec : vecTy.hasBorrows = false) (hnt1 : 1 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (mfn : Function)
    (rw : VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (q : Qp) (p_v : MrPlace) (xs : List rw.H_T.HiTy) (ws : List (LLBCVal × rw.H_T.ShrWit))
        (u_vec : LLBCVal) (idx : Usize64) (Ψ : rw.H_T.HiTy → IProp GF),
      lfn_wp pc TermPost mfn (vecIndexShrSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
        (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
        MSpecs TermPost q p_v xs ws u_vec idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecIndexViaSliceIndexShrPolyITreeModel info hinf vecTy cid aid hsig hnb_vec hnt1 hvec_car)
          binds hadt opaqueSpec) := by
  let hnt0 : 0 < fd.generics.numTypes := Nat.lt_trans Nat.zero_lt_one hnt1
  have hnoMut : info.sig.hasNonStaticMutSignature = false := by
    rw [hsig]; exact vecIndexViaSliceIndexShrSig_hasNonStaticMut vecTy cid aid hnb_vec
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Shared, .typeVar 1] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.traitType (.clause cid) aid) .Shared := by rw [hsig]; rfl
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hb_tv1 : (SymTy.typeVar 1).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_assoc : (SymTy.traitType (.clause cid) aid).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTraitRef.hasBorrows.eq_def]
  have hmk_vec : rw.H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hpt : rw.H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) rw.vecAl := by
      rw [rw.hH_vec]; exact (Option.some.inj (rw.hlay_vec.symm.trans rw.vecSem.tyWf.layout_eq)).symm
    rw [hpt]; rfl
  have hcar_tv0 : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt0⟩ :=
    mem_carrier_typeVar hvalid.ctx hnt0
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hvec_car _ _ _
  have hcar_vec_tv : hvalid.ctx.carrier vecTy = List (hvalid.ctx.carrier (.typeVar 0)) := by
    rw [hcar_vec, hcar_tv0]
  have hHi_vec : rw.H_vec.HiTy = List rw.H_T.HiTy := by rw [rw.hH_vec]; rfl
  let al_u := sliceUsizeAl T
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) vecTy .Shared) (.typeVar 1) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallShrBind binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (slice_ownCallValCore_ref_shr_none_false hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) vecTy _ mv0 ty0 binds.toCursor cur₁ hnb_vec hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (slice_ownCallValCore_ref_shr_elim hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
          γt (.free 0) vecTy _ mv0 ty0 binds.toCursor cur₁ b hnb_vec hpop rw.hres_vec) $$ Hhd with
        ⟨%hH_b, %⟨hmv0, hty0, hal_b, _her_b, hrel_xs⟩, #Haddr_b, Hshr_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) vecTy .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) ×
              hvalid.ctx.carrier (.typeVar 1)).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_shr_borrowFree _ _ _ _ _ _ _ _ hnb_vec, hpop]; rfl
      obtain ⟨hshr_eq, hcomp_eq⟩ := vac_popCallShrBind_vec2_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_tv1]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.typeVar 1) _ mv1 ty1 rw.hres_T1) $$ Htl with
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, %_⟩
      subst hmv1
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
      irevert Hargs; rw [rw.hargs_fn]; iintro Hargs
      iapply threadWP_fupd
      icases (vac_extract_vec_ptr_meta_nz_args2_fst .Immutable rw.H_vec.semInterp.resolvedTy.pointee hmk_vec
          callee_fr rw.a0 rw.a1 p0 p1 b.place
          (.Int idx_raw.val, (uScalarHiTyRel pc .Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty)) $$
          Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      irevert Hargs; rw [← rw.hargs_fn, slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw]; iintro Hargs
      have hshr_heq_pack : ∀ (H₁ : HiTyRel T GF Eff pc)
          (h : H₁ = vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst)
          (a : H₁.HiTy) (w : H₁.ShrWit),
          H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF}
            ∃ (xs : List rw.H_T.HiTy) (ws' : List (LLBCVal × rw.H_T.ShrWit)),
              ⌜HEq a xs ∧ HEq w ws'⌝ ∗
              (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrHiPlace γt b.q b.place xs ws' b.u := by
        rintro _ rfl a w; iintro H; iexists a, w; isplitr; { ipureintro; exact ⟨HEq.rfl, HEq.rfl⟩ }; iexact H
      icases (hshr_heq_pack b.H_in (hH_b.trans rw.hH_vec) b.a_hi b.w) $$ Hshr_b with
        ⟨%xs_hi, %ws, %⟨ha_heq, hw_heq⟩, Hshr_vec⟩
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) × hvalid.ctx.tyCarriers ⟨1, hnt1⟩) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [vecIndexViaSliceIndexShrSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hvec_car, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt1]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)) := by
        rw [hsigIn]; rfl
      have h_comp1 : List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) = hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) := by
        rw [hvalid.ctx.carrier_ref, hcar_vec]
      have h_comp2 : hvalid.ctx.tyCarriers ⟨1, hnt1⟩ = hvalid.ctx.carrier (.typeVar 1) :=
        (mem_carrier_typeVar hvalid.ctx hnt1).symm
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) × hvalid.ctx.tyCarriers ⟨1, hnt1⟩ :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv0.symm) pair_l1.1
      have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T) xs_l1_tv xs_hi := by
        have hc := (rw.hbr_vec
          (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Shared)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)).1)
          (hH_b ▸ b.a_hi)).mp hrel_xs
        have heq_l :
            cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt0] using
                hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
              (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Shared)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)).1) =
            xs_l1_tv := by
          have hp1 :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)).1 := by
            rw [cast_cast]
          apply eq_of_heq; dsimp only [xs_l1_tv]
          exact (cast_heq _ _).trans ((cast_heq _ _).trans
            ((heq_of_eq hp1.symm).trans ((heq_of_eq hc_pair.1.symm).trans
              ((cast_heq _ _).trans (cast_heq _ _).symm))))
        have heq_r : cast (by rw [rw.hH_vec]; rfl) (hH_b ▸ b.a_hi) = xs_hi := by
          apply eq_of_heq; refine (cast_heq _ _).trans ?_
          have htr : ∀ (H₁ H₂ : HiTyRel T GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy), HEq (h ▸ a) a := by
            rintro _ _ rfl _; rfl
          exact (htr b.H_in rw.H_vec hH_b b.a_hi).trans ha_heq
        rw [heq_l, heq_r] at hc; exact hc
      obtain ⟨hlen_xs, hrel_get⟩ := list_forall2_cast_left _ hcar_tv0.symm pair_l1.1 xs_hi hrel_xs_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      have hidx_eq : idx64 = cast rw.hT1_eq pair_l1.2 := by
        apply usize64_eq_of_val_eq
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw]
        have hv := rw.hrel_T1 _ idx_raw hrel_idx
        have hp2 :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)).2 := by
          rw [cast_cast]
        have hc2 :
            cast ((mem_carrier_typeVar hvalid.ctx hnt1).trans rw.hT1_eq)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) vecTy .Shared) × hvalid.ctx.carrier (.typeVar 1)).2 =
            cast rw.hT1_eq pair_l1.2 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp2.symm).trans
            ((heq_of_eq hc_pair.2.symm).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        rw [← hv, hc2]
      have h_out_el : hvalid.ctx.tyCarriers ⟨0, hnt0⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier
        rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq]
      have h_ty_it :
          clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid =
          (if info.sig.hasNonStaticMutSignature then
            hvalid.ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
          else hvalid.ctx.carrier info.sig.output) := by
        rw [hnoMut, rw.hOut_eq, h_out_el]; rfl
      have Hinb_b' : PlaceInboundsFor b.H_in b.place ⊢@{IProp GF}
          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
        rw [hH_b, rw.hH_vec]
        exact placeInboundsFor_vecHiTyRelWithSem_live rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst rw.vecAl rw.hlay_vec b.place
      icases Hinb_b' $$ Hinb_b with #Hinb_vec
      have hshr_hdr :
          (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrHiPlace γt b.q b.place xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrHiPlace γt b.q b.place xs_hi ws b.u := by
        iintro Hsh; iunfold HiTyRel.shrHiPlace at Hsh; icases Hsh with ⟨Hrel, Hsem⟩
        have hrel_hdr : (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrRel γt b.q xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrRel γt b.q xs_hi ws b.u := by
          change vecShrRel rw.H_T rw.elemSz rw.elemAl γt b.q xs_hi ws b.u ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? b.u = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            vecShrRel rw.H_T rw.elemSz rw.elemAl γt b.q xs_hi ws b.u
          unfold vecShrRel
          cases extractVecFields? b.u with
          | none => iintro %hf; exact False.elim hf
          | some p_f =>
            rcases p_f with ⟨p_v, c_v, l_v⟩; iintro ⟨%⟨hh, hlen⟩, Hrest⟩
            isplitr; { ipureintro; intro ptr cap len he; cases he; exact hh.2.2.2.2.2.2.2 }
            isplitr; { ipureintro; exact ⟨hh, hlen⟩ }; iexact Hrest
        icases hrel_hdr $$ Hrel with ⟨%halign, Hrel'⟩
        isplitr; { ipureintro; exact halign }
        iunfold HiTyRel.shrHiPlace; isplitl [Hrel']; { iexact Hrel' }; iexact Hsem
      icases hshr_hdr $$ Hshr_vec with ⟨%hptr_al, Hshr_vec⟩
      by_cases hcond : 0 < rw.elemSz.bytesNat ∧ idx64.toNat < xs_hi.length
      · have hpos_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt0⟩).size := by rw [rw.hlay_ctx_sz]; exact hcond.1
        have hix_l1 : (cast rw.hT1_eq pair_l1.2).toNat < pair_l1.1.length := by
          rw [← hidx_eq, hlen_xs]; exact hcond.2
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast h_out_el (pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2))
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hnoMut]) a_out0
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (vecIndexViaSliceIndexShrPolyITreeModel info hinf vecTy cid aid hsig hnb_vec hnt1 hvec_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              Pure.pure res_val := by
          unfold vecIndexViaSliceIndexShrPolyITreeModel; dsimp only
          simp only [hpos_l1, ↓reduceIte]; rw [rw.hDict_shr pair_l1.2 pair_l1.1]
          unfold slice_index_shr_itree; rw [dite_eq_left hix_l1, cast_cast, cast_cast]
          refine slice_cast_itree_pure _ (rw.hOut_eq.symm.trans h_ty_it) _ res_val ?_
          have hget_eq : pair_l1.1[(cast rw.hT1_eq pair_l1.2).toNat]'hix_l1 =
              pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2) := by
            have htn : (cast rw.hT1_eq pair_l1.2).toNat = idx64.toNat := congrArg UScalar.toNat hidx_eq.symm
            exact (show ∀ (i j : Nat) (hi : i < pair_l1.1.length) (hj : j < pair_l1.1.length),
              i = j → pair_l1.1[i]'hi = pair_l1.1[j]'hj from by rintro _ _ _ _ rfl; rfl) _ _ _ _ htn
          dsimp only [res_val, a_out0]; rw [hget_eq]
          exact (cast_heq _ _).symm.trans (cast_heq _ _).symm
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        let Ψ_shr : rw.H_T.HiTy → IProp GF := fun a_hi =>
          iprop(⌜a_hi = xs_hi[idx64.toNat]'hcond.2⌝ -∗ binds.Ψ res_val)
        have Hwp_hi : binds.Ψ res_val ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64) Ψ_shr := by
          rw [vec_index_shr_itree_inBounds rw.elemSz.bytesNat xs_hi idx64 hcond.1 hcond.2, wpWith_pure]
          iintro H; imodintro; iintro _; iexact H
        ihave Hwp_shr := Hwp_hi $$ Hψ
        ihave Hds := Hcore $$ %b.q %b.place %xs_hi %ws %b.u %idx64 %Ψ_shr
        iapply Hds $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([p0, p1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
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
          ihave Hψ_res := Hψ $$ []
          · ipureintro; rfl
          let p_elem := elemPlace ptr rw.elemSz idx64.toNat
          iapply threadWP_fupd
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
          let b_ret : ShrPlaceBind T GF Eff pc :=
            { innerTy := .traitType (.clause cid) aid, H_in := rw.H_T, place := p_elem, loan := ℓ_ret,
              q := b.q, a_hi := xs_hi[idx64.toNat]'hcond.2,
              w := (ws[idx64.toNat]'hiw).2, u := (ws[idx64.toNat]'hiw).1 }
          let retCur : CallBindCursor T GF Eff pc :=
            { shrBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ_res Hpool_u' Hshr_el Hclose Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ_res]; · iexact Hψ_res
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [slice_ownCallRetAndBacks_false _ _ _ _ _ _ _ _ _ _ _ _ hnoMut]
              isplitl [Hshr_el]
              · have h_rel_el : hvalid.bridge.rel (.traitType (.clause cid) aid) rw.H_T rw.hres_assoc
                    (cast (hvalid.ctx.carrier_ref (.free 0) (.traitType (.clause cid) aid) .Shared)
                      (cast (by rw [hsigOut]) a_out0))
                    (xs_hi[idx64.toNat]'hcond.2) := by
                  rw [rw.hrel_assoc]
                  have hc_eq :
                      cast (by
                          unfold PolyTyCtx.carrier
                          rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq,
                            ← mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals
                                hvalid.ctx.dicts hvalid.ctx.adtMap hnt0])
                        (cast (hvalid.ctx.carrier_ref (.free 0) (.traitType (.clause cid) aid) .Shared)
                          (cast (by rw [hsigOut]) a_out0)) =
                      cast hcar_tv0.symm (pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2)) := by
                    apply eq_of_heq; dsimp only [a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans
                      ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
                  rw [hc_eq]; exact hrel_get idx64.toNat (by rw [hlen_xs]; exact hcond.2) hcond.2
                iapply (slice_ownCallRet_ref_inner_shr_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info _ rv (.free 0) (.traitType (.clause cid) aid) b_ret rw.H_T hb_assoc rw.hres_assoc
                  hsigOut rfl rfl ⟨hrv, rfl, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hshr_el]; · iexact Hshr_el
                rw [PlaceInboundsFor_sized rw.hlay_el]
                isplitr
                · ipureintro; exact vac_elemPlace_sizedBounds_of_header rw.H_T rw.hlay_el (hptr_al ptr cap len hex) idx64.toNat hpos_el hinb_el
                · iexact Hinb_el
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro Hlist
                have hlist_ret : retCur.shrBinds (.free 0) = [b_ret] := by simp [retCur]
                rw [hlist_ret, hshr_eq]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).mp $$ Hlist with ⟨_, Hshr_ret⟩
                isplitr; · iexact Haddr_b
                have hback_shr :
                    (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).shrHiPlace γt b.q b.place xs_hi ws b.u ⊢@{IProp GF}
                      b.H_in.shrHiPlace γt b.q b.place b.a_hi b.w b.u := by
                  have htr : ∀ (H₁ H₂ : HiTyRel T GF Eff pc) (h : H₁ = H₂) (a : H₁.HiTy) (w : H₁.ShrWit)
                      (a' : H₂.HiTy) (w' : H₂.ShrWit), HEq a a' → HEq w w' →
                      H₁.shrHiPlace γt b.q b.place a w b.u ⊢@{IProp GF} H₂.shrHiPlace γt b.q b.place a' w' b.u := by
                    rintro _ _ rfl _ _ _ _ ha hw; cases eq_of_heq ha; cases eq_of_heq hw; exact .rfl
                  exact htr _ b.H_in (hH_b.trans rw.hH_vec).symm xs_hi ws b.a_hi b.w ha_heq.symm hw_heq.symm
                iapply hback_shr; iapply Hclose; iexact Hshr_ret
            · iexact Hpool'
      · have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (vecIndexViaSliceIndexShrPolyITreeModel info hinf vecTy cid aid hsig hnb_vec hnt1 hvec_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold vecIndexViaSliceIndexShrPolyITreeModel; dsimp only
          by_cases hp_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt0⟩).size
          · have hnot_ix : ¬ ((cast rw.hT1_eq pair_l1.2).toNat < pair_l1.1.length) := fun hlt =>
              hcond ⟨by rw [← rw.hlay_ctx_sz]; exact hp_l1, by rw [← hlen_xs, hidx_eq]; exact hlt⟩
            simp only [hp_l1, ↓reduceIte]; rw [rw.hDict_shr pair_l1.2 pair_l1.1]
            unfold slice_index_shr_itree; rw [dite_eq_right hnot_ix, cast_cast, cast_cast]
            exact slice_cast_itree_abort _ (rw.hOut_eq.symm.trans h_ty_it)
          · simp only [hp_l1, ↓reduceIte]; rw [cast_cast]; exact slice_cast_itree_abort _ h_ty_it
        have he_hi : vec_index_shr_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64 = TermE.term .Abort := by
          simp only [vec_index_shr_itree, hcond, ↓reduceDIte]
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [he_hi, wpWith_term_eq]; iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hds := Hcore $$ %b.q %b.place %xs_hi %ws %b.u %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hds $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([p0, p1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hshr_vec Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · iunfold vecIndexShrSpec
            isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
            iframe Hpool_u Hshr_vec Hinb_vec Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          iunfold vecIndexShrSpec at Hpost
          icases Hpost with ⟨%_, %_, %_, %_, %_, %_, _, _, _, _, %hf⟩; exact False.elim hf

/-- Package `<Vec<T0, T2> as Index<T1>>::index` (`Day09` `FD[20]`, `Day03` `FD[22]`, `[P1-B151-1]`). -/
noncomputable def mkVecIndexViaSliceIndexExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexShrSig vecTy cid aid)
    (hnb_vec : vecTy.hasBorrows = false) (hnt1 : 1 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (q : Qp) (p_v : MrPlace) (xs : List rw.H_T.HiTy) (ws : List (LLBCVal × rw.H_T.ShrWit))
            (u_vec : LLBCVal) (idx : Usize64) (Ψ : rw.H_T.HiTy → IProp GF),
            lfn_wp pc TermPost mfn (vecIndexShrSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Immutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
              MSpecs TermPost q p_v xs ws u_vec idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn) :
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
  fModel    := vecIndexViaSliceIndexShrPolyITreeModel info hinf vecTy cid aid hsig hnb_vec hnt1 hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecIndexViaSliceIndexShr_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf
      vecTy cid aid hsig hnb_vec hnt1 hadt hvec_car binds mfn rw fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

/-- Lift `vecIndexMutSpec` (`VecPopIndexDropWPCore`) into `aeneasPolyFnSpec` for
    `vecIndexViaSliceIndexMutPolyITreeModel` (`[P1-B151-1]`). -/
theorem vecIndexMutViaSliceIndex_aeneasPolyFnSpec_of_core
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexMutSig vecTy cid aid)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false) (hnt1 : 1 < fd.generics.numTypes)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info)
    (mfn : Function)
    (rw : VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    (∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
        (Ψ : (rw.H_T.HiTy × (rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List rw.H_T.HiTy))) → IProp GF),
      lfn_wp pc TermPost mfn (vecIndexMutSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
        (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
        MSpecs TermPost p_v xs v_vec idx Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost mfn
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (vecIndexViaSliceIndexMutPolyITreeModel info hinf vecTy cid aid hsig hinfo_eq hnb_vec hnt1 hvec_car)
          binds hadt opaqueSpec) := by
  let hnt0 : 0 < fd.generics.numTypes := Nat.lt_trans Nat.zero_lt_one hnt1
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact vecIndexViaSliceIndexMutSig_hasNonStaticMut vecTy cid aid
  have hact : info.sig.activeRegions = [.free 0] := by
    rw [hsig]; exact vecIndexViaSliceIndexMutSig_activeRegions vecTy cid aid
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact vecIndexViaSliceIndexMutSig_outlivesDagOrder vecTy cid aid
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]; change (vecIndexViaSliceIndexMutSig vecTy cid aid).nestedInnerRegions.contains (.free 0) = false
    rw [vecIndexViaSliceIndexMutSig_nestedInnerRegions vecTy cid aid hnb_vec]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) vecTy .Mut, .typeVar 1] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) (.traitType (.clause cid) aid) .Mut := by rw [hsig]; rfl
  have hb_tv1 : (SymTy.typeVar 1).hasBorrows = false := by rw [SymTy.hasBorrows.eq_def]
  have hb_assoc : (SymTy.traitType (.clause cid) aid).hasBorrows = false := by
    rw [SymTy.hasBorrows.eq_def]; dsimp only; rw [SymTraitRef.hasBorrows.eq_def]
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hmk_vec : rw.H_vec.semInterp.resolvedTy.pointee.layout.metaKind = .None := by
    have hpt : rw.H_vec.semInterp.resolvedTy.pointee.layout = .Sized ((Target.ptrSize T).mulNat 3) rw.vecAl := by
      rw [rw.hH_vec]; exact (Option.some.inj (rw.hlay_vec.symm.trans rw.vecSem.tyWf.layout_eq)).symm
    rw [hpt]; rfl
  have hcar_tv0 : hvalid.ctx.carrier (.typeVar 0) = hvalid.ctx.tyCarriers ⟨0, hnt0⟩ :=
    mem_carrier_typeVar hvalid.ctx hnt0
  have hcar_vec : hvalid.ctx.carrier vecTy = List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) := by
    unfold PolyTyCtx.carrier; rw [hadt]; exact hvec_car _ _ _
  have hcar_er : evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts
      vecTy.eraseSlotTy adtMap = List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) :=
    (sio_evalHiCarrier_eq_of_eraseSlotTy_eq hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap
      (sio_symTy_eraseSlotTy_idem vecTy)).trans (hvec_car _ _ _)
  have hHi_vec : rw.H_vec.HiTy = List rw.H_T.HiTy := by rw [rw.hH_vec]; rfl
  let al_u := sliceUsizeAl T
  have hsz_u := sliceUsize_validSize pc
  have hal_u := sliceUsize_align? hptr8
  unfold lfn_wp live_fn_wp
  iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasPolyFnSpec at Hpre; iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 hvalid.env hvalid.ctx hvalid.bridge opaqueSpec binds γt args
      (.ref (.free 0) vecTy .Mut) (.typeVar 1) hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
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
          γt (.free 0) vecTy _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_vec hpop rw.hres_vec) $$ Hhd with
        ⟨%v_vec, %xs_hi_raw, %⟨hmv0, hty0, hal_b, her_b, hb_nb, _hH_b, hrel_xs⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      have hstep1 :
          popCallValBindsVal hvalid.ctx opaqueSpec γt false (.ref (.free 0) vecTy .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) ×
              hvalid.ctx.carrier (.typeVar 1)).1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_vec, hpop]
      obtain ⟨hmut_eq, hnest_eq, hshr_eq, hcomp_eq, hproj_eq, hnest_proj_eq⟩ :=
        vac_popCallMutBind_vec2_eq binds hstep1 hpop hpop_ok
      irevert Htl; rw [hstep1, mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hb_tv1]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim hvalid.env hvalid.ctx hvalid.bridge γt
          (.typeVar 1) _ mv1 ty1 rw.hres_T1) $$ Htl with
        ⟨%idx_raw, %⟨hty1, hrel_idx⟩, Hown_idx⟩
      subst hty1
      icases (uScalarHiTyRel_usize_hiOwnVal_iff al_u hsz_u hal_u γt idx_raw mv1).mp $$ Hown_idx with ⟨%hmv1, %_⟩
      subst hmv1
      have hlen_ap := hp.2.2.2.2.2.2.2.2.2.1
      rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hlen_ap
      irevert Hargs; rw [rw.hargs_fn]; iintro Hargs
      iapply threadWP_fupd
      icases (vac_extract_vec_ptr_meta_nz_args2_fst .Mutable rw.H_vec.semInterp.resolvedTy.pointee hmk_vec
          callee_fr rw.a0 rw.a1 p0 p1 b.place
          (.Int idx_raw.val, (uScalarHiTyRel pc .Usize al_u hsz_u hal_u).semInterp.resolvedTy.ty)) $$
          Hargs with ⟨%⟨hmeta_b, hnz_b⟩, Hargs⟩
      irevert Hargs; rw [← rw.hargs_fn, slice_arg_eq_mr_usize hvalid.bridge.hptr64 idx_raw]; iintro Hargs
      let xs_hi : List rw.H_T.HiTy := cast hHi_vec xs_hi_raw
      have h_adt_pair :
          ParamTuple krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts adtMap aliasFuel =
          (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) × hvalid.ctx.tyCarriers ⟨1, hnt1⟩) := by
        dsimp only [ParamTuple]; rw [hinf]; dsimp only
        rw [hsig]; dsimp only [vecIndexViaSliceIndexMutSig, List.map, rightProdType]
        rw [mem_evalHiCarrier_ref_adt, hvec_car, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt1]
      have h_ctx_pair :
          rightProdType (info.sig.inputs.map hvalid.ctx.carrier) =
          (hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)) := by
        rw [hsigIn]; rfl
      have h_comp1 : List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) = hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) := by
        rw [hvalid.ctx.carrier_ref, hcar_vec]
      have h_comp2 : hvalid.ctx.tyCarriers ⟨1, hnt1⟩ = hvalid.ctx.carrier (.typeVar 1) :=
        (mem_carrier_typeVar hvalid.ctx hnt1).symm
      let pair_l1 : List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) × hvalid.ctx.tyCarriers ⟨1, hnt1⟩ :=
        cast h_adt_pair (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      have hc_pair := mem_cast_prod_compat h_adt_pair
        ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair) h_comp1 h_comp2
        (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)
      let xs_l1_tv : List (hvalid.ctx.carrier (.typeVar 0)) := cast (congrArg List hcar_tv0.symm) pair_l1.1
      have hrel_xs_f2 : List.Forall₂ (hvalid.bridge.rel (.typeVar 0) rw.H_T rw.hres_T) xs_l1_tv xs_hi := by
        have hc := (rw.hbr_vec
          (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut)
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)).1)
          xs_hi_raw).mp hrel_xs
        have heq_l :
            cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt0] using
                hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts)
              (cast (hvalid.ctx.carrier_ref (.free 0) vecTy .Mut)
                (cast (by rw [hsigIn]; rfl) binds.a_args :
                  hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)).1) =
            xs_l1_tv := by
          have hp1 :
              (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).1 =
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)).1 := by
            rw [cast_cast]
          apply eq_of_heq; dsimp only [xs_l1_tv]
          exact (cast_heq _ _).trans ((cast_heq _ _).trans
            ((heq_of_eq hp1.symm).trans ((heq_of_eq hc_pair.1.symm).trans
              ((cast_heq _ _).trans (cast_heq _ _).symm))))
        rw [heq_l] at hc; exact hc
      obtain ⟨hlen_xs, hrel_get⟩ := list_forall2_cast_left _ hcar_tv0.symm pair_l1.1 xs_hi hrel_xs_f2
      let idx64 : Usize64 := cast (congrArg (fun k => UScalar k .Usize) hvalid.bridge.hptr64) idx_raw
      have hidx_eq : idx64 = cast rw.hT1_eq pair_l1.2 := by
        apply usize64_eq_of_val_eq
        dsimp only [idx64]; rw [uscalar_cast_val hvalid.bridge.hptr64 idx_raw]
        have hv := rw.hrel_T1 _ idx_raw hrel_idx
        have hp2 :
            (cast ((mem_paramTuple_eq_of_hinf hvalid hinf hadt).trans h_ctx_pair)
              (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args)).2 =
            (cast (by rw [hsigIn]; rfl) binds.a_args :
              hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)).2 := by
          rw [cast_cast]
        have hc2 :
            cast ((mem_carrier_typeVar hvalid.ctx hnt1).trans rw.hT1_eq)
              (cast (by rw [hsigIn]; rfl) binds.a_args :
                hvalid.ctx.carrier (.ref (.free 0) vecTy .Mut) × hvalid.ctx.carrier (.typeVar 1)).2 =
            cast rw.hT1_eq pair_l1.2 := by
          apply eq_of_heq
          exact (cast_heq _ _).trans ((heq_of_eq hp2.symm).trans
            ((heq_of_eq hc_pair.2.symm).trans ((cast_heq _ _).trans (cast_heq _ _).symm)))
        rw [← hv, hc2]
      have hmi : mainInSlotTysAt info (.free 0) = [.traitType (.clause cid) aid] := by
        rw [hinfo_eq, hsig]; exact vecIndexViaSliceIndexMutSig_mainInSlotTys vecTy cid aid hnb_vec
      have hmo : mainOutSlotTysAt info (.free 0) = [vecTy.eraseSlotTy] := by
        rw [hinfo_eq, hsig]; exact vecIndexViaSliceIndexMutSig_mainOutSlotTys vecTy cid aid hnb_vec
      have h_out_el : hvalid.ctx.tyCarriers ⟨0, hnt0⟩ = hvalid.ctx.carrier info.sig.output := by
        rw [hsigOut, hvalid.ctx.carrier_ref]; unfold PolyTyCtx.carrier
        rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq]
      have h_bk_eq :
          (hvalid.ctx.tyCarriers ⟨0, hnt0⟩ →
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩))) =
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap := by
        dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
        simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [hmi, hmo, hadt]; simp [rightProdType, evalHiCarrier_traitType_clause_adt, rw.hOut_eq, hcar_er]
      have Hown_b' : rw.H_vec.ownHiPlace γt b.place xs_hi_raw v_vec ⊢@{IProp GF}
          (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt b.place xs_hi v_vec := by
        rw [vac_ownHiPlace_congr_H rw.hH_vec]; exact .rfl
      have Hinb_b' : PlaceInboundsFor rw.H_vec b.place ⊢@{IProp GF}
          live_place_inbounds T b.place ((Target.ptrSize T).mulNat 3) := by
        rw [rw.hH_vec]
        exact placeInboundsFor_vecHiTyRelWithSem_live rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst rw.vecAl rw.hlay_vec b.place
      icases Hown_b' $$ Hown_b with Hown_vec
      icases Hinb_b' $$ Hinb_b with #Hinb_vec
      have hown_hdr :
          (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt b.place xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt b.place xs_hi v_vec := by
        iintro Ho; iunfold HiTyRel.ownHiPlace at Ho; icases Ho with ⟨Hrel, Hsem⟩
        have hrel_hdr : (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownRel γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownRel γt xs_hi v_vec := by
          change vecOwnRel rw.H_T rw.elemSz rw.elemAl γt xs_hi v_vec ⊢@{IProp GF}
            ⌜∀ ptr cap len, extractVecFields? v_vec = some (ptr, cap, len) →
              rw.elemAl.isAligned ptr.thin_pointer.addr = true⌝ ∗
            vecOwnRel rw.H_T rw.elemSz rw.elemAl γt xs_hi v_vec
          unfold vecOwnRel
          cases extractVecFields? v_vec with
          | none => iintro %hf; exact False.elim hf
          | some p_f =>
            rcases p_f with ⟨p_v, c_v, l_v⟩; iintro ⟨%hh, Hrest⟩
            isplitr; { ipureintro; intro ptr cap len he; cases he; exact hh.2.2.2.2.2.2.2 }
            isplitr; { ipureintro; exact hh }; iexact Hrest
        icases hrel_hdr $$ Hrel with ⟨%halign, Hrel'⟩
        isplitr; { ipureintro; exact halign }
        iunfold HiTyRel.ownHiPlace; isplitl [Hrel']; { iexact Hrel' }; iexact Hsem
      icases hown_hdr $$ Hown_vec with ⟨%hptr_al, Hown_vec⟩
      by_cases hcond : 0 < rw.elemSz.bytesNat ∧ idx64.toNat < xs_hi.length
      · have hpos_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt0⟩).size := by rw [rw.hlay_ctx_sz]; exact hcond.1
        have hix_l1 : (cast rw.hT1_eq pair_l1.2).toNat < pair_l1.1.length := by
          rw [← hidx_eq, hlen_xs]; exact hcond.2
        let a_out0 : hvalid.ctx.carrier info.sig.output :=
          cast h_out_el (pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2))
        let bk_fn : hvalid.ctx.tyCarriers ⟨0, hnt0⟩ →
            _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩)) :=
          fun el' => pure (pair_l1.1.set idx64.toNat el')
        let bk_raw : BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap :=
          cast h_bk_eq bk_fn
        let res_val :
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) :=
          cast (by simp [hmut_true]) (a_out0, bk_raw)
        have hit_eq :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (vecIndexViaSliceIndexMutPolyITreeModel info hinf vecTy cid aid hsig hinfo_eq hnb_vec hnt1 hvec_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              Pure.pure res_val := by
          unfold vecIndexViaSliceIndexMutPolyITreeModel; dsimp only
          simp only [hpos_l1, ↓reduceIte]; rw [rw.hDict_mut pair_l1.2 pair_l1.1]
          unfold slice_index_mut_itree; rw [dite_eq_left hix_l1, cast_cast, cast_cast]
          have htn : (cast rw.hT1_eq pair_l1.2).toNat = idx64.toNat := congrArg UScalar.toNat hidx_eq.symm
          have hpair_eq :
              (pair_l1.1[(cast rw.hT1_eq pair_l1.2).toNat]'hix_l1,
               fun v' => (Pure.pure (pair_l1.1.set (cast rw.hT1_eq pair_l1.2).toNat v') :
                 _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩)))) =
              (pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2), bk_fn) := by
            apply Prod.ext
            · exact (show ∀ (i j : Nat) (hi : i < pair_l1.1.length) (hj : j < pair_l1.1.length),
                i = j → pair_l1.1[i]'hi = pair_l1.1[j]'hj from by rintro _ _ _ _ rfl; rfl) _ _ _ _ htn
            · funext v'; dsimp only [bk_fn]; rw [htn]
          rw [hpair_eq]
          exact mem_cast_itree_pair_eq _ h_out_el h_bk_eq (by simp [hmut_true]) _ _ a_out0 bk_raw rfl rfl
        irevert Hwp; dsimp only; rw [hit_eq, wpWith_pure]; iintro Hwp
        imod Hwp with Hψ; imodintro
        let Ψ_mut : (rw.H_T.HiTy × (rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List rw.H_T.HiTy))) → IProp GF :=
          fun pair_hi => iprop(⌜pair_hi.1 = xs_hi[idx64.toNat]'hcond.2⌝ -∗ binds.Ψ res_val)
        have Hwp_hi : binds.Ψ res_val ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64) Ψ_mut := by
          have hinb_it : vec_index_mut_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64 =
              Pure.pure (xs_hi[idx64.toNat]'hcond.2, fun v' => Pure.pure (xs_hi.set idx64.toNat v')) := by
            simp [vec_index_mut_itree, hcond]
          rw [hinb_it, wpWith_pure]; iintro H; imodintro; iintro _; iexact H
        ihave Hwp_mut := Hwp_hi $$ Hψ
        ihave Hdm := Hcore $$ %b.place %xs_hi %v_vec %idx64 %Ψ_mut
        iapply Hdm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([p0, p1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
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
          ihave Hψ_res := Hψ $$ []
          · ipureintro; rfl
          let p_elem := elemPlace ptr rw.elemSz idx64.toNat
          iapply threadWP_fupd
          imod (loanAddrTok_alloc p_elem) with ⟨%ℓ_ret, #Haddr_ret⟩; imodintro
          let b_ret : MutPlaceBind T GF Eff pc :=
            { innerTy := .traitType (.clause cid) aid, H_in := rw.H_T, place := p_elem, loan := ℓ_ret }
          let retCur : CallBindCursor T GF Eff pc :=
            { mutBinds := fun r => if r == .free 0 then [b_ret] else [] }
          iapply Hcont $$ %rv %cth [] [Hψ_res Hpool_u' Hown_el Hclose Hpool'] Hpts
          · ipureintro; exact hjmp
          · isplitr [Hpool']
            · iunfold aeneasPolyFnSpec; iunfold aeneasSigFnSpec
              iexists res_val, retCur, ({} : DagWirePreds T GF Eff pc hvalid.ctx)
              isplitl [Hψ_res]; · iexact Hψ_res
              isplitl [Hpool_u']; · iexact Hpool_u'
              dsimp only [res_val]; rw [ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
              isplitl [Hown_el]
              · let a_assoc0 : hvalid.ctx.carrier (.traitType (.clause cid) aid) :=
                  cast (by rw [hsigOut]; exact hvalid.ctx.carrier_ref (.free 0) (.traitType (.clause cid) aid) .Mut) a_out0
                have h_rel_el : hvalid.bridge.rel (.traitType (.clause cid) aid) rw.H_T rw.hres_assoc
                    a_assoc0 (xs_hi[idx64.toNat]'hcond.2) := by
                  rw [rw.hrel_assoc]
                  have hc_eq :
                      cast (by
                          unfold PolyTyCtx.carrier
                          rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq,
                            ← mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals
                                hvalid.ctx.dicts hvalid.ctx.adtMap hnt0])
                        a_assoc0 =
                      cast hcar_tv0.symm (pair_l1.1[idx64.toNat]'(by rw [hlen_xs]; exact hcond.2)) := by
                    apply eq_of_heq; dsimp only [a_assoc0, a_out0]
                    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
                  rw [hc_eq]; exact hrel_get idx64.toNat (by rw [hlen_xs]; exact hcond.2) hcond.2
                iapply (slice_ownCallRet_ref_inner_mut_intro hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt info a_out0 rv b_ret (.traitType (.clause cid) aid) rw.H_T hb_assoc rw.hres_assoc
                  hsigOut rfl rfl v_i (xs_hi[idx64.toNat]'hcond.2) ⟨hrv, rfl, h_rel_el⟩)
                isplitr; · iexact Haddr_ret
                isplitl [Hown_el]; · iexact Hown_el
                rw [PlaceInboundsFor_sized rw.hlay_el]
                isplitr
                · ipureintro; exact vac_elemPlace_sizedBounds_of_header rw.H_T rw.hlay_el (hptr_al ptr cap len hex) idx64.toNat hpos_el hinb_el
                · iexact Hinb_el
              isplitl [Hclose]
              · unfold BackTupleSpec; rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
                unfold MainBackClosureSpec
                iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hwire Hwp_back
                have h_ret_mut : retCur.mutBinds (.free 0) = [b_ret] := by simp [retCur]
                have h_in_dir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
                  rw [hsigOut]; simp [SymTy.directMutSlotTysAt.eq_def]
                have h_in_proj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
                  rw [hsigOut]; simp [SymTy.projMutSlotTysAt.eq_def]
                have h_in_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                  rw [hno_ni]; rfl
                let a_in_assoc : hvalid.ctx.carrier (.traitType (.clause cid) aid) :=
                  cast (by rw [hmi]; rfl) a_in'
                irevert Hwire; rw [h_ret_mut, mem_unpackRightProd_singleton hvalid.ctx hmi a_in']; iintro Hwire
                icases (ownMainSlotTuple_direct_singleton_mp hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                  γt (.free 0) _ _ _ h_in_dir1 h_in_proj0 h_in_nest0 b_ret (.traitType (.clause cid) aid) a_in_assoc) $$
                  Hwire with Hmut_ret
                icases (vac_ownMutBindPlace_elim_inner hvalid.env hvalid.ctx hvalid.bridge γt b_ret
                  (.traitType (.clause cid) aid) rw.hres_assoc rfl a_in_assoc) $$
                  Hmut_ret with ⟨%v_in', %a'_hi, %hrel_a'_assoc, Hown_ret⟩
                have hrel_a' := (rw.hrel_assoc a_in_assoc a'_hi).mp hrel_a'_assoc
                ihave Hvec_new := Hclose $$ %a'_hi %v_in' Hown_ret
                have hcar_assoc : hvalid.ctx.carrier (.traitType (.clause cid) aid) = hvalid.ctx.tyCarriers ⟨0, hnt0⟩ := by
                  unfold PolyTyCtx.carrier; rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq]
                let a'_l1 : hvalid.ctx.tyCarriers ⟨0, hnt0⟩ := cast hcar_assoc a_in_assoc
                let next_l1_raw : List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩) := pair_l1.1.set idx64.toNat a'_l1
                let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier) :=
                  cast (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                    next_l1_raw
                have h_f2_ty :
                    BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                      hvalid.ctx.dicts info hvalid.ctx.adtMap =
                    (rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier) →
                      _root_.ITree.ITree (termE ⊕ₑ Eff)
                        (rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))) := by
                  dsimp only [BackClosureTuple]; rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                  simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
                have hcl_eq := slice_cast_closure1_app (Eff := Eff)
                  (A_in := rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (A_out := rightProdType ((mainOutSlotTysAt info (.free 0)).map hvalid.ctx.carrier))
                  (B_in := hvalid.ctx.tyCarriers ⟨0, hnt0⟩)
                  (B_out := List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩))
                  (F_back := BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals
                    hvalid.ctx.dicts info hvalid.ctx.adtMap)
                  h_bk_eq h_f2_ty
                  (by rw [hmi]; simp [rightProdType, hcar_assoc])
                  (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                  bk_fn a_in'
                have h_arg_cast : cast (by rw [hmi]; simp [rightProdType, hcar_assoc] :
                    (hvalid.ctx.tyCarriers ⟨0, hnt0⟩ = rightProdType ((mainInSlotTysAt info (.free 0)).map hvalid.ctx.carrier))).symm a_in' =
                    a'_l1 := by
                  apply eq_of_heq; dsimp only [a'_l1, a_in_assoc]
                  exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
                have hcl_eq' : (cast h_f2_ty bk_raw) a_in' = pure a_out := by
                  dsimp only [bk_raw]; rw [hcl_eq, h_arg_cast]; dsimp only [bk_fn]
                  exact slice_cast_itree_pure _
                    (by rw [hmo]; dsimp only [List.map, rightProdType, PolyTyCtx.carrier]; rw [hadt, hcar_er])
                    _ a_out (cast_heq _ _).symm
                irevert Hwp_back; rw [hcl_eq', wpWith_pure]; iintro Hwp_back
                imod Hwp_back with Hψ_back; imodintro
                iexists a_out
                isplitl [Hpool_b]; · iexact Hpool_b
                isplitr [Hψ_back]
                · rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq]
                  let x_vec' : hvalid.ctx.carrier vecTy := cast hcar_vec.symm next_l1_raw
                  let a_out_er : hvalid.ctx.carrier vecTy.eraseSlotTy :=
                    cast (hvalid.ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem vecTy)).symm x_vec'
                  have h_aout_eq : a_out = cast (by rw [hmo]; simp [rightProdType]) a_out_er := by
                    apply eq_of_heq; dsimp only [a_out, a_out_er, x_vec']
                    exact (cast_heq _ _).trans
                      ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
                  rw [h_aout_eq, mem_unpackRightProd_singleton_cast hvalid.ctx hmo a_out_er]
                  have hd1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.directMutSlotTysAt.eq_def, SymTy.directMutSlotTysAt.eq_def]; simp
                  have hp0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                    rw [hsigIn, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
                    rw [SymTy.projMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp
                  have hn0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                    rw [hno_ni]; rfl
                  have hno_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                      info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                    rw [hno_ni]; rfl
                  iapply (ownMainSlotTuple_direct_singleton_mpr hvalid.env hvalid.ctx hvalid.bridge opaqueSpec
                    γt (.free 0) _ _ _ _ _ hd1 hp0 hn0 (mem_projMutOrigAdtTysAt_flatMap_nil hp0) hno_orig
                    b vecTy.eraseSlotTy a_out_er
                    (({} : DagWirePreds T GF Eff pc hvalid.ctx).mainOutWire (.free 0))
                    (fun r => binds.shrBinds r ++ retCur.shrBinds r)
                    ({} : DagWirePreds T GF Eff pc hvalid.ctx).nestedInTicket)
                  let xs'_hi_raw : rw.H_vec.HiTy := cast hHi_vec.symm (xs_hi.set idx64.toNat a'_hi)
                  have Hvec_back :
                      (vecHiTyRelWithSem rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst).ownHiPlace γt b.place
                        (xs_hi.set idx64.toNat a'_hi) v_vec ⊢@{IProp GF}
                        rw.H_vec.ownHiPlace γt b.place xs'_hi_raw v_vec := by
                    have hc_set : cast (congrArg HiTyRel.HiTy rw.hH_vec) xs'_hi_raw = xs_hi.set idx64.toNat a'_hi := by
                      dsimp only [xs'_hi_raw]; rw [cast_cast]; exact eq_of_heq (cast_heq _ _)
                    rw [vac_ownHiPlace_congr_H rw.hH_vec, hc_set]
                  icases Hvec_back $$ Hvec_new with Hown_vec_new
                  have hrel_vec' : hvalid.bridge.rel vecTy rw.H_vec rw.hres_vec x_vec' xs'_hi_raw := by
                    refine (rw.hbr_vec x_vec' xs'_hi_raw).mpr ?_
                    have hc1 :
                        cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt0] using
                            hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) x_vec' =
                        xs_l1_tv.set idx64.toNat (cast hcar_tv0.symm a'_l1) := by
                      have hc_raw :
                          cast (by simpa [PolyTyCtx.carrier, hadt, mem_evalHiCarrier_typeVar_adt _ _ _ _ hnt0] using
                              hvec_car hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts) x_vec' =
                          cast (congrArg List hcar_tv0.symm) next_l1_raw := by
                        apply eq_of_heq; dsimp only [x_vec']
                        exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                      rw [hc_raw]; dsimp only [next_l1_raw, xs_l1_tv]
                      have h_map_set : ∀ {A B : Type} (h : A = B) (l : List A) (i : Nat) (x : A),
                          cast (congrArg List h) (l.set i x) = (cast (congrArg List h) l).set i (cast h x) := by
                        intro A B h l i x; subst h; rfl
                      exact h_map_set hcar_tv0.symm pair_l1.1 idx64.toNat a'_l1
                    have hc2 : cast (by rw [rw.hH_vec]; rfl) xs'_hi_raw = xs_hi.set idx64.toNat a'_hi := by
                      dsimp only [xs'_hi_raw]; rw [cast_cast, cast_eq]
                    have ha'_eq :
                        cast hcar_tv0.symm a'_l1 =
                        cast (by
                          unfold PolyTyCtx.carrier
                          rw [evalHiCarrier_traitType_clause_adt, rw.hOut_eq,
                            ← mem_evalHiCarrier_typeVar_adt hvalid.ctx.tyCarriers hvalid.ctx.constVals
                                hvalid.ctx.dicts hvalid.ctx.adtMap hnt0]) a_in_assoc := by
                      apply eq_of_heq; dsimp only [a'_l1]
                      exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
                    rw [hc1, hc2, ha'_eq]
                    exact forall2_rel_set hrel_xs_f2 idx64.toNat hrel_a'
                  iapply (ownMutBindPlace_restore_eraseCompat hvalid.env hvalid.ctx hvalid.bridge γt
                    vecTy rw.H_vec rw.hres_vec rw.her_vec b her_b hb_nb hal_b v_vec x_vec' xs'_hi_raw hrel_vec')
                  iframe Haddr_b Hown_vec_new Hinb_b
                · iexact Hψ_back
              · iapply (ShrReturnWands_of_noCompound binds retCur γt (by
                  intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp_eq))
                rw [hact]; iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
                iintro _; rw [hshr_eq]; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
            · iexact Hpool'
      · have h_ty_it :
            (clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid ×
              (clauseAssocCarrier hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts cid aid →
                _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩)))) =
            (if info.sig.hasNonStaticMutSignature then
              hvalid.ctx.carrier info.sig.output ×
              BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
            else hvalid.ctx.carrier info.sig.output) := by
          rw [hmut_true]; simp only [↓reduceIte]; rw [rw.hOut_eq, h_bk_eq, ← h_out_el]
        have hit_ab :
            (cast (mem_itree_returnAndBack_eq_of_hinf hvalid hinf hadt)
              (vecIndexViaSliceIndexMutPolyITreeModel info hinf vecTy cid aid hsig hinfo_eq hnb_vec hnt1 hvec_car
                hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
                (cast (mem_paramTuple_eq_of_hinf hvalid hinf hadt).symm binds.a_args))) =
              TermE.term .Abort := by
          unfold vecIndexViaSliceIndexMutPolyITreeModel; dsimp only
          by_cases hp_l1 : 0 < (hvalid.ctx.layouts ⟨0, hnt0⟩).size
          · have hnot_ix : ¬ ((cast rw.hT1_eq pair_l1.2).toNat < pair_l1.1.length) := fun hlt =>
              hcond ⟨by rw [← rw.hlay_ctx_sz]; exact hp_l1, by rw [← hlen_xs, hidx_eq]; exact hlt⟩
            simp only [hp_l1, ↓reduceIte]; rw [rw.hDict_mut pair_l1.2 pair_l1.1]
            unfold slice_index_mut_itree; rw [dite_eq_right hnot_ix, cast_cast, cast_cast]
            have h_ty0 :
                (hvalid.ctx.tyCarriers ⟨0, hnt0⟩ ×
                  (hvalid.ctx.tyCarriers ⟨0, hnt0⟩ → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (hvalid.ctx.tyCarriers ⟨0, hnt0⟩)))) =
                (if info.sig.hasNonStaticMutSignature then
                  hvalid.ctx.carrier info.sig.output ×
                  BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
                else hvalid.ctx.carrier info.sig.output) := by
              rw [hmut_true]; simp only [↓reduceIte]; rw [h_bk_eq, ← h_out_el]
            exact slice_cast_itree_abort _ h_ty0
          · simp only [hp_l1, ↓reduceIte]; rw [cast_cast]; exact slice_cast_itree_abort _ h_ty_it
        have he_hi : vec_index_mut_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64 = TermE.term .Abort := by
          simp only [vec_index_mut_itree, hcond, ↓reduceDIte]
        irevert Hwp; dsimp only; rw [hit_ab, wpWith_term_eq]; iintro Hterm
        imod Hterm with Hterm; imodintro
        have Hwp_ab_lem : TermPost .Abort ⊢@{IProp GF}
            wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree (Eff := Eff) rw.elemSz.bytesNat xs_hi idx64)
              (fun _ => iprop(⌜False⌝)) := by
          rw [he_hi, wpWith_term_eq]; iintro Ht; imodintro; iexact Ht
        ihave Hwp_ab := Hwp_ab_lem $$ Hterm
        ihave Hdm := Hcore $$ %b.place %xs_hi %v_vec %idx64 %(fun _ => iprop(⌜False⌝))
        iapply Hdm $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
          %callee_fr %ret_ptr %([p0, p1])
          %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee)),
             (.Int idx64.val, .Int (IntType.usizeTy T))])
          %callee_ret_ty [] [Hown_vec Hpool_u Hwp_ab Hpool] Hret Hargs Hdst [Hcont]
        · ipureintro; exact hp
        · isplitr [Hpool]
          · iunfold vecIndexMutSpec
            isplitr; · ipureintro; exact ⟨rfl, hmeta_b, hal_b, hnz_b⟩
            iframe Hpool_u Hown_vec Hinb_vec Hwp_ab
          · iexact Hpool
        · iintro %rv %cth %hjmp ⟨Hpost, _⟩ _
          iunfold vecIndexMutSpec at Hpost
          icases Hpost with ⟨%_, %_, %_, %_, %_, %_, _, _, _, _, %hf⟩; exact False.elim hf

/-- Package `<Vec<T0, T2> as IndexMut<T1>>::index_mut` (`Day09` `FD[24]`, `[P1-B151-1]`). -/
noncomputable def mkVecIndexMutViaSliceIndexExternFunCharon
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    (sglob : StaticGlobalEnv T GF Eff pc) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    (funId : FunDeclId) (fd : FunDecl) (hfind : krate.funDecls[funId]? = some (some fd))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64)
    (l1Env : CrateL1Env Eff krate fd adtMap aliasFuel := {})
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (vecTy : SymTy) (cid : TraitClauseId := 3) (aid : AssocTypeId := 0)
    (hsig : info.sig = vecIndexViaSliceIndexMutSig vecTy cid aid)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_vec : vecTy.hasBorrows = false) (hnt1 : 1 < fd.generics.numTypes)
    (hvec_car : ∀ tyC cV {lay} (d : TraitDictTuple Eff krate fd tyC cV lay),
      evalHiCarrier krate fd tyC cV d vecTy adtMap = List (tyC ⟨0, Nat.lt_trans Nat.zero_lt_one hnt1⟩))
    (hCore :
      sglob.inv ∗ □ ▷ CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
        ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
          (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
          (fnName : FnName) (mfn : MiniRust.Function)
          (rw : VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn),
          ⌜tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName ∧
            pc.env.prog.functions.get fnName = some mfn⌝ -∗
          ∀ (p_v : MrPlace) (xs : List rw.H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
            (Ψ : (rw.H_T.HiTy × (rw.H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List rw.H_T.HiTy))) → IProp GF),
            lfn_wp pc TermPost mfn (vecIndexMutSpec rw.H_T rw.elemSz rw.elemAl rw.vecSem rw.br rw.hZst
              (.Ref .Mutable rw.H_vec.semInterp.resolvedTy.pointee) ((Target.ptrSize T).mulNat 3)
              MSpecs TermPost p_v xs v_vec idx Ψ))
    (hResolved :
      ∀ (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
        (_hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = adtMap)
        (fnName : FnName) (mfn : MiniRust.Function),
        tbl.fnOfKey { funId := funId, env := hvalid.hκ.monoEnv } = some fnName →
        pc.env.prog.functions.get fnName = some mfn →
        VecIndexViaSliceIndexInstResolved hptr8 vecTy cid aid hnt1 hvec_car hvalid hadt mfn) :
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
  fModel    := vecIndexViaSliceIndexMutPolyITreeModel info hinf vecTy cid aid hsig hinfo_eq hnb_vec hnt1 hvec_car
  hSound    := by
    iintro ⟨#Hsglob, #Hspecs⟩ %hvalid %hinst %hadt %fnName %mfn %binds ⟨%hkey, %hfn⟩
    let rw := hResolved hvalid hinst hadt fnName mfn hkey hfn
    iapply (vecIndexMutViaSliceIndex_aeneasPolyFnSpec_of_core hptr8 MSpecs TermPost hvalid info hinf
      vecTy cid aid hsig hinfo_eq hnb_vec hnt1 hadt hvec_car binds mfn rw fnEnv.opaqueSpec)
    iapply hCore $$ [Hsglob Hspecs] %hvalid %hinst %hadt %fnName %mfn %rw []
    · isplitr; · iexact Hsglob
      iexact Hspecs
    · ipureintro; exact ⟨hkey, hfn⟩

end VecIndexViaSliceIndexSection

/-! ## Section 4: Silent Kernel Sanity Canaries (`0` banned tokens) -/

section VecAndSliceAocCanaries

private example :
    usizeSliceIndexShrSig.hasNonStaticMutSignature = false ∧
    usizeSliceIndexMutSig.hasNonStaticMutSignature = true ∧
    (vecIndexViaSliceIndexShrSig (.typeVar 0) 3 0).hasNonStaticMutSignature = false ∧
    (vecIndexViaSliceIndexMutSig (.typeVar 0) 3 0).hasNonStaticMutSignature = true :=
  ⟨usizeSliceIndexShrSig_hasNonStaticMut,
   usizeSliceIndexMutSig_hasNonStaticMut,
   vecIndexViaSliceIndexShrSig_hasNonStaticMut (.typeVar 0) 3 0 (by rw [SymTy.hasBorrows.eq_def]),
   vecIndexViaSliceIndexMutSig_hasNonStaticMut (.typeVar 0) 3 0⟩

private example {Eff : _root_.ITree.Effect.{0}} :
    vec_pop_carrier_itree (Eff := Eff) optionToCrateOption ([10, 20] : List Nat) =
      Pure.pure (optionToCrateOption (some 20), [10]) :=
  vec_pop_carrier_itree_snoc optionToCrateOption [10] 20

end VecAndSliceAocCanaries

end Aeneas.Stdlib
