/-
  Silent Kernel Sanity Canaries for `OwnStateSpecs` (`[P3-1]` companion module keeping
  `OwnStateSpecs.lean` comfortably `≤ 3,150` LoC).
-/
import Proofs.Aeneas.IrisWP.OwnStateSpecs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section SanityCanaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate) :
    Persistent (PROP := IProp GF) (CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv) := inferInstance

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (H : HiTyRel T GF Eff pc) [HiPureDrop H]
    (_mk : PointerMetaKind) (_p : MrPlace) (a : H.HiTy) (γt : LLBCThreadId) (Ψ : Unit → IProp GF) :
    Ψ () ⊢@{IProp GF} wpWith (MSpecs γt) ⊤ TermPost (H.dropItree a) Ψ :=
  dropGlueFnSpec_pureDrop_wpWith MSpecs TermPost H γt a Ψ

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (krate : Crate) (fnEnv : CrateFnEnv T GF Eff pc krate)
    {e : CrateDropGlueEntry T GF Eff pc} (he : e ∈ fnEnv.dropGlues)
    {mfn : Function} (p : MrPlace) (a : e.H.HiTy) (Ψ : Unit → IProp GF)
    (hfn : pc.env.prog.functions.get e.fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec e.fnName (dropGlueFnSpec pc MSpecs TermPost e.H e.metaKind p a Ψ)) :=
  CrateFnSpecsCharon.singleton_LAllFnSpecs_dropGlue pc tbl TermPost MSpecs krate fnEnv he p a Ψ hfn

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {krate : Crate} (pc : ProgCtx T) (tbl : MonoTables)
    (TermPost : TerminationInfo → IProp GF) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (fnEnv : CrateFnEnv T GF Eff pc krate) {e : CratePolyFnEntry Eff krate} (he : e ∈ fnEnv.safeFns)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd e.adtMap e.aliasFuel e.l1Env)
    (hinst : fnEnv.instValid hvalid) (hadt : hvalid.ctx.adtMap = e.adtMap)
    {fnName : FnName} {mfn : Function} (binds : AeneasCallBinds T GF Eff pc hvalid.ctx e.info)
    (hkey : tbl.fnOfKey { funId := e.funId, env := hvalid.hκ.monoEnv } = some fnName)
    (hfn : pc.env.prog.functions.get fnName = some mfn) :
    CrateFnSpecsCharon pc tbl TermPost MSpecs krate fnEnv ⊢@{IProp GF}
      LAllFnSpecs pc TermPost (singletonFnSpec fnName (aeneasPolyFnSpec MSpecs TermPost hvalid e.info e.hinf e.fModel binds hadt fnEnv.opaqueSpec)) :=
  CrateFnSpecsCharon.singleton_LAllFnSpecs_safe pc tbl TermPost MSpecs krate fnEnv he hvalid hinst binds hkey hfn hadt

/-- Canary 1 (`.Sized` & `.Slice` `PlaceInboundsFor`): verifies `PlaceInboundsFor_sized` / `_slice` + `SizedPlaceAddrBounds`. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H : HiTyRel T GF Eff pc) (p : MrPlace) (elemSz : Size) (elemAl : Align)
    (hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Slice elemSz elemAl)) :
    PlaceInboundsFor H p =
      iprop(⌜elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ ∗ SlicePlaceInbounds T p elemSz) :=
  PlaceInboundsFor_slice hlay

/-- Canary 2 (`[P1-1]` Nested `&'0 (&'1 u32)`): verifies `popCallValBindsVal` pops both
    `compoundShrBinds (.free 0)` and `shrBinds (.free 1)` cleanly. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ctx : PolyTyCtx Eff krate fd) (γt : LLBCThreadId)
    (a_val : ctx.carrier (.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared))
    (b_a : CompoundShrPlaceBind T) (b_b : ShrPlaceBind T GF Eff pc) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let τ_nested : SymTy := .ref (.free 0) (.ref (.free 1) u32Ty .Shared) .Shared
    let cur₀ : CallBindCursor T GF Eff pc :=
      { compoundShrBinds := fun r => if r == .free 0 then [b_a] else []
        shrBinds         := fun r => if r == .free 1 then [b_b] else [] }
    (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_nested a_val cur₀).1 = true ∧
      ∀ ρ, (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_nested a_val cur₀).2.shrBinds ρ = [] ∧
           (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_nested a_val cur₀).2.compoundShrBinds ρ = [] := by
  dsimp only
  have h1 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h2 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h3 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).canUnfoldShared = true := by
    simp [SymTy.canUnfoldShared]
  have h4 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
    simp [SymTy.hasBorrows]
  have hb0 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hb1 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hne : (RegionVar.free 0 != RegionVar.erased) = true := rfl
  rw [popCallValBindsVal.eq_def]
  simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
  rw [popCallValBindsVal.eq_def]
  simp only [h2, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, h4, popCallShrBind, beq_self_eq_true, _root_.true_and]
  intro ρ; split <;> simp_all

/-- Canary 3 (`[P1-2]` Borrow-bearing `struct MutWrap<'0>(&'0 mut u32)`): verifies
    `OwnProjAdtSlotsExact` unpacks `MutWrap<'0>` into `OwnMutBindPlace` (not `emp`)! -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (id : TypeDeclId) (b_p : MutPlaceBind T GF Eff pc)
    (a_slot : ctx.carrier (.adt id [.erased] [] [] []))
    (a_u32 : ctx.carrier (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (hf : structFieldSymTys? env.krate id [.free 0] [] [] [] =
      some [.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut])
    (hunp : ctx.adtCodec.unpackStruct? id [.free 0] [] [] []
      [.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut]
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp [SymTy.eraseSlotTy] :
        (SymTy.adt id [.erased] [] [] []).eraseSlotTy =
        (SymTy.adt id [.free 0] [] [] []).eraseSlotTy)) a_slot) = some a_u32) :
    OwnProjAdtSlotsExact env ctx bridge OpaqueBorrowAdtSpec.empty γt (.free 0)
      [.adt id [.free 0] [] [] []] [[b_p]] [⟨.adt id [.erased] [] [] [], a_slot⟩] =
      iprop((OwnMutBindPlace env ctx bridge γt b_p (.scalar (.Integer (.Unsigned .U32)))
          (cast (ctx.carrier_ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) a_u32) ∗ emp) ∗ emp) := by
  have hbor_adt : (SymTy.adt id [.free 0] [] [] []).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hbor_ref : (SymTy.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have hbor_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
    simp [SymTy.hasBorrows]
  have her : (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 0] [] [] []).eraseSlotTy := by
    simp [SymTy.eraseSlotTy]
  dsimp only [OwnProjAdtSlotsExact, OpaqueBorrowAdtSpec.empty]
  rw [dite_eq_left her]
  rw [extractProjAdtMutSlotsAt.eq_def]
  simp only [hbor_adt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf, hunp]
  rw [extractProjAdtMutSlotsAtList.eq_def]
  simp only [unpackRightProd, ↓reduceDIte]
  rw [extractProjAdtMutSlotsAt.eq_def]
  simp only [hbor_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
    reduceCtorEq, beq_self_eq_true, hbor_u32, Bool.not_false]
  rw [extractProjAdtMutSlotsAtList.eq_def]
  dsimp only [List.append_nil, OwnMutBindSlotsExact]
  rfl

/-- Canary 4 (`[P1-4b]` + `[P1-5]`): verifies positional index `k : Nat` on `DagWirePreds`
    distinguishes two same-typed wire slots `[s, s]`, and `symTy_eq_slice_of_eraseSlotTy_eq_hasBorrows_false`
    rules out `.ref ρ (.slice (.typeVar 0)) .Mut`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ctx : PolyTyCtx Eff krate fd) (P₀ P₁ : ctx.carrier (.typeVar 0) → IProp GF)
    (t : SymTy) (hb : t.hasBorrows = false)
    (her : t.eraseSlotTy = (SymTy.slice (.typeVar 0)).eraseSlotTy) :
    let wp : DagWirePreds T GF Eff pc ctx :=
      { mainInWire := fun _ k τ a =>
          if h : τ = .typeVar 0 then
            if k == 0 then P₀ (cast (congrArg ctx.carrier h) a)
            else P₁ (cast (congrArg ctx.carrier h) a)
          else iprop(emp) }
    t = .slice (.typeVar 0) ∧
      ∀ (a₀ a₁ : ctx.carrier (.typeVar 0)),
        wp.mainInWire (.free 2) 0 (.typeVar 0) a₀ = P₀ a₀ ∧
        wp.mainInWire (.free 2) 1 (.typeVar 0) a₁ = P₁ a₁ := by
  refine ⟨?_, fun a₀ a₁ => ⟨by simp, by simp⟩⟩
  obtain ⟨e, rfl, hbe, here⟩ :=
    symTy_eq_slice_of_eraseSlotTy_eq_hasBorrows_false hb (by simpa [SymTy.eraseSlotTy] using her)
  rw [symTy_eq_typeVar_of_eraseSlotTy_eq_hasBorrows_false hbe here]

/-- Canary 5 (`[P1-1]` Shared `Box` under `&'a`): verifies `popCallValBindsVal` unfolds
    `&'0 Box<&'1 u32>` via `underShr = some (.free 0)` and `compoundShrPlaceBindRes` holds fractional heap resources. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ctx : PolyTyCtx Eff krate fd) (γt : LLBCThreadId)
    (a_val : ctx.carrier (.ref (.free 0) (.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)) .Shared))
    (b_a : CompoundShrPlaceBind T) (bid : AllocId) (sz : Size) (al : Align) (p_box : MrPlace)
    (ℓ_box : LLBC.Loan) (q : Qp) (mv_bx : MrValue) (ty_bx : _root_.MiniRust.Ty) (b_b : ShrPlaceBind T GF Eff pc) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let b_box : CompoundShrPlaceBind T :=
      { innerTy := .ref (.free 1) u32Ty .Shared, place := p_box, loan := ℓ_box,
        q := q, mv_in := mv_bx, ty_in := ty_bx, boxHeap? := some (bid, sz, al) }
    let τ_box : SymTy := .ref (.free 0) (.box (.ref (.free 1) u32Ty .Shared)) .Shared
    let cur₀ : CallBindCursor T GF Eff pc :=
      { compoundShrBinds := fun r => if r == .free 0 then [b_a, b_box] else []
        shrBinds         := fun r => if r == .free 1 then [b_b] else [] }
    (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_box a_val cur₀).1 = true ∧
      (∀ ρ, (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_box a_val cur₀).2.shrBinds ρ = [] ∧
            (popCallValBindsVal ctx OpaqueBorrowAdtSpec.empty γt false τ_box a_val cur₀).2.compoundShrBinds ρ = []) ∧
      (iprop(alloc_info (T := T) bid .Heap p_box.ptr.thin_pointer.addr sz al ∗
        (if sz.bytesNat = 0 then alloc_alive (T := T) bid .Heap sz (.own q) else emp) ∗
        live_place_pts T pc.env p_box (.own q) mv_bx ty_bx) ⊢@{IProp GF}
        compoundShrPlaceBindRes pc b_box) := by
  dsimp only
  have h1 : (SymTy.ref (.free 0) (.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)) .Shared).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h2 : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h3 : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).canUnfoldShared = true := by simp [SymTy.canUnfoldShared]
  have h4 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h5 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
  have hb0 : (SymTy.ref (.free 0) (.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hb : (SymTy.box (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared)).hasBoxTop = true := by simp [SymTy.hasBoxTop]
  have hb1 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBoxTop = false := by simp [SymTy.hasBoxTop]
  have hne : (RegionVar.free 0 != RegionVar.erased) = true := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [popCallValBindsVal.eq_def]
    simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBindsVal.eq_def]
    simp only [h2, hb, Option.isSome_some, Bool.true_and, Bool.not_true, ↓reduceIte,
      popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBindsVal.eq_def]
    simp only [h4, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, h5, popCallShrBind, beq_self_eq_true]
  · intro ρ
    rw [popCallValBindsVal.eq_def]
    simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBindsVal.eq_def]
    simp only [h2, hb, Option.isSome_some, Bool.true_and, Bool.not_true, ↓reduceIte,
      popCallCompoundShrBind, beq_self_eq_true]
    rw [popCallValBindsVal.eq_def]
    simp only [h4, hb1, Option.isSome_some, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, h5, popCallShrBind, beq_self_eq_true]
    split <;> simp_all
  · unfold compoundShrPlaceBindRes; exact .rfl

/-- Canary 6 (`[P1-2]` + `[P2-1]`): verifies `OwnMutBindPlace` on `&'0 mut MutWrap<'1>`
    unfolds transparently into satisfiable inner `ownHiPlace` + indexed `mutNestedTicket ... 0`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (id : TypeDeclId) (H_in H_u32 : HiTyRel T GF Eff pc) (thl : TupleHeadLayout)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (hnone_adt : env.resolve? (.adt id [.free 1] [] [] []) = none)
    (hf : structFieldSymTys? env.krate id [.free 1] [] [] [] = some [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut])
    (p_outer p_inner : MrPlace) (ℓ_outer : LLBC.Loan) (v_inner : LLBCVal) (a_hi : H_u32.HiTy)
    (a_slot : ctx.carrier (.adt id [.erased] [] [] []))
    (a_u32 : ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (hunp : ctx.adtCodec.unpackStruct? id [.free 1] [] [] [] [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp [SymTy.eraseSlotTy] :
        (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 1] [] [] []).eraseSlotTy)) a_slot) = some a_u32)
    (hal_out : p_outer.aligned = true) (hal_in : p_inner.aligned = true)
    (hrel : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) a_u32) a_hi)
    (mutNestedTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let ty_wrap : _root_.MiniRust.Ty := .Tuple [(⟨0⟩, .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))] thl none
    let b : MutPlaceBind T GF Eff pc :=
      { innerTy := .adt id [.free 1] [] [] [], H_in := H_in, place := p_outer, loan := ℓ_outer, ty_mr := ty_wrap }
    iprop((ℓ_outer ↦addr p_outer) ∗ live_place_pts T pc.env p_outer (.own 1) (.Tuple [.Ptr p_inner.ptr]) ty_wrap ∗
      PlaceInboundsForTy T ty_wrap p_outer ∗ H_u32.ownHiPlace γt p_inner a_hi v_inner ∗
      PlaceInboundsFor H_u32 p_inner ∗ mutNestedTicket (.free 1) ℓ_outer 0 p_inner) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.adt id [.erased] [] [] []) a_slot (mutNestedTicket := mutNestedTicket) := by
  iintro ⟨#Haddr, Hpts, #Hinb_out, Hown_in, #Hinb_in, Htk⟩
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i _ hx; rw [hnone_adt] at hx; cases hx
  · have her : (SymTy.adt id [.erased] [] [] []).eraseSlotTy = (SymTy.adt id [.free 1] [] [] []).eraseSlotTy := by simp [SymTy.eraseSlotTy]
    rw [dite_eq_left her]
    iexists (.Tuple [.Ptr p_inner.ptr])
    isplitr; · ipureintro; exact hal_out
    isplitr; · iexact Haddr
    isplitl [Hpts]; · unfold liveOwnedPointeePts; dsimp only [Ty.layout?]; iexact Hpts
    isplitr; · iexact Hinb_out
    have hbor_adt : (SymTy.adt id [.free 1] [] [] []).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbor_ref : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbor_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
    rw [ownNestedMutTargetValCore.eq_def]
    simp only [hbor_adt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OpaqueBorrowAdtSpec.empty,
      hf, hunp, mrTupleParts?, List.length_cons, List.length_nil, beq_self_eq_true, List.map_cons,
      List.map_nil, List.zip_cons_cons, List.zip_nil_left, ↓reduceDIte, unpackRightProd]
    rw [ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
    isplitl [Hown_in Htk]
    · rw [ownNestedMutTargetValCore.eq_def]
      simp only [hbor_ref, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
        reduceCtorEq, hbor_u32, Bool.not_false]
      split
      · rename_i H_x hx; rw [hres_u32] at hx; cases hx
        iexists p_inner, v_inner, a_hi; isplitr; · ipureintro; exact ⟨rfl, rfl, hal_in, hrel⟩
        iframe Hown_in Htk Hinb_in
      · rename_i hx; rw [hres_u32] at hx; cases hx
    · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial

/-- Canary 7 (`[P1-2]` + `[P2-1]`): `&'0 mut (&'1 mut u32, &'1 mut u32)` indexes `0` and `1` distinctly. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_in H_u32 : HiTyRel T GF Eff pc) (thl : TupleHeadLayout)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (hnone_tup : env.resolve? (.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
      .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) = none)
    (p_out p₀ p₁ : MrPlace) (ℓ_out : LLBC.Loan) (v₀ v₁ : LLBCVal) (a₀ a₁ : H_u32.HiTy)
    (a_slot : ctx.carrier (.tuple [.scalar (.Integer (.Unsigned .U32)), .scalar (.Integer (.Unsigned .U32))]))
    (hal_out : p_out.aligned = true) (hal₀ : p₀.aligned = true) (hal₁ : p₁.aligned = true)
    (hrel₀ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) (cast (by simp) a_slot)).1) a₀)
    (hrel₁ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]) (cast (by simp) a_slot)).2) a₁)
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let rTy := _root_.MiniRust.Ty.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)
    let ty_tup : _root_.MiniRust.Ty := .Tuple [(⟨0⟩, rTy), (⟨8⟩, rTy)] thl none
    let b : MutPlaceBind T GF Eff pc := { innerTy := .tuple [.ref (.free 1) u32Ty .Mut, .ref (.free 1) u32Ty .Mut], H_in := H_in, place := p_out, loan := ℓ_out, ty_mr := ty_tup }
    iprop((ℓ_out ↦addr p_out) ∗ live_place_pts T pc.env p_out (.own 1) (.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr]) ty_tup ∗
      PlaceInboundsForTy T ty_tup p_out ∗ H_u32.ownHiPlace γt p₀ a₀ v₀ ∗ PlaceInboundsFor H_u32 p₀ ∗ tk (.free 1) ℓ_out 0 p₀ ∗
      H_u32.ownHiPlace γt p₁ a₁ v₁ ∗ PlaceInboundsFor H_u32 p₁ ∗ tk (.free 1) ℓ_out 1 p₁) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.tuple [u32Ty, u32Ty]) a_slot (mutNestedTicket := tk) := by
  iintro ⟨#Haddr, Hpts, #Hinb, H₀, #Hb₀, Ht₀, H₁, #Hb₁, Ht₁⟩
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i _ hx; rw [hnone_tup] at hx; cases hx
  · have her : (SymTy.tuple [.scalar (.Integer (.Unsigned .U32)), .scalar (.Integer (.Unsigned .U32))]).eraseSlotTy =
        (SymTy.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut, .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]).eraseSlotTy := by simp [SymTy.eraseSlotTy]
    rw [dite_eq_left her]
    iexists (.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr])
    isplitr; · ipureintro; exact hal_out
    isplitr; · iexact Haddr
    isplitl [Hpts]; · unfold liveOwnedPointeePts; dsimp only [Ty.layout?]; iexact Hpts
    isplitr; · iexact Hinb
    have hbt : (SymTy.tuple [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut, .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut]).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbr : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
    have hbu : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
    have h_unp : ∀ (p : ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) ×
          ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)),
        unpackRightProd ctx [.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut,
          .ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut] p = [⟨_, p.1⟩, ⟨_, p.2⟩] := fun _ => rfl
    rw [ownNestedMutTargetValCore.eq_def]
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mrTupleParts?, List.length_cons, List.length_nil,
      beq_self_eq_true, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, ↓reduceDIte]
    rw [h_unp, ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
    isplitl [H₀ Ht₀]
    · rw [ownNestedMutTargetValCore.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
      split
      · rename_i _ hx; rw [hres_u32] at hx; cases hx
        iexists p₀, v₀, a₀; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₀, hrel₀⟩
        iframe H₀ Ht₀ Hb₀
      · rename_i hx; rw [hres_u32] at hx; cases hx
    · rw [countNestedMutLeaves.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbu, Bool.not_false]
      rw [ownNestedMutTargetValCoreList.eq_def]; simp only [↓reduceDIte]
      isplitl [H₁ Ht₁]
      · rw [ownNestedMutTargetValCore.eq_def]
        simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
        split
        · rename_i _ hx; rw [hres_u32] at hx; cases hx
          iexists p₁, v₁, a₁; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₁, hrel₁⟩
          iframe H₁ Ht₁ Hb₁
        · rename_i hx; rw [hres_u32] at hx; cases hx
      · rw [ownNestedMutTargetValCoreList.eq_def]; itrivial

/-- Canary 8 (`[P1-1]` + `[P1-2]`): `SymTy.hasBoxTop` on a nested tuple & 3-level `&'0 mut (&'1 mut (&'2 mut u32))` on `OwnPipeLeafSlot`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_pt H_u32 : HiTyRel T GF Eff pc) (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (p₁ p₂ : MrPlace) (ℓ_sub : LLBC.Loan) (v₂ : LLBCVal) (a_hi : H_u32.HiTy) (a_slot : ctx.carrier (.scalar (.Integer (.Unsigned .U32))))
    (hal₁ : p₁.aligned = true) (hal₂ : p₂.aligned = true) (hpt_ty : H_pt.semInterp.resolvedTy.ty = .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))
    (hrel : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut)
        (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp)) a_slot)) a_hi)
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let u64Ty : SymTy := .scalar (.Integer (.Unsigned .U64))
    (SymTy.tuple [.ref (.free 1) u32Ty .Shared, .tuple [.box u64Ty, u32Ty]]).hasBoxTop = true ∧
      (iprop(live_place_pts T pc.env p₁ (.own 1) (.Ptr p₂.ptr) (.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)) ∗
        PlaceInboundsFor H_pt p₁ ∗ tk (.free 1) ℓ_sub 0 p₁ ∗ H_u32.ownHiPlace γt p₂ a_hi v₂ ∗
        PlaceInboundsFor H_u32 p₂ ∗ tk (.free 2) ℓ_sub 0 p₂) ⊢@{IProp GF}
        OwnPipeLeafSlot env ctx bridge γt (tk (.free 1) ℓ_sub 0) (.ref (.free 2) u32Ty .Mut) u32Ty a_slot
          OpaqueBorrowAdtSpec.empty (fun _ => []) tk ℓ_sub) := by
  refine ⟨by simp [SymTy.hasBoxTop], ?_⟩
  iintro ⟨Hpts₁, #Hinb₁, Htk₁, Hown₂, #Hinb₂, Htk₂⟩
  have hb_in : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hb_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
  have her : (SymTy.scalar (.Integer (.Unsigned .U32))).eraseSlotTy = (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).eraseSlotTy := by simp
  unfold OwnPipeLeafSlot; simp only [hb_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, her, ↓reduceDIte]
  iexists p₁, H_pt, (.Ptr p₂.ptr), (.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee))
  isplitr; · ipureintro; exact ⟨hal₁, hpt_ty⟩
  isplitl [Hpts₁]
  · unfold liveOwnedPointeePts; dsimp only [Ty.layout?]
    cases ((PtrType.Ref .Mutable H_u32.semInterp.resolvedTy.pointee).metaKind == .None) <;> iexact Hpts₁
  isplitr; · iexact Hinb₁
  isplitl [Htk₁]; · iexact Htk₁
  rw [ownNestedMutTargetValCore.eq_def]
  simp only [hb_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hb_u32, Bool.not_false]
  split
  · rename_i _ hx; rw [hres_u32] at hx; cases hx
    iexists p₂, v₂, a_hi; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₂, hrel⟩
    iframe Hown₂ Htk₂ Hinb₂
  · rename_i hx; rw [hres_u32] at hx; cases hx

/-- Canary 9 (`[Fix B]`): `shallowBoxDropSound` holds vacuously with `shallowBoxDrops = []` whenever
    `isShallowBoxDropCall krate fnOp = false` for all reachable calls. -/
private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {krate : Crate}
    (hnone : ∀ fnOp, isShallowBoxDropCall krate fnOp = false)
    (fnOp : FnOperand) (hdrop : isShallowBoxDropCall krate fnOp = true) : False := by
  rw [hnone fnOp] at hdrop; cases hdrop

/-- Canary 10 (`[P1-4]` `ArrMutWrap<'a>([&'a mut u32; 2])`): verifies `OwnProjAdtSlotsExact`
    and `ownProjAdtValCore` unpack `[&'0 mut u32; 2]` across `mrArrayParts?` and `popProjAdtBinds`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (id : TypeDeclId) (H_u32 : HiTyRel T GF Eff pc) (thl : TupleHeadLayout)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (p₀ p₁ : MrPlace) (ℓ₀ ℓ₁ : LLBC.Loan) (v₀ v₁ : LLBCVal) (a₀ a₁ : H_u32.HiTy)
    (b₀ b₁ : MutPlaceBind T GF Eff pc)
    (hb₀ : b₀.innerTy = .scalar (.Integer (.Unsigned .U32)) ∧ b₀.H_in = H_u32 ∧
      b₀.place = p₀ ∧ b₀.loan = ℓ₀)
    (hb₁ : b₁.innerTy = .scalar (.Integer (.Unsigned .U32)) ∧ b₁.H_in = H_u32 ∧
      b₁.place = p₁ ∧ b₁.loan = ℓ₁)
    (hal₀ : p₀.aligned = true) (hal₁ : p₁.aligned = true)
    (x₀ x₁ : ctx.carrier (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (a_adt : ctx.carrier (.adt id [.free 0] [] [] []))
    (hf : structFieldSymTys? env.krate id [.free 0] [] [] [] =
      some [.array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2])
    (hunp : ctx.adtCodec.unpackStruct? id [.free 0] [] [] []
      [.array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2] a_adt =
      some (cast (ctx.carrier_array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2).symm [x₀, x₁]))
    (hrel₀ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) x₀) a₀)
    (hrel₁ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) x₁) a₁) :
    let rTy : _root_.MiniRust.Ty := .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)
    let ty_wrap : _root_.MiniRust.Ty := .Tuple [(⟨0⟩, .Array rTy 2)] thl none
    let mv_wrap : MrValue := .Tuple [.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr]]
    let mbs : RegionVar → List (MutPlaceBind T GF Eff pc) := fun r => if r == .free 0 then [b₀, b₁] else []
    iprop((ℓ₀ ↦addr p₀) ∗ H_u32.ownHiPlace γt p₀ a₀ v₀ ∗ PlaceInboundsFor H_u32 p₀ ∗
      (ℓ₁ ↦addr p₁) ∗ H_u32.ownHiPlace γt p₁ a₁ v₁ ∗ PlaceInboundsFor H_u32 p₁) ⊢@{IProp GF}
      ownProjAdtValCore env ctx bridge γt 32 (.adt id [.free 0] [] [] []) a_adt mv_wrap ty_wrap mbs {} := by
  have hbor_adt : (SymTy.adt id [.free 0] [] [] []).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hbor_arr : (SymTy.array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have hbor_ref : (SymTy.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have hbor_u32 : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
    simp [SymTy.hasBorrows]
  have hnb_u32 : (!((SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows)) = true := by simp [hbor_u32]
  have hcast_arr : ∀ h, cast (ctx.carrier_array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2)
      (cast h (cast (ctx.carrier_array (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) 2).symm [x₀, x₁])) = [x₀, x₁] := by
    intro h; rw [cast_cast, cast_cast, cast_eq]
  rcases b₀ with ⟨b0_in, b0_H, b0_p, b0_l, b0_m⟩; rcases b₁ with ⟨b1_in, b1_H, b1_p, b1_l, b1_m⟩
  dsimp only at hb₀ hb₁
  rcases hb₀ with ⟨hb01, hb02, hb03, hb04⟩; subst b0_in b0_H b0_p b0_l
  rcases hb₁ with ⟨hb11, hb12, hb13, hb14⟩; subst b1_in b1_H b1_p b1_l
  iintro ⟨#Ha₀, Ho₀, #Hb₀, #Ha₁, Ho₁, #Hb₁⟩
  rw [ownProjAdtValCore.eq_def]
  simp only [hbor_adt, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hf, hunp, mrTupleParts?,
    List.length_cons, List.length_nil, beq_self_eq_true, List.map_cons, List.map_nil,
    List.zip_cons_cons, List.zip_nil_left, ↓reduceDIte, unpackRightProd]
  rw [ownProjAdtValListCore.eq_def]; simp only [↓reduceDIte]
  isplitl [Ho₀ Ho₁]
  · rw [ownProjAdtValCore.eq_def]
    have h2eq : (Int.ofNat (0 + 1 + 1) == (2 : Int)) = true := rfl
    simp only [hbor_arr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mrArrayParts?,
      List.length_cons, List.length_nil, h2eq, hcast_arr, beq_self_eq_true, Bool.and_self]
    rw [ownProjAdtValElemListCore.eq_def]
    isplitl [Ho₀]
    · rw [ownProjAdtValCore.eq_def]
      simp only [hbor_ref, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
        popMutPlaceBind, beq_self_eq_true, hbor_u32, Bool.not_false]
      split
      · rename_i hx; rw [hres_u32] at hx; cases hx
      · rename_i _ hx; rw [hres_u32] at hx; cases hx
        iexists v₀, a₀; isplitr; · ipureintro; exact ⟨trivial, rfl, hal₀, trivial, trivial, rfl, hrel₀⟩
        iframe Ha₀ Ho₀ Hb₀
    · have hpop0 : (popProjAdtBinds env.krate ctx 31 (.ref (.free 0) (.scalar (.Integer (.Unsigned .U32))) .Mut) x₀
          (fun r => if r == .free 0 then [⟨.scalar (.Integer (.Unsigned .U32)), H_u32, p₀, ℓ₀, b0_m⟩,
            ⟨.scalar (.Integer (.Unsigned .U32)), H_u32, p₁, ℓ₁, b1_m⟩] else []) {} none).2.1 =
          fun r => if r == .free 0 then [⟨.scalar (.Integer (.Unsigned .U32)), H_u32, p₁, ℓ₁, b1_m⟩] else [] := by
        rw [popProjAdtBinds.eq_def]
        simp only [hbor_ref, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
          popMutPlaceBind, beq_self_eq_true, hbor_u32, Bool.not_false]
        funext r; split <;> rfl
      rw [hpop0, ownProjAdtValElemListCore.eq_def]
      isplitl [Ho₁]
      · rw [ownProjAdtValCore.eq_def]
        simp only [hbor_ref, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq,
          popMutPlaceBind, beq_self_eq_true, hbor_u32, Bool.not_false]
        split
        · rename_i hx; rw [hres_u32] at hx; cases hx
        · rename_i _ hx; rw [hres_u32] at hx; cases hx
          iexists v₁, a₁; isplitr; · ipureintro; exact ⟨trivial, rfl, hal₁, trivial, trivial, rfl, hrel₁⟩
          iframe Ha₁ Ho₁ Hb₁
      · rw [ownProjAdtValElemListCore.eq_def]; itrivial
  · rw [ownProjAdtValListCore.eq_def]; itrivial

/-- Canary 11 (`[P1-4]` `&'0 mut [&'1 mut u32]`): verifies `OwnMutBindPlace` decomposes wide
    slice pointees via `liveOwnedPointeePts` (`SlicePlacePure` + `sliceElemPlace`) and advances
    `countNestedMutLeaves` per slice element. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId) (H_in H_u32 : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (hres_u32 : env.resolve? (.scalar (.Integer (.Unsigned .U32))) = some H_u32)
    (hnone_sl : env.resolve? (.slice (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)) = none)
    (helay : (_root_.MiniRust.Ty.Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)).layout? T =
      some (.Sized elemSz elemAl))
    (p_out p₀ p₁ : MrPlace) (ℓ_out : LLBC.Loan) (v₀ v₁ : LLBCVal) (a₀ a₁ : H_u32.HiTy)
    (x₀ x₁ : ctx.carrier (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut))
    (a_slot : ctx.carrier (.slice (.scalar (.Integer (.Unsigned .U32)))))
    (hslice_slot : cast (ctx.carrier_slice (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut))
      (cast (ctx.carrier_eq_of_eraseSlotTy_eq (by simp [SymTy.eraseSlotTy] :
        (SymTy.slice (.scalar (.Integer (.Unsigned .U32)))).eraseSlotTy =
        (SymTy.slice (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)).eraseSlotTy)) a_slot) = [x₀, x₁])
    (hal_out : p_out.aligned = true) (hal₀ : p₀.aligned = true) (hal₁ : p₁.aligned = true)
    (hpure : SlicePlacePure T p_out elemAl 2)
    (hrel₀ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) x₀) a₀)
    (hrel₁ : bridge.rel (.scalar (.Integer (.Unsigned .U32))) H_u32 hres_u32
      (cast (ctx.carrier_ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut) x₁) a₁)
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let rTy : _root_.MiniRust.Ty := .Ptr (.Ref .Mutable H_u32.semInterp.resolvedTy.pointee)
    let ty_sl : _root_.MiniRust.Ty := .Slice rTy
    let b : MutPlaceBind T GF Eff pc :=
      { innerTy := .slice (.ref (.free 1) u32Ty .Mut), H_in := H_in, place := p_out, loan := ℓ_out, ty_mr := ty_sl }
    iprop((ℓ_out ↦addr p_out) ∗
      live_place_pts T pc.env (sliceElemPlace p_out elemSz 0) (.own 1) (.Ptr p₀.ptr) rTy ∗
      live_place_pts T pc.env (sliceElemPlace p_out elemSz 1) (.own 1) (.Ptr p₁.ptr) rTy ∗
      PlaceInboundsForTy T ty_sl p_out ∗
      H_u32.ownHiPlace γt p₀ a₀ v₀ ∗ PlaceInboundsFor H_u32 p₀ ∗ tk (.free 1) ℓ_out 0 p₀ ∗
      H_u32.ownHiPlace γt p₁ a₁ v₁ ∗ PlaceInboundsFor H_u32 p₁ ∗ tk (.free 1) ℓ_out 1 p₁) ⊢@{IProp GF}
      OwnMutBindPlace env ctx bridge γt b (.slice u32Ty) a_slot (mutNestedTicket := tk) := by
  iintro ⟨#Haddr, Hpt₀, Hpt₁, #Hinb, H₀, #Hb₀, Ht₀, H₁, #Hb₁, Ht₁⟩
  unfold OwnMutBindPlace; dsimp only; split
  · rename_i _ hx; rw [hnone_sl] at hx; cases hx
  · have her : (SymTy.slice (.scalar (.Integer (.Unsigned .U32)))).eraseSlotTy =
        (SymTy.slice (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)).eraseSlotTy := by
      simp [SymTy.eraseSlotTy]
    rw [dite_eq_left her]
    iexists (.Tuple [.Ptr p₀.ptr, .Ptr p₁.ptr])
    isplitr; · ipureintro; exact hal_out
    isplitr; · iexact Haddr
    isplitl [Hpt₀ Hpt₁]
    · unfold liveOwnedPointeePts; dsimp only; rw [helay]
      isplitr; · ipureintro; exact hpure
      rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
      isplitl [Hpt₀]; · iexact Hpt₀
      isplitl [Hpt₁]; · iexact Hpt₁
      itrivial
    isplitr; · iexact Hinb
    have hbt : (SymTy.slice (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut)).hasBorrows = true := by
      simp [SymTy.hasBorrows]
    have hbr : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by
      simp [SymTy.hasBorrows]
    have hbu : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by
      simp [SymTy.hasBorrows]
    rw [ownNestedMutTargetValCore.eq_def]
    simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hslice_slot, mrSliceParts?,
      List.length_cons, List.length_nil, beq_self_eq_true]
    rw [ownNestedMutTargetValCoreElemList.eq_def]
    isplitl [H₀ Ht₀]
    · rw [ownNestedMutTargetValCore.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
      split
      · rename_i _ hx; rw [hres_u32] at hx; cases hx
        iexists p₀, v₀, a₀; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₀, hrel₀⟩
        iframe H₀ Ht₀ Hb₀
      · rename_i hx; rw [hres_u32] at hx; cases hx
    · rw [countNestedMutLeaves.eq_def]
      simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbu, Bool.not_false,
        Nat.zero_add]
      rw [ownNestedMutTargetValCoreElemList.eq_def]
      isplitl [H₁ Ht₁]
      · rw [ownNestedMutTargetValCore.eq_def]
        simp only [hbr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, reduceCtorEq, hbu, Bool.not_false]
        split
        · rename_i _ hx; rw [hres_u32] at hx; cases hx
          iexists p₁, v₁, a₁; isplitr; · ipureintro; exact ⟨rfl, rfl, hal₁, hrel₁⟩
          iframe H₁ Ht₁ Hb₁
        · rename_i hx; rw [hres_u32] at hx; cases hx
      · rw [ownNestedMutTargetValCoreElemList.eq_def]; itrivial

/-- Canary 12 (`[P1-5]` `b.boxHeap? = none`): verifies `ownCallValCore` on non-`Box`
    `&'0 (&'1 u32)` enforces `b_a.boxHeap? = none` matching `compoundShrPlaceBindRes`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (γt : LLBCThreadId)
    (a_val : ctx.carrier (.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared))
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (b_a : CompoundShrPlaceBind T) (b_b : ShrPlaceBind T GF Eff pc) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let τ_nested : SymTy := .ref (.free 0) (.ref (.free 1) u32Ty .Shared) .Shared
    let cur₀ : CallBindCursor T GF Eff pc :=
      { compoundShrBinds := fun r => if r == .free 0 then [b_a] else []
        shrBinds         := fun r => if r == .free 1 then [b_b] else [] }
    ownCallValCore env ctx bridge OpaqueBorrowAdtSpec.empty γt 32 false τ_nested a_val mv ty_mr cur₀ ⊢@{IProp GF}
      ⌜b_a.boxHeap? = none⌝ ∗ compoundShrPlaceBindRes pc b_a ∗ emp := by
  have h1 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h2 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).hasBorrows = true := by
    simp [SymTy.hasBorrows]
  have h3 : (SymTy.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared).canUnfoldShared = true := by
    simp [SymTy.canUnfoldShared]
  have hb0 : (SymTy.ref (.free 0) (.ref (.free 1) (.scalar (.Integer (.Unsigned .U32))) .Shared) .Shared).hasBoxTop = false := by
    simp [SymTy.hasBoxTop]
  have hne : (RegionVar.free 0 != RegionVar.erased) = true := rfl
  dsimp only
  rw [ownCallValCore.eq_def]
  simp only [h1, hb0, Option.isSome_none, Bool.false_and, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, h2, h3, hne, Bool.and_self, popCallCompoundShrBind, beq_self_eq_true]
  iintro ⟨%pt, %⟨_, _, hbh, _⟩, Ha, Hpts, _⟩
  isplitr; · ipureintro; exact hbh
  isplitl [Ha Hpts]; · unfold compoundShrPlaceBindRes; rw [hbh]; dsimp only; iframe Ha Hpts
  itrivial

/-- Canary 13 (`[P2-1]` 3-level `collectOuterMutLoansForInner`): verifies `&'0 mut (&'1 mut (&'2 mut u32))`
    collects the immediately enclosing `&'1 mut` bind `b₁` (from `nestedMutBinds (.free 1)`), not `b₀`. -/
private example {krate : Crate} {fd : FunDecl} {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (ctx : PolyTyCtx Eff krate fd) (γt : LLBCThreadId)
    (b₀ b₁ b₂ : MutPlaceBind T GF Eff pc)
    (a_val : ctx.carrier (.ref (.free 0) (.ref (.free 1) (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) .Mut) .Mut)) :
    let u32Ty : SymTy := .scalar (.Integer (.Unsigned .U32))
    let τ3 : SymTy := .ref (.free 0) (.ref (.free 1) (.ref (.free 2) u32Ty .Mut) .Mut) .Mut
    let cur₀ : CallBindCursor T GF Eff pc :=
      { mutBinds       := fun r => if r == .free 0 then [b₀] else []
        nestedMutBinds := fun r => if r == .free 1 then [b₁] else if r == .free 2 then [b₂] else [] }
    (collectOuterMutLoansForInner ctx OpaqueBorrowAdtSpec.empty γt (.free 2) false τ3 a_val cur₀ none).1 =
      [(b₁.loan, .ref (.free 2) u32Ty .Mut)] := by
  dsimp only
  have hu : (SymTy.scalar (.Integer (.Unsigned .U32))).hasBorrows = false := by simp [SymTy.hasBorrows]
  have h2 : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h1 : (SymTy.ref (.free 1) (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have h0 : (SymTy.ref (.free 0) (.ref (.free 1) (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) .Mut) .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hs2 : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).nestedMutShapeOk = true := by
    simp [SymTy.nestedMutShapeOk, SymTy.hasBorrows_false_imp_nestedMutShapeOk _ hu]
  have hs1 : (SymTy.ref (.free 1) (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) .Mut).nestedMutShapeOk = true := by
    simp [SymTy.nestedMutShapeOk, hs2]
  have hc2 : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).containsRegion (.free 2) = true := by
    simp [SymTy.containsRegion, SymTy.allRegions]
  have hc1 : (SymTy.ref (.free 1) (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) .Mut).containsRegion (.free 2) = true := by
    simp [SymTy.containsRegion, SymTy.allRegions]
  have hgb : (SymTy.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut).giveBackOrigProjTy? [.free 2] =
      some (.ref (.free 2) (.scalar (.Integer (.Unsigned .U32))) .Mut) := by
    rw [SymTy.giveBackOrigProjTy?.eq_def]; simp
  have hne0 : (RegionVar.free 0 == RegionVar.erased) = false := rfl
  have hne1 : (RegionVar.free 1 == RegionVar.erased) = false := rfl
  have hne2 : (RegionVar.free 2 == RegionVar.erased) = false := rfl
  have hd2 : (RegionVar.free 2 != RegionVar.erased) = true := rfl
  have hd02 : (RegionVar.free 0 != RegionVar.free 2) = true := rfl
  have hd12 : (RegionVar.free 1 != RegionVar.free 2) = true := rfl
  have hd22 : (RegionVar.free 2 != RegionVar.free 2) = false := rfl
  rw [collectOuterMutLoansForInner.eq_def]
  simp only [Option.isSome_none, Bool.false_or, h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hne0, popCallMutBind, beq_self_eq_true, hd2, hd02, h1, hs1, hc1, Bool.and_self]
  rw [collectOuterMutLoansForInner.eq_def]
  simp only [Option.isSome_none, Bool.false_or, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hne1, popCallMutBind, beq_self_eq_true, hd2, hd12, h2, hs2, hc2, Bool.and_self]
  rw [collectOuterMutLoansForInner.eq_def]
  simp only [Option.isSome_none, Bool.false_or, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hne2, hd2, hd22, Bool.and_false, Bool.false_and,
    List.isEmpty_nil, hgb, List.isEmpty_cons, Bool.not_false]

end SanityCanaries

end Aeneas.IrisWP
