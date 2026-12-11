import Proofs.LLBC.Showcases.BorrowsAndLoopsDefs

/-!
# Showcase: Structured LLBC AST Verification of `borrows.llbc` — Part 1a (Lowering Helpers, `swap_u64`, & Polymorphic Lowering Certificates)

Verified 100% on the structured LLBC AST (`borrowsCrate.funDecls`) via `LAstWP` (`AstWP` &
`AstTactics`) — zero raw CFG block-ID stepping on any user function:
- Section 1: Pure `borrowsCrate` lowering/instantiation inversions, `InstCtx` resolution, and deref helpers
- Section 2: `swap_u64` (`fd 0`, `mfn 1`, `swapU64_lfn_spec`)
- Section 3a: Oracle-independent `AstFunLowered` congruence & certificates (`swapPairByVal_lowered`,
  `swapPair_lowered`), `Pair<T>` pure AST lowering inversions, and `TypeVar 0` semantic helpers
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

/-! ## Section 1: Pure Lowering Inversions, Type Resolution & Deref Helpers -/

section LoweringAndDerefHelpers

theorem borrows_placeLowersAux_local {bundle : PolyBundle} {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    {n fuel : Nat}
    (hpl : checkPlaceLowersAux borrowsCrate 8 bundle { kind := .Local n, ty := ty }
      mp (fuel + 1) = true) :
    mp = .Local n := by
  cases mp with
  | Local k =>
    unfold checkPlaceLowersAux at hpl
    simp only [beq_iff_eq] at hpl
    exact congrArg PolyPlaceExpr.Local hpl.symm
  | _ =>
    unfold checkPlaceLowersAux at hpl
    simp at hpl

theorem borrows_placeLowers_local {bundle : PolyBundle} {ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {n : Nat}
    (hpl : PlaceLowers borrowsCrate 8 bundle { kind := .Local n, ty := ty } mp) :
    mp = .Local n :=
  borrows_placeLowersAux_local hpl

theorem borrows_placeLowersAux_derefLocal {bundle : PolyBundle} {n : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr} {fuel : Nat}
    (hpl : checkPlaceLowersAux borrowsCrate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty } mp (fuel + 1) = true) :
    ∃ pt, mp = .Deref (.Load (.Local n)) pt ∧
      TyLowers borrowsCrate 8 bundle ty pt := by
  cases mp with
  | Deref mOp pt =>
    cases mOp with
    | Load mSrc =>
      unfold checkPlaceLowersAux at hpl
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl
      cases hfuel : fuel with
      | zero => rw [hfuel] at hpl; unfold checkPlaceLowersAux at hpl; cases hpl.1
      | succ f' =>
        rw [hfuel] at hpl
        rw [borrows_placeLowersAux_local hpl.1]
        exact ⟨pt, rfl, hpl.2⟩
    | _ =>
      unfold checkPlaceLowersAux at hpl
      simp only [Bool.false_eq_true, ↓reduceIte] at hpl
  | _ =>
    unfold checkPlaceLowersAux at hpl
    simp only [Bool.false_eq_true, ↓reduceIte] at hpl

theorem borrows_placeLowers_derefLocal {bundle : PolyBundle} {n : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr}
    (hpl : PlaceLowers borrowsCrate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty } mp) :
    ∃ pt, mp = .Deref (.Load (.Local n)) pt ∧
      TyLowers borrowsCrate 8 bundle ty pt :=
  borrows_placeLowersAux_derefLocal hpl

theorem borrows_opLowers_copyLocal {bundle : PolyBundle} {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers borrowsCrate 8 bundle (.Copy { kind := .Local n, ty := ty }) mOp) :
    mOp = .Load (.Local n) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    exact congrArg PolyValueExpr.Load (borrows_placeLowersAux_local hop)
  | _ => cases hop

theorem borrows_opLowers_moveLocal {bundle : PolyBundle} {ty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr} {n : Nat}
    (hop : OperandLowers borrowsCrate 8 bundle (.Move { kind := .Local n, ty := ty }) mOp) :
    mOp = .Load (.Local n) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    exact congrArg PolyValueExpr.Load (borrows_placeLowersAux_local hop)
  | _ => cases hop

theorem borrows_opLowers_copyDerefLocal {bundle : PolyBundle} {n : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mOp : PolyValueExpr}
    (hop : OperandLowers borrowsCrate 8 bundle
      (.Copy { kind := .Projection { kind := .Local n, ty := sty } .Deref, ty := ty }) mOp) :
    ∃ pt, mOp = .Load (.Deref (.Load (.Local n)) pt) ∧
      TyLowers borrowsCrate 8 bundle ty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨pt, rfl, hty⟩ := borrows_placeLowersAux_derefLocal hop
    exact ⟨pt, rfl, hty⟩
  | _ => cases hop

theorem borrows_rvalueLowers_use {bundle : PolyBundle} {op : MiniRust.LLBC.Operand} {b : Bool} {dty : MiniRust.LLBC.Ty}
    {mR : PolyValueExpr}
    (hrl : RvalueLowers borrowsCrate 8 bundle (.Use op b) dty mR) :
    OperandLowers borrowsCrate 8 bundle op mR := hrl

@[reducible] private def llbcUnitRef : MiniRust.LLBC.TypeDeclRef :=
  { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }

theorem borrows_rvalueLowers_unitTuple {bundle : PolyBundle} {mR : PolyValueExpr}
    (hrl : RvalueLowers borrowsCrate 8 bundle
      (.Aggregate (.Adt llbcUnitRef none none) []) (.Adt llbcUnitRef) mR) :
    ∃ pt, mR = .Tuple [] pt ∧ TyLowers borrowsCrate 8 bundle (.Adt llbcUnitRef) pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | Tuple elems pt =>
    dsimp only at hrl
    have hnn : isNonNullRef borrowsCrate llbcUnitRef = false := rfl
    have hbox : (isLoweredBoxTy borrowsCrate (.Adt llbcUnitRef) ||
      isDynMetadataTy borrowsCrate (.Adt llbcUnitRef)) = false := rfl
    rw [hnn, hbox] at hrl
    simp only [Bool.false_eq_true, ↓reduceIte] at hrl
    cases elems with
    | nil =>
      simp only [checkOperandListLowers, Bool.and_true] at hrl
      exact ⟨pt, rfl, hrl⟩
    | cons _ _ =>
      dsimp only [checkOperandListLowers] at hrl
      simp only [Bool.and_false] at hrl
      cases hrl
  | _ => dsimp only at hrl; cases hrl

theorem borrows_placeInst_local {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv} {allowPo : Bool}
    {n : Nat} {mmP : PlaceExpr}
    (h : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo (.Local n) mmP) :
    mmP = .Local ⟨mkName n⟩ := by
  cases h; rfl

theorem borrows_placeInst_deref {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv} {allowPo : Bool}
    {mOp : PolyValueExpr} {pt : PolyTyId} {mmP : PlaceExpr}
    (h : PlaceInstCore X86_64 bundle prog tbl monoEnv allowPo (.Deref mOp pt) mmP) :
    ∃ mmOp mTy, mmP = .Deref mmOp mTy ∧
      ValueInst X86_64 bundle prog tbl monoEnv mOp mmOp ∧
      (if allowPo then (resolvePoly? X86_64 bundle monoEnv pt true).map (·.ty)
       else resolvePolyTy? X86_64 bundle monoEnv pt) = .ok mTy := by
  cases h with
  | deref _ _ mmOp mTy hvi hres => exact ⟨mmOp, mTy, rfl, hvi, hres⟩

theorem borrows_valueInst_load {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {mp : PolyPlaceExpr} {mmV : ValueExpr}
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Load mp) mmV) :
    ∃ mmP, mmV = .Load mmP ∧
      PlaceInst X86_64 bundle prog tbl monoEnv mp mmP := by
  cases h with
  | load _ mmP hpl => exact ⟨mmP, rfl, hpl⟩

theorem borrows_valueInst_loadLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {n : Nat} {mmV : ValueExpr}
    (h : ValueInst X86_64 bundle prog tbl monoEnv (.Load (.Local n)) mmV) :
    mmV = .Load (.Local ⟨mkName n⟩) := by
  obtain ⟨mmP, rfl, hpl⟩ := borrows_valueInst_load h
  rw [borrows_placeInst_local hpl]

theorem borrows_valueInst_unitTuple {bundle : PolyBundle} {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {pt : PolyTyId} {mmV : ValueExpr}
    (hres : resolvePolyTy? X86_64 bundle monoEnv pt = .ok unitTy)
    (hv : ValueInst X86_64 bundle prog tbl monoEnv (.Tuple [] pt) mmV) :
    mmV = .Tuple [] unitTy := by
  cases hv with
  | tuple _ _ mElems mTy hr hvs =>
    cases hvs with
    | nil =>
      rw [hres] at hr; cases hr
      rfl

theorem borrows_u64_canRepresent_uint64 (x : UInt64) :
    u64IntTy.canRepresent (Int.ofNat x.toNat) = true :=
  borrows_u64_canRepresent x.toNat x.toFin.isLt

theorem borrows_val_valid_u64 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (x : UInt64) :
    ⊢@{IProp GF} val_valid X86_64 env (.Int (Int.ofNat x.toNat)) u64Ty := by
  unfold val_valid u64Ty
  ipureintro
  exact borrows_u64_canRepresent_uint64 x

theorem borrows_val_valid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    ⊢@{IProp GF} val_valid X86_64 env unitValue unitTy := by
  unfold val_valid unitValue unitTy tuple_fields_valid
  isplitr; · ipureintro; rfl
  dsimp only; itrivial

theorem borrows_iwp_checkValueDeref_ptr_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (rk : Mutability)
    (p : MrPlace) (dq : DFrac) (v : MrValue) (hmeta : p.ptr.metadata = none) :
    iprop(live_place_pts X86_64 env p dq v u64Ty ∗ live_place_inbounds X86_64 p sz8) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr (.Ref rk u64Pointee))).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 env p dq v u64Ty ∗ live_place_inbounds X86_64 p sz8) }} := by
  have hsafe : (PtrType.Ref rk u64Pointee).safePointee = some u64Pointee := rfl
  have hsz : env.computeSize u64Pointee.layout p.ptr.metadata = .ret sz8 := by
    rw [hmeta]; rfl
  iintro ⟨Hpts, #Hinb⟩
  ihave Hw := iwp_checkValueDerefLang_ptr_live (threadWP env TermPost) NoErrPost tid env
    p dq v u64Ty (.Ref rk u64Pointee) u64Pointee sz8 al8 hsafe hsz borrows_u64_layout $$ [Hpts Hinb]
  · iframe Hpts Hinb
  iapply wpi_wand $$ Hw
  iintro %_ Hpts'
  iframe Hpts' Hinb

theorem borrows_tyLowers_unit {o : LayoutOracle} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 { borrowsBundle with oracle := o } (.Adt llbcUnitRef) pt) :
    pt = 3 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_tyLowers_u64 {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle (.Scalar (.Integer (.Unsigned .U64))) pt) :
    pt = 5 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none := Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_resolvePolyTy_unit (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 3 = .ok unitTy := by
  rfl

theorem borrows_resolvePolyTy_u64 (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 5 = .ok u64Ty := by
  rfl

theorem borrows_resolvePolyTy_refMutU64 (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 7 = .ok refMutU64Ty := by
  rfl

theorem borrows_resolvePolyTy_refShrU64 (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 17 = .ok refShrU64Ty := by
  rfl

theorem borrows_tyLowers_refMutU64 {reg : MiniRust.LLBC.Region} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle
      (.Ref (.Scalar (.Integer (.Unsigned .U64))) .Mut reg) pt) :
    pt = 7 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none := Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_stackPlace_widen_eq (id : AllocId) (ba : Address) :
    ({ ptr := ({ addr := ba, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
       aligned := true } : MrPlace) = stackPlace id ba := rfl

@[reducible] private def llbcU64 : MiniRust.LLBC.Ty :=
  .Scalar (.Integer (.Unsigned .U64))

@[reducible] private def llbcLocalU64 (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcU64 }

@[reducible] private def llbcDerefLocalU64 (r : Nat) (rk : MiniRust.LLBC.RefKind)
    (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection { kind := .Local r, ty := .Ref llbcU64 rk reg } .Deref, ty := llbcU64 }

@[reducible] private def llbcUnitPlace (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Adt llbcUnitRef }

/-- Generic `LAstWP` step for `_dst := Copy(*_r)` (`u64`) into uninitialized `_dst`. -/
theorem borrows_step_copyDeref_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst r : Nat) (rk : MiniRust.LLBC.RefKind) {reg : MiniRust.LLBC.Region} (withRetag : Bool)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst) (.Use (.Copy (llbcDerefLocalU64 r rk reg)) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_r : AllocId) (ba_r : Address) (sz_r : Specr.Size) (al_r : Specr.Align)
    (pt_r_ty : MiniRust.Ty) (pl_tgt : MrPlace) (v_tgt : Int)
    (hmeta : pl_tgt.ptr.metadata = none) (hval : u64IntTy.canRepresent v_tgt = true)
    (hpt : pt_r_ty = refMutU64Ty ∨ pt_r_ty = refShrU64Ty) :
    localPlace X86_64 fr dst id_dst ba_dst u64Ty sz_dst al_dst -∗
    localPlace X86_64 fr r id_r ba_r pt_r_ty sz_r al_r -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty -∗
    live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty -∗
    live_place_inbounds X86_64 pl_tgt sz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int v_tgt) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty -∗
      live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst) (.Use (.Copy (llbcDerefLocalU64 r rk reg)) withRetag) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_r Hun_d Hpt_r Hpt_t #Hinb Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  obtain ⟨pt, hmR_eq, hpty⟩ := borrows_opLowers_copyDerefLocal (borrows_rvalueLowers_use hrl)
  have hpt_eq : pt = 5 := borrows_tyLowers_u64 hpty
  subst hmR_eq hpt_eq
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    u64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_r Hpt_t Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  cases hvi with
  | load _ mmP hplP =>
    obtain ⟨mmOp, mTy, rfl, hvi_op, hres_u64⟩ := borrows_placeInst_deref hplP
    rw [borrows_resolvePolyTy_u64] at hres_u64
    cases hres_u64
    have hmmOp_eq : mmOp = .Load (.Local ⟨mkName r⟩) := borrows_valueInst_loadLocal hvi_op
    subst hmmOp_eq
    have hpt_wf : pt_r_ty.Wf X86_64 pc.env.prog := by
      rcases hpt with rfl | rfl <;> rw [hprog]
      · exact borrows_refMutU64_wf _
      · exact borrows_refShrU64_wf _
    have hspt : ∃ mutK, pt_r_ty = .Ptr (.Ref mutK u64Pointee) := by
      rcases hpt with rfl | rfl
      · exact ⟨.Mutable, rfl⟩
      · exact ⟨.Immutable, rfl⟩
    rcases hspt with ⟨mutK, hpt_ref⟩
    have Hlv_tgt : iprop(localPlace X86_64 fr r id_r ba_r pt_r_ty sz_r al_r ∗
          live_place_inbounds X86_64 pl_tgt sz8 ∗
          live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Deref (.Load (.Local ⟨mkName r⟩)) u64Ty))
          (fun v t => iprop(⌜v = .Int v_tgt ∧ t = u64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty ∗
            live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (F₁ := F) (F₂ := F) st.th (.Deref (.Load (.Local ⟨mkName r⟩)) u64Ty) _ _ ?_
      refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th
        (.Load (.Local ⟨mkName r⟩)) u64Ty _ _ ?_
      iintro ⟨#Hlp_r', #Hinb', Hr', Ht'⟩
      have Hlv_ptr : iprop(localPlace X86_64 fr r id_r ba_r pt_r_ty sz_r al_r ∗
            live_place_inbounds X86_64 pl_tgt sz8 ∗
            live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty ∗
            live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty) ⊢@{IProp GF}
          LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
            (.Load (.Local ⟨mkName r⟩))
            (fun vp typ => iprop(⌜vp = .Ptr pl_tgt.ptr ∧ typ = pt_r_ty⌝ ∗
              live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty ∗
              live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty)) := by
        refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          (F₁ := F) (F₂ := F) st.th (.Local ⟨mkName r⟩) _ _ ?_
        iintro ⟨#Hlp_r2, #Hinb2, Hr'', Ht''⟩
        ihave Hpl_r := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr r id_r ba_r
          pt_r_ty sz_r al_r hcur $$ Hlp_r2
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hr'' Ht''] Hpl_r
        iintro %pr %tyr ⟨%hpr, %htyr⟩; subst hpr htyr
        iexists (.own 1), (.Ptr pl_tgt.ptr),
          iprop(live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty ∗ live_place_inbounds X86_64 pl_tgt sz8)
        isplitr
        · ipureintro; refine ⟨hpt_wf, ?_⟩
          iintro ⟨Ht''', #Hinb3⟩
          rw [hpt_ref]
          ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc.env mutK pl_tgt (.own 1) (.Int v_tgt) hmeta $$ [Ht''']
          · iframe Ht''' Hinb3
          iapply wpi_wand $$ Hchk; iintro %_ ⟨Ht4, Hinb4⟩; iframe Ht4 Hinb4
        isplitl [Hr'']; · iexact Hr''
        isplitl [Ht'']; · iframe Ht'' Hinb2
        iintro ⟨Hr3, Ht3, _⟩; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        iframe Hr3 Ht3
      ihave Hlv1 := Hlv_ptr $$ [Hr' Ht']
      · iframe Hlp_r' Hinb' Hr' Ht'
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv1
      iintro %vp %typ ⟨⟨%hvp, %htyp⟩, Hr'', Ht''⟩; subst hvp htyp
      icases live_place_pts_extract_layout pc.env pl_tgt (.own 1) (.Int v_tgt) u64Ty $$ Ht'' with
        ⟨%sz_t, %al_t, ⟨%hlay_t, _, %hal_ok_t, _⟩, Ht''⟩
      rw [borrows_u64_layout] at hlay_t
      have hsz_t : sz8 = sz_t ∧ al8 = al_t := by
        injection hlay_t with h1; injection h1 with h2 h3; exact ⟨h2, h3⟩
      rcases hsz_t with ⟨hsz_t, hal_t⟩
      iexists (.Ref mutK u64Pointee), u64Pointee, pl_tgt, (.own 1), (.Int v_tgt), u64Ty, sz8, al8, (.Sized sz8 al8), al8
      isplitr
      · ipureintro
        exact ⟨rfl, hpt_ref, rfl, by rw [hmeta]; rfl, by rw [hmeta]; rfl, borrows_u64_layout, rfl, by rw [hmeta]; rfl, by rw [hal_t]; exact hal_ok_t⟩
      iframe Ht'' Hinb'
      iintro Ht3; iexists (.own 1), (.Int v_tgt)
      isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
      iframe Ht3
      iintro Ht4; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hr'' Ht4
    ihave Hlv_step := Hlv_tgt $$ [Hpt_r Hpt_t]
    · iframe Hlp_r Hinb Hpt_r Hpt_t
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv_step
    iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_r', Hpt_t'⟩; subst hvr htyr
    isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
    isplitl [Hun_d]; · iexact Hun_d
    isplitr; · (unfold val_valid u64Ty; ipureintro; exact hval)
    rw [hk, show rvalueNeedsRetag (.Use (.Copy (llbcDerefLocalU64 r rk reg)) withRetag) = withRetag from rfl,
      show tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty = true from rfl]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro Hpt_d'
    iapply Hcont $$ Hpt_d' Hpt_r' Hpt_t'

/-- Generic `LAstWP` step for `(*_r) := Move(_src)` (`u64`) into initialized `pl_tgt`. -/
theorem borrows_step_derefStore_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (r src : Nat) (rk : MiniRust.LLBC.RefKind) {reg : MiniRust.LLBC.Region} (withRetag : Bool)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcDerefLocalU64 r rk reg) (.Use (.Move (llbcLocalU64 src)) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_r : AllocId) (ba_r : Address) (sz_r : Specr.Size) (al_r : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pt_r_ty : MiniRust.Ty) (pl_tgt : MrPlace) (v_old v_new : Int)
    (hmeta : pl_tgt.ptr.metadata = none) (hval : u64IntTy.canRepresent v_new = true)
    (hpt : pt_r_ty = refMutU64Ty) :
    localPlace X86_64 fr r id_r ba_r pt_r_ty sz_r al_r -∗
    localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s -∗
    live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty -∗
    live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty -∗
    live_place_inbounds X86_64 pl_tgt sz8 -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int v_new) u64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) pt_r_ty -∗
      live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_new) u64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcDerefLocalU64 r rk reg) (.Use (.Move (llbcLocalU64 src)) withRetag) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  subst hpt
  iintro #Hlp_r #Hlp_s Hpt_r Hpt_t #Hinb Hpt_s Hcont
  last_assign_live
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  obtain ⟨pt, hmD_eq, hpty⟩ := borrows_placeLowers_derefLocal hpl
  have hpt_eq : pt = 5 := borrows_tyLowers_u64 hpty
  subst hmD_eq hpt_eq
  obtain ⟨mmOp, mTy, rfl, hvi_op, hres_u64⟩ := borrows_placeInst_deref hpi
  rw [borrows_resolvePolyTy_u64] at hres_u64
  cases hres_u64
  have hmmOp_eq : mmOp = .Load (.Local ⟨mkName r⟩) := borrows_valueInst_loadLocal hvi_op
  subst hmmOp_eq
  have hmR_eq : mR = .Load (.Local src) := borrows_opLowers_moveLocal (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  have hmmR_eq : mmR = .Load (.Local ⟨mkName src⟩) := borrows_valueInst_loadLocal hvi
  subst hmmR_eq
  have Hpl_tgt : iprop(localPlace X86_64 fr r id_r ba_r refMutU64Ty sz_r al_r ∗
        live_place_inbounds X86_64 pl_tgt sz8 ∗
        live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
        live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty) ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Deref (.Load (.Local ⟨mkName r⟩)) u64Ty)
        (fun p' ty' => iprop(⌜p' = pl_tgt ∧ ty' = u64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty)) := by
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th
      (.Load (.Local ⟨mkName r⟩)) u64Ty _ _ ?_
    iintro ⟨#Hlp_r', #Hinb', Hr', Ht'⟩
    have Hlv_ptr : iprop(localPlace X86_64 fr r id_r ba_r refMutU64Ty sz_r al_r ∗
          live_place_inbounds X86_64 pl_tgt sz8 ∗
          live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Local ⟨mkName r⟩))
          (fun vp typ => iprop(⌜vp = .Ptr pl_tgt.ptr ∧ typ = refMutU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
            live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty)) := by
      refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        (F₁ := F) (F₂ := F) st.th (.Local ⟨mkName r⟩) _ _ ?_
      iintro ⟨#Hlp_r2, #Hinb2, Hr2, Ht2⟩
      ihave Hpl_r := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr r id_r ba_r
        refMutU64Ty sz_r al_r hcur $$ Hlp_r2
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hr2 Ht2] Hpl_r
      iintro %pr %tyr ⟨%hpr, %htyr⟩; subst hpr htyr
      iexists (.own 1), (.Ptr pl_tgt.ptr),
        iprop(live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty ∗ live_place_inbounds X86_64 pl_tgt sz8)
      isplitr
      · ipureintro; refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
        iintro ⟨Ht3, #Hinb3⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc.env .Mutable pl_tgt (.own 1) (.Int v_old) hmeta $$ [Ht3]
        · iframe Ht3 Hinb3
        iapply wpi_wand $$ Hchk; iintro %_ ⟨Ht4, Hinb4⟩; iframe Ht4 Hinb4
      isplitl [Hr2]; · iexact Hr2
      isplitl [Ht2]; · iframe Ht2 Hinb2
      iintro ⟨Hr3, Ht3, _⟩; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hr3 Ht3
    ihave Hlv1 := Hlv_ptr $$ [Hr' Ht']
    · iframe Hlp_r' Hinb' Hr' Ht'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv1
    iintro %vp %typ ⟨⟨%hvp, %htyp⟩, Hr2, Ht2⟩; subst hvp htyp
    icases live_place_pts_extract_layout pc.env pl_tgt (.own 1) (.Int v_old) u64Ty $$ Ht2 with
      ⟨%sz_t, %al_t, ⟨%hlay_t, _, %hal_ok_t, _⟩, Ht2⟩
    rw [borrows_u64_layout] at hlay_t
    have hsz_t : sz8 = sz_t ∧ al8 = al_t := by
      injection hlay_t with h1; injection h1 with h2 h3; exact ⟨h2, h3⟩
    rcases hsz_t with ⟨hsz_t, hal_t⟩
    iexists (.Ref .Mutable u64Pointee), u64Pointee, pl_tgt, (.own 1), (.Int v_old), u64Ty, sz8, al8, (.Sized sz8 al8), al8
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, by rw [hmeta]; rfl, by rw [hmeta]; rfl, borrows_u64_layout, rfl, by rw [hmeta]; rfl, by rw [hal_t]; exact hal_ok_t⟩
    iframe Ht2 Hinb'
    iintro Ht3
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hr2 Ht3
  ihave Hpl1 := Hpl_tgt $$ [Hpt_r Hpt_t]
  · iframe Hlp_r Hinb Hpt_r Hpt_t
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s Hcont] Hpl1
  iintro %p' %ty' ⟨⟨%hp', %hty'⟩, Hr2, Ht2⟩; subst hp' hty'
  ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s u64Ty sz_s al_s (.own 1) (.Int v_new)
    hcur (by rw [hprog]; exact borrows_u64_wf _) borrows_u64_noSafePtrs $$ Hlp_s Hpt_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hr2 Ht2 Hcont] Hlv_s
  iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hs2⟩; subst hvs htys
  iexists (.Int v_old)
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
  isplitl [Ht2]; · iexact Ht2
  isplitr; · (unfold val_valid u64Ty; ipureintro; exact hval)
  rw [hk, show rvalueNeedsRetag (.Use (.Move (llbcLocalU64 src)) withRetag) = withRetag from rfl,
    show tyDefinitelyNoRetag borrowsCrate (llbcDerefLocalU64 r rk reg).ty = true from rfl]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  iintro Ht3
  ihave Hun_s := live_place_pts_to_uninit pc.env _ (.own 1) (.Int v_new) u64Ty $$ Hs2
  iapply Hcont $$ Hr2 Ht3 Hun_s

/-- Generic `LAstWP` step for `_dst := Copy(_src)` (`u64`) into uninitialized `_dst`. -/
theorem borrows_step_copyLocal_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) (withRetag : Bool)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst) (.Use (.Copy (llbcLocalU64 src)) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (v_s : Int) (hval : u64IntTy.canRepresent v_s = true) :
    localPlace X86_64 fr dst id_dst ba_dst u64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int v_s) u64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int v_s) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int v_s) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst) (.Use (.Copy (llbcLocalU64 src)) withRetag) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Local src) := borrows_opLowers_copyLocal (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  have hmmR_eq : mmR = .Load (.Local ⟨mkName src⟩) := borrows_valueInst_loadLocal hvi
  subst hmmR_eq
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    u64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s u64Ty sz_s al_s (.own 1) (.Int v_s)
    hcur (by rw [hprog]; exact borrows_u64_wf _) borrows_u64_noSafePtrs $$ Hlp_s Hpt_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv_s
  iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hpt_s'⟩; subst hvs htys
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (unfold val_valid u64Ty; ipureintro; exact hval)
  rw [hk, show rvalueNeedsRetag (.Use (.Copy (llbcLocalU64 src)) withRetag) = withRetag from rfl,
    show tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty = true from rfl]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hpt_s'

/-- Oracle- and program-polymorphic `LAstWP` step for `_dst := Unit` (`Tuple0`) into uninitialized `_dst`. -/
theorem borrows_step_assign_unit_gen {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {o : LayoutOracle}
    (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    (hres_unit : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv 3 = .ok unitTy)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst : Nat)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcUnitPlace dst) (.Aggregate (.Adt llbcUnitRef none none) []) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align) :
    localPlace X86_64 fr dst id_dst ba_dst unitTy sz_dst al_dst -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcUnitPlace dst) (.Aggregate (.Adt llbcUnitRef none none) []) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d Hun_d Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  obtain ⟨pt, hmR_eq, hpty⟩ := borrows_rvalueLowers_unitTuple hrl
  have hpt_eq : pt = 3 := borrows_tyLowers_unit hpty
  subst hmR_eq hpt_eq
  have hmmR_eq : mmR = .Tuple [] unitTy := borrows_valueInst_unitTuple hres_unit hvi
  subst hmmR_eq
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    unitTy sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hvt : (True : IProp GF) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Tuple [] unitTy) (fun vr tyr => iprop(⌜vr = .Tuple [] ∧ tyr = unitTy⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (E := ⊤) (F₁ := F) (F₂ := F) st.th [] unitTy _ _ ?_
    iintro _
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (E := ⊤) (F := F) st.th $$ []
    · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vals %hvals; subst hvals; ipureintro; exact ⟨rfl, rfl⟩
  ihave Hvt1 := Hvt $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hvt1
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, borrows_unit_wf pc.env.prog⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (have Hvv := borrows_val_valid_unit (GF := GF) pc.env; dsimp only [unitValue] at Hvv; iapply Hvv)
  rw [hk, show (rvalueNeedsRetag (.Aggregate (.Adt llbcUnitRef none none) []) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcUnitPlace dst).ty) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ [Hpt_d']
  dsimp only [unitValue]
  iexact Hpt_d'

/-- Generic `LAstWP` step for `_dst := Unit` (`Tuple0`) into uninitialized `_dst` under `borrowsBundle`. -/
theorem borrows_step_assign_unit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (_hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst : Nat)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcUnitPlace dst) (.Aggregate (.Adt llbcUnitRef none none) []) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align) :
    localPlace X86_64 fr dst id_dst ba_dst unitTy sz_dst al_dst -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcUnitPlace dst) (.Aggregate (.Adt llbcUnitRef none none) []) :: rest) post st) :=
  borrows_step_assign_unit_gen (o := borrowsBundle.oracle) hbundle
    (by rw [hbundle]; exact borrows_resolvePolyTy_unit ctx.κ.monoEnv)
    hcb dst fr hcur id_dst ba_dst sz_dst al_dst

theorem borrows_sameRuntime_frame
    {callers : SpecList (StackFrame (BasicMem X86_64))}
    {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {fr0 : StackFrame (BasicMem X86_64)} {th0 th1 : Thread (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th0 th1)
    (hth0 : th0 = { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) :
    ∃ fr1, th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } ∧
      fr1.func = fr0.func ∧ fr1.locals = fr0.locals := by
  rcases hsr with ⟨c', f1, f2, u', h1, h2, hfn, hloc, _⟩
  rw [hth0] at h1
  have hst := congrArg Thread.stack h1
  have hup := congrArg Thread.unwind_payloads h1
  dsimp only at hst hup
  have hrev := congrArg List.reverse hst
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
  have hc : callers = c' := by
    have := congrArg List.reverse hrev.2
    simpa using this
  subst hc hup
  have hf1 : fr0 = f1 := hrev.1
  subst hf1
  exact ⟨f2, h2, hfn, hloc⟩

end LoweringAndDerefHelpers

/-! ## Section 2: `swap_u64` (`fd 0`, `mfn 1`) -/

section SwapU64

def swapU64Spec {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (px py : ThinPointer (BasicProvenance Unit))
    (vx vy : UInt64) : LFnSpec GF :=
  let plx : MrPlace := { ptr := px.widen none, aligned := true }
  let ply : MrPlace := { ptr := py.widen none, aligned := true }
  { Pre := fun _ args => iprop(
      ⌜args = [(.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)]⌝ ∗
      live_place_pts X86_64 pc.env plx (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc.env ply (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8)
    Post := fun _ rv => iprop(
      ⌜rv = unitValue⌝ ∗
      live_place_pts X86_64 pc.env plx (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc.env ply (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8) }

private theorem borrows_unpack_args_2 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (frame : StackFrame (BasicMem X86_64))
    (arg_locs : SpecList LocalName) (l1 l2 : LocalName) (hlocs : arg_locs = [l1, l2])
    (p1 p2 : ThinPointer (BasicProvenance Unit)) (a1 a2 : MrValue × _root_.MiniRust.Ty) :
    live_frame_args_pts X86_64 env frame arg_locs [p1, p2] [a1, a2] ⊢@{IProp GF}
      live_frame_arg_pts X86_64 env frame (l1, p1, a1) ∗
      live_frame_arg_pts X86_64 env frame (l2, p2, a2) := by
  subst hlocs; unfold live_frame_args_pts
  dsimp only [List.zip, List.zipWith, listSep]
  iintro ⟨H1, H2, _⟩
  isplitl [H1]; · iexact H1
  iexact H2

private theorem swapU64Mfn_ret : swapU64Mfn.ret = { raw := mkName 0 } := rfl
private theorem swapU64Mfn_l0 : swapU64Mfn.locals.get { raw := mkName 0 } = some unitTy := rfl
private theorem swapU64Mfn_l1 : swapU64Mfn.locals.get { raw := mkName 1 } = some refMutU64Ty := rfl
private theorem swapU64Mfn_l2 : swapU64Mfn.locals.get { raw := mkName 2 } = some refMutU64Ty := rfl
private theorem swapU64Mfn_l3 : swapU64Mfn.locals.get { raw := mkName 3 } = some u64Ty := rfl
private theorem swapU64Mfn_l5 : swapU64Mfn.locals.get { raw := mkName 5 } = some u64Ty := rfl

private theorem swapU64_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    (TermPost : TerminationInfo → IProp GF)
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8) (hmfn_eq : ctx.mfn = swapU64Mfn)
    (hctx_sb : ctx.sb.argCount = 2)
    (hret_ty_eq : ci.callee_ret_ty = unitTy)
    (px py : ThinPointer (BasicProvenance Unit)) (vx vy : UInt64)
    (ret_ptr p1 p2 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 : AllocId) (ba3 : Address)
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ()))
    (fr0 fr7 : StackFrame (BasicMem X86_64))
    {reg2 : MiniRust.LLBC.Region}
    (st7 : AstState X86_64 ctx ci
      [ .StorageLive 5,
        .Assign (llbcLocalU64 5) (.Use (.Copy (llbcLocalU64 3)) true),
        .Assign (llbcDerefLocalU64 2 .Mut reg2) (.Use (.Move (llbcLocalU64 5)) true),
        .StorageDead 5,
        .Assign (llbcUnitPlace 0) (.Aggregate (.Adt llbcUnitRef none none) []),
        .StorageDead 3,
        .Return ])
    (hst7 : st7.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr7], state := .Enabled, unwind_payloads := ci.up })
    (_hfn7 : fr7.func = ctx.mfn) (_hsort7 : specMapSorted fr7.locals)
    (hperm0 : fr0.locals.entries.Perm [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)])
    (hget3_none : fr0.locals.get { raw := mkName 3 } = none)
    (hfr7_locs : fr7.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩)
    (hget5_none7 : fr7.locals.get { raw := mkName 5 } = none)
    (hget0_7 : fr7.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) })
    (hget2_7 : fr7.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) })
    (hget3_7 : fr7.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩) :
    let plx : MrPlace := { ptr := px.widen none, aligned := true }
    let ply : MrPlace := { ptr := py.widen none, aligned := true }
    alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 -∗
    alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 -∗
    alloc_info (T := X86_64) id3 .Stack ba3 sz8 al8 -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) unitTy -∗
    stackSlotTok X86_64 id1 .Stack p1.addr sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) (.Ptr plx.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id2 .Stack p2.addr sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id2 p2.addr) (.own 1) (.Ptr ply.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id3 .Stack ba3 sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty -∗
    AstRetToken ctx ci TermPost ((swapU64Spec pc px py vx vy).Post ci.γt) -∗
    live_place_pts X86_64 pc.env plx (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty -∗
    live_place_inbounds X86_64 plx sz8 -∗
    live_place_pts X86_64 pc.env ply (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty -∗
    live_place_inbounds X86_64 ply sz8 -∗
    LAstWP ctx ci TermPost ci.entryMask
      [ .StorageLive 5,
        .Assign (llbcLocalU64 5) (.Use (.Copy (llbcLocalU64 3)) true),
        .Assign (llbcDerefLocalU64 2 .Mut reg2) (.Use (.Move (llbcLocalU64 5)) true),
        .StorageDead 5,
        .Assign (llbcUnitPlace 0) (.Aggregate (.Adt llbcUnitRef none none) []),
        .StorageDead 3,
        .Return ] LAstPost.empty st7 := by
  intro plx ply
  iintro #Hinfo0 #Hinfo2 #Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok Hx #Hix Hy #Hiy
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
    cases p2; exact congrArg (ThinPointer.mk _) hprov2
  -- 8. StorageLive 5
  have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hmfn_l0 : ctx.mfn.locals.get { raw := mkName 0 } = some unitTy := by rw [hmfn_eq]; exact swapU64Mfn_l0
  have hmfn_l2 : ctx.mfn.locals.get { raw := mkName 2 } = some refMutU64Ty := by rw [hmfn_eq]; exact swapU64Mfn_l2
  have hmfn_l5 : ctx.mfn.locals.get { raw := mkName 5 } = some u64Ty := by rw [hmfn_eq]; exact swapU64Mfn_l5
  have hnot3 : Bool.or ((3 : Nat) == 0) (decide (3 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hmfn_l3 : ctx.mfn.locals.get { raw := mkName 3 } = some u64Ty := by rw [hmfn_eq]; exact swapU64Mfn_l3
  have hlay_u64 : Ty.layout? X86_64 u64Ty = some (.Sized sz8 al8) := borrows_u64_layout
  have hwf_u64 : Ty.Wf X86_64 pc.env.prog u64Ty := by rw [hprog]; exact borrows_u64_wf _
  iapply (last_storageLive_raw_fresh' hnot5 hmfn_l5 hlay_u64 hwf_u64)
  iintro %fr_sl5 %⟨hst_sl5, _, _⟩
  have hfr_sl5_eq : fr_sl5 = fr7 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl5.symm.trans hst7)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  isplitr; · (ipureintro; rw [hfr_sl5_eq]; exact hget5_none7)
  iintro %id5 %ba5 %fr8 %st8 %⟨_, _, _, hsort8, hfn8, hloc8, hoth8, hst8⟩ Htok5 Hun5
  irevert Hun5; rw [borrows_stackPlace_widen_eq]; iintro Hun5
  icases stackSlotTok_extract_info id5 .Stack ba5 sz8 al8 $$ Htok5 with ⟨Htok5, #Hinfo5⟩
  have hget5_8 : fr8.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc8, hfr_sl5_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self fr7.locals { raw := mkName 5 } _
  have hget2_8 : fr8.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
    rw [hoth8 { raw := mkName 2 } (by decide), hfr_sl5_eq]; exact hget2_7
  have hget3_8 : fr8.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
    rw [hoth8 { raw := mkName 3 } (by decide), hfr_sl5_eq]; exact hget3_7
  have hlp3_8 : alloc_info (T := X86_64) id3 .Stack ba3 sz8 al8 ⊢@{IProp GF}
      localPlace X86_64 fr8 3 id3 ba3 u64Ty sz8 al8 := by
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn8]; exact hmfn_l3, hget3_8⟩)
    iexact H
  have hlp5_8 : alloc_info (T := X86_64) id5 .Stack ba5 sz8 al8 ⊢@{IProp GF}
      localPlace X86_64 fr8 5 id5 ba5 u64Ty sz8 al8 := by
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn8]; exact hmfn_l5, hget5_8⟩)
    iexact H
  ihave #Hlp3_8 := hlp3_8 $$ Hinfo3
  ihave #Hlp5_8 := hlp5_8 $$ Hinfo5
  -- 9. _5 := Copy(_3)
  iapply (borrows_step_copyLocal_u64 (ctx := ctx) (ci := ci) (st := st8)
    hbundle hprog hcb 5 3 true fr8
    (by rw [hst8, Thread.curFrame_append_singleton])
    id5 ba5 sz8 al8 id3 ba3 sz8 al8 (Int.ofNat vx.toNat) (borrows_u64_canRepresent_uint64 vx))
    $$ Hlp5_8 Hlp3_8 [Hun5] [Hp3]
  · iexact Hun5
  · iexact Hp3
  iintro Hp5 Hp3 %st9 %hst9
  rcases borrows_sameRuntime_frame hst9 hst8 with ⟨fr9, hst9_eq, hfn9, hloc9⟩
  have hlp2_9 : alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 ⊢@{IProp GF}
      localPlace X86_64 fr9 2 id2 p2.addr refMutU64Ty sz8 al8 := by
    unfold localPlace; iintro H; isplitr
    · ipureintro; exact ⟨by rw [hfn9, hfn8]; exact hmfn_l2, by rw [hloc9]; exact hget2_8⟩
    iexact H
  have hlp5_9 : alloc_info (T := X86_64) id5 .Stack ba5 sz8 al8 ⊢@{IProp GF}
      localPlace X86_64 fr9 5 id5 ba5 u64Ty sz8 al8 := by
    unfold localPlace; iintro H; isplitr
    · ipureintro; exact ⟨by rw [hfn9, hfn8]; exact hmfn_l5, by rw [hloc9]; exact hget5_8⟩
    iexact H
  ihave #Hlp2_9 := hlp2_9 $$ Hinfo2
  ihave #Hlp5_9 := hlp5_9 $$ Hinfo5
  -- 10. (*_2) := Move(_5)
  iapply (borrows_step_derefStore_u64 (ctx := ctx) (ci := ci) (st := st9)
    hbundle hprog hcb 2 5 .Mut true fr9
    (by rw [hst9_eq, Thread.curFrame_append_singleton])
    id2 p2.addr sz8 al8 id5 ba5 sz8 al8 refMutU64Ty ply (Int.ofNat vy.toNat) (Int.ofNat vx.toNat)
    rfl (borrows_u64_canRepresent_uint64 vx) rfl)
    $$ Hlp2_9 Hlp5_9 [Hp2] [Hy] Hiy [Hp5]
  · iexact Hp2
  · iexact Hy
  · iexact Hp5
  iintro Hp2 Hy Hun5 %st10 %hst10
  rcases borrows_sameRuntime_frame hst10 hst9_eq with ⟨fr10, hst10_eq, hfn10, hloc10⟩
  -- 11. StorageDead 5
  iapply (last_storageDead_raw_uninit' hnot5 hmfn_l5 hlay_u64 hwf_u64)
  iintro %fr_sd5 %⟨hst_sd5, _, _⟩
  have hfr_sd5_eq : fr_sd5 = fr10 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd5.symm.trans hst10_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id5, ⟨ba5, some (id5, ())⟩
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd5_eq, hloc10, hloc9, hloc8, hfr_sl5_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _, rfl⟩)
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hun5]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun5)
  iintro %locs11 %fr11 %st11 %⟨hrem5, _, _, _, hfn11, hloc11, hst11⟩
  have hloc11_eq : locs11 = fr7.locals := by
    rw [hfr_sd5_eq, hloc10, hloc9, hloc8, hfr_sl5_eq] at hrem5
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr7.locals { raw := mkName 5 } _ hget5_none7] at hrem5
    injection hrem5 with _ h_eq; exact h_eq.symm
  have hget0_11 : fr11.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    rw [hloc11, hloc11_eq]; exact hget0_7
  have hget3_11 : fr11.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
    rw [hloc11, hloc11_eq]; exact hget3_7
  have hlp0_11 : alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 ⊢@{IProp GF}
      localPlace X86_64 fr11 0 id0 ret_ptr.addr unitTy sz0 al0 := by
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn11]; exact hmfn_l0, hget0_11⟩)
    iexact H
  ihave #Hlp0_11 := hlp0_11 $$ Hinfo0
  -- 12. _0 := Unit
  iapply (borrows_step_assign_unit (ctx := ctx) (ci := ci) (st := st11)
    hbundle hprog hcb 0 fr11
    (by rw [hst11, Thread.curFrame_append_singleton]) id0 ret_ptr.addr sz0 al0)
    $$ Hlp0_11 [Hun0]
  · iexact Hun0
  iintro Hp0 %st12 %hst12
  rcases borrows_sameRuntime_frame hst12 hst11 with ⟨fr12, hst12_eq, hfn12, hloc12⟩
  -- 13. StorageDead 3
  iapply (last_storageDead_raw_live' hnot3 hmfn_l3 hlay_u64 hwf_u64)
  iintro %fr_sd3 %⟨hst_sd3, _, _⟩
  have hfr_sd3_eq : fr_sd3 = fr12 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd3.symm.trans hst12_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id3, ⟨ba3, some (id3, ())⟩, (.Int (Int.ofNat vx.toNat))
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd3_eq, hloc12]; exact hget3_11, rfl⟩)
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hp3]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp3)
  iintro %locs13 %fr13 %st13 %⟨hrem3, _, _, _, hfn13, hloc13, hst13⟩
  have hloc13_eq : locs13 = fr0.locals := by
    rw [hfr_sd3_eq, hloc12, hloc11, hloc11_eq, hfr7_locs] at hrem3
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr0.locals { raw := mkName 3 } _ hget3_none] at hrem3
    injection hrem3 with _ h_eq; exact h_eq.symm
  -- 14. Return
  have hfr13_last : st13.th.stack.getLast? = some fr13 := by
    rw [hst13]; exact List.getLast?_concat
  have hperm_ret : fr13.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)]) := by
    rw [hloc13, hloc13_eq, hmfn_eq, swapU64Mfn_ret]; exact hperm0
  have hlay_ret : ci.callee_ret_ty.layout? X86_64 = some (.Sized sz0 al0) := by
    rw [hret_ty_eq]; exact borrows_unit_layout
  have hwf_ret : ci.callee_ret_ty.Wf X86_64 pc.env.prog := by
    rw [hret_ty_eq, hprog]; exact borrows_unit_wf _
  have hno_ret : ci.callee_ret_ty.hasNoSafePtrs = true := by
    rw [hret_ty_eq]; exact borrows_unit_noSafePtrs
  iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (swapU64Spec pc px py vx vy).Post ci.γt)
    fr13 hfr13_last ret_ptr unitValue id0 sz0 al0
    [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)]
    hperm_ret hprov0 hlay_ret hwf_ret hno_ret)
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; dsimp only [unitValue]; iexact Hp0)
  isplitl [Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn { raw := mkName 1 } p1 id1 sz8 al8
        (.Ptr plx.ptr) refMutU64Ty (by rw [hmfn_eq]; exact swapU64Mfn_l1) borrows_refMutU64_layout hprov1)
      isplitl [Htok1]; · iexact Htok1
      rw [hp1_eq, borrows_stackPlace_widen_eq]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn { raw := mkName 2 } p2 id2 sz8 al8
        (.Ptr ply.ptr) refMutU64Ty (by rw [hmfn_eq]; exact swapU64Mfn_l2) borrows_refMutU64_layout hprov2)
      isplitl [Htok2]; · iexact Htok2
      rw [hp2_eq, borrows_stackPlace_widen_eq]; iexact Hp2
    · itrivial
  isplitl [Htok]; · iexact Htok
  unfold swapU64Spec; dsimp only
  isplitr; · (ipureintro; rfl)
  dsimp only [plx, ply]
  iframe Hx Hix Hy Hiy

/-- Verified structured LLBC AST specification for `swap_u64(a: &mut u64, b: &mut u64)` (`fd 0`, `mfn 1`),
    swapping the `u64` values stored at disjoint mutable places `px` and `py`. -/
theorem swapU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle)
    (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (px py : ThinPointer (BasicProvenance Unit)) (vx vy : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost swapU64Mfn (swapU64Spec pc px py vx vy) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hbundle hprog
  subst hbundle hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := borrowsMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 :=
    { bundle := borrowsBundle, env := env0, oracleValid := ov,
      polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} lfn_spec pc0 TermPost swapU64Mfn (swapU64Spec pc0 px py vx vy)
  let plx : MrPlace := { ptr := px.widen none, aligned := true }
  let ply : MrPlace := { ptr := py.widen none, aligned := true }
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 swapU64Fd swapU64Pf swapU64Mfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args hap hargs
    iintro Hpre
    iunfold swapU64Spec at Hpre
    icases Hpre with ⟨%heq_args, Hx, #Hix, Hy, #Hiy⟩
    subst heq_args
    let D : IProp GF := iprop(
      live_place_pts X86_64 pc0.env plx (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc0.env ply (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
        [(.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)] := by
      refine ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_,
        ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_, trivial⟩⟩
      · iintro ⟨Hx', #Hix', Hy', #Hiy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc0.env .Mutable
          plx (.own 1) (.Int (Int.ofNat vx.toNat)) rfl $$ [Hx' Hix']
        · iframe Hx' Hix'
        iapply wpi_wand $$ Hchk
        iintro %_ ⟨Hx'', _⟩
        dsimp only [D]
        iframe Hx'' Hix' Hy' Hiy'
      · iintro ⟨Hx', #Hix', Hy', #Hiy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc0.env .Mutable
          ply (.own 1) (.Int (Int.ofNat vy.toNat)) rfl $$ [Hy' Hiy']
        · iframe Hy' Hiy'
        iapply wpi_wand $$ Hchk
        iintro %_ ⟨Hy'', _⟩
        dsimp only [D]
        iframe Hx' Hix' Hy'' Hiy'
    iexists D
    isplitr; · ipureintro; exact hDeref
    isplitl [Hx Hy]; · dsimp only [D, plx, ply]; iframe Hx Hix Hy Hiy
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hx, _, Hy, _⟩
    have hmfn_eq : ctx.mfn = swapU64Mfn := rfl
    have hctx_krate : ctx.krate = borrowsCrate := rfl
    have hctx_ptr : ctx.ptrSize = 8 := rfl
    have hpc_bdl : pc0.bundle = borrowsBundle := rfl
    have hpc_prog : pc0.env.prog = borrowsMonoProg := rfl
    have hap' : arg_ptrs.length = 2 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hap'
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }, { raw := mkName 2 }] := rfl
    ihave ⟨Ha1, Ha2⟩ := borrows_unpack_args_2 pc0.env fr0 ctx.mfn.args
      { raw := mkName 1 } { raw := mkName 2 } hmfn_args p1 p2
      (.Ptr plx.ptr, refMutU64Ty) (.Ptr ply.ptr, refMutU64Ty) $$ Hargs
    have hret_ty_eq : ci.callee_ret_ty = unitTy :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some unitTy from rfl).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq] at hlay0
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    have hlay0' : (unitTy.layout? X86_64) = some (.Sized sz0 al0) := borrows_unit_layout
    rw [hlay0'] at hlay0; injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0 h_al0
    subst hsz0 h_al0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    iunfold live_frame_arg_pts at Ha1 Ha2
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = refMutU64Ty := by
      have h1 : fr0.func.locals.get { raw := mkName 1 } = some refMutU64Ty := by
        rw [hp.2.1]; rfl
      rw [h1] at hfty1; cases hfty1; rfl
    subst hfty1'
    have hlay1' : refMutU64Ty.layout? X86_64 = some (.Sized sz8 al8) := borrows_refMutU64_layout
    rw [hlay1'] at hlay1; injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1 hal1
    subst hsz1 hal1
    icases Ha2 with ⟨%id2, %sz2', %al2', %ty2', %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have hfty2' : ty2' = refMutU64Ty := by
      have h2 : fr0.func.locals.get { raw := mkName 2 } = some refMutU64Ty := by
        rw [hp.2.1]; rfl
      rw [h2] at hfty2; cases hfty2; rfl
    subst hfty2'
    have hlay2' : refMutU64Ty.layout? X86_64 = some (.Sized sz8 al8) := borrows_refMutU64_layout
    rw [hlay2'] at hlay2; injection hlay2 with hlay2_eq; injection hlay2_eq with hsz2 hal2
    subst hsz2 hal2
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
      cases p2; exact congrArg (ThinPointer.mk _) hprov2
    irevert Hp1 Hp2; dsimp only; rw [hp1_eq, hp2_eq, borrows_stackPlace_widen_eq, borrows_stackPlace_widen_eq]; iintro Hp1 Hp2
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hloc1
    have hloc2' : fr0.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [← hp2_eq]; exact hloc2
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0],
                              state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hfr0_fn : fr0.func = swapU64Mfn := hp.2.1
    have hperm0 : fr0.locals.entries.Perm
        [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2)] := by
      have hp_perm := hp.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm
      exact hp_perm
    have hsort0 : specMapSorted fr0.locals := hp.2.2.2.2.2.1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id2 .Stack p2.addr sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    have hget3_none : fr0.locals.get { raw := mkName 3 } = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have htok_u64_eq : ∀ (id : AllocId) (ba : Address),
        stackSlotTok (GF := GF) X86_64 id .Stack ba
          ({ signed := .Unsigned, size := { raw := 8 } } : IntType).size
          (min { log2 := ({ signed := .Unsigned, size := { raw := 8 } } : IntType).size.bytes.toNat.log2 }
            (Target.intMaxAlign X86_64)) =
        stackSlotTok (GF := GF) X86_64 id .Stack ba sz8 al8 := fun _ _ => rfl
    have huninit_u64_eq : ∀ (p : MrPlace),
        live_place_pts_uninit (GF := GF) X86_64 pc0.env p (.own 1)
          (.Int { signed := .Unsigned, size := { raw := 8 } }) =
        live_place_pts_uninit (GF := GF) X86_64 pc0.env p (.own 1) u64Ty := fun _ => rfl
    have hpts_u64_eq : ∀ (p : MrPlace) (v : MrValue),
        live_place_pts (GF := GF) X86_64 pc0.env p (.own 1) v
          (.Int { signed := .Unsigned, size := { raw := 8 } }) =
        live_place_pts (GF := GF) X86_64 pc0.env p (.own 1) v u64Ty := fun _ _ => rfl
    have hmk_lp0 : alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 ⊢@{IProp GF}
        localPlace X86_64 fr0 0 id0 ret_ptr.addr unitTy sz0 al0 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfr0_fn]; rfl, hloc0⟩)
      iexact H
    have hmk_lp1 : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr0 1 id1 p1.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfr0_fn]; rfl, hloc1'⟩)
      iexact H
    have hmk_lp2 : alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr0 2 id2 p2.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfr0_fn]; rfl, hloc2'⟩)
      iexact H
    ihave #Hlp0_0 := hmk_lp0 $$ Hinfo0
    ihave #Hlp1_0 := hmk_lp1 $$ Hinfo1
    ihave #Hlp2_0 := hmk_lp2 $$ Hinfo2
    -- 1. StorageLive 0 (skip)
    iapply (last_storageLive_skip (by rfl))
    iintro %st1 %hst01
    -- 2. StorageLive 3 (raw fresh u64)
    last_storage_live_raw
    iintro %fr_sl3 %⟨hst_sl3, hfn_sl3, hsort_sl3⟩
    have hfr_sl3_eq : fr_sl3 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse)
        (hst_sl3.symm.trans (hst01.trans hfr0_th))
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl3_eq]; exact hget3_none)
    iintro %id3 %ba3 %fr3 %st3 %⟨_, _, _, hsort3, hfn3, hloc3, hoth3, hst3⟩ Htok3 Hun3
    irevert Htok3 Hun3; rw [htok_u64_eq id3 ba3, borrows_stackPlace_widen_eq, huninit_u64_eq]
    iintro Htok3 Hun3
    icases stackSlotTok_extract_info id3 .Stack ba3 sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
    have hget3_3 : fr3.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hloc3, hfr_sl3_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self fr0.locals { raw := mkName 3 } _
    have hget0_3 : fr3.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hoth3 { raw := mkName 0 } (by decide), hfr_sl3_eq]; exact hloc0
    have hget1_3 : fr3.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hoth3 { raw := mkName 1 } (by decide), hfr_sl3_eq]; exact hloc1'
    have hget2_3 : fr3.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hoth3 { raw := mkName 2 } (by decide), hfr_sl3_eq]; exact hloc2'
    have hget4_none3 : fr3.locals.get { raw := mkName 4 } = none := by
      rw [hoth3 { raw := mkName 4 } (by decide), hfr_sl3_eq]
      exact localName_specMap_get_none_of_perm hperm0 (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have hget5_none3 : fr3.locals.get { raw := mkName 5 } = none := by
      rw [hoth3 { raw := mkName 5 } (by decide), hfr_sl3_eq]
      exact localName_specMap_get_none_of_perm hperm0 (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have hlp0_3 : alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz0 al0 ⊢@{IProp GF}
        localPlace X86_64 fr3 0 id0 ret_ptr.addr unitTy sz0 al0 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn3]; rfl, hget0_3⟩)
      iexact H
    have hlp1_3 : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr3 1 id1 p1.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn3]; rfl, hget1_3⟩)
      iexact H
    have hlp2_3 : alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr3 2 id2 p2.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn3]; rfl, hget2_3⟩)
      iexact H
    have hlp3_3 : alloc_info (T := X86_64) id3 .Stack ba3 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr3 3 id3 ba3 u64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn3]; rfl, hget3_3⟩)
      iexact H
    ihave #Hlp0_3 := hlp0_3 $$ Hinfo0
    ihave #Hlp1_3 := hlp1_3 $$ Hinfo1
    ihave #Hlp2_3 := hlp2_3 $$ Hinfo2
    ihave #Hlp3_3 := hlp3_3 $$ Hinfo3
    -- 3. _3 := Copy(*_1)
    iapply (borrows_step_copyDeref_u64 (ctx := ctx) (ci := ci) (st := st3)
      hpc_bdl hpc_prog ⟨hctx_krate, hctx_ptr⟩ 3 1 .Mut true fr3
      (by rw [hst3, Thread.curFrame_append_singleton])
      id3 ba3 sz8 al8 id1 p1.addr sz8 al8 refMutU64Ty plx (Int.ofNat vx.toNat)
      rfl (borrows_u64_canRepresent_uint64 vx) (Or.inl rfl))
      $$ Hlp3_3 Hlp1_3 [Hun3] [Hp1] [Hx] Hix
    · iexact Hun3
    · iexact Hp1
    · iexact Hx
    iintro Hp3 Hp1 Hx %st4 %hst4
    rcases borrows_sameRuntime_frame hst4 hst3 with ⟨fr4, hst4_eq, hfn4, hloc4⟩
    -- 4. StorageLive 4
    last_storage_live_raw
    iintro %fr_sl4 %⟨hst_sl4, _, _⟩
    have hfr_sl4_eq : fr_sl4 = fr4 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst4_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl4_eq, hloc4]; exact hget4_none3)
    iintro %id4 %ba4 %fr4' %st4' %⟨_, _, _, hsort4', hfn4', hloc4', hoth4', hst4'⟩ Htok4 Hun4
    irevert Htok4 Hun4; rw [htok_u64_eq id4 ba4, borrows_stackPlace_widen_eq, huninit_u64_eq]
    iintro Htok4 Hun4
    icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
    have hget4_4' : fr4'.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hloc4', hfr_sl4_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self fr4.locals { raw := mkName 4 } _
    have hget1_4' : fr4'.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hoth4' { raw := mkName 1 } (by decide), hfr_sl4_eq, hloc4]; exact hget1_3
    have hget2_4' : fr4'.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hoth4' { raw := mkName 2 } (by decide), hfr_sl4_eq, hloc4]; exact hget2_3
    have hget3_4' : fr4'.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hoth4' { raw := mkName 3 } (by decide), hfr_sl4_eq, hloc4]; exact hget3_3
    have hget0_4' : fr4'.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hoth4' { raw := mkName 0 } (by decide), hfr_sl4_eq, hloc4]; exact hget0_3
    have hlp2_4' : alloc_info (T := X86_64) id2 .Stack p2.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr4' 2 id2 p2.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn4']; rfl, hget2_4'⟩)
      iexact H
    have hlp4_4' : alloc_info (T := X86_64) id4 .Stack ba4 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr4' 4 id4 ba4 u64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfn4']; rfl, hget4_4'⟩)
      iexact H
    ihave #Hlp2_4' := hlp2_4' $$ Hinfo2
    ihave #Hlp4_4' := hlp4_4' $$ Hinfo4
    -- 5. _4 := Copy(*_2)
    iapply (borrows_step_copyDeref_u64 (ctx := ctx) (ci := ci) (st := st4')
      hpc_bdl hpc_prog ⟨hctx_krate, hctx_ptr⟩ 4 2 .Mut true fr4'
      (by rw [hst4', Thread.curFrame_append_singleton])
      id4 ba4 sz8 al8 id2 p2.addr sz8 al8 refMutU64Ty ply (Int.ofNat vy.toNat)
      rfl (borrows_u64_canRepresent_uint64 vy) (Or.inl rfl))
      $$ Hlp4_4' Hlp2_4' [Hun4] [Hp2] [Hy] Hiy
    · iexact Hun4
    · iexact Hp2
    · iexact Hy
    iintro Hp4 Hp2 Hy %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4' with ⟨fr5, hst5_eq, hfn5, hloc5⟩
    have hlp1_5 : alloc_info (T := X86_64) id1 .Stack p1.addr sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr5 1 id1 p1.addr refMutU64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn4']; rfl, by rw [hloc5]; exact hget1_4'⟩
      iexact H
    have hlp4_5 : alloc_info (T := X86_64) id4 .Stack ba4 sz8 al8 ⊢@{IProp GF}
        localPlace X86_64 fr5 4 id4 ba4 u64Ty sz8 al8 := by
      unfold localPlace; iintro H; isplitr
      · ipureintro; exact ⟨by rw [hfn5, hfn4']; rfl, by rw [hloc5]; exact hget4_4'⟩
      iexact H
    ihave #Hlp1_5 := hlp1_5 $$ Hinfo1
    ihave #Hlp4_5 := hlp4_5 $$ Hinfo4
    -- 6. (*_1) := Move(_4)
    iapply (borrows_step_derefStore_u64 (ctx := ctx) (ci := ci) (st := st5)
      hpc_bdl hpc_prog ⟨hctx_krate, hctx_ptr⟩ 1 4 .Mut true fr5
      (by rw [hst5_eq, Thread.curFrame_append_singleton])
      id1 p1.addr sz8 al8 id4 ba4 sz8 al8 refMutU64Ty plx (Int.ofNat vx.toNat) (Int.ofNat vy.toNat)
      rfl (borrows_u64_canRepresent_uint64 vy) rfl)
      $$ Hlp1_5 Hlp4_5 [Hp1] [Hx] Hix [Hp4]
    · iexact Hp1
    · iexact Hx
    · iexact Hp4
    iintro Hp1 Hx Hun4 %st6 %hst6
    rcases borrows_sameRuntime_frame hst6 hst5_eq with ⟨fr6, hst6_eq, hfn6, hloc6⟩
    -- 7. StorageDead 4
    last_storage_dead_raw_uninit
    iintro %fr_sd4 %⟨hst_sd4, _, _⟩
    have hfr_sd4_eq : fr_sd4 = fr6 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd4.symm.trans hst6_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    iexists id4, ⟨ba4, some (id4, ())⟩
    isplitr; · (ipureintro; exact ⟨by rw [hfr_sd4_eq, hloc6, hloc5, hloc4', hfr_sl4_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _, rfl⟩)
    isplitl [Htok4]; · (dsimp only; rw [htok_u64_eq id4 ba4]; iexact Htok4)
    isplitl [Hun4]; · (rw [borrows_stackPlace_widen_eq, huninit_u64_eq]; iexact Hun4)
    iintro %locs7 %fr7 %st7 %⟨hrem4, hsort7, hget4_7, hoth7, hfn7, hloc7, hst7⟩
    have hloc7_eq : locs7 = fr4.locals := by
      rw [hfr_sd4_eq, hloc6, hloc5, hloc4', hfr_sl4_eq] at hrem4
      have hnone4 : fr4.locals.get { raw := mkName 4 } = none := by rw [hloc4]; exact hget4_none3
      rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr4.locals { raw := mkName 4 } _ hnone4] at hrem4
      injection hrem4 with _ h_eq; exact h_eq.symm
    have hget5_none7 : fr7.locals.get { raw := mkName 5 } = none := by
      rw [hloc7, hloc7_eq, hloc4]; exact hget5_none3
    have hget0_7 : fr7.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hloc7, hloc7_eq, hloc4]; exact hget0_3
    have hget1_7 : fr7.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hloc7, hloc7_eq, hloc4]; exact hget1_3
    have hget2_7 : fr7.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hloc7, hloc7_eq, hloc4]; exact hget2_3
    have hget3_7 : fr7.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hloc7, hloc7_eq, hloc4]; exact hget3_3
    -- 8..14: delegate to `swapU64_tail`
    have hfr7_locs : fr7.locals = fr0.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
      rw [hloc7, hloc7_eq, hloc4, hloc3, hfr_sl3_eq]
    iapply (swapU64_tail (ctx := ctx) (ci := ci) TermPost hpc_bdl hpc_prog ⟨hctx_krate, hctx_ptr⟩
      hmfn_eq rfl hret_ty_eq px py vx vy ret_ptr p1 p2 id0 id1 id2 id3 ba3 hprov0 hprov1 hprov2
      fr0 fr7 st7 hst7 hfn7 (by rw [hloc7]; exact hsort7) hperm0 hget3_none hfr7_locs hget5_none7 hget0_7 hget2_7 hget3_7)
      $$ Hinfo0 Hinfo2 Hinfo3 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok Hx Hix Hy Hiy

end SwapU64

/-! ## Section 3: Polymorphic `swap_pair_by_val<T>` (`fd 1`) -/

section SwapPairByVal

private theorem checkTyTraitConstLowersAux_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers) :
    ∀ (fuel : Nat),
      (∀ ty pty, checkTyLowersAux krate ptrSize b₁ ty pty fuel = checkTyLowersAux krate ptrSize b₂ ty pty fuel) ∧
      (∀ tr trId, checkTraitRefLowersAux krate ptrSize b₁ tr trId fuel = checkTraitRefLowersAux krate ptrSize b₂ tr trId fuel) ∧
      (∀ c pc, checkConstLowersAux krate ptrSize b₁ c pc fuel = checkConstLowersAux krate ptrSize b₂ c pc fuel)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | fuel' + 1 => by
    obtain ⟨ihTy, ihTr, ihC⟩ :=
      checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn fuel'
    refine ⟨fun ty pty => ?_, fun tr trId => ?_, fun c pc => ?_⟩
    · conv => lhs; unfold checkTyLowersAux
      conv => rhs; unfold checkTyLowersAux
      simp only [hpoly, hdyn, isU8PolyTy, ihTy, ihTr, ihC]
    · conv => lhs; unfold checkTraitRefLowersAux
      conv => rhs; unfold checkTraitRefLowersAux
      simp only [htr, ihTy, ihTr, ihC]
    · conv => lhs; unfold checkConstLowersAux
      conv => rhs; unfold checkConstLowersAux
      simp only [ihTy, ihTr, ihC]

private theorem checkPlaceOpLowersAux_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers) :
    ∀ (fuel : Nat),
      (∀ p mp, checkPlaceLowersAux krate ptrSize b₁ p mp fuel = checkPlaceLowersAux krate ptrSize b₂ p mp fuel) ∧
      (∀ op expr, checkOperandLowersAux krate ptrSize b₁ op expr fuel = checkOperandLowersAux krate ptrSize b₂ op expr fuel) ∧
      (∀ c expr, checkConstOperandLowers krate ptrSize b₁ c expr fuel = checkConstOperandLowers krate ptrSize b₂ c expr fuel) := by
  obtain ⟨hTy64, hTr64, hC64⟩ := checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn 64
  have hTy : checkTyLowers krate ptrSize b₁ = checkTyLowers krate ptrSize b₂ := by
    funext ty pty; exact hTy64 ty pty
  have hC : checkConstLowers krate ptrSize b₁ = checkConstLowers krate ptrSize b₂ := by
    funext c pc; exact hC64 c pc
  have hTyL : checkTyListLowersAux krate ptrSize b₁ = checkTyListLowersAux krate ptrSize b₂ := by
    funext tys ptys f
    unfold checkTyListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).1]
  have hCL : checkConstListLowersAux krate ptrSize b₁ = checkConstListLowersAux krate ptrSize b₂ := by
    funext cs pcs f
    unfold checkConstListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.2]
  have hCoerce : checkCoerceMetadataPtr krate ptrSize b₁ = checkCoerceMetadataPtr krate ptrSize b₂ := by
    funext ty inner expected
    unfold checkCoerceMetadataPtr
    simp only [hpoly, hTy]
  intro fuel
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ fuel' ih =>
    obtain ⟨ihP, ihO, ihCO⟩ := ih
    refine ⟨fun p mp => ?_, fun op expr => ?_, fun c expr => ?_⟩
    · conv => lhs; unfold checkPlaceLowersAux
      conv => rhs; unfold checkPlaceLowersAux
      simp only [hpoly, hTy, hC, hTyL, hCL, isUsizePolyTy, ihP, ihO]
    · conv => lhs; unfold checkOperandLowersAux
      conv => rhs; unfold checkOperandLowersAux
      simp only [hpoly, hTy, hCoerce, isUsizePolyTy, ihP, ihCO]
    · conv => lhs; unfold checkConstOperandLowers
      conv => rhs; unfold checkConstOperandLowers
      simp only [hpoly, hglob, hTy, hC, isU32PolyTy, isUnitPolyTy, ihCO]

private theorem checkRvalueLowers_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers)
    (rval : MiniRust.LLBC.Rvalue) (destTy : MiniRust.LLBC.Ty) (expr : PolyValueExpr) :
    checkRvalueLowers krate ptrSize b₁ rval destTy expr =
      checkRvalueLowers krate ptrSize b₂ rval destTy expr := by
  obtain ⟨hTy64, hTr64, hC64⟩ := checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn 64
  obtain ⟨hP64, hO64, _⟩ := checkPlaceOpLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hglob hdyn 64
  have hTy : checkTyLowers krate ptrSize b₁ = checkTyLowers krate ptrSize b₂ := by funext t p; exact hTy64 t p
  have hTr : checkTraitRefLowers krate ptrSize b₁ = checkTraitRefLowers krate ptrSize b₂ := by funext t p; exact hTr64 t p
  have hC : checkConstLowers krate ptrSize b₁ = checkConstLowers krate ptrSize b₂ := by funext c p; exact hC64 c p
  have hP : checkPlaceLowers krate ptrSize b₁ = checkPlaceLowers krate ptrSize b₂ := by funext p mp; exact hP64 p mp
  have hO : checkOperandLowers krate ptrSize b₁ = checkOperandLowers krate ptrSize b₂ := by funext o e; exact hO64 o e
  have hOL : ∀ ops es, checkOperandListLowers krate ptrSize b₁ ops es = checkOperandListLowers krate ptrSize b₂ ops es := by
    intro ops; induction ops with
    | nil => intro es; cases es <;> rfl
    | cons o os ih => intro es; cases es with
      | nil => rfl
      | cons e es' => simp only [checkOperandListLowers, hO, ih es']
  have hTyL : checkTyListLowersAux krate ptrSize b₁ = checkTyListLowersAux krate ptrSize b₂ := by
    funext tys ptys f; unfold checkTyListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).1]
  have hTrL : checkTraitRefListLowersAux krate ptrSize b₁ = checkTraitRefListLowersAux krate ptrSize b₂ := by
    funext trs ptrs f; unfold checkTraitRefListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.1]
  have hCL : checkConstListLowersAux krate ptrSize b₁ = checkConstListLowersAux krate ptrSize b₂ := by
    funext cs pcs f; unfold checkConstListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.2]
  have hFP : checkFnPtrLowers krate ptrSize b₁ = checkFnPtrLowers krate ptrSize b₂ := by
    funext fp cal; unfold checkFnPtrLowers; simp only [hTy, hTr, hTyL, hTrL, hCL]
  have hUL : checkUnsizeLeafLowers krate ptrSize b₁ = checkUnsizeLeafLowers krate ptrSize b₂ := by
    funext md st dt op e; unfold checkUnsizeLeafLowers
    simp only [hpoly, hTy, hTr, hC, hO, hTyL, hTrL, hCL, isUsizePolyTy, isVTablePtrPolyTy]
  have hCast : checkCastLowers krate ptrSize b₁ = checkCastLowers krate ptrSize b₂ := by
    funext ck op dt e; unfold checkCastLowers
    simp only [hpoly, hTy, hO, hFP, hUL, isU32PolyTy, isU8PolyTy, isCharPolyTy]
  have hCoerce : checkCoerceMetadataPtr krate ptrSize b₁ = checkCoerceMetadataPtr krate ptrSize b₂ := by
    funext ty inner expected; unfold checkCoerceMetadataPtr; simp only [hpoly, hTy]
  unfold checkRvalueLowers
  simp only [hpoly, hTy, hC, hP, hO, hOL, hCast, hCoerce,
    isVTablePtrPolyTy, isU32PolyTy, isBoolPolyTy, isUsizePolyTy]

private def isSimpleFlatCert : AstBlockCert → Bool
  | .step (.storageLive _) r => isSimpleFlatCert r
  | .step (.storageDead _) r => isSimpleFlatCert r
  | .step (.assignSimple _) r => isSimpleFlatCert r
  | .deadTerm .returnStmt => true
  | _ => false

private theorem checkAstBlockLowers_simple_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers)
    (pf : PolyFunction) (argCount : Nat) (userLocals : List Nat)
    (allowEmpty inCleanup canReturn : Bool) (expectedKind : BbKind)
    (disabledBrks : List Nat) :
    ∀ (fuel : Nat) (cert : AstBlockCert) (curBb stmtIdx : Nat)
      (exits : PolyStructuredExits) (stmts : List MiniRust.LLBC.Statement),
      isSimpleFlatCert cert = true →
      checkAstBlockLowers krate ptrSize b₁ pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts cert fuel =
      checkAstBlockLowers krate ptrSize b₂ pf argCount userLocals
        allowEmpty inCleanup canReturn expectedKind disabledBrks curBb stmtIdx exits stmts cert fuel
  | 0, _, _, _, _, _, _ => rfl
  | 1, cert, curBb, stmtIdx, exits, stmts, hsimple => by
    cases cert with
    | step scert _ =>
      cases stmts <;> simp only [checkAstBlockLowers, checkAstStepCont]
    | deadTerm scert =>
      cases stmts <;> simp only [checkAstBlockLowers, checkAstStepDead]
    | _ => cases hsimple
  | f'' + 2, cert, curBb, stmtIdx, exits, stmts, hsimple => by
    have hP := (checkPlaceOpLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hglob hdyn 64).1
    have hRv := checkRvalueLowers_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hglob hdyn
    cases cert with
    | step scert rcert =>
      cases scert with
      | storageLive _ =>
        simp only [isSimpleFlatCert] at hsimple
        cases stmts with
        | nil => rfl
        | cons stmt rest =>
          cases stmt <;> simp only [checkAstBlockLowers, checkAstStepCont,
            checkAstBlockLowers_simple_congr (krate := krate) (ptrSize := ptrSize)
              hpoly htr hglob hdyn pf argCount userLocals allowEmpty inCleanup canReturn expectedKind
              disabledBrks f'' rcert _ _ _ _ hsimple]
      | storageDead _ =>
        simp only [isSimpleFlatCert] at hsimple
        cases stmts with
        | nil => rfl
        | cons stmt rest =>
          cases stmt <;> simp only [checkAstBlockLowers, checkAstStepCont,
            checkAstBlockLowers_simple_congr (krate := krate) (ptrSize := ptrSize)
              hpoly htr hglob hdyn pf argCount userLocals allowEmpty inCleanup canReturn expectedKind
              disabledBrks f'' rcert _ _ _ _ hsimple]
      | assignSimple _ =>
        simp only [isSimpleFlatCert] at hsimple
        cases stmts with
        | nil => rfl
        | cons stmt rest =>
          cases stmt <;> simp only [checkAstBlockLowers, checkAstStepCont, checkPlaceLowers, hP, hRv,
            checkAstBlockLowers_simple_congr (krate := krate) (ptrSize := ptrSize)
              hpoly htr hglob hdyn pf argCount userLocals allowEmpty inCleanup canReturn expectedKind
              disabledBrks f'' rcert _ _ _ _ hsimple]
      | _ => cases hsimple
    | deadTerm scert =>
      cases scert with
      | returnStmt =>
        cases stmts with
        | nil => rfl
        | cons stmt rest =>
          cases stmt <;> simp only [checkAstBlockLowers, checkAstStepDead]
      | _ => cases hsimple
    | _ => cases hsimple

private theorem checkAstFunLowers_simple_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction} {cert : AstFunCert}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers)
    (hsimple : isSimpleFlatCert cert.bodyCert = true) :
    checkAstFunLowers krate ptrSize b₁ fd pf cert =
      checkAstFunLowers krate ptrSize b₂ fd pf cert := by
  have hTy64 := (checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn 64).1
  have hSb : ∀ sbl pfl, checkSbLocalsLower krate ptrSize b₁ sbl pfl = checkSbLocalsLower krate ptrSize b₂ sbl pfl := by
    intro sbl pfl; unfold checkSbLocalsLower; simp only [checkTyLowers, hTy64]
  unfold checkAstFunLowers
  cases fd.body with
  | none => rfl
  | some sb =>
    simp only [hSb, checkAstBlockLowers_simple_congr hpoly htr hglob hdyn pf sb.argCount
      (sb.locals.map (·.index)) true false true .Regular [] cert.fuel cert.bodyCert 0 sb.argCount
      PolyStructuredExits.empty sb.body.statements hsimple]

private def swapPairByValCert : AstFunCert :=
  { bodyCert :=
      .step (.storageLive true)
      (.step (.storageLive false)
      (.step (.assignSimple true)
      (.step (.storageLive false)
      (.step (.assignSimple true)
      (.step (.assignSimple true)
      (.step (.storageDead false)
      (.step (.storageDead false)
      (.deadTerm .returnStmt))))))))
    fuel := 32 }

private def swapPairCert : AstFunCert :=
  { bodyCert :=
      .step (.storageLive true)
      (.step (.storageLive false)
      (.step (.assignSimple true)
      (.step (.storageLive false)
      (.step (.assignSimple true)
      (.step (.assignSimple true)
      (.step (.storageDead false)
      (.step (.storageLive false)
      (.step (.assignSimple true)
      (.step (.assignSimple true)
      (.step (.storageDead false)
      (.step (.assignSimple false)
      (.step (.storageDead false)
      (.deadTerm .returnStmt)))))))))))))
    fuel := 32 }

private theorem swapPairByVal_cert_ok :
    checkAstFunLowers borrowsCrate 8 borrowsBundle swapPairByValFd swapPairByValPf swapPairByValCert = true := by
  decide

private theorem swapPair_cert_ok :
    checkAstFunLowers borrowsCrate 8 borrowsBundle swapPairFd swapPairPf swapPairCert = true := by
  decide

theorem swapPairByVal_lowered (o : LayoutOracle) :
    AstFunLowered borrowsCrate 8 { borrowsBundle with oracle := o } swapPairByValFd swapPairByValPf :=
  checkAstFunLowers_sound (cert := swapPairByValCert)
    ((checkAstFunLowers_simple_congr (b₁ := { borrowsBundle with oracle := o }) (b₂ := borrowsBundle)
      rfl rfl rfl rfl rfl).trans swapPairByVal_cert_ok)

theorem swapPair_lowered (o : LayoutOracle) :
    AstFunLowered borrowsCrate 8 { borrowsBundle with oracle := o } swapPairFd swapPairPf :=
  checkAstFunLowers_sound (cert := swapPairCert)
    ((checkAstFunLowers_simple_congr (b₁ := { borrowsBundle with oracle := o }) (b₂ := borrowsBundle)
      rfl rfl rfl rfl rfl).trans swapPair_cert_ok)

theorem swapPairByVal_noDrop :
    ∀ bid pbb, (bid, pbb) ∈ swapPairByValPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall : swapPairByValPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by decide
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

private theorem borrows_placeLowersAux_fieldLocal {bundle : PolyBundle} {n i : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr} {fuel : Nat}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hpl : checkPlaceLowersAux borrowsCrate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none i), ty := ty } mp (fuel + 1) = true) :
    mp = .Field (.Local n) i := by
  rcases hi with rfl | rfl <;> (
    cases mp with
    | Field mRoot j =>
      unfold checkPlaceLowersAux at hpl
      simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
      cases j with
      | zero =>
        try (cases hfuel : fuel with
          | zero => rw [hfuel] at hpl; unfold checkPlaceLowersAux at hpl; cases hpl
          | succ f' => rw [hfuel] at hpl; rw [borrows_placeLowersAux_local hpl])
        try cases hpl
      | succ j' =>
        try (cases j' with
          | zero =>
            cases hfuel : fuel with
            | zero => rw [hfuel] at hpl; unfold checkPlaceLowersAux at hpl; cases hpl
            | succ f' => rw [hfuel] at hpl; rw [borrows_placeLowersAux_local hpl]
          | succ k => cases hpl)
        try cases hpl
    | _ =>
      unfold checkPlaceLowersAux at hpl
      simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl)

theorem borrows_placeLowers_fieldLocal {bundle : PolyBundle} {n i : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hpl : PlaceLowers borrowsCrate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none i), ty := ty } mp) :
    mp = .Field (.Local n) i :=
  borrows_placeLowersAux_fieldLocal hi hnn hnb hnd hpl

theorem borrows_opLowers_moveFieldLocal {bundle : PolyBundle} {n i : Nat} {sty ty : MiniRust.LLBC.Ty}
    {mOp : PolyValueExpr}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hop : OperandLowers borrowsCrate 8 bundle
      (.Move { kind := .Projection { kind := .Local n, ty := sty } (.Field none i), ty := ty }) mOp) :
    mOp = .Load (.Field (.Local n) i) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    exact congrArg PolyValueExpr.Load (borrows_placeLowersAux_fieldLocal hi hnn hnb hnd hop)
  | _ => cases hop

private theorem borrows_placeLowersAux_fieldDerefLocal {bundle : PolyBundle} {n i : Nat} {rty sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr} {fuel : Nat}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hpl : checkPlaceLowersAux borrowsCrate 8 bundle
      { kind := .Projection { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
          (.Field none i), ty := ty } mp (fuel + 1) = true) :
    ∃ pt, mp = .Field (.Deref (.Load (.Local n)) pt) i ∧
      TyLowers borrowsCrate 8 bundle sty pt := by
  rcases hi with rfl | rfl <;> (
    cases mp with
    | Field mRoot j =>
      unfold checkPlaceLowersAux at hpl
      simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
      cases j with
      | zero =>
        try (cases hfuel : fuel with
          | zero => rw [hfuel] at hpl; unfold checkPlaceLowersAux at hpl; cases hpl
          | succ f' =>
            rw [hfuel] at hpl
            obtain ⟨pt, hroot, hty⟩ := borrows_placeLowersAux_derefLocal hpl
            rw [hroot]; exact ⟨pt, rfl, hty⟩)
        try cases hpl
      | succ j' =>
        try (cases j' with
          | zero =>
            cases hfuel : fuel with
            | zero => rw [hfuel] at hpl; unfold checkPlaceLowersAux at hpl; cases hpl
            | succ f' =>
              rw [hfuel] at hpl
              obtain ⟨pt, hroot, hty⟩ := borrows_placeLowersAux_derefLocal hpl
              rw [hroot]; exact ⟨pt, rfl, hty⟩
          | succ k => cases hpl)
        try cases hpl
    | _ =>
      unfold checkPlaceLowersAux at hpl
      simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl)

theorem borrows_placeLowers_fieldDerefLocal {bundle : PolyBundle} {n i : Nat} {rty sty ty : MiniRust.LLBC.Ty}
    {mp : PolyPlaceExpr}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hpl : PlaceLowers borrowsCrate 8 bundle
      { kind := .Projection { kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }
          (.Field none i), ty := ty } mp) :
    ∃ pt, mp = .Field (.Deref (.Load (.Local n)) pt) i ∧
      TyLowers borrowsCrate 8 bundle sty pt :=
  borrows_placeLowersAux_fieldDerefLocal hi hnn hnb hnd hpl

theorem borrows_opLowers_copyFieldDerefLocal {bundle : PolyBundle} {n i : Nat} {rty sty ty : MiniRust.LLBC.Ty}
    {mOp : PolyValueExpr}
    (hi : i = 0 ∨ i = 1)
    (hnn : isNonNullTy borrowsCrate sty = false)
    (hnb : isLoweredBoxTy borrowsCrate sty = false)
    (hnd : isDynMetadataTy borrowsCrate sty = false)
    (hop : OperandLowers borrowsCrate 8 bundle
      (.Copy ({ kind := .Projection ({ kind := .Projection { kind := .Local n, ty := rty } .Deref, ty := sty }) (.Field none i), ty := ty })) mOp) :
    ∃ pt, mOp = .Load (.Field (.Deref (.Load (.Local n)) pt) i) ∧
      TyLowers borrowsCrate 8 bundle sty pt := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    obtain ⟨pt, hmp, hty⟩ := borrows_placeLowersAux_fieldDerefLocal hi hnn hnb hnd hop
    exact ⟨pt, congrArg PolyValueExpr.Load hmp, hty⟩
  | _ => cases hop

theorem borrows_rvalueLowers_adt2 {bundle : PolyBundle} {ref : MiniRust.LLBC.TypeDeclRef}
    {op0 op1 : MiniRust.LLBC.Operand} {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnn : isNonNullRef borrowsCrate ref = false)
    (hnb : isLoweredBoxTy borrowsCrate dty = false)
    (hnd : isDynMetadataTy borrowsCrate dty = false)
    (hrv : RvalueLowers borrowsCrate 8 bundle
      (.Aggregate (.Adt ref none none) [op0, op1]) dty mR) :
    ∃ mOp0 mOp1 pt, mR = .Tuple [mOp0, mOp1] pt ∧
      TyLowers borrowsCrate 8 bundle dty pt ∧
      OperandLowers borrowsCrate 8 bundle op0 mOp0 ∧
      OperandLowers borrowsCrate 8 bundle op1 mOp1 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrv
  simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hrv
  cases mR with
  | Tuple vals pt =>
    simp only [Bool.and_eq_true] at hrv
    rcases hrv with ⟨hty, hops⟩
    cases vals with
    | nil => unfold checkOperandListLowers at hops; cases hops
    | cons m0 rest =>
      cases rest with
      | nil =>
        unfold checkOperandListLowers at hops
        simp only [Bool.and_eq_true] at hops
        unfold checkOperandListLowers at hops
        cases hops.2
      | cons m1 rest2 =>
        cases rest2 with
        | cons _ _ =>
          unfold checkOperandListLowers at hops
          simp only [Bool.and_eq_true] at hops
          unfold checkOperandListLowers at hops
          simp only [Bool.and_eq_true] at hops
          unfold checkOperandListLowers at hops
          cases hops.2.2
        | nil =>
          unfold checkOperandListLowers at hops
          simp only [Bool.and_eq_true] at hops
          unfold checkOperandListLowers at hops
          simp only [Bool.and_eq_true] at hops
          exact ⟨m0, m1, pt, rfl, hty, hops.1, hops.2.1⟩
  | _ => cases hrv

@[reducible] def llbcPairByValRef : MiniRust.LLBC.TypeDeclRef :=
  { id := 1
    generics :=
      { types := [.TypeVar { depth := 0, id := 0 }]
        constGenerics := []
        traitRefs :=
          [ { kind := .Clause { depth := 0, id := 0 }, traitDeclId := 0
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } },
            { kind := .Clause { depth := 0, id := 1 }, traitDeclId := 1
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } } ] } }

@[reducible] private def llbcPairCopyRef : MiniRust.LLBC.TypeDeclRef :=
  { id := 1
    generics :=
      { types := [.TypeVar { depth := 0, id := 0 }]
        constGenerics := []
        traitRefs :=
          [ { kind := .Clause { depth := 0, id := 0 }, traitDeclId := 0
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } },
            { kind := .Clause { depth := 0, id := 2 }, traitDeclId := 1
              traitGenerics := { types := [.TypeVar { depth := 0, id := 0 }], constGenerics := [], traitRefs := [] } } ] } }

theorem borrows_tyLowers_pairByVal {o : LayoutOracle} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 { borrowsBundle with oracle := o } (.Adt llbcPairByValRef) pt) :
    pt = 8 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_tyLowers_pairCopy {o : LayoutOracle} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 { borrowsBundle with oracle := o } (.Adt llbcPairCopyRef) pt) :
    pt = 9 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_tyLowers_var0 {o : LayoutOracle} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 { borrowsBundle with oracle := o } (.TypeVar { depth := 0, id := 0 }) pt) :
    pt = 0 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : ({ borrowsBundle with oracle := o } : PolyBundle).polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_getPolyTy0 (o : LayoutOracle) :
    getPolyTy? { borrowsBundle with oracle := o } 0 = .ok (.TypeVar 0 0) := rfl

private theorem borrows_fresh_getPolyTy0 (o : LayoutOracle) :
    getPolyTy? ({ borrowsBundle with oracle := o } : PolyBundle).withFreshClosures 0 = .ok (.TypeVar 0 0) := by
  unfold getPolyTy?; simp [PolyBundle.withFreshClosures]; rfl

private theorem resolvePoly?_borrows_var0_fresh_elim {b : PolyBundle}
    {env : MonoEnv} {r0 : ResolvedTy} {rest : List ResolvedTy} {r : ResolvedTy}
    (hgp : getPolyTy? b 0 = .ok (.TypeVar 0 0))
    (hty : env.tyArgs = r0 :: rest)
    (h : MiniRust.Poly.resolvePoly? X86_64 b env 0 false 64 = .ok r) :
    r.ty = r0.ty ∧ r.pointee = r0.pointee := by
  unfold MiniRust.Poly.resolvePoly? at h
  rw [hgp] at h
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h
  rw [hty] at h
  have hget : (r0 :: rest)[0]? = some r0 := rfl
  rw [hget] at h
  dsimp only at h
  cases hpo : r0.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at h
  cases h; exact ⟨rfl, rfl⟩

theorem borrows_resolve_var0 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0) :
    rty0.ty = I.resolvedTy.ty ∧ rty0.pointee = I.resolvedTy.pointee := by
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by
    rw [hbundle]; exact borrows_getPolyTy0 o
  have hmap : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by
    dsimp only [InstCtx.monoEnv]
    simp [hI0]
  unfold InstCtx.resolvePoly? at hres0
  unfold MiniRust.Poly.resolvePoly? at hres0
  rw [hgp0] at hres0
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0
  rw [hmap] at hres0
  dsimp only at hres0
  cases hpo : I.resolvedTy.isPointeeOnly <;> simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0
  cases hres0; exact ⟨rfl, rfl⟩

theorem borrows_hasPointeeOnly_false (o : LayoutOracle) :
    ({ borrowsBundle with oracle := o } : PolyBundle).hasPointeeOnly = false :=
  rfl

theorem borrows_var0_evalOwnNoAddr {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (γt : LLBCThreadId) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (TyApp.ofPoly κ 0)).ownNoAddr γt v = I.ownNoAddr γt v := by
  have hresApp : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc κ 0 false 64).trans hres0
  have hrl := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by
    simp [hlen0]
  dsimp only [TyApp.ofPoly] at hresApp ⊢
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
  unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hresApp, hrl, htrs, hgp0, beq_self_eq_true, ↓reduceIte]
  have hno_split : (match v with
      | .bot => some (iprop(⌜False⌝) : IProp GF)
      | .loanMut _ => some iprop(⌜False⌝)
      | .loanShr _ _ => some iprop(⌜False⌝)
      | _ => none) = none := by
    cases v <;> simp_all [LLBCVal.hasOuterLoan]
  cases v with
  | bot => exact absurd rfl hne
  | loanMut _ => simp [LLBCVal.hasOuterLoan] at hno
  | loanShr _ _ => simp [LLBCVal.hasOuterLoan] at hno
  | _ =>
    dsimp only
    split
    · rename_i a ha; rw [harg0] at ha; cases ha
      rw [evalOwnNoAddr.eq_def]; simp only [hI0]
    · rename_i hn; rw [harg0] at hn; cases hn

theorem borrows_var0_concretizes {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (v : LLBCVal) (mv : MrValue) :
    concretizesPoly κ 0 v mv = I.concretizes v mv := by
  have hresApp : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc κ 0 false 64).trans hres0
  have hrl := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by
    simp [hlen0]
  unfold concretizesPoly
  dsimp only [TyApp.ofPoly] at hresApp ⊢
  rw [concretizesApp_poly]
  unfold concretizesPolyApp
  simp only [TyApp.polyWith_true, hresApp, hrl, htrs, hgp0, beq_self_eq_true, ↓reduceIte]
  split
  · rename_i a ha; rw [harg0] at ha; cases ha
    rw [concretizesApp.eq_def]; simp only [hI0]
  · rename_i hn; rw [harg0] at hn; cases hn

theorem borrows_var0_ownPlace {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem)
    {o : LayoutOracle} (hbundle : pc.bundle = { borrowsBundle with oracle := o })
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (TyApp.ofPoly κ 0)).ownPlace γt p v = I.ownPlace γt p v := by
  have hresApp : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc κ 0 false 64).trans hres0
  have hrl := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0 o
  have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by
    simp [hlen0]
  dsimp only [TyApp.ofPoly] at hresApp ⊢
  rw [evalTyAppPreds_poly_ownPlace_typeVar κ hresApp hrl htrs hgp0 harg0 γt p hne hno]
  exact evalTyAppPreds_base_ownPlace κ hI0 γt p v


end SwapPairByVal

end LLBC.Showcases.BorrowsAndLoops
