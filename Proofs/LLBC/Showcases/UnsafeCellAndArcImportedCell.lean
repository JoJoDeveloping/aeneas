/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImported

/-!
# Showcase #4 Companion (`UnsafeCellAndArcImportedCell`): Polymorphic `MyCell<T: Copy>` & `T = bool`

Companion module to `UnsafeCellAndArcImported.lean` addressing Pass-1 review items `[P2-3]` and `[P1-2]`:

1. **`[P2-3]` — Genuinely Polymorphic `MyCell<T: Copy>::get` (`FD[5]`) & `MyCell<T: Copy>::set` (`FD[6]`)
   on Structured LLBC AST (`LAstWP`)**:
   - `myCellGetPolySpec` & `myCellGet_poly_lfn_wp`: 100% structured LLBC AST (`LAstWP`, zero raw CFG
     stepping) verification of `MyCell<T: Copy>::get(&self) -> T` (`FD[5]`), parameterized
     over arbitrary `(o : LayoutOracle)` (`pc.bundle = { arcProgBundle with oracle := o }` or
     `{ arcBundle with oracle := o }`), arbitrary `I : SemTyInterp X86_64 GF pc` satisfying
     `IsCopyInterp I`, arbitrary `tbl : MonoTables`, and arbitrary `mfn ucGetMfn : Function`.
   - `myCellSetPolySpec` & `myCellSet_poly_lfn_wp`: 100% structured LLBC AST (`LAstWP`, zero raw CFG
     stepping) verification of `MyCell<T: Copy>::set(&self, v: T)` (`FD[6]`) over the same
     polymorphic parameters.
   - `myCellGetU64_poly_lfn_spec` & `myCellSetU64_poly_lfn_spec`: recover the concrete `u64`
     `lfn_spec`s directly by instantiating `myCellGet_poly_lfn_wp` and `myCellSet_poly_lfn_wp` at
     `I = semTyInterp_u64_arc pc`.

2. **`[P1-2]` — Non-Vacuous `T = bool` (`T ≠ u64`) `ProgCtx X86_64` & Concrete `MyCell<bool>` Specs**:
   - `myCellBoolValidOracle`: valid `LayoutOracle` for `()`, `UnsafeCell<bool>` (`declId = 4`), and
     `MyCell<bool>` (`declId = 1`), constructed exclusively with genuine `OracleEntry` fields.
   - `myCellBoolProg`: well-formed MiniRust `Program` (`myCellBoolProg_initOk`) containing
     monomorphized `MyCell<bool>::{new, get, set}` and `UnsafeCell<bool>::{new, get}`.
   - `myCellBoolBundle_oracleValid`, `myCellBoolBundle_polyTysWf`, `myCellBoolBundle_oracleExact`,
     `myCellBoolBundle_noCycleStubs`, `mkMyCellBoolProgCtx`, and closed `myCellBoolValidProgCtx : ProgCtx X86_64`
     (discharging all `ProgCtx` invariants and `FnPtrDomValid` with zero vacuous hypotheses).
   - `myCellNewBool_lfn_spec`, `myCellGetBool_lfn_spec`, `myCellSetBool_lfn_spec` (plus parameter-free
     closed `myCellNewBool_closed_lfn_spec`, `myCellGetBool_closed_lfn_spec`,
     `myCellSetBool_closed_lfn_spec` on `myCellBoolValidProgCtx`), derived by instantiating
     `myCellNew_poly_lfn_wp`, `myCellGet_poly_lfn_wp`, and `myCellSet_poly_lfn_wp` at `T = bool`
     (`I = semTyInterp_bool pc`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

local stepindex Nat

namespace LLBC.Showcases.UnsafeCellAndArcImported

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Lib LLBC.Showcases

/-! ## Section 1: Lowering Certificates, Polymorphic Specifications, & Shared `LAstWP` Combinators -/

noncomputable section PolymorphicMyCellDefsAndHelpers

theorem myCellGet_lowered :
    AstFunLowered arcCrate 8 arcBundle myCellGetFd myCellGetPf := by
  arc_prove_lowered_from myCellGet_progLowered

theorem myCellSet_lowered :
    AstFunLowered arcCrate 8 arcBundle myCellSetFd myCellSetPf := by
  arc_prove_lowered_from myCellSet_progLowered

theorem myCellGet_noDrop :
    ∀ bid pbb, (bid, pbb) ∈ myCellGetPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall : myCellGetPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := rfl
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

theorem myCellSet_noDrop :
    ∀ bid pbb, (bid, pbb) ∈ myCellSetPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall : myCellSetPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := rfl
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

/-- Value wrapper `.Tuple [.Tuple [mv]]` for `MyCell<T>` (`MyCell { inner: UnsafeCell { value: mv } }`). -/
@[reducible] def arcMyCellWrapVal (mv : MrValue) : MrValue :=
  .Tuple [.Tuple [mv]]

/-- Polymorphic specification for `MyCell<T: Copy>::get(&self) -> T` (`FD[5]`),
    quantified over any `Copy` semantic type interpretation `I : SemTyInterp X86_64 GF pc`.
    Duplicates `I.ownNoAddr γt lv` so the caller receives ownership of the returned copy `rv = mv`
    while the shared cell retains `I.concretizes lv mv ∗ I.ownNoAddr γt lv`. -/
noncomputable def myCellGetPolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (I : SemTyInterp X86_64 GF pc)
    (sz : Size) (al : Align) (mcTy : MiniRust.Ty) (mcPointee : PointeeInfo)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (lv : LLBCVal) : LFnSpec GF where
  Pre := fun γt args => iprop(
    ∃ mv : MrValue,
      ⌜args = [(.Ptr pl.ptr, .Ptr (.Ref .Immutable mcPointee))] ∧
        ↑N ⊆ F ∧
        pl.aligned = true ∧ pl.ptr.metadata = none ∧
        0 < pl.ptr.thin_pointer.addr ∧ al.isAligned pl.ptr.thin_pointer.addr = true ∧
        SpecInt.inBounds (pl.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      I.concretizes lv mv ∗
      I.ownNoAddr γt lv ∗
      cellShr X86_64 pool N pc.env pl mcTy γ q ∗
      cellVal γ.val (arcMyCellWrapVal mv) ∗
      na_own (GF := GF) pool F ∗
      live_place_inbounds X86_64 pl sz)
  Post := fun γt rv => iprop(
    ∃ mv : MrValue,
      ⌜rv = mv⌝ ∗
      (I.concretizes lv mv ∗ I.ownNoAddr γt lv) ∗
      (I.concretizes lv mv ∗ I.ownNoAddr γt lv ∗
        cellShr X86_64 pool N pc.env pl mcTy γ q ∗
        cellVal γ.val (arcMyCellWrapVal mv)) ∗
      na_own (GF := GF) pool F ∗
      live_place_inbounds X86_64 pl sz)

/-- Polymorphic specification for `MyCell<T: Copy>::set(&self, v: T)` (`FD[6]`),
    quantified over any `Copy` semantic type interpretation `I : SemTyInterp X86_64 GF pc`. -/
noncomputable def myCellSetPolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (I : SemTyInterp X86_64 GF pc)
    (sz : Size) (al : Align) (mcTy : MiniRust.Ty) (mcPointee : PointeeInfo)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (_lv_old lv_new : LLBCVal) : LFnSpec GF where
  Pre := fun γt args => iprop(
    ∃ mv_old mv_new : MrValue,
      ⌜args = [(.Ptr pl.ptr, .Ptr (.Ref .Immutable mcPointee)), (mv_new, I.resolvedTy.ty)] ∧
        ↑N ⊆ F ∧
        pl.aligned = true ∧ pl.ptr.metadata = none ∧
        0 < pl.ptr.thin_pointer.addr ∧ al.isAligned pl.ptr.thin_pointer.addr = true ∧
        SpecInt.inBounds (pl.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      I.concretizes lv_new mv_new ∗
      I.ownNoAddr γt lv_new ∗
      cellShr X86_64 pool N pc.env pl mcTy γ q ∗
      cellVal γ.val (arcMyCellWrapVal mv_old) ∗
      na_own (GF := GF) pool F ∗
      live_place_inbounds X86_64 pl sz)
  Post := fun γt rv => iprop(
    ∃ mv_new : MrValue,
      ⌜rv = unitValue⌝ ∗
      I.concretizes lv_new mv_new ∗
      I.ownNoAddr γt lv_new ∗
      cellShr X86_64 pool N pc.env pl mcTy γ q ∗
      cellVal γ.val (arcMyCellWrapVal mv_new) ∗
      na_own (GF := GF) pool F ∗
      live_place_inbounds X86_64 pl sz)

/-- Extract `(sty, fty)` (`MyCell<T>` and `UnsafeCell<T>`) from statement `idx` (`_dst := &((*_src).0)`). -/
def arcSbRefField0Tys (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) :
    MiniRust.LLBC.Ty × MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Ref { kind := .Projection { ty := sty, .. } _, ty := fty } _)) => (sty, fty)
  | _ => (.Never, .Never)

/-- Extract the copied place's LLBC type from statement `idx` (`_dst := Copy(p)`). -/
def arcSbCopyPlaceTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Use (.Copy p) _)) => p.ty
  | _ => .Never

/-- Extract the destination place's LLBC type from statement `idx` (`.Assign d _`). -/
def arcSbAssignDestTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign d _) => d.ty
  | _ => .Never

/-- Any thin reference `&T` / `&mut T` to a sized pointee has pointer layout `(8, 8)` on `X86_64`. -/
theorem arc_ref_sized_layout {mutbl : Mutability} {pi : PointeeInfo} {sz : Size} {al : Align}
    (hpi : pi.layout = .Sized sz al) :
    (Ty.Ptr (.Ref mutbl pi)).layout? X86_64 = some (.Sized arcSz8 arcAl8) := by
  unfold Ty.layout?
  simp [PtrType.metaKind, hpi, LayoutStrategy.metaKind]
  exact ⟨rfl, rfl⟩

/-- Polymorphic `&MyCell<T>` deref validation against `cellShr ∗ cellVal ∗ na_own ∗ live_place_inbounds`. -/
theorem cellShr_poly_checkValueDeref {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64))
    (sz : Size) (al : Align) (mcTy : MiniRust.Ty) (mcPointee : PointeeInfo)
    (hlay_m : mcTy.layout? X86_64 = some (.Sized sz al))
    (hmc_pt : mcPointee.layout = .Sized sz al)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (hmeta : pl.ptr.metadata = none)
    (γ : CellName) (q : Qp) (v : MrValue) :
    let D := iprop(cellShr X86_64 pool N env pl mcTy γ q ∗
      cellVal γ.val v ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl sz);
    D ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr pl.ptr) (.Ptr (.Ref .Immutable mcPointee))).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
  intro D
  have hptr_eq : pl.ptr = pl.ptr.thin_pointer.widen none := by
    rcases pl with ⟨⟨tp, md⟩, _⟩; dsimp only at hmeta; subst hmeta; rfl
  rw [hptr_eq]
  have hsz_in : env.computeSize mcPointee.layout (pl.ptr.thin_pointer.widen none).metadata = .ret sz := by
    rw [hmc_pt]; rfl
  refine iwp_checkValueDerefLang_ptr_inbounds_vs (E := ⊤) (threadWP env TermPost) NoErrPost tid env
    (pl.ptr.thin_pointer.widen none) (.Ref .Immutable mcPointee) mcPointee sz D D
    rfl hsz_in ?_
  iintro ⟨Hshr, Hval, Hpool, #Hinb⟩
  imod (cell_get_acc (E := ⊤) pool N env pl mcTy γ q v (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$ [Hshr Hval Hpool] with
    ⟨Hpts, HP, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  icases live_place_pts_to_ptr_inbounds_acc env pl (.own 1) v mcTy sz al hlay_m $$
    [Hpts] with ⟨%dq_al, Hpl, Hpi, Hclose_pi⟩
  · iframe Hpts Hinb
  imodintro
  iexists dq_al
  dsimp only [ThinPointer.widen]
  isplitl [Hpi]; · iexact Hpi
  iintro Hpi'
  ihave Hpts' := Hclose_pi $$ Hpl Hpi'
  imod Hclose $$ [Hpts' HP Hpool_diff] with ⟨Hshr', Hval', Hpool'⟩
  · iframe Hpts' HP Hpool_diff
  imodintro
  dsimp only [D]
  iframe Hshr' Hval' Hpool' Hinb

/-- Polymorphic `LAstWP` step for `_dst := &((*_src).0)` projecting `&MyCell<T>` in `_src`
    to `&UnsafeCell<T>` in `_dst`. -/
theorem arc_step_poly_refField0DerefMyCell {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty fty : MiniRust.LLBC.Ty}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Projection
                  { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
                  (.Field none 0),
                ty := fty } .Shared) :: rest)}
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hspec : isSpecialSingleFieldTy arcCrate sty = false)
    (sz : Size) (al : Align)
    (ucTy mcTy : MiniRust.Ty) (mcHead : TupleHeadLayout)
    (ucPointee mcPointee : PointeeInfo)
    (hmc : mcTy = .Tuple [(Size.ZERO, ucTy)] mcHead none)
    (hlay_u : ucTy.layout? X86_64 = some (.Sized sz al))
    (hlay_m : mcTy.layout? X86_64 = some (.Sized sz al))
    (hmc_pt : mcPointee.layout = .Sized sz al)
    (huc_pt : ucPointee.layout = .Sized sz al)
    (huc_inh : ucPointee.inhabited = true)
    (hwf_ref_m : (Ty.Ptr (.Ref .Immutable mcPointee)).Wf X86_64 pc.env.prog)
    (hwf_ref_u : (Ty.Ptr (.Ref .Immutable ucPointee)).Wf X86_64 pc.env.prog)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hres_s : ∀ pt, TyLowers arcCrate 8 pc.bundle sty pt →
      (resolvePoly? X86_64 pc.bundle ctx.κ.monoEnv pt true).map (·.ty) = .ok mcTy)
    (hres_d : ∀ pt, checkSharedRefPolyTy arcCrate pc.bundle fty pt = true →
      resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt = .ok (.Ptr (.Ref .Immutable ucPointee)))
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (pl : MrPlace) (v_uc : MrValue)
    (_hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_align : al.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb : SpecInt.inBounds (pl.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    let refMcTy : MiniRust.Ty := .Ptr (.Ref .Immutable mcPointee);
    let refUcTy : MiniRust.Ty := .Ptr (.Ref .Immutable ucPointee);
    localPlace X86_64 fr dst id_d ba_d refUcTy arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s refMcTy arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) refUcTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refMcTy -∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
    live_place_inbounds X86_64 pl sz -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) refUcTy -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refMcTy -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign { kind := .Local dst, ty := dty }
          (.Ref { kind := .Projection
                    { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
                    (.Field none 0),
                  ty := fty } .Shared) :: rest) post st) := by
  intro refMcTy refUcTy
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hp_uc #Hinb Hcont
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp] at hplD hrlR
  have hmD : mD = .Local dst := arc_placeLowers_local hplD
  subst hmD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_s, pt_d, hmR, hty_s, href_d⟩ :=
    arc_rvalueLowers_refFieldAdtDerefLocal hspec hrlR
  subst hmR
  have hr_s := hres_s pt_s hty_s
  have hr_d := hres_d pt_d href_d
  have hmmR : mmR = .AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) mcTy) 0)
      (.Ref .Immutable ucPointee) := by
    cases hviR with
    | addrOf _ _ mTarget pt hpiT hrP =>
      rw [hr_d] at hrP
      have hpt_eq := MiniRust.Ty.Ptr.inj (Except.ok.inj hrP).symm; subst pt
      cases hpiT with
      | field _ _ mRoot hpiR =>
        cases hpiR with
        | deref _ _ mOp mTy hviO hrS =>
          rw [hr_s] at hrS
          have hmTy := (Except.ok.inj hrS).symm; subst mTy
          rw [arc_valueInst_loadLocal hviO]; rfl
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  have hpl_inb0 : SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
    arc_inBounds_u64_of_plus_pos (Int.natCast_nonneg sz.raw) hpl_inb hpl_pos
  have hpl_nz : pl.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hpl_pos
  have hoff0 : placeOffset pl Size.ZERO = pl := by
    rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_meta; subst hpl_meta
    cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
  have hzero_signed_inb : SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize X86_64) = true := by decide
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d
    refUcTy arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hp_uc Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd tyd
  have Haddr : iprop(localPlace X86_64 fr src id_s ba_s refMcTy arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 pl sz ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refMcTy ∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) mcTy) 0) (.Ref .Immutable ucPointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl.ptr ∧ tyr = refUcTy⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refMcTy ∗
          live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable ucPointee) ucPointee rfl _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ 0 _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ mcTy _ _ ?_
    iintro ⟨#Hlp_s', #Hinb', Hp_s, Hp_uc⟩
    have hd_mc : iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗ live_place_inbounds X86_64 pl sz) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) refMcTy).run) @>
          langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗ live_place_inbounds X86_64 pl sz) }} :=
      live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1) v_uc ucTy
        (.Ref .Immutable mcPointee) mcPointee sz al rfl
        (by rw [hmc_pt, hpl_meta]; rfl) hlay_u
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      refMcTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) _ hcur hwf_ref_m hd_mc $$ Hlp_s' Hp_s [Hp_uc]
    · iframe Hp_uc Hinb'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hp_uc, _⟩; subst vs tys
    iexists (.Ref .Immutable mcPointee), mcPointee, pl, (.own 1), v_uc, ucTy, sz, al, (.Sized sz al), al
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, by rw [hmc_pt, hpl_meta]; rfl,
        by rw [hmc_pt, hpl_meta]; rfl, hlay_u,
        Ty.layout_eq_ret_of_layout? X86_64 mcTy (.Sized sz al) hlay_m,
        by rw [hpl_meta]; rfl, hpl_align⟩
    isplitl [Hp_uc]; { iexact Hp_uc }; isplitr; { iexact Hinb' }; iintro Hp_uc
    iexists [(Size.ZERO, ucTy)], mcHead, none, Size.ZERO, ucTy, (.Sized sz al), sz, sz, al, (.own 1)
    isplitr
    · ipureintro; exact ⟨hmc, by omega, by dsimp [SpecList.len]; omega, rfl,
        Ty.layout_eq_ret_of_layout? X86_64 mcTy (.Sized sz al) hlay_m,
        by rw [hpl_meta]; rfl, Nat.zero_le sz.raw,
        Ty.layout_eq_ret_of_layout? X86_64 ucTy (.Sized sz al) hlay_u,
        hzero_signed_inb, by simpa [Size.ZERO, Size.bytes] using hpl_inb0⟩
    isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; rw [hoff0]
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl (.own 1) v_uc ucTy sz al hlay_u $$ [Hp_uc] with ⟨%dq_al, Hpi, Hclose_pi⟩
    · iframe Hp_uc Hinb'
    iexists sz, al, dq_al
    isplitr
    · ipureintro
      have hne_stk : st.th.stack ≠ [] := by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hmk_uc : (PtrType.Ref .Immutable ucPointee).metaKind = .None := by
        simp [PtrType.metaKind, huc_pt, LayoutStrategy.metaKind]
      exact ⟨hne_stk, hpl_inb0, by rw [hmk_uc, hpl_meta]; trivial,
        by rw [huc_pt, hpl_meta]; rfl, by rw [huc_pt, hpl_meta]; rfl,
        hsz_inb, hpl_nz, hpl_align, huc_inh⟩
    isplitl [Hpi]; { iexact Hpi }; iintro Hpi'; ihave Hp_uc := Hclose_pi $$ Hpi'
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_s Hp_uc
  ihave Haddr1 := Haddr $$ [Hp_s Hp_uc]; { iframe Hlp_s Hinb Hp_s Hp_uc }
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Haddr1
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hp_uc⟩; subst vr tyr
  isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_ref_u⟩ }
  isplitl [Hun_d]; { dsimp only [stackPlace]; iexact Hun_d }
  isplitr
  · dsimp only [refUcTy]; unfold val_valid ptr_valid
    have hmk_uc : (PtrType.Ref .Immutable ucPointee).metaKind = .None := by
      simp [PtrType.metaKind, huc_pt, LayoutStrategy.metaKind]
    isplitr; { ipureintro; exact hpl_inb0 }; isplitr; { ipureintro; rw [hmk_uc, hpl_meta]; trivial }
    dsimp only [PtrType.safePointee]; iexists sz, al; ipureintro
    exact ⟨by rw [huc_pt, hpl_meta]; rfl, by rw [huc_pt, hpl_meta]; rfl,
      hsz_inb, hpl_nz, hpl_align, huc_inh⟩
  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d; irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hp_uc

/-- Polymorphic `LAstWP` step for `Call _dst := UnsafeCell::get<T>(Move _src)` (`FD[15]`). -/
theorem arc_step_poly_callUcGet {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hcc_abi : checkCallRegularAbi arcCrate fp .C = false)
    (sz : Size) (al : Align) (ucTy : MiniRust.Ty) (ucPointee : PointeeInfo)
    (hlay_u : ucTy.layout? X86_64 = some (.Sized sz al))
    (huc_pt : ucPointee.layout = .Sized sz al)
    (hwf_ref_u : (Ty.Ptr (.Ref .Immutable ucPointee)).Wf X86_64 pc.env.prog)
    (hcompat_ref_u : checkAbiCompatibility (.Ptr (.Ref .Immutable ucPointee)) (.Ptr (.Ref .Immutable ucPointee)) = .ret true)
    {ucGetName : FnName} {ucGetMfn : Function}
    (huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle fp callee →
      CalleeInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      fnName = ucGetName)
    (huc_get : pc.env.prog.functions.get ucGetName = some ucGetMfn)
    (huc_dom : ∃ fnPtr, FnPtrDomValid pc.env ucGetName fnPtr)
    (huc_wf : ucGetMfn.Wf X86_64 pc.env.prog)
    (huc_vsz : ucGetMfn.localsValidSize X86_64 = true)
    (huc_cc : ucGetMfn.calling_convention = .Rust)
    (huc_ret : ucGetMfn.locals.get ucGetMfn.ret = some arcRawPtrTy)
    (huc_args : ∃ a0, ucGetMfn.args = [a0] ∧ ucGetMfn.locals.get a0 = some (.Ptr (.Ref .Immutable ucPointee)))
    (huc_spec : ∀ (thin_ptr : MrThinPtr) (dq : DFrac) (v_uc : MrValue),
      let pl_uc : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
      ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Ref .Immutable ucPointee))]⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz)))
    (_hmfn_cc : ctx.mfn.calling_convention = .Rust)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcRawPtrTy)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some (.Ptr (.Ref .Immutable ucPointee)))
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pl : MrPlace) (v_uc : MrValue)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none) :
    let refUcTy : MiniRust.Ty := .Ptr (.Ref .Immutable ucPointee);
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refUcTy -∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
    live_place_inbounds X86_64 pl sz -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) refUcTy -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
          { kind := .Local dst, ty := dty } onUnwind :: rest) post st) := by
  intro refUcTy
  iintro #Hinfo_s Hun_d Hp_s Hp_uc #Hinb Hcont
  have hpl_eq : pl = { ptr := pl.ptr.thin_pointer.widen none, aligned := true } := by
    rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_al hpl_meta; subst hpl_al hpl_meta; rfl
  have hptr_eq : pl.ptr = pl.ptr.thin_pointer.widen none := by
    rcases pl with ⟨⟨tp, md⟩, _⟩; dsimp only at hpl_meta; subst hpl_meta; rfl
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 ∗
    live_place_inbounds X86_64 pl sz ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy ∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refUcTy ∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) refUcTy -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (last_call_live_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcRawPtrTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp] at hfp
      rw [huc_callee callee fnName hfp hci]
      exact huc_dom)
    (fun args => iprop(⌜args = [(.Ptr (pl.ptr.thin_pointer.widen none), refUcTy)]⌝ ∗
      live_place_pts X86_64 pc.env { ptr := pl.ptr.thin_pointer.widen none, aligned := true } (.own 1) v_uc ucTy ∗
      live_place_inbounds X86_64 { ptr := pl.ptr.thin_pointer.widen none, aligned := true } sz))
    (fun rv => iprop(⌜rv = .Ptr (pl.ptr.thin_pointer.widen none)⌝ ∗
      live_place_pts X86_64 pc.env { ptr := pl.ptr.thin_pointer.widen none, aligned := true } (.own 1) v_uc ucTy ∗
      live_place_inbounds X86_64 { ptr := pl.ptr.thin_pointer.widen none, aligned := true } sz)) P_call)
  · iintro ⟨#Hinfo_s', #Hinb', Hun_d, Hp_s, Hp_uc, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp] at hfp hcargs
    have hfn_eq : fnName = ucGetName := huc_callee callee fnName hfp hci
    subst hfn_eq; rw [huc_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with
      | Rust => rfl
      | C => exfalso; rw [hk, hcc_abi] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca0, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca0 with
    | ByValue _ =>
      exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp0 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha0 hnil =>
        cases hnil with
        | nil =>
          cases ha0 with
          | inPlace _ mp0 hpi0 =>
            rw [arc_placeInst_local hpi0]
            isplitr; · iapply (huc_spec pl.ptr.thin_pointer (.own 1) v_uc)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s refUcTy arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s'
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            have hd_uc : iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗ live_place_inbounds X86_64 pl sz) ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) refUcTy).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
                  {{ fun () => iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗ live_place_inbounds X86_64 pl sz) }} :=
              live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1) v_uc ucTy
                (.Ref .Immutable ucPointee) ucPointee sz al rfl
                (by rw [huc_pt, hpl_meta]; rfl) hlay_u
            let P_arg : IProp GF := iprop(
              localPlace X86_64 fr src id_s ba_s refUcTy arcSz8 arcAl8 ∗
              live_place_inbounds X86_64 pl sz ∗
              live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refUcTy ∗
              live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗
              (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
                live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) refUcTy -∗
                live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy -∗
                ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ P_arg ?_)
            · iintro ⟨#Hlp_s1, #Hinb1, Hp_s, Hp_uc, Hk⟩
              iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ P_arg ?_)
              · iintro ⟨#Hlp_s2, #Hinb2, Hp_s, Hp_uc, Hk⟩
                ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  refUcTy arcSz8 arcAl8 hcur $$ Hlp_s2
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hp_uc Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst ps tys
                iexists (.Ptr pl.ptr), iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc ucTy ∗ live_place_inbounds X86_64 pl sz)
                isplitr; · (ipureintro; exact ⟨hwf_ref_u, hd_uc⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                isplitl [Hp_uc]; · (iframe Hp_uc Hinb2)
                iintro ⟨Hun_s, #Hv_s, Hp_uc, _⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hp_uc Hk] Hnil
                iintro %vs %hvs; subst vs
                rcases huc_args with ⟨a0_uc, huc_a_eq, huc_a0_ty⟩
                isplitr
                · ipureintro
                  refine ⟨huc_wf, huc_vsz, huc_cc.symm, huc_ret, by arc_kernel_rfl, by simp [huc_a_eq], ?_⟩
                  intro loc cval cty hmem_a
                  simp only [huc_a_eq, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨refUcTy, huc_a0_ty, hcompat_ref_u, hwf_ref_u⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hp_uc]
                · isplitr; · (ipureintro; rw [← hptr_eq])
                  rw [← hpl_eq]; iframe Hp_uc Hinb2
                iintro %rv ⟨%hrv, Hp_uc, _⟩ Hp_d %st' %hsr'
                irevert Hp_d Hp_uc Hun_s; rw [hrv, ← hpl_eq, ← hptr_eq]; dsimp only [stackPlace]; iintro Hp_d Hp_uc Hun_s
                iapply Hk $$ Hp_d Hun_s Hp_uc %st' []
                ipureintro; exact hsr'
              · dsimp only [P_arg]; iframe Hlp_s1 Hinb1 Hp_s Hp_uc Hk
            · dsimp only [P_arg]; iframe Hlp_s Hinb' Hp_s Hp_uc Hk
  · inext; dsimp only [P_call]; iframe Hinfo_s Hinb Hun_d Hp_s Hp_uc Hcont

end PolymorphicMyCellDefsAndHelpers

/-! ## Section 2: Structured LLBC AST Proofs of `MyCell<T: Copy>::{get, set}` (`[P2-3]`) -/

section PolymorphicMyCellProofs

set_option Elab.async false in
/-- Genuinely polymorphic structured LLBC AST proof (`LAstWP`, zero raw CFG stepping) of
    `MyCell<T: Copy>::get(&self) -> T` (`FD[5]`), parameterized over arbitrary `(o : LayoutOracle)`
    (`pc.bundle = { arcProgBundle with oracle := o }` or `{ arcBundle with oracle := o }`),
    arbitrary `I : SemTyInterp X86_64 GF pc` satisfying `IsCopyInterp I`, arbitrary
    `tbl : MonoTables`, and arbitrary `mfn ucGetMfn : Function`. -/
theorem myCellGet_poly_lfn_wp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (o : LayoutOracle) (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hbundle : pc.bundle = { arcProgBundle with oracle := o } ∨ pc.bundle = { arcBundle with oracle := o })
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hCopy : IsCopyInterp I)
    (sz : Size) (al : Align)
    (ucTy mcTy : MiniRust.Ty) (ucHead mcHead : TupleHeadLayout)
    (ucPointee mcPointee : PointeeInfo)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hlay_t : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz al))
    (hno_t : I.resolvedTy.ty.hasNoSafePtrs = true)
    (huc : ucTy = .Tuple [(Size.ZERO, I.resolvedTy.ty)] ucHead none)
    (hmc : mcTy = .Tuple [(Size.ZERO, ucTy)] mcHead none)
    (hlay_u : ucTy.layout? X86_64 = some (.Sized sz al))
    (hlay_m : mcTy.layout? X86_64 = some (.Sized sz al))
    (hpad_u : ucHead.headSizeAndAlign.1 = sz)
    (hpad_m : mcHead.headSizeAndAlign.1 = sz)
    (hmc_pt : mcPointee.layout = .Sized sz al)
    (huc_pt : ucPointee.layout = .Sized sz al)
    (huc_inh : ucPointee.inhabited = true)
    {tbl : MonoTables} {mfn ucGetMfn : Function} {ucGetName : FnName}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl myCellGetPf κ.monoEnv mfn)
    (hl0 : mfn.locals.get ⟨mkName 0⟩ = some I.resolvedTy.ty)
    (hl1 : mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Ref .Immutable mcPointee)))
    (hl2 : mfn.locals.get ⟨mkName 2⟩ = some arcRawPtrTy)
    (hl3 : mfn.locals.get ⟨mkName 3⟩ = some (.Ptr (.Ref .Immutable ucPointee)))
    (hwf_m : mcTy.Wf X86_64 pc.env.prog)
    (hwf_u : ucTy.Wf X86_64 pc.env.prog)
    (hwf_ref_m : (Ty.Ptr (.Ref .Immutable mcPointee)).Wf X86_64 pc.env.prog)
    (hwf_ref_u : (Ty.Ptr (.Ref .Immutable ucPointee)).Wf X86_64 pc.env.prog)
    (hcompat_ref_u : checkAbiCompatibility (.Ptr (.Ref .Immutable ucPointee)) (.Ptr (.Ref .Immutable ucPointee)) = .ret true)
    (hres_mc_po : ∀ pt, TyLowers arcCrate 8 pc.bundle
      (arcSbRefField0Tys myCellGetSb 3).1 pt →
      (resolvePoly? X86_64 pc.bundle κ.monoEnv pt true).map (·.ty) = .ok mcTy)
    (hres_ref_uc : ∀ pt, checkSharedRefPolyTy arcCrate pc.bundle
      (arcSbRefField0Tys myCellGetSb 3).2 pt = true →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok (.Ptr (.Ref .Immutable ucPointee)))
    (hres_t : ∀ pt, TyLowers arcCrate 8 pc.bundle
      (arcSbCopyPlaceTy myCellGetSb 6) pt →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok I.resolvedTy.ty)
    (huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellGetSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv callee (some fnName) →
      fnName = ucGetName)
    (huc_get : pc.env.prog.functions.get ucGetName = some ucGetMfn)
    (huc_dom : ∃ fnPtr, FnPtrDomValid pc.env ucGetName fnPtr)
    (huc_wf : ucGetMfn.Wf X86_64 pc.env.prog)
    (huc_vsz : ucGetMfn.localsValidSize X86_64 = true)
    (huc_cc : ucGetMfn.calling_convention = .Rust)
    (huc_ret : ucGetMfn.locals.get ucGetMfn.ret = some arcRawPtrTy)
    (huc_args : ∃ a0, ucGetMfn.args = [a0] ∧ ucGetMfn.locals.get a0 = some (.Ptr (.Ref .Immutable ucPointee)))
    (TermPost : TerminationInfo → IProp GF)
    (huc_spec : ∀ (thin_ptr : MrThinPtr) (dq : DFrac) (v_uc : MrValue),
      let pl_uc : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
      ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Ref .Immutable ucPointee))]⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz)))
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (lv : LLBCVal) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn
      (myCellGetPolySpec pc I sz al mcTy mcPointee pool F N pl γ q lv) := by
  have hlower_pc : AstFunLowered arcCrate 8 pc.bundle myCellGetFd myCellGetPf := by
    rcases hbundle with hbdl | hbdl <;> rw [hbdl]
    · exact astFunLowered_withOracle o myCellGet_progLowered
    · exact astFunLowered_withOracle o myCellGet_lowered
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl arcCrate 8 myCellGetFd myCellGetSb myCellGetPf mfn
      arc_widePtrWf myCellGetFd_body hlower_pc hstd myCellGet_noDrop
  have hwf_t : I.resolvedTy.ty.Wf X86_64 pc.env.prog := I.tyWf.1
  have hmfn_ret : mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
  have hmfn_args : mfn.args = [⟨mkName 1⟩] := hstd.args_eq
  have hmfn_cc : mfn.calling_convention = .Rust := hstd.cc_eq
  have hlay_ref_m := arc_ref_sized_layout (mutbl := .Immutable) hmc_pt
  have hlay_ref_u := arc_ref_sized_layout (mutbl := .Immutable) huc_pt
  let refMcTy : MiniRust.Ty := .Ptr (.Ref .Immutable mcPointee)
  let refUcTy : MiniRust.Ty := .Ptr (.Ref .Immutable ucPointee)
  refine lfn_wp_of_AstFun ctx TermPost
    (myCellGetPolySpec pc I sz al mcTy mcPointee pool F N pl γ q lv) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myCellGetPolySpec]
  iintro ⟨%mv, %⟨ha_eq, hNF, hpl_al, hpl_meta, hpl_pos, hpl_align, hpl_inb⟩,
    #Hconc, Hown, Hshr, Hval, Hpool, #Hinb⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> try (simp at hlen_ap; done)
  -- Duplicate `I.ownNoAddr ci.γt lv` via `IsCopyInterp I` (`T: Copy`)!
  icases hCopy ci.γt lv $$ Hown with ⟨Hown_ret, Hown_cell⟩
  ihave #Hv_t := I.concretizes_valid lv mv $$ Hconc
  let D := iprop(cellShr X86_64 pool N pc.env pl mcTy γ q ∗
    cellVal γ.val (arcMyCellWrapVal mv) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl sz)
  iexists D
  isplitr
  · ipureintro
    change AstEntryDerefAll pc TermPost ci.tid mfn D mfn.args [(.Ptr pl.ptr, refMcTy)]
    rw [hmfn_args]
    exact ⟨refMcTy, hl1, hwf_ref_m, rfl,
      Or.inr (cellShr_poly_checkValueDeref TermPost ci.tid pc.env sz al mcTy mcPointee hlay_m hmc_pt
        pool F N hNF pl hpl_meta γ q (arcMyCellWrapVal mv)),
      trivial⟩
  isplitl [Hshr Hval Hpool]; · (dsimp only [D]; iframe Hshr Hval Hpool Hinb)
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshr, Hval, Hpool, _⟩
  have hret_ty_eq : ci.callee_ret_ty = I.resolvedTy.ty := by
    have h := ci.hret_ty
    change mfn.locals.get mfn.ret = some ci.callee_ret_ty at h
    rw [hmfn_ret, hl0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [hlay_t] at hlay0
  obtain ⟨_, _⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm)
  subst sz0 al0
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 sz al $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩] := hmfn_args
  irevert Hargs; rw [hmfn_args']; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, _⟩
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = refMcTy := by
    rw [hfn0] at hfty1; change mfn.locals.get ⟨mkName 1⟩ = some cty1 at hfty1
    rw [hl1] at hfty1; exact (Option.some.inj hfty1).symm
  subst cty1; rw [hlay_ref_m] at hlay1
  obtain ⟨_, _⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm)
  subst sz1 al1
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  irevert Hp1; rw [arc_stackPlace_widen_eq]; iintro Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    change List.Perm fr0.locals.entries ((mfn.ret, ⟨ba0, some (id0, ())⟩) :: mfn.args.zip [⟨ba1, some (id1, ())⟩]) at hperm0
    rw [hmfn_ret, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
  iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 2 (`arcRawPtrTy`)
  iapply (arc_step_sl 2 arcRawPtrTy arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 rfl hl2
    arc_rawPtr_layout (arc_rawPtr_wf _) rfl)
  iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2⟩ Htok2 Hun2 #Hinfo2
  -- [2] StorageLive 3 (`refUcTy`)
  iapply (arc_step_sl 3 refUcTy arcSz8 arcAl8 fr2 hst2 hfn2 hlocs2 rfl hl3
    hlay_ref_u hwf_ref_u rfl)
  iintro %id3 %ba3 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3⟩ Htok3 Hun3 #Hinfo3
  -- Open `cellShr` via `cell_get_acc` and unwrap `mcTy -> ucTy`
  iapply last_fupd
  imod (cell_get_acc (E := ⊤) pool N pc.env pl mcTy γ q (arcMyCellWrapVal mv)
    (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$
    [Hshr Hval Hpool] with ⟨Hpts_mc, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  ihave Hpts_uc := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) (.Tuple [mv]) ucTy mcTy mcHead sz al
    hmc hwf_m hlay_u hlay_m hpl_align hpl_meta hpad_m).mp $$ Hpts_mc
  -- [3] _3 := &((*_1).0)
  ihave #Hlp3_3 := arc_localPlace_of_allocInfo fr3 3 id3 ba3 refUcTy arcSz8 arcAl8
    (by rw [hfn3]; exact hl3) (hlocs3.get (by simp)) $$ Hinfo3
  ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr3 1 id1 ba1 refMcTy arcSz8 arcAl8
    (by rw [hfn3]; exact hl1) (hlocs3.get (by simp)) $$ Hinfo1
  iapply (arc_step_poly_refField0DerefMyCell (ctx := ctx) (ci := ci) (st := st3)
    rfl rfl (by arc_kernel_rfl) sz al ucTy mcTy mcHead ucPointee mcPointee
    hmc hlay_u hlay_m hmc_pt huc_pt huc_inh hwf_ref_m hwf_ref_u hsz_inb
    hres_mc_po hres_ref_uc fr3 hst3 id3 ba3 id1 ba1 pl (.Tuple [mv])
    hpl_al hpl_meta hpl_pos hpl_align hpl_inb) $$
    Hlp3_3 Hlp1_3 Hun3 Hp1 Hpts_uc Hinb
  iintro Hp3 Hp1 Hpts_uc %st4 %hsr4
  obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
  -- [4] Call _2 := UnsafeCell::get<T>(Move _3)
  iapply (arc_step_poly_callUcGet (ctx := ctx) (ci := ci) (st := st4)
    rfl rfl rfl (regularDirectCall_of_funId ctx) (by arc_kernel_rfl)
    sz al ucTy ucPointee hlay_u huc_pt hwf_ref_u hcompat_ref_u
    huc_callee huc_get huc_dom huc_wf huc_vsz huc_cc huc_ret huc_args huc_spec
    hmfn_cc hl2 hl3 fr4 hst4 (hfn4.trans hfn3)
    id2 ba2 (hlocs4.get (by simp)) id3 ba3 (hlocs4.get (by simp))
    pl (.Tuple [mv]) hpl_al hpl_meta) $$
    Hinfo3 Hun2 Hp3 Hpts_uc Hinb
  iintro Hp2 Hun3 Hpts_uc %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
  -- [5] StorageDead 3 (`uninit`)
  iapply (arc_step_sd_uninit 3 refUcTy arcSz8 arcAl8 fr5 hst5 (hfn5.trans (hfn4.trans hfn3)) hlocs5
    rfl hl3 hlay_ref_u hwf_ref_u id3 ba3 (by simp))
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hun3]; · iexact Hun3
  iintro %fr6 %st6 %⟨hfn6, hlocs6, hst6⟩
  -- [6] _0 := Copy(*_2)
  ihave Hpts_t := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) mv I.resolvedTy.ty ucTy ucHead sz al
    huc hwf_u hlay_t hlay_u hpl_align hpl_meta hpad_u).mp $$ Hpts_uc
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl0, hrl0, hpi0, hvi0⟩
  have hmD0 : mD0 = .Local 0 := arc_placeLowers_local hpl0
  subst hmD0; rw [arc_placeInst_local hpi0]
  obtain ⟨pt_t, hmR0, hty_t⟩ := arc_opLowers_copyDerefLocal rfl (arc_rvalueLowers_use hrl0)
  subst hmR0
  have hr_t : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt_t = .ok I.resolvedTy.ty :=
    hres_t pt_t hty_t
  have hmmR0 : mmR0 = .Load (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty) := by
    cases hvi0 with
    | load _ mp hpi =>
      cases hpi with
      | deref _ _ mOp mTy hviO hrT =>
        rw [hr_t] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst mTy
        rw [arc_valueInst_loadLocal hviO]
  subst hmmR0
  have hcur6 : st6.th.curFrame = .ret fr6 := by rw [hst6]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp0_6 := arc_localPlace_of_allocInfo fr6 0 id0 ba0 I.resolvedTy.ty sz al
    (by rw [hfn6]; exact hl0) (hlocs6.get (by simp)) $$ Hinfo0
  ihave #Hlp2_6 := arc_localPlace_of_allocInfo fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8
    (by rw [hfn6]; exact hl2) (hlocs6.get (by simp)) $$ Hinfo2
  ihave Hpl0_6 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st6.th fr6 0 id0 ba0
    I.resolvedTy.ty sz al hcur6 $$ Hlp0_6
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp2 Hpts_t Hp1 Htok0 Htok1 Htok2 Htok Hown_ret Hown_cell HP_emp Hpool_diff Hclose] Hpl0_6
  iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst pd0 tyd0
  have Hload_raw : iprop(
      localPlace X86_64 fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) arcRawPtrTy ∗
      live_place_pts X86_64 pc.env pl (.own 1) mv I.resolvedTy.ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st6.th
        (.Load (.Deref (.Load (.Local ⟨mkName 2⟩)) I.resolvedTy.ty))
        (fun vr tyr => iprop(⌜vr = mv ∧ tyr = I.resolvedTy.ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) arcRawPtrTy ∗
          live_place_pts X86_64 pc.env pl (.own 1) mv I.resolvedTy.ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st6.th _ _ _ ?_
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st6.th _ I.resolvedTy.ty _ _ ?_
    iintro ⟨#Hlp2_6', Hp2, Hpts_t⟩
    ihave Hld2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st6.th fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) hcur6 (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$
      Hlp2_6' Hp2
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpts_t] Hld2
    iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst v2 t2
    iexists pl.ptr, (.Raw .None), (.Sized sz al), al
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 I.resolvedTy.ty (.Sized sz al) hlay_t,
        by rw [hpl_meta]; rfl⟩
    have hpl_eq' : ({ ptr := pl.ptr, aligned := al.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
      rcases pl with ⟨ptr, alg⟩; dsimp only at hpl_al hpl_align ⊢; rw [hpl_align, hpl_al]
    rw [hpl_eq']
    iexists (.own 1), mv
    isplitr; · (ipureintro; exact ⟨hwf_t, hno_t⟩)
    isplitl [Hpts_t]; · iexact Hpts_t
    iintro Hpts_t
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hp2 Hpts_t
  ihave Hlr1 := Hload_raw $$ [Hp2 Hpts_t]; · iframe Hlp2_6 Hp2 Hpts_t
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Htok0 Htok1 Htok2 Htok Hown_ret Hown_cell HP_emp Hpool_diff Hclose] Hlr1
  iintro %vr0 %tyr0 ⟨⟨%hvr0, %htyr0⟩, Hp2, Hpts_t⟩; subst vr0 tyr0
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_t⟩)
  isplitl [Hun0]; · (dsimp only [stackPlace]; iexact Hun0)
  isplitr; · iexact Hv_t
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_local_noSafePtrs st6 fr6 hst6 0 id0 ba0 I.resolvedTy.ty sz al mv
    (by rw [hfn6]; exact hl0) (hlocs6.get (by simp)) hno_t) $$ Hinfo0 Hv_t
  iintro Hp0 %st7 %hsr7
  -- Re-wrap `T -> UnsafeCell<T> -> MyCell<T>` and close `cell_get_acc`!
  ihave Hpts_uc := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) mv I.resolvedTy.ty ucTy ucHead sz al
    huc hwf_u hlay_t hlay_u hpl_align hpl_meta hpad_u).mpr $$ Hpts_t
  ihave Hpts_mc := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) (.Tuple [mv]) ucTy mcTy mcHead sz al
    hmc hwf_m hlay_u hlay_m hpl_align hpl_meta hpad_m).mpr $$ Hpts_uc
  iapply last_fupd
  imod Hclose $$ [Hpts_mc HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
  · iframe Hpts_mc HP_emp Hpool_diff
  imodintro
  obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
  -- [7] StorageDead 2 (`live`)
  iapply (arc_step_sd_live 2 arcRawPtrTy arcSz8 arcAl8 fr7 hst7 (hfn7.trans hfn6) hlocs7
    rfl hl2 arc_rawPtr_layout (arc_rawPtr_wf _) id2 ba2 (.Ptr pl.ptr) (by simp))
  isplitl [Htok2]; · iexact Htok2
  isplitl [Hp2]; · iexact Hp2
  iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩
  -- [8] Return
  have hperm8 : List.Perm fr8.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
    change List.Perm fr8.locals.entries ((mfn.ret, ⟨ba0, some (id0, ())⟩) :: _)
    rw [hmfn_ret]; exact hlocs8.perm
  iapply (last_return_entry fr8 (by rw [hst8]; simp)
    ⟨ba0, some (id0, ())⟩ mv id0 sz al
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] hperm8 rfl
    (by rw [hret_ty_eq]; exact hlay_t) (by rw [hret_ty_eq]; exact hwf_t) (by rw [hret_ty_eq]; exact hno_t))
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
  isplitl [Htok1 Hp1]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res
      iexists id1, arcSz8, arcAl8, refMcTy
      isplitr; · (ipureintro; exact ⟨hl1, hlay_ref_m, rfl⟩)
      isplitl [Htok1]; · iexact Htok1
      iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Ptr pl.ptr) refMcTy)
      dsimp only [stackPlace]; iexact Hp1
    · itrivial
  isplitl [Htok]; · iexact Htok
  try iunfold myCellGetPolySpec
  iexists mv
  isplitr; · (ipureintro; rfl)
  isplitl [Hown_ret]; · iframe Hconc Hown_ret
  isplitl [Hown_cell Hshr Hval]; · iframe Hconc Hown_cell Hshr Hval
  iframe Hpool Hinb

set_option Elab.async false in
/-- Genuinely polymorphic structured LLBC AST proof (`LAstWP`, zero raw CFG stepping) of
    `MyCell<T: Copy>::set(&self, v: T)` (`FD[6]`), parameterized over arbitrary `(o : LayoutOracle)`
    (`pc.bundle = { arcProgBundle with oracle := o }` or `{ arcBundle with oracle := o }`),
    arbitrary `I : SemTyInterp X86_64 GF pc` satisfying `IsCopyInterp I`, arbitrary
    `tbl : MonoTables`, and arbitrary `mfn ucGetMfn : Function`. -/
theorem myCellSet_poly_lfn_wp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (o : LayoutOracle) (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hbundle : pc.bundle = { arcProgBundle with oracle := o } ∨ pc.bundle = { arcBundle with oracle := o })
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hCopy : IsCopyInterp I)
    (sz : Size) (al : Align)
    (ucTy mcTy : MiniRust.Ty) (ucHead mcHead : TupleHeadLayout)
    (ucPointee mcPointee : PointeeInfo)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hlay_t : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz al))
    (hno_t : I.resolvedTy.ty.hasNoSafePtrs = true)
    (huc : ucTy = .Tuple [(Size.ZERO, I.resolvedTy.ty)] ucHead none)
    (hmc : mcTy = .Tuple [(Size.ZERO, ucTy)] mcHead none)
    (hlay_u : ucTy.layout? X86_64 = some (.Sized sz al))
    (hlay_m : mcTy.layout? X86_64 = some (.Sized sz al))
    (hpad_u : ucHead.headSizeAndAlign.1 = sz)
    (hpad_m : mcHead.headSizeAndAlign.1 = sz)
    (hmc_pt : mcPointee.layout = .Sized sz al)
    (huc_pt : ucPointee.layout = .Sized sz al)
    (huc_inh : ucPointee.inhabited = true)
    {tbl : MonoTables} {mfn ucGetMfn : Function} {ucGetName : FnName}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl myCellSetPf κ.monoEnv mfn)
    (hl0 : mfn.locals.get ⟨mkName 0⟩ = some arcUnitTy)
    (hl1 : mfn.locals.get ⟨mkName 1⟩ = some (.Ptr (.Ref .Immutable mcPointee)))
    (hl2 : mfn.locals.get ⟨mkName 2⟩ = some I.resolvedTy.ty)
    (hl3 : mfn.locals.get ⟨mkName 3⟩ = some I.resolvedTy.ty)
    (hl4 : mfn.locals.get ⟨mkName 4⟩ = some arcRawPtrTy)
    (hl5 : mfn.locals.get ⟨mkName 5⟩ = some (.Ptr (.Ref .Immutable ucPointee)))
    (hwf_m : mcTy.Wf X86_64 pc.env.prog)
    (hwf_u : ucTy.Wf X86_64 pc.env.prog)
    (hwf_ref_m : (Ty.Ptr (.Ref .Immutable mcPointee)).Wf X86_64 pc.env.prog)
    (hwf_ref_u : (Ty.Ptr (.Ref .Immutable ucPointee)).Wf X86_64 pc.env.prog)
    (hcompat_ref_u : checkAbiCompatibility (.Ptr (.Ref .Immutable ucPointee)) (.Ptr (.Ref .Immutable ucPointee)) = .ret true)
    (hres_mc_po : ∀ pt, TyLowers arcCrate 8 pc.bundle
      (arcSbRefField0Tys myCellSetSb 5).1 pt →
      (resolvePoly? X86_64 pc.bundle κ.monoEnv pt true).map (·.ty) = .ok mcTy)
    (hres_ref_uc : ∀ pt, checkSharedRefPolyTy arcCrate pc.bundle
      (arcSbRefField0Tys myCellSetSb 5).2 pt = true →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok (.Ptr (.Ref .Immutable ucPointee)))
    (hres_t : ∀ pt, TyLowers arcCrate 8 pc.bundle
      (arcSbAssignDestTy myCellSetSb 8) pt →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok I.resolvedTy.ty)
    (hres_unit : ∀ pt, TyLowers arcCrate 8 pc.bundle
      (arcSbAssignDestTy myCellSetSb 11) pt →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok arcUnitTy)
    (huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellSetSb 6) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv callee (some fnName) →
      fnName = ucGetName)
    (huc_get : pc.env.prog.functions.get ucGetName = some ucGetMfn)
    (huc_dom : ∃ fnPtr, FnPtrDomValid pc.env ucGetName fnPtr)
    (huc_wf : ucGetMfn.Wf X86_64 pc.env.prog)
    (huc_vsz : ucGetMfn.localsValidSize X86_64 = true)
    (huc_cc : ucGetMfn.calling_convention = .Rust)
    (huc_ret : ucGetMfn.locals.get ucGetMfn.ret = some arcRawPtrTy)
    (huc_args : ∃ a0, ucGetMfn.args = [a0] ∧ ucGetMfn.locals.get a0 = some (.Ptr (.Ref .Immutable ucPointee)))
    (TermPost : TerminationInfo → IProp GF)
    (huc_spec : ∀ (thin_ptr : MrThinPtr) (dq : DFrac) (v_uc : MrValue),
      let pl_uc : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
      ⊢@{IProp GF} live_fn_spec pc.env TermPost ucGetMfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr (.Ref .Immutable ucPointee))]⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗
          live_place_pts X86_64 pc.env pl_uc dq v_uc ucTy ∗ live_place_inbounds X86_64 pl_uc sz)))
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (lv_old lv_new : LLBCVal) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn
      (myCellSetPolySpec pc I sz al mcTy mcPointee pool F N pl γ q lv_old lv_new) := by
  have hlower_pc : AstFunLowered arcCrate 8 pc.bundle myCellSetFd myCellSetPf := by
    rcases hbundle with hbdl | hbdl <;> rw [hbdl]
    · exact astFunLowered_withOracle o myCellSet_progLowered
    · exact astFunLowered_withOracle o myCellSet_lowered
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl arcCrate 8 myCellSetFd myCellSetSb myCellSetPf mfn
      arc_widePtrWf myCellSetFd_body hlower_pc hstd myCellSet_noDrop
  have hwf_t : I.resolvedTy.ty.Wf X86_64 pc.env.prog := I.tyWf.1
  have hmfn_ret : mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
  have hmfn_args : mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hstd.args_eq
  have hmfn_cc : mfn.calling_convention = .Rust := hstd.cc_eq
  have hlay_ref_m := arc_ref_sized_layout (mutbl := .Immutable) hmc_pt
  have hlay_ref_u := arc_ref_sized_layout (mutbl := .Immutable) huc_pt
  let refMcTy : MiniRust.Ty := .Ptr (.Ref .Immutable mcPointee)
  let refUcTy : MiniRust.Ty := .Ptr (.Ref .Immutable ucPointee)
  refine lfn_wp_of_AstFun ctx TermPost
    (myCellSetPolySpec pc I sz al mcTy mcPointee pool F N pl γ q lv_old lv_new) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myCellSetPolySpec]
  iintro ⟨%mv_old, %mv_new, %⟨ha_eq, hNF, hpl_al, hpl_meta, hpl_pos, hpl_align, hpl_inb⟩,
    #Hconc_new, Hown_new, Hshr, Hval, Hpool, #Hinb⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 2 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> try (simp at hlen_ap; done)
  -- Duplicate `I.ownNoAddr ci.γt lv_new` via `IsCopyInterp I` (`_3 := Copy(_2)`)!
  icases hCopy ci.γt lv_new $$ Hown_new with ⟨Hown_cell, _Hown_drop⟩
  ihave #Hv_new := I.concretizes_valid lv_new mv_new $$ Hconc_new
  let D := iprop(cellShr X86_64 pool N pc.env pl mcTy γ q ∗
    cellVal γ.val (arcMyCellWrapVal mv_old) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl sz)
  iexists D
  isplitr
  · ipureintro
    change AstEntryDerefAll pc TermPost ci.tid mfn D mfn.args
      [(.Ptr pl.ptr, refMcTy), (mv_new, I.resolvedTy.ty)]
    rw [hmfn_args]
    exact ⟨refMcTy, hl1, hwf_ref_m, rfl,
      Or.inr (cellShr_poly_checkValueDeref TermPost ci.tid pc.env sz al mcTy mcPointee hlay_m hmc_pt
        pool F N hNF pl hpl_meta γ q (arcMyCellWrapVal mv_old)),
      I.resolvedTy.ty, hl2, hwf_t, rfl, Or.inl hno_t, trivial⟩
  isplitl [Hshr Hval Hpool]; · (dsimp only [D]; iframe Hshr Hval Hpool Hinb)
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshr, Hval, Hpool, _⟩
  have hret_ty_eq : ci.callee_ret_ty = arcUnitTy := by
    have h := ci.hret_ty
    change mfn.locals.get mfn.ret = some ci.callee_ret_ty at h
    rw [hmfn_ret, hl0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_unit_layout] at hlay0
  obtain ⟨_, _⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm)
  subst sz0 al0
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz0 arcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hmfn_args
  irevert Hargs; rw [hmfn_args']; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, Ha₂, _⟩
  iunfold live_frame_arg_pts at Ha₁ Ha₂
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  icases Ha₂ with ⟨%id2, %sz2, %al2, %cty2, %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
  have hcty1 : cty1 = refMcTy := by
    rw [hfn0] at hfty1; change mfn.locals.get ⟨mkName 1⟩ = some cty1 at hfty1
    rw [hl1] at hfty1; exact (Option.some.inj hfty1).symm
  have hcty2 : cty2 = I.resolvedTy.ty := by
    rw [hfn0] at hfty2; change mfn.locals.get ⟨mkName 2⟩ = some cty2 at hfty2
    rw [hl2] at hfty2; exact (Option.some.inj hfty2).symm
  subst cty1 cty2
  rw [hlay_ref_m] at hlay1; obtain ⟨_, _⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm); subst sz1 al1
  rw [hlay_t] at hlay2; obtain ⟨_, _⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm); subst sz2 al2
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2 hloc2; subst hprov2
  irevert Hp1 Hp2; rw [arc_stackPlace_widen_eq, arc_stackPlace_widen_eq]; iintro Hp1 Hp2
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  icases stackSlotTok_extract_info id2 .Stack ba2 sz al $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := by
    change List.Perm fr0.locals.entries ((mfn.ret, ⟨ba0, some (id0, ())⟩) :: mfn.args.zip [⟨ba1, some (id1, ())⟩, ⟨ba2, some (id2, ())⟩]) at hperm0
    rw [hmfn_ret, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 3 (`I.resolvedTy.ty`)
  iapply (arc_step_sl 3 I.resolvedTy.ty sz al fr0 hst1_th hfn0 hlocs0 rfl hl3
    hlay_t hwf_t rfl)
  iintro %id3 %ba3 %fr3 %st2 %⟨_, _, _, hfn3, hlocs3, hst2⟩ Htok3 Hun3 #Hinfo3
  -- [2] _3 := Copy(_2) (`mv_new`)
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
  have hmD3 : mD3 = .Local 3 := arc_placeLowers_local hpl3
  subst hmD3; rw [arc_placeInst_local hpi3]
  rw [arc_opLowers_copyLocal (arc_rvalueLowers_use hrl3)] at hvi3; rw [arc_valueInst_loadLocal hvi3]
  have hcur2 : st2.th.curFrame = .ret fr3 := by rw [hst2]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp3_2 := arc_localPlace_of_allocInfo fr3 3 id3 ba3 I.resolvedTy.ty sz al
    (by rw [hfn3]; exact hl3) (hlocs3.get (by simp)) $$ Hinfo3
  ihave #Hlp2_2 := arc_localPlace_of_allocInfo fr3 2 id2 ba2 I.resolvedTy.ty sz al
    (by rw [hfn3]; exact hl2) (hlocs3.get (by simp)) $$ Hinfo2
  ihave Hpl3_2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st2.th fr3 3 id3 ba3
    I.resolvedTy.ty sz al hcur2 $$ Hlp3_2
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hown_cell Hshr Hval Hpool] Hpl3_2
  iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst pd3 tyd3
  ihave Hlv2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st2.th fr3 2 id2 ba2 I.resolvedTy.ty sz al (.own 1) mv_new hcur2 hwf_t hno_t $$ Hlp2_2 Hp2
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hown_cell Hshr Hval Hpool] Hlv2
  iintro %vr2 %tyr2 ⟨⟨%hvr2, %htyr2⟩, Hp2⟩; subst vr2 tyr2
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_t⟩)
  isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
  isplitr; · iexact Hv_new
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_local_noSafePtrs st2 fr3 hst2 3 id3 ba3 I.resolvedTy.ty sz al mv_new
    (by rw [hfn3]; exact hl3) (hlocs3.get (by simp)) hno_t) $$ Hinfo3 Hv_new
  iintro Hp3 %st3 %hsr3
  obtain ⟨fr3', hst3', hfn3', hloc3'⟩ := arc_sameRuntime_frame hsr3 hst2
  have hlocs3' : MainLocals fr3'.locals _ := hloc3' ▸ hlocs3
  -- [3] StorageLive 4 (`arcRawPtrTy`)
  iapply (arc_step_sl 4 arcRawPtrTy arcSz8 arcAl8 fr3' hst3' (hfn3'.trans hfn3) hlocs3' rfl hl4
    arc_rawPtr_layout (arc_rawPtr_wf _) rfl)
  iintro %id4 %ba4 %fr4 %st4 %⟨_, _, _, hfn4, hlocs4, hst4⟩ Htok4 Hun4 #Hinfo4
  -- [4] StorageLive 5 (`refUcTy`)
  iapply (arc_step_sl 5 refUcTy arcSz8 arcAl8 fr4 hst4 hfn4 hlocs4 rfl hl5
    hlay_ref_u hwf_ref_u rfl)
  iintro %id5 %ba5 %fr5 %st5 %⟨_, _, _, hfn5, hlocs5, hst5⟩ Htok5 Hun5 #Hinfo5
  -- Open `cellShr` via `cell_set_acc` and unwrap `mcTy -> ucTy`
  iapply last_fupd
  imod (cell_set_acc (E := ⊤) pool N pc.env pl mcTy γ q (arcMyCellWrapVal mv_old)
    (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$
    [Hshr Hval Hpool] with ⟨Hpts_mc, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  ihave Hpts_uc := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) (.Tuple [mv_old]) ucTy mcTy mcHead sz al
    hmc hwf_m hlay_u hlay_m hpl_align hpl_meta hpad_m).mp $$ Hpts_mc
  -- [5] _5 := &((*_1).0)
  ihave #Hlp5_5 := arc_localPlace_of_allocInfo fr5 5 id5 ba5 refUcTy arcSz8 arcAl8
    (by rw [hfn5]; exact hl5) (hlocs5.get (by simp)) $$ Hinfo5
  ihave #Hlp1_5 := arc_localPlace_of_allocInfo fr5 1 id1 ba1 refMcTy arcSz8 arcAl8
    (by rw [hfn5]; exact hl1) (hlocs5.get (by simp)) $$ Hinfo1
  iapply (arc_step_poly_refField0DerefMyCell (ctx := ctx) (ci := ci) (st := st5)
    rfl rfl (by arc_kernel_rfl) sz al ucTy mcTy mcHead ucPointee mcPointee
    hmc hlay_u hlay_m hmc_pt huc_pt huc_inh hwf_ref_m hwf_ref_u hsz_inb
    hres_mc_po hres_ref_uc fr5 hst5 id5 ba5 id1 ba1 pl (.Tuple [mv_old])
    hpl_al hpl_meta hpl_pos hpl_align hpl_inb) $$
    Hlp5_5 Hlp1_5 Hun5 Hp1 Hpts_uc Hinb
  iintro Hp5 Hp1 Hpts_uc %st6 %hsr6
  obtain ⟨fr6, hst6, hfn6, hloc6⟩ := arc_sameRuntime_frame hsr6 hst5
  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
  -- [6] Call _4 := UnsafeCell::get<T>(Move _5)
  iapply (arc_step_poly_callUcGet (ctx := ctx) (ci := ci) (st := st6)
    rfl rfl rfl (regularDirectCall_of_funId ctx) (by arc_kernel_rfl)
    sz al ucTy ucPointee hlay_u huc_pt hwf_ref_u hcompat_ref_u
    huc_callee huc_get huc_dom huc_wf huc_vsz huc_cc huc_ret huc_args huc_spec
    hmfn_cc hl4 hl5 fr6 hst6 (hfn6.trans hfn5)
    id4 ba4 (hlocs6.get (by simp)) id5 ba5 (hlocs6.get (by simp))
    pl (.Tuple [mv_old]) hpl_al hpl_meta) $$
    Hinfo5 Hun4 Hp5 Hpts_uc Hinb
  iintro Hp4 Hun5 Hpts_uc %st7 %hsr7
  obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
  -- [7] StorageDead 5 (`uninit`)
  iapply (arc_step_sd_uninit 5 refUcTy arcSz8 arcAl8 fr7 hst7 (hfn7.trans (hfn6.trans hfn5)) hlocs7
    rfl hl5 hlay_ref_u hwf_ref_u id5 ba5 (by simp))
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hun5]; · iexact Hun5
  iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩
  -- [8] (*_4) := Move(_3)
  ihave Hpts_t := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) mv_old I.resolvedTy.ty ucTy ucHead sz al
    huc hwf_u hlay_t hlay_u hpl_align hpl_meta hpad_u).mp $$ Hpts_uc
  iapply (last_assign_live' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD8 %mR8 %mmD8 %mmR8 %⟨hpl8, hrl8, hpi8, hvi8⟩
  obtain ⟨pt_t, hmD8, hty_t⟩ := arc_placeLowers_derefLocal hpl8
  subst hmD8
  have hr_t : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt_t = .ok I.resolvedTy.ty :=
    hres_t pt_t hty_t
  have hmmD8 : mmD8 = .Deref (.Load (.Local ⟨mkName 4⟩)) I.resolvedTy.ty := by
    cases hpi8 with
    | deref _ _ mOp mTy hviO hrT =>
      rw [hr_t] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst mTy
      rw [arc_valueInst_loadLocal hviO]
  subst hmmD8
  rw [arc_opLowers_moveLocal (arc_rvalueLowers_use hrl8)] at hvi8
  rw [arc_valueInst_loadLocal hvi8]
  have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp4_8 := arc_localPlace_of_allocInfo fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8
    (by rw [hfn8]; exact hl4) (hlocs8.get (by simp)) $$ Hinfo4
  ihave #Hlp3_8 := arc_localPlace_of_allocInfo fr8 3 id3 ba3 I.resolvedTy.ty sz al
    (by rw [hfn8]; exact hl3) (hlocs8.get (by simp)) $$ Hinfo3
  have Hpl_raw : iprop(
      localPlace X86_64 fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc.env (stackPlace id4 ba4) (.own 1) (.Ptr pl.ptr) arcRawPtrTy) ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st8.th
        (.Deref (.Load (.Local ⟨mkName 4⟩)) I.resolvedTy.ty)
        (fun pd tyd => iprop(⌜pd = pl ∧ tyd = I.resolvedTy.ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id4 ba4) (.own 1) (.Ptr pl.ptr) arcRawPtrTy)) := by
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st8.th _ I.resolvedTy.ty _ _ ?_
    iintro ⟨#Hlp4_8', Hp4⟩
    ihave Hld4 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st8.th fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) hcur8 (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp4_8' Hp4
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld4
    iintro %v4 %t4 ⟨⟨%hv4, %ht4⟩, Hp4⟩; subst v4 t4
    iexists pl.ptr, (.Raw .None), (.Sized sz al), al
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 I.resolvedTy.ty (.Sized sz al) hlay_t,
        by rw [hpl_meta]; rfl⟩
    have hpl_eq' : ({ ptr := pl.ptr, aligned := al.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
      rcases pl with ⟨ptr, alg⟩; dsimp only at hpl_al hpl_align ⊢; rw [hpl_align, hpl_al]
    rw [hpl_eq']
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iexact Hp4
  ihave Hpr1 := Hpl_raw $$ [Hp4]; · iframe Hlp4_8 Hp4
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hp3 Hpts_t Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok Hown_cell HP_emp Hpool_diff Hclose] Hpr1
  iintro %pd8 %tyd8 ⟨⟨%hpd8, %htyd8⟩, Hp4⟩; subst pd8 tyd8
  ihave Hlv3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st8.th fr8 3 id3 ba3 I.resolvedTy.ty sz al (.own 1) mv_new hcur8 hwf_t hno_t $$ Hlp3_8 Hp3
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hp4 Hpts_t Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok Hown_cell HP_emp Hpool_diff Hclose] Hlv3
  iintro %vr3 %tyr3 ⟨⟨%hvr3, %htyr3⟩, Hp3⟩; subst vr3 tyr3
  iexists mv_old
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_t⟩)
  isplitl [Hpts_t]; · iexact Hpts_t
  isplitr; · iexact Hv_new
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_derefRaw_noSafePtrs st8 fr8 hst8 4 id4 ba4 pt_t pl I.resolvedTy.ty sz al mv_new
    hr_t (by rw [hfn8]; exact hl4) (hlocs8.get (by simp)) hlay_t hno_t hpl_al hpl_meta hpl_align) $$
    Hinfo4 Hv_new Hp4
  iintro Hpts_t_new Hp4 %st9 %hsr9
  -- Re-wrap `T (mv_new) -> UnsafeCell<T> -> MyCell<T>` and close `cell_set_acc`!
  ihave Hpts_uc_new := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) mv_new I.resolvedTy.ty ucTy ucHead sz al
    huc hwf_u hlay_t hlay_u hpl_align hpl_meta hpad_u).mpr $$ Hpts_t_new
  ihave Hpts_mc_new := (live_place_pts_tuple1_zero_iff pc.env pl (.own 1) (.Tuple [mv_new]) ucTy mcTy mcHead sz al
    hmc hwf_m hlay_u hlay_m hpl_align hpl_meta hpad_m).mpr $$ Hpts_uc_new
  iapply last_fupd
  imod Hclose $$ %(arcMyCellWrapVal mv_new) [Hpts_mc_new HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
  · iframe Hpts_mc_new HP_emp Hpool_diff
  imodintro
  obtain ⟨fr9, hst9, hfn9, hloc9⟩ := arc_sameRuntime_frame hsr9 hst8
  have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8
  -- [9] StorageDead 3 (`live`)
  iapply (arc_step_sd_live 3 I.resolvedTy.ty sz al fr9 hst9 (hfn9.trans hfn8) hlocs9
    rfl hl3 hlay_t hwf_t id3 ba3 mv_new (by simp))
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hp3]; · iexact Hp3
  iintro %fr10 %st10 %⟨hfn10, hlocs10, hst10⟩
  -- [10] StorageDead 4 (`live`)
  iapply (arc_step_sd_live 4 arcRawPtrTy arcSz8 arcAl8 fr10 hst10 hfn10 hlocs10
    rfl hl4 arc_rawPtr_layout (arc_rawPtr_wf _) id4 ba4 (.Ptr pl.ptr) (by simp))
  isplitl [Htok4]; · iexact Htok4
  isplitl [Hp4]; · iexact Hp4
  iintro %fr11 %st11 %⟨hfn11, hlocs11, hst11⟩
  -- [11] _0 := ()
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl0, hrl0, hpi0, hvi0⟩
  rw [arc_placeLowers_local hpl0] at hpi0; rw [arc_placeInst_local hpi0]
  obtain ⟨pt_u, hmR0, hty_u⟩ := arc_rvalueLowers_unitTuple (by arc_kernel_rfl) (by arc_kernel_rfl) hrl0
  subst hmR0
  have hr_u : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt_u = .ok arcUnitTy :=
    hres_unit pt_u hty_u
  have hmmR0 : mmR0 = .Tuple [] arcUnitTy := by
    cases hvi0 with
    | tuple _ _ mElems mTy hr hvs =>
      rw [hr_u] at hr; cases hr; cases hvs; rfl
  subst hmmR0
  have hcur11 : st11.th.curFrame = .ret fr11 := by rw [hst11]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp0_11 := arc_localPlace_of_allocInfo fr11 0 id0 ba0 arcUnitTy arcSz0 arcAl1
    (by rw [hfn11]; exact hl0) (hlocs11.get (by simp)) $$ Hinfo0
  ihave Hpl0_11 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st11.th fr11 0 id0 ba0
    arcUnitTy arcSz0 arcAl1 hcur11 $$ Hlp0_11
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Hp2 Htok0 Htok1 Htok2 Htok Hown_cell Hshr Hval Hpool] Hpl0_11
  iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst pd0 tyd0
  have Hvt : (True : IProp GF) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st11.th
        (.Tuple [] arcUnitTy) (fun vr tyr => iprop(⌜vr = unitValue ∧ tyr = arcUnitTy⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st11.th [] arcUnitTy _ _ ?_
    iintro _
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st11.th $$ []; { itrivial }
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vs %hvs; subst vs; ipureintro; exact ⟨rfl, rfl⟩
  ihave Hvt1 := Hvt $$ []; · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Hp2 Htok0 Htok1 Htok2 Htok Hown_cell Hshr Hval Hpool] Hvt1
  iintro %vr0 %tyr0 ⟨%hvr0, %htyr0⟩; subst vr0 tyr0
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_unit_wf _⟩)
  isplitl [Hun0]; · (dsimp only [stackPlace]; iexact Hun0)
  isplitr; · iapply arc_unit_val_valid
  rw [show (rvalueNeedsRetag _ && !tyDefinitelyNoRetag ctx.krate _) = false from by arc_kernel_rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp0 %st12 %hsr12
  obtain ⟨fr12, hst12, hfn12, hloc12⟩ := arc_sameRuntime_frame hsr12 hst11
  have hlocs12 : MainLocals fr12.locals _ := hloc12 ▸ hlocs11
  -- [12] Return
  have hperm12 : List.Perm fr12.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]) := by
    change List.Perm fr12.locals.entries ((mfn.ret, ⟨ba0, some (id0, ())⟩) :: _)
    rw [hmfn_ret]; exact hlocs12.perm
  iapply (last_return_entry fr12 (by rw [hst12]; simp)
    ⟨ba0, some (id0, ())⟩ unitValue id0 arcSz0 arcAl1
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] hperm12 rfl
    (by rw [hret_ty_eq]; exact arc_unit_layout) (by rw [hret_ty_eq]; exact arc_unit_wf _) (by rw [hret_ty_eq]; exact arc_unit_noSafePtrs))
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
  isplitl [Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, refMcTy
      isplitr; · (ipureintro; exact ⟨hl1, hlay_ref_m, rfl⟩)
      isplitl [Htok1]; · iexact Htok1
      iapply (live_place_pts_to_uninit pc.env _ (.own 1) (.Ptr pl.ptr) refMcTy)
      dsimp only [stackPlace]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iunfold live_local_slot_res; iexists id2, sz, al, I.resolvedTy.ty
      isplitr; · (ipureintro; exact ⟨hl2, hlay_t, rfl⟩)
      isplitl [Htok2]; · iexact Htok2
      iapply (live_place_pts_to_uninit pc.env _ (.own 1) mv_new I.resolvedTy.ty)
      dsimp only [stackPlace]; iexact Hp2
    · itrivial
  isplitl [Htok]; · iexact Htok
  try iunfold myCellSetPolySpec
  iexists mv_new
  isplitr; · (ipureintro; rfl)
  iframe Hconc_new Hown_cell Hshr Hval Hpool Hinb

private theorem myCellU64_poly_certs :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle myCellU64Env true
      (arcSbRefField0Tys myCellGetSb 3).1 arcMyCellU64Ty = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (arcSbRefField0Tys myCellGetSb 3).2 arcRefShrUcU64Ty = true ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (arcSbCopyPlaceTy myCellGetSb 6) arcU64Ty = true ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (arcSbAssignDestTy myCellSetSb 11) arcUnitTy = true :=
  ⟨by arc_kernel_cbv, by arc_kernel_cbv, by arc_kernel_cbv, by arc_kernel_cbv⟩

/-- Concrete `u64` `MyCell<u64>::get` specification derived directly by instantiating
    `myCellGet_poly_lfn_wp` at `I = semTyInterp_u64_arc pc` on `(arcMonoProg, arcProgBundle)`. -/
theorem myCellGetU64_poly_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellGetU64Mfn
        (myCellGetU64Spec (GF := GF) pc pool F N pl γ q v) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_u64_arc pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellU64InstCtx pc
  have hmono_eq : κ.monoEnv = myCellU64Env := rfl
  have hstd_prog : StandardFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myCellGetPf myCellU64Env myCellGetU64Mfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog arcProgTbl myCellGetPf κ.monoEnv myCellGetU64Mfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucGetU64Name = some ucGetU64Mfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk arcMonoProg_initOk
    (by arc_kernel_rfl : arcMonoProg.functions.get ucGetU64Name = some ucGetU64Mfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellGetSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog arcProgTbl κ.monoEnv callee (some fnName) →
      fnName = ucGetU64Name := by
    have hchk : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl myCellU64Env
        (arcSbCallFp myCellGetSb 4) ucGetU64Name = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellGetU64Mfn
      (myCellGetPolySpec pc I arcSz8 arcAl8 arcMyCellU64Ty arcMyCellU64Pointee
        pool F N pl γ q (.int (Int.ofNat v.toNat))) := by
    unfold lfn_spec; imodintro
    exact myCellGet_poly_lfn_wp arcProgOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_int_isCopy pc arcU64Int arcAl8 (by decide) (by decide))
      arcSz8 arcAl8 arcUcU64Ty arcMyCellU64Ty arcHead8 arcHead8 arcUcU64Pointee arcMyCellU64Pointee
      (by decide) arc_u64_layout arc_u64_noSafePtrs (by arc_kernel_rfl) (by arc_kernel_rfl) arc_ucU64_layout arc_myCellU64_layout
      rfl rfl arcMyCellU64Pointee_layout arcUcU64Pointee_layout arcUcU64Pointee_inhabited
      hstd (by arc_kernel_rfl) (by rw [← arcRefShrMyCellU64_eq]; arc_kernel_rfl) (by arc_kernel_rfl) (by rw [← arcRefShrUcU64_eq]; arc_kernel_rfl)
      (hpc ▸ arc_myCellU64_wf) (hpc ▸ arc_ucU64_wf)
      (by rw [← arcRefShrMyCellU64_eq, hpc]; exact arc_refShrMyCellU64_wf)
      (by rw [← arcRefShrUcU64_eq, hpc]; exact arc_refShrUcU64_wf)
      (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTyTrue_of_tyLowers_fast myCellU64_poly_certs.1 hlow)
      (fun pt href => by rw [hbdl] at href; rw [hbdl, hmono_eq, ← arcRefShrUcU64_eq]; exact resolvePolyTy_of_sharedRefLowers_fast myCellU64_poly_certs.2.1 href)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellU64_poly_certs.2.2.1 hlow)
      huc_callee huc_get (hfn_dom ucGetU64Name ucGetU64Mfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl)
      ⟨⟨mkName 1⟩, by arc_kernel_rfl, by rw [← arcRefShrUcU64_eq]; arc_kernel_rfl⟩
      TermPost
      (fun tp dq v_uc => by rw [← arcRefShrUcU64_eq]; exact ucGetU64_live_fn_spec pc.env hpc TermPost tp dq v_uc)
      pool F N pl γ q (.int (Int.ofNat v.toNat))
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellGetU64Mfn _ (myCellGetU64Spec pc pool F N pl γ q v) ?_ ?_)
  · intro γt args
    dsimp only [myCellGetU64Spec, myCellGetPolySpec]
    iintro ⟨%hpure, Hshr, Hval, Hpool, #Hinb⟩
    iexists (.Int (Int.ofNat v.toNat))
    isplitr; · (ipureintro; rw [← arcRefShrMyCellU64_eq]; exact hpure)
    dsimp only [I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp, arcMyCellWrapVal]
    isplitr; · (ipureintro; exact ⟨Int.ofNat v.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v⟩)
    isplitr; · (ipureintro; exact ⟨.Int (Int.ofNat v.toNat), Int.ofNat v.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v⟩)
    iframe Hshr Hval Hpool Hinb
  · intro γt rv
    dsimp only [myCellGetU64Spec, myCellGetPolySpec, I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp]
    iintro ⟨%mv, %hrv, ⟨%hconc, _⟩, ⟨_, _, Hshr, Hval⟩, Hpool, #Hinb⟩
    rcases hconc with ⟨n, hn_eq, hmv_eq, _⟩
    injection hn_eq with hn_eq'; subst hn_eq' hmv_eq
    isplitr; · (ipureintro; exact hrv)
    iframe Hshr Hval Hpool Hinb

set_option Elab.async false in
/-- Concrete `u64` `MyCell<u64>::set` specification derived directly by instantiating
    `myCellSet_poly_lfn_wp` at `I = semTyInterp_u64_arc pc` on `(arcMonoProg, arcProgBundle)`. -/
theorem myCellSetU64_poly_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v_old v_new : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellSetU64Mfn
        (myCellSetU64Spec (GF := GF) pc pool F N pl γ q v_old v_new) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_u64_arc pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellU64InstCtx pc
  have hmono_eq : κ.monoEnv = myCellU64Env := rfl
  have hstd_prog : StandardFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myCellSetPf myCellU64Env myCellSetU64Mfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog arcProgTbl myCellSetPf κ.monoEnv myCellSetU64Mfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucGetU64Name = some ucGetU64Mfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk arcMonoProg_initOk
    (by arc_kernel_rfl : arcMonoProg.functions.get ucGetU64Name = some ucGetU64Mfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellSetSb 6) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog arcProgTbl κ.monoEnv callee (some fnName) →
      fnName = ucGetU64Name := by
    have hchk : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl myCellU64Env
        (arcSbCallFp myCellSetSb 6) ucGetU64Name = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellSetU64Mfn
      (myCellSetPolySpec pc I arcSz8 arcAl8 arcMyCellU64Ty arcMyCellU64Pointee
        pool F N pl γ q (.int (Int.ofNat v_old.toNat)) (.int (Int.ofNat v_new.toNat))) := by
    unfold lfn_spec; imodintro
    exact myCellSet_poly_lfn_wp arcProgOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_int_isCopy pc arcU64Int arcAl8 (by decide) (by decide))
      arcSz8 arcAl8 arcUcU64Ty arcMyCellU64Ty arcHead8 arcHead8 arcUcU64Pointee arcMyCellU64Pointee
      (by decide) arc_u64_layout arc_u64_noSafePtrs (by arc_kernel_rfl) (by arc_kernel_rfl) arc_ucU64_layout arc_myCellU64_layout
      rfl rfl arcMyCellU64Pointee_layout arcUcU64Pointee_layout arcUcU64Pointee_inhabited
      hstd (by arc_kernel_rfl) (by rw [← arcRefShrMyCellU64_eq]; arc_kernel_rfl)
      (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by rw [← arcRefShrUcU64_eq]; arc_kernel_rfl)
      (hpc ▸ arc_myCellU64_wf) (hpc ▸ arc_ucU64_wf)
      (by rw [← arcRefShrMyCellU64_eq, hpc]; exact arc_refShrMyCellU64_wf)
      (by rw [← arcRefShrUcU64_eq, hpc]; exact arc_refShrUcU64_wf)
      (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTyTrue_of_tyLowers_fast myCellU64_poly_certs.1 hlow)
      (fun pt href => by rw [hbdl] at href; rw [hbdl, hmono_eq, ← arcRefShrUcU64_eq]; exact resolvePolyTy_of_sharedRefLowers_fast myCellU64_poly_certs.2.1 href)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellU64_poly_certs.2.2.1 hlow)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellU64_poly_certs.2.2.2 hlow)
      huc_callee huc_get (hfn_dom ucGetU64Name ucGetU64Mfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl)
      ⟨⟨mkName 1⟩, by arc_kernel_rfl, by rw [← arcRefShrUcU64_eq]; arc_kernel_rfl⟩
      TermPost
      (fun tp dq v_uc => by rw [← arcRefShrUcU64_eq]; exact ucGetU64_live_fn_spec pc.env hpc TermPost tp dq v_uc)
      pool F N pl γ q (.int (Int.ofNat v_old.toNat)) (.int (Int.ofNat v_new.toNat))
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellSetU64Mfn _ (myCellSetU64Spec pc pool F N pl γ q v_old v_new) ?_ ?_)
  · intro γt args
    dsimp only [myCellSetU64Spec, myCellSetPolySpec]
    iintro ⟨%hpure, Hshr, Hval, Hpool, #Hinb⟩
    iexists (.Int (Int.ofNat v_old.toNat)), (.Int (Int.ofNat v_new.toNat))
    isplitr; · (ipureintro; rw [← arcRefShrMyCellU64_eq]; exact hpure)
    dsimp only [I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp, arcMyCellWrapVal]
    isplitr; · (ipureintro; exact ⟨Int.ofNat v_new.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v_new⟩)
    isplitr; · (ipureintro; exact ⟨.Int (Int.ofNat v_new.toNat), Int.ofNat v_new.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v_new⟩)
    iframe Hshr Hval Hpool Hinb
  · intro γt rv
    dsimp only [myCellSetU64Spec, myCellSetPolySpec, I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp]
    iintro ⟨%mv_new, %hrv, %hconc, _, Hshr, Hval, Hpool, #Hinb⟩
    rcases hconc with ⟨n, hn_eq, hmv_eq, _⟩
    injection hn_eq with hn_eq'; subst hn_eq' hmv_eq
    isplitr; · (ipureintro; exact hrv)
    iframe Hshr Hval Hpool Hinb

end PolymorphicMyCellProofs

/-! ## Section 3: Non-Vacuous `T = bool` (`T ≠ u64`) `ProgCtx X86_64` & Concrete `MyCell<bool>` Specs (`[P1-2]`) -/

noncomputable section ConcreteMyCellBool

/-- 1-byte, 1-aligned `TupleHeadLayout` for `UnsafeCell<bool>` and `MyCell<bool>`. -/
def cellBoolHead : TupleHeadLayout :=
  { «end» := arcSz1, align := arcAl1, packed_align := none }

def cellBoolUcTy : MiniRust.Ty :=
  .Tuple [(Size.ZERO, .Bool)] cellBoolHead none

def cellBoolTy : MiniRust.Ty :=
  .Tuple [(Size.ZERO, cellBoolUcTy)] cellBoolHead none

def cellBoolPointee : PointeeInfo :=
  { layout := .Sized arcSz1 arcAl1
    inhabited := true
    unsafe_cells := .Sized [(Size.ZERO, arcSz1)]
    freeze := false
    unpin := true }

def cellBoolRefMyCellTy : MiniRust.Ty :=
  .Ptr (.Ref .Immutable cellBoolPointee)

def cellBoolRefUcTy : MiniRust.Ty :=
  .Ptr (.Ref .Immutable cellBoolPointee)

@[reducible] def arcMyCellBoolVal (b : Bool) : MrValue :=
  .Tuple [.Tuple [.Bool b]]

theorem cellBoolUc_layout : cellBoolUcTy.layout? X86_64 = some (.Sized arcSz1 arcAl1) := rfl
theorem cellBool_layout : cellBoolTy.layout? X86_64 = some (.Sized arcSz1 arcAl1) := rfl
theorem cellBoolRefMyCell_layout : cellBoolRefMyCellTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl
theorem cellBoolRefUc_layout : cellBoolRefUcTy.layout? X86_64 = some (.Sized arcSz8 arcAl8) := rfl

theorem cellBoolUc_wf (prog : Program) : cellBoolUcTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog cellBoolUcTy 128 rfl

theorem cellBool_wf (prog : Program) : cellBoolTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog cellBoolTy 128 rfl

theorem cellBoolRefMyCell_wf (prog : Program) : cellBoolRefMyCellTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog cellBoolRefMyCellTy 128 rfl

theorem cellBoolRefUc_wf (prog : Program) : cellBoolRefUcTy.Wf X86_64 prog :=
  MiniRust.Poly.checkTyWfFuel_sound X86_64 prog cellBoolRefUcTy 128 rfl

set_option Elab.async false in
theorem cellBoolUc_noSafePtrs : cellBoolUcTy.hasNoSafePtrs = true := by cbv
set_option Elab.async false in
theorem cellBool_noSafePtrs : cellBoolTy.hasNoSafePtrs = true := by cbv

/-- Valid `OracleEntry` for `core::cell::UnsafeCell<bool>` (`declId = 4`), using strictly
    genuine `OracleEntry` fields. -/
def myCellBoolUcOracleEntry : OracleEntry :=
  { declId := 4
    name := "core::cell::UnsafeCell"
    typeArgs := [.Bool]
    typeArgPointees := [boolResolvedTy.pointee]
    typeArgPointeeOnly := [false]
    typeArgDynAssocValKeys := [[]]
    typeArgNominalKeys := [.bool]
    constArgs := []
    resolvedTraitArgs := [.Builtin 2 [] false, .NoopDestruct]
    resolvedTraitArgWitnesses := []
    monoTy := cellBoolUcTy
    pointeeInfo := some cellBoolPointee
    rawUnpin? := some true
    rawUnsafeUnpin? := some true
    markerTraitsExact := true }

/-- Valid `OracleEntry` for `arc::MyCell<bool>` (`declId = 1`), including the `Sized → MetaSized`
    parent witness in `resolvedTraitArgWitnesses` so `HasRepr` and `OracleDeclExactNonLegacy`
    hold unconditionally. -/
def myCellBoolMcOracleEntry : OracleEntry :=
  { declId := 1
    name := "arc::MyCell"
    typeArgs := [.Bool]
    typeArgPointees := [boolResolvedTy.pointee]
    typeArgPointeeOnly := [false]
    typeArgDynAssocValKeys := [[]]
    typeArgNominalKeys := [.bool]
    constArgs := []
    resolvedTraitArgs := [.Builtin 0 [] false, .NoopDestruct]
    resolvedTraitArgWitnesses := [.mk [(.Builtin 2 [] false, .empty)] [], .empty]
    monoTy := cellBoolTy
    pointeeInfo := some cellBoolPointee
    rawUnpin? := some true
    rawUnsafeUnpin? := some true
    markerTraitsExact := true }

/-- Valid `LayoutOracle` for `()` (`declId = 0`), `UnsafeCell<bool>` (`declId = 4`), and
    `MyCell<bool>` (`declId = 1`). -/
def myCellBoolValidOracle : LayoutOracle :=
  { entries := (arcProgOracle.entries.filter (·.declId == 0)) ++
      [myCellBoolUcOracleEntry, myCellBoolMcOracleEntry] }

def myCellBoolBundle : PolyBundle :=
  { arcProgBundle with oracle := myCellBoolValidOracle }

/-! ### Kernel-Transparent `u64 → bool` Monomorphized Function Synthesis (Zero `WellFounded.fix`) -/

private def cellSubstU64ToBoolPtrType : PtrType → PtrType
  | .Ref .Immutable { layout := .Sized { raw := 8 } _, .. } => .Ref .Immutable cellBoolPointee
  | pt => pt

private def cellSubstU64ToBoolTy : MiniRust.Ty → MiniRust.Ty
  | .Int { signed := .Unsigned, size := { raw := 8 } } => .Bool
  | .Tuple [({ raw := 0 }, .Int { signed := .Unsigned, size := { raw := 8 } })] _ none => cellBoolUcTy
  | .Tuple [({ raw := 0 }, .Tuple [({ raw := 0 }, .Int { signed := .Unsigned, size := { raw := 8 } })] _ none)] _ none =>
    cellBoolTy
  | .Ptr pt => .Ptr (cellSubstU64ToBoolPtrType pt)
  | ty => ty

private def cellSubstU64ToBoolConst (calleeReplacement : FnName) : Constant → Constant
  | .FnPointer _ => .FnPointer calleeReplacement
  | c => c

private def cellSubstU64ToBoolUnOp : MiniRust.UnOp → MiniRust.UnOp
  | .Cast (.Transmute ty) => .Cast (.Transmute (cellSubstU64ToBoolTy ty))
  | .ComputeSize ty => .ComputeSize (cellSubstU64ToBoolTy ty)
  | .ComputeAlign ty => .ComputeAlign (cellSubstU64ToBoolTy ty)
  | op => op

private def cellSubstU64ToBoolBinOp : MiniRust.BinOp → MiniRust.BinOp
  | .ConstructWidePointer pt => .ConstructWidePointer (cellSubstU64ToBoolPtrType pt)
  | op => op

mutual
  private def cellSubstU64ToBoolVal (callee : FnName) : ValueExpr → ValueExpr
    | .Constant c ty => .Constant (cellSubstU64ToBoolConst callee c) (cellSubstU64ToBoolTy ty)
    | .Tuple es ty => .Tuple (cellSubstU64ToBoolValList callee es) (cellSubstU64ToBoolTy ty)
    | .Union f e ty => .Union f (cellSubstU64ToBoolVal callee e) (cellSubstU64ToBoolTy ty)
    | .Variant d e ty => .Variant d (cellSubstU64ToBoolVal callee e) (cellSubstU64ToBoolTy ty)
    | .GetDiscriminant p => .GetDiscriminant (cellSubstU64ToBoolPlace callee p)
    | .Load p => .Load (cellSubstU64ToBoolPlace callee p)
    | .AddrOf p pt => .AddrOf (cellSubstU64ToBoolPlace callee p) (cellSubstU64ToBoolPtrType pt)
    | .UnOp op e => .UnOp (cellSubstU64ToBoolUnOp op) (cellSubstU64ToBoolVal callee e)
    | .BinOp op l r =>
      .BinOp (cellSubstU64ToBoolBinOp op) (cellSubstU64ToBoolVal callee l) (cellSubstU64ToBoolVal callee r)

  private def cellSubstU64ToBoolPlace (callee : FnName) : PlaceExpr → PlaceExpr
    | .Local l => .Local l
    | .Deref e ty => .Deref (cellSubstU64ToBoolVal callee e) (cellSubstU64ToBoolTy ty)
    | .Field p f => .Field (cellSubstU64ToBoolPlace callee p) f
    | .Index p i => .Index (cellSubstU64ToBoolPlace callee p) (cellSubstU64ToBoolVal callee i)
    | .Downcast p d => .Downcast (cellSubstU64ToBoolPlace callee p) d

  private def cellSubstU64ToBoolValList (callee : FnName) : List ValueExpr → List ValueExpr
    | [] => []
    | x :: xs => cellSubstU64ToBoolVal callee x :: cellSubstU64ToBoolValList callee xs
end

private def cellSubstU64ToBoolArg (callee : FnName) : ArgumentExpr → ArgumentExpr
  | .ByValue v => .ByValue (cellSubstU64ToBoolVal callee v)
  | .InPlace p => .InPlace (cellSubstU64ToBoolPlace callee p)

private def cellSubstU64ToBoolStmt (callee : FnName) : MiniRust.Statement → MiniRust.Statement
  | .Assign d s => .Assign (cellSubstU64ToBoolPlace callee d) (cellSubstU64ToBoolVal callee s)
  | .PlaceMention p => .PlaceMention (cellSubstU64ToBoolPlace callee p)
  | .SetDiscriminant d v => .SetDiscriminant (cellSubstU64ToBoolPlace callee d) v
  | .Validate p fe => .Validate (cellSubstU64ToBoolPlace callee p) fe
  | .Deinit p => .Deinit (cellSubstU64ToBoolPlace callee p)
  | .StorageLive l => .StorageLive l
  | .StorageDead l => .StorageDead l

private def cellSubstU64ToBoolTerm (callee : FnName) : Terminator → Terminator
  | .Goto b => .Goto b
  | .Switch v cs fb => .Switch (cellSubstU64ToBoolVal callee v) cs fb
  | .Unreachable => .Unreachable
  | .Intrinsic op args ret nb =>
    .Intrinsic op (cellSubstU64ToBoolValList callee args) (cellSubstU64ToBoolPlace callee ret) nb
  | .Call fn cc args ret nb ub =>
    .Call (cellSubstU64ToBoolVal callee fn) cc (args.map (cellSubstU64ToBoolArg callee))
      (cellSubstU64ToBoolPlace callee ret) nb ub
  | .Return => .Return
  | .StartUnwind p ub => .StartUnwind (cellSubstU64ToBoolVal callee p) ub
  | .StopUnwind b => .StopUnwind b
  | .ResumeUnwind => .ResumeUnwind

private def cellSubstU64ToBoolFn (callee : FnName) (f : Function) : Function where
  locals := ⟨f.locals.entries.map fun (k, t) => (k, cellSubstU64ToBoolTy t)⟩
  args := f.args
  ret := f.ret
  calling_convention := f.calling_convention
  blocks := ⟨f.blocks.entries.map fun (k, bb) =>
    (k, { statements := bb.statements.map (cellSubstU64ToBoolStmt callee)
          terminator := cellSubstU64ToBoolTerm callee bb.terminator
          kind := bb.kind })⟩
  start := f.start
  implicit_writes := f.implicit_writes

def myCellBoolStartName : FnName := ⟨mkName 0⟩
def myCellNewBoolName   : FnName := ⟨mkName 100⟩
def myCellGetBoolName   : FnName := ⟨mkName 101⟩
def myCellSetBoolName   : FnName := ⟨mkName 102⟩
def ucNewBoolName       : FnName := ⟨mkName 103⟩
def ucGetBoolName       : FnName := ⟨mkName 104⟩

def myCellBoolStartMfn : Function where
  locals := (SpecMap.empty.insert ⟨mkName 0⟩ arcUnitTy).2
  args := []
  ret := ⟨mkName 0⟩
  calling_convention := .C
  blocks := (SpecMap.empty.insert ⟨mkName 0⟩
    { statements := [.Assign (.Local ⟨mkName 0⟩) (.Tuple [] arcUnitTy)]
      terminator := .Return
      kind := .Regular }).2
  start := ⟨mkName 0⟩
  implicit_writes := false

def ucNewBoolMfn : Function := cellSubstU64ToBoolFn ucNewBoolName ucNewU64Mfn
def ucGetBoolMfn : Function := cellSubstU64ToBoolFn ucGetBoolName ucGetU64Mfn
def myCellNewBoolMfn : Function := cellSubstU64ToBoolFn ucNewBoolName myCellNewU64Mfn
def myCellGetBoolMfn : Function := cellSubstU64ToBoolFn ucGetBoolName myCellGetU64Mfn
def myCellSetBoolMfn : Function := cellSubstU64ToBoolFn ucGetBoolName myCellSetU64Mfn

/-- Well-formed MiniRust `Program` containing synthesized `MyCell<bool>::{new, get, set}` and
    `UnsafeCell<bool>::{new, get}` (plus a 0-arg unit `start` function). -/
def myCellBoolProg : Program where
  functions :=
    ((((((SpecMap.empty.insert myCellBoolStartName myCellBoolStartMfn).2.insert
      myCellNewBoolName myCellNewBoolMfn).2.insert
      myCellGetBoolName myCellGetBoolMfn).2.insert
      myCellSetBoolName myCellSetBoolMfn).2.insert
      ucNewBoolName ucNewBoolMfn).2.insert
      ucGetBoolName ucGetBoolMfn).2
  start := myCellBoolStartName
  globals := SpecMap.empty
  traits := arcMonoProg.traits
  vtables := SpecMap.empty

theorem myCellBoolProg_initOk : myCellBoolProg.InitOk X86_64 = true := by
  unfold MiniRust.Program.InitOk
  rw [show (myCellBoolProg.checkWf X86_64).isOk = true from
    MiniRust.Poly.checkProgramWfFuel_sound X86_64 myCellBoolProg 128 (by decide +kernel)]
  decide +kernel

def myCellBoolTbl : MonoTables :=
  buildMonoTablesForBundleProg X86_64 (arcSmallLookupBundle myCellBoolBundle) myCellBoolProg

/-! ### Unconditional `ProgCtx X86_64` Proofs for `(myCellBoolProg, myCellBoolBundle)` -/

theorem myCellBoolBundle_withFreshClosures_eq :
    myCellBoolBundle.withFreshClosures = myCellBoolBundle := by
  have hpo : computePointeeOnlyClosure myCellBoolBundle.polyTypes myCellBoolBundle.adts myCellBoolBundle.oracle =
      myCellBoolBundle.pointeeOnlyClosure := by decide +kernel
  have hrc : computeReprCEnumClosure myCellBoolBundle.polyTypes myCellBoolBundle.adts =
      myCellBoolBundle.reprCEnumClosure := by decide +kernel
  have hpoB : (!myCellBoolBundle.pointeeOnlyClosure.isEmpty) = myCellBoolBundle.hasPointeeOnly := by decide +kernel
  have hrcB : (!myCellBoolBundle.reprCEnumClosure.isEmpty) = myCellBoolBundle.hasReprCEnum := by decide +kernel
  unfold PolyBundle.withFreshClosures
  dsimp only
  rw [hpo, hrc, hpoB, hrcB]

set_option Elab.async false in
theorem myCellBoolBundle_oracleValid :
    OracleValid X86_64 myCellBoolProg myCellBoolBundle :=
  MiniRust.Poly.checkBundleOracleFuel_sound X86_64 myCellBoolProg myCellBoolBundle 128 (by
    unfold MiniRust.Poly.checkBundleOracleFuel
    dsimp only
    rw [myCellBoolBundle_withFreshClosures_eq, Bool.and_eq_true]
    exact ⟨by arc_kernel_cbv, by arc_kernel_cbv⟩)

theorem myCellBoolBundle_polyTysWf :
    BundlePolyTysWf X86_64 myCellBoolProg myCellBoolBundle :=
  checkBundlePolyTysWfBool_sound (by decide +kernel)

theorem myCellBoolBundle_noCycleStubs : OracleNoCycleStubs myCellBoolBundle := by
  intro e he
  have hall : myCellBoolBundle.oracle.entries.all (fun x => !x.isCycleStub && !x.isCycleScratch) = true := by
    decide +kernel
  rw [List.all_eq_true] at hall
  have h := hall e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem myCellBool_resolvedTraitRefWf_transfer {tr : ResolvedTraitRef}
    (hsimple : (match tr with
      | .Builtin _ [] _ | .NoopDestruct | .UnknownDestruct => true
      | _ => false) = true) :
    ResolvedTraitRefWf X86_64 myCellBoolProg tr := by
  cases tr with
  | Builtin _ assocs _ =>
    cases assocs with
    | nil => unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; intro p hp; cases hp
    | cons _ _ => cases hsimple
  | NoopDestruct => unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | UnknownDestruct => unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; trivial
  | _ => cases hsimple

set_option Elab.async false in
theorem myCellBoolBundle_oracleExact :
    ∀ declId, OracleDeclExactNonLegacy X86_64 myCellBoolProg myCellBoolBundle declId := by
  have hclauses : checkAllPolyAdtClausesBool myCellBoolBundle = true := by decide +kernel
  have hmeta : checkOracleEntriesMetaBool X86_64 arcMonoProg myCellBoolBundle myCellBoolBundle = true := by
    arc_kernel_cbv
  have hsame4 : checkOracleSameByTypeArgs myCellBoolBundle 4 = true := by arc_kernel_cbv
  have htr_simple : (myCellBoolBundle.oracle.entries.all fun e =>
      e.resolvedTraitArgs.all fun tr =>
        match tr with
        | .Builtin _ [] _ | .NoopDestruct | .UnknownDestruct => true
        | _ => false) = true := by decide +kernel
  have hda_empty : (myCellBoolBundle.oracle.entries.all fun e =>
      e.typeArgDynAssocs.isEmpty) = true := by decide +kernel
  intro declId adt hadt
  refine ⟨all_poly_adt_clauses_of_check hclauses hadt, fun entry hmem hdecl => ?_⟩
  subst hdecl
  obtain ⟨h1, h2, h3, h4, _, _⟩ :=
    oracle_entry_meta_of_check myCellBoolBundle_withFreshClosures_eq hmeta hmem hadt
  have h5 : ∀ tr ∈ entry.resolvedTraitArgs, ResolvedTraitRefWf X86_64 myCellBoolProg tr := by
    intro tr htr
    have he := (List.all_eq_true.mp htr_simple) entry hmem
    exact myCellBool_resolvedTraitRefWf_transfer ((List.all_eq_true.mp he) tr htr)
  have h6 : ∀ da ∈ entry.typeArgDynAssocs, DynAssocListAll (ResolvedTyCoreWf X86_64 myCellBoolProg) da := by
    intro da hda
    have he := List.isEmpty_iff.mp ((List.all_eq_true.mp hda_empty) entry hmem)
    rw [he] at hda; cases hda
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro rTys _ _ _ _ hcompat rTys' entryEnv _ fid r₁ r₂ hfid hr₁ hr₂
  rw [myCellBoolBundle_withFreshClosures_eq] at hr₁
  have hall_filt : (myCellBoolBundle.oracle.entries.all fun x =>
      decide (x.declId ∈ ([0, 1, 4] : List Nat))) = true := by decide +kernel
  have hmem_filt : entry.declId ∈ ([0, 1, 4] : List Nat) :=
    of_decide_eq_true ((List.all_eq_true.mp hall_filt) entry hmem)
  obtain ⟨hrlen, _, _⟩ := rTys_len_of_matchesKeyDestructCompat hcompat
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem_filt
  rcases hmem_filt with hd | hd | hd
  · -- declId = 0: `()` (0 fields)
    rw [hd] at hadt
    let adt0 := (myCellBoolBundle.adts.toList[0]?).get rfl
    have hadt_eq : adt = adt0 := by
      have h0 : findAdt? myCellBoolBundle 0 = .ok adt0 := findAdt?_of_take (n := 16) rfl
      rw [h0] at hadt; exact Except.ok.inj hadt.symm
    subst hadt_eq; cases hfid
  · -- declId = 1: `MyCell<T>` (`Struct [UnsafeCell<T>]`)
    rw [hd] at hadt
    let adt1 := (myCellBoolBundle.adts.toList[1]?).get rfl
    have hadt_eq : adt = adt1 := by
      have h0 : findAdt? myCellBoolBundle 1 = .ok adt1 := findAdt?_of_take (n := 16) rfl
      rw [h0] at hadt; exact Except.ok.inj hadt.symm
    subst hadt_eq
    have hta1 : entry.typeArgs.length = 1 := by
      have hall1 : (myCellBoolBundle.oracle.entries.all fun e =>
          if e.declId == 1 then e.typeArgs.length == 1 else true) = true := by decide +kernel
      rw [List.all_eq_true] at hall1
      have hx := hall1 entry hmem; simp [hd] at hx; exact hx
    rw [hta1] at hrlen
    rcases rTys with _ | ⟨r0, _ | _⟩ <;> simp at hrlen
    let fs1 : List PolyTyId := match adt1.kind with | .Struct fs => fs | _ => []
    have hlen_fs1 : fs1.length = 1 := rfl
    let f1 := fs1.headD 0
    have hfid_eq : fid = f1 := by
      rcases hfs_eq : fs1 with _ | ⟨a, _ | _⟩ <;> simp [hfs_eq] at hlen_fs1
      have hm : fid ∈ [a] := hfs_eq ▸ hfid
      have ha : a = f1 := by dsimp only [f1]; simp [hfs_eq]
      rw [ha] at hm; exact List.mem_singleton.mp hm
    subst hfid_eq
    let subAdt4 := (myCellBoolBundle.adts.toList[4]?).get rfl
    let t0 : PolyTyId := match myCellBoolBundle.polyTypes.toList[f1]? with | some (.Adt _ (t :: _) _ _) => t | _ => 0
    let trs : List TraitRefId := match myCellBoolBundle.polyTypes.toList[f1]? with | some (.Adt _ _ _ trs) => trs | _ => []
    have hgp1 : getPolyTy? myCellBoolBundle f1 = .ok (.Adt 4 [t0] [] trs) := getPolyTy?_of_toList (by arc_kernel_rfl)
    have hgpt0 : getPolyTy? myCellBoolBundle t0 = .ok (.TypeVar 0 0) := getPolyTy?_of_toList (by arc_kernel_rfl)
    have hadt4 : findAdt? myCellBoolBundle 4 = .ok subAdt4 := findAdt?_of_take (n := 16) rfl
    have hna4 : ∀ a, subAdt4.kind ≠ .Alias a := by
      intro a ha; have hne : (match subAdt4.kind with | .Alias _ => false | _ => true) = true := rfl
      rw [ha] at hne; cases hne
    obtain ⟨e1, pi1, rArg1, hm1, hd1, hp1, hrArg1, hta_e1, hr1_ty, hr1_pi⟩ :=
      resolvePoly?_adt1_oracle_entry hgp1 hadt4 hna4 hr₁
    obtain ⟨e2, pi2, rArg2, hm2, hd2, hp2, hrArg2, hta_e2, hr2_ty, hr2_pi⟩ :=
      resolvePoly?_adt1_oracle_entry hgp1 hadt4 hna4 hr₂
    obtain ⟨hrArg1_ty, _⟩ := resolvePoly?_typeVar0_eq hgpt0 (by dsimp only [entryEnv, rTys']; rfl) hrArg1
    obtain ⟨hrArg2_ty, _⟩ := resolvePoly?_typeVar0_eq hgpt0 (rArg := r0) rfl hrArg2
    have hta_eq : e1.typeArgs = e2.typeArgs := by rw [hta_e1, hta_e2, hrArg1_ty, hrArg2_ty]
    obtain ⟨hmty, hpi_eq⟩ := oracle_same_by_typeArgs_of_check hsame4 hm1 hm2 hd1 hd2 hta_eq hp1 hp2
    exact ⟨hr1_ty.trans (hmty.trans hr2_ty.symm), hr1_pi.trans (hpi_eq.trans hr2_pi.symm)⟩
  · -- declId = 4: `UnsafeCell<T>` (`Struct [T]`)
    rw [hd] at hadt
    let adt4 := (myCellBoolBundle.adts.toList[4]?).get rfl
    have hadt_eq : adt = adt4 := by
      have h0 : findAdt? myCellBoolBundle 4 = .ok adt4 := findAdt?_of_take (n := 16) rfl
      rw [h0] at hadt; exact Except.ok.inj hadt.symm
    subst hadt_eq
    have hta1 : entry.typeArgs.length = 1 := by
      have hall1 : (myCellBoolBundle.oracle.entries.all fun e =>
          if e.declId == 4 then e.typeArgs.length == 1 else true) = true := by decide +kernel
      rw [List.all_eq_true] at hall1
      have hx := hall1 entry hmem; simp [hd] at hx; exact hx
    rw [hta1] at hrlen
    rcases rTys with _ | ⟨r0, _ | _⟩ <;> simp at hrlen
    let fs4 : List PolyTyId := match adt4.kind with | .Struct fs => fs | _ => []
    have hlen_fs4 : fs4.length = 1 := rfl
    let f4_0 := fs4[0]'(by rw [hlen_fs4]; decide)
    have hfid_eq : fid = f4_0 := by
      rcases hfs_eq : fs4 with _ | ⟨a, _ | _⟩ <;> simp [hfs_eq] at hlen_fs4
      have hm : fid ∈ [a] := hfs_eq ▸ hfid
      have ha : a = f4_0 := by dsimp only [f4_0]; simp [hfs_eq]
      rw [ha] at hm; exact List.mem_singleton.mp hm
    subst hfid_eq
    have hgp : getPolyTy? myCellBoolBundle f4_0 = .ok (.TypeVar 0 0) := getPolyTy?_of_toList (by arc_kernel_rfl)
    obtain ⟨ht1, hp1⟩ := resolvePoly?_typeVar0_eq hgp (by dsimp only [entryEnv, rTys']; rfl) hr₁
    obtain ⟨ht2, hp2⟩ := resolvePoly?_typeVar0_eq hgp (rArg := r0) rfl hr₂
    exact ⟨ht1.trans ht2.symm, hp1.trans hp2.symm⟩

/-- Construct a `ProgCtx X86_64` over `{ arcProgBundle with oracle := myCellBoolValidOracle }`
    and `myCellBoolProg` for any `env : GlobalEnv (BasicMem X86_64)` with `env.prog = myCellBoolProg`,
    discharging all four `ProgCtx` invariants without vacuity. -/
def mkMyCellBoolProgCtx (env : GlobalEnv (BasicMem X86_64)) (hprog : env.prog = myCellBoolProg) :
    { pc : ProgCtx X86_64 //
      pc.bundle = { arcProgBundle with oracle := myCellBoolValidOracle } ∧ pc.env = env } :=
  ⟨mkProgCtx myCellBoolBundle myCellBoolProg env hprog
      myCellBoolBundle_oracleValid myCellBoolBundle_polyTysWf
      myCellBoolBundle_oracleExact myCellBoolBundle_noCycleStubs,
    rfl, rfl⟩

/-- Concrete, parameter-free `GlobalEnv (BasicMem X86_64)` over `myCellBoolProg` with injective
    function-pointer table `fn_ptrs` witnessing unconditional `FnPtrDomValid` for every function. -/
def myCellBoolGlobalEnv : GlobalEnv (BasicMem X86_64) where
  prog := myCellBoolProg
  global_ptrs := SpecMap.empty
  fn_ptrs :=
    ((((((SpecMap.empty.insert myCellBoolStartName { addr := 0x1000, provenance := none }).2.insert
      myCellNewBoolName { addr := 0x1008, provenance := none }).2.insert
      myCellGetBoolName { addr := 0x1010, provenance := none }).2.insert
      myCellSetBoolName { addr := 0x1018, provenance := none }).2.insert
      ucNewBoolName { addr := 0x1020, provenance := none }).2.insert
      ucGetBoolName { addr := 0x1028, provenance := none }).2
  vtable_ptrs := SpecMap.empty
  stdout := .Stdout
  stderr := .Stderr

/-- Closed, parameter-free `ProgCtx X86_64` witnessing non-vacuity of
    `pc.bundle = { arcProgBundle with oracle := myCellBoolValidOracle }` and `pc.env = myCellBoolGlobalEnv`. -/
def myCellBoolValidProgCtx : ProgCtx X86_64 :=
  (mkMyCellBoolProgCtx myCellBoolGlobalEnv rfl).1

theorem myCellBoolValidProgCtx_bundle :
    myCellBoolValidProgCtx.bundle = { arcProgBundle with oracle := myCellBoolValidOracle } := rfl

theorem myCellBoolValidProgCtx_prog :
    myCellBoolValidProgCtx.env.prog = myCellBoolProg := rfl

theorem myCellBoolGlobalEnv_ucNew_dom :
    ∃ fnPtr : MrThinPtr, FnPtrDomValid myCellBoolGlobalEnv ucNewBoolName fnPtr := by
  refine ⟨{ addr := 0x1020, provenance := none }, rfl, ?_⟩
  intro name ptr' hmem hptr
  subst hptr
  have hdec : (myCellBoolGlobalEnv.fn_ptrs.entries.all fun (nm, p) =>
      if p.addr == 0x1020 && p.provenance.isNone then nm == ucNewBoolName else true) = true := by
    decide +kernel
  have h := (List.all_eq_true.mp hdec) (name, { addr := 0x1020, provenance := none }) hmem
  simpa [beq_iff_eq] using h

theorem myCellBoolGlobalEnv_ucGet_dom :
    ∃ fnPtr : MrThinPtr, FnPtrDomValid myCellBoolGlobalEnv ucGetBoolName fnPtr := by
  refine ⟨{ addr := 0x1028, provenance := none }, rfl, ?_⟩
  intro name ptr' hmem hptr
  subst hptr
  have hdec : (myCellBoolGlobalEnv.fn_ptrs.entries.all fun (nm, p) =>
      if p.addr == 0x1028 && p.provenance.isNone then nm == ucGetBoolName else true) = true := by
    decide +kernel
  have h := (List.all_eq_true.mp hdec) (name, { addr := 0x1028, provenance := none }) hmem
  simpa [beq_iff_eq] using h

theorem myCellBoolGlobalEnv_fnPtrDomValid :
    ∀ fnName func, myCellBoolGlobalEnv.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid myCellBoolGlobalEnv fnName fnPtr := by
  intro fnName func hget
  have hmem : (fnName, func) ∈ myCellBoolProg.functions.entries := by
    dsimp only [myCellBoolGlobalEnv, SpecMap.get] at hget
    cases hf : (myCellBoolProg.functions.entries.find? fun (ek, _) => compare ek fnName == .eq) with
    | none => rw [hf] at hget; cases hget
    | some p =>
      rcases p with ⟨k, v⟩
      rw [hf] at hget; injection hget with hfunc; subst v
      have hm := List.mem_of_find?_eq_some hf
      have hcmp : compare k fnName = .eq := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have hk : k = fnName := Std.LawfulEqOrd.eq_of_compare hcmp
      subst hk; exact hm
  have hnames : (myCellBoolProg.functions.entries.all fun (nm, _) =>
      decide (nm ∈ ([myCellBoolStartName, myCellNewBoolName, myCellGetBoolName,
        myCellSetBoolName, ucNewBoolName, ucGetBoolName] : List FnName))) = true := by
    decide +kernel
  have hnm_mem : fnName ∈ ([myCellBoolStartName, myCellNewBoolName, myCellGetBoolName,
      myCellSetBoolName, ucNewBoolName, ucGetBoolName] : List FnName) :=
    of_decide_eq_true ((List.all_eq_true.mp hnames) (fnName, func) hmem)
  have hmk : ∀ (target : FnName) (addr : Int),
      myCellBoolGlobalEnv.fn_ptrs.get target = some { addr := addr, provenance := none } →
      (myCellBoolGlobalEnv.fn_ptrs.entries.all fun (nm, p) =>
        if p.addr == addr && p.provenance.isNone then nm == target else true) = true →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid myCellBoolGlobalEnv target fnPtr := by
    intro target addr hg hall
    refine ⟨{ addr := addr, provenance := none }, hg, fun name ptr' hm hp => ?_⟩
    subst hp
    have h := (List.all_eq_true.mp hall) (name, { addr := addr, provenance := none }) hm
    simpa [beq_iff_eq] using h
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hnm_mem
  rcases hnm_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmk myCellBoolStartName 0x1000 rfl (by decide +kernel)
  · exact hmk myCellNewBoolName 0x1008 rfl (by decide +kernel)
  · exact hmk myCellGetBoolName 0x1010 rfl (by decide +kernel)
  · exact hmk myCellSetBoolName 0x1018 rfl (by decide +kernel)
  · exact myCellBoolGlobalEnv_ucNew_dom
  · exact myCellBoolGlobalEnv_ucGet_dom

/-! ### `InstCtx`, `UnsafeCell<bool>::{new, get}` Shims, & Concrete `MyCell<bool>` Instantiations -/

def myCellBoolEnv : MonoEnv :=
  { tyArgs := [boolResolvedTy]
    constArgs := []
    traitArgs := [.Builtin 0 [] false, .Impl 13 [] [] [], .NoopDestruct] }

def mkMyCellBoolInstCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) : InstCtx X86_64 GF pc SemCtx.empty :=
  { tyArgs := [semTyInterp_bool pc]
    constArgs := []
    traitArgs := [
      TraitClauseSpec.ofRef (.Builtin 0 [] false)
        (by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; intro _ h; cases h)
        (by unfold TraitRefAllTy; intro _ h; cases h),
      TraitClauseSpec.ofRef (.Impl 13 [] [] [])
        (by unfold ResolvedTraitRefWf; rw [ResolvedTraitRefAll.eq_def]; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩)
        (by unfold TraitRefAllTy; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩),
      TraitClauseSpec.noopDestruct
    ] }

theorem ucNewBool_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = myCellBoolProg)
    (TermPost : TerminationInfo → IProp GF) (inVal : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost ucNewBoolMfn
        (fun args => iprop(⌜args = [(inVal, .Bool)]⌝))
        (fun rv => iprop(⌜rv = .Tuple [inVal]⌝)) := by
  have hwf : ucNewBoolMfn.Wf X86_64 env.prog := by
    rw [hpc]
    exact (function_wf_of_initOk myCellBoolProg_initOk
      (by arc_kernel_rfl : myCellBoolProg.functions.get ucNewBoolName = some ucNewBoolMfn)).1
  exact live_fn_spec_unsafeCell_new arc_widePtrWf env TermPost ucNewBoolMfn
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 0⟩
    .Bool cellBoolUcTy cellBoolHead arcSz1 arcAl1 arcAl1 inVal false
    hwf (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by decide)
    (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    arc_bool_layout cellBoolUc_layout arc_bool_noSafePtrs cellBoolUc_noSafePtrs (by arc_kernel_rfl)

theorem ucGetBool_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = myCellBoolProg)
    (TermPost : TerminationInfo → IProp GF)
    (thin_ptr : MrThinPtr) (dq : DFrac) (v : MrValue) :
    let pl : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost ucGetBoolMfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), cellBoolRefUcTy)]⌝ ∗
          live_place_pts X86_64 env pl dq v cellBoolUcTy ∗ live_place_inbounds X86_64 pl arcSz1))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗
          live_place_pts X86_64 env pl dq v cellBoolUcTy ∗ live_place_inbounds X86_64 pl arcSz1)) := by
  intro pl
  have hwf : ucGetBoolMfn.Wf X86_64 env.prog := by
    rw [hpc]
    exact (function_wf_of_initOk myCellBoolProg_initOk
      (by arc_kernel_rfl : myCellBoolProg.functions.get ucGetBoolName = some ucGetBoolMfn)).1
  exact live_fn_spec_unsafeCell_get_direct arc_widePtrWf env TermPost ucGetBoolMfn
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 3⟩ ⟨mkName 4⟩ ⟨mkName 5⟩ ⟨mkName 6⟩ ⟨mkName 0⟩
    cellBoolPointee cellBoolUcTy arcSz1 arcAl1 thin_ptr dq v
    hwf (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    rfl cellBoolUc_layout (by arc_kernel_rfl)

/-- Concrete `T = bool` specification for `MyCell<bool>::new(v: bool) -> MyCell<bool>` (`FD[4]`). -/
def myCellNewBoolSpec {GF : BundledGFunctors} (b : Bool) : LFnSpec GF where
  Pre := fun _ args =>
    iprop(⌜args = [(.Bool b, .Bool)]⌝)
  Post := fun _ rv =>
    iprop(⌜rv = arcMyCellBoolVal b⌝)

/-- Concrete `T = bool` specification for `MyCell<bool>::get(&self) -> bool` (`FD[5]`). -/
def myCellGetBoolSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b : Bool) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, cellBoolRefMyCellTy)] ∧
      ↑N ⊆ F ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ arcAl1.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 1) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool N pc.env pl cellBoolTy γ q ∗
    cellVal γ.val (arcMyCellBoolVal b) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz1)
  Post := fun _ rv => iprop(
    ⌜rv = .Bool b⌝ ∗
    cellShr X86_64 pool N pc.env pl cellBoolTy γ q ∗
    cellVal γ.val (arcMyCellBoolVal b) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz1)

/-- Concrete `T = bool` specification for `MyCell<bool>::set(&self, v: bool)` (`FD[6]`). -/
def myCellSetBoolSpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b_old b_new : Bool) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, cellBoolRefMyCellTy), (.Bool b_new, .Bool)] ∧
      ↑N ⊆ F ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ arcAl1.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 1) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool N pc.env pl cellBoolTy γ q ∗
    cellVal γ.val (arcMyCellBoolVal b_old) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz1)
  Post := fun _ rv => iprop(
    ⌜rv = unitValue⌝ ∗
    cellShr X86_64 pool N pc.env pl cellBoolTy γ q ∗
    cellVal γ.val (arcMyCellBoolVal b_new) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz1)

set_option Elab.async false in
/-- Concrete `T = bool` (`T ≠ u64`) specification for `MyCell<bool>::new` (`FD[4]`), derived
    by instantiating `myCellNew_poly_lfn_wp` at `I = semTyInterp_bool pc` under `myCellBoolValidOracle`. -/
theorem myCellNewBool_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = myCellBoolProg)
    (hbdl : pc.bundle = { arcProgBundle with oracle := myCellBoolValidOracle })
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (b : Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellNewBoolMfn (myCellNewBoolSpec (GF := GF) b) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_bool pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellBoolInstCtx pc
  have hmono_eq : κ.monoEnv = myCellBoolEnv := rfl
  have hstd_prog : StandardFunInst X86_64 myCellBoolBundle myCellBoolProg myCellBoolTbl
      myCellNewPf myCellBoolEnv myCellNewBoolMfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog myCellBoolTbl myCellNewPf κ.monoEnv myCellNewBoolMfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucNewBoolName = some ucNewBoolMfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk myCellBoolProg_initOk
    (by arc_kernel_rfl : myCellBoolProg.functions.get ucNewBoolName = some ucNewBoolMfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellNewSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog myCellBoolTbl κ.monoEnv callee (some fnName) →
      fnName = ucNewBoolName := by
    have hchk14 : checkAllMatchingFnPtrsInstToFast arcCrate myCellBoolBundle myCellBoolTbl
        myCellBoolEnv (arcSbCallFp myCellNewSb 4) ucNewBoolName = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk14 hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellNewBoolMfn (myCellNewPolySpec pc I (.bool b)) := by
    unfold lfn_spec; imodintro
    exact myCellNew_poly_lfn_wp myCellBoolValidOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_bool_isCopy pc)
      arcSz1 arcAl1 arcAl1 arcAl1 cellBoolUcTy cellBoolTy cellBoolHead cellBoolHead
      arc_bool_layout arc_bool_noSafePtrs rfl rfl cellBoolUc_layout cellBool_layout
      hstd (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (cellBool_wf _) (cellBoolUc_wf _) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast (by arc_kernel_cbv) hlow)
      huc_callee huc_get (hfn_dom ucNewBoolName ucNewBoolMfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl)
      ⟨⟨mkName 1⟩, by arc_kernel_rfl, by arc_kernel_rfl⟩
      TermPost
      (fun mv => ucNewBool_live_fn_spec pc.env hpc TermPost mv)
      (.bool b)
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellNewBoolMfn (myCellNewPolySpec pc I (.bool b)) (myCellNewBoolSpec b) ?_ ?_)
  · intro γt args
    dsimp only [myCellNewBoolSpec, myCellNewPolySpec]
    iintro %ha
    iexists (.Bool b)
    isplitr; · (ipureintro; exact ha)
    dsimp only [I, semTyInterp_bool, mkPrimSemTyInterp]
    isplitr
    · ipureintro; exact ⟨b, rfl, rfl⟩
    · ipureintro; exact ⟨.Bool b, b, rfl, rfl⟩
  · intro γt rv
    dsimp only [myCellNewBoolSpec, myCellNewPolySpec, I, semTyInterp_bool, mkPrimSemTyInterp]
    iintro ⟨%mv, %hrv, %hconc, _⟩
    rcases hconc with ⟨b', hb_eq, hmv_eq⟩
    injection hb_eq with hb_eq'; subst hb_eq' hmv_eq
    ipureintro; exact hrv

private theorem myCellBool_poly_certs :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate myCellBoolBundle myCellBoolEnv true
      (arcSbRefField0Tys myCellGetSb 3).1 cellBoolTy = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate myCellBoolBundle myCellBoolEnv
      (arcSbRefField0Tys myCellGetSb 3).2 cellBoolRefUcTy = true ∧
    checkAllMatchingPolyTysResolveFast arcCrate myCellBoolBundle myCellBoolEnv
      (arcSbCopyPlaceTy myCellGetSb 6) .Bool = true ∧
    checkAllMatchingPolyTysResolveFast arcCrate myCellBoolBundle myCellBoolEnv
      (arcSbAssignDestTy myCellSetSb 11) arcUnitTy = true :=
  ⟨by arc_kernel_cbv, by arc_kernel_cbv, by arc_kernel_cbv, by arc_kernel_cbv⟩

/-- Concrete `T = bool` (`T ≠ u64`) specification for `MyCell<bool>::get` (`FD[5]`), derived
    by instantiating `myCellGet_poly_lfn_wp` at `I = semTyInterp_bool pc` under `myCellBoolValidOracle`. -/
theorem myCellGetBool_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = myCellBoolProg)
    (hbdl : pc.bundle = { arcProgBundle with oracle := myCellBoolValidOracle })
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b : Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellGetBoolMfn
        (myCellGetBoolSpec (GF := GF) pc pool F N pl γ q b) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_bool pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellBoolInstCtx pc
  have hmono_eq : κ.monoEnv = myCellBoolEnv := rfl
  have hstd_prog : StandardFunInst X86_64 myCellBoolBundle myCellBoolProg myCellBoolTbl
      myCellGetPf myCellBoolEnv myCellGetBoolMfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog myCellBoolTbl myCellGetPf κ.monoEnv myCellGetBoolMfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucGetBoolName = some ucGetBoolMfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk myCellBoolProg_initOk
    (by arc_kernel_rfl : myCellBoolProg.functions.get ucGetBoolName = some ucGetBoolMfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellGetSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog myCellBoolTbl κ.monoEnv callee (some fnName) →
      fnName = ucGetBoolName := by
    have hchk : checkAllMatchingFnPtrsInstToFast arcCrate myCellBoolBundle myCellBoolTbl myCellBoolEnv
        (arcSbCallFp myCellGetSb 4) ucGetBoolName = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellGetBoolMfn
      (myCellGetPolySpec pc I arcSz1 arcAl1 cellBoolTy cellBoolPointee pool F N pl γ q (.bool b)) := by
    unfold lfn_spec; imodintro
    exact myCellGet_poly_lfn_wp myCellBoolValidOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_bool_isCopy pc)
      arcSz1 arcAl1 cellBoolUcTy cellBoolTy cellBoolHead cellBoolHead cellBoolPointee cellBoolPointee
      (by decide) arc_bool_layout arc_bool_noSafePtrs rfl rfl cellBoolUc_layout cellBool_layout
      rfl rfl rfl rfl rfl
      hstd (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (cellBool_wf _) (cellBoolUc_wf _) (cellBoolRefMyCell_wf _) (cellBoolRefUc_wf _) (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTyTrue_of_tyLowers_fast myCellBool_poly_certs.1 hlow)
      (fun pt href => by rw [hbdl] at href; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_sharedRefLowers_fast myCellBool_poly_certs.2.1 href)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellBool_poly_certs.2.2.1 hlow)
      huc_callee huc_get (hfn_dom ucGetBoolName ucGetBoolMfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl)
      ⟨⟨mkName 1⟩, by arc_kernel_rfl, by arc_kernel_rfl⟩
      TermPost
      (fun tp dq v_uc => ucGetBool_live_fn_spec pc.env hpc TermPost tp dq v_uc)
      pool F N pl γ q (.bool b)
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellGetBoolMfn _ (myCellGetBoolSpec pc pool F N pl γ q b) ?_ ?_)
  · intro γt args
    dsimp only [myCellGetBoolSpec, myCellGetPolySpec]
    iintro ⟨%hpure, Hshr, Hval, Hpool, #Hinb⟩
    iexists (.Bool b)
    isplitr; · (ipureintro; exact hpure)
    dsimp only [I, semTyInterp_bool, mkPrimSemTyInterp, arcMyCellWrapVal]
    isplitr; · (ipureintro; exact ⟨b, rfl, rfl⟩)
    isplitr; · (ipureintro; exact ⟨.Bool b, b, rfl, rfl⟩)
    iframe Hshr Hval Hpool Hinb
  · intro γt rv
    dsimp only [myCellGetBoolSpec, myCellGetPolySpec, I, semTyInterp_bool, mkPrimSemTyInterp]
    iintro ⟨%mv, %hrv, ⟨%hconc, _⟩, ⟨_, _, Hshr, Hval⟩, Hpool, #Hinb⟩
    rcases hconc with ⟨b', hb_eq, hmv_eq⟩
    injection hb_eq with hb_eq'; subst hb_eq' hmv_eq
    isplitr; · (ipureintro; exact hrv)
    iframe Hshr Hval Hpool Hinb

set_option Elab.async false in
/-- Concrete `T = bool` (`T ≠ u64`) specification for `MyCell<bool>::set` (`FD[6]`), derived
    by instantiating `myCellSet_poly_lfn_wp` at `I = semTyInterp_bool pc` under `myCellBoolValidOracle`. -/
theorem myCellSetBool_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = myCellBoolProg)
    (hbdl : pc.bundle = { arcProgBundle with oracle := myCellBoolValidOracle })
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b_old b_new : Bool) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellSetBoolMfn
        (myCellSetBoolSpec (GF := GF) pc pool F N pl γ q b_old b_new) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_bool pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellBoolInstCtx pc
  have hmono_eq : κ.monoEnv = myCellBoolEnv := rfl
  have hstd_prog : StandardFunInst X86_64 myCellBoolBundle myCellBoolProg myCellBoolTbl
      myCellSetPf myCellBoolEnv myCellSetBoolMfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog myCellBoolTbl myCellSetPf κ.monoEnv myCellSetBoolMfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucGetBoolName = some ucGetBoolMfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk myCellBoolProg_initOk
    (by arc_kernel_rfl : myCellBoolProg.functions.get ucGetBoolName = some ucGetBoolMfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellSetSb 6) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog myCellBoolTbl κ.monoEnv callee (some fnName) →
      fnName = ucGetBoolName := by
    have hchk : checkAllMatchingFnPtrsInstToFast arcCrate myCellBoolBundle myCellBoolTbl myCellBoolEnv
        (arcSbCallFp myCellSetSb 6) ucGetBoolName = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellSetBoolMfn
      (myCellSetPolySpec pc I arcSz1 arcAl1 cellBoolTy cellBoolPointee
        pool F N pl γ q (.bool b_old) (.bool b_new)) := by
    unfold lfn_spec; imodintro
    exact myCellSet_poly_lfn_wp myCellBoolValidOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_bool_isCopy pc)
      arcSz1 arcAl1 cellBoolUcTy cellBoolTy cellBoolHead cellBoolHead cellBoolPointee cellBoolPointee
      (by decide) arc_bool_layout arc_bool_noSafePtrs rfl rfl cellBoolUc_layout cellBool_layout
      rfl rfl rfl rfl rfl
      hstd (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (cellBool_wf _) (cellBoolUc_wf _) (cellBoolRefMyCell_wf _) (cellBoolRefUc_wf _) (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTyTrue_of_tyLowers_fast myCellBool_poly_certs.1 hlow)
      (fun pt href => by rw [hbdl] at href; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_sharedRefLowers_fast myCellBool_poly_certs.2.1 href)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellBool_poly_certs.2.2.1 hlow)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast myCellBool_poly_certs.2.2.2 hlow)
      huc_callee huc_get (hfn_dom ucGetBoolName ucGetBoolMfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl)
      ⟨⟨mkName 1⟩, by arc_kernel_rfl, by arc_kernel_rfl⟩
      TermPost
      (fun tp dq v_uc => ucGetBool_live_fn_spec pc.env hpc TermPost tp dq v_uc)
      pool F N pl γ q (.bool b_old) (.bool b_new)
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellSetBoolMfn _ (myCellSetBoolSpec pc pool F N pl γ q b_old b_new) ?_ ?_)
  · intro γt args
    dsimp only [myCellSetBoolSpec, myCellSetPolySpec]
    iintro ⟨%hpure, Hshr, Hval, Hpool, #Hinb⟩
    iexists (.Bool b_old), (.Bool b_new)
    isplitr; · (ipureintro; exact hpure)
    dsimp only [I, semTyInterp_bool, mkPrimSemTyInterp, arcMyCellWrapVal]
    isplitr; · (ipureintro; exact ⟨b_new, rfl, rfl⟩)
    isplitr; · (ipureintro; exact ⟨.Bool b_new, b_new, rfl, rfl⟩)
    iframe Hshr Hval Hpool Hinb
  · intro γt rv
    dsimp only [myCellSetBoolSpec, myCellSetPolySpec, I, semTyInterp_bool, mkPrimSemTyInterp]
    iintro ⟨%mv_new, %hrv, %hconc, _, Hshr, Hval, Hpool, #Hinb⟩
    rcases hconc with ⟨b', hb_eq, hmv_eq⟩
    injection hb_eq with hb_eq'; subst hb_eq' hmv_eq
    isplitr; · (ipureintro; exact hrv)
    iframe Hshr Hval Hpool Hinb

/-- Closed, hypothesis-free `T = bool` specification on `myCellBoolValidProgCtx` for `MyCell<bool>::new`. -/
theorem myCellNewBool_closed_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (TermPost : TerminationInfo → IProp GF) (b : Bool) :
    ⊢@{IProp GF} lfn_spec myCellBoolValidProgCtx TermPost myCellNewBoolMfn
        (myCellNewBoolSpec (GF := GF) b) :=
  myCellNewBool_lfn_spec myCellBoolValidProgCtx rfl rfl TermPost myCellBoolGlobalEnv_fnPtrDomValid b

/-- Closed, hypothesis-free `T = bool` specification on `myCellBoolValidProgCtx` for `MyCell<bool>::get`. -/
theorem myCellGetBool_closed_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b : Bool) :
    ⊢@{IProp GF} lfn_spec myCellBoolValidProgCtx TermPost myCellGetBoolMfn
        (myCellGetBoolSpec (GF := GF) myCellBoolValidProgCtx pool F N pl γ q b) :=
  myCellGetBool_lfn_spec myCellBoolValidProgCtx rfl rfl TermPost myCellBoolGlobalEnv_fnPtrDomValid
    pool F N pl γ q b

/-- Closed, hypothesis-free `T = bool` specification on `myCellBoolValidProgCtx` for `MyCell<bool>::set`. -/
theorem myCellSetBool_closed_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (TermPost : TerminationInfo → IProp GF)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (b_old b_new : Bool) :
    ⊢@{IProp GF} lfn_spec myCellBoolValidProgCtx TermPost myCellSetBoolMfn
        (myCellSetBoolSpec (GF := GF) myCellBoolValidProgCtx pool F N pl γ q b_old b_new) :=
  myCellSetBool_lfn_spec myCellBoolValidProgCtx rfl rfl TermPost myCellBoolGlobalEnv_fnPtrDomValid
    pool F N pl γ q b_old b_new

end ConcreteMyCellBool

end LLBC.Showcases.UnsafeCellAndArcImported
