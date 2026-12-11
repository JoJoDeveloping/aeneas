/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Proofs.LLBC.Showcases.UnsafeCellAndArcImportedArc

/-!
# Showcase #4: Interior Mutability (`UnsafeCell` / `MyCell`) & Atomic Reference Counting (`MyArc`)

End-to-end structured LLBC AST verification and closed `X86_64` machine adequacy for
`Proofs/LLBC/Showcases/rust_arc/arc.llbc` (extracted from `arc.rs` by Charon `0.1.341`):

1. **Unconditional `OracleValid`**:
   - `arcBundle_oracleValid` (`UnsafeCellAndArcImportedDefs.lean`), proved via
     `MiniRust.Poly.checkBundleOracle_sound X86_64 arcMonoProg arcBundle (by cbv)`.
2. **Genuinely Polymorphic `MyCell<T: Copy>` Verification (`SemTyInterp` + `LAstWP`)**:
   - `myCellNew_poly_lfn_wp`: structured LLBC AST proof of `MyCell<T: Copy>::new(v: T) -> MyCell<T>`
     (`FD[4]`), parameterized over arbitrary `(o : LayoutOracle)` with
     `pc.bundle = { arcBundle with oracle := o }`, arbitrary `I : SemTyInterp X86_64 GF pc`
     (`IsCopyInterp I`), arbitrary `tbl : MonoTables`, and arbitrary `mfn ucNewMfn : Function`.
   - `myCellNewBool_nonvacuous`: non-vacuity witness at `T = bool` (`T ≠ u64`).
   - `myCellNewU64_lfn_spec`: concrete `u64` instantiation on `arcMonoProg`.
3. **100% Structured LLBC AST Verification (`LAstWP` / `AstTactics`) of ALL 10 User Functions**:
   - `MyCell<u64>::new` (`myCellNewU64_lfn_spec`), `MyCell<u64>::get` (`myCellGetU64_lfn_spec`),
     `MyCell<u64>::set` (`myCellSetU64_lfn_spec`).
   - `cell_alias_test` (`FD[0]`): BOTH aliased `cell_alias_test(&c1, &c1) = 20`
     (`cellAliasTest_same_lfn_spec`) and disjoint `cell_alias_test(&ca, &cb) = 10`
     (`cellAliasTest_diff_lfn_spec`).
   - `MyArc<u64>::{new, clone_arc, get_ref, drop_arc}` & `arc_client() = 84`
     (`UnsafeCellAndArcImportedArc.lean`).
   - `main()` (`main_lfn_spec`, `FD[2]`): `20 + 10 + 84 = 114` and `stdout = "114\n"`.
4. **Closed Parameter-Free Machine Adequacy**:
   - `arc_verified_no_ub_panic_abort`: closed, parameter-free, Iris-free `RawMachineTrace` safety
     over `arcMonoProg` on `X86_64`, proving zero panic, zero UB/abort/ill-formed states, and
     `out = "114\n" ∧ err = ""` on termination.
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

/-! ## Section 1: Region-Parametric Lowering Inversions & `LAstWP` Helpers -/

section LoweringAndAstHelpers

@[simp] theorem arcLocalEq_mkName (a b : Nat) :
    arcLocalEq ⟨mkName a⟩ ⟨mkName b⟩ = (UInt32.ofNat a == UInt32.ofNat b) := rfl

attribute [simp] arcRemoveLocal

theorem arc_unit_val_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    ⊢@{IProp GF} val_valid X86_64 env unitValue arcUnitTy := by
  unfold val_valid unitValue arcUnitTy MiniRust.unitTy tuple_fields_valid
  ipureintro; exact ⟨rfl, trivial⟩

theorem arc_placeLowersAux_fieldLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {fuel : Nat}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty } mp (fuel + 2) = true) :
    mp = .Field (.Local n) idx := by
  obtain ⟨sub, rfl, hsub⟩ := arc_placeLowersAux_fieldNone hspec hpl
  rw [arc_placeLowersAux_local hsub]

theorem arc_placeLowersAux_fieldAdtLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {n idx : Nat} {sty ty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr} {fuel : Nat}
    (hspec : isSpecialSingleFieldTy krate sty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Local n, ty := sty } (.Field none idx), ty := ty } mp (fuel + 2) = true) :
    mp = .Field (.Local n) idx :=
  arc_placeLowersAux_fieldLocal hspec hpl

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
  obtain ⟨hTy64, _, hC64⟩ := checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn 64
  have hTy : checkTyLowers krate ptrSize b₁ = checkTyLowers krate ptrSize b₂ := by funext ty pty; exact hTy64 ty pty
  have hC : checkConstLowers krate ptrSize b₁ = checkConstLowers krate ptrSize b₂ := by funext c pc; exact hC64 c pc
  have hTyL : checkTyListLowersAux krate ptrSize b₁ = checkTyListLowersAux krate ptrSize b₂ := by
    funext tys ptys f; unfold checkTyListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).1]
  have hCL : checkConstListLowersAux krate ptrSize b₁ = checkConstListLowersAux krate ptrSize b₂ := by
    funext cs pcs f; unfold checkConstListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.2]
  have hCoerce : checkCoerceMetadataPtr krate ptrSize b₁ = checkCoerceMetadataPtr krate ptrSize b₂ := by
    funext ty inner expected; unfold checkCoerceMetadataPtr; simp only [hpoly, hTy]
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

private theorem checkLowersPreds_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers) :
    TyLowers krate ptrSize b₁ = TyLowers krate ptrSize b₂ ∧
    PlaceLowers krate ptrSize b₁ = PlaceLowers krate ptrSize b₂ ∧
    OperandLowers krate ptrSize b₁ = OperandLowers krate ptrSize b₂ ∧
    RvalueLowers krate ptrSize b₁ = RvalueLowers krate ptrSize b₂ ∧
    FnPtrLowers krate ptrSize b₁ = FnPtrLowers krate ptrSize b₂ ∧
    CallArgsLowers krate ptrSize b₁ = CallArgsLowers krate ptrSize b₂ := by
  obtain ⟨hTy64, hTr64, hC64⟩ := checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn 64
  obtain ⟨hP64, hO64, _⟩ := checkPlaceOpLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hglob hdyn 64
  have hTyB : checkTyLowers krate ptrSize b₁ = checkTyLowers krate ptrSize b₂ := by funext t p; exact hTy64 t p
  have hTrB : checkTraitRefLowers krate ptrSize b₁ = checkTraitRefLowers krate ptrSize b₂ := by funext t p; exact hTr64 t p
  have hCB : checkConstLowers krate ptrSize b₁ = checkConstLowers krate ptrSize b₂ := by funext c p; exact hC64 c p
  have hPB : checkPlaceLowers krate ptrSize b₁ = checkPlaceLowers krate ptrSize b₂ := by funext p mp; exact hP64 p mp
  have hOB : checkOperandLowers krate ptrSize b₁ = checkOperandLowers krate ptrSize b₂ := by funext o e; exact hO64 o e
  have hOL : ∀ ops es, checkOperandListLowers krate ptrSize b₁ ops es = checkOperandListLowers krate ptrSize b₂ ops es := by
    intro ops; induction ops with
    | nil => intro es; cases es <;> rfl
    | cons o os ih => intro es; cases es with | nil => rfl | cons e es' => simp only [checkOperandListLowers, hOB, ih es']
  have hTyL : checkTyListLowersAux krate ptrSize b₁ = checkTyListLowersAux krate ptrSize b₂ := by
    funext tys ptys f; unfold checkTyListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).1]
  have hTrL : checkTraitRefListLowersAux krate ptrSize b₁ = checkTraitRefListLowersAux krate ptrSize b₂ := by
    funext trs ptrs f; unfold checkTraitRefListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.1]
  have hCL : checkConstListLowersAux krate ptrSize b₁ = checkConstListLowersAux krate ptrSize b₂ := by
    funext cs pcs f; unfold checkConstListLowersAux
    simp only [(checkTyTraitConstLowersAux_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hdyn f).2.2]
  have hFPB : checkFnPtrLowers krate ptrSize b₁ = checkFnPtrLowers krate ptrSize b₂ := by
    funext fp cal; unfold checkFnPtrLowers; simp only [hTyB, hTrB, hTyL, hTrL, hCL]
  have hUL : checkUnsizeLeafLowers krate ptrSize b₁ = checkUnsizeLeafLowers krate ptrSize b₂ := by
    funext md st dt op e; unfold checkUnsizeLeafLowers
    simp only [hpoly, hTyB, hTrB, hCB, hOB, hTyL, hTrL, hCL, isUsizePolyTy, isVTablePtrPolyTy]
  have hCast : checkCastLowers krate ptrSize b₁ = checkCastLowers krate ptrSize b₂ := by
    funext ck op dt e; unfold checkCastLowers
    simp only [hpoly, hTyB, hOB, hFPB, hUL, isU32PolyTy, isU8PolyTy, isCharPolyTy]
  have hCoerce : checkCoerceMetadataPtr krate ptrSize b₁ = checkCoerceMetadataPtr krate ptrSize b₂ := by
    funext ty inner expected; unfold checkCoerceMetadataPtr; simp only [hpoly, hTyB]
  have hRvB : checkRvalueLowers krate ptrSize b₁ = checkRvalueLowers krate ptrSize b₂ := by
    funext rv dt e; unfold checkRvalueLowers
    simp only [hpoly, hTyB, hCB, hPB, hOB, hOL, hCast, hCoerce,
      isVTablePtrPolyTy, isU32PolyTy, isBoolPolyTy, isUsizePolyTy]
  have hCAB : checkCallArgsLowers krate ptrSize b₁ = checkCallArgsLowers krate ptrSize b₂ := by
    funext args pargs
    induction args generalizing pargs with
    | nil => cases pargs <;> rfl
    | cons a tl ih =>
      cases pargs with
      | nil => rfl
      | cons p ps => simp only [checkCallArgsLowers, checkCallArgLowers, hPB, hOB, ih ps]
  exact ⟨by funext x y; simp only [TyLowers, hTyB],
    by funext x y; simp only [PlaceLowers, hPB],
    by funext x y; simp only [OperandLowers, hOB],
    by funext x y z; simp only [RvalueLowers, hRvB],
    by funext x y; simp only [FnPtrLowers, hFPB],
    by funext x y; simp only [CallArgsLowers, hCAB]⟩

theorem astFunLowered_congr {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b₁ b₂ : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction}
    (hpoly : b₁.polyTypes = b₂.polyTypes)
    (htr : b₁.traitRefs = b₂.traitRefs)
    (hglob : b₁.globals = b₂.globals)
    (hdyn : b₁.dynExtraMarkers = b₂.dynExtraMarkers)
    (h : AstFunLowered krate ptrSize b₁ fd pf) :
    AstFunLowered krate ptrSize b₂ fd pf := by
  obtain ⟨hTy, hP, hO, hRv, hFP, hCA⟩ := checkLowersPreds_congr (krate := krate) (ptrSize := ptrSize) hpoly htr hglob hdyn
  have hBA : ∀ {locs ulocs ops tmps ss},
      AstBoxAdtOpsLower krate ptrSize b₁ locs ulocs ops tmps ss →
      AstBoxAdtOpsLower krate ptrSize b₂ locs ulocs ops tmps ss := by
    intro locs ulocs ops tmps ss hba
    induction hba with
    | nil => exact .nil
    | cons op ops tmp tmps ptyId mOp restSs h1 h2 h3 h4 _ ih =>
      rw [hTy] at h3; rw [hO] at h4
      exact .cons op ops tmp tmps ptyId mOp restSs h1 h2 h3 h4 ih
  have hSS : ∀ {scrut mScrut},
      SwitchScrutLowers krate ptrSize b₁ scrut mScrut →
      SwitchScrutLowers krate ptrSize b₂ scrut mScrut := by
    intro scrut mScrut hss
    cases hss with
    | enumDiscriminant p isMove mPlace ptOpt h1 h2 h3 =>
      rw [hP] at h2
      exact .enumDiscriminant p isMove mPlace ptOpt h1 h2 (fun id hid => hTy ▸ h3 id hid)
    | boolTransmute => simp only [hO, hpoly] at *; apply SwitchScrutLowers.boolTransmute <;> assumption
    | charTransmute => simp only [hO, hpoly] at *; apply SwitchScrutLowers.charTransmute <;> assumption
    | direct => simp only [hO] at *; apply SwitchScrutLowers.direct <;> assumption
  rcases h with ⟨sb, blk0, hbody, hid, hstart, hret, hsop, hci, hprom, hsaf, hnt, hnc, hntr,
    hvar, habi, hiw, hargs, hbiv, hbiv2, hliv, hliv2, hliv3, hinlen, hnd, hlocL, hld0, hsigI,
    hblk0, hk0, htake0, hstmts⟩
  let ulocs := sb.locals.map (·.index)
  refine ⟨⟨sb, blk0, hbody, hid, hstart, hret, hsop, hci, hprom, hsaf, hnt, hnc, hntr,
    hvar, habi, hiw, hargs, hbiv, hbiv2, hliv, hliv2, hliv3, hinlen, hnd,
    fun ld hmem => ?_, hld0, hsigI, hblk0, hk0, htake0, ?_⟩⟩
  · obtain ⟨pty, hlk, htl⟩ := hlocL ld hmem
    rw [hTy] at htl; exact ⟨pty, hlk, htl⟩
  · refine @AstStmtsLower.rec krate ptrSize b₁ pf sb.argCount ulocs
      (fun ae ic cr ek db cb si ex ss _ =>
        AstStmtsLower krate ptrSize b₂ pf sb.argCount ulocs ae ic cr ek db cb si ex ss)
      (fun ck db ex rd uw blk _ =>
        AstUnwindLower krate ptrSize b₂ pf sb.argCount ulocs ck db ex rd uw blk)
      (fun ic cr ek db ex brs idx tb _ =>
        AstSwitchBranchLower krate ptrSize b₂ pf sb.argCount ulocs ic cr ek db ex brs idx tb)
      (fun ic cr ek db ex brs cs mcs _ =>
        AstSwitchCasesLower krate ptrSize b₂ pf sb.argCount ulocs ic cr ek db ex brs cs mcs)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
      _ _ _ _ _ _ _ _ _ hstmts
    · intros; apply AstStmtsLower.nilEmpty; assumption
    · intros; apply AstStmtsLower.nilGoto <;> assumption
    · intros; apply AstStmtsLower.nilReturn <;> assumption
    · intros; apply AstStmtsLower.nilRetGoto <;> assumption
    · intros; apply AstStmtsLower.nilResumeUnwind <;> assumption
    · intros; apply AstStmtsLower.nilAbort <;> assumption
    · intros; apply AstStmtsLower.nop; assumption
    · intros; apply AstStmtsLower.storageLiveSkip <;> assumption
    · intros; apply AstStmtsLower.storageLiveEmit <;> assumption
    · intros; apply AstStmtsLower.storageDeadSkip <;> assumption
    · intros; apply AstStmtsLower.storageDeadEmit <;> assumption
    · intros; simp only [hP] at *; apply AstStmtsLower.placeMention <;> assumption
    · intros; simp only [hP] at *; apply AstStmtsLower.setDiscriminant <;> assumption
    · intros; simp only [hP, hRv] at *; apply AstStmtsLower.assignSimple <;> assumption
    · intros; simp only [hP, hTy, hO] at *; apply AstStmtsLower.assignBoxDerefTransmute <;> assumption
    · intros; simp only [hP, hTy] at *; apply AstStmtsLower.assignBoxAdt <;> first | assumption | (apply hBA; assumption)
    · intros; apply AstStmtsLower.returnStmt <;> assumption
    · intros; apply AstStmtsLower.breakStmt <;> assumption
    · intros; apply AstStmtsLower.continueStmt <;> assumption
    · intros; apply AstStmtsLower.unreachableStmt <;> assumption
    · intros; apply AstStmtsLower.unwindResumeStmt <;> assumption
    · intros; apply AstStmtsLower.unwindTerminateStmt <;> assumption
    · intros; apply AstStmtsLower.panicStmt <;> assumption
    · intros; simp only [hO, hpoly] at *; apply AstStmtsLower.assertStmt <;> assumption
    · intros; apply AstStmtsLower.loopStmtCont <;> assumption
    · intros; apply AstStmtsLower.loopStmtDiv <;> assumption
    · intros; apply AstStmtsLower.switchStmtJoin <;> first | assumption | (apply hSS; assumption)
    · intros; apply AstStmtsLower.switchStmtDiv <;> first | assumption | (apply hSS; assumption)
    · intros; simp only [hP] at *; apply AstStmtsLower.dropConditional <;> assumption
    · intros; simp only [hP, hTy, hFP, hCA, hO] at *; apply AstStmtsLower.callStmt <;> assumption
    · intros; simp only [hP, hTy, hFP] at *; apply AstStmtsLower.dropPrecise <;> assumption
    · intros; apply AstUnwindLower.empty; assumption
    · intros; apply AstUnwindLower.direct <;> assumption
    · intros; apply AstUnwindLower.wrapped <;> assumption
    · intros; apply AstSwitchBranchLower.mk <;> assumption
    · intros; apply AstSwitchCasesLower.nil
    · intros; apply AstSwitchCasesLower.cons <;> assumption

theorem astFunLowered_withOracle (o : LayoutOracle)
    {krate : MiniRust.LLBC.Crate} {ptrSize : Nat}
    {b : PolyBundle} {fd : MiniRust.LLBC.FunDecl} {pf : PolyFunction}
    (h : AstFunLowered krate ptrSize b fd pf) :
    AstFunLowered krate ptrSize { b with oracle := o } fd pf :=
  astFunLowered_congr (b₁ := b) (b₂ := { b with oracle := o }) rfl rfl rfl rfl h

/-- Reusable `noSafePtrs` local-destination retag continuation for `last_assign_uninit` / `last_assign_live`. -/
theorem arc_retag_local_noSafePtrs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {curStmts rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (st : AstState X86_64 ctx ci curStmts) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (dst : Nat) (id_d : AllocId) (ba_d : Address)
    (ty_dst : MiniRust.Ty) (sz : Size) (al : Align) (v : MrValue)
    (hfty : fr.func.locals.get ⟨mkName dst⟩ = some ty_dst)
    (hloc : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hno : ty_dst.hasNoSafePtrs = true) :
    alloc_info (T := X86_64) id_d .Stack ba_d sz al -∗
    val_valid X86_64 pc.env v ty_dst -∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) v ty_dst -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    ∃ D, ⌜D ⊢ WPi embedLangStep ci.tid (ExceptT.run (pc.env.checkValueDerefLang v ty_dst))
        @> langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ _x, D }}⌝ ∗ D ∗
      (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (DFrac.own 1) v ty_dst -∗ D -∗
        ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.Local dst) mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
              (fun p' ty' => iprop(⌜p' = stackPlace id_d ba_d ∧ ty' = ty_dst⌝ ∗
                live_place_pts X86_64 pc.env p' (DFrac.own 1) v ty' ∗ D ∗
                (live_place_pts X86_64 pc.env p' (DFrac.own 1) v ty' -∗ D -∗
                  ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
          ∀ lid lty, ⌜PolyPlaceExpr.Local dst = .Local lid ∧ ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
  iintro #Hinfo #Hv Hcont
  iexists iprop(val_valid X86_64 pc.env v ty_dst)
  isplitr
  · ipureintro
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
      pc.env v ty_dst hno $$ Hv'
    iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv'
  isplitr; · iexact Hv
  iintro Hp _
  isplit
  · iintro %thV %mmDV %⟨hsrV, hpiV⟩
    rw [arc_placeInst_local hpiV]
    obtain ⟨frV, hthV, hfnV, hlocV⟩ := arc_sameRuntime_frame hsrV hst
    ihave #HlpV := arc_localPlace_of_allocInfo frV dst id_d ba_d ty_dst sz al
      (by rw [hfnV]; exact hfty) (by rw [hlocV]; exact hloc) $$ Hinfo
    ihave HplV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d
      ty_dst sz al (by rw [hthV]; exact Thread.curFrame_append_singleton ..) $$ HlpV
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp Hcont] HplV
    iintro %pv %tv ⟨%hpv, %htv⟩; subst hpv htv
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    isplitl [Hp]; · (dsimp only [stackPlace]; iexact Hp)
    isplitr; · iexact Hv
    iintro Hp _
    irevert Hp; dsimp only [stackPlace]; iintro Hp
    iapply Hcont $$ Hp
  · iintro %_ %_ %_
    iapply Hcont $$ Hp

/-- Reusable `noSafePtrs` raw-pointer-deref (`*src`) retag continuation for `last_assign_live`. -/
theorem arc_retag_derefRaw_noSafePtrs {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {curStmts rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (st : AstState X86_64 ctx ci curStmts) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (src : Nat) (id_s : AllocId) (ba_s : Address) (pt_t : PolyTyId)
    (pl : MrPlace) (ty_dst : MiniRust.Ty) (sz_t : Size) (al_t : Align) (v : MrValue)
    (hr_t : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt_t = .ok ty_dst)
    (hfty_s : fr.func.locals.get ⟨mkName src⟩ = some arcRawPtrTy)
    (hloc_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (hlay_t : ty_dst.layout? X86_64 = some (.Sized sz_t al_t))
    (hno_t : ty_dst.hasNoSafePtrs = true)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hal_t : al_t.isAligned pl.ptr.thin_pointer.addr = true) :
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    val_valid X86_64 pc.env v ty_dst -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
    (live_place_pts X86_64 pc.env pl (.own 1) v ty_dst -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    ∃ D, ⌜D ⊢ WPi embedLangStep ci.tid (ExceptT.run (pc.env.checkValueDerefLang v ty_dst))
        @> langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ _x, D }}⌝ ∗ D ∗
      (live_place_pts X86_64 pc.env pl (DFrac.own 1) v ty_dst -∗ D -∗
        ((∀ thV mmDestV, ⌜Thread.SameRuntime st.th thV ∧
              PlaceInst X86_64 pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.Deref (.Load (.Local src)) pt_t) mmDestV⌝ -∗
            LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
              (fun p' ty' => iprop(⌜p' = pl ∧ ty' = ty_dst⌝ ∗
                live_place_pts X86_64 pc.env p' (DFrac.own 1) v ty' ∗ D ∗
                (live_place_pts X86_64 pc.env p' (DFrac.own 1) v ty' -∗ D -∗
                  ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
          ∀ lid lty, ⌜PolyPlaceExpr.Deref (.Load (.Local src)) pt_t = .Local lid ∧
              ctx.mfn.locals.get { raw := mkName lid } = some lty ∧
              (!tyHasSafePtr lty) = true⌝ -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
  iintro #Hinfo_s #Hv Hp_s Hcont
  iexists iprop(val_valid X86_64 pc.env v ty_dst)
  isplitr
  · ipureintro
    iintro #Hv'
    ihave Hdf := iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) NoErrPost ci.tid (Ms := ⊤)
      pc.env v ty_dst hno_t $$ Hv'
    iapply wpi_wand $$ Hdf; iintro %_ _; iexact Hv'
  isplitr; · iexact Hv
  iintro Hpts _
  isplit
  · iintro %thV %mmDV %⟨hsrV, hpiV⟩
    have hmmDV : mmDV = .Deref (.Load (.Local ⟨mkName src⟩)) ty_dst := by
      cases hpiV with
      | deref _ _ mOp mTy hviO hrT =>
        rw [hr_t] at hrT; injection hrT with hmTy; subst hmTy
        rw [arc_valueInst_loadLocal hviO]
    subst hmmDV
    obtain ⟨frV, hthV, hfnV, hlocV⟩ := arc_sameRuntime_frame hsrV hst
    ihave #Hlp_sV := arc_localPlace_of_allocInfo frV src id_s ba_s arcRawPtrTy arcSz8 arcAl8
      (by rw [hfnV]; exact hfty_s) (by rw [hlocV]; exact hloc_s) $$ Hinfo_s
    have HplV : iprop(localPlace X86_64 frV src id_s ba_s arcRawPtrTy arcSz8 arcAl8 ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRawPtrTy) ⊢@{IProp GF}
        LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV
          (.Deref (.Load (.Local ⟨mkName src⟩)) ty_dst)
          (fun pd tyd => iprop(⌜pd = pl ∧ tyd = ty_dst⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRawPtrTy)) := by
      refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV _ ty_dst _ _ ?_
      iintro ⟨#Hlp_sV', Hp_s⟩
      ihave Hld := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        thV frV src id_s ba_s arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr)
        (by rw [hthV]; exact Thread.curFrame_append_singleton ..) (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp_sV' Hp_s
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld
      iintro %vs %ts ⟨⟨%hvs, %hts⟩, Hp_s⟩; subst hvs hts
      iexists pl.ptr, (.Raw .None), (.Sized sz_t al_t), al_t
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 ty_dst (.Sized sz_t al_t) hlay_t,
          by rw [hpl_meta]; rfl⟩
      have hpl_eq' : ({ ptr := pl.ptr, aligned := al_t.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
        rcases pl with ⟨ptr, alg⟩; dsimp only at hpl_al hal_t ⊢; rw [hal_t, hpl_al]
      rw [hpl_eq']
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iexact Hp_s
    ihave Hpv := HplV $$ [Hp_s]; · iframe Hlp_sV Hp_s
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpts Hcont] Hpv
    iintro %pv %tv ⟨⟨%hpv, %htv⟩, Hp_s⟩; subst hpv htv
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hv
    iintro Hpts _
    iapply Hcont $$ Hpts Hp_s
  · iintro %_ %_ %⟨hbad, _⟩
    cases hbad

/-- 1-step constructor head pre-filter for `checkTraitRefLowers`, skipping ~99.8% of `bundle.traitRefs`
    in C++ `Kernel.whnf` before calling `checkTraitRefLowers`. -/
def traitRefHeadFilter (tr : MiniRust.LLBC.TraitRef) (d : PolyTraitRefDef) : Bool :=
  let tid := tr.traitDeclId
  match tr.kind, d with
  | .TraitImpl iref, .TraitImpl pid ptid _ _ _ => iref.id == pid && tid == ptid
  | .TraitImpl _, _ => false
  | .Clause v, .Clause d0 i0 ptid => v.depth == d0 && v.id == i0 && tid == ptid
  | .Clause _, _ => false
  | .ParentClause _ cid, .ParentClause _ pcid ptid _ _ => cid == pcid && tid == ptid
  | .ParentClause _ _, _ => false
  | .SelfId, .SelfId ptid => tid == ptid
  | .SelfId, _ => false
  | .BuiltinOrAuto .., .BuiltinOrAuto ptid .. => tid == ptid
  | .BuiltinOrAuto .., _ => false
  | _, _ => true

theorem traitRefHeadFilter_of_traitRefLowers {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {d : PolyTraitRefDef}
    (hlow : checkTraitRefLowers krate 8 bundle tr trId = true)
    (hget : bundle.traitRefs[trId]? = some d) :
    traitRefHeadFilter tr d = true := by
  dsimp only [checkTraitRefLowers] at hlow
  rw [checkTraitRefLowersAux.eq_def] at hlow
  dsimp only at hlow
  rw [hget] at hlow
  cases trk : tr.kind <;> rw [trk] at hlow
  · cases d <;> simp [traitRefHeadFilter, trk] at hlow ⊢; exact ⟨hlow.1.1.1.1, hlow.1.1.1.2⟩
  · cases d <;> simp [traitRefHeadFilter, trk] at hlow ⊢; exact hlow
  · cases d <;> simp [traitRefHeadFilter, trk] at hlow ⊢; exact ⟨hlow.1.1.1.1, hlow.1.1.1.2⟩
  · simp [traitRefHeadFilter, trk]
  · cases d <;> simp [traitRefHeadFilter, trk] at hlow ⊢; exact hlow
  · cases d <;> simp [traitRefHeadFilter, trk] at hlow ⊢; exact hlow.1.1.1.1.1
  · simp [traitRefHeadFilter, trk]
  · simp [traitRefHeadFilter, trk]

def filterIdxFast {α : Type} (headOk : α → Bool) (fullOk : Nat → Bool) :
    Nat → List α → List Nat
  | _, [] => []
  | idx, d :: rest =>
    if headOk d then
      if fullOk idx then idx :: filterIdxFast headOk fullOk (idx + 1) rest
      else filterIdxFast headOk fullOk (idx + 1) rest
    else filterIdxFast headOk fullOk (idx + 1) rest

private theorem filterIdxFast_eq_range_filter_aux {α : Type} (headOk : α → Bool) (fullOk : Nat → Bool)
    (xs : List α) (base : Nat)
    (himp : ∀ i d, xs[i]? = some d → fullOk (base + i) = true → headOk d = true) :
    filterIdxFast headOk fullOk base xs = ((List.range xs.length).map (base + ·)).filter fullOk := by
  induction xs generalizing base with
  | nil => rfl
  | cons d rest ih =>
    have hrec : filterIdxFast headOk fullOk (base + 1) rest =
        ((List.range rest.length).map ((base + 1) + ·)).filter fullOk :=
      ih (base + 1) (fun i d' hg hf => by
        rw [show (base + 1) + i = base + (i + 1) by omega] at hf
        exact himp (i + 1) d' (by simpa using hg) hf)
    have hmap : (List.range (rest.length + 1)).map (base + ·) =
        base :: (List.range rest.length).map ((base + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      congr 1
      exact List.map_inj_left.mpr (fun x _ => by dsimp only [Function.comp]; omega)
    simp only [List.length_cons, hmap, List.filter_cons, filterIdxFast, hrec]
    cases hf : fullOk base with
    | false => cases headOk d <;> rfl
    | true =>
      have hh : headOk d = true := himp 0 d rfl (by simpa using hf)
      rw [hh]; simp

private theorem filterIdxFast_eq_array_filter {α : Type} (headOk : α → Bool) (fullOk : Nat → Bool)
    (arr : Array α) (himp : ∀ i d, arr[i]? = some d → fullOk i = true → headOk d = true) :
    filterIdxFast headOk fullOk 0 arr.toList = (List.range arr.size).filter fullOk := by
  have h := filterIdxFast_eq_range_filter_aux headOk fullOk arr.toList 0 (fun i d hg hf => by
    rw [Array.getElem?_toList] at hg; rw [Nat.zero_add] at hf; exact himp i d hg hf)
  have hid : (List.range arr.toList.length).map (0 + ·) = List.range arr.size := by
    rw [Array.length_toList]; simp
  rw [hid] at h; exact h

/-- `O(N)` head-prefiltered version of `checkAllMatchingFnPtrsInstTo` (~500x faster in `arc_kernel_cbv`). -/
def checkAllMatchingFnPtrsInstToFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tbl : MonoTables) (env : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (expectedFnName : FnName) : Bool :=
  if !fp.generics.constGenerics.isEmpty then false
  else
    let tyList := bundle.polyTypes.toList
    let trList := bundle.traitRefs.toList
    let tyChoices := listProdChoices (fp.generics.types.map fun t =>
      filterIdxFast (polyTyHeadFilter t) (checkTyLowers krate 8 bundle t) 0 tyList)
    let trChoices := listProdChoices (fp.generics.traitRefs.map fun tr =>
      filterIdxFast (traitRefHeadFilter tr) (checkTraitRefLowers krate 8 bundle tr) 0 trList)
    let callees : List PolyCallee := match fp.kind with
      | .Fun fid => tyChoices.flatMap fun ts => trChoices.map fun trs =>
          .Fun { funId := fid, typeArgs := ts, constArgs := [], traitRefs := trs }
      | .Trait tr mid =>
        let trIds := filterIdxFast (traitRefHeadFilter tr) (checkTraitRefLowers krate 8 bundle tr) 0 trList
        let selfChoices : List (Option PolyTyId) := match tr.traitGenerics.types[0]? with
          | some st => (filterIdxFast (polyTyHeadFilter st) (checkTyLowers krate 8 bundle st) 0 tyList).map some
          | none => [none]
        trIds.flatMap fun trId => tyChoices.flatMap fun ts => trChoices.flatMap fun trs =>
          selfChoices.map fun s? => .Trait trId mid ts [] trs s?
      | .Builtin _ => []
    callees.all fun callee => match resolveCalleeFull? X86_64 bundle env callee with
      | .ok (.mono k) => tbl.fnOfKey k == some expectedFnName
      | _ => false

theorem checkAllMatchingFnPtrsInstToFast_eq (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tbl : MonoTables) (env : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (expectedFnName : FnName) :
    checkAllMatchingFnPtrsInstToFast krate bundle tbl env fp expectedFnName =
      checkAllMatchingFnPtrsInstTo krate bundle tbl env fp expectedFnName := by
  have hty : ∀ t, filterIdxFast (polyTyHeadFilter t) (checkTyLowers krate 8 bundle t) 0 bundle.polyTypes.toList =
      (List.range bundle.polyTypes.size).filter (checkTyLowers krate 8 bundle t) := fun t =>
    filterIdxFast_eq_array_filter _ _ _ (fun _ _ hg hf => polyTyHeadFilter_of_tyLowers hf hg)
  have htr : ∀ tr, filterIdxFast (traitRefHeadFilter tr) (checkTraitRefLowers krate 8 bundle tr) 0 bundle.traitRefs.toList =
      (List.range bundle.traitRefs.size).filter (checkTraitRefLowers krate 8 bundle tr) := fun tr =>
    filterIdxFast_eq_array_filter _ _ _ (fun _ _ hg hf => traitRefHeadFilter_of_traitRefLowers hf hg)
  unfold checkAllMatchingFnPtrsInstToFast checkAllMatchingFnPtrsInstTo
  simp only [hty, htr]; rfl

theorem calleeInst_of_fnPtrLowers_fast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr}
    {expectedFnName fnName : FnName} {callee : PolyCallee}
    (hchk : checkAllMatchingFnPtrsInstToFast krate bundle tbl env fp expectedFnName = true)
    (hfp : FnPtrLowers krate 8 bundle fp callee)
    (hci : CalleeInst X86_64 bundle prog tbl env callee (some fnName)) :
    fnName = expectedFnName :=
  calleeInst_of_fnPtrLowers_check ((checkAllMatchingFnPtrsInstToFast_eq ..).symm.trans hchk) hfp hci

end LoweringAndAstHelpers

/-! ## Section 2: Polymorphic `MyCell<T: Copy>::new(v: T) -> MyCell<T>` (`SemTyInterp` + `LAstWP`) -/

noncomputable section PolymorphicMyCellNew

private def findHeadCertExpr? (env : Lean.Environment) : Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.isAppOf ``LLBC.checkAstFunLowers_sound && e.getAppNumArgs ≥ 6 then some (e.getAppArgs[5]!)
    else if e.isConst then
      match env.find? e.constName! with
      | some (.defnInfo v) => findHeadCertExpr? env fuel v.value
      | some (.thmInfo v) => findHeadCertExpr? env fuel v.value
      | _ => none
    else none

elab "arc_prove_lowered_from " src:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let fullName ← Lean.resolveGlobalConstNoOverload src
  let env ← Lean.getEnv
  let some certExpr := findHeadCertExpr? env 4 (Lean.mkConst fullName)
    | throwError "arc_prove_lowered_from: could not extract AstFunCert from {fullName}"
  let certStx ← Lean.Elab.Term.exprToSyntax certExpr
  Lean.Elab.Tactic.evalTactic
    (← `(tactic| exact LLBC.checkAstFunLowers_sound (cert := $certStx) (by arc_kernel_cbv)))

theorem myCellNew_progLowered :
    AstFunLowered arcCrate 8 arcProgBundle myCellNewFd myCellNewPf := by
  arc_prove_lowered

/-- Lowering certificate for `MyCell<T: Copy>::new` (`FD[4]`), valid for `{ arcBundle with oracle := o }`
    and `{ arcProgBundle with oracle := o }` at EVERY `o : LayoutOracle`. -/
theorem myCellNew_lowered :
    AstFunLowered arcCrate 8 arcBundle myCellNewFd myCellNewPf := by
  arc_prove_lowered_from myCellNew_progLowered

theorem myCellNew_lowered_withOracle (o : LayoutOracle) :
    AstFunLowered arcCrate 8 { arcBundle with oracle := o } myCellNewFd myCellNewPf :=
  astFunLowered_withOracle o myCellNew_lowered

theorem myCellNew_progLowered_withOracle (o : LayoutOracle) :
    AstFunLowered arcCrate 8 { arcProgBundle with oracle := o } myCellNewFd myCellNewPf :=
  astFunLowered_withOracle o myCellNew_progLowered

arc_def_sb myCellNewSb myCellNewFd_body := myCellNewFd

theorem myCellNew_noDrop :
    ∀ bid pbb, (bid, pbb) ∈ myCellNewPf.blocks → isPolyDropTerm pbb.terminator = false := by
  intro bid pbb hm
  have hall : myCellNewPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := rfl
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp hall (bid, pbb) hm

/-- Polymorphic specification for `MyCell<T: Copy>::new(v: T) -> MyCell<T>` (`FD[4]`),
    quantified over any semantic type interpretation `I : SemTyInterp X86_64 GF pc`. -/
noncomputable def myCellNewPolySpec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (I : SemTyInterp X86_64 GF pc)
    (lv : LLBCVal) : LFnSpec GF where
  Pre := fun γt args => iprop(
    ∃ mv : MrValue,
      ⌜args = [(mv, I.resolvedTy.ty)]⌝ ∗
      I.concretizes lv mv ∗
      I.ownNoAddr γt lv)
  Post := fun γt rv => iprop(
    ∃ mv : MrValue,
      ⌜rv = .Tuple [.Tuple [mv]]⌝ ∗
      I.concretizes lv mv ∗
      I.ownNoAddr γt lv)

/-- Concrete `u64` specification for `MyCell<u64>::new(v: u64) -> MyCell<u64>` (`FD[4]`). -/
def myCellNewU64Spec {GF : BundledGFunctors} (v : UInt64) : LFnSpec GF where
  Pre := fun _ args =>
    iprop(⌜args = [(.Int (Int.ofNat v.toNat), arcU64Ty)]⌝)
  Post := fun _ rv =>
    iprop(⌜rv = .Tuple [.Tuple [.Int (Int.ofNat v.toNat)]]⌝)

end PolymorphicMyCellNew

/-! ## Section 3: Concrete `MyCell<u64>::{get, set}` & `cell_alias_test` Specifications -/

section MyCellAndAliasSpecs

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] [CellLibGS GF]

/-- Value wrapper `.Tuple [.Tuple [.Int n]]` for `MyCell<u64>` (`MyCell { inner: UnsafeCell { value: n } }`). -/
@[reducible] def arcMyCellU64Val (x : UInt64) : MrValue :=
  .Tuple [.Tuple [.Int (Int.ofNat x.toNat)]]

/-- Specification for `MyCell<u64>::get(&self) -> u64` (`FD[5]`) over `CellAndArc.cellShr` + `cellVal`. -/
noncomputable def myCellGetU64Spec (pc : ProgCtx X86_64)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, arcRefShrMyCellU64Ty)] ∧
      ↑N ⊆ F ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ arcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat v.toNat)⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)

/-- Specification for `MyCell<u64>::set(&self, v: u64)` (`FD[6]`) over `CellAndArc.cellShr` + `cellVal`. -/
noncomputable def myCellSetU64Spec (pc : ProgCtx X86_64)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v_old v_new : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, arcRefShrMyCellU64Ty), (.Int (Int.ofNat v_new.toNat), arcU64Ty)] ∧
      ↑N ⊆ F ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ arcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v_old) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = unitValue⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v_new) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)

/-- Aliased specification for `cell_alias_test(&c, &c) -> u64` (`FD[0]`):
    splits `cellShr ... q` across two aliased `&MyCell<u64>` references (`x = y = &c`),
    executes `x.set(10); y.set(20); x.get()`, and returns `20`! -/
noncomputable def cellAliasTestSameSpec (pc : ProgCtx X86_64)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v₀ : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, arcRefShrMyCellU64Ty), (.Ptr pl.ptr, arcRefShrMyCellU64Ty)] ∧
      ↑N ⊆ F ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ arcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v₀) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)
  Post := fun _ rv => iprop(
    ⌜rv = .Int 20⌝ ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val 20) ∗
    na_own (GF := GF) pool F ∗
    live_place_inbounds X86_64 pl arcSz8)

/-- Disjoint specification for `cell_alias_test(&ca, &cb) -> u64` (`FD[0]`):
    owns two independent `cellShr` handles `(Na, γa)` and `(Nb, γb)`,
    executes `x.set(10); y.set(20); x.get()`, and returns `10` (with `ca = 10`, `cb = 20`)! -/
noncomputable def cellAliasTestDiffSpec (pc : ProgCtx X86_64)
    (pool : NaInvPoolName) (F : CoPset) (Na Nb : Namespace)
    (pla plb : MrPlace) (γa γb : CellName) (qa qb : Qp)
    (va₀ vb₀ : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pla.ptr, arcRefShrMyCellU64Ty), (.Ptr plb.ptr, arcRefShrMyCellU64Ty)] ∧
      ↑Na ⊆ F ∧ ↑Nb ⊆ F ∧
      pla.aligned = true ∧ pla.ptr.metadata = none ∧
      0 < pla.ptr.thin_pointer.addr ∧ arcAl8.isAligned pla.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pla.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
      plb.aligned = true ∧ plb.ptr.metadata = none ∧
      0 < plb.ptr.thin_pointer.addr ∧ arcAl8.isAligned plb.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (plb.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    cellShr X86_64 pool Na pc.env pla arcMyCellU64Ty γa qa ∗
    cellVal γa.val (arcMyCellU64Val va₀) ∗
    live_place_inbounds X86_64 pla arcSz8 ∗
    cellShr X86_64 pool Nb pc.env plb arcMyCellU64Ty γb qb ∗
    cellVal γb.val (arcMyCellU64Val vb₀) ∗
    live_place_inbounds X86_64 plb arcSz8 ∗
    na_own (GF := GF) pool F)
  Post := fun _ rv => iprop(
    ⌜rv = .Int 10⌝ ∗
    cellShr X86_64 pool Na pc.env pla arcMyCellU64Ty γa qa ∗
    cellVal γa.val (arcMyCellU64Val 10) ∗
    live_place_inbounds X86_64 pla arcSz8 ∗
    cellShr X86_64 pool Nb pc.env plb arcMyCellU64Ty γb qb ∗
    cellVal γb.val (arcMyCellU64Val 20) ∗
    live_place_inbounds X86_64 plb arcSz8 ∗
    na_own (GF := GF) pool F)

/-- Top-level `main()` specification (`FD[2]`): computes `20 + 10 + 84 = 114` and prints `"114\n"`. -/
noncomputable def mainSpec [ArcLibGS GF] (env : GlobalEnv (BasicMem X86_64)) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = []⌝ ∗
    arcStaticCacheInv env ∗
    output_is env.stdout "" ∗
    output_is env.stderr "")
  Post := fun _ rv => iprop(
    ⌜rv = unitValue⌝ ∗
    output_is env.stdout "114\n" ∗
    output_is env.stderr "")

end MyCellAndAliasSpecs

/-! ## Section 4: Polymorphic `MyCell<T: Copy>::new` Proof (`SemTyInterp` + `LAstWP`) & `u64` / `bool` Instantiations -/

section PolymorphicMyCellNewProof

def arcSbLocalTy (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.locals[idx]? with
  | some ld => ld.ty
  | none => .Never

def arcSbCallFp (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.FnPtr :=
  match sb.body.statements[idx]? with
  | some (.Call { func := .Regular fp, .. } _ _) => fp
  | _ => { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [] } }

set_option Elab.async false in
/-- Genuinely polymorphic structured LLBC AST proof (`LAstWP`) of
    `MyCell<T: Copy>::new(v: T) -> MyCell<T>` (`FD[4]`), parameterized over arbitrary
    `(o : LayoutOracle)` (`pc.bundle = { arcBundle with oracle := o }`), arbitrary
    `I : SemTyInterp X86_64 GF pc` satisfying `IsCopyInterp I`, arbitrary `tbl : MonoTables`,
    and arbitrary `mfn ucNewMfn : Function`. -/
theorem myCellNew_poly_lfn_wp {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (o : LayoutOracle) (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (hbundle : pc.bundle = { arcProgBundle with oracle := o } ∨ pc.bundle = { arcBundle with oracle := o })
    (κ : InstCtx X86_64 GF pc sem) {I : SemTyInterp X86_64 GF pc}
    (hCopy : IsCopyInterp I)
    (sz : Size) (al_t al_u al_m : Align)
    (ucTy mcTy : MiniRust.Ty) (ucHead mcHead : TupleHeadLayout)
    (hlay_t : I.resolvedTy.ty.layout? X86_64 = some (.Sized sz al_t))
    (hno_t : I.resolvedTy.ty.hasNoSafePtrs = true)
    (huc : ucTy = .Tuple [(Size.ZERO, I.resolvedTy.ty)] ucHead none)
    (hmc : mcTy = .Tuple [(Size.ZERO, ucTy)] mcHead none)
    (hlay_u : ucTy.layout? X86_64 = some (.Sized sz al_u))
    (hlay_m : mcTy.layout? X86_64 = some (.Sized sz al_m))
    {tbl : MonoTables} {mfn ucNewMfn : Function} {ucNewName : FnName}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl myCellNewPf κ.monoEnv mfn)
    (hl0 : mfn.locals.get ⟨mkName 0⟩ = some mcTy)
    (hl1 : mfn.locals.get ⟨mkName 1⟩ = some I.resolvedTy.ty)
    (hl2 : mfn.locals.get ⟨mkName 2⟩ = some ucTy)
    (hl3 : mfn.locals.get ⟨mkName 3⟩ = some I.resolvedTy.ty)
    (hwf_m : mcTy.Wf X86_64 pc.env.prog) (hwf_u : ucTy.Wf X86_64 pc.env.prog)
    (hcompat_t : checkAbiCompatibility I.resolvedTy.ty I.resolvedTy.ty = .ret true)
    (hcompat_u : checkAbiCompatibility ucTy ucTy = .ret true)
    (hres_mc : ∀ pt, TyLowers arcCrate 8 pc.bundle (arcSbLocalTy myCellNewSb 0) pt →
      resolvePolyTy? X86_64 pc.bundle κ.monoEnv pt = .ok mcTy)
    (huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellNewSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv callee (some fnName) →
      fnName = ucNewName)
    (huc_get : pc.env.prog.functions.get ucNewName = some ucNewMfn)
    (huc_dom : ∃ fnPtr, FnPtrDomValid pc.env ucNewName fnPtr)
    (huc_wf : ucNewMfn.Wf X86_64 pc.env.prog)
    (huc_vsz : ucNewMfn.localsValidSize X86_64 = true)
    (huc_cc : ucNewMfn.calling_convention = .Rust)
    (huc_ret : ucNewMfn.locals.get ucNewMfn.ret = some ucTy)
    (huc_args : ∃ a0, ucNewMfn.args = [a0] ∧ ucNewMfn.locals.get a0 = some I.resolvedTy.ty)
    (TermPost : TerminationInfo → IProp GF)
    (huc_spec : ∀ mv, ⊢@{IProp GF} live_fn_spec pc.env TermPost ucNewMfn
      (fun args => iprop(⌜args = [(mv, I.resolvedTy.ty)]⌝))
      (fun rv => iprop(⌜rv = .Tuple [mv]⌝)))
    (lv : LLBCVal) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (myCellNewPolySpec pc I lv) := by
  have hlower_pc : AstFunLowered arcCrate 8 pc.bundle myCellNewFd myCellNewPf := by
    rcases hbundle with hbdl | hbdl <;> rw [hbdl]
    · exact myCellNew_progLowered_withOracle o
    · exact myCellNew_lowered_withOracle o
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl arcCrate 8 myCellNewFd myCellNewSb myCellNewPf mfn
      arc_widePtrWf myCellNewFd_body hlower_pc hstd myCellNew_noDrop
  have hwf_t : I.resolvedTy.ty.Wf X86_64 pc.env.prog := I.tyWf.1
  have hno_u : ucTy.hasNoSafePtrs = true := by
    rw [huc]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, hno_t]
  have hno_m : mcTy.hasNoSafePtrs = true := by
    rw [hmc]; simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, hno_u]
  have hmfn_ret : mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
  have hmfn_args : mfn.args = [⟨mkName 1⟩] := hstd.args_eq
  apply (lfn_wp_of_AstFun_1arg_noSafePtrs_emp ctx rfl hmfn_args TermPost (myCellNewPolySpec pc I lv)
    (fun loc aty hmem hget => by
      change loc ∈ mfn.args at hmem
      rw [hmfn_args, List.mem_singleton] at hmem; subst hmem
      change mfn.locals.get ⟨mkName 1⟩ = some aty at hget
      rw [hl1] at hget; injection hget with haty; subst haty
      exact ⟨hwf_t, hno_t⟩)
    (fun γt args => by
      dsimp only [myCellNewPolySpec]
      iintro ⟨%mv, %ha, Hc, Ho⟩
      isplitl [Hc Ho]
      · iexists mv
        isplitr; · (ipureintro; exact ha)
        iframe Hc Ho
      ipureintro
      intro loc cval cty hmem
      change (loc, cval, cty) ∈ List.zip mfn.args args at hmem
      rw [hmfn_args, ha] at hmem
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact hl1))
  intro ci ret_ptr arg_ptr₁ v₁ ty₁ fr0 st0
  dsimp only [myCellNewPolySpec]
  iintro %hst ⟨%mv, %hpre, #Hconc, Hown⟩ Hret Ha₁ Htok
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at hpre
  rcases hpre with ⟨hv1_eq, rfl⟩
  irevert Ha₁; rw [hv1_eq]; iintro Ha₁
  -- Duplicate `I.ownNoAddr ci.γt lv` via `IsCopyInterp I` (`T: Copy`)!
  icases hCopy ci.γt lv $$ Hown with ⟨Hown_keep, Hown_copy⟩
  ihave #Hv_t := I.concretizes_valid lv mv $$ Hconc
  have hret_ty_eq : ci.callee_ret_ty = mcTy := by
    have h := ci.hret_ty
    change mfn.locals.get mfn.ret = some ci.callee_ret_ty at h
    rw [hmfn_ret, hl0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0_r, %al0_r, %⟨hloc0, hprov0, _, _, hlay0_r, _⟩, Htok0, Hun0⟩
  rw [hlay_m] at hlay0_r
  obtain ⟨hsz0_eq, hal0_eq⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay0_r.symm)
  subst sz0_r al0_r
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 sz al_m $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1_r, %al1_r, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1_r, _⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = I.resolvedTy.ty := by
    rw [hst.2.1] at hfty1; change mfn.locals.get ⟨mkName 1⟩ = some cty1 at hfty1
    rw [hl1] at hfty1; exact (Option.some.inj hfty1).symm
  subst cty1
  rw [hlay_t] at hlay1_r
  obtain ⟨hsz1_eq, hal1_eq⟩ := LayoutStrategy.Sized.inj (Option.some.inj hlay1_r.symm)
  subst sz1_r al1_r
  rcases arg_ptr₁ with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  irevert Hp1; rw [arc_stackPlace_widen_eq]; iintro Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 sz al_t $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    have hp0 := hst.2.2.2.2.1
    change List.Perm fr0.locals.entries [(mfn.ret, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] at hp0
    rw [hmfn_ret] at hp0
    exact MainLocals.of_perm_sorted hst.2.2.2.2.2.1 hp0
  ast_unfold_body
  -- [0] StorageLive 0 (skip)
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
  iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst.1
  -- [1] StorageLive 2 (`ucTy`)
  iapply (arc_step_sl 2 ucTy sz al_u fr0 hst1_th hst.2.1 hlocs0 rfl hl2 hlay_u hwf_u rfl)
  iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2⟩ Htok2 Hun2 #Hinfo2
  -- [2] StorageLive 3 (`T`)
  iapply (arc_step_sl 3 I.resolvedTy.ty sz al_t fr2 hst2 hfn2 hlocs2 rfl hl3 hlay_t hwf_t rfl)
  iintro %id3 %ba3 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3⟩ Htok3 Hun3 #Hinfo3
  -- [3] _3 := Copy(_1)
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
  have hmD3 : mD3 = .Local 3 := arc_placeLowers_local hpl3
  subst hmD3; rw [arc_placeInst_local hpi3]
  have hmR3 : mR3 = .Load (.Local 1) := arc_opLowers_copyLocal (arc_rvalueLowers_use hrl3)
  subst hmR3; rw [arc_valueInst_loadLocal hvi3]
  have hcur3 : st3.th.curFrame = .ret fr3 := by rw [hst3]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp3_3 := arc_localPlace_of_allocInfo fr3 3 id3 ba3 I.resolvedTy.ty sz al_t (by rw [hfn3]; exact hl3) (hlocs3.get (by simp)) $$ Hinfo3
  ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr3 1 id1 ba1 I.resolvedTy.ty sz al_t (by rw [hfn3]; exact hl1) (hlocs3.get (by simp)) $$ Hinfo1
  ihave Hpl_3 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st3.th fr3 3 id3 ba3 I.resolvedTy.ty sz al_t hcur3 $$ Hlp3_3
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hp1 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hown_keep Hown_copy] Hpl_3
  iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst pd3 tyd3
  ihave Hlv_1 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st3.th fr3 1 id1 ba1 I.resolvedTy.ty sz al_t (.own 1) mv hcur3 hwf_t hno_t $$ Hlp1_3 Hp1
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hun2 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hown_keep Hown_copy] Hlv_1
  iintro %vr1 %tyr1 ⟨⟨%hvr1, %htyr1⟩, Hp1⟩; subst vr1 tyr1
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_t⟩)
  isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
  isplitr; · iexact Hv_t
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_local_noSafePtrs st3 fr3 hst3 3 id3 ba3 I.resolvedTy.ty sz al_t mv
    (by rw [hfn3]; exact hl3) (hlocs3.get (by simp)) hno_t) $$ Hinfo3 Hv_t
  iintro Hp3 %st4 %hsr4
  obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
  -- [4] Call _2 := FD[14]<T>(Move _3) (`UnsafeCell::new<T>`)
  let P_call4 : IProp GF := iprop(
    alloc_info (T := X86_64) id3 .Stack ba3 sz al_t ∗
    val_valid X86_64 pc.env mv I.resolvedTy.ty ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id2 ba2) (.own 1) ucTy ∗
    live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mv I.resolvedTy.ty ∗
    (∀ rv2, ⌜rv2 = .Tuple [mv]⌝ -∗
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) rv2 ucTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) I.resolvedTy.ty -∗
      ∀ st5 : AstState X86_64 ctx ci (myCellNewSb.body.statements.drop 5), ⌜Thread.SameRuntime st4.th st5.th⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask (myCellNewSb.body.statements.drop 5) LAstPost.empty st5))
  iapply (last_call_live_local_uninit (lid := 2) rfl rfl ucTy ⟨ba2, some (id2, ())⟩ hl2 hwf_u hno_u
    ⟨fr4, by rw [hst4]; simp, hlocs4.get (by simp)⟩
    _ rfl (regularDirectCall_of_funId ctx)
    (fun callee fnName hfp hci => by
      rw [huc_callee callee fnName hfp hci]; exact huc_dom)
    (fun args => iprop(⌜args = [(mv, I.resolvedTy.ty)]⌝))
    (fun rv => iprop(⌜rv = .Tuple [mv]⌝)) P_call4)
  · iintro ⟨#Hinfo3', #Hv_t', Hun2, Hp3, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    have hfn_eq : fnName = ucNewName := huc_callee callee fnName hfp hci
    subst hfn_eq
    rw [huc_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with
      | Rust => rfl
      | C =>
        exfalso
        have hfalse : checkCallRegularAbi arcCrate (arcSbCallFp myCellNewSb 4) .C = false := by
          arc_kernel_cbv
        rw [show ctx.krate = arcCrate from rfl] at habi
        exact Bool.noConfusion (hfalse.symm.trans habi)
    subst hcc_eq
    rcases cargs with _ | ⟨ca0, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca0 with
    | ByValue pv0 =>
      exfalso
      dsimp only [checkCallArgLowers] at hcargs
      revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp0 =>
      dsimp only [checkCallArgLowers] at hcargs
      simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha0 hnil =>
        cases hnil with
        | nil =>
          cases ha0 with
          | inPlace _ mp0 hpi0 =>
            rw [arc_placeInst_local hpi0]
            isplitr; · iapply (huc_spec mv)
            isplitl [Hun2]; · (dsimp only [stackPlace]; iexact Hun2)
            ihave #Hlp3_4 := arc_localPlace_of_allocInfo fr4 3 id3 ba3 I.resolvedTy.ty sz al_t
              (by rw [hfn4, hfn3]; exact hl3) (hlocs4.get (by simp)) $$ Hinfo3'
            have hcur4 : st4.th.curFrame = .ret fr4 := by rw [hst4]; exact Thread.curFrame_append_singleton ..
            let P_arg4 : IProp GF := iprop(
              localPlace X86_64 fr4 3 id3 ba3 I.resolvedTy.ty sz al_t ∗
              val_valid X86_64 pc.env mv I.resolvedTy.ty ∗
              live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) mv I.resolvedTy.ty ∗
              (∀ rv2, ⌜rv2 = .Tuple [mv]⌝ -∗
                live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) rv2 ucTy -∗
                live_place_pts_uninit X86_64 pc.env (stackPlace id3 ba3) (.own 1) I.resolvedTy.ty -∗
                ∀ st5 : AstState X86_64 ctx ci (myCellNewSb.body.statements.drop 5), ⌜Thread.SameRuntime st4.th st5.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask (myCellNewSb.body.statements.drop 5) LAstPost.empty st5))
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st4.th _ _ _ P_arg4 ?_)
            · iintro ⟨#Hlp3_4', #Hv_t'', Hp3, Hk⟩
              iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st4.th (.Local ⟨mkName 3⟩) _ P_arg4 ?_)
              · iintro ⟨#Hlp3_4'', #Hv_t''', Hp3, Hk⟩
                ihave Hpl3_4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st4.th fr4 3 id3 ba3
                  I.resolvedTy.ty sz al_t hcur4 $$ Hlp3_4''
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp3 Hk] Hpl3_4
                iintro %p_a %ty_a ⟨%hp_a, %hty_a⟩; subst hp_a hty_a
                iexists mv
                isplitr; · (ipureintro; exact ⟨hwf_t, hno_t⟩)
                isplitl [Hp3]; · (dsimp only [stackPlace]; iexact Hp3)
                iintro ⟨Hun3, _⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st4.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [Hun3 Hk] Hnil
                iintro %vs %hvs; subst hvs
                rcases huc_args with ⟨a0_uc, huc_a_eq, huc_a0_ty⟩
                isplitr
                · ipureintro
                  refine ⟨huc_wf, huc_vsz, huc_cc.symm, huc_ret, hcompat_u, by simp [huc_a_eq], ?_⟩
                  intro loc cval cty hmem_a
                  simp only [huc_a_eq, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨I.resolvedTy.ty, huc_a0_ty, hcompat_t, hwf_t⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_t''' }; itrivial)
                isplitr; · (ipureintro; rfl)
                iintro %rv2 %hrv2 Hp2 %st5 %hsr5
                irevert Hp2 Hun3 Hk; dsimp only [stackPlace, myCellNewSb, List.drop]; iintro Hp2 Hun3 Hk
                iapply Hk $$ %rv2 [] Hp2 Hun3 %st5 []
                · ipureintro; exact hrv2
                · ipureintro; exact hsr5
              · dsimp only [P_arg4]; iframe Hlp3_4' Hv_t'' Hp3 Hk
            · dsimp only [P_arg4]; iframe Hlp3_4 Hv_t' Hp3 Hk
  · inext
    dsimp only [P_call4]
    isplitr; · iexact Hinfo3
    isplitr; · iexact Hv_t
    isplitl [Hun2]; · iexact Hun2
    isplitl [Hp3]; · (dsimp only [stackPlace]; iexact Hp3)
    iintro %rv2 %hrv2 Hp2 Hun3 %st5 %hsr5
    subst rv2
    dsimp only [myCellNewSb, List.drop] at st5 ⊢
    obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
    have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
    -- [5] StorageDead 3 (`uninit`)
    iapply (arc_step_sd_uninit 3 I.resolvedTy.ty sz al_t fr5 hst5 (hfn5.trans (hfn4.trans hfn3)) hlocs5
      rfl hl3 hlay_t hwf_t id3 ba3 (by simp))
    isplitl [Htok3]; · iexact Htok3
    isplitl [Hun3]; · iexact Hun3
    iintro %fr6 %st6 %⟨hfn6, hlocs6, hst6⟩
    -- [6] _0 := Aggr(MyCell, [Move _2])
    iapply (last_assign_uninit' ?_)
    · exact ⟨(fun _ h => by cases h), Or.inl (by arc_kernel_rfl)⟩
    iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl0, hrl0, hpi0, hvi0⟩
    have hmD0 : mD0 = .Local 0 := arc_placeLowers_local hpl0
    subst hmD0; rw [arc_placeInst_local hpi0]
    obtain ⟨mop2, pt_mc, hmR0, hop2, hty_mc⟩ := arc_rvalueLowers_adt1 (by arc_kernel_rfl) (by arc_kernel_rfl) hrl0
    rw [hmR0, arc_opLowers_moveLocal hop2] at hvi0
    have hres_pt_mc : resolvePolyTy? X86_64 pc.bundle ctx.κ.monoEnv pt_mc = .ok mcTy :=
      hres_mc pt_mc hty_mc
    have hmmR0 : mmR0 = .Tuple [.Load (.Local ⟨mkName 2⟩)] mcTy := by
      cases hvi0 with
      | tuple _ _ mElems mTy hr hvs =>
        rw [hres_pt_mc] at hr; have hmTy := (Except.ok.inj hr).symm; subst mTy
        rcases hvs with _ | ⟨_, _, _, _, hv2, _ | _⟩
        rw [arc_valueInst_loadLocal hv2]
    subst hmmR0
    have hcur6 : st6.th.curFrame = .ret fr6 := by rw [hst6]; exact Thread.curFrame_append_singleton ..
    ihave #Hlp0_6 := arc_localPlace_of_allocInfo fr6 0 id0 ba0 mcTy sz al_m
      (by rw [hfn6]; exact hl0) (hlocs6.get (by simp)) $$ Hinfo0
    ihave #Hlp2_6 := arc_localPlace_of_allocInfo fr6 2 id2 ba2 ucTy sz al_u
      (by rw [hfn6]; exact hl2) (hlocs6.get (by simp)) $$ Hinfo2
    ihave Hpl0_6 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st6.th fr6 0 id0 ba0 mcTy sz al_m hcur6 $$ Hlp0_6
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hp2 Hp1 Htok0 Htok1 Htok2 Htok Hown_keep Hown_copy] Hpl0_6
    iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst pd0 tyd0
    have Hvt : iprop(localPlace X86_64 fr6 2 id2 ba2 ucTy sz al_u ∗
        live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Tuple [mv]) ucTy) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st6.th
          (.Tuple [.Load (.Local ⟨mkName 2⟩)] mcTy)
          (fun vr tyr => iprop(⌜vr = .Tuple [.Tuple [mv]] ∧ tyr = mcTy⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Tuple [mv]) ucTy)) := by
      refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st6.th _ mcTy _ _ ?_
      iintro ⟨#Hlp2_6', Hp2⟩
      iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st6.th _ _ _
        iprop(localPlace X86_64 fr6 2 id2 ba2 ucTy sz al_u ∗
          live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Tuple [mv]) ucTy) ?_)
      · iintro ⟨#Hlp2_6'', Hp2⟩
        ihave Hlv2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
          st6.th fr6 2 id2 ba2 ucTy sz al_u (.own 1) (.Tuple [mv]) hcur6 hwf_u hno_u $$ Hlp2_6'' Hp2
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv2
        iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst v2 t2
        ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st6.th $$ []; { itrivial }
        iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp2] Hnil
        iintro %vs %hvs; subst vs
        isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
        iexact Hp2
      · iframe Hlp2_6' Hp2
    ihave Hvt1 := Hvt $$ [Hp2]; · iframe Hlp2_6 Hp2
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun0 Hp1 Htok0 Htok1 Htok2 Htok Hown_keep Hown_copy] Hvt1
    iintro %vr0 %tyr0 ⟨⟨%hvr0, %htyr0⟩, Hp2⟩; subst vr0 tyr0
    have hHv_mc : val_valid X86_64 pc.env mv I.resolvedTy.ty ⊢@{IProp GF}
        val_valid X86_64 pc.env (.Tuple [.Tuple [mv]]) mcTy := by
      iintro #Hv
      rw [hmc, huc]
      conv => rhs; unfold val_valid tuple_fields_valid
      isplitr; · (ipureintro; rfl)
      isplitr
      · conv => rhs; unfold val_valid tuple_fields_valid
        isplitr; · (ipureintro; rfl)
        isplitr; · iexact Hv
        conv => rhs; unfold tuple_fields_valid
        itrivial
      conv => rhs; unfold tuple_fields_valid
      itrivial
    ihave #Hv_mc := hHv_mc $$ Hv_t
    isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hwf_m⟩)
    isplitl [Hun0]; · (dsimp only [stackPlace]; iexact Hun0)
    isplitr; · iexact Hv_mc
    rw [show (rvalueNeedsRetag _ && !tyDefinitelyNoRetag ctx.krate _) = true from by
      change (rvalueNeedsRetag _ && !tyDefinitelyNoRetag arcCrate _) = true
      arc_kernel_cbv]
    simp only [↓reduceIte]
    iapply (arc_retag_local_noSafePtrs st6 fr6 hst6 0 id0 ba0 mcTy sz al_m (.Tuple [.Tuple [mv]])
      (by rw [hfn6]; exact hl0) (hlocs6.get (by simp)) hno_m) $$ Hinfo0 Hv_mc
    iintro Hp0 %st7 %hsr7
    obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
    have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
    -- [7] StorageDead 2 (`live`)
    iapply (arc_step_sd_live 2 ucTy sz al_u fr7 hst7 (hfn7.trans hfn6) hlocs7
      rfl hl2 hlay_u hwf_u id2 ba2 (.Tuple [mv]) (by simp))
    isplitl [Htok2]; · iexact Htok2
    isplitl [Hp2]; · iexact Hp2
    iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩
    -- [8] Return
    have hperm8 : List.Perm fr8.locals.entries
        ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
      change List.Perm fr8.locals.entries ((mfn.ret, ⟨ba0, some (id0, ())⟩) :: _)
      rw [hmfn_ret]
      exact hlocs8.perm
    iapply (last_return_entry fr8 (by rw [hst8]; simp)
      ⟨ba0, some (id0, ())⟩ (.Tuple [.Tuple [mv]]) id0 sz al_m
      [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] hperm8 rfl
      (by rw [hret_ty_eq]; exact hlay_m) (by rw [hret_ty_eq]; exact hwf_m) (by rw [hret_ty_eq]; exact hno_m))
    isplitl [Htok0]; · iexact Htok0
    isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
    isplitl [Htok1 Hp1]
    · dsimp only [listSep]
      isplitl [Htok1 Hp1]
      · iunfold live_local_slot_res
        iexists id1, sz, al_t, I.resolvedTy.ty
        isplitr; · (ipureintro; exact ⟨hl1, hlay_t, rfl⟩)
        isplitl [Htok1]; · iexact Htok1
        iapply (live_place_pts_to_uninit pc.env _ (.own 1) mv I.resolvedTy.ty)
        dsimp only [stackPlace]; iexact Hp1
      · itrivial
    isplitl [Htok]; · iexact Htok
    try iunfold myCellNewPolySpec
    iexists mv
    isplitr; · (ipureintro; rfl)
    iframe Hconc Hown_keep

theorem semTyInterp_int_isCopy {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (it : IntType) (al : Align)
    (hsz : Target.validSize X86_64 it.size = true) (hal : it.align? X86_64 = some al) :
    IsCopyInterp (semTyInterp_int (GF := GF) pc it al hsz hal) := by
  intro γt v
  dsimp only [semTyInterp_int, mkPrimSemTyInterp]
  iintro %h
  isplitr <;> (ipureintro; exact h)

theorem semTyInterp_bool_isCopy {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    IsCopyInterp (semTyInterp_bool (GF := GF) pc) := by
  intro γt v
  dsimp only [semTyInterp_bool, mkPrimSemTyInterp]
  iintro %h
  isplitr <;> (ipureintro; exact h)

/-- Non-vacuity witness for `myCellNew_poly_lfn_wp` at `T = bool` (`T ≠ u64`):
    constructs a 2-entry `LayoutOracle` for `UnsafeCell<bool>` (`declId = 4`) and `MyCell<bool>` (`declId = 1`)
    with size `1` and align `1`, proving `MyCell<bool>` resolves non-vacuously under `{ arcBundle with oracle := myCellBoolOracle }`. -/
def myCellBoolUcHead : TupleHeadLayout :=
  { «end» := arcSz1, align := arcAl1, packed_align := none }

def myCellBoolUcTy : MiniRust.Ty :=
  .Tuple [(Size.ZERO, .Bool)] myCellBoolUcHead none

def myCellBoolTy : MiniRust.Ty :=
  .Tuple [(Size.ZERO, myCellBoolUcTy)] myCellBoolUcHead none

def myCellBoolPointee : PointeeInfo :=
  { layout := .Sized arcSz1 arcAl1, inhabited := true,
    unsafe_cells := .Sized [(Size.ZERO, arcSz1)], freeze := false, unpin := true }

def myCellBoolOracle : LayoutOracle :=
  { entries := [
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
        monoTy := myCellBoolUcTy
        pointeeInfo := some myCellBoolPointee
        rawUnpin? := some true
        rawUnsafeUnpin? := some true
        markerTraitsExact := true },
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
        monoTy := myCellBoolTy
        pointeeInfo := some myCellBoolPointee
        rawUnpin? := some true
        rawUnsafeUnpin? := some true
        markerTraitsExact := true }
    ] }

set_option Elab.async false in
theorem myCellNewBool_nonvacuous :
    let envBool : MonoEnv :=
      { tyArgs := [boolResolvedTy]
        constArgs := []
        traitArgs := [.Builtin 0 [] false, .Impl 13 [] [] [], .NoopDestruct] }
    (myCellNewPf.locals.all fun (_, pty) =>
      (resolvePolyTy? X86_64 { arcProgBundle with oracle := myCellBoolOracle } envBool pty).isOk) = true ∧
    (resolvePolyTy? X86_64 { arcProgBundle with oracle := myCellBoolOracle } envBool
      ((myCellNewPf.locals.find? (·.1 == 0)).map Prod.snd |>.getD 0) == .ok myCellBoolTy) = true :=
  ⟨by arc_kernel_cbv, by arc_kernel_cbv⟩

def arcHead8 : TupleHeadLayout :=
  { «end» := arcSz8, align := arcAl8, packed_align := none }

/-- Instantiate `StdCoreAtomicWP.live_fn_spec_unsafeCell_new` on `ucNewU64Mfn` (`FD[14]<u64>`). -/
theorem ucNewU64_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF) (inVal : MrValue) :
    ⊢@{IProp GF} live_fn_spec env TermPost ucNewU64Mfn
        (fun args => iprop(⌜args = [(inVal, arcU64Ty)]⌝))
        (fun rv => iprop(⌜rv = .Tuple [inVal]⌝)) := by
  have hwf : ucNewU64Mfn.Wf X86_64 env.prog := by
    rw [hpc]
    exact (function_wf_of_initOk arcMonoProg_initOk
      (by arc_kernel_rfl : arcMonoProg.functions.get ucNewU64Name = some ucNewU64Mfn)).1
  exact live_fn_spec_unsafeCell_new arc_widePtrWf env TermPost ucNewU64Mfn
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 0⟩
    arcU64Ty arcUcU64Ty arcHead8 arcSz8 arcAl8 arcAl8 inVal false
    hwf (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by decide)
    (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    arc_u64_layout arc_ucU64_layout arc_u64_noSafePtrs arc_ucU64_noSafePtrs (by arc_kernel_rfl)

theorem mkMyCellU64InstCtx_monoEnv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    (mkMyCellU64InstCtx (GF := GF) pc).monoEnv = myCellU64Env := rfl

theorem mkMyArcU64InstCtx_monoEnv {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) :
    (mkMyArcU64InstCtx (GF := GF) pc).monoEnv = myArcU64Env := rfl

set_option Elab.async false in
/-- Concrete `u64` specification for `MyCell<u64>::new` (`FD[4]`), derived directly by instantiating
    the polymorphic `SemTyInterp`-quantified theorem `myCellNew_poly_lfn_wp`! -/
theorem myCellNewU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (v : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost myCellNewU64Mfn (myCellNewU64Spec (GF := GF) v) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let I : SemTyInterp X86_64 GF pc := semTyInterp_u64_arc pc
  let κ : InstCtx X86_64 GF pc sem := mkMyCellU64InstCtx pc
  have hmono_eq : κ.monoEnv = myCellU64Env := rfl
  have hstd_prog : StandardFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myCellNewPf myCellU64Env myCellNewU64Mfn := by
    arc_prove_inst
  have hstd : StandardFunInst X86_64 pc.bundle pc.env.prog arcProgTbl myCellNewPf κ.monoEnv myCellNewU64Mfn := by
    rw [hbdl, hpc, hmono_eq]; exact hstd_prog
  have huc_get : pc.env.prog.functions.get ucNewU64Name = some ucNewU64Mfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by arc_kernel_rfl : arcMonoProg.functions.get ucNewU64Name = some ucNewU64Mfn)
  have huc_callee : ∀ callee fnName,
      FnPtrLowers arcCrate 8 pc.bundle (arcSbCallFp myCellNewSb 4) callee →
      CalleeInst X86_64 pc.bundle pc.env.prog arcProgTbl κ.monoEnv callee (some fnName) →
      fnName = ucNewU64Name := by
    have hchk14 : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl myCellU64Env
        (arcSbCallFp myCellNewSb 4) ucNewU64Name = true := by arc_kernel_cbv
    intro callee fnName hfp hci
    rw [hbdl] at hfp; rw [hbdl, hpc, hmono_eq] at hci
    exact calleeInst_of_fnPtrLowers_fast hchk14 hfp hci
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost myCellNewU64Mfn
      (myCellNewPolySpec pc I (.int (Int.ofNat v.toNat))) := by
    unfold lfn_spec; imodintro
    exact myCellNew_poly_lfn_wp arcProgOracle pc sem (Or.inl hbdl) κ
      (semTyInterp_int_isCopy pc arcU64Int arcAl8 (by decide) (by decide))
      arcSz8 arcAl8 arcAl8 arcAl8 arcUcU64Ty arcMyCellU64Ty arcHead8 arcHead8
      arc_u64_layout arc_u64_noSafePtrs (by arc_kernel_rfl) (by arc_kernel_rfl) arc_ucU64_layout arc_myCellU64_layout
      hstd (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (hpc ▸ arc_myCellU64_wf) (hpc ▸ arc_ucU64_wf) (by arc_kernel_rfl) (by arc_kernel_rfl)
      (fun pt hlow => by rw [hbdl] at hlow; rw [hbdl, hmono_eq]; exact resolvePolyTy_of_tyLowers_fast (by arc_kernel_cbv) hlow)
      huc_callee huc_get (hfn_dom ucNewU64Name ucNewU64Mfn huc_get)
      (hpc ▸ huc_wf_vsz.1) huc_wf_vsz.2 (by arc_kernel_rfl) (by arc_kernel_rfl) ⟨⟨mkName 1⟩, by arc_kernel_rfl, by arc_kernel_rfl⟩
      TermPost
      (fun mv => ucNewU64_live_fn_spec pc.env hpc TermPost mv)
      (.int (Int.ofNat v.toNat))
  refine hspec_poly.trans
    (lfn_spec_mono pc TermPost myCellNewU64Mfn (myCellNewPolySpec pc I (.int (Int.ofNat v.toNat))) (myCellNewU64Spec v) ?_ ?_)
  · intro γt args
    dsimp only [myCellNewU64Spec, myCellNewPolySpec]
    iintro %ha
    iexists (.Int (Int.ofNat v.toNat))
    isplitr; · (ipureintro; exact ha)
    dsimp only [I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp]
    isplitr
    · ipureintro; exact ⟨Int.ofNat v.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v⟩
    · ipureintro; exact ⟨.Int (Int.ofNat v.toNat), Int.ofNat v.toNat, rfl, rfl, arc_u64_canRepresent_uint64 v⟩
  · intro γt rv
    dsimp only [myCellNewU64Spec, myCellNewPolySpec, I, semTyInterp_u64_arc, semTyInterp_int, mkPrimSemTyInterp]
    iintro ⟨%mv, %hrv, %hconc, _⟩
    rcases hconc with ⟨n, hn_eq, hmv_eq, _⟩
    injection hn_eq with hn_eq'
    subst hn_eq' hmv_eq
    ipureintro; exact hrv

end PolymorphicMyCellNewProof

/-! ## Section 5: Structured LLBC AST Proofs of `MyCell<u64>::{get, set}` & `cell_alias_test` -/

arc_def_sb myCellGetSb myCellGetFd_body := myCellGetFd
arc_def_sb myCellSetSb myCellSetFd_body := myCellSetFd
arc_def_sb cellAliasTestSb cellAliasTestFd_body := cellAliasTestFd

noncomputable section MyCellU64AndAliasProofs

theorem myCellGet_progLowered : AstFunLowered arcCrate 8 arcProgBundle myCellGetFd myCellGetPf := by
  arc_prove_lowered

theorem myCellGetU64_inst :
    AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myCellGetPf myCellU64Env myCellGetU64Mfn := by
  arc_prove_inst

theorem myCellSet_progLowered : AstFunLowered arcCrate 8 arcProgBundle myCellSetFd myCellSetPf := by
  arc_prove_lowered

set_option Elab.async false in
theorem myCellSetU64_inst :
    AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl myCellSetPf myCellU64Env myCellSetU64Mfn := by
  arc_prove_inst

set_option Elab.async false in
theorem cellAliasTest_progLowered :
    AstFunLowered arcCrate 8 arcProgBundle cellAliasTestFd cellAliasTestPf := by
  arc_prove_lowered

set_option Elab.async false in
theorem cellAliasTest_inst :
    AstFunInst X86_64 arcProgBundle arcMonoProg arcProgTbl cellAliasTestPf
      { tyArgs := [], constArgs := [], traitArgs := [] } cellAliasTestMfn := by
  arc_prove_inst

/-- Extract `PointeeInfo` from a `&T` reference `MiniRust.Ty`. -/
def extractRefPointee (ty : MiniRust.Ty) : PointeeInfo :=
  match ty with
  | .Ptr (.Ref _ pi) => pi
  | _ => arcU64Pointee

def arcMyCellU64Pointee : PointeeInfo := extractRefPointee arcRefShrMyCellU64Ty
def arcUcU64Pointee : PointeeInfo := extractRefPointee arcRefShrUcU64Ty

theorem arcRefShrMyCellU64_eq : arcRefShrMyCellU64Ty = .Ptr (.Ref .Immutable arcMyCellU64Pointee) := rfl
theorem arcRefShrUcU64_eq : arcRefShrUcU64Ty = .Ptr (.Ref .Immutable arcUcU64Pointee) := rfl
theorem arcMyCellU64Pointee_layout : arcMyCellU64Pointee.layout = .Sized arcSz8 arcAl8 := rfl
theorem arcUcU64Pointee_layout : arcUcU64Pointee.layout = .Sized arcSz8 arcAl8 := rfl
theorem arcMyCellU64Pointee_inhabited : arcMyCellU64Pointee.inhabited = true := rfl
theorem arcUcU64Pointee_inhabited : arcUcU64Pointee.inhabited = true := rfl

/-- Instantiate `StdCoreAtomicWP.live_fn_spec_unsafeCell_get_direct` on `ucGetU64Mfn` (`FD[15]<u64>`). -/
theorem ucGetU64_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (thin_ptr : MrThinPtr) (dq : DFrac) (v : MrValue) :
    let pl : MrPlace := { ptr := thin_ptr.widen none, aligned := true };
    ⊢@{IProp GF} live_fn_spec env TermPost ucGetU64Mfn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), arcRefShrUcU64Ty)]⌝ ∗
          live_place_pts X86_64 env pl dq v arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝ ∗
          live_place_pts X86_64 env pl dq v arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8)) := by
  intro pl
  have hwf : ucGetU64Mfn.Wf X86_64 env.prog := by
    rw [hpc]
    exact (function_wf_of_initOk arcMonoProg_initOk
      (by arc_kernel_rfl : arcMonoProg.functions.get ucGetU64Name = some ucGetU64Mfn)).1
  rw [arcRefShrUcU64_eq]
  exact live_fn_spec_unsafeCell_get_direct arc_widePtrWf env TermPost ucGetU64Mfn
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 3⟩ ⟨mkName 4⟩ ⟨mkName 5⟩ ⟨mkName 6⟩ ⟨mkName 0⟩
    arcUcU64Pointee arcUcU64Ty arcSz8 arcAl8 thin_ptr dq v
    hwf (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by arc_kernel_rfl) (by rw [← arcRefShrUcU64_eq]; arc_kernel_rfl)
    (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl) (by arc_kernel_rfl)
    arcUcU64Pointee_layout arc_ucU64_layout (by arc_kernel_rfl)

/-- Validate a `&MyCell<u64>` pointer against `cellShr ∗ cellVal ∗ na_own ∗ live_place_inbounds`. -/
theorem cellShr_checkValueDeref {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64))
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (hmeta : pl.ptr.metadata = none)
    (γ : CellName) (q : Qp) (v : MrValue) :
    let D := iprop(cellShr X86_64 pool N env pl arcMyCellU64Ty γ q ∗
      cellVal γ.val v ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8);
    D ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyCellU64Ty).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
  intro D
  have hptr_eq : pl.ptr = pl.ptr.thin_pointer.widen none := by
    rcases pl with ⟨⟨tp, md⟩, _⟩; dsimp only at hmeta; subst hmeta; rfl
  rw [hptr_eq, arcRefShrMyCellU64_eq]
  have hsz_in : env.computeSize arcMyCellU64Pointee.layout (pl.ptr.thin_pointer.widen none).metadata = .ret arcSz8 := by
    rw [arcMyCellU64Pointee_layout]; rfl
  refine iwp_checkValueDerefLang_ptr_inbounds_vs (E := ⊤) (threadWP env TermPost) NoErrPost tid env
    (pl.ptr.thin_pointer.widen none) (.Ref .Immutable arcMyCellU64Pointee) arcMyCellU64Pointee arcSz8 D D
    rfl hsz_in ?_
  iintro ⟨Hshr, Hval, Hpool, #Hinb⟩
  imod (cell_get_acc (E := ⊤) pool N env pl arcMyCellU64Ty γ q v (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$
    [Hshr Hval Hpool] with ⟨Hpts, HP, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  icases live_place_pts_to_ptr_inbounds_acc env pl (.own 1) v arcMyCellU64Ty arcSz8 arcAl8 arc_myCellU64_layout $$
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

/-- Unwrap/wrap the two 1-field offset-0 tuples `MyCell<u64> ↔ UnsafeCell<u64> ↔ u64`. -/
theorem live_place_pts_myCell_to_uc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (pl : MrPlace) (dq : DFrac) (v : MrValue)
    (haligned : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hmeta : pl.ptr.metadata = none) :
    live_place_pts X86_64 env pl dq (.Tuple [v]) arcMyCellU64Ty ⊣⊢@{IProp GF}
      live_place_pts X86_64 env pl dq v arcUcU64Ty :=
  live_place_pts_tuple1_zero_iff env pl dq v arcUcU64Ty arcMyCellU64Ty arcHead8 arcSz8 arcAl8
    (by arc_kernel_rfl) (hpc ▸ arc_myCellU64_wf) arc_ucU64_layout arc_myCellU64_layout haligned hmeta rfl

theorem live_place_pts_uc_to_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (hpc : env.prog = arcMonoProg)
    (pl : MrPlace) (dq : DFrac) (v : MrValue)
    (haligned : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hmeta : pl.ptr.metadata = none) :
    live_place_pts X86_64 env pl dq (.Tuple [v]) arcUcU64Ty ⊣⊢@{IProp GF}
      live_place_pts X86_64 env pl dq v arcU64Ty :=
  live_place_pts_tuple1_zero_iff env pl dq v arcU64Ty arcUcU64Ty arcHead8 arcSz8 arcAl8
    (by arc_kernel_rfl) (hpc ▸ arc_ucU64_wf) arc_u64_layout arc_ucU64_layout haligned hmeta rfl

private theorem arc_ptr_size_signed_inb :
    SpecInt.inBounds arcSz8.bytes .Signed (Target.ptrSize X86_64) = true := by decide

private theorem arc_zero_signed_inb :
    SpecInt.inBounds Size.ZERO.bytes .Signed (Target.ptrSize X86_64) = true := by decide

/-- Reusable step for `_dst := &((*_src).0)` projecting `&MyCell<u64>` in `_src` to `&UnsafeCell<u64>` in `_dst`. -/
theorem arc_step_refField0DerefMyCell {hlc : HasLC} {GF : BundledGFunctors}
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
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (hspec : isSpecialSingleFieldTy arcCrate sty = false)
    (hres_s : checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle ctx.κ.monoEnv true sty arcMyCellU64Ty = true)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv fty arcRefShrUcU64Ty = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (pl : MrPlace) (v_uc : MrValue)
    (_hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_al8 : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb8 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_d ba_d arcRefShrUcU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRefShrUcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRefShrUcU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign { kind := .Local dst, ty := dty }
          (.Ref { kind := .Projection
                    { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty }
                    (.Field none 0),
                  ty := fty } .Shared) :: rest) post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hp_uc #Hinb Hcont
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR
  rw [hbdl, hpc] at hpiD hviR
  have hmD : mD = .Local dst := arc_placeLowers_local hplD
  subst hmD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_s, pt_d, hmR, hty_s, href_d⟩ := arc_rvalueLowers_refFieldAdtDerefLocal hspec hrlR
  subst hmR
  have hr_s := resolvePolyTyAllowPo_of_tyLowers_fast hres_s hty_s
  have hr_d := resolvePolyTy_of_sharedRefLowers_fast hres_d href_d
  have hmmR : mmR = .AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyCellU64Ty) 0)
      (.Ref .Immutable arcUcU64Pointee) := by
    cases hviR with
    | addrOf _ _ mTarget pt hpiT hrP =>
      rw [hr_d, arcRefShrUcU64_eq] at hrP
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
    arc_inBounds_u64_of_plus_pos (by decide) hpl_inb8 hpl_pos
  have hpl_nz : pl.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hpl_pos
  have hoff0 : placeOffset pl Size.ZERO = pl := by
    rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_meta; subst hpl_meta
    cases tp; simp [placeOffset, ThinPointer.widen, Size.ZERO, Size.bytes]
  have hmc_eq : arcMyCellU64Ty = .Tuple [(Size.ZERO, arcUcU64Ty)] arcHead8 none := by arc_kernel_rfl
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d
    arcRefShrUcU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hp_uc Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Haddr : iprop(localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 pl arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyCellU64Ty) 0) (.Ref .Immutable arcUcU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl.ptr ∧ tyr = arcRefShrUcU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
          live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable arcUcU64Pointee) arcUcU64Pointee rfl _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ 0 _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ arcMyCellU64Ty _ _ ?_
    iintro ⟨#Hlp_s', #Hinb', Hp_s, Hp_uc⟩
    have hd_mc : iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) ⊢@{IProp GF}
        WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyCellU64Ty).run) @>
          langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
          {{ fun () => iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) }} := by
      rw [arcRefShrMyCellU64_eq]
      exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1) v_uc arcUcU64Ty
        (.Ref .Immutable arcMyCellU64Pointee) arcMyCellU64Pointee arcSz8 arcAl8 rfl
        (by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl) arc_ucU64_layout
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      arcRefShrMyCellU64Ty arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) _ hcur (hpc ▸ arc_refShrMyCellU64_wf) hd_mc $$ Hlp_s' Hp_s [Hp_uc]
    · iframe Hp_uc Hinb'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hp_uc, _⟩; subst hvs htys
    iexists (.Ref .Immutable arcMyCellU64Pointee), arcMyCellU64Pointee, pl, (.own 1), v_uc, arcUcU64Ty, arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro; exact ⟨rfl, arcRefShrMyCellU64_eq, rfl, by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
        by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl, arc_ucU64_layout,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyCellU64Ty (.Sized arcSz8 arcAl8) arc_myCellU64_layout,
        by rw [hpl_meta]; rfl, hpl_al8⟩
    isplitl [Hp_uc]; { iexact Hp_uc }; isplitr; { iexact Hinb' }; iintro Hp_uc
    iexists [(Size.ZERO, arcUcU64Ty)], arcHead8, none, Size.ZERO, arcUcU64Ty, (.Sized arcSz8 arcAl8), arcSz8, arcSz8, arcAl8, (.own 1)
    isplitr
    · ipureintro; exact ⟨hmc_eq, by decide, by decide, rfl,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyCellU64Ty (.Sized arcSz8 arcAl8) arc_myCellU64_layout,
        by rw [hpl_meta]; rfl, by change (0 : Nat) ≤ 8; decide,
        Ty.layout_eq_ret_of_layout? X86_64 arcUcU64Ty (.Sized arcSz8 arcAl8) arc_ucU64_layout,
        arc_zero_signed_inb, by simpa [Size.ZERO, Size.bytes] using hpl_inb0⟩
    isplitr; { unfold ptr_inbounds_alive; simp [Size.ZERO, Size.bytes]; itrivial }; iintro _; rw [hoff0]
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl (.own 1) v_uc arcUcU64Ty arcSz8 arcAl8 arc_ucU64_layout $$ [Hp_uc] with ⟨%dq_al, Hpi8, Hclose_pi8⟩
    · iframe Hp_uc Hinb'
    iexists arcSz8, arcAl8, dq_al
    isplitr
    · ipureintro
      have hne_stk : st.th.stack ≠ [] := by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hmk_uc : (PtrType.Ref .Immutable arcUcU64Pointee).metaKind = .None := by simp [PtrType.metaKind, arcUcU64Pointee_layout, LayoutStrategy.metaKind]
      exact ⟨hne_stk, hpl_inb0, by rw [hmk_uc, hpl_meta]; trivial, by rw [arcUcU64Pointee_layout, hpl_meta]; rfl,
        by rw [arcUcU64Pointee_layout, hpl_meta]; rfl, arc_ptr_size_signed_inb, hpl_nz, hpl_al8, arcUcU64Pointee_inhabited⟩
    isplitl [Hpi8]; { iexact Hpi8 }; iintro Hpi8'; ihave Hp_uc := Hclose_pi8 $$ Hpi8'
    isplitr; { ipureintro; exact ⟨rfl, arcRefShrUcU64_eq.symm⟩ }; iframe Hp_s Hp_uc
  ihave Haddr1 := Haddr $$ [Hp_s Hp_uc]; { iframe Hlp_s Hinb Hp_s Hp_uc }
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Haddr1
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hp_uc⟩; subst hvr htyr
  isplitr; { ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_refShrUcU64_wf⟩ }
  isplitl [Hun_d]; { dsimp only [stackPlace]; iexact Hun_d }
  isplitr
  · rw [arcRefShrUcU64_eq]; unfold val_valid ptr_valid
    have hmk_uc : (PtrType.Ref .Immutable arcUcU64Pointee).metaKind = .None := by simp [PtrType.metaKind, arcUcU64Pointee_layout, LayoutStrategy.metaKind]
    isplitr; { ipureintro; exact hpl_inb0 }; isplitr; { ipureintro; rw [hmk_uc, hpl_meta]; trivial }
    dsimp only [PtrType.safePointee]; iexists arcSz8, arcAl8; ipureintro
    exact ⟨by rw [arcUcU64Pointee_layout, hpl_meta]; rfl, by rw [arcUcU64Pointee_layout, hpl_meta]; rfl, arc_ptr_size_signed_inb, hpl_nz, hpl_al8, arcUcU64Pointee_inhabited⟩
  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d; irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hp_uc

/-- Reusable step for `Call _dst := UnsafeCell::get<u64>(Move _src)` (`FD[15]<u64>`). -/
theorem arc_step_callUcGetU64 {hlc : HasLC} {GF : BundledGFunctors}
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
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp ucGetU64Name = true)
    (hnot_c : checkCallRegularAbi arcCrate fp .C = false)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcRawPtrTy)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcRefShrUcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pl : MrPlace) (v_uc : MrValue)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none) :
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrUcU64Ty -∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrUcU64Ty -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
          { kind := .Local dst, ty := dty } onUnwind :: rest) post st) := by
  iintro #Hinfo_s Hun_d Hp_s Hp_uc #Hinb Hcont
  have hpl_eq : pl = { ptr := pl.ptr.thin_pointer.widen none, aligned := true } := by
    rcases pl with ⟨⟨tp, md⟩, alg⟩; dsimp only at hpl_al hpl_meta; subst hpl_al hpl_meta; rfl
  have hptr_eq : pl.ptr = pl.ptr.thin_pointer.widen none := by
    rcases pl with ⟨⟨tp, md⟩, _⟩; dsimp only at hpl_meta; subst hpl_meta; rfl
  have huc_get : pc.env.prog.functions.get ucGetU64Name = some ucGetU64Mfn := by rw [hpc]; arc_kernel_rfl
  have huc_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by arc_kernel_rfl : arcMonoProg.functions.get ucGetU64Name = some ucGetU64Mfn)
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRawPtrTy ∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrUcU64Ty ∗
    live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrUcU64Ty -∗
      live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (last_call_live_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcRawPtrTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom ucGetU64Name ucGetU64Mfn huc_get)
    (fun args => iprop(⌜args = [(.Ptr (pl.ptr.thin_pointer.widen none), arcRefShrUcU64Ty)]⌝ ∗
      live_place_pts X86_64 pc.env { ptr := pl.ptr.thin_pointer.widen none, aligned := true } (.own 1) v_uc arcUcU64Ty ∗
      live_place_inbounds X86_64 { ptr := pl.ptr.thin_pointer.widen none, aligned := true } arcSz8))
    (fun rv => iprop(⌜rv = .Ptr (pl.ptr.thin_pointer.widen none)⌝ ∗
      live_place_pts X86_64 pc.env { ptr := pl.ptr.thin_pointer.widen none, aligned := true } (.own 1) v_uc arcUcU64Ty ∗
      live_place_inbounds X86_64 { ptr := pl.ptr.thin_pointer.widen none, aligned := true } arcSz8)) P_call)
  · iintro ⟨#Hinfo_s', #Hinb', Hun_d, Hp_s, Hp_uc, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs
    rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = ucGetU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [huc_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hnot_c] at habi; cases habi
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
            isplitr; · iapply (ucGetU64_live_fn_spec pc.env hpc TermPost pl.ptr.thin_pointer (.own 1) v_uc)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcRefShrUcU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s'
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            have hd_uc : iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) ⊢@{IProp GF}
                WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrUcU64Ty).run) @>
                  langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
                  {{ fun () => iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) }} := by
              rw [arcRefShrUcU64_eq]
              exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1) v_uc arcUcU64Ty
                (.Ref .Immutable arcUcU64Pointee) arcUcU64Pointee arcSz8 arcAl8 rfl
                (by rw [arcUcU64Pointee_layout, hpl_meta]; rfl) arc_ucU64_layout
            let P_arg : IProp GF := iprop(
              localPlace X86_64 fr src id_s ba_s arcRefShrUcU64Ty arcSz8 arcAl8 ∗
              live_place_inbounds X86_64 pl arcSz8 ∗
              live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrUcU64Ty ∗
              live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗
              (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRawPtrTy -∗
                live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrUcU64Ty -∗
                live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty -∗
                ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ P_arg ?_)
            · iintro ⟨#Hlp_s1, #Hinb1, Hp_s, Hp_uc, Hk⟩
              iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ P_arg ?_)
              · iintro ⟨#Hlp_s2, #Hinb2, Hp_s, Hp_uc, Hk⟩
                ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcRefShrUcU64Ty arcSz8 arcAl8 hcur $$ Hlp_s2
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
                  [Hp_s Hp_uc Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Ptr pl.ptr), iprop(live_place_pts X86_64 pc.env pl (.own 1) v_uc arcUcU64Ty ∗ live_place_inbounds X86_64 pl arcSz8)
                isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrUcU64_wf, hd_uc⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                isplitl [Hp_uc]; · (iframe Hp_uc Hinb2)
                iintro ⟨Hun_s, #Hv_s, Hp_uc, _⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hp_uc Hk] Hnil
                iintro %vs %hvs; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ huc_wf_vsz.1, huc_wf_vsz.2, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrUcU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcRefShrUcU64Ty, by arc_kernel_rfl, by arc_kernel_rfl, hpc ▸ arc_refShrUcU64_wf⟩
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

private def arcSbRefFieldBaseFty (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) :
    MiniRust.LLBC.Ty × MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Ref { kind := .Projection { ty := sty, .. } _, ty := fty } _)) => (sty, fty)
  | _ => (.Never, .Never)

set_option Elab.async false in
private theorem myCellU64_shared_certs :
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle myCellU64Env true
      (arcSbRefFieldBaseFty myCellGetSb 3).1 arcMyCellU64Ty = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (arcSbRefFieldBaseFty myCellGetSb 3).2 arcRefShrUcU64Ty = true ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (.TypeVar { depth := 0, id := 0 }) arcU64Ty = true ∧
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl myCellU64Env
      (arcSbCallFp myCellGetSb 4) ucGetU64Name = true ∧
    checkCallRegularAbi arcCrate (arcSbCallFp myCellGetSb 4) .C = false ∧
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl myCellU64Env
      (arcSbCallFp myCellSetSb 6) ucGetU64Name = true ∧
    checkCallRegularAbi arcCrate (arcSbCallFp myCellSetSb 6) .C = false ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle myCellU64Env
      (arcSbLocalTy myCellSetSb 0) arcUnitTy = true :=
  ⟨by arc_kernel_cbv, by arc_kernel_cbv, by arc_kernel_cbv,
   by arc_kernel_cbv, by arc_kernel_rfl, by arc_kernel_cbv, by arc_kernel_rfl, by arc_kernel_cbv⟩

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyCell<u64>::get(&self) -> u64` (`FD[5]`). -/
theorem myCellGetU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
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
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost myCellGetU64Mfn (myCellGetU64Spec (GF := GF) pc0 pool F N pl γ q v)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyCellU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 myCellGetFd myCellGetSb myCellGetPf myCellGetU64Mfn
      arc_widePtrWf myCellGetFd_body myCellGet_progLowered myCellGetU64_inst
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myCellGetU64Spec pc0 pool F N pl γ q v) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myCellGetU64Spec]
  iintro ⟨%⟨ha_eq, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩, Hshr, Hval, Hpool, #Hinb⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 1 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> try (simp at hlen_ap; done)
  let D := iprop(cellShr X86_64 pool N pc0.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
  iexists D
  isplitr
  · ipureintro
    rw [show ctx.mfn.args = [⟨mkName 1⟩] from by arc_kernel_rfl]
    refine ⟨arcRefShrMyCellU64Ty, by arc_kernel_rfl, arc_refShrMyCellU64_wf, rfl,
      Or.inr (cellShr_checkValueDeref TermPost ci.tid pc0.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v)),
      trivial⟩
  isplitl [Hshr Hval Hpool]
  · dsimp only [D]; iframe Hshr Hval Hpool Hinb
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshr, Hval, Hpool, _⟩
  have hret_ty_eq : ci.callee_ret_ty = arcU64Ty := by
    have h := ci.hret_ty
    change myCellGetU64Mfn.locals.get myCellGetU64Mfn.ret = some ci.callee_ret_ty at h
    rw [show myCellGetU64Mfn.locals.get myCellGetU64Mfn.ret = some arcU64Ty from by arc_kernel_rfl] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_u64_layout] at hlay0
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := by arc_kernel_rfl
  irevert Hargs; rw [hmfn_args]; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, _⟩
  iunfold live_frame_arg_pts at Ha₁
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  have hcty1 : cty1 = arcRefShrMyCellU64Ty := by
    rw [hfn0] at hfty1
    rw [show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcRefShrMyCellU64Ty from by arc_kernel_rfl] at hfty1
    exact (Option.some.inj hfty1).symm
  subst hcty1; rw [arc_refShrMyCellU64_layout] at hlay1
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  irevert Hp1; rw [arc_stackPlace_widen_eq]; iintro Hp1
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] := by
    have hret_eq0 : ctx.mfn.ret = ⟨mkName 0⟩ := by arc_kernel_rfl
    rw [hret_eq0, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl)
  iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 2 (`arcRawPtrTy`)
  iapply (arc_step_sl 2 arcRawPtrTy arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 rfl (by arc_kernel_rfl)
    arc_rawPtr_layout (arc_rawPtr_wf _) rfl)
  iintro %id2 %ba2 %fr2 %st2 %⟨_, _, _, hfn2, hlocs2, hst2⟩ Htok2 Hun2 #Hinfo2
  -- [2] StorageLive 3 (`arcRefShrUcU64Ty`)
  iapply (arc_step_sl 3 arcRefShrUcU64Ty arcSz8 arcAl8 fr2 hst2 hfn2 hlocs2 rfl (by arc_kernel_rfl)
    arc_refShrUcU64_layout arc_refShrUcU64_wf rfl)
  iintro %id3 %ba3 %fr3 %st3 %⟨_, _, _, hfn3, hlocs3, hst3⟩ Htok3 Hun3 #Hinfo3
  -- Open `cellShr` via `cell_get_acc`
  iapply last_fupd
  imod (cell_get_acc (E := ⊤) pool N pc0.env pl arcMyCellU64Ty γ q (arcMyCellU64Val v)
    (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$
    [Hshr Hval Hpool] with ⟨Hpts_mc, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  ihave Hpts_uc := (live_place_pts_myCell_to_uc pc0.env rfl pl (.own 1) (.Tuple [.Int (Int.ofNat v.toNat)]) hpl_al8 hpl_meta).mp $$ Hpts_mc
  -- [3] _3 := &((*_1).0)
  ihave #Hlp3_3 := arc_localPlace_of_allocInfo fr3 3 id3 ba3 arcRefShrUcU64Ty arcSz8 arcAl8
    (by rw [hfn3]; arc_kernel_rfl) (hlocs3.get (by simp)) $$ Hinfo3
  ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr3 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8
    (by rw [hfn3]; arc_kernel_rfl) (hlocs3.get (by simp)) $$ Hinfo1
  iapply (arc_step_refField0DerefMyCell (ctx := ctx) (ci := ci) (st := st3)
    rfl rfl rfl rfl (by arc_kernel_rfl) myCellU64_shared_certs.1 myCellU64_shared_certs.2.1 fr3 hst3 id3 ba3 id1 ba1 pl
    (.Tuple [.Int (Int.ofNat v.toNat)]) hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hlp3_3 Hlp1_3 Hun3 Hp1 Hpts_uc Hinb
  iintro Hp3 Hp1 Hpts_uc %st4 %hsr4
  obtain ⟨fr4, hst4, hfn4, hloc4⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4 : MainLocals fr4.locals _ := hloc4 ▸ hlocs3
  -- [4] Call _2 := UnsafeCell::get<u64>(Move _3)
  iapply (arc_step_callUcGetU64 (ctx := ctx) (ci := ci) (st := st4)
    rfl rfl rfl rfl rfl rfl (regularDirectCall_of_funId ctx)
    myCellU64_shared_certs.2.2.2.1 myCellU64_shared_certs.2.2.2.2.1 hfn_dom
    (by arc_kernel_rfl) (by arc_kernel_rfl) fr4 hst4 (hfn4.trans hfn3)
    id2 ba2 (hlocs4.get (by simp)) id3 ba3 (hlocs4.get (by simp))
    pl (.Tuple [.Int (Int.ofNat v.toNat)]) hpl_al hpl_meta) $$
    Hinfo3 Hun2 Hp3 Hpts_uc Hinb
  iintro Hp2 Hun3 Hpts_uc %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4
  -- [5] StorageDead 3 (`uninit`)
  iapply (arc_step_sd_uninit 3 arcRefShrUcU64Ty arcSz8 arcAl8 fr5 hst5 (hfn5.trans (hfn4.trans hfn3)) hlocs5
    rfl (by arc_kernel_rfl) arc_refShrUcU64_layout arc_refShrUcU64_wf id3 ba3 (by simp))
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hun3]; · iexact Hun3
  iintro %fr6 %st6 %⟨hfn6, hlocs6, hst6⟩
  -- [6] _0 := Copy(*_2)
  ihave Hpts_u64 := (live_place_pts_uc_to_u64 pc0.env rfl pl (.own 1) (.Int (Int.ofNat v.toNat)) hpl_al8 hpl_meta).mp $$ Hpts_uc
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD0 %mR0 %mmD0 %mmR0 %⟨hpl0, hrl0, hpi0, hvi0⟩
  have hmD0 : mD0 = .Local 0 := arc_placeLowers_local hpl0
  subst hmD0; rw [arc_placeInst_local hpi0]
  obtain ⟨pt_u64, hmR0, hty_u64⟩ := arc_opLowers_copyDerefLocal rfl (arc_rvalueLowers_use hrl0)
  subst hmR0
  have hr_u64 : resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_u64 = .ok arcU64Ty :=
    resolvePolyTy_of_tyLowers_fast myCellU64_shared_certs.2.2.1 hty_u64
  have hmmR0 : mmR0 = .Load (.Deref (.Load (.Local ⟨mkName 2⟩)) arcU64Ty) := by
    cases hvi0 with
    | load _ mp hpi =>
      cases hpi with
      | deref _ _ mOp mTy hviO hrT =>
        rw [hr_u64] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst mTy
        rw [arc_valueInst_loadLocal hviO]
  subst hmmR0
  have hcur6 : st6.th.curFrame = .ret fr6 := by rw [hst6]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp0_6 := arc_localPlace_of_allocInfo fr6 0 id0 ba0 arcU64Ty arcSz8 arcAl8
    (by rw [hfn6]; arc_kernel_rfl) (hlocs6.get (by simp)) $$ Hinfo0
  ihave #Hlp2_6 := arc_localPlace_of_allocInfo fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8
    (by rw [hfn6]; arc_kernel_rfl) (hlocs6.get (by simp)) $$ Hinfo2
  ihave Hpl0_6 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st6.th fr6 0 id0 ba0
    arcU64Ty arcSz8 arcAl8 hcur6 $$ Hlp0_6
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp2 Hpts_u64 Hp1 Htok0 Htok1 Htok2 Htok HP_emp Hpool_diff Hclose] Hpl0_6
  iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst pd0 tyd0
  have Hload_raw : iprop(localPlace X86_64 fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) arcRawPtrTy ∗
      live_place_pts X86_64 pc0.env pl (.own 1) (.Int (Int.ofNat v.toNat)) arcU64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st6.th
        (.Load (.Deref (.Load (.Local ⟨mkName 2⟩)) arcU64Ty))
        (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat v.toNat) ∧ tyr = arcU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Ptr pl.ptr) arcRawPtrTy ∗
          live_place_pts X86_64 pc0.env pl (.own 1) (.Int (Int.ofNat v.toNat)) arcU64Ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st6.th _ _ _ ?_
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st6.th _ arcU64Ty _ _ ?_
    iintro ⟨#Hlp2_6', Hp2, Hpts_u64⟩
    ihave Hld2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st6.th fr6 2 id2 ba2 arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) hcur6 (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$
      Hlp2_6' Hp2
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hpts_u64] Hld2
    iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp2⟩; subst v2 t2
    iexists pl.ptr, (.Raw .None), (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout,
        by rw [hpl_meta]; rfl⟩
    have hpl_eq' : ({ ptr := pl.ptr, aligned := arcAl8.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
      rcases pl with ⟨ptr, alg⟩; dsimp only at hpl_al hpl_al8 ⊢; rw [hpl_al8, hpl_al]
    rw [hpl_eq']
    iexists (.own 1), (.Int (Int.ofNat v.toNat))
    isplitr; · (ipureintro; exact ⟨arc_u64_wf _, arc_u64_noSafePtrs⟩)
    isplitl [Hpts_u64]; · iexact Hpts_u64
    iintro Hpts_u64
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hp2 Hpts_u64
  ihave Hlr1 := Hload_raw $$ [Hp2 Hpts_u64]; · iframe Hlp2_6 Hp2 Hpts_u64
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Htok0 Htok1 Htok2 Htok HP_emp Hpool_diff Hclose] Hlr1
  iintro %vr0 %tyr0 ⟨⟨%hvr0, %htyr0⟩, Hp2, Hpts_u64⟩; subst vr0 tyr0
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
  isplitl [Hun0]; · (dsimp only [stackPlace]; iexact Hun0)
  isplitr; · (iapply arc_u64_val_valid)
  -- Retag on `_0` (`TypeVar 0` in `FD[5]`, so `rvalueNeedsRetag && !tyDefinitelyNoRetag = true`)
  ihave #Hv_u64 := arc_u64_val_valid pc0.env v
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_local_noSafePtrs st6 fr6 hst6 0 id0 ba0 arcU64Ty arcSz8 arcAl8 (.Int (Int.ofNat v.toNat))
    (by rw [hfn6]; arc_kernel_rfl) (hlocs6.get (by simp)) arc_u64_noSafePtrs) $$ Hinfo0 Hv_u64
  iintro Hp0 %st7 %hsr7
  -- Re-wrap `u64 -> UnsafeCell<u64> -> MyCell<u64>` and close `cell_get_acc`!
  ihave Hpts_uc := (live_place_pts_uc_to_u64 pc0.env rfl pl (.own 1) (.Int (Int.ofNat v.toNat)) hpl_al8 hpl_meta).mpr $$ Hpts_u64
  ihave Hpts_mc := (live_place_pts_myCell_to_uc pc0.env rfl pl (.own 1) (.Tuple [.Int (Int.ofNat v.toNat)]) hpl_al8 hpl_meta).mpr $$ Hpts_uc
  iapply last_fupd
  imod Hclose $$ [Hpts_mc HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
  · iframe Hpts_mc HP_emp Hpool_diff
  imodintro
  obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
  -- [7] StorageDead 2 (`live`)
  iapply (arc_step_sd_live 2 arcRawPtrTy arcSz8 arcAl8 fr7 hst7 (hfn7.trans hfn6) hlocs7
    rfl (by arc_kernel_rfl) arc_rawPtr_layout (arc_rawPtr_wf _) id2 ba2 (.Ptr pl.ptr) (by simp))
  isplitl [Htok2]; · iexact Htok2
  isplitl [Hp2]; · iexact Hp2
  iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩
  -- [8] Return
  have hperm8 : List.Perm fr8.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)]) := by
    have hr0 : ctx.mfn.ret = ⟨mkName 0⟩ := by arc_kernel_rfl
    rw [hr0]; exact hlocs8.perm
  iapply (last_return_entry fr8 (by rw [hst8]; simp)
    ⟨ba0, some (id0, ())⟩ (.Int (Int.ofNat v.toNat)) id0 arcSz8 arcAl8
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩)] hperm8 rfl
    (by rw [hret_ty_eq]; exact arc_u64_layout) (by rw [hret_ty_eq]; exact arc_u64_wf _) (by rw [hret_ty_eq]; exact arc_u64_noSafePtrs))
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
  isplitl [Htok1 Hp1]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res
      iexists id1, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; · (ipureintro; exact ⟨by arc_kernel_rfl, arc_refShrMyCellU64_layout, rfl⟩)
      isplitl [Htok1]; · iexact Htok1
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty)
      dsimp only [stackPlace]; iexact Hp1
    · itrivial
  isplitl [Htok]; · iexact Htok
  try iunfold myCellGetU64Spec
  isplitr; · (ipureintro; rfl)
  iframe Hshr Hval Hpool Hinb

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `MyCell<u64>::set(&self, v: u64)` (`FD[6]`). -/
theorem myCellSetU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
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
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc
  subst hpc hbdl
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost myCellSetU64Mfn (myCellSetU64Spec (GF := GF) pc0 pool F N pl γ q v_old v_new)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := mkMyCellU64InstCtx pc0
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 myCellSetFd myCellSetSb myCellSetPf myCellSetU64Mfn
      arc_widePtrWf myCellSetFd_body myCellSet_progLowered myCellSetU64_inst
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (myCellSetU64Spec pc0 pool F N pl γ q v_old v_new) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [myCellSetU64Spec]
  iintro ⟨%⟨ha_eq, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩, Hshr, Hval, Hpool, #Hinb⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 2 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> try (simp at hlen_ap; done)
  let D := iprop(cellShr X86_64 pool N pc0.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v_old) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
  iexists D
  isplitr
  · ipureintro
    rw [show ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] from by arc_kernel_rfl]
    refine ⟨arcRefShrMyCellU64Ty, by arc_kernel_rfl, arc_refShrMyCellU64_wf, rfl,
      Or.inr (cellShr_checkValueDeref TermPost ci.tid pc0.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v_old)),
      arcU64Ty, by arc_kernel_rfl, arc_u64_wf _, rfl, Or.inl arc_u64_noSafePtrs, trivial⟩
  isplitl [Hshr Hval Hpool]; · dsimp only [D]; iframe Hshr Hval Hpool Hinb
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshr, Hval, Hpool, _⟩
  have hret_ty_eq : ci.callee_ret_ty = arcUnitTy := by
    have h := ci.hret_ty
    change myCellSetU64Mfn.locals.get myCellSetU64Mfn.ret = some ci.callee_ret_ty at h
    rw [show myCellSetU64Mfn.locals.get myCellSetU64Mfn.ret = some arcUnitTy from by arc_kernel_rfl] at h
    exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_unit_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz0 arcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := by arc_kernel_rfl
  irevert Hargs; rw [hmfn_args]; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, Ha₂, _⟩
  iunfold live_frame_arg_pts at Ha₁ Ha₂
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  icases Ha₂ with ⟨%id2, %sz2, %al2, %cty2, %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
  have hcty1 : cty1 = arcRefShrMyCellU64Ty := by
    rw [hfn0, show ctx.mfn.locals.get ⟨mkName 1⟩ = some arcRefShrMyCellU64Ty from by arc_kernel_rfl] at hfty1
    exact (Option.some.inj hfty1).symm
  have hcty2 : cty2 = arcU64Ty := by
    rw [hfn0, show ctx.mfn.locals.get ⟨mkName 2⟩ = some arcU64Ty from by arc_kernel_rfl] at hfty2
    exact (Option.some.inj hfty2).symm
  subst hcty1 hcty2
  rw [arc_refShrMyCellU64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rw [arc_u64_layout] at hlay2; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1 hloc1; subst hprov1
  rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2 hloc2; subst hprov2
  irevert Hp1 Hp2; rw [arc_stackPlace_widen_eq, arc_stackPlace_widen_eq]; iintro Hp1 Hp2
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  icases stackSlotTok_extract_info id2 .Stack ba2 arcSz8 arcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by arc_kernel_rfl, hmfn_args] at hperm0
    exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0] StorageLive 0
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
    rw [hst1]; exact hst0
  -- [1] StorageLive 3 (`arcU64Ty`)
  iapply (arc_step_sl 3 arcU64Ty arcSz8 arcAl8 fr0 hst1_th hfn0 hlocs0 rfl (by arc_kernel_rfl)
    arc_u64_layout (arc_u64_wf _) rfl)
  iintro %id3 %ba3 %fr3 %st2 %⟨_, _, _, hfn3, hlocs3, hst2⟩ Htok3 Hun3 #Hinfo3
  -- [2] _3 := Copy(_2) (`v_new`)
  ihave #Hv_new := arc_u64_val_valid pc0.env v_new
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
  have hmD3 : mD3 = .Local 3 := arc_placeLowers_local hpl3
  subst hmD3; rw [arc_placeInst_local hpi3]
  rw [arc_opLowers_copyLocal (arc_rvalueLowers_use hrl3)] at hvi3; rw [arc_valueInst_loadLocal hvi3]
  have hcur2 : st2.th.curFrame = .ret fr3 := by rw [hst2]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp3_2 := arc_localPlace_of_allocInfo fr3 3 id3 ba3 arcU64Ty arcSz8 arcAl8 (by rw [hfn3]; arc_kernel_rfl) (hlocs3.get (by simp)) $$ Hinfo3
  ihave #Hlp2_2 := arc_localPlace_of_allocInfo fr3 2 id2 ba2 arcU64Ty arcSz8 arcAl8 (by rw [hfn3]; arc_kernel_rfl) (hlocs3.get (by simp)) $$ Hinfo2
  ihave Hpl3_2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th fr3 3 id3 ba3 arcU64Ty arcSz8 arcAl8 hcur2 $$ Hlp3_2
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hshr Hval Hpool] Hpl3_2
  iintro %pd3 %tyd3 ⟨%hpd3, %htyd3⟩; subst pd3 tyd3
  ihave Hlv2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st2.th fr3 2 id2 ba2 arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat v_new.toNat)) hcur2 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp2_2 Hp2
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun3 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok Hshr Hval Hpool] Hlv2
  iintro %vr2 %tyr2 ⟨⟨%hvr2, %htyr2⟩, Hp2⟩; subst vr2 tyr2
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
  isplitl [Hun3]; · (dsimp only [stackPlace]; iexact Hun3)
  isplitr; · iexact Hv_new
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_local_noSafePtrs st2 fr3 hst2 3 id3 ba3 arcU64Ty arcSz8 arcAl8 (.Int (Int.ofNat v_new.toNat))
    (by rw [hfn3]; arc_kernel_rfl) (hlocs3.get (by simp)) arc_u64_noSafePtrs) $$ Hinfo3 Hv_new
  iintro Hp3 %st3 %hsr3
  obtain ⟨fr3', hst3', hfn3', hloc3'⟩ := arc_sameRuntime_frame hsr3 hst2
  have hlocs3' : MainLocals fr3'.locals _ := hloc3' ▸ hlocs3
  -- [3] StorageLive 4 (`arcRawPtrTy`)
  iapply (arc_step_sl 4 arcRawPtrTy arcSz8 arcAl8 fr3' hst3' (hfn3'.trans hfn3) hlocs3' rfl (by arc_kernel_rfl)
    arc_rawPtr_layout (arc_rawPtr_wf _) rfl)
  iintro %id4 %ba4 %fr4 %st4 %⟨_, _, _, hfn4, hlocs4, hst4⟩ Htok4 Hun4 #Hinfo4
  -- [4] StorageLive 5 (`arcRefShrUcU64Ty`)
  iapply (arc_step_sl 5 arcRefShrUcU64Ty arcSz8 arcAl8 fr4 hst4 hfn4 hlocs4 rfl (by arc_kernel_rfl)
    arc_refShrUcU64_layout arc_refShrUcU64_wf rfl)
  iintro %id5 %ba5 %fr5 %st5 %⟨_, _, _, hfn5, hlocs5, hst5⟩ Htok5 Hun5 #Hinfo5
  -- Open `cellShr` via `cell_set_acc`
  iapply last_fupd
  imod (cell_set_acc (E := ⊤) pool N pc0.env pl arcMyCellU64Ty γ q (arcMyCellU64Val v_old)
    (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$
    [Hshr Hval Hpool] with ⟨Hpts_mc, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  ihave Hpts_uc := (live_place_pts_myCell_to_uc pc0.env rfl pl (.own 1) (.Tuple [.Int (Int.ofNat v_old.toNat)]) hpl_al8 hpl_meta).mp $$ Hpts_mc
  -- [5] _5 := &((*_1).0)
  ihave #Hlp5_5 := arc_localPlace_of_allocInfo fr5 5 id5 ba5 arcRefShrUcU64Ty arcSz8 arcAl8 (by rw [hfn5]; arc_kernel_rfl) (hlocs5.get (by simp)) $$ Hinfo5
  ihave #Hlp1_5 := arc_localPlace_of_allocInfo fr5 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn5]; arc_kernel_rfl) (hlocs5.get (by simp)) $$ Hinfo1
  iapply (arc_step_refField0DerefMyCell (ctx := ctx) (ci := ci) (st := st5)
    rfl rfl rfl rfl (by arc_kernel_rfl) myCellU64_shared_certs.1 myCellU64_shared_certs.2.1 fr5 hst5 id5 ba5 id1 ba1 pl
    (.Tuple [.Int (Int.ofNat v_old.toNat)]) hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hlp5_5 Hlp1_5 Hun5 Hp1 Hpts_uc Hinb
  iintro Hp5 Hp1 Hpts_uc %st6 %hsr6
  obtain ⟨fr6, hst6, hfn6, hloc6⟩ := arc_sameRuntime_frame hsr6 hst5
  have hlocs6 : MainLocals fr6.locals _ := hloc6 ▸ hlocs5
  -- [6] Call _4 := UnsafeCell::get<u64>(Move _5)
  iapply (arc_step_callUcGetU64 (ctx := ctx) (ci := ci) (st := st6)
    rfl rfl rfl rfl rfl rfl (regularDirectCall_of_funId ctx)
    myCellU64_shared_certs.2.2.2.2.2.1 myCellU64_shared_certs.2.2.2.2.2.2.1 hfn_dom
    (by arc_kernel_rfl) (by arc_kernel_rfl) fr6 hst6 (hfn6.trans hfn5)
    id4 ba4 (hlocs6.get (by simp)) id5 ba5 (hlocs6.get (by simp))
    pl (.Tuple [.Int (Int.ofNat v_old.toNat)]) hpl_al hpl_meta) $$
    Hinfo5 Hun4 Hp5 Hpts_uc Hinb
  iintro Hp4 Hun5 Hpts_uc %st7 %hsr7
  obtain ⟨fr7, hst7, hfn7, hloc7⟩ := arc_sameRuntime_frame hsr7 hst6
  have hlocs7 : MainLocals fr7.locals _ := hloc7 ▸ hlocs6
  -- [7] StorageDead 5 (`uninit`)
  iapply (arc_step_sd_uninit 5 arcRefShrUcU64Ty arcSz8 arcAl8 fr7 hst7 (hfn7.trans (hfn6.trans hfn5)) hlocs7
    rfl (by arc_kernel_rfl) arc_refShrUcU64_layout arc_refShrUcU64_wf id5 ba5 (by simp))
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hun5]; · iexact Hun5
  iintro %fr8 %st8 %⟨hfn8, hlocs8, hst8⟩
  -- [8] (*_4) := Move(_3)
  ihave Hpts_u64 := (live_place_pts_uc_to_u64 pc0.env rfl pl (.own 1) (.Int (Int.ofNat v_old.toNat)) hpl_al8 hpl_meta).mp $$ Hpts_uc
  iapply (last_assign_live' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD8 %mR8 %mmD8 %mmR8 %⟨hpl8, hrl8, hpi8, hvi8⟩
  obtain ⟨pt_u64, hmD8, hty_u64⟩ := arc_placeLowers_derefLocal hpl8
  subst hmD8
  have hr_u64 : resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_u64 = .ok arcU64Ty :=
    resolvePolyTy_of_tyLowers_fast myCellU64_shared_certs.2.2.1 hty_u64
  have hmmD8 : mmD8 = .Deref (.Load (.Local ⟨mkName 4⟩)) arcU64Ty := by
    cases hpi8 with
    | deref _ _ mOp mTy hviO hrT =>
      rw [hr_u64] at hrT; have hmTy := (Except.ok.inj hrT).symm; subst mTy
      rw [arc_valueInst_loadLocal hviO]
  subst hmmD8
  rw [arc_opLowers_moveLocal (arc_rvalueLowers_use hrl8)] at hvi8
  rw [arc_valueInst_loadLocal hvi8]
  have hcur8 : st8.th.curFrame = .ret fr8 := by rw [hst8]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp4_8 := arc_localPlace_of_allocInfo fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8 (by rw [hfn8]; arc_kernel_rfl) (hlocs8.get (by simp)) $$ Hinfo4
  ihave #Hlp3_8 := arc_localPlace_of_allocInfo fr8 3 id3 ba3 arcU64Ty arcSz8 arcAl8 (by rw [hfn8]; arc_kernel_rfl) (hlocs8.get (by simp)) $$ Hinfo3
  have Hpl_raw : iprop(localPlace X86_64 fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Ptr pl.ptr) arcRawPtrTy) ⊢@{IProp GF}
      LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st8.th
        (.Deref (.Load (.Local ⟨mkName 4⟩)) arcU64Ty)
        (fun pd tyd => iprop(⌜pd = pl ∧ tyd = arcU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Ptr pl.ptr) arcRawPtrTy)) := by
    refine lplace_deref_raw ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st8.th _ arcU64Ty _ _ ?_
    iintro ⟨#Hlp4_8', Hp4⟩
    ihave Hld4 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st8.th fr8 4 id4 ba4 arcRawPtrTy arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) hcur8 (arc_rawPtr_wf _) arc_rawPtr_noSafePtrs $$ Hlp4_8' Hp4
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld4
    iintro %v4 %t4 ⟨⟨%hv4, %ht4⟩, Hp4⟩; subst v4 t4
    iexists pl.ptr, (.Raw .None), (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, Ty.layout_eq_ret_of_layout? X86_64 arcU64Ty (.Sized arcSz8 arcAl8) arc_u64_layout,
        by rw [hpl_meta]; rfl⟩
    have hpl_eq' : ({ ptr := pl.ptr, aligned := arcAl8.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
      rcases pl with ⟨ptr, alg⟩; dsimp only at hpl_al hpl_al8 ⊢; rw [hpl_al8, hpl_al]
    rw [hpl_eq']
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iexact Hp4
  ihave Hpr1 := Hpl_raw $$ [Hp4]; · iframe Hlp4_8 Hp4
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp3 Hpts_u64 Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok HP_emp Hpool_diff Hclose] Hpr1
  iintro %pd8 %tyd8 ⟨⟨%hpd8, %htyd8⟩, Hp4⟩; subst pd8 tyd8
  ihave Hlv3 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st8.th fr8 3 id3 ba3 arcU64Ty arcSz8 arcAl8 (.own 1) (.Int (Int.ofNat v_new.toNat)) hcur8 (arc_u64_wf _) arc_u64_noSafePtrs $$ Hlp3_8 Hp3
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp4 Hpts_u64 Hp2 Hp1 Hun0 Htok0 Htok1 Htok2 Htok3 Htok4 Htok HP_emp Hpool_diff Hclose] Hlv3
  iintro %vr3 %tyr3 ⟨⟨%hvr3, %htyr3⟩, Hp3⟩; subst vr3 tyr3
  iexists (.Int (Int.ofNat v_old.toNat))
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, arc_u64_wf _⟩)
  isplitl [Hpts_u64]; · iexact Hpts_u64
  isplitr; · iexact Hv_new
  simp only [rvalueNeedsRetag, tyDefinitelyNoRetag, Bool.not_false, Bool.and_true, ↓reduceIte]
  iapply (arc_retag_derefRaw_noSafePtrs st8 fr8 hst8 4 id4 ba4 pt_u64 pl arcU64Ty arcSz8 arcAl8
    (.Int (Int.ofNat v_new.toNat)) hr_u64 (by rw [hfn8]; arc_kernel_rfl) (hlocs8.get (by simp))
    arc_u64_layout arc_u64_noSafePtrs hpl_al hpl_meta hpl_al8) $$ Hinfo4 Hv_new Hp4
  iintro Hpts_u64_new Hp4 %st9 %hsr9
  -- Re-wrap `u64 (v_new) -> UnsafeCell<u64> -> MyCell<u64>` and close `cell_set_acc`!
  ihave Hpts_uc_new := (live_place_pts_uc_to_u64 pc0.env rfl pl (.own 1) (.Int (Int.ofNat v_new.toNat)) hpl_al8 hpl_meta).mpr $$ Hpts_u64_new
  ihave Hpts_mc_new := (live_place_pts_myCell_to_uc pc0.env rfl pl (.own 1) (.Tuple [.Int (Int.ofNat v_new.toNat)]) hpl_al8 hpl_meta).mpr $$ Hpts_uc_new
  iapply last_fupd
  imod Hclose $$ %(arcMyCellU64Val v_new) [Hpts_mc_new HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩
  · iframe Hpts_mc_new HP_emp Hpool_diff
  imodintro
  obtain ⟨fr9, hst9, hfn9, hloc9⟩ := arc_sameRuntime_frame hsr9 hst8
  have hlocs9 : MainLocals fr9.locals _ := hloc9 ▸ hlocs8
  -- [9] StorageDead 3 (`live`)
  iapply (arc_step_sd_live 3 arcU64Ty arcSz8 arcAl8 fr9 hst9 (hfn9.trans hfn8) hlocs9
    rfl (by arc_kernel_rfl) arc_u64_layout (arc_u64_wf _) id3 ba3 (.Int (Int.ofNat v_new.toNat)) (by simp))
  isplitl [Htok3]; · iexact Htok3
  isplitl [Hp3]; · iexact Hp3
  iintro %fr10 %st10 %⟨hfn10, hlocs10, hst10⟩
  -- [10] StorageDead 4 (`live`)
  iapply (arc_step_sd_live 4 arcRawPtrTy arcSz8 arcAl8 fr10 hst10 hfn10 hlocs10
    rfl (by arc_kernel_rfl) arc_rawPtr_layout (arc_rawPtr_wf _) id4 ba4 (.Ptr pl.ptr) (by simp))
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
  have hr_u : resolvePolyTy? X86_64 pc0.bundle ctx.κ.monoEnv pt_u = .ok arcUnitTy :=
    resolvePolyTy_of_tyLowers_fast myCellU64_shared_certs.2.2.2.2.2.2.2 hty_u
  have hmmR0 : mmR0 = .Tuple [] arcUnitTy := by
    cases hvi0 with
    | tuple _ _ mElems mTy hr hvs =>
      rw [hr_u] at hr; cases hr; cases hvs; rfl
  subst hmmR0
  have hcur11 : st11.th.curFrame = .ret fr11 := by rw [hst11]; exact Thread.curFrame_append_singleton ..
  ihave #Hlp0_11 := arc_localPlace_of_allocInfo fr11 0 id0 ba0 arcUnitTy arcSz0 arcAl1
    (by rw [hfn11]; arc_kernel_rfl) (hlocs11.get (by simp)) $$ Hinfo0
  ihave Hpl0_11 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st11.th fr11 0 id0 ba0
    arcUnitTy arcSz0 arcAl1 hcur11 $$ Hlp0_11
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Hp2 Htok0 Htok1 Htok2 Htok Hshr Hval Hpool] Hpl0_11
  iintro %pd0 %tyd0 ⟨%hpd0, %htyd0⟩; subst pd0 tyd0
  have Hvt : (True : IProp GF) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st11.th
        (.Tuple [] arcUnitTy) (fun vr tyr => iprop(⌜vr = unitValue ∧ tyr = arcUnitTy⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st11.th [] arcUnitTy _ _ ?_
    iintro _
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st11.th $$ []; { itrivial }
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vs %hvs; subst vs; ipureintro; exact ⟨rfl, rfl⟩
  ihave Hvt1 := Hvt $$ []; · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun0 Hp1 Hp2 Htok0 Htok1 Htok2 Htok Hshr Hval Hpool] Hvt1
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
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from by arc_kernel_rfl]; exact hlocs12.perm
  iapply (last_return_entry fr12 (by rw [hst12]; simp)
    ⟨ba0, some (id0, ())⟩ unitValue id0 arcSz0 arcAl1
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] hperm12 rfl
    (by rw [hret_ty_eq]; exact arc_unit_layout) (by rw [hret_ty_eq]; exact arc_unit_wf _) (by rw [hret_ty_eq]; exact arc_unit_noSafePtrs))
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (dsimp only [stackPlace]; rw [hret_ty_eq]; iexact Hp0)
  isplitl [Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; · (ipureintro; exact ⟨by arc_kernel_rfl, arc_refShrMyCellU64_layout, rfl⟩)
      isplitl [Htok1]; · iexact Htok1
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty)
      dsimp only [stackPlace]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iunfold live_local_slot_res; iexists id2, arcSz8, arcAl8, arcU64Ty
      isplitr; · (ipureintro; exact ⟨by arc_kernel_rfl, arc_u64_layout, rfl⟩)
      isplitl [Htok2]; · iexact Htok2
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Int (Int.ofNat v_new.toNat)) arcU64Ty)
      dsimp only [stackPlace]; iexact Hp2
    · itrivial
  isplitl [Htok]; · iexact Htok
  try iunfold myCellSetU64Spec
  isplitr; · (ipureintro; rfl)
  iframe Hshr Hval Hpool Hinb

/-- Reusable step for `_dst := &(*_src)` reborrowing `&MyCell<u64>` backed by `cellShr`. -/
theorem arc_step_refDerefMyCell {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty : MiniRust.LLBC.Ty}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } .Shared) :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8)
    (_hnotWide : isUnsizedOrWideMetadataTy arcCrate sty = false)
    (hres_s : checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle ctx.κ.monoEnv true sty arcMyCellU64Ty = true)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv sty arcRefShrMyCellU64Ty = true)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (id_s : AllocId) (ba_s : Address)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v : MrValue)
    (_hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_al8 : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb8 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_d ba_d arcRefShrMyCellU64Ty arcSz8 arcAl8 -∗
    localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcRefShrMyCellU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
    cellVal γ.val v -∗
    na_own (GF := GF) pool F -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val v -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Assign { kind := .Local dst, ty := dty }
          (.Ref { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } .Shared) :: rest)
        post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hshr Hval Hpool #Hinb Hcont
  iapply last_fupd
  imod (cell_get_acc (E := ⊤) pool N pc.env pl arcMyCellU64Ty γ q v
    (hNE := @CoPset.subseteq_top _) (hNF := hNF)) $$ [Hshr Hval Hpool] with
    ⟨Hpts, HP_emp, Hpool_diff, Hclose⟩
  · iframe Hshr Hval Hpool
  imodintro
  iapply (last_assign_uninit' ?_)
  · exact ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbdl] at hplD hrlR
  rw [hbdl, hpc] at hpiD hviR
  rw [arc_placeLowers_local hplD] at hpiD; rw [arc_placeInst_local hpiD]
  obtain ⟨pt_s, pt_d, hmR, hty_s, href_d⟩ := arc_rvalueLowers_refDerefLocal hrlR
  subst hmR
  have hr_s := resolvePolyTyAllowPo_of_tyLowers_fast hres_s hty_s
  have hr_d := resolvePolyTy_of_sharedRefLowers_fast hres_d href_d
  have hmmR : mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyCellU64Ty)
      (.Ref .Immutable arcMyCellU64Pointee) := by
    cases hviR with
    | addrOf _ _ mTarget pt hpiT hrP =>
      rw [hr_d, arcRefShrMyCellU64_eq] at hrP
      have hpt := MiniRust.Ty.Ptr.inj (Except.ok.inj hrP).symm; subst pt
      cases hpiT with
      | deref _ _ mOp mTy hviO hrS =>
        rw [hr_s] at hrS
        have hmTy := (Except.ok.inj hrS).symm; subst mTy
        rw [arc_valueInst_loadLocal hviO]
  subst hmmR
  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
  have hpl_inb0 : SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
    arc_inBounds_u64_of_plus_pos (by decide) hpl_inb8 hpl_pos
  have hpl_nz : pl.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hpl_pos
  have hd_mc : iprop(live_place_pts X86_64 pc.env pl (.own 1) v arcMyCellU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl.ptr) arcRefShrMyCellU64Ty).run) @>
        langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 pc.env pl (.own 1) v arcMyCellU64Ty ∗ live_place_inbounds X86_64 pl arcSz8) }} := by
    rw [arcRefShrMyCellU64_eq]
    exact live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) NoErrPost ci.tid pc.env pl (.own 1) v arcMyCellU64Ty
      (.Ref .Immutable arcMyCellU64Pointee) arcMyCellU64Pointee arcSz8 arcAl8 rfl
      (by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl) arc_myCellU64_layout
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d
    arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_s Hpts HP_emp Hpool_diff Hclose Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Haddr : iprop(localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 ∗
      live_place_inbounds X86_64 pl arcSz8 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
      live_place_pts X86_64 pc.env pl (.own 1) v arcMyCellU64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) arcMyCellU64Ty) (.Ref .Immutable arcMyCellU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl.ptr ∧ tyr = arcRefShrMyCellU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
          live_place_pts X86_64 pc.env pl (.own 1) v arcMyCellU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _
      (.Ref .Immutable arcMyCellU64Pointee) arcMyCellU64Pointee rfl _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th _ arcMyCellU64Ty _ _ ?_
    iintro ⟨#Hlp_s', #Hinb', Hp_s, Hpts⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      arcRefShrMyCellU64Ty arcSz8 arcAl8 (.own 1) (.Ptr pl.ptr) _ hcur (hpc ▸ arc_refShrMyCellU64_wf) hd_mc $$ Hlp_s' Hp_s [Hpts]
    · iframe Hpts Hinb'
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hpts, _⟩; subst hvs htys
    iexists (.Ref .Immutable arcMyCellU64Pointee), arcMyCellU64Pointee, pl, (.own 1), v, arcMyCellU64Ty,
      arcSz8, arcAl8, (.Sized arcSz8 arcAl8), arcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, arcRefShrMyCellU64_eq, rfl,
        by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
        by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
        arc_myCellU64_layout,
        Ty.layout_eq_ret_of_layout? X86_64 arcMyCellU64Ty (.Sized arcSz8 arcAl8) arc_myCellU64_layout,
        by rw [hpl_meta]; rfl, hpl_al8⟩
    isplitl [Hpts]; · iexact Hpts
    isplitr; · iexact Hinb'
    iintro Hpts
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl (.own 1) v arcMyCellU64Ty arcSz8 arcAl8 arc_myCellU64_layout $$
      [Hpts] with ⟨%dq_al, Hpi8, Hclose_pi8⟩
    · iframe Hpts Hinb'
    iexists arcSz8, arcAl8, dq_al
    isplitr
    · ipureintro
      have hne_stk : st.th.stack ≠ [] := by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hmk_mc : (PtrType.Ref .Immutable arcMyCellU64Pointee).metaKind = .None := by
        simp [PtrType.metaKind, arcMyCellU64Pointee_layout, LayoutStrategy.metaKind]
      exact ⟨hne_stk, hpl_inb0, by rw [hmk_mc, hpl_meta]; trivial,
        by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
        by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
        arc_ptr_size_signed_inb, hpl_nz, hpl_al8, arcMyCellU64Pointee_inhabited⟩
    isplitl [Hpi8]; · iexact Hpi8
    iintro Hpi8'
    ihave Hpts := Hclose_pi8 $$ Hpi8'
    isplitr; · (ipureintro; exact ⟨rfl, arcRefShrMyCellU64_eq.symm⟩)
    iframe Hp_s Hpts
  ihave Ha1 := Haddr $$ [Hp_s Hpts]; · iframe Hlp_s Hinb Hp_s Hpts
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d HP_emp Hpool_diff Hclose Hcont] Ha1
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, Hpts⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, arc_widePtrWf, hpc ▸ arc_refShrMyCellU64_wf⟩)
  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
  isplitr
  · rw [arcRefShrMyCellU64_eq]
    unfold val_valid ptr_valid
    have hmk_mc : (PtrType.Ref .Immutable arcMyCellU64Pointee).metaKind = .None := by
      simp [PtrType.metaKind, arcMyCellU64Pointee_layout, LayoutStrategy.metaKind]
    isplitr; · (ipureintro; exact hpl_inb0)
    isplitr; · (ipureintro; rw [hmk_mc, hpl_meta]; trivial)
    dsimp only [PtrType.safePointee]; iexists arcSz8, arcAl8; ipureintro
    exact ⟨by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
      by rw [arcMyCellU64Pointee_layout, hpl_meta]; rfl,
      arc_ptr_size_signed_inb, hpl_nz, hpl_al8, arcMyCellU64Pointee_inhabited⟩
  simp only [rvalueNeedsRetag, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hsr'
  iapply last_fupd
  imod Hclose $$ [Hpts HP_emp Hpool_diff] with ⟨Hshr, Hval, Hpool⟩; · iframe Hpts HP_emp Hpool_diff
  imodintro
  irevert Hp_d; dsimp only [stackPlace]; iintro Hp_d
  iapply Hcont $$ Hp_d Hp_s Hshr Hval Hpool %st' []
  ipureintro; exact hsr'

/-- Reusable step for `Call _dst := MyCell<u64>::set(Move _src, Const c)` (`FD[6]<u64>`). -/
theorem arc_step_callMyCellSet {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty cty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {cVal : UInt64} {cInt : Int}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp,
               args := [.Move { kind := .Local src, ty := sty },
                        .Const { kind := .Integer { value := cInt, ty := .Unsigned .U64 }, ty := cty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hcInt : cInt = Int.ofNat cVal.toNat)
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp myCellSetU64Name = true)
    (hnot_c : checkCallRegularAbi arcCrate fp .C = false)
    (hres_c : checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle ctx.κ.monoEnv cty arcU64Ty = true)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcUnitTy)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcRefShrMyCellU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v_old : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_al8 : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb8 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
    cellVal γ.val (arcMyCellU64Val v_old) -∗
    na_own (GF := GF) pool F -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val (arcMyCellU64Val cVal) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular fp,
                 args := [.Move { kind := .Local src, ty := sty },
                          .Const { kind := .Integer { value := cInt, ty := .Unsigned .U64 }, ty := cty }] }
          { kind := .Local dst, ty := dty } onUnwind :: rest) post st) := by
  subst hcInt
  iintro #Hinfo_s Hun_d Hp_s Hshr Hval Hpool #Hinb Hcont
  have hset_get : pc.env.prog.functions.get myCellSetU64Name = some myCellSetU64Mfn := by rw [hpc]; arc_kernel_rfl
  have hset_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by arc_kernel_rfl : arcMonoProg.functions.get myCellSetU64Name = some myCellSetU64Mfn)
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcUnitTy ∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v_old) ∗
    na_own (GF := GF) pool F ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val (arcMyCellU64Val cVal) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcUnitTy ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_unit_wf _) arc_unit_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom myCellSetU64Name myCellSetU64Mfn hset_get)
    (myCellSetU64Spec pc pool F N pl γ q v_old cVal) P_call)
  · iintro ⟨#Hinfo_s', #Hinb', Hun_d, Hp_s, Hshr, Hval, Hpool, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = myCellSetU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hset_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hnot_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hca1; revert hca1; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      cases ca2 with
      | InPlace _ => exfalso; dsimp only [checkCallArgLowers] at hca2; cases hca2
      | ByValue pv2 =>
        dsimp only [checkCallArgLowers] at hca1 hca2; simp only [Bool.and_eq_true] at hca1
        rw [arc_placeLowers_local hca1.2] at hargs_i
        obtain ⟨pt_c, hpv2, hty_c⟩ := arc_opLowers_constInt hca2
        subst hpv2
        have hr_c := resolvePolyTy_of_tyLowers_fast hres_c hty_c
        cases hargs_i with
        | cons ha1 hrest =>
          cases hrest with
          | cons ha2 hnil =>
            cases hnil with
            | nil =>
              cases ha1 with
              | inPlace _ mp1 hpi1 =>
                cases ha2 with
                | byValue _ mv2 hvi2 =>
                  rw [arc_placeInst_local hpi1, arc_valueInst_constInt (expectedTy := arcU64Ty) hr_c rfl hvi2]
                  isplitr; · iapply (myCellSetU64_lfn_spec pc hpc hbdl TermPost hfn_dom pool F N pl γ q v_old cVal)
                  isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
                  ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8
                    (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s'
                  have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
                  let D_s := iprop(cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
                    cellVal γ.val (arcMyCellU64Val v_old) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
                  let P_arg : IProp GF := iprop(
                    localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 ∗
                    live_place_inbounds X86_64 pl arcSz8 ∗
                    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗ D_s ∗
                    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) unitValue arcUnitTy -∗
                      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
                      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
                      cellVal γ.val (arcMyCellU64Val cVal) -∗
                      na_own (GF := GF) pool F -∗
                      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
                  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ P_arg ?_)
                  · iintro ⟨#Hlp_s1, #Hinb1, Hp_s, HD_s, Hk⟩
                    iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                      (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ P_arg ?_)
                    · iintro ⟨#Hlp_s2, #Hinb2, Hp_s, HD_s, Hk⟩
                      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                        arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s2
                      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_s HD_s Hk] Hpl_s
                      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                      iexists (.Ptr pl.ptr), D_s
                      isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf,
                        cellShr_checkValueDeref TermPost ci.tid pc.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v_old)⟩)
                      isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                      isplitl [HD_s]; · iexact HD_s
                      iintro ⟨Hun_s, #Hv_s, ⟨Hshr, Hval, Hpool, _⟩⟩
                      have Hconst_arg : (emp : IProp GF) ⊢@{IProp GF}
                          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid ci.entryMask ci.entryMask st.th
                            [.ByValue (.Constant (.Int (Int.ofNat cVal.toNat)) arcU64Ty)]
                            (fun mvs => iprop(⌜mvs = [(.Int (Int.ofNat cVal.toNat), arcU64Ty)]⌝)) := by
                        refine LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ iprop(emp) ?_
                        iintro _
                        iapply larg_byValue
                        ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat cVal.toNat) arcU64Ty $$ []; { itrivial }
                        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hc
                        iintro %vc %tc ⟨%hvc, %htc⟩; subst vc tc
                        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$ [] Hnil
                        iintro %vs %hvs; subst vs; ipureintro; rfl
                      ihave Hca := Hconst_arg $$ []; { itrivial }
                      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                        [Hun_s Hshr Hval Hpool Hk] Hca
                      iintro %vs %hvs; subst vs
                      isplitr
                      · ipureintro
                        refine ⟨hpc ▸ hset_wf_vsz.1, hset_wf_vsz.2, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, ?_⟩
                        intro loc cval cty hmem_a
                        change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrMyCellU64Ty), (⟨mkName 2⟩, .Int (Int.ofNat cVal.toNat), arcU64Ty)] at hmem_a
                        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem_a
                        rcases hmem_a with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                        · exact ⟨arcRefShrMyCellU64Ty, by arc_kernel_rfl, by arc_kernel_rfl, hpc ▸ arc_refShrMyCellU64_wf⟩
                        · exact ⟨arcU64Ty, by arc_kernel_rfl, by arc_kernel_rfl, arc_u64_wf _⟩
                      isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; isplitr; { iapply arc_u64_val_valid }; itrivial)
                      isplitl [Hshr Hval Hpool]
                      · iunfold myCellSetU64Spec
                        isplitr; · (ipureintro; exact ⟨rfl, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩)
                        iframe Hshr Hval Hpool Hinb2
                      iintro %rv Hpost Hp_d %st' %hsr'
                      iunfold myCellSetU64Spec at Hpost
                      icases Hpost with ⟨%hrv, Hshr, Hval, Hpool, _⟩; subst rv
                      irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                      iapply Hk $$ Hp_d Hun_s Hshr Hval Hpool %st' []
                      ipureintro; exact hsr'
                    · dsimp only [P_arg]; iframe Hlp_s1 Hinb1 Hp_s HD_s Hk
                  · dsimp only [P_arg]; isplitr; { iexact Hlp_s }; isplitr; { iexact Hinb' }
                    isplitl [Hp_s]; · iexact Hp_s
                    isplitl [Hshr Hval Hpool]; · (dsimp only [D_s]; iframe Hshr Hval Hpool Hinb')
                    iexact Hk
  · inext; dsimp only [P_call]; iframe Hinfo_s Hinb Hun_d Hp_s Hshr Hval Hpool Hcont

/-- Reusable step for `Call _dst := MyCell<u64>::get(Move _src)` (`FD[5]<u64>`). -/
theorem arc_step_callMyCellGet {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (hk : ctx.krate = arcCrate) (hp : ctx.ptrSize = 8) (htbl : ctx.tbl = arcProgTbl)
    (hnot_packed : placePackedMinAlignAny? arcCrate { kind := .Local dst, ty := dty } = none)
    (hdir : RegularDirectCall ctx fp)
    (hcallee : checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl ctx.κ.monoEnv fp myCellGetU64Name = true)
    (hnot_c : checkCallRegularAbi arcCrate fp .C = false)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some arcU64Ty)
    (hmfn_src : ctx.mfn.locals.get ⟨mkName src⟩ = some arcRefShrMyCellU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn_fr : fr.func = ctx.mfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (id_s : AllocId) (ba_s : Address) (hget_s : fr.locals.get ⟨mkName src⟩ = some ⟨ba_s, some (id_s, ())⟩)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace) (hNF : ↑N ⊆ F)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v_cur : UInt64)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpl_pos : 0 < pl.ptr.thin_pointer.addr) (hpl_al8 : arcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hpl_inb8 : SpecInt.inBounds (pl.ptr.thin_pointer.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty -∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
    cellVal γ.val (arcMyCellU64Val v_cur) -∗
    na_own (GF := GF) pool F -∗
    live_place_inbounds X86_64 pl arcSz8 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat v_cur.toNat)) arcU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val (arcMyCellU64Val v_cur) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
          { kind := .Local dst, ty := dty } onUnwind :: rest) post st) := by
  iintro #Hinfo_s Hun_d Hp_s Hshr Hval Hpool #Hinb Hcont
  have hget_get : pc.env.prog.functions.get myCellGetU64Name = some myCellGetU64Mfn := by rw [hpc]; arc_kernel_rfl
  have hget_wf_vsz := function_wf_of_initOk arcMonoProg_initOk (by arc_kernel_rfl : arcMonoProg.functions.get myCellGetU64Name = some myCellGetU64Mfn)
  let P_call : IProp GF := iprop(
    alloc_info (T := X86_64) id_s .Stack ba_s arcSz8 arcAl8 ∗
    live_place_inbounds X86_64 pl arcSz8 ∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) arcU64Ty ∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗
    cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v_cur) ∗
    na_own (GF := GF) pool F ∗
    (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat v_cur.toNat)) arcU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
      cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
      cellVal γ.val (arcMyCellU64Val v_cur) -∗
      na_own (GF := GF) pool F -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
  iapply (last_call_lfn_local_uninit (lid := dst) rfl (hk ▸ hnot_packed)
    arcU64Ty ⟨ba_d, some (id_d, ())⟩ hmfn_dst (arc_u64_wf _) arc_u64_noSafePtrs
    ⟨fr, by rw [hst]; simp, hget_d⟩
    fp rfl hdir
    (fun callee fnName hfp hci => by
      rw [hk, hp, hbdl] at hfp; rw [hbdl, hpc, htbl] at hci
      rw [calleeInst_of_fnPtrLowers_fast hcallee hfp hci]
      exact hfn_dom myCellGetU64Name myCellGetU64Mfn hget_get)
    (myCellGetU64Spec pc pool F N pl γ q v_cur) P_call)
  · iintro ⟨#Hinfo_s', #Hinb', Hun_d, Hp_s, Hshr, Hval, Hpool, Hk⟩ %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
    rw [hk, hp, hbdl] at hfp hcargs; rw [hbdl, hpc, htbl] at hci hargs_i
    have hfn_eq : fnName = myCellGetU64Name := calleeInst_of_fnPtrLowers_fast hcallee hfp hci
    subst hfn_eq; rw [hget_get] at hfn_p; injection hfn_p with hcf; subst hcf
    have hcc_eq : cc = .Rust := by
      cases cc with | Rust => rfl | C => exfalso; rw [hk, hnot_c] at habi; cases habi
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    cases ca1 with
    | ByValue _ => exfalso; dsimp only [checkCallArgLowers] at hcargs; revert hcargs; simp [packedSubsliceInfoAny?]
    | InPlace pp1 =>
      dsimp only [checkCallArgLowers] at hcargs; simp only [Bool.and_eq_true] at hcargs
      rw [arc_placeLowers_local hcargs.2] at hargs_i
      cases hargs_i with
      | cons ha1 hnil =>
        cases hnil with
        | nil =>
          cases ha1 with
          | inPlace _ mp1 hpi1 =>
            rw [arc_placeInst_local hpi1]
            isplitr; · iapply (myCellGetU64_lfn_spec pc hpc hbdl TermPost hfn_dom pool F N pl γ q v_cur)
            isplitl [Hun_d]; · (dsimp only [stackPlace]; iexact Hun_d)
            ihave #Hlp_s := arc_localPlace_of_allocInfo fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8
              (by rw [hfn_fr]; exact hmfn_src) hget_s $$ Hinfo_s'
            have hcur : st.th.curFrame = .ret fr := by rw [hst]; exact Thread.curFrame_append_singleton ..
            let D_s := iprop(cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q ∗
              cellVal γ.val (arcMyCellU64Val v_cur) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
            let P_arg : IProp GF := iprop(
              localPlace X86_64 fr src id_s ba_s arcRefShrMyCellU64Ty arcSz8 arcAl8 ∗
              live_place_inbounds X86_64 pl arcSz8 ∗
              live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty ∗ D_s ∗
              (live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int (Int.ofNat v_cur.toNat)) arcU64Ty -∗
                live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) arcRefShrMyCellU64Ty -∗
                cellShr X86_64 pool N pc.env pl arcMyCellU64Ty γ q -∗
                cellVal γ.val (arcMyCellU64Val v_cur) -∗
                na_own (GF := GF) pool F -∗
                ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ _ _ P_arg ?_)
            · iintro ⟨#Hlp_s1, #Hinb1, Hp_s, HD_s, Hk⟩
              iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
                (F₁ := ci.entryMask) (F₂ := ci.entryMask) st.th (.Local ⟨mkName src⟩) _ P_arg ?_)
              · iintro ⟨#Hlp_s2, #Hinb2, Hp_s, HD_s, Hk⟩
                ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
                  arcRefShrMyCellU64Ty arcSz8 arcAl8 hcur $$ Hlp_s2
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_s HD_s Hk] Hpl_s
                iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
                iexists (.Ptr pl.ptr), D_s
                isplitr; · (ipureintro; exact ⟨hpc ▸ arc_refShrMyCellU64_wf,
                  cellShr_checkValueDeref TermPost ci.tid pc.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v_cur)⟩)
                isplitl [Hp_s]; · (dsimp only [stackPlace]; iexact Hp_s)
                isplitl [HD_s]; · iexact HD_s
                iintro ⟨Hun_s, #Hv_s, ⟨Hshr, Hval, Hpool, _⟩⟩
                ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
                iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) ci.tid) $$
                  [Hun_s Hshr Hval Hpool Hk] Hnil
                iintro %vs %hvs; subst hvs
                isplitr
                · ipureintro
                  refine ⟨hpc ▸ hget_wf_vsz.1, hget_wf_vsz.2, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, ?_⟩
                  intro loc cval cty hmem_a
                  change (loc, cval, cty) ∈ [(⟨mkName 1⟩, .Ptr pl.ptr, arcRefShrMyCellU64Ty)] at hmem_a
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem_a
                  rcases hmem_a with ⟨rfl, rfl, rfl⟩
                  exact ⟨arcRefShrMyCellU64Ty, by arc_kernel_rfl, by arc_kernel_rfl, hpc ▸ arc_refShrMyCellU64_wf⟩
                isplitr; · (dsimp only [listSep]; isplitr; { iexact Hv_s }; itrivial)
                isplitl [Hshr Hval Hpool]
                · iunfold myCellGetU64Spec
                  isplitr; · (ipureintro; exact ⟨rfl, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩)
                  iframe Hshr Hval Hpool Hinb2
                iintro %rv Hpost Hp_d %st' %hsr'
                iunfold myCellGetU64Spec at Hpost
                icases Hpost with ⟨%hrv, Hshr, Hval, Hpool, _⟩; subst rv
                irevert Hp_d Hun_s; dsimp only [stackPlace]; iintro Hp_d Hun_s
                iapply Hk $$ Hp_d Hun_s Hshr Hval Hpool %st' []
                ipureintro; exact hsr'
              · dsimp only [P_arg]; iframe Hlp_s1 Hinb1 Hp_s HD_s Hk
            · dsimp only [P_arg]; isplitr; { iexact Hlp_s }; isplitr; { iexact Hinb' }
              isplitl [Hp_s]; · iexact Hp_s
              isplitl [Hshr Hval Hpool]; · (dsimp only [D_s]; iframe Hshr Hval Hpool Hinb')
              iexact Hk
  · inext; dsimp only [P_call]; iframe Hinfo_s Hinb Hun_d Hp_s Hshr Hval Hpool Hcont

private def arcSbRefSty (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Ty :=
  match sb.body.statements[idx]? with
  | some (.Assign _ (.Ref { ty := sty, .. } _)) => sty
  | _ => .Never

private def arcSbCallDst (sb : MiniRust.LLBC.StructuredBody) (idx : Nat) : MiniRust.LLBC.Place :=
  match sb.body.statements[idx]? with
  | some (.Call _ dst _) => dst
  | _ => { kind := .Local 0, ty := .Never }

private abbrev arcEmptyMonoEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }

set_option Elab.async false in
private theorem cellAlias_ref3_certs :
    isUnsizedOrWideMetadataTy arcCrate (arcSbRefSty cellAliasTestSb 3) = false ∧
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle arcEmptyMonoEnv true
      (arcSbRefSty cellAliasTestSb 3) arcMyCellU64Ty = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle arcEmptyMonoEnv
      (arcSbRefSty cellAliasTestSb 3) arcRefShrMyCellU64Ty = true :=
  ⟨by arc_kernel_rfl, by arc_kernel_cbv, by arc_kernel_cbv⟩

private theorem cellAlias_ref9_certs :
    isUnsizedOrWideMetadataTy arcCrate (arcSbRefSty cellAliasTestSb 9) = false ∧
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle arcEmptyMonoEnv true (arcSbRefSty cellAliasTestSb 9) arcMyCellU64Ty = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle arcEmptyMonoEnv (arcSbRefSty cellAliasTestSb 9) arcRefShrMyCellU64Ty = true :=
  cellAlias_ref3_certs

private theorem cellAlias_ref14_certs :
    isUnsizedOrWideMetadataTy arcCrate (arcSbRefSty cellAliasTestSb 14) = false ∧
    checkAllMatchingPolyTysResolveAllowPoFast arcCrate arcProgBundle arcEmptyMonoEnv true (arcSbRefSty cellAliasTestSb 14) arcMyCellU64Ty = true ∧
    checkAllMatchingSharedRefPolyTysResolveFast arcCrate arcProgBundle arcEmptyMonoEnv (arcSbRefSty cellAliasTestSb 14) arcRefShrMyCellU64Ty = true :=
  cellAlias_ref3_certs

set_option Elab.async false in
private theorem cellAlias_call4_certs :
    placePackedMinAlignAny? arcCrate (arcSbCallDst cellAliasTestSb 4) = none ∧
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl arcEmptyMonoEnv (arcSbCallFp cellAliasTestSb 4) myCellSetU64Name = true ∧
    checkCallRegularAbi arcCrate (arcSbCallFp cellAliasTestSb 4) .C = false ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle arcEmptyMonoEnv (.Scalar (.Integer (.Unsigned .U64))) arcU64Ty = true :=
  ⟨by arc_kernel_rfl, by arc_kernel_cbv, by arc_kernel_rfl, by arc_kernel_cbv⟩

set_option Elab.async false in
private theorem cellAlias_call10_certs :
    placePackedMinAlignAny? arcCrate (arcSbCallDst cellAliasTestSb 10) = none ∧
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl arcEmptyMonoEnv (arcSbCallFp cellAliasTestSb 10) myCellSetU64Name = true ∧
    checkCallRegularAbi arcCrate (arcSbCallFp cellAliasTestSb 10) .C = false ∧
    checkAllMatchingPolyTysResolveFast arcCrate arcProgBundle arcEmptyMonoEnv (.Scalar (.Integer (.Unsigned .U64))) arcU64Ty = true :=
  ⟨by arc_kernel_rfl, by arc_kernel_cbv, by arc_kernel_rfl, cellAlias_call4_certs.2.2.2⟩

set_option Elab.async false in
private theorem cellAlias_call15_certs :
    placePackedMinAlignAny? arcCrate (arcSbCallDst cellAliasTestSb 15) = none ∧
    checkAllMatchingFnPtrsInstToFast arcCrate arcProgBundle arcProgTbl arcEmptyMonoEnv (arcSbCallFp cellAliasTestSb 15) myCellGetU64Name = true ∧
    checkCallRegularAbi arcCrate (arcSbCallFp cellAliasTestSb 15) .C = false :=
  ⟨by arc_kernel_rfl, by arc_kernel_cbv, by arc_kernel_rfl⟩

private theorem cellAlias_mfn_facts :
    cellAliasTestMfn.ret = ⟨mkName 0⟩ ∧
    cellAliasTestMfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] ∧
    cellAliasTestMfn.locals.get ⟨mkName 0⟩ = some arcU64Ty ∧
    cellAliasTestMfn.locals.get ⟨mkName 1⟩ = some arcRefShrMyCellU64Ty ∧
    cellAliasTestMfn.locals.get ⟨mkName 2⟩ = some arcRefShrMyCellU64Ty ∧
    cellAliasTestMfn.locals.get ⟨mkName 3⟩ = some arcUnitTy ∧
    cellAliasTestMfn.locals.get ⟨mkName 4⟩ = some arcRefShrMyCellU64Ty ∧
    cellAliasTestMfn.locals.get ⟨mkName 5⟩ = some arcUnitTy ∧
    cellAliasTestMfn.locals.get ⟨mkName 6⟩ = some arcRefShrMyCellU64Ty ∧
    cellAliasTestMfn.locals.get ⟨mkName 7⟩ = some arcRefShrMyCellU64Ty :=
  ⟨by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl,
   by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl, by arc_kernel_rfl⟩

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `cell_alias_test(&c, &c) -> u64` (`FD[0]`):
    splits `cellShr ... q` into two fractional shared handles `q.half + q.half` via `cellShr_half`,
    steps `x.set(10); y.set(20); x.get()`, and proves the aliased result is `20`! -/
theorem cellAliasTest_same_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (N : Namespace)
    (pl : MrPlace) (γ : CellName) (q : Qp) (v₀ : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost cellAliasTestMfn
        (cellAliasTestSameSpec (GF := GF) pc pool F N pl γ q v₀) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  obtain ⟨hmfn_ret, hmfn_args, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ := cellAlias_mfn_facts
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost cellAliasTestMfn (cellAliasTestSameSpec (GF := GF) pc0 pool F N pl γ q v₀)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 cellAliasTestFd cellAliasTestSb cellAliasTestPf cellAliasTestMfn
      arc_widePtrWf cellAliasTestFd_body cellAliasTest_progLowered cellAliasTest_inst
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (cellAliasTestSameSpec pc0 pool F N pl γ q v₀) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [cellAliasTestSameSpec]
  iintro ⟨%⟨ha_eq, hNF, hpl_al, hpl_meta, hpl_pos, hpl_al8, hpl_inb8⟩, Hshr, Hval, Hpool, #Hinb⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 2 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> try (simp at hlen_ap; done)
  let D := iprop(cellShr X86_64 pool N pc0.env pl arcMyCellU64Ty γ q ∗
    cellVal γ.val (arcMyCellU64Val v₀) ∗ na_own (GF := GF) pool F ∗ live_place_inbounds X86_64 pl arcSz8)
  have hd1 := cellShr_checkValueDeref TermPost ci.tid pc0.env pool F N hNF pl hpl_meta γ q (arcMyCellU64Val v₀)
  iexists D
  isplitr
  · ipureintro
    have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hmfn_args
    rw [hmfn_args']
    exact ⟨arcRefShrMyCellU64Ty, hl1, arc_refShrMyCellU64_wf, rfl, Or.inr hd1,
      arcRefShrMyCellU64Ty, hl2, arc_refShrMyCellU64_wf, rfl, Or.inr hd1, trivial⟩
  isplitl [Hshr Hval Hpool]; · dsimp only [D]; iframe Hshr Hval Hpool Hinb
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshr, Hval, Hpool, _⟩
  -- Split `cellShr ... q` into two independent fractional handles `q.half` and `q.half`!
  icases (cellShr_half pool N pc0.env pl arcMyCellU64Ty γ q).mp $$ Hshr with ⟨Hshrx, Hshry⟩
  have hret_ty_eq : ci.callee_ret_ty = arcU64Ty := by
    have h := ci.hret_ty; change cellAliasTestMfn.locals.get cellAliasTestMfn.ret = _ at h
    rw [hmfn_ret, hl0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_u64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hmfn_args
  irevert Hargs; rw [hmfn_args']; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, Ha₂, _⟩; iunfold live_frame_arg_pts at Ha₁ Ha₂
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨_, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  icases Ha₂ with ⟨%id2, %sz2, %al2, %cty2, %⟨_, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
  have hcty1 : cty1 = arcRefShrMyCellU64Ty := by rw [hfn0] at hfty1; exact (Option.some.inj (hl1.symm.trans hfty1)).symm
  have hcty2 : cty2 = arcRefShrMyCellU64Ty := by rw [hfn0] at hfty2; exact (Option.some.inj (hl2.symm.trans hfty2)).symm
  subst hcty1 hcty2
  rw [arc_refShrMyCellU64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rw [arc_refShrMyCellU64_layout] at hlay2; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
  rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2; subst hprov2
  irevert Hp1 Hp2; rw [arc_stackPlace_widen_eq, arc_stackPlace_widen_eq]; iintro Hp1 Hp2
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  icases stackSlotTok_extract_info id2 .Stack ba2 arcSz8 arcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := by
    change fr0.locals.entries.Perm ((cellAliasTestMfn.ret, _) :: _) at hperm0
    rw [hmfn_ret, hmfn_args] at hperm0; exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0..2] SL 0, 3, 4
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by rw [hst1]; exact hst0
  iapply (arc_step_sl 3 arcUnitTy arcSz0 arcAl1 fr0 hst1_th hfn0 hlocs0 rfl hl3 arc_unit_layout (arc_unit_wf _) rfl)
  iintro %id3 %ba3 %fr3 %st2 %⟨_, _, _, hfn3, hlocs3, hst2⟩ Htok3 Hun3 #_
  iapply (arc_step_sl 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr3 hst2 hfn3 hlocs3 rfl hl4 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id4 %ba4 %fr4 %st3 %⟨_, _, _, hfn4, hlocs4, hst3⟩ Htok4 Hun4 #Hinfo4
  -- [3] _4 := &(*_1)
  ihave #Hlp4_3 := arc_localPlace_of_allocInfo fr4 4 id4 ba4 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn4]; exact hl4) (hlocs4.get (by simp)) $$ Hinfo4
  ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr4 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn4]; exact hl1) (hlocs4.get (by simp)) $$ Hinfo1
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st3) rfl rfl rfl rfl
    cellAlias_ref3_certs.1 cellAlias_ref3_certs.2.1 cellAlias_ref3_certs.2.2
    fr4 hst3 id4 ba4 id1 ba1 pool F N hNF pl γ q.half (arcMyCellU64Val v₀) hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hlp4_3 Hlp1_3 Hun4 Hp1 Hshrx Hval Hpool Hinb
  iintro Hp4 Hp1 Hshrx Hval Hpool %st4 %hsr4
  obtain ⟨fr4', hst4', hfn4', hloc4'⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4' : MainLocals fr4'.locals _ := hloc4' ▸ hlocs4
  -- [4] Call _3 := MyCell::set(Move _4, 10) (`cVal := 10`)
  iapply (arc_step_callMyCellSet (cVal := 10) (ctx := ctx) (ci := ci) (st := st4) rfl rfl rfl rfl rfl rfl
    cellAlias_call4_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call4_certs.2.1 cellAlias_call4_certs.2.2.1 cellAlias_call4_certs.2.2.2 hfn_dom hl3 hl4
    fr4' hst4' (hfn4'.trans hfn4) id3 ba3 (hlocs4'.get (by simp)) id4 ba4 (hlocs4'.get (by simp))
    pool F N hNF pl γ q.half v₀ hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hinfo4 Hun3 Hp4 Hshrx Hval Hpool Hinb
  iintro Hp3 Hun4 Hshrx Hval Hpool %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4'
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4'
  -- [5..6] SD 4, 3
  iapply (arc_step_sd_uninit 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr5 hst5 (hfn5.trans (hfn4'.trans hfn4)) hlocs5 rfl hl4 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id4 ba4 (by simp))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4]; { iexact Hun4 }; iintro %fr6 %st6 %⟨hfn6, hlocs6, hst6⟩
  iapply (arc_step_sd_live 3 arcUnitTy arcSz0 arcAl1 fr6 hst6 hfn6 hlocs6 rfl hl3 arc_unit_layout (arc_unit_wf _) id3 ba3 unitValue (by simp))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %fr7 %st7 %⟨hfn7, hlocs7, hst7⟩
  -- [7..8] SL 5, 6
  iapply (arc_step_sl 5 arcUnitTy arcSz0 arcAl1 fr7 hst7 hfn7 hlocs7 rfl hl5 arc_unit_layout (arc_unit_wf _) rfl)
  iintro %id5 %ba5 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok5 Hun5 #_
  iapply (arc_step_sl 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr8 hst8 hfn8 hlocs8 rfl hl6 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id6 %ba6 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok6 Hun6 #Hinfo6
  -- [9] _6 := &(*_2) (using aliased handle `Hshry`)
  ihave #Hlp6_9 := arc_localPlace_of_allocInfo fr9 6 id6 ba6 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9]; exact hl6) (hlocs9.get (by simp)) $$ Hinfo6
  ihave #Hlp2_9 := arc_localPlace_of_allocInfo fr9 2 id2 ba2 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9]; exact hl2) (hlocs9.get (by simp)) $$ Hinfo2
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st9) rfl rfl rfl rfl
    cellAlias_ref9_certs.1 cellAlias_ref9_certs.2.1 cellAlias_ref9_certs.2.2
    fr9 hst9 id6 ba6 id2 ba2 pool F N hNF pl γ q.half (arcMyCellU64Val 10) hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hlp6_9 Hlp2_9 Hun6 Hp2 Hshry Hval Hpool Hinb
  iintro Hp6 Hp2 Hshry Hval Hpool %st10 %hsr10
  obtain ⟨fr10, hst10, hfn10, hloc10⟩ := arc_sameRuntime_frame hsr10 hst9
  have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9
  -- [10] Call _5 := MyCell::set(Move _6, 20) (`cVal := 20`, overwriting `10 → 20` through `y`!)
  iapply (arc_step_callMyCellSet (cVal := 20) (ctx := ctx) (ci := ci) (st := st10) rfl rfl rfl rfl rfl rfl
    cellAlias_call10_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call10_certs.2.1 cellAlias_call10_certs.2.2.1 cellAlias_call10_certs.2.2.2 hfn_dom hl5 hl6
    fr10 hst10 (hfn10.trans hfn9) id5 ba5 (hlocs10.get (by simp)) id6 ba6 (hlocs10.get (by simp))
    pool F N hNF pl γ q.half 10 hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hinfo6 Hun5 Hp6 Hshry Hval Hpool Hinb
  iintro Hp5 Hun6 Hshry Hval Hpool %st11 %hsr11
  obtain ⟨fr11, hst11, hfn11, hloc11⟩ := arc_sameRuntime_frame hsr11 hst10
  have hlocs11 : MainLocals fr11.locals _ := hloc11 ▸ hlocs10
  -- [11..12] SD 6, 5
  iapply (arc_step_sd_uninit 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr11 hst11 (hfn11.trans (hfn10.trans hfn9)) hlocs11 rfl hl6 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id6 ba6 (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hun6]; { iexact Hun6 }; iintro %fr12 %st12 %⟨hfn12, hlocs12, hst12⟩
  iapply (arc_step_sd_live 5 arcUnitTy arcSz0 arcAl1 fr12 hst12 hfn12 hlocs12 rfl hl5 arc_unit_layout (arc_unit_wf _) id5 ba5 unitValue (by simp))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }; iintro %fr13 %st13 %⟨hfn13, hlocs13, hst13⟩
  -- [13..14] SL 7; _7 := &(*_1)
  iapply (arc_step_sl 7 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr13 hst13 hfn13 hlocs13 rfl hl7 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id7 %ba7 %fr14 %st14 %⟨_, _, _, hfn14, hlocs14, hst14⟩ Htok7 Hun7 #Hinfo7
  ihave #Hlp7_14 := arc_localPlace_of_allocInfo fr14 7 id7 ba7 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn14]; exact hl7) (hlocs14.get (by simp)) $$ Hinfo7
  ihave #Hlp1_14 := arc_localPlace_of_allocInfo fr14 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn14]; exact hl1) (hlocs14.get (by simp)) $$ Hinfo1
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st14) rfl rfl rfl rfl
    cellAlias_ref14_certs.1 cellAlias_ref14_certs.2.1 cellAlias_ref14_certs.2.2
    fr14 hst14 id7 ba7 id1 ba1 pool F N hNF pl γ q.half (arcMyCellU64Val 20) hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hlp7_14 Hlp1_14 Hun7 Hp1 Hshrx Hval Hpool Hinb
  iintro Hp7 Hp1 Hshrx Hval Hpool %st15 %hsr15
  obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
  have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
  -- [15] Call _0 := MyCell::get(Move _7) (observing `20` through `x`!)
  iapply (arc_step_callMyCellGet (ctx := ctx) (ci := ci) (st := st15) rfl rfl rfl rfl rfl
    cellAlias_call15_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call15_certs.2.1 cellAlias_call15_certs.2.2 hfn_dom hl0 hl7
    fr15 hst15 (hfn15.trans hfn14) id0 ba0 (hlocs15.get (by simp)) id7 ba7 (hlocs15.get (by simp))
    pool F N hNF pl γ q.half 20 hpl_al hpl_meta hpl_pos hpl_al8 hpl_inb8) $$
    Hinfo7 Hun0 Hp7 Hshrx Hval Hpool Hinb
  iintro Hp0 Hun7 Hshrx Hval Hpool %st16 %hsr16
  obtain ⟨fr16, hst16, hfn16, hloc16⟩ := arc_sameRuntime_frame hsr16 hst15
  have hlocs16 : MainLocals fr16.locals _ := hloc16 ▸ hlocs15
  -- [16..17] SD 7; Return
  iapply (arc_step_sd_uninit 7 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr16 hst16 (hfn16.trans (hfn15.trans hfn14)) hlocs16 rfl hl7 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id7 ba7 (by simp))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hun7]; { iexact Hun7 }; iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩
  ihave Hshr := (cellShr_half pool N pc0.env pl arcMyCellU64Ty γ q).mpr $$ [Hshrx Hshry]; { iframe Hshrx Hshry }
  have hperm17 : List.Perm fr17.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]) := by
    change fr17.locals.entries.Perm ((cellAliasTestMfn.ret, _) :: _)
    rw [hmfn_ret]; exact hlocs17.perm
  iapply (last_return_entry fr17 (by rw [hst17]; simp)
    ⟨ba0, some (id0, ())⟩ (.Int 20) id0 arcSz8 arcAl8
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] hperm17 rfl
    (by rw [hret_ty_eq]; exact arc_u64_layout) (by rw [hret_ty_eq]; exact arc_u64_wf _) (by rw [hret_ty_eq]; exact arc_u64_noSafePtrs))
  isplitl [Htok0]; { iexact Htok0 }
  isplitl [Hp0]; { dsimp only [stackPlace]; rw [hret_ty_eq, show Int.ofNat (20 : UInt64).toNat = 20 from rfl]; iexact Hp0 }
  isplitl [Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; { ipureintro; exact ⟨hl1, arc_refShrMyCellU64_layout, rfl⟩ }
      isplitl [Htok1]; { iexact Htok1 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty); dsimp only [stackPlace]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iunfold live_local_slot_res; iexists id2, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; { ipureintro; exact ⟨hl2, arc_refShrMyCellU64_layout, rfl⟩ }
      isplitl [Htok2]; { iexact Htok2 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pl.ptr) arcRefShrMyCellU64Ty); dsimp only [stackPlace]; iexact Hp2
    itrivial
  isplitl [Htok]; { iexact Htok }
  try iunfold cellAliasTestSameSpec
  isplitr; { ipureintro; rfl }; iframe Hshr Hval Hpool Hinb

/-- Structured LLBC AST verification (`LAstWP` / `AstTactics`) of `cell_alias_test(&ca, &cb) -> u64` (`FD[0]`):
    with two disjoint `MyCell<u64>` instances `(Na, pla, γa)` and `(Nb, plb, γb)`,
    steps `x.set(10); y.set(20); x.get()`, and proves the non-aliased result is `10`! -/
theorem cellAliasTest_diff_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] [CellLibGS GF]
    (pc : ProgCtx X86_64) (hpc : pc.env.prog = arcMonoProg) (hbdl : pc.bundle = arcProgBundle)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (pool : NaInvPoolName) (F : CoPset) (Na Nb : Namespace)
    (pla plb : MrPlace) (γa γb : CellName) (qa qb : Qp) (va₀ vb₀ : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost cellAliasTestMfn
        (cellAliasTestDiffSpec (GF := GF) pc pool F Na Nb pla plb γa γb qa qb va₀ vb₀) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩; dsimp only at hpc hbdl
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩; dsimp only at hpc; subst hpc hbdl
  obtain ⟨hmfn_ret, hmfn_args, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ := cellAlias_mfn_facts
  let pc0 : ProgCtx X86_64 :=
    { bundle := arcProgBundle
      env := { prog := arcMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs, vtable_ptrs := v_ptrs, stdout := out, stderr := err }
      oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  change ⊢@{IProp GF} lfn_spec pc0 TermPost cellAliasTestMfn
    (cellAliasTestDiffSpec (GF := GF) pc0 pool F Na Nb pla plb γa γb qa qb va₀ vb₀)
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ arcProgTbl arcCrate 8 cellAliasTestFd cellAliasTestSb cellAliasTestPf cellAliasTestMfn
      arc_widePtrWf cellAliasTestFd_body cellAliasTest_progLowered cellAliasTest_inst
  apply (lfn_spec_of_AstFun ctx)
  refine lfn_wp_of_AstFun ctx TermPost (cellAliasTestDiffSpec pc0 pool F Na Nb pla plb γa γb qa qb va₀ vb₀) ?_
  intro ci ret_ptr arg_ptrs args hlen_ap _
  dsimp only [cellAliasTestDiffSpec]
  iintro ⟨%⟨ha_eq, hNFa, hNFb, ha_al, ha_meta, ha_pos, ha_al8, ha_inb8, hb_al, hb_meta, hb_pos, hb_al8, hb_inb8⟩,
    Hshra, Hvala, #Hinba, Hshrb, Hvalb, #Hinbb, Hpool⟩
  subst ha_eq
  have harg_cnt : ctx.sb.argCount = 2 := rfl
  rw [harg_cnt] at hlen_ap
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> try (simp at hlen_ap; done)
  let D := iprop(cellShr X86_64 pool Na pc0.env pla arcMyCellU64Ty γa qa ∗ cellVal γa.val (arcMyCellU64Val va₀) ∗
    live_place_inbounds X86_64 pla arcSz8 ∗
    cellShr X86_64 pool Nb pc0.env plb arcMyCellU64Ty γb qb ∗ cellVal γb.val (arcMyCellU64Val vb₀) ∗
    live_place_inbounds X86_64 plb arcSz8 ∗ na_own (GF := GF) pool F)
  have hd_a : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr pla.ptr) arcRefShrMyCellU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    iintro ⟨Hsa, Hva, #Hia, Hsb, Hvb, #Hib, Hp⟩
    ihave Hw := cellShr_checkValueDeref TermPost ci.tid pc0.env pool F Na hNFa pla ha_meta γa qa (arcMyCellU64Val va₀) $$ [Hsa Hva Hp]
    · iframe Hsa Hva Hp Hia
    iapply wpi_wand $$ Hw; iintro %_ ⟨Hsa, Hva, Hp, _⟩; dsimp only [D]; iframe Hsa Hva Hia Hsb Hvb Hib Hp
  have hd_b : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr plb.ptr) arcRefShrMyCellU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    iintro ⟨Hsa, Hva, #Hia, Hsb, Hvb, #Hib, Hp⟩
    ihave Hw := cellShr_checkValueDeref TermPost ci.tid pc0.env pool F Nb hNFb plb hb_meta γb qb (arcMyCellU64Val vb₀) $$ [Hsb Hvb Hp]
    · iframe Hsb Hvb Hp Hib
    iapply wpi_wand $$ Hw; iintro %_ ⟨Hsb, Hvb, Hp, _⟩; dsimp only [D]; iframe Hsa Hva Hia Hsb Hvb Hib Hp
  iexists D
  isplitr
  · ipureintro
    have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hmfn_args
    rw [hmfn_args']
    exact ⟨arcRefShrMyCellU64Ty, hl1, arc_refShrMyCellU64_wf, rfl, Or.inr hd_a,
      arcRefShrMyCellU64Ty, hl2, arc_refShrMyCellU64_wf, rfl, Or.inr hd_b, trivial⟩
  isplitl [Hshra Hvala Hshrb Hvalb Hpool]; · dsimp only [D]; iframe Hshra Hvala Hinba Hshrb Hvalb Hinbb Hpool
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret Hargs Htok ⟨Hshra, Hvala, _, Hshrb, Hvalb, _, Hpool⟩
  have hret_ty_eq : ci.callee_ret_ty = arcU64Ty := by
    have h := ci.hret_ty; change cellAliasTestMfn.locals.get cellAliasTestMfn.ret = _ at h
    rw [hmfn_ret, hl0] at h; exact (Option.some.inj h).symm
  irevert Hret; rw [hret_ty_eq]; iintro Hret; iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨hloc0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [arc_u64_layout] at hlay0; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  rcases ret_ptr with ⟨ba0, prov0⟩; dsimp only at hprov0 hloc0; subst hprov0
  irevert Hun0; rw [arc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 arcSz8 arcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hmfn_args' : ctx.mfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := hmfn_args
  irevert Hargs; rw [hmfn_args']; unfold live_frame_args_pts; simp only [List.zip_cons_cons, List.zip_nil_left, listSep]
  iintro ⟨Ha₁, Ha₂, _⟩; iunfold live_frame_arg_pts at Ha₁ Ha₂
  icases Ha₁ with ⟨%id1, %sz1, %al1, %cty1, %⟨_, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
  icases Ha₂ with ⟨%id2, %sz2, %al2, %cty2, %⟨_, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
  have hcty1 : cty1 = arcRefShrMyCellU64Ty := by rw [hfn0] at hfty1; exact (Option.some.inj (hl1.symm.trans hfty1)).symm
  have hcty2 : cty2 = arcRefShrMyCellU64Ty := by rw [hfn0] at hfty2; exact (Option.some.inj (hl2.symm.trans hfty2)).symm
  subst hcty1 hcty2
  rw [arc_refShrMyCellU64_layout] at hlay1; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay1.symm) with ⟨rfl, rfl⟩
  rw [arc_refShrMyCellU64_layout] at hlay2; rcases LayoutStrategy.Sized.inj (Option.some.inj hlay2.symm) with ⟨rfl, rfl⟩
  rcases p1 with ⟨ba1, prov1⟩; dsimp only at hprov1; subst hprov1
  rcases p2 with ⟨ba2, prov2⟩; dsimp only at hprov2; subst hprov2
  irevert Hp1 Hp2; rw [arc_stackPlace_widen_eq, arc_stackPlace_widen_eq]; iintro Hp1 Hp2
  icases stackSlotTok_extract_info id1 .Stack ba1 arcSz8 arcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
  icases stackSlotTok_extract_info id2 .Stack ba2 arcSz8 arcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
  have hlocs0 : MainLocals fr0.locals
      [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] := by
    change fr0.locals.entries.Perm ((cellAliasTestMfn.ret, _) :: _) at hperm0
    rw [hmfn_ret, hmfn_args] at hperm0; exact MainLocals.of_perm_sorted hsort0 hperm0
  ast_unfold_body
  -- [0..2] SL 0, 3, 4
  iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
  have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by rw [hst1]; exact hst0
  iapply (arc_step_sl 3 arcUnitTy arcSz0 arcAl1 fr0 hst1_th hfn0 hlocs0 rfl hl3 arc_unit_layout (arc_unit_wf _) rfl)
  iintro %id3 %ba3 %fr3 %st2 %⟨_, _, _, hfn3, hlocs3, hst2⟩ Htok3 Hun3 #_
  iapply (arc_step_sl 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr3 hst2 hfn3 hlocs3 rfl hl4 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id4 %ba4 %fr4 %st3 %⟨_, _, _, hfn4, hlocs4, hst3⟩ Htok4 Hun4 #Hinfo4
  -- [3] _4 := &(*_1)
  ihave #Hlp4_3 := arc_localPlace_of_allocInfo fr4 4 id4 ba4 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn4]; exact hl4) (hlocs4.get (by simp)) $$ Hinfo4
  ihave #Hlp1_3 := arc_localPlace_of_allocInfo fr4 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn4]; exact hl1) (hlocs4.get (by simp)) $$ Hinfo1
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st3) rfl rfl rfl rfl
    cellAlias_ref3_certs.1 cellAlias_ref3_certs.2.1 cellAlias_ref3_certs.2.2
    fr4 hst3 id4 ba4 id1 ba1 pool F Na hNFa pla γa qa (arcMyCellU64Val va₀) ha_al ha_meta ha_pos ha_al8 ha_inb8) $$
    Hlp4_3 Hlp1_3 Hun4 Hp1 Hshra Hvala Hpool Hinba
  iintro Hp4 Hp1 Hshra Hvala Hpool %st4 %hsr4
  obtain ⟨fr4', hst4', hfn4', hloc4'⟩ := arc_sameRuntime_frame hsr4 hst3
  have hlocs4' : MainLocals fr4'.locals _ := hloc4' ▸ hlocs4
  -- [4] Call _3 := MyCell::set(Move _4, 10) (`ca := 10`)
  iapply (arc_step_callMyCellSet (cVal := 10) (ctx := ctx) (ci := ci) (st := st4) rfl rfl rfl rfl rfl rfl
    cellAlias_call4_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call4_certs.2.1 cellAlias_call4_certs.2.2.1 cellAlias_call4_certs.2.2.2 hfn_dom hl3 hl4
    fr4' hst4' (hfn4'.trans hfn4) id3 ba3 (hlocs4'.get (by simp)) id4 ba4 (hlocs4'.get (by simp))
    pool F Na hNFa pla γa qa va₀ ha_al ha_meta ha_pos ha_al8 ha_inb8) $$
    Hinfo4 Hun3 Hp4 Hshra Hvala Hpool Hinba
  iintro Hp3 Hun4 Hshra Hvala Hpool %st5 %hsr5
  obtain ⟨fr5, hst5, hfn5, hloc5⟩ := arc_sameRuntime_frame hsr5 hst4'
  have hlocs5 : MainLocals fr5.locals _ := hloc5 ▸ hlocs4'
  -- [5..6] SD 4, 3
  iapply (arc_step_sd_uninit 4 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr5 hst5 (hfn5.trans (hfn4'.trans hfn4)) hlocs5 rfl hl4 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id4 ba4 (by simp))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hun4]; { iexact Hun4 }; iintro %fr6 %st6 %⟨hfn6, hlocs6, hst6⟩
  iapply (arc_step_sd_live 3 arcUnitTy arcSz0 arcAl1 fr6 hst6 hfn6 hlocs6 rfl hl3 arc_unit_layout (arc_unit_wf _) id3 ba3 unitValue (by simp))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hp3]; { iexact Hp3 }; iintro %fr7 %st7 %⟨hfn7, hlocs7, hst7⟩
  -- [7..8] SL 5, 6
  iapply (arc_step_sl 5 arcUnitTy arcSz0 arcAl1 fr7 hst7 hfn7 hlocs7 rfl hl5 arc_unit_layout (arc_unit_wf _) rfl)
  iintro %id5 %ba5 %fr8 %st8 %⟨_, _, _, hfn8, hlocs8, hst8⟩ Htok5 Hun5 #_
  iapply (arc_step_sl 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr8 hst8 hfn8 hlocs8 rfl hl6 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id6 %ba6 %fr9 %st9 %⟨_, _, _, hfn9, hlocs9, hst9⟩ Htok6 Hun6 #Hinfo6
  -- [9] _6 := &(*_2) (on disjoint `cb`)
  ihave #Hlp6_9 := arc_localPlace_of_allocInfo fr9 6 id6 ba6 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9]; exact hl6) (hlocs9.get (by simp)) $$ Hinfo6
  ihave #Hlp2_9 := arc_localPlace_of_allocInfo fr9 2 id2 ba2 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn9]; exact hl2) (hlocs9.get (by simp)) $$ Hinfo2
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st9) rfl rfl rfl rfl
    cellAlias_ref9_certs.1 cellAlias_ref9_certs.2.1 cellAlias_ref9_certs.2.2
    fr9 hst9 id6 ba6 id2 ba2 pool F Nb hNFb plb γb qb (arcMyCellU64Val vb₀) hb_al hb_meta hb_pos hb_al8 hb_inb8) $$
    Hlp6_9 Hlp2_9 Hun6 Hp2 Hshrb Hvalb Hpool Hinbb
  iintro Hp6 Hp2 Hshrb Hvalb Hpool %st10 %hsr10
  obtain ⟨fr10, hst10, hfn10, hloc10⟩ := arc_sameRuntime_frame hsr10 hst9
  have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9
  -- [10] Call _5 := MyCell::set(Move _6, 20) (`cb := 20`, leaving `ca == 10` untouched!)
  iapply (arc_step_callMyCellSet (cVal := 20) (ctx := ctx) (ci := ci) (st := st10) rfl rfl rfl rfl rfl rfl
    cellAlias_call10_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call10_certs.2.1 cellAlias_call10_certs.2.2.1 cellAlias_call10_certs.2.2.2 hfn_dom hl5 hl6
    fr10 hst10 (hfn10.trans hfn9) id5 ba5 (hlocs10.get (by simp)) id6 ba6 (hlocs10.get (by simp))
    pool F Nb hNFb plb γb qb vb₀ hb_al hb_meta hb_pos hb_al8 hb_inb8) $$
    Hinfo6 Hun5 Hp6 Hshrb Hvalb Hpool Hinbb
  iintro Hp5 Hun6 Hshrb Hvalb Hpool %st11 %hsr11
  obtain ⟨fr11, hst11, hfn11, hloc11⟩ := arc_sameRuntime_frame hsr11 hst10
  have hlocs11 : MainLocals fr11.locals _ := hloc11 ▸ hlocs10
  -- [11..12] SD 6, 5
  iapply (arc_step_sd_uninit 6 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr11 hst11 (hfn11.trans (hfn10.trans hfn9)) hlocs11 rfl hl6 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id6 ba6 (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hun6]; { iexact Hun6 }; iintro %fr12 %st12 %⟨hfn12, hlocs12, hst12⟩
  iapply (arc_step_sd_live 5 arcUnitTy arcSz0 arcAl1 fr12 hst12 hfn12 hlocs12 rfl hl5 arc_unit_layout (arc_unit_wf _) id5 ba5 unitValue (by simp))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }; iintro %fr13 %st13 %⟨hfn13, hlocs13, hst13⟩
  -- [13..14] SL 7; _7 := &(*_1)
  iapply (arc_step_sl 7 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr13 hst13 hfn13 hlocs13 rfl hl7 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf rfl)
  iintro %id7 %ba7 %fr14 %st14 %⟨_, _, _, hfn14, hlocs14, hst14⟩ Htok7 Hun7 #Hinfo7
  ihave #Hlp7_14 := arc_localPlace_of_allocInfo fr14 7 id7 ba7 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn14]; exact hl7) (hlocs14.get (by simp)) $$ Hinfo7
  ihave #Hlp1_14 := arc_localPlace_of_allocInfo fr14 1 id1 ba1 arcRefShrMyCellU64Ty arcSz8 arcAl8 (by rw [hfn14]; exact hl1) (hlocs14.get (by simp)) $$ Hinfo1
  iapply (arc_step_refDerefMyCell (ctx := ctx) (ci := ci) (st := st14) rfl rfl rfl rfl
    cellAlias_ref14_certs.1 cellAlias_ref14_certs.2.1 cellAlias_ref14_certs.2.2
    fr14 hst14 id7 ba7 id1 ba1 pool F Na hNFa pla γa qa (arcMyCellU64Val 10) ha_al ha_meta ha_pos ha_al8 ha_inb8) $$
    Hlp7_14 Hlp1_14 Hun7 Hp1 Hshra Hvala Hpool Hinba
  iintro Hp7 Hp1 Hshra Hvala Hpool %st15 %hsr15
  obtain ⟨fr15, hst15, hfn15, hloc15⟩ := arc_sameRuntime_frame hsr15 hst14
  have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
  -- [15] Call _0 := MyCell::get(Move _7) (observing `10` from `ca`!)
  iapply (arc_step_callMyCellGet (ctx := ctx) (ci := ci) (st := st15) rfl rfl rfl rfl rfl
    cellAlias_call15_certs.1 (regularDirectCall_of_funId ctx)
    cellAlias_call15_certs.2.1 cellAlias_call15_certs.2.2 hfn_dom hl0 hl7
    fr15 hst15 (hfn15.trans hfn14) id0 ba0 (hlocs15.get (by simp)) id7 ba7 (hlocs15.get (by simp))
    pool F Na hNFa pla γa qa 10 ha_al ha_meta ha_pos ha_al8 ha_inb8) $$
    Hinfo7 Hun0 Hp7 Hshra Hvala Hpool Hinba
  iintro Hp0 Hun7 Hshra Hvala Hpool %st16 %hsr16
  obtain ⟨fr16, hst16, hfn16, hloc16⟩ := arc_sameRuntime_frame hsr16 hst15
  have hlocs16 : MainLocals fr16.locals _ := hloc16 ▸ hlocs15
  -- [16..17] SD 7; Return
  iapply (arc_step_sd_uninit 7 arcRefShrMyCellU64Ty arcSz8 arcAl8 fr16 hst16 (hfn16.trans (hfn15.trans hfn14)) hlocs16 rfl hl7 arc_refShrMyCellU64_layout arc_refShrMyCellU64_wf id7 ba7 (by simp))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hun7]; { iexact Hun7 }; iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩
  have hperm17 : List.Perm fr17.locals.entries
      ((ctx.mfn.ret, ⟨ba0, some (id0, ())⟩) :: [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)]) := by
    change fr17.locals.entries.Perm ((cellAliasTestMfn.ret, _) :: _)
    rw [hmfn_ret]; exact hlocs17.perm
  iapply (last_return_entry fr17 (by rw [hst17]; simp)
    ⟨ba0, some (id0, ())⟩ (.Int 10) id0 arcSz8 arcAl8
    [(⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩)] hperm17 rfl
    (by rw [hret_ty_eq]; exact arc_u64_layout) (by rw [hret_ty_eq]; exact arc_u64_wf _) (by rw [hret_ty_eq]; exact arc_u64_noSafePtrs))
  isplitl [Htok0]; { iexact Htok0 }
  isplitl [Hp0]; { dsimp only [stackPlace]; rw [hret_ty_eq, show Int.ofNat (10 : UInt64).toNat = 10 from rfl]; iexact Hp0 }
  isplitl [Htok1 Hp1 Htok2 Hp2]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iunfold live_local_slot_res; iexists id1, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; { ipureintro; exact ⟨hl1, arc_refShrMyCellU64_layout, rfl⟩ }
      isplitl [Htok1]; { iexact Htok1 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr pla.ptr) arcRefShrMyCellU64Ty); dsimp only [stackPlace]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iunfold live_local_slot_res; iexists id2, arcSz8, arcAl8, arcRefShrMyCellU64Ty
      isplitr; { ipureintro; exact ⟨hl2, arc_refShrMyCellU64_layout, rfl⟩ }
      isplitl [Htok2]; { iexact Htok2 }
      iapply (live_place_pts_to_uninit pc0.env _ (.own 1) (.Ptr plb.ptr) arcRefShrMyCellU64Ty); dsimp only [stackPlace]; iexact Hp2
    itrivial
  isplitl [Htok]; { iexact Htok }
  try iunfold cellAliasTestDiffSpec
  isplitr; { ipureintro; rfl }
  iframe Hshra Hvala Hinba Hshrb Hvalb Hinbb Hpool

end MyCellU64AndAliasProofs

/-! ## Section 6: Closed Parameter-Free `X86_64` Machine Adequacy (`arc_verified_no_ub_panic_abort`) -/

section ClosedAdequacy

private noncomputable def arcTermPost [InvGS ArcImportedGF] [OutputGS ArcImportedGF]
    [ThreadStatusGS ArcImportedGF] [ParLockGS ArcImportedGF]
    (info : TerminationInfo) : IProp ArcImportedGF :=
  iprop(⌜info = .MachineStop ∨ info = .MemoryLeak⌝ ∗
    output_is .Stdout "114\n" ∗
    output_is .Stderr "")

private theorem arc_start_fn_eq :
    arcMonoProg.functions.get arcMonoProg.start = some (makeStartFunction mainName) := by
  arc_kernel_rfl

private theorem arc_main_fn_eq :
    arcMonoProg.functions.get mainName = some mainMfn := by arc_kernel_rfl

private theorem mainMfn_local_0 :
    mainMfn.locals.get mainMfn.ret = some MiniRust.unitTy := by arc_kernel_rfl

/-- Helper wiring `main_lfn_spec` into closed `X86_64` `RawMachineTrace` adequacy over `arcMonoProg`,
    allocating `arcStaticCacheInv` from `arcMonoProg.globals` and discharging `ArcImportedGF`. -/
theorem arc_adequacy_of_main_spec
    (hmain : ∀ {hlc : HasLC} {GF : BundledGFunctors}
      [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
      [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
      [CellLibGS GF] [ArcLibGS GF]
      (pc : ProgCtx X86_64),
      pc.env.prog = arcMonoProg →
      pc.bundle = arcProgBundle →
      ∀ (TermPost : TerminationInfo → IProp GF),
        (∀ fnName func, pc.env.prog.functions.get fnName = some func →
          ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr) →
        ⊢@{IProp GF} lfn_spec pc TermPost mainMfn (mainSpec (GF := GF) pc.env)) :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) arcMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "114\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "114\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine llbc_verified_program_no_ub_panic_abort_gen (GF := ArcImportedGF)
    arcMonoProg arcMonoProg_initOk
    (fun [InvGS ArcImportedGF] [OutputGS ArcImportedGF]
      [ThreadStatusGS ArcImportedGF] [ParLockGS ArcImportedGF] => arcTermPost)
    (fun info out err => (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "114\n" ∧ err = "")
    ?_ (fun _ _ _ h => by rcases h with ⟨rfl | rfl, _⟩ <;> simp) ?_
  · intro _ _ _ _ info out err
    iintro ⟨Ha, Htp⟩
    iunfold arcTermPost at Htp
    icases Htp with ⟨%hinfo, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "114\n" $$ Ha Hout
    ihave %h2 := output_agree .Stderr out err "" $$ Ha Herr
    imodintro; ipureintro; exact ⟨hinfo, h1.symm, h2.symm⟩
  · intro _ _ _ _ _ γt m₀ start_fn ret_ty t₀ retPtr retId
    iintro Hpool %hpost Hinit _ _ Hout Herr
    have hstart : start_fn = makeStartFunction mainName := by
      have h := hpost.start_fn_eq; rw [arc_start_fn_eq] at h; exact (Option.some.inj h).symm
    let pc : ProgCtx X86_64 :=
      { bundle := arcProgBundle
        env := m₀.toGlobalEnv
        oracleValid := by
          change OracleValid X86_64 m₀.prog arcProgBundle
          rw [hpost.prog_eq]; exact arcProgBundle_oracleValid
        polyTysWf := by
          change BundlePolyTysWf X86_64 m₀.prog arcProgBundle
          rw [hpost.prog_eq]; exact arcProgBundle_polyTysWf
        oracleExact := by
          intro d; change OracleDeclExactNonLegacy X86_64 m₀.prog arcProgBundle d
          rw [hpost.prog_eq]; exact arcProgBundle_oracleExact d
        noCycleStubs := arcProgBundle_noCycleStubs }
    ihave Hwp := threadWP_makeStartFunction_of_main_spec pc (fun info => arcTermPost info)
      arcMonoProg m₀ start_fn ret_ty t₀ retPtr retId mainName mainMfn γt
      arcMonoProg_initOk arc_widePtrWf hpost.prog_eq rfl hpost hstart arc_main_fn_eq $$ Hpool Hinit
    iapply Hwp
    iintro Hpool Hglobs Hfns _
    icases fn_init_res_extract_all_dom hpost $$ Hfns with ⟨%hdom, _⟩
    imod (arcStaticCacheInv_alloc m₀.toGlobalEnv) $$ Hglobs with #Hcache
    imodintro
    iexists mainSpec (GF := ArcImportedGF) m₀.toGlobalEnv
    isplitr; · (ipureintro; exact MainFnAbiOk.of_unit (by arc_kernel_rfl) (by arc_kernel_rfl) mainMfn_local_0)
    isplitl [Hpool]; · iexact Hpool
    isplitr
    · iapply (hmain pc hpost.prog_eq rfl (fun info => arcTermPost info)
        (fun fnName func hfn => hdom fnName func (hpost.prog_eq ▸ hfn)))
    isplitl [Hout Herr]
    · iunfold mainSpec
      isplitr; · (ipureintro; rfl)
      isplitr; · iexact Hcache
      dsimp only [Machine.toGlobalEnv]
      rw [hpost.stdout_eq, hpost.stderr_eq]
      iframe Hout Herr
    · iintro %_ Hpost
      iunfold mainSpec at Hpost
      icases Hpost with ⟨_, Hout', Herr'⟩
      irevert Hout' Herr'
      dsimp only [Machine.toGlobalEnv]
      rw [hpost.stdout_eq, hpost.stderr_eq]
      iintro Hout' Herr'
      imodintro
      isplit
      · iunfold arcTermPost
        isplitr; · (ipureintro; exact Or.inl rfl)
        iframe Hout' Herr'
      · iunfold arcTermPost
        isplitr; · (ipureintro; exact Or.inr rfl)
        iframe Hout' Herr'

end ClosedAdequacy

end LLBC.Showcases.UnsafeCellAndArcImported

