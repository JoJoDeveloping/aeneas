/-
  Copyright (c) 2026. All rights reserved.
  Released under Apache 2.0 license.
-/
import Proofs.LLBC.Showcases.BorrowsAndLoopsPolyRef
import Proofs.LLBC.RegionAbs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Showcase: Structured LLBC AST Verification of `borrows.llbc` — Part 3 (`swap_pair<u64>`, `choose_mut`, `inc_chosen`)

Companion module to `BorrowsAndLoopsPolyRef.lean` verifying:
- Section 1: Concrete instantiation `swap_pair<u64>` (`mfn 3`) from polymorphic `swapPair_lfn_spec`
- Section 2: Lifetime-returning `choose_mut<'a>` (`fd 3`, `mfn 9`) via `LAstWP` + `RegionAbs` (`liveMutRefD`)
- Section 3: `inc_chosen` (`fd 4`, `mfn 2`) via `LAstWP` + `last_call_lfn_local_uninit`
-/

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

section ConcreteSwapPairU64

def swapPairU64Spec {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (p_target : MrPlace) (vx vy : UInt64) : LFnSpec GF :=
  { Pre := fun _ args => iprop(
      ⌜args = [(.Ptr p_target.ptr, refMutPairU64Ty)] ∧
        p_target.aligned = true ∧ p_target.ptr.metadata = none ∧
        al8.isAligned p_target.ptr.thin_pointer.addr = true ∧
        SpecInt.inBounds (p_target.ptr.thin_pointer.addr + sz16.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < p_target.ptr.thin_pointer.addr⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1)
        (.Tuple [.Int (Int.ofNat vx.toNat), .Int (Int.ofNat vy.toNat)]) pairU64Ty ∗
      live_place_inbounds X86_64 p_target sz16)
    Post := fun _ rv => iprop(
      ⌜rv = unitValue⌝ ∗
      live_place_pts X86_64 pc.env p_target (.own 1)
        (.Tuple [.Int (Int.ofNat vy.toNat), .Int (Int.ofNat vx.toNat)]) pairU64Ty ∗
      live_place_inbounds X86_64 p_target sz16) }

private theorem borrows_getPolyTy0 :
    getPolyTy? borrowsBundle 0 = .ok (.TypeVar 0 0) := rfl

private theorem borrows_getPolyTy5 :
    getPolyTy? borrowsBundle 5 = .ok (.Int u64IntTy) := rfl

private theorem borrows_getPolyTy9 :
    getPolyTy? borrowsBundle 9 = .ok (.Adt 1 [0] [] [5, 7]) := rfl

private def borrows_r_u64 : ResolvedTy :=
  { ty := u64Ty, pointee := u64Pointee, isPointeeOnly := false,
    nicheTree := .none, isCycleStub := false, poTree := .plain,
    dynAssocs := [], dynAssocDestructs := [], dynAssocArgKeys := [], dynAssocValKeys := [],
    nominalKey := .int u64IntTy, rawUnpin? := none, rawUnsafeUnpin? := none }

private theorem borrows_resolvePoly_5_empty :
    MiniRust.Poly.resolvePoly? X86_64 borrowsBundle { tyArgs := [], constArgs := [], traitArgs := [] } 5 false 64 =
      .ok borrows_r_u64 := by
  unfold MiniRust.Poly.resolvePoly?
  rw [borrows_getPolyTy5]
  rfl

private def borrowsAdt1 : PolyAdtDecl := borrowsBundle.adts[1]'(by decide)

private theorem borrows_adt1_info :
    findAdt? borrowsBundle 1 = .ok borrowsAdt1 ∧
    borrowsAdt1.kind = .Struct [0, 0] ∧
    borrowsAdt1.isBox = false ∧
    (borrowsAdt1.isUnsafeCell || borrowsAdt1.isUnsafePinned) = false ∧
    adtUsesTypeVarByValue borrowsBundle borrowsAdt1 0 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem borrows_tyAppStep_5_absurd {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {κ : InstCtx X86_64 GF pc sem} {t t' : TyApp}
    (hgp5 : getPolyTy? pc.bundle 5 = .ok (.Int u64IntTy))
    (ht : t = .poly 5 [] [] []) (hs : TyAppStep κ t t') : False := by
  cases hs with
  | refMut hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | box hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | array hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | pattern hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | typeVar hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | traitType hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | adtAlias hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | adtBox hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | adtStruct hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp
  | adtEnum hgp => unfold TyApp.polyWith at ht; split at ht <;> cases ht; rw [hgp5] at hgp; cases hgp

private theorem borrows_copy_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} (hbundle : pc.bundle = borrowsBundle) :
    let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    CopyPoly κ0 5 := by
  intro κ0
  have hgp5 : getPolyTy? pc.bundle 5 = .ok (.Int u64IntTy) := by
    rw [hbundle]; exact borrows_getPolyTy5
  unfold CopyPoly TyApp.ofPoly
  dsimp only [κ0, InstCtx.empty, List.length_nil, List.range_zero, List.map_nil]
  refine CopyApp.of_closed_set κ0 (fun t => t = .poly 5 [] [] []) ?_ ?_ _ rfl
  · intro t ht; subst ht; intro rty _
    rw [hgp5]; trivial
  · intro t t' ht hs
    exact False.elim (borrows_tyAppStep_5_absurd hgp5 ht hs)

private theorem borrows_concretizes_u64_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} (hbundle : pc.bundle = borrowsBundle)
    (v : LLBCVal) (mv : MrValue) :
    let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
    concretizesPoly κ0 5 v mv =
      iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ u64IntTy.canRepresent n = true⌝) := by
  intro κ0
  have hgp5 : getPolyTy? pc.bundle 5 = .ok (.Int u64IntTy) := by
    rw [hbundle]; exact borrows_getPolyTy5
  have hres5 : κ0.resolvePoly? 5 false = .ok borrows_r_u64 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } 5 false 64 = .ok borrows_r_u64
    rw [hbundle]; exact borrows_resolvePoly_5_empty
  have hresApp : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 5) false 64 = .ok borrows_r_u64 :=
    (TyApp.resolve?_ofPoly pc κ0 5 false 64).trans hres5
  have hrl := resolveList?_ofPoly_base κ0 (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ0 (T := X86_64) (pc := pc)
  unfold concretizesPoly TyApp.ofPoly
  dsimp only [TyApp.ofPoly, κ0, InstCtx.empty, List.length_nil, List.range_zero, List.map_nil] at hresApp hrl htrs ⊢
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith_true, hresApp, hrl, htrs, hgp5]

private theorem borrows_ownNoAddr_u64_int {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} (hbundle : pc.bundle = borrowsBundle)
    (γt : LLBCThreadId) (n : Int) (hcr : u64IntTy.canRepresent n = true) :
    ⊢@{IProp GF} ownValNoAddr (InstCtx.empty : InstCtx X86_64 GF pc SemCtx.empty) γt 5 (.int n) := by
  let κ0 : InstCtx X86_64 GF pc SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} ownValNoAddr κ0 γt 5 (.int n)
  have hgp5 : getPolyTy? pc.bundle 5 = .ok (.Int u64IntTy) := by
    rw [hbundle]; exact borrows_getPolyTy5
  have hres5 : κ0.resolvePoly? 5 false = .ok borrows_r_u64 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } 5 false 64 = .ok borrows_r_u64
    rw [hbundle]; exact borrows_resolvePoly_5_empty
  have hresApp : TyApp.resolve? X86_64 pc κ0 (TyApp.ofPoly κ0 5) false 64 = .ok borrows_r_u64 :=
    (TyApp.resolve?_ofPoly pc κ0 5 false 64).trans hres5
  have hrl := resolveList?_ofPoly_base κ0 (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ0 (T := X86_64) (pc := pc)
  unfold ownValNoAddr TyApp.ofPoly
  dsimp only [TyApp.ofPoly, κ0, InstCtx.empty, List.length_nil, List.range_zero, List.map_nil] at hresApp hrl htrs ⊢
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hresApp, hrl, htrs, hgp5]
  iexists n; ipureintro; exact ⟨rfl, hcr⟩

private theorem borrows_u64_var0_concretizes {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (hbundle : pc.bundle = borrowsBundle)
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (v : LLBCVal) (mv : MrValue) :
    concretizesPoly κ 0 v mv = I.concretizes v mv := by
  have hresApp : TyApp.resolve? X86_64 pc κ (TyApp.ofPoly κ 0) false 64 = .ok rty0 :=
    (TyApp.resolve?_ofPoly pc κ 0 false 64).trans hres0
  have hrl := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0
  have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by simp [hlen0]
  unfold concretizesPoly; dsimp only [TyApp.ofPoly] at hresApp ⊢
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith_true, hresApp, hrl, htrs, hgp0, beq_self_eq_true, ↓reduceIte]
  split
  · rename_i a ha; rw [harg0] at ha; cases ha; rw [concretizesApp.eq_def]; simp only [hI0]
  · rename_i hn; rw [harg0] at hn; cases hn

private theorem borrows_u64_pair_field_conc {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    (κ : InstCtx X86_64 GF pc sem) (hbundle : pc.bundle = borrowsBundle)
    {I : SemTyInterp X86_64 GF pc} (hI0 : κ.tyArgs[0]? = some I)
    {rty0 : ResolvedTy} (hres0 : κ.resolvePoly? 0 false = .ok rty0)
    (hct : resolveConstsAndTraitsLocal X86_64 pc.bundle κ.monoEnv [] [5, 7] 63 =
      .ok ([], [.Builtin 0 [] false, .NoopDestruct])) :
    let subApps := mkAdtSubApps pc.bundle borrowsAdt1 [0] ((List.range κ.tyArgs.length).map TyApp.base)
      κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause)
    let trArgs' := buildTraitArgs pc.bundle ((List.range κ.tyArgs.length).map TyApp.base)
      κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause) [5, 7] [.Builtin 0 [] false, .NoopDestruct]
    ∀ af v mv, 0 < af →
      concretizesApp κ (TyApp.poly 0 subApps [] trArgs') v mv af = I.concretizes v mv := by
  intro subApps trArgs' af v mv _
  have hgp0 : getPolyTy? pc.bundle 0 = .ok (.TypeVar 0 0) := by rw [hbundle]; exact borrows_getPolyTy0
  have hpo_f : pc.bundle.hasPointeeOnly = false := by rw [hbundle]; rfl
  have hadt_bv : adtUsesTypeVarByValue pc.bundle borrowsAdt1 0 = true := by
    rw [hbundle]; exact borrows_adt1_info.2.2.2.2
  have hsub_eq : subApps = [TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map TyApp.base)
      κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause)] := by
    simp only [subApps, mkAdtSubApps, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
      hpo_f, Bool.false_and, Bool.and_false]; rfl
  have hrl0 := resolveList?_ofPoly_base κ (T := X86_64) (pc := pc) 64
  have htrs0 := resolveTraitArgs?_ofPoly_clause κ (T := X86_64) (pc := pc)
  have hrl_nt : TyApp.resolveList? X86_64 pc κ ((List.range κ.tyArgs.length).map TyApp.base) true 64 =
      .ok (κ.tyArgs.map (·.resolvedTy)) := hrl0
  have htrs_nt : TyApp.resolveTraitArgs? X86_64 pc κ ((List.range κ.traitArgs.length).map (@TraitArg.clause TyApp)) =
      .ok (κ.traitArgs.map (·.resolvedRef)) := htrs0
  have hpo_I : I.resolvedTy.isPointeeOnly = false := by
    have hmap' : κ.monoEnv.tyArgs[0]? = some I.resolvedTy := by dsimp only [InstCtx.monoEnv]; simp [hI0]
    have hres0' := hres0
    unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres0'
    rw [hgp0] at hres0'; dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hres0'
    rw [hmap'] at hres0'; dsimp only at hres0'
    cases hpo : I.resolvedTy.isPointeeOnly
    · rfl
    · simp [hpo, throw, throwThe, MonadExceptOf.throw] at hres0'
  have hnt_res : ∃ r_nt, TyApp.resolve? X86_64 pc κ
      (TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
        ((List.range κ.traitArgs.length).map TraitArg.clause)) true 64 = .ok r_nt ∧
      r_nt.ty = I.resolvedTy.ty ∧ r_nt.pointee = I.resolvedTy.pointee ∧ r_nt.isPointeeOnly = false := by
    have hmap : (κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    unfold TyApp.resolve?; rw [hrl_nt, htrs_nt]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  rcases hnt_res with ⟨r_nt, hr_nt_res, hr_nt_ty, hr_nt_pt, hr_nt_po⟩
  have hrl_sub : TyApp.resolveList? X86_64 pc κ subApps true 64 = .ok [r_nt] := by
    rw [hsub_eq]; simp only [TyApp.resolveList?, hr_nt_res]; rfl
  have htrs_sub : TyApp.resolveTraitArgs? X86_64 pc κ trArgs' = .ok [.Builtin 0 [] false, .NoopDestruct] := by
    have hct'' : resolveConstsAndTraits X86_64 pc.bundle
        { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
          traitArgs := κ.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 =
        .ok ([], [.Builtin 0 [] false, .NoopDestruct]) := hct
    exact resolveTraitArgs?_buildTraitArgs κ htrs0 hct''
  have hresF : ∃ rtyF, TyApp.resolve? X86_64 pc κ (TyApp.poly 0 subApps [] trArgs') false 64 = .ok rtyF := by
    unfold TyApp.resolve?; rw [hrl_sub, htrs_sub]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    simp only [List.getElem?_cons_zero, hr_nt_po, bne_self_eq_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨rtyF, hresF⟩ := hresF
  have hinner_res : ∃ rtyI, TyApp.resolve? X86_64 pc κ
      (TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map TyApp.base) κ.constArgs
        ((List.range κ.traitArgs.length).map TraitArg.clause)) false 64 = .ok rtyI := by
    have hmap : (κ.tyArgs.map (·.resolvedTy))[0]? = some I.resolvedTy := by simp [hI0]
    unfold TyApp.resolve?; rw [hrl_nt, htrs_nt]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]
    unfold MiniRust.Poly.resolvePoly?
    rw [hgp0]; dsimp only [bind, Except.bind, Pure.pure, Except.pure]; rw [hmap]; dsimp only
    simp only [hpo_I, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨rtyI, hinner_res⟩ := hinner_res
  have hsub0 : subApps[0]? = some (TyApp.polyNoTrees 0 ((List.range κ.tyArgs.length).map TyApp.base)
      κ.constArgs ((List.range κ.traitArgs.length).map TraitArg.clause)) := by rw [hsub_eq]; rfl
  have hlen0 : 0 < κ.tyArgs.length := (List.getElem?_eq_some_iff.mp hI0).1
  have harg0 : ((List.range κ.tyArgs.length).map TyApp.base)[0]? = some (.base 0) := by simp [hlen0]
  rw [concretizesApp_poly]; unfold concretizesPolyApp
  simp only [TyApp.polyWith_true, hresF, hrl_sub, htrs_sub, hgp0, beq_self_eq_true, ↓reduceIte]
  split
  · rename_i a ha; rw [hsub0] at ha; cases ha
    rw [concretizesApp_polyNoTrees]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_false, hinner_res, hrl_nt, htrs_nt, hgp0, beq_self_eq_true, ↓reduceIte]
    split
    · rename_i a' ha'; rw [harg0] at ha'; cases ha'; rw [concretizesApp.eq_def]; simp only [hI0]
    · rename_i hn'; rw [harg0] at hn'; cases hn'
  · rename_i hn; rw [hsub0] at hn; cases hn

private theorem borrows_u64_val_valid_pair {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) {off0 off1 : Offset} {ty0 : MiniRust.Ty}
    {head : TupleHeadLayout} {pairTy : MiniRust.Ty}
    (htup : pairTy = .Tuple [(off0, ty0), (off1, ty0)] head none) (mv0 mv1 : MrValue) :
    val_valid X86_64 env mv0 ty0 -∗ val_valid X86_64 env mv1 ty0 -∗
    (val_valid X86_64 env (.Tuple [mv0, mv1]) pairTy : IProp GF) := by
  rw [htup]
  have hvv : val_valid (GF := GF) X86_64 env (.Tuple [mv0, mv1]) (.Tuple [(off0, ty0), (off1, ty0)] head none) =
      iprop(⌜SpecList.len [mv0, mv1] = SpecList.len [(off0, ty0), (off1, ty0)]⌝ ∗
        val_valid X86_64 env mv0 ty0 ∗ val_valid X86_64 env mv1 ty0 ∗ emp) := by
    rw [val_valid.eq_def]
    simp only [tuple_fields_valid]
  rw [hvv]
  iintro H0 H1
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  iempintro

/-- Concrete `u64` instantiation of polymorphic `swapPair_lfn_spec` verifying `swap_pair<u64>` (`mfn 3`). -/
theorem swapPairU64_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64)
    (hFuel : BundleFuelStable X86_64 pc.bundle)
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (p_target : MrPlace) (vx vy : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost swapPairU64Mfn (swapPairU64Spec pc p_target vx vy) := by
  let sem : SemCtx X86_64 GF pc := SemCtx.empty
  let κ0 : InstCtx X86_64 GF pc sem := InstCtx.empty
  have hsem1 : sem.adtEnv 1 = none := rfl
  have hres5_κ0 : κ0.resolvePoly? 5 false = .ok borrows_r_u64 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] } 5 false 64 = .ok borrows_r_u64
    rw [hbundle]; exact borrows_resolvePoly_5_empty
  have hgp5 : getPolyTy? pc.bundle 5 = .ok (.Int u64IntTy) := by
    rw [hbundle]; exact borrows_getPolyTy5
  have hsh5 : ∀ pty ∈ ([5] : List PolyTyId), ShareablePoly κ0 pty := by
    intro pty hp
    simp only [List.mem_singleton] at hp; subst hp
    unfold ShareablePoly TyApp.ofPoly
    dsimp only [κ0, InstCtx.empty, List.length_nil, List.range_zero, List.map_nil]
    refine ShareableApp.of_closed_set κ0 (fun t => t = .poly 5 [] [] []) ?_ ?_ _ rfl
    · intro t ht; subst ht; intro rty _
      rw [hgp5]; trivial
    · intro t t' ht hs
      exact False.elim (borrows_tyAppStep_5_absurd hgp5 ht hs)
  have hresList : ([5] : List PolyTyId).mapM (fun pty => κ0.resolvePoly? pty false 64) = .ok [borrows_r_u64] := by
    rw [List.mapM_cons, List.mapM_nil]; change Except.bind (κ0.resolvePoly? 5 false) _ = _; rw [hres5_κ0]; rfl
  let tr0 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.ofRef (.Builtin 0 [] false)
      (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
      (by simp [LLBC.Poly.TraitRefAllTy])
  let tr1 : TraitClauseSpec X86_64 GF pc :=
    TraitClauseSpec.ofRef (.Impl 0 [] [] [])
      (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
      (by simp [LLBC.Poly.TraitRefAllTy])
  let tr2 : TraitClauseSpec X86_64 GF pc := TraitClauseSpec.noopDestruct
  let κ_u64 : InstCtx X86_64 GF pc sem :=
    buildCalleeInstCtx hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 [5] [borrows_r_u64] hresList hsh5 [] [tr0, tr1, tr2]
  have hmono_u64 : κ_u64.monoEnv =
      { tyArgs := [borrows_r_u64], constArgs := [],
        traitArgs := [.Builtin 0 [] false, .Impl 0 [] [] [], .NoopDestruct] } := by
    dsimp only [κ_u64]
    rw [buildCalleeInstCtx_monoEnv]
    rfl
  have htyLen_u64 : κ_u64.tyArgs.length = 1 :=
    buildCalleeInstCtx_htyLen hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 [5] [borrows_r_u64] hresList hsh5 [] [tr0, tr1, tr2]
  let I_u64 := κ_u64.tyArgs[0]'(by omega)
  have hI0 : κ_u64.tyArgs[0]? = some I_u64 :=
    List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩
  obtain ⟨pty_0, rty_0, h1_0, hsh_0, hpty_eq, hI_eq⟩ :=
    buildCalleeInstCtx_tyArgs_getElem? hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 [5] [borrows_r_u64] hresList hsh5 [] [tr0, tr1, tr2] 0 I_u64 hI0
  have hpty_5 : pty_0 = 5 := Option.some.inj hpty_eq.symm
  subst hpty_5
  have hI_u64_def : I_u64 = evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 h1_0 hsh_0 := hI_eq
  have hrty0_eq : rty_0 = borrows_r_u64 := by
    change κ0.resolvePoly? 5 false = .ok rty_0 at h1_0
    rw [hres5_κ0] at h1_0; cases h1_0; rfl
  have hCopy_u64 : IsCopyInterp I_u64 := by
    rw [hI_u64_def]
    exact CopyPoly.isCopyInterp_evalPolyTySem hFuel SemCtxPredsWf.empty SemCtxOwnValWf.empty SemCtxShareWf.empty
      κ0 h1_0 hsh_0 (borrows_copy_u64 hbundle)
  have hSized_u64 : I_u64.resolvedTy.pointee.layout.isSized = true := by
    rw [hI_u64_def, evalPolyTySem_resolvedTy, hrty0_eq]; rfl
  have hfree_u64 : I_u64.resolvedTy.pointee.freeze = true := by
    rw [hI_u64_def, evalPolyTySem_resolvedTy, hrty0_eq]; rfl
  have hnsp_u64 : I_u64.resolvedTy.ty.hasNoSafePtrs = true := by
    rw [hI_u64_def, evalPolyTySem_resolvedTy, hrty0_eq]; exact borrows_u64_noSafePtrs
  have hstd_u64 : StandardFunInst X86_64 pc.bundle pc.env.prog borrowsTbl swapPairPf κ_u64.monoEnv swapPairU64Mfn := by
    rw [hbundle, hprog, hmono_u64]
    last_prove_inst
  let swapPairU64Env : MonoEnv :=
    { tyArgs := [borrows_r_u64], constArgs := [],
      traitArgs := [.Builtin 0 [] false, .Impl 0 [] [] [], .NoopDestruct] }
  have hct_u64 : resolveConstsAndTraitsLocal X86_64 pc.bundle κ_u64.monoEnv [] [5, 7] 63 =
      .ok ([], [.Builtin 0 [] false, .NoopDestruct]) := by
    rw [hbundle, hmono_u64]; cbv
  have hres9_u64_ex : ∃ rty9, κ_u64.resolvePoly? 9 false = .ok rty9 ∧
      rty9.ty = pairU64Ty ∧ rty9.pointee = pairU64Pointee := by
    change ∃ rty9, MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_u64.monoEnv 9 false 64 = .ok rty9 ∧ _
    rw [hbundle, hmono_u64]
    have hty : (MiniRust.Poly.resolvePoly? X86_64 borrowsBundle swapPairU64Env 9 false 64).map (·.ty) =
        .ok pairU64Ty := by cbv
    have hpt : (MiniRust.Poly.resolvePoly? X86_64 borrowsBundle swapPairU64Env 9 false 64).map (·.pointee) =
        .ok pairU64Pointee := by cbv
    generalize MiniRust.Poly.resolvePoly? X86_64 borrowsBundle swapPairU64Env 9 false 64 = res at hty hpt ⊢
    cases res with
    | error _ => cases hty
    | ok r => exact ⟨r, rfl, Except.ok.inj hty, Except.ok.inj hpt⟩
  rcases hres9_u64_ex with ⟨rty9, hres9_u64, hrty9_ty, hrty9_pt⟩
  have hres10_u64_ex : ∃ rty10, κ_u64.resolvePoly? 10 false = .ok rty10 ∧ rty10.ty = refMutPairU64Ty := by
    change ∃ rty10, MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_u64.monoEnv 10 false 64 = .ok rty10 ∧ _
    rw [hbundle, hmono_u64]
    have hty : (MiniRust.Poly.resolvePoly? X86_64 borrowsBundle swapPairU64Env 10 false 64).map (·.ty) =
        .ok refMutPairU64Ty := by cbv
    generalize MiniRust.Poly.resolvePoly? X86_64 borrowsBundle swapPairU64Env 10 false 64 = res at hty ⊢
    cases res with
    | error _ => cases hty
    | ok r => exact ⟨r, rfl, Except.ok.inj hty⟩
  rcases hres10_u64_ex with ⟨rty10, hres10_u64, hrty10_ty⟩
  have hgp9 : getPolyTy? pc.bundle 9 = .ok (.Adt 1 [0] [] [5, 7]) := by
    rw [hbundle]; exact borrows_getPolyTy9
  have hres0_u64 : κ_u64.resolvePoly? 0 false = .ok borrows_r_u64 := by
    change MiniRust.Poly.resolvePoly? X86_64 pc.bundle κ_u64.monoEnv 0 false 64 = .ok borrows_r_u64
    rw [hbundle, hmono_u64]; unfold MiniRust.Poly.resolvePoly?; rw [borrows_getPolyTy0]; rfl
  have hI_ty : I_u64.resolvedTy.ty = u64Ty := by
    rw [hI_u64_def, evalPolyTySem_resolvedTy, hrty0_eq]; rfl
  have htup9 : rty9.ty = .Tuple [({ raw := 0 }, I_u64.resolvedTy.ty), (sz8, I_u64.resolvedTy.ty)]
      { «end» := sz16, align := al8, packed_align := none } none := by
    rw [hrty9_ty, hI_ty]; rfl
  let Guard : MrPlace → LLBCVal → LLBCVal → IProp GF := fun p v0 v1 => iprop(
    ⌜p = p_target ∧ v0 = .int (Int.ofNat vx.toNat) ∧ v1 = .int (Int.ofNat vy.toNat)⌝ ∗
    live_place_inbounds X86_64 p_target sz16)
  have hspec_poly : ⊢@{IProp GF} lfn_spec pc TermPost swapPairU64Mfn (swapPairSpec pc sem κ_u64 Guard) := by
    unfold lfn_spec
    imodintro
    exact swapPair_lfn_spec (o := borrowsBundle.oracle) pc sem hFuel SemCtxOwnValWf.empty hbundle hsem1 κ_u64
      (by rw [hbundle]; rfl) hI0 hCopy_u64 hSized_u64 hfree_u64 hnsp_u64 hstd_u64 TermPost Guard
  istart
  iapply (lfn_spec_mono pc TermPost swapPairU64Mfn
    (swapPairSpec pc sem κ_u64 Guard) (swapPairU64Spec pc p_target vx vy))
  · iintro %γt %args Hpre
    iunfold swapPairU64Spec at Hpre
    icases Hpre with ⟨%⟨hargs, hal_a, hal_m, hal_al, hinb, hpos⟩, Hpts, #Hinb⟩
    iunfold swapPairSpec
    iexists p_target, (.int (Int.ofNat vx.toNat)), (.int (Int.ofNat vy.toNat)),
      (.Tuple [.Int (Int.ofNat vx.toNat), .Int (Int.ofNat vy.toNat)]), rty9, rty10, sz16, al8
    have hpt9_sz : rty9.pointee.layout = .Sized sz16 al8 := by rw [hrty9_pt]; rfl
    isplitr
    · ipureintro
      refine ⟨hres9_u64, hres10_u64, hpt9_sz, ?_, hal_a, hal_m, hal_al, hinb, hpos,
        (fun h => by cases h), (fun h => by cases h), rfl, rfl, rfl, rfl,
        by simp [LLBCVal.hasNoOuterUnsafeCell], by simp [LLBCVal.hasNoOuterUnsafeCell]⟩
      rw [hargs, hrty10_ty]
    isplitl [Hpts]; · rw [hrty9_ty]; iexact Hpts
    isplitr; · iexact Hinb
    isplitr
    · iapply (borrows_pair_concretizes_intro (o := borrowsBundle.oracle) κ_u64 hbundle hsem1 hgp9 hI0 hres0_u64 hres9_u64 htup9 hct_u64
        (.int (Int.ofNat vx.toNat)) (.int (Int.ofNat vy.toNat))
        (.Int (Int.ofNat vx.toNat)) (.Int (Int.ofNat vy.toNat)))
      · rw [borrows_u64_var0_concretizes κ_u64 hbundle hI0 hres0_u64, hI_u64_def]
        dsimp only [κ0]
        simp only [evalPolyTySem_concretizes, borrows_concretizes_u64_int hbundle]
        iexists (Int.ofNat vx.toNat)
        ipureintro; exact ⟨rfl, rfl, borrows_u64_canRepresent_uint64 vx⟩
      · rw [borrows_u64_var0_concretizes κ_u64 hbundle hI0 hres0_u64, hI_u64_def]
        dsimp only [κ0]
        simp only [evalPolyTySem_concretizes, borrows_concretizes_u64_int hbundle]
        iexists (Int.ofNat vy.toNat)
        ipureintro; exact ⟨rfl, rfl, borrows_u64_canRepresent_uint64 vy⟩
      · rw [htup9]
        iapply (borrows_u64_val_valid_pair pc.env rfl)
        · rw [hI_ty]; iapply (borrows_val_valid_u64 pc.env vx)
        · rw [hI_ty]; iapply (borrows_val_valid_u64 pc.env vy)
    isplitr
    · iapply (borrows_pair_ownNoAddr_intro (o := borrowsBundle.oracle) κ_u64 hbundle hsem1 hgp9 hI0 hres0_u64 hres9_u64 htup9 hct_u64
        γt (fun h => by cases h) rfl (fun h => by cases h) rfl)
      · rw [hI_u64_def]; dsimp only [κ0]; simp only [evalPolyTySem_ownNoAddr]
        iapply (borrows_ownNoAddr_u64_int hbundle γt (Int.ofNat vx.toNat) (borrows_u64_canRepresent_uint64 vx))
      · rw [hI_u64_def]; dsimp only [κ0]; simp only [evalPolyTySem_ownNoAddr]
        iapply (borrows_ownNoAddr_u64_int hbundle γt (Int.ofNat vy.toNat) (borrows_u64_canRepresent_uint64 vy))
    · isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      · iexact Hinb
  · iintro %γt %rv Hpost
    iunfold swapPairSpec at Hpost
    icases Hpost with ⟨%p', %v0', %v1', %mv', %rty9', %sz9', %⟨hrv, hres9'⟩, Hpts', _, Hconc', _, %⟨hp_eq, hv0_eq, hv1_eq⟩, #Hinb16⟩
    subst hp_eq hv0_eq hv1_eq
    have hr9'_eq : rty9' = rty9 := by rw [hres9_u64] at hres9'; cases hres9'; rfl
    have hf_conc := borrows_u64_pair_field_conc κ_u64 hbundle hI0 hres0_u64 hct_u64
    have hrl0 := resolveList?_ofPoly_base κ_u64 (T := X86_64) (pc := pc) 64
    have htrs0 := resolveTraitArgs?_ofPoly_clause κ_u64 (T := X86_64) (pc := pc)
    have hres9_app : TyApp.resolve? X86_64 pc κ_u64 (TyApp.ofPoly κ_u64 9) false 64 = .ok rty9 :=
      (TyApp.resolve?_ofPoly pc κ_u64 9 false 64).trans hres9_u64
    have hadt1' : findAdt? pc.bundle 1 = .ok borrowsAdt1 := by rw [hbundle]; exact borrows_adt1_info.1
    have hct_app : resolveConstsAndTraits X86_64 pc.bundle
        { tyArgs := κ_u64.tyArgs.map (·.resolvedTy), constArgs := κ_u64.constArgs,
          traitArgs := κ_u64.traitArgs.map (·.resolvedRef) } [] [5, 7] 63 =
        .ok ([], [.Builtin 0 [] false, .NoopDestruct]) := hct_u64
    have hmv_unfold : ∀ mv0 mv1 : MrValue,
        concretizesPoly κ_u64 9 (.tuple [.int (Int.ofNat vy.toNat), .int (Int.ofNat vx.toNat)]) (.Tuple [mv0, mv1]) =
          iprop(⌜True ∧ True⌝ ∗
            ((I_u64.concretizes (.int (Int.ofNat vy.toNat)) mv0 ∗
              (I_u64.concretizes (.int (Int.ofNat vx.toNat)) mv1 ∗ emp)) ∗
              val_valid X86_64 pc.env (.Tuple [mv0, mv1]) rty9.ty)) := by
      intro mv0 mv1
      unfold concretizesPoly TyApp.ofPoly
      dsimp only [TyApp.ofPoly] at hres9_app
      rw [concretizesApp_poly]; unfold concretizesPolyApp
      simp only [TyApp.polyWith_true, hres9_app, hrl0, htrs0, hgp9, hadt1', hct_app, hsem1,
        borrows_adt1_info.2.2.1, borrows_adt1_info.2.2.2.1, borrows_adt1_info.2.1, htup9,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
        List.map_cons, List.map_nil]
      have hnil : concretizesList κ_u64 64 [] [] [] = iprop(emp) := by rw [concretizesList.eq_def]
      rw [concretizesList.eq_2, concretizesList.eq_2, hnil]
      rw [hf_conc 64 _ mv0 (by omega), hf_conc 64 _ mv1 (by omega)]
    have hmv_ne : ∀ mvs : List MrValue, mvs.length ≠ 2 →
        concretizesPoly κ_u64 9 (.tuple [.int (Int.ofNat vy.toNat), .int (Int.ofNat vx.toNat)]) (.Tuple mvs) ⊢@{IProp GF}
          ⌜False⌝ := by
      intro mvs hne
      unfold concretizesPoly TyApp.ofPoly
      dsimp only [TyApp.ofPoly] at hres9_app
      rw [concretizesApp_poly]; unfold concretizesPolyApp
      simp only [TyApp.polyWith_true, hres9_app, hrl0, htrs0, hgp9, hadt1', hct_app, hsem1,
        borrows_adt1_info.2.2.1, borrows_adt1_info.2.2.2.1, borrows_adt1_info.2.1, htup9,
        Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%⟨_, hlen⟩, _⟩
      ipureintro
      exact hne hlen
    have hmv_other : ∀ mv_o : MrValue, (∀ mvs, mv_o ≠ .Tuple mvs) →
        concretizesPoly κ_u64 9 (.tuple [.int (Int.ofNat vy.toNat), .int (Int.ofNat vx.toNat)]) mv_o =
          iprop(⌜False⌝) := by
      intro mv_o hno
      unfold concretizesPoly TyApp.ofPoly
      dsimp only [TyApp.ofPoly] at hres9_app
      rw [concretizesApp_poly]; unfold concretizesPolyApp
      simp only [TyApp.polyWith_true, hres9_app, hrl0, htrs0, hgp9, hadt1', hct_app, hsem1,
        borrows_adt1_info.2.2.1, borrows_adt1_info.2.2.2.1, borrows_adt1_info.2.1, htup9,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      cases mv_o with
      | Tuple mvs => exact (hno mvs rfl).elim
      | _ => rfl
    cases mv' with
    | Tuple mvs =>
      cases mvs with
      | cons mv0 rest =>
        cases rest with
        | cons mv1 rest' =>
          cases rest' with
          | nil =>
            irevert Hconc'
            rw [hmv_unfold mv0 mv1]
            iintro ⟨_, ⟨Hc0, Hc1, _⟩, _⟩
            irevert Hc0 Hc1
            rw [hI_u64_def]
            dsimp only [κ0]
            simp only [evalPolyTySem_concretizes, borrows_concretizes_u64_int hbundle]
            iintro ⟨%n0, %⟨hn0, hmv0, _⟩⟩ ⟨%n1, %⟨hn1, hmv1, _⟩⟩
            injection hn0 with hn0'; injection hn1 with hn1'
            subst hn0' hn1' hmv0 hmv1
            iunfold swapPairU64Spec
            isplitr; · ipureintro; exact hrv
            rw [hr9'_eq, hrty9_ty]
            iframe Hpts' Hinb16
          | cons _ _ =>
            ihave %hf := hmv_ne _ (by simp) $$ Hconc'; exact False.elim hf
        | nil =>
          ihave %hf := hmv_ne _ (by simp) $$ Hconc'; exact False.elim hf
      | nil =>
        ihave %hf := hmv_ne _ (by simp) $$ Hconc'; exact False.elim hf
    | _ =>
      irevert Hconc'
      rw [hmv_other _ (fun _ h => by cases h)]
      iintro %hf
      exact False.elim hf
  · iapply hspec_poly

end ConcreteSwapPairU64

/-! ## Section 2: Shared AST Lowering & Borrow-Reborrowing Step Helpers -/

section SharedAstSteps

@[reducible] def llbcU64 : MiniRust.LLBC.Ty :=
  .Scalar (.Integer (.Unsigned .U64))

@[reducible] def llbcBool : MiniRust.LLBC.Ty :=
  .Scalar .Bool

@[reducible] def llbcLocalU64 (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcU64 }

@[reducible] def llbcLocalBool (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcBool }

@[reducible] def llbcRefMutU64 (n : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Ref llbcU64 .Mut reg }

@[reducible] def llbcDerefLocalU64 (r : Nat) (rk : MiniRust.LLBC.RefKind)
    (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection { kind := .Local r, ty := .Ref llbcU64 rk reg } .Deref, ty := llbcU64 }

@[reducible] def llbcUnitRef : MiniRust.LLBC.TypeDeclRef :=
  { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }

@[reducible] def llbcUnitPlace (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Adt llbcUnitRef }

theorem borrows_tyLowers_bool {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle llbcBool pt) :
    pt = 6 := by
  dsimp only [TyLowers, checkTyLowers] at h
  unfold checkTyLowersAux at h
  rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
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
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none := Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_resolvePolyTy_bool (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 6 = .ok .Bool := rfl

theorem borrows_inBounds_u64_add_le {ba a b : Int}
    (hba : 0 < ba) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hinb : SpecInt.inBounds (ba + b) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds (ba + a) .Unsigned (Target.ptrSize X86_64) = true := by
  have hptr8 : Target.ptrSize X86_64 = { raw := 8 } := rfl
  rw [hptr8] at hinb ⊢
  unfold SpecInt.inBounds SpecInt.bringInBounds Size.isZero at hinb ⊢
  simp only [beq_iff_eq, Bool.and_eq_true] at hinb ⊢
  refine ⟨hinb.1, ?_⟩
  by_cases hlt : ba + b < Int.ofNat (2 ^ (8 * 8))
  · exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · have hge : Int.ofNat (2 ^ (8 * 8)) ≤ ba + b := by omega
    have hlt1 : (ba + b).emod (Int.ofNat (2 ^ (8 * 8))) < Int.ofNat (2 ^ (8 * 8)) :=
      Int.emod_lt_of_pos _ (by decide)
    omega

theorem borrows_rvalueLowers_refDeref {src : Nat} {regSrc regDst : MiniRust.LLBC.Region}
    {bk : MiniRust.LLBC.BorrowKind} {mR : PolyValueExpr}
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    (hr : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Ref (llbcDerefLocalU64 src .Mut regSrc) bk) (.Ref llbcU64 .Mut regDst) mR) :
    mR = .AddrOf (.Deref (.Load (.Local src)) 5) 7 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hr
  cases mR with
  | AddrOf mp pt =>
    dsimp only [checkRvalueLowers] at hr
    rcases hbk with rfl | rfl <;> (
      simp only [Bool.and_eq_true] at hr
      obtain ⟨pt', rfl, hpt_ty⟩ := borrows_placeLowers_derefLocal hr.1
      rw [borrows_tyLowers_u64 hpt_ty]
      have hpt7 : pt = 7 := by
        have h2 := hr.2
        rcases pt with _ | _ | _ | _ | _ | _ | _ | _ | k
        · cases h2
        · cases h2
        · cases h2
        · cases h2
        · cases h2
        · cases h2
        · cases h2
        · rfl
        · cases k with
          | zero => cases h2
          | succ k =>
            cases k with
            | zero => cases h2
            | succ k =>
              cases k with
              | zero => cases h2
              | succ k =>
                cases k with
                | zero => cases h2
                | succ k =>
                  cases k with
                  | zero => cases h2
                  | succ k =>
                    cases k with
                    | zero => cases h2
                    | succ k =>
                      cases k with
                      | zero => cases h2
                      | succ k =>
                        cases k with
                        | zero => cases h2
                        | succ k =>
                          cases k with
                          | zero => cases h2
                          | succ k =>
                            cases k with
                            | zero => cases h2
                            | succ k =>
                              cases k with
                              | zero => cases h2
                              | succ k =>
                                cases k with
                                | zero => cases h2
                                | succ k =>
                                  cases k with
                                  | zero => cases h2
                                  | succ k =>
                                    cases k with
                                    | zero => cases h2
                                    | succ k' =>
                                      have hnone : borrowsBundle.polyTypes[k' + 22]? = none :=
                                        Array.getElem?_eq_none (by change 22 ≤ k' + 22; omega)
                                      rw [show k' + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 8 = k' + 22 from by omega] at h2
                                      rw [hnone] at h2; cases h2
      rw [hpt7])
  | _ =>
    rcases hbk with rfl | rfl <;> cases hr

theorem borrows_rvalueInst_addrOf_deref_u64 {tbl : MonoTables} {monoEnv : MonoEnv}
    {src : Nat} {mmV : ValueExpr}
    (hv : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv (.AddrOf (.Deref (.Load (.Local src)) 5) 7) mmV) :
    mmV = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty) (.Ref .Mutable u64Pointee) := by
  cases hv with
  | addrOf _ _ mTarget mPtrTy hpl hres =>
    rw [borrows_resolvePolyTy_refMutU64] at hres
    injection hres with hres'
    cases hres'
    cases hpl with
    | deref _ _ mmOp mTy hvi hres5 =>
      rw [borrows_resolvePolyTy_u64] at hres5
      cases hres5
      exact congrArg (fun op => ValueExpr.AddrOf (.Deref op u64Ty) (.Ref .Mutable u64Pointee))
        (borrows_valueInst_loadLocal hvi)

theorem borrows_placeInst_fieldLocal {tbl : MonoTables} {monoEnv : MonoEnv} {allowPo : Bool}
    {n i : Nat} {mmP : PlaceExpr}
    (hpl : PlaceInstCore X86_64 borrowsBundle borrowsMonoProg tbl monoEnv allowPo (.Field (.Local n) i) mmP) :
    mmP = .Field (.Local ⟨mkName n⟩) (Int.ofNat i) := by
  cases hpl with
  | field _ _ mRoot hr =>
    cases hr; rfl

theorem borrows_live_place_pts_extract_val_valid {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (dq : DFrac) (v : MrValue) (ty : MiniRust.Ty) :
    live_place_pts X86_64 env p dq v ty ⊢@{IProp GF}
      live_place_pts X86_64 env p dq v ty ∗ val_valid X86_64 env v ty := by
  iintro Hlive
  icases live_place_pts_decode env p dq v ty $$ Hlive with ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitl [Hraw]
  · unfold live_place_pts
    iexists bs; isplitr; · ipureintro; exact hdec
    iframe Hraw Hv
  · iexact Hv

/-- Mutable reference handle bundling `live_place_pts` and persistent `live_place_inbounds` inside `mutRefHandle`. -/
def borrowsMutRefD {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (pt_ty : MiniRust.Ty) (sz : Size)
    (p : MrPlace) (v₀ : MrValue) (Back : MrValue → IProp GF) : IProp GF :=
  mutRefHandle (fun pl w => iprop(live_place_pts X86_64 env pl (.own 1) w pt_ty ∗ live_place_inbounds X86_64 pl sz))
    p v₀ Back

theorem borrowsMutRefD_pack {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (pt_ty : MiniRust.Ty) (sz : Size)
    (p : MrPlace) (v₀ : MrValue) (Back : MrValue → IProp GF) :
    live_place_pts X86_64 env p (.own 1) v₀ pt_ty ∗
      live_place_inbounds X86_64 p sz ∗
      (∀ w, (live_place_pts X86_64 env p (.own 1) w pt_ty ∗ live_place_inbounds X86_64 p sz) -∗ |={⊤}=> Back w) ⊢@{IProp GF}
      borrowsMutRefD env pt_ty sz p v₀ Back := by
  iintro ⟨Hp, #Hinb, Hback⟩
  unfold borrowsMutRefD mutRefHandle
  dsimp only
  iframe Hp Hinb Hback

theorem borrows_checkValueDeref_mutRefHandle {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem X86_64) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (env : GlobalEnv (BasicMem X86_64)) (p : MrPlace) (v : MrValue)
    (pointee_ty : MiniRust.Ty) (ptr_ty : PtrType) (pointee : PointeeInfo) (size : Size) (al : Align)
    (Back : MrValue → IProp GF)
    (hsafe : ptr_ty.safePointee = some pointee)
    (hsize : env.computeSize pointee.layout p.ptr.metadata = .ret size)
    (hlay : pointee_ty.layout? X86_64 = some (LayoutStrategy.Sized size al)) :
    borrowsMutRefD env pointee_ty size p v Back ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang (.Ptr p.ptr) (.Ptr ptr_ty))) @>
        langH X86_64 SpawnOblig TermPost; Ms{{ _u, borrowsMutRefD env pointee_ty size p v Back }} := by
  unfold borrowsMutRefD mutRefHandle
  iintro ⟨⟨Hpts, #Hinb⟩, Hback⟩
  ihave Hchk := iwp_checkValueDerefLang_ptr_live SpawnOblig TermPost tid (Ms := Ms)
    env p (.own 1) v pointee_ty ptr_ty pointee size al hsafe hsize hlay $$ [Hpts Hinb]
  · iframe Hpts Hinb
  iapply (IrisITree.wpi_wand (Φ := fun _ =>
      live_place_pts X86_64 env p (.own 1) v pointee_ty)) $$ Hchk
  iintro %_ Hpts'
  dsimp only
  iframe Hpts' Hinb Hback

/-- Generic `LAstWP` step for `_dst := Copy(_src)` (`Bool`) into uninitialized `_dst`. -/
theorem borrows_step_copyLocal_bool {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) (withRetag : Bool)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalBool dst) (.Use (.Copy (llbcLocalBool src)) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (b : Bool) :
    localPlace X86_64 fr dst id_dst ba_dst .Bool sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s .Bool sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) .Bool -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Bool b) .Bool -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Bool b) .Bool -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Bool b) .Bool -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalBool dst) (.Use (.Copy (llbcLocalBool src)) withRetag) :: rest) post st) := by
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
    .Bool sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s .Bool sz_s al_s (.own 1) (.Bool b)
    hcur (by rw [hprog]; exact borrows_bool_wf _) borrows_bool_noSafePtrs $$ Hlp_s Hpt_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv_s
  iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hpt_s'⟩; subst hvs htys
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_bool_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (unfold val_valid; ipureintro; trivial)
  rw [hk, show rvalueNeedsRetag (.Use (.Copy (llbcLocalBool src)) withRetag) = withRetag from rfl,
    show tyDefinitelyNoRetag borrowsCrate (llbcLocalBool dst).ty = true from rfl]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hpt_s'

/-- Generic `LAstWP` step for `_dst := Ref((*_src), bk)` (`Mut` or `TwoPhaseMut`) on `&mut u64`,
    preserving `borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back`. -/
theorem borrows_step_reborrow_mut_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) {regDst regSrc : MiniRust.LLBC.Region} (bk : MiniRust.LLBC.BorrowKind)
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefMutU64 dst regDst) (.Ref (llbcDerefLocalU64 src .Mut regSrc) bk) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pl_tgt : MrPlace) (v_tgt : MrValue) (Back : MrValue → IProp GF) :
    localPlace X86_64 fr dst id_dst ba_dst refMutU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refMutU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refMutU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
    borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
      borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefMutU64 dst regDst) (.Ref (llbcDerefLocalU64 src .Mut regSrc) bk) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s Hmut Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, hfr_ex_fn, _⟩
  have hfr_ex_eq : fr_ex = fr := by
    have hcur_ex : st.th.curFrame = .ret fr_ex := by rw [hst_ex, Thread.curFrame_append_singleton]
    rw [hcur] at hcur_ex; cases hcur_ex; rfl
  subst fr_ex
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .AddrOf (.Deref (.Load (.Local src)) 5) 7 := borrows_rvalueLowers_refDeref hbk hrl
  subst hmR_eq
  have hmmR_eq : mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty) (.Ref .Mutable u64Pointee) :=
    borrows_rvalueInst_addrOf_deref_u64 hvi
  subst hmmR_eq
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refMutU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpt_s Hmut Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty $$ Hpt_s with
    ⟨Hpt_s', #Hvv_s⟩
  have Hpv_tgt_raw : val_valid X86_64 pc.env (.Ptr pl_tgt.ptr) refMutU64Ty ⊢@{IProp GF}
      ptr_valid X86_64 pc.env pl_tgt.ptr (.Ref .Mutable u64Pointee) := by
    unfold val_valid refMutU64Ty; iintro H; iexact H
  ihave #Hpv_tgt := Hpv_tgt_raw $$ Hvv_s
  ihave #Hpv_tgt_cp := Hpv_tgt
  iunfold ptr_valid at Hpv_tgt_cp
  icases Hpv_tgt_cp with ⟨%hinb_ptr, %hmeta_ptr, Hpt_ex⟩
  irevert Hpt_ex
  rw [show ((PtrType.Ref .Mutable u64Pointee).safePointee) = some u64Pointee from rfl]
  iintro ⟨%pSz_v, %pAl_v, %⟨hpsz_v, _, _, _, _, _⟩⟩
  have hpmeta_none : pl_tgt.ptr.metadata = none := by
    cases hpm : pl_tgt.ptr.metadata with
    | none => rfl
    | some _ => rw [hpm] at hmeta_ptr; cases hmeta_ptr
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  iunfold borrowsMutRefD at Hmut
  iunfold mutRefHandle at Hmut
  icases Hmut with ⟨⟨Hpt_tgt, #Hinb_tgt⟩, Hback_tgt⟩
  have Hlv_addr : iprop(localPlace X86_64 fr src id_s ba_s refMutU64Ty sz_s al_s ∗
        ptr_valid X86_64 pc.env pl_tgt.ptr (.Ref .Mutable u64Pointee) ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
        live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt u64Ty ∗
        live_place_inbounds X86_64 pl_tgt sz8) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty) (.Ref .Mutable u64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl_tgt.ptr ∧ tyr = refMutU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt u64Ty)) := by
    refine lval_addrOf_safe_valid ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty) (.Ref .Mutable u64Pointee) u64Pointee rfl _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName src⟩)) u64Ty _ _ ?_
    iintro ⟨#Hlp_s0, #Hpv_tgt0, Hs, Ht, #Hit⟩
    icases live_place_pts_extract_layout pc.env pl_tgt (.own 1) v_tgt u64Ty $$ Ht with
      ⟨%sz_p, %al_p, ⟨%hlay_p, _, %hal_p_ok, %hpl_al_eq⟩, Ht'⟩
    have hsz_eq : sz_p = sz8 ∧ al_p = al8 := by
      rw [borrows_u64_layout] at hlay_p; cases hlay_p; exact ⟨rfl, rfl⟩
    obtain ⟨hsz_eq', hal_eq'⟩ := hsz_eq; subst hsz_eq' hal_eq'
    have hcomp_sz : pc.env.computeSize u64Pointee.layout pl_tgt.ptr.metadata = .ret sz8 := by
      unfold GlobalEnv.computeSize u64Pointee; rw [hpmeta_none]; rfl
    have hcomp_al : pc.env.computeAlign u64Pointee.layout pl_tgt.ptr.metadata = .ret al8 := by
      unfold GlobalEnv.computeAlign u64Pointee; rw [hpmeta_none]; rfl
    have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) := rfl
    have hcomp_al_t : pc.env.computeAlign (.Sized sz8 al8) pl_tgt.ptr.metadata = .ret al8 := by
      unfold GlobalEnv.computeAlign; rw [hpmeta_none]; rfl
    have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s refMutU64Ty sz_s al_s ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt u64Ty ∗
          live_place_inbounds X86_64 pl_tgt sz8) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Local ⟨mkName src⟩))
          (fun vl tyl => iprop(⌜vl = .Ptr pl_tgt.ptr ∧ tyl = refMutU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
            live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt u64Ty)) := by
      refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName src⟩) _ _ ?_
      iintro ⟨#Hlp_s', Hs', Ht'', #Hit'⟩
      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
        refMutU64Ty sz_s al_s hcur $$ Hlp_s'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hs' Ht''] Hpl_s
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists (.own 1), (.Ptr pl_tgt.ptr), (iprop(live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt u64Ty ∗
        live_place_inbounds X86_64 pl_tgt sz8))
      isplitr
      · ipureintro; refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
        iintro ⟨Ht0, #Hit0⟩
        ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
          pl_tgt (.own 1) v_tgt u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 rfl hcomp_sz borrows_u64_layout $$ [Ht0]
        · iframe Ht0 Hit0
        dsimp only [refMutU64Ty]
        iapply wpi_wand $$ Hchk0
        iintro %_ Ht1; iframe Ht1 Hit0
      isplitl [Hs']; · iexact Hs'
      isplitl [Ht'']; · iframe Ht'' Hit'
      iintro ⟨Hs'', Ht'', _⟩
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hs'' Ht''
    ihave Hlv_s' := Hlv_s $$ [Hs Ht']
    · iframe Hlp_s0 Hs Ht' Hit
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s'
    iintro %vl %tyl ⟨⟨%hvl, %htyl⟩, Hs', Ht''⟩; subst hvl htyl
    iexists (.Ref .Mutable u64Pointee), u64Pointee, pl_tgt, (.own 1), v_tgt, u64Ty, sz8, al8, (.Sized sz8 al8), al8
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hcomp_sz, borrows_u64_layout, hlay_u64_r, hcomp_al_t, hal_p_ok⟩
    isplitl [Ht'']; · iexact Ht''
    isplitr; · iexact Hit
    iintro Ht_back
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl_tgt (.own 1) v_tgt u64Ty sz8 al8
      borrows_u64_layout $$ [Ht_back Hit] with ⟨%dq_al, Hpi, Hclose⟩
    · iframe Ht_back Hit
    iexists sz8, dq_al
    isplitr; · ipureintro; exact ⟨hst_ne, hcomp_sz⟩
    isplitr; · iexact Hpv_tgt0
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi_back
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hs'
    iapply Hclose $$ Hpi_back
  ihave Hlv := Hlv_addr $$ [Hpt_s' Hpt_tgt]
  · iframe Hlp_s Hpv_tgt Hpt_s' Hpt_tgt Hinb_tgt
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hback_tgt Hcont] Hlv
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hs_back, Htgt_back⟩
  subst hvr htyr
  isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refMutU64_wf _⟩
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · iexact Hvv_s
  have hretag_eq : (rvalueNeedsRetag (.Ref (llbcDerefLocalU64 src .Mut regSrc) bk) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcRefMutU64 dst regDst).ty) = false := by
    rcases hbk with rfl | rfl <;> (unfold rvalueNeedsRetag; rfl)
  rw [hk, hretag_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hs_back [Htgt_back Hback_tgt]
  iapply (borrowsMutRefD_pack pc.env u64Ty sz8 pl_tgt v_tgt Back); iframe Htgt_back Hinb_tgt Hback_tgt

/-- Generic `LAstWP` step for `Assert (Move (loc.f1) == false)` on a `(u64, bool)` local `loc`. -/
theorem borrows_step_assert_tupleU64Bool_false {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (loc : Nat) (tupTy : MiniRust.LLBC.Ty) (onUnwind : MiniRust.LLBC.Block)
    (hnn : isNonNullTy borrowsCrate tupTy = false)
    (hnb : isLoweredBoxTy borrowsCrate tupTy = false)
    (hnd : isDynMetadataTy borrowsCrate tupTy = false)
    {st : AstState X86_64 ctx ci
      (.Assert { cond := .Move { kind := .Projection { kind := .Local loc, ty := tupTy } (.Field none 1), ty := llbcBool },
                 expected := false } onUnwind :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_l : AllocId) (ba_l : Address) (sz_l : Specr.Size) (al_l : Specr.Align)
    (v0 : Int)
    (hba : 0 < ba_l) (hal8 : al8.isAligned ba_l = true)
    (hinb16 : SpecInt.inBounds (ba_l + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr loc id_l ba_l tupleU64BoolTy sz_l al_l -∗
    live_place_pts X86_64 pc.env (stackPlace id_l ba_l) (.own 1) (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_l ba_l) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_l ba_l) (.own 1) (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assert { cond := .Move { kind := .Projection { kind := .Local loc, ty := tupTy } (.Field none 1), ty := llbcBool },
                   expected := false } onUnwind :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_l Hpt_l #Hinb_l Hcont
  iapply last_assert'
  iintro %mCond %mmCond %⟨hop, hvi⟩
  rw [hk, hp, hbundle] at hop
  rw [hbundle, hprog] at hvi
  have hm_eq : mCond = .Load (.Field (.Local loc) 1) :=
    borrows_opLowers_moveFieldLocal (Or.inr rfl) hnn hnb hnd hop
  subst hm_eq
  cases hvi with
  | load _ mmP hplP =>
    rw [borrows_placeInst_fieldLocal hplP]
    have hwf_tup : tupleU64BoolTy.Wf X86_64 pc.env.prog := by rw [hprog]; exact borrows_tupleU64Bool_wf _
    have hal_fields : ∀ f ∈ ([(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] : List (Offset × MiniRust.Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
          fal.isAligned ((stackPlace id_l ba_l).ptr.thin_pointer.addr + f.1.bytes) = true := by
      intro f hf fsz fal hflay
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [borrows_u64_layout] at hflay; cases hflay
        simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer, sz0, Size.bytes] using hal8
      · rw [borrows_bool_layout] at hflay; cases hflay
        simp [al0, Align.isAligned, Align.bytes, Align.bytesNat]; exact Int.emod_one _
    have Hlv : iprop(localPlace X86_64 fr loc id_l ba_l tupleU64BoolTy sz_l al_l ∗
          live_place_inbounds X86_64 (stackPlace id_l ba_l) sz16 ∗
          live_place_pts X86_64 pc.env (stackPlace id_l ba_l) (.own 1)
            (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Field (.Local ⟨mkName loc⟩) 1))
          (fun v ty => iprop(⌜v = .Bool false ∧ ty = .Bool⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_l ba_l) (.own 1)
              (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Field (.Local ⟨mkName loc⟩) 1) _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName loc⟩) 1 _ _ ?_
      iintro ⟨#Hlp_l', #Hinb_l', Hpt⟩
      ihave Hpl_l := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr loc id_l ba_l
        tupleU64BoolTy sz_l al_l hcur $$ Hlp_l'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt] Hpl_l
      iintro %pl %tyl ⟨%hpl, %htyl⟩; subst hpl htyl
      icases live_place_pts_to_ptr_inbounds_offset_acc pc.env (stackPlace id_l ba_l) (.own 1)
          (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy sz16 al8 sz0 sz8 borrows_tupleU64Bool_layout
          (by change 0 + 8 ≤ 16; omega) $$ [Hpt] with
        ⟨%dq_al, Hraw, Hpi, Hclose⟩
      · iframe Hpt Hinb_l'
      have hinb_addr8 : SpecInt.inBounds ((stackPlace id_l ba_l).ptr.thin_pointer.addr + sz8.bytes) .Unsigned
          (Target.ptrSize X86_64) = true :=
        borrows_inBounds_u64_add_le hba (by decide) (by decide) hinb16
      have hidx1 : SpecList.indexAtM [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] 1 = .ret (sz8, MiniRust.Ty.Bool) := rfl
      have hlay_tot_r : tupleU64BoolTy.layout X86_64 = .ret (.Sized sz16 al8) :=
        Ty.layout_eq_ret_of_layout? X86_64 tupleU64BoolTy (.Sized sz16 al8) borrows_tupleU64Bool_layout
      have hcomp_sz : pc.env.computeSize (.Sized sz16 al8) (stackPlace id_l ba_l).ptr.metadata = .ret sz16 := rfl
      have hlay_b_r : MiniRust.Ty.Bool.layout X86_64 = .ret (.Sized sz1 al0) :=
        Ty.layout_eq_ret_of_layout? X86_64 .Bool (.Sized sz1 al0) borrows_bool_layout
      have hpo0 : (placeOffset (stackPlace id_l ba_l) sz0).ptr.thin_pointer =
          (stackPlace id_l ba_l).ptr.thin_pointer := by
        simp [placeOffset, sz0, Size.bytes, ThinPointer.widen]
      iexists [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)], ⟨sz16, al8, none⟩, none, sz8, .Bool,
        (.Sized sz16 al8), sz16, sz1, al0, dq_al
      isplitr
      · ipureintro; refine ⟨rfl, by decide, by decide, hidx1, hlay_tot_r, hcomp_sz,
          by change (8 : Nat) ≤ 16; omega, hlay_b_r, by decide, hinb_addr8⟩
      isplitl [Hpi]; · rw [← hpo0]; iexact Hpi
      iintro Hpi_back
      irevert Hpi_back; rw [← hpo0]; iintro Hpi_back
      ihave Hpt_back := Hclose $$ Hraw Hpi_back
      have hacc_f := live_place_pts_tuple_field_acc_read (GF := GF) pc.env (stackPlace id_l ba_l) (.own 1)
          [.Int v0, .Bool false] [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] ⟨sz16, al8, none⟩
          1 sz8 .Bool hwf_tup hal_fields rfl
      change live_place_pts X86_64 pc.env (stackPlace id_l ba_l) (.own 1)
          (.Tuple [.Int v0, .Bool false]) tupleU64BoolTy ⊢ _ at hacc_f
      icases hacc_f $$ Hpt_back with
        ⟨%vf, %hvf, Hfld, Hclose_f⟩
      have hvf_eq : vf = .Bool false := by cases hvf; rfl
      subst hvf_eq
      iexists (.own 1), (.Bool false)
      isplitr; · ipureintro; exact ⟨by rw [hprog]; exact borrows_bool_wf _, borrows_bool_noSafePtrs⟩
      isplitl [Hfld]; · iexact Hfld
      iintro Hfld'
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only [tupleU64BoolTy]
      rw [show ({ raw := 0 } : Specr.Size) = sz0 from rfl, show ({ raw := 8 } : Specr.Size) = sz8 from rfl]
      iapply Hclose_f $$ Hfld'
    ihave Hlv' := Hlv $$ [Hpt_l]
    · iframe Hlp_l Hinb_l Hpt_l
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hcont] Hlv'
    iintro %v %ty ⟨⟨%hv, %hty⟩, Hpt_back⟩; subst hv hty
    iexists false
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iapply Hcont $$ Hpt_back

/-- Generic `LAstWP` step for `(*_r) := Move(_src.f0)` (`u64`) when `_src : (u64, bool)`. -/
theorem borrows_step_derefStore_field0_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF] {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (r src : Nat) (rk : MiniRust.LLBC.RefKind) {reg : MiniRust.LLBC.Region} (tupTy : MiniRust.LLBC.Ty) (withRetag : Bool)
    (hnn : isNonNullTy borrowsCrate tupTy = false)
    (hnb : isLoweredBoxTy borrowsCrate tupTy = false)
    (hnd : isDynMetadataTy borrowsCrate tupTy = false)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcDerefLocalU64 r rk reg)
        (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_r : AllocId) (ba_r : Address) (sz_r : Specr.Size) (al_r : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pl_tgt : MrPlace) (v_old v_new : Int) (b_f : Bool)
    (hmeta : pl_tgt.ptr.metadata = none) (hval : u64IntTy.canRepresent v_new = true)
    (hba_s : 0 < ba_s) (hal8_s : al8.isAligned ba_s = true)
    (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr r id_r ba_r refMutU64Ty sz_r al_r -∗
    localPlace X86_64 fr src id_s ba_s tupleU64BoolTy sz_s al_s -∗
    live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
    live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty -∗
    live_place_inbounds X86_64 pl_tgt sz8 -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
      live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_new) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcDerefLocalU64 r rk reg)
          (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_r #Hlp_s Hpt_r Hpt_t #Hinb_t Hpt_s #Hinb_s Hcont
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
  have hmR_eq : mR = .Load (.Field (.Local src) 0) :=
    borrows_opLowers_moveFieldLocal (Or.inl rfl) hnn hnb hnd (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  cases hvi with
  | load _ mmP hplP =>
    rw [borrows_placeInst_fieldLocal hplP]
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
      iintro ⟨#Hlp_r', #Hinb_t', Hr', Ht'⟩
      icases live_place_pts_extract_layout pc.env pl_tgt (.own 1) (.Int v_old) u64Ty $$ Ht' with
        ⟨%sz_p, %al_p, ⟨%hlay_p, _, %hal_p_ok, _⟩, Ht''⟩
      have hsz_eq : sz_p = sz8 ∧ al_p = al8 := by
        rw [borrows_u64_layout] at hlay_p; cases hlay_p; exact ⟨rfl, rfl⟩
      obtain ⟨hsz_eq', hal_eq'⟩ := hsz_eq; subst hsz_eq' hal_eq'
      have hcomp_sz : pc.env.computeSize u64Pointee.layout pl_tgt.ptr.metadata = .ret sz8 := by
        unfold GlobalEnv.computeSize u64Pointee; rw [hmeta]; rfl
      have hcomp_al : pc.env.computeAlign u64Pointee.layout pl_tgt.ptr.metadata = .ret al8 := by
        unfold GlobalEnv.computeAlign u64Pointee; rw [hmeta]; rfl
      have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) := rfl
      have hcomp_al_t : pc.env.computeAlign (.Sized sz8 al8) pl_tgt.ptr.metadata = .ret al8 := by
        unfold GlobalEnv.computeAlign; rw [hmeta]; rfl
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
          st.th (.Local ⟨mkName r⟩) _ _ ?_
        iintro ⟨#Hlp_r0, #Hinb_t0, Hr0, Ht0⟩
        ihave Hpl_r := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr r id_r ba_r
          refMutU64Ty sz_r al_r hcur $$ Hlp_r0
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hr0 Ht0] Hpl_r
        iintro %pr %tyr ⟨%hpr, %htyr⟩; subst hpr htyr
        iexists (.own 1), (.Ptr pl_tgt.ptr), (iprop(live_place_pts X86_64 pc.env pl_tgt (.own 1) (.Int v_old) u64Ty ∗
          live_place_inbounds X86_64 pl_tgt sz8))
        isplitr
        · ipureintro; refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
          iintro ⟨Ht1, #Hit1⟩
          ihave Hchk := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
            pl_tgt (.own 1) (.Int v_old) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 rfl hcomp_sz
            borrows_u64_layout $$ [Ht1]
          · iframe Ht1 Hit1
          dsimp only [refMutU64Ty]
          iapply wpi_wand $$ Hchk
          iintro %_ Ht2; iframe Ht2 Hit1
        isplitl [Hr0]; · iexact Hr0
        isplitl [Ht0]; · iframe Ht0 Hinb_t0
        iintro ⟨Hr1, Ht1, _⟩
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        iframe Hr1 Ht1
      ihave Hlv_ptr' := Hlv_ptr $$ [Hr' Ht'']
      · iframe Hlp_r' Hinb_t' Hr' Ht''
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv_ptr'
      iintro %vp %typ ⟨⟨%hvp, %htyp⟩, Hr1, Ht1⟩; subst hvp htyp
      iexists (.Ref .Mutable u64Pointee), u64Pointee, pl_tgt, (.own 1), (.Int v_old), u64Ty, sz8, al8, (.Sized sz8 al8), al8
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hcomp_sz, borrows_u64_layout, hlay_u64_r, hcomp_al_t, hal_p_ok⟩
      isplitl [Ht1]; · iexact Ht1
      isplitr; · iexact Hinb_t'
      iintro Ht2
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iframe Hr1 Ht2
    ihave Hpl' := Hpl_tgt $$ [Hpt_r Hpt_t]
    · iframe Hlp_r Hinb_t Hpt_r Hpt_t
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s Hcont] Hpl'
    iintro %p' %ty' ⟨⟨%hp', %hty'⟩, Hpt_r', Hpt_t'⟩; subst hp' hty'
    have hwf_tup : tupleU64BoolTy.Wf X86_64 pc.env.prog := by rw [hprog]; exact borrows_tupleU64Bool_wf _
    have hal_fields : ∀ f ∈ ([(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] : List (Offset × MiniRust.Ty)),
        ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
          fal.isAligned ((stackPlace id_s ba_s).ptr.thin_pointer.addr + f.1.bytes) = true := by
      intro f hf fsz fal hflay
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
      rcases hf with rfl | rfl
      · rw [borrows_u64_layout] at hflay; cases hflay
        simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer, sz0, Size.bytes] using hal8_s
      · rw [borrows_bool_layout] at hflay; cases hflay
        simp [al0, Align.isAligned, Align.bytes, Align.bytesNat]; exact Int.emod_one _
    have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s tupleU64BoolTy sz_s al_s ∗
          live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
            (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Field (.Local ⟨mkName src⟩) 0))
          (fun vs tys => iprop(⌜vs = .Int v_new ∧ tys = u64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
              (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy)) := by
      refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Field (.Local ⟨mkName src⟩) 0) _ _ ?_
      refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName src⟩) 0 _ _ ?_
      iintro ⟨#Hlp_s', #Hinb_s', Hpt⟩
      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
        tupleU64BoolTy sz_s al_s hcur $$ Hlp_s'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt] Hpl_s
      iintro %pl %tyl ⟨%hpl, %htyl⟩; subst hpl htyl
      icases live_place_pts_to_ptr_inbounds_offset_acc pc.env (stackPlace id_s ba_s) (.own 1)
          (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy sz16 al8 sz0 sz0 borrows_tupleU64Bool_layout
          (by change 0 + 0 ≤ 16; omega) $$ [Hpt] with
        ⟨%dq_al, Hraw, Hpi, Hclose⟩
      · iframe Hpt Hinb_s'
      have hinb_addr0 : SpecInt.inBounds ((stackPlace id_s ba_s).ptr.thin_pointer.addr + sz0.bytes) .Unsigned
          (Target.ptrSize X86_64) = true :=
        borrows_inBounds_u64_add_le hba_s (by decide) (by decide) hinb16_s
      have hidx0 : SpecList.indexAtM [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] 0 = .ret (sz0, u64Ty) := rfl
      have hlay_tot_r : tupleU64BoolTy.layout X86_64 = .ret (.Sized sz16 al8) :=
        Ty.layout_eq_ret_of_layout? X86_64 tupleU64BoolTy (.Sized sz16 al8) borrows_tupleU64Bool_layout
      have hcomp_sz : pc.env.computeSize (.Sized sz16 al8) (stackPlace id_s ba_s).ptr.metadata = .ret sz16 := rfl
      have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) :=
        Ty.layout_eq_ret_of_layout? X86_64 u64Ty (.Sized sz8 al8) borrows_u64_layout
      have hpo0 : (placeOffset (stackPlace id_s ba_s) sz0).ptr.thin_pointer =
          (stackPlace id_s ba_s).ptr.thin_pointer := by
        simp [placeOffset, sz0, Size.bytes, ThinPointer.widen]
      iexists [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)], ⟨sz16, al8, none⟩, none, sz0, u64Ty,
        (.Sized sz16 al8), sz16, sz8, al8, dq_al
      isplitr
      · ipureintro; refine ⟨rfl, by decide, by decide, hidx0, hlay_tot_r, hcomp_sz,
          by change (0 : Nat) ≤ 16; omega, hlay_u64_r, by decide, hinb_addr0⟩
      isplitl [Hpi]; · rw [← hpo0]; iexact Hpi
      iintro Hpi_back
      irevert Hpi_back; rw [← hpo0]; iintro Hpi_back
      ihave Hpt_back := Hclose $$ Hraw Hpi_back
      have hacc_f := live_place_pts_tuple_field_acc_read (GF := GF) pc.env (stackPlace id_s ba_s) (.own 1)
          [.Int v_new, .Bool b_f] [(sz0, u64Ty), (sz8, MiniRust.Ty.Bool)] ⟨sz16, al8, none⟩
          0 sz0 u64Ty hwf_tup hal_fields rfl
      change live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
          (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy ⊢ _ at hacc_f
      icases hacc_f $$ Hpt_back with
        ⟨%vf, %hvf, Hfld, Hclose_f⟩
      have hvf_eq : vf = .Int v_new := by cases hvf; rfl
      subst hvf_eq
      iexists (.own 1), (.Int v_new)
      isplitr; · ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩
      isplitl [Hfld]; · iexact Hfld
      iintro Hfld'
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only [tupleU64BoolTy]
      rw [show ({ raw := 0 } : Specr.Size) = sz0 from rfl, show ({ raw := 8 } : Specr.Size) = sz8 from rfl]
      iapply Hclose_f $$ Hfld'
    ihave Hlv_s' := Hlv_s $$ [Hpt_s]
    · iframe Hlp_s Hinb_s Hpt_s
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_r' Hpt_t' Hcont] Hlv_s'
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hpt_s'⟩; subst hvs htys
    iexists (.Int v_old)
    isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩
    isplitl [Hpt_t']; · iexact Hpt_t'
    isplitr; · (unfold val_valid u64Ty; ipureintro; exact hval)
    rw [hk, show rvalueNeedsRetag (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) = withRetag from rfl,
      show tyDefinitelyNoRetag borrowsCrate (llbcDerefLocalU64 r rk reg).ty = true from rfl]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro Hpt_t''
    iapply Hcont $$ Hpt_r' Hpt_t'' Hpt_s'

end SharedAstSteps

/-! ## Section 3: Structured LLBC AST Verification of `choose_mut<'a>` (`fd 3`, `mfn 9`) -/

section ChooseMut

def chooseMutSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (b : Bool) (plx ply : MrPlace) (vx vy : UInt64)
    (BackX BackY : MrValue → IProp GF) : LFnSpec GF :=
  { Pre := fun _ args => iprop(
      ⌜args = [(.Bool b, .Bool), (.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)] ∧
        plx.aligned = true ∧ plx.ptr.metadata = none ∧
        ply.aligned = true ∧ ply.ptr.metadata = none⌝ ∗
      mutRefHandle (fun pl w => iprop(live_place_pts X86_64 pc.env pl (.own 1) w u64Ty ∗
          live_place_inbounds X86_64 pl sz8))
        plx (.Int (Int.ofNat vx.toNat)) BackX ∗
      mutRefHandle (fun pl w => iprop(live_place_pts X86_64 pc.env pl (.own 1) w u64Ty ∗
          live_place_inbounds X86_64 pl sz8))
        ply (.Int (Int.ofNat vy.toNat)) BackY)
    Post := fun _ rv => iprop(
      ⌜rv = .Ptr (if b then plx.ptr else ply.ptr)⌝ ∗
      mutRefHandle (fun pl w => iprop(live_place_pts X86_64 pc.env pl (.own 1) w u64Ty ∗
          live_place_inbounds X86_64 pl sz8))
        (if b then plx else ply) (.Int (Int.ofNat (if b then vx else vy).toNat))
        (fun w => iprop(BackX (if b then w else .Int (Int.ofNat vx.toNat)) ∗
          BackY (if b then .Int (Int.ofNat vy.toNat) else w)))) }

private theorem chooseMutMfn_l0 : chooseMutMfn.locals.get { raw := mkName 0 } = some refMutU64Ty := rfl
private theorem chooseMutMfn_l1 : chooseMutMfn.locals.get { raw := mkName 1 } = some .Bool := rfl
private theorem chooseMutMfn_l2 : chooseMutMfn.locals.get { raw := mkName 2 } = some refMutU64Ty := rfl
private theorem chooseMutMfn_l3 : chooseMutMfn.locals.get { raw := mkName 3 } = some refMutU64Ty := rfl
private theorem chooseMutMfn_l4 : chooseMutMfn.locals.get { raw := mkName 4 } = some refMutU64Ty := rfl
private theorem chooseMutMfn_l5 : chooseMutMfn.locals.get { raw := mkName 5 } = some refMutU64Ty := rfl
private theorem chooseMutMfn_l6 : chooseMutMfn.locals.get { raw := mkName 6 } = some .Bool := rfl
private theorem chooseMutMfn_l7 : chooseMutMfn.locals.get { raw := mkName 7 } = some refMutU64Ty := rfl

private theorem borrows_unpack_args_3 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64))
    (margs : List LocalName) (l1 l2 l3 : LocalName)
    (hmargs : margs = [l1, l2, l3])
    (p1 p2 p3 : ThinPointer (BasicProvenance Unit)) (a1 a2 a3 : MrValue × MiniRust.Ty) :
    live_frame_args_pts X86_64 env fr margs [p1, p2, p3] [a1, a2, a3] ⊢@{IProp GF}
      live_frame_arg_pts X86_64 env fr (l1, p1, a1) ∗
      live_frame_arg_pts X86_64 env fr (l2, p2, a2) ∗
      live_frame_arg_pts X86_64 env fr (l3, p3, a3) := by
  subst hmargs
  unfold live_frame_args_pts
  dsimp only [listSep, List.zip_cons_cons, List.zip_nil_right]
  iintro ⟨H1, H2, H3, _⟩
  iframe H1 H2 H3

private theorem chooseMut_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    (TermPost : TerminationInfo → IProp GF)
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8) (hmfn_eq : ctx.mfn = chooseMutMfn)
    (hctx_sb : ctx.sb.argCount = 3)
    (hret_ty_eq : ci.callee_ret_ty = refMutU64Ty)
    (b : Bool) (plx ply : MrPlace) (vx vy : UInt64)
    (BackX BackY : MrValue → IProp GF)
    (hplx_meta : plx.ptr.metadata = none) (hply_meta : ply.ptr.metadata = none)
    (ret_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id4 id5 id6 : AllocId) (ba4 ba5 ba6 : Address)
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ()))
    (hprov3 : p3.provenance = some (id3, ()))
    (fr0 fr4 fr5 fr6 fr_j : StackFrame (BasicMem X86_64))
    {reg0 reg4 reg5 : MiniRust.LLBC.Region}
    (st_j : AstState X86_64 ctx ci
      [ .Assign (llbcRefMutU64 4 reg4) (.Ref (llbcDerefLocalU64 5 .Mut reg5) .Mut),
        .StorageDead 6,
        .Assign (llbcRefMutU64 0 reg0) (.Ref (llbcDerefLocalU64 4 .Mut reg4) .Mut),
        .StorageDead 5,
        .StorageDead 4,
        .Return ])
    (hst_j : st_j.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_j], state := .Enabled, unwind_payloads := ci.up })
    (hfn_j : fr_j.func = ctx.mfn)
    (hperm0 : fr0.locals.entries.Perm [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)])
    (hget4_none : fr0.locals.get { raw := mkName 4 } = none)
    (hget5_none4 : fr4.locals.get { raw := mkName 5 } = none)
    (hget6_none5 : fr5.locals.get { raw := mkName 6 } = none)
    (hloc4 : fr4.locals = fr0.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
    (hloc5 : fr5.locals = fr4.locals.insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩)
    (hloc6 : fr6.locals = fr5.locals.insertOnly { raw := mkName 6 } ⟨ba6, some (id6, ())⟩)
    (hloc_j : fr_j.locals = fr6.locals)
    (hget0_5 : fr5.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) })
    (hget4_5 : fr5.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩)
    (hget4_6 : fr6.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩)
    (hget5_6 : fr6.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩)
    (hget6_6 : fr6.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩) :
    let pl_b := if b then plx else ply
    let v_b := if b then vx else vy
    let Back_b : MrValue → IProp GF := fun w =>
      iprop(BackX (if b then w else .Int (Int.ofNat vx.toNat)) ∗ BackY (if b then .Int (Int.ofNat vy.toNat) else w))
    alloc_info (T := X86_64) id0 .Stack ret_ptr.addr sz8 al8 -∗
    alloc_info (T := X86_64) id4 .Stack ba4 sz8 al8 -∗
    alloc_info (T := X86_64) id5 .Stack ba5 sz8 al8 -∗
    alloc_info (T := X86_64) id6 .Stack ba6 sz1 al0 -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz8 al8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id0 ret_ptr.addr) (.own 1) refMutU64Ty -∗
    stackSlotTok X86_64 id1 .Stack p1.addr sz1 al0 -∗
    live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) (.Bool b) .Bool -∗
    stackSlotTok X86_64 id2 .Stack p2.addr sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id2 p2.addr) (.own 1) (.Ptr plx.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id3 .Stack p3.addr sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id3 p3.addr) (.own 1) (.Ptr ply.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id4 .Stack ba4 sz8 al8 -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id4 ba4) (.own 1) refMutU64Ty -∗
    stackSlotTok X86_64 id5 .Stack ba5 sz8 al8 -∗
    live_place_pts X86_64 pc.env (stackPlace id5 ba5) (.own 1) (.Ptr pl_b.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id6 .Stack ba6 sz1 al0 -∗
    live_place_pts X86_64 pc.env (stackPlace id6 ba6) (.own 1) (.Bool b) .Bool -∗
    AstRetToken ctx ci TermPost ((chooseMutSpec pc b plx ply vx vy BackX BackY).Post ci.γt) -∗
    borrowsMutRefD pc.env u64Ty sz8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b -∗
    LAstWP ctx ci TermPost ci.entryMask
      [ .Assign (llbcRefMutU64 4 reg4) (.Ref (llbcDerefLocalU64 5 .Mut reg5) .Mut),
        .StorageDead 6,
        .Assign (llbcRefMutU64 0 reg0) (.Ref (llbcDerefLocalU64 4 .Mut reg4) .Mut),
        .StorageDead 5,
        .StorageDead 4,
        .Return ] LAstPost.empty st_j := by
  intro pl_b v_b Back_b
  iintro #Hinfo0 #Hinfo4 #Hinfo5 #Hinfo6 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hun4 Htok5 Hp5 Htok6 Hp6 Htok Hch
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
    cases p2; exact congrArg (ThinPointer.mk _) hprov2
  have hp3_eq : p3 = { addr := p3.addr, provenance := some (id3, ()) } := by
    cases p3; exact congrArg (ThinPointer.mk _) hprov3
  have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hmfn_l0 : ctx.mfn.locals.get { raw := mkName 0 } = some refMutU64Ty := by rw [hmfn_eq]; exact chooseMutMfn_l0
  have hmfn_l4 : ctx.mfn.locals.get { raw := mkName 4 } = some refMutU64Ty := by rw [hmfn_eq]; exact chooseMutMfn_l4
  have hmfn_l5 : ctx.mfn.locals.get { raw := mkName 5 } = some refMutU64Ty := by rw [hmfn_eq]; exact chooseMutMfn_l5
  have hmfn_l6 : ctx.mfn.locals.get { raw := mkName 6 } = some .Bool := by rw [hmfn_eq]; exact chooseMutMfn_l6
  have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
      (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
      frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
      ctx.mfn.locals.get { raw := mkName lid } = some tyX →
      alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
    intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
    iexact H
  -- [6] _4 := Ref(*_5)
  ihave #Hlp4_j := mkLp fr_j 4 id4 ba4 refMutU64Ty sz8 al8 hfn_j (by rw [hloc_j]; exact hget4_6) hmfn_l4 $$ Hinfo4
  ihave #Hlp5_j := mkLp fr_j 5 id5 ba5 refMutU64Ty sz8 al8 hfn_j (by rw [hloc_j]; exact hget5_6) hmfn_l5 $$ Hinfo5
  iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st_j)
    hbundle hprog hcb 4 5 .Mut (Or.inl rfl) fr_j (by rw [hst_j, Thread.curFrame_append_singleton])
    id4 ba4 sz8 al8 id5 ba5 sz8 al8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b) $$ Hlp4_j Hlp5_j Hun4 Hp5 Hch
  iintro Hp4 Hp5 Hch %st6 %hst6
  rcases borrows_sameRuntime_frame hst6 hst_j with ⟨fr6', hst6_eq, hfn6', hloc6'⟩
  -- [7] SD 6
  iapply (last_storageDead_raw_live' hnot6 hmfn_l6 borrows_bool_layout (borrows_bool_wf _))
  iintro %fr_sd6 %⟨hst_sd6, _, _⟩
  have hfr_sd6_eq : fr_sd6 = fr6' := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd6.symm.trans hst6_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id6, ⟨ba6, some (id6, ())⟩, (.Bool b)
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd6_eq, hloc6', hloc_j]; exact hget6_6, rfl⟩)
  isplitl [Htok6]; · iexact Htok6
  isplitl [Hp6]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp6)
  iintro %locs7 %fr7 %st7 %⟨hrem6, _, _, _, hfn7, hloc7, hst7⟩
  have hloc7_eq : locs7 = fr5.locals := by
    rw [hfr_sd6_eq, hloc6', hloc_j, hloc6] at hrem6
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr5.locals { raw := mkName 6 } _ hget6_none5] at hrem6
    injection hrem6 with _ h_eq; exact h_eq.symm
  have hget4_7 : fr7.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hloc7, hloc7_eq]; exact hget4_5
  have hget0_7 : fr7.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
    rw [hloc7, hloc7_eq]; exact hget0_5
  -- [8] _0 := Ref(*_4)
  ihave #Hlp0_7 := mkLp fr7 0 id0 ret_ptr.addr refMutU64Ty sz8 al8 hfn7 hget0_7 hmfn_l0 $$ Hinfo0
  ihave #Hlp4_7 := mkLp fr7 4 id4 ba4 refMutU64Ty sz8 al8 hfn7 hget4_7 hmfn_l4 $$ Hinfo4
  iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st7)
    hbundle hprog hcb 0 4 .Mut (Or.inl rfl) fr7 (by rw [hst7, Thread.curFrame_append_singleton])
    id0 ret_ptr.addr sz8 al8 id4 ba4 sz8 al8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b) $$ Hlp0_7 Hlp4_7 Hun0 Hp4 Hch
  iintro Hp0 Hp4 Hch %st8 %hst8
  rcases borrows_sameRuntime_frame hst8 hst7 with ⟨fr8, hst8_eq, _, hloc8⟩
  -- [9] SD 5
  iapply (last_storageDead_raw_live' hnot5 hmfn_l5 borrows_refMutU64_layout (borrows_refMutU64_wf _))
  iintro %fr_sd5 %⟨hst_sd5, _, _⟩
  have hfr_sd5_eq : fr_sd5 = fr8 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd5.symm.trans hst8_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  have hget5_7 : fr7.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc7, hloc7_eq, hloc5]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  iexists id5, ⟨ba5, some (id5, ())⟩, (.Ptr pl_b.ptr)
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd5_eq, hloc8]; exact hget5_7, rfl⟩)
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hp5]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp5)
  iintro %locs9 %fr9 %st9 %⟨hrem5, _, _, _, _, hloc9, hst9⟩
  have hloc9_eq : locs9 = fr4.locals := by
    rw [hfr_sd5_eq, hloc8, hloc7, hloc7_eq, hloc5] at hrem5
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr4.locals { raw := mkName 5 } _ hget5_none4] at hrem5
    injection hrem5 with _ h_eq; exact h_eq.symm
  -- [10] SD 4
  iapply (last_storageDead_raw_live' hnot4 hmfn_l4 borrows_refMutU64_layout (borrows_refMutU64_wf _))
  iintro %fr_sd4 %⟨hst_sd4, _, _⟩
  have hfr_sd4_eq : fr_sd4 = fr9 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd4.symm.trans hst9)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  have hget4_9 : fr9.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hloc9, hloc9_eq, hloc4]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  iexists id4, ⟨ba4, some (id4, ())⟩, (.Ptr pl_b.ptr)
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd4_eq]; exact hget4_9, rfl⟩)
  isplitl [Htok4]; · iexact Htok4
  isplitl [Hp4]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp4)
  iintro %locs10 %fr10 %st10 %⟨hrem4, _, _, _, _, hloc10, hst10⟩
  have hloc10_eq : locs10 = fr0.locals := by
    rw [hfr_sd4_eq, hloc9, hloc9_eq, hloc4] at hrem4
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr0.locals { raw := mkName 4 } _ hget4_none] at hrem4
    injection hrem4 with _ h_eq; exact h_eq.symm
  -- [11] Return
  have hfr10_last : st10.th.stack.getLast? = some fr10 := by
    rw [hst10]; exact List.getLast?_concat
  have hperm_ret : fr10.locals.entries.Perm
      ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)]) := by
    rw [hloc10, hloc10_eq, hmfn_eq]; exact hperm0
  have hlay_ret : ci.callee_ret_ty.layout? X86_64 = some (.Sized sz8 al8) := by
    rw [hret_ty_eq]; exact borrows_refMutU64_layout
  have hwf_ret : ci.callee_ret_ty.Wf X86_64 pc.env.prog := by
    rw [hret_ty_eq, hprog]; exact borrows_refMutU64_wf _
  have hpl_b_meta : pl_b.ptr.metadata = none := by cases b <;> assumption
  have hcomp_sz_b : pc.env.computeSize u64Pointee.layout pl_b.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpl_b_meta]; rfl
  have hDeref_ret : borrowsMutRefD pc.env u64Ty sz8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b ⊢@{IProp GF}
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl_b.ptr) ci.callee_ret_ty).run) @>
        langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
          borrowsMutRefD pc.env u64Ty sz8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b }} := by
    rw [hret_ty_eq]
    exact borrows_checkValueDeref_mutRefHandle (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
      pl_b (.Int (Int.ofNat v_b.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 Back_b
      rfl hcomp_sz_b borrows_u64_layout
  iapply (last_return_general (ctx := ctx) (ci := ci) (Post := (chooseMutSpec pc b plx ply vx vy BackX BackY).Post ci.γt)
    (fun _ h => h) fr10 hfr10_last ret_ptr (.Ptr pl_b.ptr) id0 sz8 al8
    [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)]
    (borrowsMutRefD pc.env u64Ty sz8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b)
    hperm_ret hprov0 hlay_ret hwf_ret hDeref_ret)
  isplitl [Hch]; · iexact Hch
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, borrows_stackPlace_widen_eq]; iexact Hp0)
  isplitl [Htok1 Hp1 Htok2 Hp2 Htok3 Hp3]
  · dsimp only [listSep]
    isplitl [Htok1 Hp1]
    · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn { raw := mkName 1 } p1 id1 sz1 al0
        (.Bool b) .Bool (by rw [hmfn_eq]; exact chooseMutMfn_l1) borrows_bool_layout hprov1)
      isplitl [Htok1]; · iexact Htok1
      rw [hp1_eq, borrows_stackPlace_widen_eq]; iexact Hp1
    isplitl [Htok2 Hp2]
    · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn { raw := mkName 2 } p2 id2 sz8 al8
        (.Ptr plx.ptr) refMutU64Ty (by rw [hmfn_eq]; exact chooseMutMfn_l2) borrows_refMutU64_layout hprov2)
      isplitl [Htok2]; · iexact Htok2
      rw [hp2_eq, borrows_stackPlace_widen_eq]; iexact Hp2
    isplitl [Htok3 Hp3]
    · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn { raw := mkName 3 } p3 id3 sz8 al8
        (.Ptr ply.ptr) refMutU64Ty (by rw [hmfn_eq]; exact chooseMutMfn_l3) borrows_refMutU64_layout hprov3)
      isplitl [Htok3]; · iexact Htok3
      rw [hp3_eq, borrows_stackPlace_widen_eq]; iexact Hp3
    · itrivial
  isplitl [Htok]; · iexact Htok
  iintro Hch'
  unfold chooseMutSpec; dsimp only
  isplitr; · (ipureintro; cases b <;> rfl)
  iunfold borrowsMutRefD at Hch'
  cases b <;> iexact Hch'

/-- Verified structured LLBC AST specification for `choose_mut<'a>(cond: bool, x: &'a mut u64, y: &'a mut u64) -> &'a mut u64`
    (`fd 3`, `mfn 9`) via `mutRefHandle` (`RegionAbs`). -/
theorem chooseMut_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle)
    (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (b : Bool) (plx ply : MrPlace) (vx vy : UInt64)
    (BackX BackY : MrValue → IProp GF) :
    ⊢@{IProp GF} lfn_spec pc TermPost chooseMutMfn (chooseMutSpec pc b plx ply vx vy BackX BackY) := by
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
  change ⊢@{IProp GF} lfn_spec pc0 TermPost chooseMutMfn (chooseMutSpec pc0 b plx ply vx vy BackX BackY)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 chooseMutFd chooseMutPf chooseMutMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args hap hargs
    iintro Hpre
    iunfold chooseMutSpec at Hpre
    icases Hpre with ⟨%⟨heq_args, hplx_al, hplx_meta, hply_al, hply_meta⟩, Hhx, Hhy⟩
    subst heq_args
    have hcomp_sz_x : pc0.env.computeSize u64Pointee.layout plx.ptr.metadata = .ret sz8 := by
      unfold GlobalEnv.computeSize u64Pointee; rw [hplx_meta]; rfl
    have hcomp_sz_y : pc0.env.computeSize u64Pointee.layout ply.ptr.metadata = .ret sz8 := by
      unfold GlobalEnv.computeSize u64Pointee; rw [hply_meta]; rfl
    let D : IProp GF := iprop(
      borrowsMutRefD pc0.env u64Ty sz8 plx (.Int (Int.ofNat vx.toNat)) BackX ∗
      borrowsMutRefD pc0.env u64Ty sz8 ply (.Int (Int.ofNat vy.toNat)) BackY)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
        [(.Bool b, .Bool), (.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)] := by
      refine ⟨.Bool, rfl, borrows_bool_wf _, rfl, .inl borrows_bool_noSafePtrs,
        ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_,
          ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_, trivial⟩⟩⟩
      · iintro ⟨Hx', Hy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_checkValueDeref_mutRefHandle (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
          plx (.Int (Int.ofNat vx.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 BackX
          rfl hcomp_sz_x borrows_u64_layout $$ Hx'
        iapply wpi_wand $$ Hchk
        iintro %_ Hx''
        dsimp only [D]; iframe Hx'' Hy'
      · iintro ⟨Hx', Hy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_checkValueDeref_mutRefHandle (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
          ply (.Int (Int.ofNat vy.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 BackY
          rfl hcomp_sz_y borrows_u64_layout $$ Hy'
        iapply wpi_wand $$ Hchk
        iintro %_ Hy''
        dsimp only [D]; iframe Hx' Hy''
    iexists D
    isplitr; · ipureintro; exact hDeref
    isplitl [Hhx Hhy]; · dsimp only [D, borrowsMutRefD]; iframe Hhx Hhy
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hhx, Hhy⟩
    have hmfn_eq : ctx.mfn = chooseMutMfn := rfl
    have hctx_krate : ctx.krate = borrowsCrate := rfl
    have hctx_ptr : ctx.ptrSize = 8 := rfl
    have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨rfl, rfl⟩
    have hctx_sb : ctx.sb.argCount = 3 := rfl
    have hpc_bdl : pc0.bundle = borrowsBundle := rfl
    have hpc_prog : pc0.env.prog = borrowsMonoProg := rfl
    have hap' : arg_ptrs.length = 3 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hap'
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }, { raw := mkName 2 }, { raw := mkName 3 }] := rfl
    ihave ⟨Ha1, Ha2, Ha3⟩ := borrows_unpack_args_3 pc0.env fr0 ctx.mfn.args
      { raw := mkName 1 } { raw := mkName 2 } { raw := mkName 3 } hmfn_args p1 p2 p3
      (.Bool b, .Bool) (.Ptr plx.ptr, refMutU64Ty) (.Ptr ply.ptr, refMutU64Ty) $$ Hargs
    have hret_ty_eq : ci.callee_ret_ty = refMutU64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some refMutU64Ty from rfl).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq] at hlay0
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    rw [borrows_refMutU64_layout] at hlay0; injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0 hal0
    subst hsz0 hal0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    iunfold live_frame_arg_pts at Ha1 Ha2 Ha3
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = .Bool := by
      have h1 : fr0.func.locals.get { raw := mkName 1 } = some .Bool := by rw [hp.2.1]; rfl
      rw [h1] at hfty1; cases hfty1; rfl
    subst hfty1'
    rw [borrows_bool_layout] at hlay1; injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1 hal1
    subst hsz1 hal1
    icases Ha2 with ⟨%id2, %sz2', %al2', %ty2', %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have hfty2' : ty2' = refMutU64Ty := by
      have h2 : fr0.func.locals.get { raw := mkName 2 } = some refMutU64Ty := by rw [hp.2.1]; rfl
      rw [h2] at hfty2; cases hfty2; rfl
    subst hfty2'
    rw [borrows_refMutU64_layout] at hlay2; injection hlay2 with hlay2_eq; injection hlay2_eq with hsz2 hal2
    subst hsz2 hal2
    icases Ha3 with ⟨%id3, %sz3', %al3', %ty3', %⟨hloc3, hfty3, _, hprov3, _, _, hlay3, _⟩, Htok3, Hp3⟩
    have hfty3' : ty3' = refMutU64Ty := by
      have h3 : fr0.func.locals.get { raw := mkName 3 } = some refMutU64Ty := by rw [hp.2.1]; rfl
      rw [h3] at hfty3; cases hfty3; rfl
    subst hfty3'
    rw [borrows_refMutU64_layout] at hlay3; injection hlay3 with hlay3_eq; injection hlay3_eq with hsz3 hal3
    subst hsz3 hal3
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
      cases p2; exact congrArg (ThinPointer.mk _) hprov2
    have hp3_eq : p3 = { addr := p3.addr, provenance := some (id3, ()) } := by
      cases p3; exact congrArg (ThinPointer.mk _) hprov3
    irevert Hp1 Hp2 Hp3; dsimp only
    rw [hp1_eq, hp2_eq, hp3_eq, borrows_stackPlace_widen_eq, borrows_stackPlace_widen_eq, borrows_stackPlace_widen_eq]
    iintro Hp1 Hp2 Hp3
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hloc1
    have hloc2' : fr0.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [← hp2_eq]; exact hloc2
    have hloc3' : fr0.locals.get { raw := mkName 3 } = some { addr := p3.addr, provenance := some (id3, ()) } := by
      rw [← hp3_eq]; exact hloc3
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hfr0_fn : fr0.func = chooseMutMfn := hp.2.1
    have hperm0 : fr0.locals.entries.Perm
        [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)] := by
      have hp_perm := hp.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm
      exact hp_perm
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz8 al8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz1 al0 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id2 .Stack p2.addr sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    icases stackSlotTok_extract_info id3 .Stack p3.addr sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
    have hget4_none : fr0.locals.get { raw := mkName 4 } = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have hget5_none : fr0.locals.get { raw := mkName 5 } = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have hget6_none : fr0.locals.get { raw := mkName 6 } = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h | h | h <;> rw [h] <;> dsimp only <;> decide)
    have hget7_none : fr0.locals.get { raw := mkName 7 } = none :=
      localName_specMap_get_none_of_perm hperm0 (fun p hpm => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hpm
        rcases hpm with h | h | h | h <;> rw [h] <;> dsimp only <;> decide)
    ast_unfold_body
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_sb]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hfr0_th
    -- [1] StorageLive 4
    have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hmfn_l0 : ctx.mfn.locals.get { raw := mkName 0 } = some refMutU64Ty := chooseMutMfn_l0
    have hmfn_l1 : ctx.mfn.locals.get { raw := mkName 1 } = some .Bool := chooseMutMfn_l1
    have hmfn_l2 : ctx.mfn.locals.get { raw := mkName 2 } = some refMutU64Ty := chooseMutMfn_l2
    have hmfn_l3 : ctx.mfn.locals.get { raw := mkName 3 } = some refMutU64Ty := chooseMutMfn_l3
    have hmfn_l4 : ctx.mfn.locals.get { raw := mkName 4 } = some refMutU64Ty := chooseMutMfn_l4
    have hmfn_l5 : ctx.mfn.locals.get { raw := mkName 5 } = some refMutU64Ty := chooseMutMfn_l5
    have hmfn_l6 : ctx.mfn.locals.get { raw := mkName 6 } = some .Bool := chooseMutMfn_l6
    have hmfn_l7 : ctx.mfn.locals.get { raw := mkName 7 } = some refMutU64Ty := chooseMutMfn_l7
    iapply (last_storageLive_raw_fresh' hnot4 hmfn_l4 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl4 %⟨hst_sl4, _, _⟩
    have hfr_sl4_eq : fr_sl4 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl4_eq]; exact hget4_none)
    iintro %id4 %ba4 %fr4 %st2 %⟨_, _, _, _, hfn4, hloc4, hother4, hst2⟩ Htok4 Hun4
    irevert Hun4; rw [borrows_stackPlace_widen_eq]; iintro Hun4
    icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
    have hget4_4 : fr4.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hloc4]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget5_none4 : fr4.locals.get { raw := mkName 5 } = none := by
      rw [hother4 _ (by decide), hfr_sl4_eq]; exact hget5_none
    have hget6_none4 : fr4.locals.get { raw := mkName 6 } = none := by
      rw [hother4 _ (by decide), hfr_sl4_eq]; exact hget6_none
    have hget7_none4 : fr4.locals.get { raw := mkName 7 } = none := by
      rw [hother4 _ (by decide), hfr_sl4_eq]; exact hget7_none
    -- [2] StorageLive 5
    have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot5 hmfn_l5 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl5 %⟨hst_sl5, _, _⟩
    have hfr_sl5_eq : fr_sl5 = fr4 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl5.symm.trans hst2)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl5_eq]; exact hget5_none4)
    iintro %id5 %ba5 %fr5 %st3 %⟨_, _, _, _, hfn5, hloc5, hother5, hst3⟩ Htok5 Hun5
    irevert Hun5; rw [borrows_stackPlace_widen_eq]; iintro Hun5
    icases stackSlotTok_extract_info id5 .Stack ba5 sz8 al8 $$ Htok5 with ⟨Htok5, #Hinfo5⟩
    have hget5_5 : fr5.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
      rw [hloc5]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget6_none5 : fr5.locals.get { raw := mkName 6 } = none := by
      rw [hother5 _ (by decide), hfr_sl5_eq]; exact hget6_none4
    have hget0_5 : fr5.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq]; exact hloc0
    have hget4_5 : fr5.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hother5 _ (by decide), hfr_sl5_eq]; exact hget4_4
    have hget7_none5 : fr5.locals.get { raw := mkName 7 } = none := by
      rw [hother5 _ (by decide), hfr_sl5_eq]; exact hget7_none4
    -- [3] StorageLive 6
    have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot6 hmfn_l6 borrows_bool_layout (borrows_bool_wf _))
    iintro %fr_sl6 %⟨hst_sl6, _, _⟩
    have hfr_sl6_eq : fr_sl6 = fr5 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl6.symm.trans hst3)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl6_eq]; exact hget6_none5)
    iintro %id6 %ba6 %fr6 %st4 %⟨_, _, _, _, hfn6, hloc6, hother6, hst4⟩ Htok6 Hun6
    irevert Hun6; rw [borrows_stackPlace_widen_eq]; iintro Hun6
    icases stackSlotTok_extract_info id6 .Stack ba6 sz1 al0 $$ Htok6 with ⟨Htok6, #Hinfo6⟩
    have hget6_6 : fr6.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
      rw [hloc6]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget7_none6 : fr6.locals.get { raw := mkName 7 } = none := by
      rw [hother6 _ (by decide), hfr_sl6_eq]; exact hget7_none5
    have hget5_6 : fr6.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
      rw [hother6 _ (by decide), hfr_sl6_eq]; exact hget5_5
    have hget4_6 : fr6.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hother5 _ (by decide), hfr_sl5_eq]; exact hget4_4
    have hget3_6 : fr6.locals.get { raw := mkName 3 } = some { addr := p3.addr, provenance := some (id3, ()) } := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq]; exact hloc3'
    have hget2_6 : fr6.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq]; exact hloc2'
    have hget1_6 : fr6.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq]; exact hloc1'
    have hget0_6 : fr6.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq]; exact hloc0
    have mkLp_st4 : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
        (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
        frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
        ctx.mfn.locals.get { raw := mkName lid } = some tyX →
        alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
      intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
      iexact H
    ihave #Hlp1_4 := mkLp_st4 fr6 1 id1 p1.addr .Bool sz1 al0 hfn6 hget1_6 hmfn_l1 $$ Hinfo1
    ihave #Hlp6_4 := mkLp_st4 fr6 6 id6 ba6 .Bool sz1 al0 hfn6 hget6_6 hmfn_l6 $$ Hinfo6
    -- [4] _6 := Copy(_1)
    iapply (borrows_step_copyLocal_bool (ctx := ctx) (ci := ci) (st := st4)
      hpc_bdl hpc_prog hcb 6 1 true fr6 (by rw [hst4, Thread.curFrame_append_singleton])
      id6 ba6 sz1 al0 id1 p1.addr sz1 al0 b) $$ Hlp6_4 Hlp1_4 Hun6 Hp1
    iintro Hp6 Hp1 %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4 with ⟨fr5_s, hst5_eq, hfn5_s, hloc5_s⟩
    have hfn5_s' : fr5_s.func = ctx.mfn := hfn5_s.trans hfn6
    -- Combine Hhx and Hhy before Switch
    iunfold borrowsMutRefD at Hhx
    iunfold borrowsMutRefD at Hhy
    ihave Hch := mutRefHandle_choose_pair
      (fun pl w => iprop(live_place_pts X86_64 pc0.env pl (.own 1) w u64Ty ∗ live_place_inbounds X86_64 pl sz8))
      b plx ply (.Int (Int.ofNat vx.toNat)) (.Int (Int.ofNat vy.toNat)) BackX BackY $$ Hhx Hhy
    let pl_b := if b then plx else ply
    let v_b := if b then vx else vy
    let Back_b : MrValue → IProp GF := fun w =>
      iprop(BackX (if b then w else .Int (Int.ofNat vx.toNat)) ∗ BackY (if b then .Int (Int.ofNat vy.toNat) else w))
    -- [5] Switch(Move(_6))
    let Q_join : Thread (BasicMem X86_64) → IProp GF := fun th_br => iprop(
      ⌜Thread.SameRuntime st5.th th_br⌝ ∗
      live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Bool b) .Bool ∗
      live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Ptr plx.ptr) refMutU64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id3 p3.addr) (.own 1) (.Ptr ply.ptr) refMutU64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Ptr pl_b.ptr) refMutU64Ty ∗
      borrowsMutRefD pc0.env u64Ty sz8 pl_b (.Int (Int.ofNat v_b.toNat)) Back_b)
    iapply (last_switch_bool' rfl Q_join)
    · iintro %mOp %mmOp %⟨hop, hvi⟩
      rw [hctx_krate, hctx_ptr, hpc_bdl] at hop
      rw [hpc_bdl, hpc_prog] at hvi
      have hmOp_eq : mOp = .Load (.Local 6) := borrows_opLowers_moveLocal hop
      subst hmOp_eq
      rw [borrows_valueInst_loadLocal hvi]
      ihave #Hlp6_5 := mkLp_st4 fr5_s 6 id6 ba6 .Bool sz1 al0 hfn5_s' (by rw [hloc5_s]; exact hget6_6) hmfn_l6 $$ Hinfo6
      ihave Hlv6 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st5.th fr5_s 6 id6 ba6 .Bool sz1 al0 (.own 1) (.Bool b)
        (by rw [hst5_eq, Thread.curFrame_append_singleton]) (by rw [hpc_prog]; exact borrows_bool_wf _)
        borrows_bool_noSafePtrs $$ Hlp6_5 Hp6
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
        [Hch Hun5 Hp1 Hp2 Hp3 Htok0 Hun0 Htok1 Htok2 Htok3 Htok4 Hun4 Htok5 Htok6 Htok] Hlv6
      iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp6'⟩; subst hvb htyb
      iexists b
      cases b
      · -- b = false -> arm 1: _5 := Ref(*_3)
        iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
        isplitl [Hp6' Hun5 Hp2 Hp3 Hch]
        · iintro %st_br %hst_br
          dsimp only [MiniRust.LLBC.Block.statements]
          have hsame_br : Thread.SameRuntime st5.th st_br.th := hst_br
          rcases borrows_sameRuntime_frame hst_br hst5_eq with ⟨fr_br, hbr_eq, hfn_br, hloc_br⟩
          have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn5_s'
          ihave #Hlp5_br := mkLp_st4 fr_br 5 id5 ba5 refMutU64Ty sz8 al8 hfn_br'
            (by rw [hloc_br, hloc5_s]; exact hget5_6) hmfn_l5 $$ Hinfo5
          ihave #Hlp3_br := mkLp_st4 fr_br 3 id3 p3.addr refMutU64Ty sz8 al8 hfn_br'
            (by rw [hloc_br, hloc5_s]; exact hget3_6) hmfn_l3 $$ Hinfo3
          iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st_br)
            hpc_bdl hpc_prog hcb 5 3 .Mut (Or.inl rfl) fr_br (by rw [hbr_eq, Thread.curFrame_append_singleton])
            id5 ba5 sz8 al8 id3 p3.addr sz8 al8 ply (.Int (Int.ofNat vy.toNat)) Back_b)
            $$ Hlp5_br Hlp3_br Hun5 Hp3 [Hch]
          · dsimp only [borrowsMutRefD, pl_b, v_b, Back_b]; simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hch
          iintro Hp5_br Hp3_br Hch_br %st_end %hst_end
          iapply last_nil; dsimp only [LAstPost.switchBranch, Q_join]
          isplitr; · (ipureintro; exact hsame_br.trans hst_end)
          dsimp only [pl_b, v_b, Back_b]; simp only [Bool.false_eq_true, ↓reduceIte]
          iframe Hp6' Hp2 Hp3_br Hp5_br Hch_br
        · iintro %th_j %st_j %hst_j ⟨%hsame_j, Hp6', Hp2_j, Hp3_j, Hp5_j, Hch_j⟩
          rcases borrows_sameRuntime_frame (hsame_j.trans hst_j) hst5_eq with ⟨fr_j, hst_j_eq, hfn_j, hloc_j⟩
          have hfn_j' : fr_j.func = ctx.mfn := hfn_j.trans hfn5_s'
          have hloc_j' : fr_j.locals = fr6.locals := hloc_j.trans hloc5_s
          iapply (chooseMut_tail TermPost hpc_bdl hpc_prog hcb hmfn_eq hctx_sb hret_ty_eq false plx ply vx vy BackX BackY
            hplx_meta hply_meta ret_ptr p1 p2 p3 id0 id1 id2 id3 id4 id5 id6 ba4 ba5 ba6
            hprov0 hprov1 hprov2 hprov3 fr0 fr4 fr5 fr6 fr_j st_j hst_j_eq hfn_j'
            hperm0 hget4_none hget5_none4 hget6_none5 (by rw [← hfr_sl4_eq]; exact hloc4)
            (by rw [← hfr_sl5_eq]; exact hloc5) (by rw [← hfr_sl6_eq]; exact hloc6) hloc_j' hget0_5 hget4_5 hget4_6 hget5_6 hget6_6)
            $$ Hinfo0 Hinfo4 Hinfo5 Hinfo6 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2_j Htok3 Hp3_j Htok4 Hun4 Htok5 Hp5_j Htok6 Hp6' Htok Hch_j
      · -- b = true -> arm 0: SL 7; _7 := Ref(*_2); _5 := Ref(*_7); SD 7
        iexists _; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
        isplitl [Hp6' Hun5 Hp2 Hp3 Hch]
        · iintro %st_br %hst_br
          dsimp only [MiniRust.LLBC.Block.statements]
          have hsame_br : Thread.SameRuntime st5.th st_br.th := hst_br
          rcases borrows_sameRuntime_frame hst_br hst5_eq with ⟨fr_br, hbr_eq, hfn_br, hloc_br⟩
          have hfn_br' : fr_br.func = ctx.mfn := hfn_br.trans hfn5_s'
          have hloc_br' : fr_br.locals = fr6.locals := hloc_br.trans hloc5_s
          -- SL 7
          have hnot7 : Bool.or ((7 : Nat) == 0) (decide (7 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
          iapply (last_storageLive_raw_fresh' hnot7 hmfn_l7 borrows_refMutU64_layout (borrows_refMutU64_wf _))
          iintro %fr_sl7 %⟨hst_sl7, _, _⟩
          have hfr_sl7_eq : fr_sl7 = fr_br := by
            have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl7.symm.trans hbr_eq)
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
            exact hrev.1
          isplitr; · (ipureintro; rw [hfr_sl7_eq, hloc_br']; exact hget7_none6)
          iintro %id7 %ba7 %fr7 %st_a0 %⟨_, _, _, _, hfn7, hloc7, hother7, hst_a0⟩ Htok7 Hun7
          irevert Hun7; rw [borrows_stackPlace_widen_eq]; iintro Hun7
          icases stackSlotTok_extract_info id7 .Stack ba7 sz8 al8 $$ Htok7 with ⟨Htok7, #Hinfo7⟩
          have hget7_7 : fr7.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
            rw [hloc7]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
          have hget2_7 : fr7.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
            rw [hother7 _ (by decide), hfr_sl7_eq, hloc_br']; exact hget2_6
          have hget5_7 : fr7.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
            rw [hother7 _ (by decide), hfr_sl7_eq, hloc_br']; exact hget5_6
          -- _7 := Ref(*_2)
          ihave #Hlp7_a0 := mkLp_st4 fr7 7 id7 ba7 refMutU64Ty sz8 al8 hfn7 hget7_7 hmfn_l7 $$ Hinfo7
          ihave #Hlp2_a0 := mkLp_st4 fr7 2 id2 p2.addr refMutU64Ty sz8 al8 hfn7 hget2_7 hmfn_l2 $$ Hinfo2
          iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st_a0)
            hpc_bdl hpc_prog hcb 7 2 .Mut (Or.inl rfl) fr7 (by rw [hst_a0, Thread.curFrame_append_singleton])
            id7 ba7 sz8 al8 id2 p2.addr sz8 al8 plx (.Int (Int.ofNat vx.toNat)) Back_b)
            $$ Hlp7_a0 Hlp2_a0 Hun7 Hp2 [Hch]
          · dsimp only [borrowsMutRefD, pl_b, v_b, Back_b]; simp only [↓reduceIte]; iexact Hch
          iintro Hp7_a1 Hp2_a1 Hch_a1 %st_a1 %hst_a1
          rcases borrows_sameRuntime_frame hst_a1 hst_a0 with ⟨fr_a1, hst_a1_eq, hfn_a1, hloc_a1⟩
          have hfn_a1' : fr_a1.func = ctx.mfn := hfn_a1.trans hfn7
          -- _5 := Ref(*_7)
          ihave #Hlp5_a1 := mkLp_st4 fr_a1 5 id5 ba5 refMutU64Ty sz8 al8 hfn_a1'
            (by rw [hloc_a1]; exact hget5_7) hmfn_l5 $$ Hinfo5
          ihave #Hlp7_a1 := mkLp_st4 fr_a1 7 id7 ba7 refMutU64Ty sz8 al8 hfn_a1'
            (by rw [hloc_a1]; exact hget7_7) hmfn_l7 $$ Hinfo7
          iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st_a1)
            hpc_bdl hpc_prog hcb 5 7 .Mut (Or.inl rfl) fr_a1 (by rw [hst_a1_eq, Thread.curFrame_append_singleton])
            id5 ba5 sz8 al8 id7 ba7 sz8 al8 plx (.Int (Int.ofNat vx.toNat)) Back_b)
            $$ Hlp5_a1 Hlp7_a1 Hun5 Hp7_a1 Hch_a1
          iintro Hp5_a2 Hp7_a2 Hch_a2 %st_a2 %hst_a2
          rcases borrows_sameRuntime_frame hst_a2 hst_a1_eq with ⟨fr_a2, hst_a2_eq, _, hloc_a2⟩
          -- SD 7
          iapply (last_storageDead_raw_live' hnot7 hmfn_l7 borrows_refMutU64_layout (borrows_refMutU64_wf _))
          iintro %fr_sd7 %⟨hst_sd7, _, _⟩
          have hfr_sd7_eq : fr_sd7 = fr_a2 := by
            have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd7.symm.trans hst_a2_eq)
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
            exact hrev.1
          iexists id7, ⟨ba7, some (id7, ())⟩, (.Ptr plx.ptr)
          isplitr; · (ipureintro; exact ⟨by rw [hfr_sd7_eq, hloc_a2, hloc_a1]; exact hget7_7, rfl⟩)
          isplitl [Htok7]; · iexact Htok7
          isplitl [Hp7_a2]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp7_a2)
          iintro %locs_sd7 %fr_a3 %st_a3 %⟨hrem7, _, _, _, _, hloc_a3, hst_a3⟩
          have hloc_a3_eq : locs_sd7 = fr6.locals := by
            rw [hfr_sd7_eq, hloc_a2, hloc_a1, hloc7, hfr_sl7_eq, hloc_br'] at hrem7
            rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr6.locals { raw := mkName 7 } _ hget7_none6] at hrem7
            injection hrem7 with _ h_eq; exact h_eq.symm
          iapply last_nil; dsimp only [LAstPost.switchBranch, Q_join]
          isplitr
          · ipureintro
            rcases st_a3.exists_frame with ⟨fr_a3_ex, hst_a3_ex, hfn_a3_ex, hspa_a3_ex, hextra_a3_ex, _, _⟩
            have hfr_a3_ex_eq : fr_a3_ex = fr_a3 := by
              have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_a3_ex.symm.trans hst_a3)
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
              exact hrev.1
            rcases st5.exists_frame with ⟨fr5_ex, hst5_ex, hfn5_ex, hspa5_ex, hextra5_ex, _, _⟩
            have hfr5_ex_eq : fr5_ex = fr5_s := by
              have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst5_ex.symm.trans hst5_eq)
              simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
              exact hrev.1
            exact ⟨ci.callers ++ [ci.caller_fr], fr5_s, fr_a3, ci.up, hst5_eq, hst_a3,
              by rw [← hfr_a3_ex_eq, ← hfr5_ex_eq]; exact hfn_a3_ex.trans hfn5_ex.symm,
              by rw [hloc_a3, hloc_a3_eq, hloc5_s],
              by rw [← hfr_a3_ex_eq, ← hfr5_ex_eq]; exact hspa_a3_ex.trans hspa5_ex.symm,
              by rw [← hfr_a3_ex_eq, ← hfr5_ex_eq]; exact hextra_a3_ex.trans hextra5_ex.symm⟩
          dsimp only [pl_b, v_b, Back_b]; simp only [↓reduceIte]
          iframe Hp6' Hp2_a1 Hp3 Hp5_a2 Hch_a2
        · iintro %th_j %st_j %hst_j ⟨%hsame_j, Hp6', Hp2_j, Hp3_j, Hp5_j, Hch_j⟩
          rcases borrows_sameRuntime_frame (hsame_j.trans hst_j) hst5_eq with ⟨fr_j, hst_j_eq, hfn_j, hloc_j⟩
          have hfn_j' : fr_j.func = ctx.mfn := hfn_j.trans hfn5_s'
          have hloc_j' : fr_j.locals = fr6.locals := hloc_j.trans hloc5_s
          iapply (chooseMut_tail TermPost hpc_bdl hpc_prog hcb hmfn_eq hctx_sb hret_ty_eq true plx ply vx vy BackX BackY
            hplx_meta hply_meta ret_ptr p1 p2 p3 id0 id1 id2 id3 id4 id5 id6 ba4 ba5 ba6
            hprov0 hprov1 hprov2 hprov3 fr0 fr4 fr5 fr6 fr_j st_j hst_j_eq hfn_j'
            hperm0 hget4_none hget5_none4 hget6_none5 (by rw [← hfr_sl4_eq]; exact hloc4)
            (by rw [← hfr_sl5_eq]; exact hloc5) (by rw [← hfr_sl6_eq]; exact hloc6) hloc_j' hget0_5 hget4_5 hget4_6 hget5_6 hget6_6)
            $$ Hinfo0 Hinfo4 Hinfo5 Hinfo6 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2_j Htok3 Hp3_j Htok4 Hun4 Htok5 Hp5_j Htok6 Hp6' Htok Hch_j

end ChooseMut

/-! ## Section 4: Call Lowering Helpers & Structured LLBC AST Verification of `inc_chosen` (`fd 4`, `mfn 2`) -/

section CallHelpers

@[reducible] def llbcU64TraitRefs : List MiniRust.LLBC.TraitRef :=
  [ { kind := .BuiltinOrAuto false
        [{ kind := .BuiltinOrAuto false [] [] false, traitDeclId := 3,
           traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } }]
        [] false,
      traitDeclId := 0,
      traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } },
    { kind := .TraitImpl { id := 0, generics := { types := [], constGenerics := [], traitRefs := [] } },
      traitDeclId := 2,
      traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } },
    { kind := .BuiltinOrAuto true [] [] false,
      traitDeclId := 1,
      traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } } ]

@[reducible] def llbcTupleU64Bool : MiniRust.LLBC.Ty :=
  .Adt {
    id := 3,
    generics := {
      types := [llbcU64, llbcBool],
      constGenerics := [],
      traitRefs := [
        { kind := .BuiltinOrAuto false
            [{ kind := .BuiltinOrAuto false [] [] false, traitDeclId := 3,
               traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } }]
            [] false,
          traitDeclId := 0,
          traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } },
        { kind := .BuiltinOrAuto true [] [] false,
          traitDeclId := 1,
          traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } },
        { kind := .BuiltinOrAuto true [] [] false,
          traitDeclId := 1,
          traitGenerics := { types := [llbcBool], constGenerics := [], traitRefs := [] } }
      ]
    },
    builtin := some (.Tuple 2)
  }

@[reducible] def emptyMonoEnv : MonoEnv :=
  { tyArgs := [], constArgs := [], traitArgs := [] }

theorem borrows_fnPtrLowers_fun_empty {fid : MiniRust.LLBC.FunDeclId}
    {regs : List MiniRust.LLBC.Region} {callee : PolyCallee}
    (h : FnPtrLowers borrowsCrate 8 borrowsBundle
      { kind := .Fun fid, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } } callee) :
    callee = .Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] } := by
  cases callee with
  | Fun fr =>
    unfold FnPtrLowers checkFnPtrLowers at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases fr with ⟨id, ta, ca, tr⟩; dsimp only at h
    have hta : ta = [] := by
      cases ta with | nil => rfl | cons _ _ => rw [checkTyListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.1.1.2)
    have hca : ca = [] := by
      cases ca with | nil => rfl | cons _ _ => rw [checkConstListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.1.2)
    have htr : tr = [] := by
      cases tr with | nil => rfl | cons _ _ => rw [checkTraitRefListLowersAux.eq_def] at h; exact False.elim (Bool.false_ne_true h.2)
    rcases h with ⟨⟨⟨rfl, _⟩, _⟩, _⟩; subst hta hca htr; rfl
  | _ => unfold FnPtrLowers checkFnPtrLowers at h; cases h

theorem borrows_calleeInst_fun_empty {fid : MiniRust.LLBC.FunDeclId} {fnName : FnName}
    (hci : CalleeInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnv
      (.Fun { funId := fid, typeArgs := [], constArgs := [], traitRefs := [] }) (some fnName)) :
    borrowsTbl.fnOfKey { funId := fid, env := emptyMonoEnv } = some fnName := by
  cases hci
  · rename_i key _ hres htbl _
    simp only [resolveCalleeFull?, List.mapM, bind, Except.bind, Pure.pure] at hres
    cases hres; exact htbl
  · rename_i hres _ _; simp only [resolveCalleeFull?, List.mapM, bind, Except.bind, Pure.pure] at hres; cases hres
  · rename_i hres _ _ _; simp only [resolveCalleeFull?, List.mapM, bind, Except.bind, Pure.pure] at hres; cases hres
  · rename_i hres _ _ _ _; simp only [resolveCalleeFull?, List.mapM, bind, Except.bind, Pure.pure] at hres; cases hres
  · rename_i hres _ _ _; simp only [resolveCalleeFull?, List.mapM, bind, Except.bind, Pure.pure] at hres; cases hres

theorem borrows_fnPtrLowers_u64_arith {fid : MiniRust.LLBC.FunDeclId}
    {regs : List MiniRust.LLBC.Region} {callee : PolyCallee}
    (h : FnPtrLowers borrowsCrate 8 borrowsBundle
      { kind := .Fun fid, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs, regions := regs } }
      callee) :
    callee = .Fun { funId := fid, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] } := by
  cases callee with
  | Fun fr =>
    unfold FnPtrLowers checkFnPtrLowers at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases fr with ⟨id, ta, ca, tr⟩; dsimp only at h
    rcases h with ⟨⟨⟨rfl, hta⟩, hca⟩, htr⟩
    have hta' : ta = [5] := by
      rcases ta with _ | ⟨t0, _ | _⟩
      · have h0 : checkTyListLowersAux borrowsCrate 8 borrowsBundle [llbcU64] [] 64 = false := by cbv
        rw [h0] at hta; cases hta
      · change (checkTyLowersAux borrowsCrate 8 borrowsBundle llbcU64 t0 64 && true) = true at hta
        simp only [Bool.and_true] at hta
        rw [borrows_tyLowers_u64 hta]
      · rename_i t1 rest_ta
        change (checkTyLowersAux borrowsCrate 8 borrowsBundle llbcU64 t0 64 &&
          checkTyListLowersAux borrowsCrate 8 borrowsBundle [] (t1 :: rest_ta) 64) = true at hta
        have hnil : checkTyListLowersAux borrowsCrate 8 borrowsBundle [] (t1 :: rest_ta) 64 = false := rfl
        rw [hnil, Bool.and_false] at hta; cases hta
    have hca' : ca = [] := by
      cases ca with
      | nil => rfl
      | cons ch ct =>
        have hnil : checkConstListLowersAux borrowsCrate 8 borrowsBundle [] (ch :: ct) 64 = false := rfl
        rw [hnil] at hca; cases hca
    have htr' : tr = [4, 8, 2] := by
      rcases tr with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, tr'⟩⟩⟩⟩
      · have h0 : checkTraitRefListLowersAux borrowsCrate 8 borrowsBundle llbcU64TraitRefs [] 64 = false := rfl
        rw [h0] at htr; cases htr
      · change (_ && false) = true at htr; rw [Bool.and_false] at htr; cases htr
      · change (_ && (_ && false)) = true at htr; rw [Bool.and_false, Bool.and_false] at htr; cases htr
      · dsimp only [llbcU64TraitRefs] at htr
        have h12 : (checkTraitRefLowersAux borrowsCrate 8 borrowsBundle
            (llbcU64TraitRefs[0]'(by decide)) t0 64 &&
            (checkTraitRefLowersAux borrowsCrate 8 borrowsBundle
              (llbcU64TraitRefs[1]'(by decide)) t1 64 &&
            (checkTraitRefLowersAux borrowsCrate 8 borrowsBundle
              (llbcU64TraitRefs[2]'(by decide)) t2 64 && true))) = true := htr
        simp only [Bool.and_true, Bool.and_eq_true] at h12
        rcases h12 with ⟨ht0, ht1, ht2⟩
        have ht0_eq : t0 = 4 := by
          dsimp only [llbcU64TraitRefs] at ht0
          rcases t0 with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · rfl
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · exfalso; revert ht0; cbv; intro h; cases h
          · have hnone : borrowsBundle.traitRefs[k + 9]? = none := Array.getElem?_eq_none (by change 9 ≤ k + 9; omega)
            unfold checkTraitRefLowersAux at ht0
            rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 9 from by omega, hnone] at ht0; cases ht0
        have ht1_eq : t1 = 8 := by
          dsimp only [llbcU64TraitRefs] at ht1
          rcases t1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · exfalso; revert ht1; cbv; intro h; cases h
          · rfl
          · have hnone : borrowsBundle.traitRefs[k + 9]? = none := Array.getElem?_eq_none (by change 9 ≤ k + 9; omega)
            unfold checkTraitRefLowersAux at ht1
            rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 9 from by omega, hnone] at ht1; cases ht1
        have ht2_eq : t2 = 2 := by
          dsimp only [llbcU64TraitRefs] at ht2
          rcases t2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · rfl
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · exfalso; revert ht2; cbv; intro h; cases h
          · have hnone : borrowsBundle.traitRefs[k + 9]? = none := Array.getElem?_eq_none (by change 9 ≤ k + 9; omega)
            unfold checkTraitRefLowersAux at ht2
            rw [show k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 9 from by omega, hnone] at ht2; cases ht2
        subst ht0_eq ht1_eq ht2_eq; rfl
      · change (_ && (_ && (_ && false))) = true at htr; rw [Bool.and_false, Bool.and_false, Bool.and_false] at htr; cases htr
    subst hta' hca' htr'; rfl
  | _ => unfold FnPtrLowers checkFnPtrLowers at h; cases h

private def u64ArithMonoEnv : MonoEnv :=
  { tyArgs := [borrows_r_u64], constArgs := [],
    traitArgs := [.Builtin 0 [] false, .Impl 0 [] [] [], .NoopDestruct],
    traitArgParents := [.ofBuiltin [(.Builtin 3 [] false, .empty)], .empty, .empty] }

private theorem borrows_resolveCalleeFull_u64_arith (fid : Nat) :
    resolveCalleeFull? X86_64 borrowsBundle emptyMonoEnv
      (.Fun { funId := fid, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] }) =
    .ok (.mono { funId := fid, env := u64ArithMonoEnv }) := by
  unfold resolveCalleeFull?
  have h5 : ([5] : List PolyTyId).mapM (resolvePoly? X86_64 borrowsBundle emptyMonoEnv · true) =
      .ok [borrows_r_u64] := by cbv
  have htr : resolveTraitRefsWithParents? X86_64 borrowsBundle emptyMonoEnv [4, 8, 2] =
      .ok ([.Builtin 0 [] false, .Impl 0 [] [] [], .NoopDestruct],
        [.ofBuiltin [(.Builtin 3 [] false, .empty)], .empty, .empty]) := by cbv
  simp only [h5, htr, List.mapM_nil, bind, Except.bind, Pure.pure, Except.pure]
  rfl

private theorem borrows_tbl_fnOfKey_10 :
    borrowsTbl.fnOfKey { funId := 10, env := u64ArithMonoEnv } = some ⟨mkName 7⟩ := by
  cbv

private theorem borrows_tbl_fnOfKey_12 :
    borrowsTbl.fnOfKey { funId := 12, env := u64ArithMonoEnv } = some ⟨mkName 10⟩ := by
  cbv

theorem borrows_calleeInst_u64_add {fnName : FnName}
    (hci : CalleeInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnv
      (.Fun { funId := 10, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] }) (some fnName)) :
    fnName = ⟨mkName 7⟩ := by
  cases hci
  · rename_i key _ hres htbl _
    rw [borrows_resolveCalleeFull_u64_arith] at hres
    injection hres with h'; cases h'
    rw [borrows_tbl_fnOfKey_10] at htbl
    exact (Option.some.inj htbl).symm
  · rename_i hres _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres

theorem borrows_calleeInst_u64_sub {fnName : FnName}
    (hci : CalleeInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnv
      (.Fun { funId := 12, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] }) (some fnName)) :
    fnName = ⟨mkName 10⟩ := by
  cases hci
  · rename_i key _ hres htbl _
    rw [borrows_resolveCalleeFull_u64_arith] at hres
    injection hres with h'; cases h'
    rw [borrows_tbl_fnOfKey_12] at htbl
    exact (Option.some.inj htbl).symm
  · rename_i hres _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_u64_arith] at hres; cases hres

theorem borrows_opLowers_constU64 {n : Nat} {mOp : PolyValueExpr}
    (hop : OperandLowers borrowsCrate 8 borrowsBundle
      (.Const { kind := .Integer { ty := .Unsigned .U64, value := n }, ty := llbcU64 }) mOp) :
    mOp = .Constant (.Int (Int.ofNat n) u64IntTy) 5 := by
  cases mOp with
  | Constant c pt =>
    dsimp only [OperandLowers, checkOperandLowers, checkOperandLowersAux, checkConstOperandLowers,
      checkConstLowers] at hop
    simp only [Bool.and_eq_true] at hop
    obtain ⟨hc, hpt⟩ := hop
    cases c with
    | Int i it =>
      dsimp only [checkConstLowersAux] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.1, hc.2, borrows_tyLowers_u64 hpt]; rfl
    | _ => cases hc
  | _ => cases hop

theorem borrows_valueInst_constU64 {tbl : MonoTables} {monoEnv : MonoEnv} {n : Int} {mmV : ValueExpr}
    (hv : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv (.Constant (.Int n u64IntTy) 5) mmV) :
    mmV = .Constant (.Int n) u64Ty := by
  cases hv with
  | constant _ _ _ _ hres _ hci =>
    rw [borrows_resolvePolyTy_u64] at hres; cases hres
    cases hci with
    | intPlain _ _ _ _ => rfl
  | constantEnumInt _ _ _ _ _ _ _ _ _ hres _ =>
    rw [borrows_resolvePolyTy_u64] at hres; cases hres
  | constantUnitInt _ _ _ _ _ hres =>
    rw [borrows_resolvePolyTy_u64] at hres; cases hres

end CallHelpers

private theorem borrows_tbl_fnOfKey_3 :
    borrowsTbl.fnOfKey { funId := 3, env := emptyMonoEnv } = some ⟨mkName 9⟩ := by
  cbv

section IncChosen

def incChosenSpec {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (b : Bool) (plx ply : MrPlace) (vx vy : UInt64)
    (_hnoov : (if b then vx else vy).toNat + 1 < 2 ^ 64) : LFnSpec GF :=
  { Pre := fun _ args => iprop(
      ⌜args = [(.Bool b, .Bool), (.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)] ∧
        plx.aligned = true ∧ plx.ptr.metadata = none ∧
        ply.aligned = true ∧ ply.ptr.metadata = none⌝ ∗
      live_place_pts X86_64 pc.env plx (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc.env ply (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8)
    Post := fun _ rv => iprop(
      ⌜rv = unitValue⌝ ∗
      live_place_pts X86_64 pc.env plx (.own 1)
        (.Int (Int.ofNat (if b then vx + 1 else vx).toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc.env ply (.own 1)
        (.Int (Int.ofNat (if b then vy else vy + 1).toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8) }

private theorem incChosenMfn_l0 : incChosenMfn.locals.get { raw := mkName 0 } = some unitTy := rfl
private theorem incChosenMfn_l1 : incChosenMfn.locals.get { raw := mkName 1 } = some .Bool := rfl
private theorem incChosenMfn_l2 : incChosenMfn.locals.get { raw := mkName 2 } = some refMutU64Ty := rfl
private theorem incChosenMfn_l3 : incChosenMfn.locals.get { raw := mkName 3 } = some refMutU64Ty := rfl
private theorem incChosenMfn_l4 : incChosenMfn.locals.get { raw := mkName 4 } = some refMutU64Ty := rfl
private theorem incChosenMfn_l5 : incChosenMfn.locals.get { raw := mkName 5 } = some .Bool := rfl
private theorem incChosenMfn_l6 : incChosenMfn.locals.get { raw := mkName 6 } = some refMutU64Ty := rfl
private theorem incChosenMfn_l7 : incChosenMfn.locals.get { raw := mkName 7 } = some refMutU64Ty := rfl
private theorem incChosenMfn_l8 : incChosenMfn.locals.get { raw := mkName 8 } = some u64Ty := rfl
private theorem incChosenMfn_l9 : incChosenMfn.locals.get { raw := mkName 9 } = some tupleU64BoolTy := rfl

private theorem borrows_chooseMutMfn_wf : Function.Wf X86_64 chooseMutMfn borrowsMonoProg := by
  cbv

private theorem borrows_chooseMutMfn_localsValid : Function.localsValidSize X86_64 chooseMutMfn = true := by
  cbv

private theorem borrows_addOverflowMfn_wf : Function.Wf X86_64 addOverflowMfn borrowsMonoProg := by
  cbv

private theorem borrows_addOverflowMfn_localsValid : Function.localsValidSize X86_64 addOverflowMfn = true := by
  cbv

private theorem borrows_abi_refMutU64 : checkAbiCompatibility refMutU64Ty refMutU64Ty = .ret true := by cbv
private theorem borrows_abi_u64 : checkAbiCompatibility u64Ty u64Ty = .ret true := by cbv
private theorem borrows_abi_bool : checkAbiCompatibility .Bool .Bool = .ret true := by cbv
private theorem borrows_abi_tupleU64Bool : checkAbiCompatibility tupleU64BoolTy tupleU64BoolTy = .ret true := by cbv
private theorem borrows_not_hasSafePtr_refMutU64 : (!tyHasSafePtr refMutU64Ty) = false := by cbv

private theorem borrows_argsInst_threeMoveLocals (n1 n2 n3 : Nat) {t1 t2 t3 : MiniRust.LLBC.Ty}
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle
      [.Move { kind := .Local n1, ty := t1 }, .Move { kind := .Local n2, ty := t2 }, .Move { kind := .Local n3, ty := t3 }]
      cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnv) cargs mArgs) :
    mArgs = [.InPlace (.Local ⟨mkName n1⟩), .InPlace (.Local ⟨mkName n2⟩), .InPlace (.Local ⟨mkName n3⟩)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | ⟨ca3, _ | _⟩⟩⟩ <;>
    simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2, hca3⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;>
    simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;>
    simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca2
  rcases ca3 with ⟨pv3⟩ | ⟨pp3⟩ <;>
    simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca3
  rw [borrows_placeLowers_local hca1, borrows_placeLowers_local hca2, borrows_placeLowers_local hca3] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hrest2 =>
  cases hrest2 with | cons ha3 hnil =>
  cases hnil with | nil =>
  cases ha1 with | inPlace _ mp1 hp1 =>
  cases ha2 with | inPlace _ mp2 hp2 =>
  cases ha3 with | inPlace _ mp3 hp3 =>
  rw [borrows_placeInst_local hp1, borrows_placeInst_local hp2, borrows_placeInst_local hp3]

private abbrev incChosenTailStmts (reg4 : MiniRust.LLBC.Region) : List MiniRust.LLBC.Statement :=
  [ .StorageDead 7, .StorageDead 6, .StorageDead 5, .StorageLive 8,
    .Assign (llbcLocalU64 8) (.Use (.Copy (llbcDerefLocalU64 4 .Mut reg4)) true),
    .Call { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
            args := [.Copy (llbcLocalU64 8), .Const { kind := .Integer { ty := .Unsigned .U64, value := 1 }, ty := llbcU64 }] }
      { kind := .Local 9, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] },
    .Assert { cond := .Move { kind := .Projection { kind := .Local 9, ty := llbcTupleU64Bool } (.Field none 1), ty := llbcBool },
              expected := false } { statements := [.UndefinedBehavior] },
    .Assign (llbcDerefLocalU64 4 .Mut reg4)
      (.Use (.Move { kind := .Projection { kind := .Local 9, ty := llbcTupleU64Bool } (.Field none 0), ty := llbcU64 }) true),
    .StorageDead 8,
    .Assign (llbcUnitPlace 0) (.Aggregate (.Adt llbcUnitRef none none) []),
    .StorageDead 4,
    .Return ]

private abbrev incChosenCallStmts : List MiniRust.LLBC.Statement :=
  .Call { func := .Regular { kind := .Fun 3, generics := { types := [], constGenerics := [], traitRefs := [], regions := [.Body 9] } },
          args := [.Move (llbcLocalBool 5), .Move (llbcRefMutU64 6 (.Body 4)), .Move (llbcRefMutU64 7 (.Body 5))] }
    (llbcRefMutU64 4 (.Body 3)) { statements := [.UndefinedBehavior] } ::
  incChosenTailStmts (.Body 3)

private theorem incChosen_tail {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hpc_bdl : pc0.bundle = borrowsBundle) (hpc_prog : pc0.env.prog = borrowsMonoProg)
    {sem : SemCtx X86_64 GF pc0} (ctx : AstFunCtx X86_64 GF pc0 sem) (ci : AstCallerInfo X86_64 ctx)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (htbl_eq : ctx.tbl = borrowsTbl) (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnv)
    (hmfn_eq : ctx.mfn = incChosenMfn) (hctx_sb : ctx.sb.argCount = 3)
    (hret_ty_eq : ci.callee_ret_ty = unitTy)
    (b : Bool) (plx ply : MrPlace) (vx vy : UInt64) (hnoov : (if b then vx else vy).toNat + 1 < 2 ^ 64)
    (ret_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id4 id5 id6 id7 id9 : AllocId)
    (ba4 ba5 ba6 ba7 ba9 : Address)
    (hba9 : 0 < ba9) (hal9 : al8.isAligned ba9 = true)
    (hinb16_9 : SpecInt.inBounds (ba9 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ()))
    (hprov3 : p3.provenance = some (id3, ()))
    (hret_eq : { addr := ret_ptr.addr, provenance := some (id0, ()) } = ret_ptr)
    (hp1_eq : { addr := p1.addr, provenance := some (id1, ()) } = p1)
    (hp2_eq : { addr := p2.addr, provenance := some (id2, ()) } = p2)
    (hp3_eq : { addr := p3.addr, provenance := some (id3, ()) } = p3)
    (hplx_meta : plx.ptr.metadata = none) (hply_meta : ply.ptr.metadata = none)
    (fr0 fr9 fr4 fr5 fr6 fr7 fr10 : StackFrame (BasicMem X86_64))
    (hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) })
    (hperm0 : fr0.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)]))
    (hget_none0 : ∀ k, k ∈ [4, 5, 6, 7, 8, 9] → fr0.locals.get ⟨mkName k⟩ = none)
    (hloc9_eq : fr9.locals = fr0.locals.insertOnly { raw := mkName 9 } ⟨ba9, some (id9, ())⟩)
    (hloc4_eq : fr4.locals = fr9.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
    (hloc5_eq : fr5.locals = fr4.locals.insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩)
    (hloc6_eq : fr6.locals = fr5.locals.insertOnly { raw := mkName 6 } ⟨ba6, some (id6, ())⟩)
    (hloc7_eq : fr7.locals = fr6.locals.insertOnly { raw := mkName 7 } ⟨ba7, some (id7, ())⟩)
    (hloc10_eq : fr10.locals = fr7.locals) (_hfn10' : fr10.func = ctx.mfn)
    {reg4 : MiniRust.LLBC.Region}
    {st10 : AstState X86_64 ctx ci (incChosenTailStmts reg4)}
    (hst10_eq : st10.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr10], state := .Enabled, unwind_payloads := ci.up }) :
    let pl_r := if b then plx else ply
    let v_r := if b then vx else vy
    let Back_r : MrValue → IProp GF := fun w =>
      iprop((live_place_pts X86_64 pc0.env plx (.own 1) (if b then w else .Int (Int.ofNat vx.toNat)) u64Ty ∗
            live_place_inbounds X86_64 plx sz8) ∗
            (live_place_pts X86_64 pc0.env ply (.own 1) (if b then .Int (Int.ofNat vy.toNat) else w) u64Ty ∗
            live_place_inbounds X86_64 ply sz8))
    alloc_info id0 .Stack ret_ptr.addr sz0 al0 -∗
    alloc_info id1 .Stack p1.addr sz1 al0 -∗
    alloc_info id2 .Stack p2.addr sz8 al8 -∗
    alloc_info id3 .Stack p3.addr sz8 al8 -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) unitTy -∗
    stackSlotTok X86_64 id1 .Stack p1.addr sz1 al0 -∗
    live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Bool b) .Bool -∗
    stackSlotTok X86_64 id2 .Stack p2.addr sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Ptr plx.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id3 .Stack p3.addr sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id3 p3.addr) (.own 1) (.Ptr ply.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id4 .Stack ba4 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Ptr pl_r.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id5 .Stack ba5 sz1 al0 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id5 ba5) (.own 1) .Bool -∗
    stackSlotTok X86_64 id6 .Stack ba6 sz8 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id6 ba6) (.own 1) refMutU64Ty -∗
    stackSlotTok X86_64 id7 .Stack ba7 sz8 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id7 ba7) (.own 1) refMutU64Ty -∗
    stackSlotTok X86_64 id9 .Stack ba9 sz16 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy -∗
    borrowsMutRefD pc0.env u64Ty sz8 pl_r (.Int (Int.ofNat v_r.toNat)) Back_r -∗
    AstRetToken ctx ci TermPost ((incChosenSpec pc0 b plx ply vx vy hnoov).Post ci.γt) -∗
    LAstWP ctx ci TermPost ci.entryMask (incChosenTailStmts reg4) LAstPost.empty st10 := by
  intro pl_r v_r Back_r
  iintro #Hinfo0 #Hinfo1 #Hinfo2 #Hinfo3
    Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4_ret Htok5 Hun5 Htok6 Hun6 Htok7 Hun7 Htok9 Hun9 Hmut_r Htok
  icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
  icases stackSlotTok_extract_info id9 .Stack ba9 sz16 al8 $$ Htok9 with ⟨Htok9, #Hinfo9⟩
  ihave #Hinb9_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id9 .Stack ba9 sz16 al8 $$ Hinfo9
  ihave #Hinb9 : live_place_inbounds X86_64 (stackPlace id9 ba9) sz16 $$ []
  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb9_raw
  have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
      (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
      frX.func = ctx.mfn → frX.locals.get ⟨mkName lid⟩ = some ⟨baX, some (idX, ())⟩ →
      incChosenMfn.locals.get ⟨mkName lid⟩ = some tyX →
      alloc_info idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
    intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfnX, hmfn_eq]; exact hmfnX, hlocX⟩)
    iexact H
  have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot7 : Bool.or ((7 : Nat) == 0) (decide (7 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hnot8 : Bool.or ((8 : Nat) == 0) (decide (8 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
  have hget4_none9 : fr9.locals.get { raw := mkName 4 } = none := by
    rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 4 (by decide); decide
  have hget5_none4 : fr4.locals.get { raw := mkName 5 } = none := by
    rw [hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 5 (by decide); decide; decide
  have hget6_none5 : fr5.locals.get { raw := mkName 6 } = none := by
    rw [hloc5_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 6 (by decide); decide; decide; decide
  have hget7_none6 : fr6.locals.get { raw := mkName 7 } = none := by
    rw [hloc6_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc5_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 7 (by decide); decide; decide; decide; decide
  have hget7_10 : fr10.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
    rw [hloc10_eq, hloc7_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hget6_6 : fr6.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
    rw [hloc6_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hget5_5 : fr5.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc5_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hpl_r_meta : pl_r.ptr.metadata = none := by cases b <;> assumption
  have hget8_none4 : fr4.locals.get { raw := mkName 8 } = none := by
    rw [hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]; exact hget_none0 8 (by decide); decide; decide
  -- [10] StorageDead 7
  iapply (last_storageDead_raw_uninit' hnot7 (by rw [hmfn_eq]; exact incChosenMfn_l7) borrows_refMutU64_layout (borrows_refMutU64_wf _))
  iintro %fr_sd7 %⟨hst_sd7, _, _⟩
  have hfr_sd7_eq : fr_sd7 = fr10 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd7.symm.trans hst10_eq)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id7, ⟨ba7, some (id7, ())⟩
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd7_eq]; exact hget7_10, rfl⟩)
  isplitl [Htok7]; · iexact Htok7
  isplitl [Hun7]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun7)
  iintro %locs10 %fr11 %st11 %⟨hrem7, _, _, _, hfn11, hloc11, hst11⟩
  have hloc10_eq' : locs10 = fr6.locals := by
    rw [hfr_sd7_eq, hloc10_eq, hloc7_eq] at hrem7
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr6.locals { raw := mkName 7 } _ hget7_none6] at hrem7
    injection hrem7 with _ h_eq; exact h_eq.symm
  -- [11] StorageDead 6
  iapply (last_storageDead_raw_uninit' hnot6 (by rw [hmfn_eq]; exact incChosenMfn_l6) borrows_refMutU64_layout (borrows_refMutU64_wf _))
  iintro %fr_sd6 %⟨hst_sd6, _, _⟩
  have hfr_sd6_eq : fr_sd6 = fr11 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd6.symm.trans hst11)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id6, ⟨ba6, some (id6, ())⟩
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd6_eq, hloc11, hloc10_eq']; exact hget6_6, rfl⟩)
  isplitl [Htok6]; · iexact Htok6
  isplitl [Hun6]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun6)
  iintro %locs11 %fr12 %st12 %⟨hrem6, _, _, _, hfn12, hloc12, hst12⟩
  have hloc11_eq : locs11 = fr5.locals := by
    rw [hfr_sd6_eq, hloc11, hloc10_eq', hloc6_eq] at hrem6
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr5.locals { raw := mkName 6 } _ hget6_none5] at hrem6
    injection hrem6 with _ h_eq; exact h_eq.symm
  -- [12] StorageDead 5
  iapply (last_storageDead_raw_uninit' hnot5 (by rw [hmfn_eq]; exact incChosenMfn_l5) borrows_bool_layout (borrows_bool_wf _))
  iintro %fr_sd5 %⟨hst_sd5, _, _⟩
  have hfr_sd5_eq : fr_sd5 = fr12 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd5.symm.trans hst12)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  iexists id5, ⟨ba5, some (id5, ())⟩
  isplitr; · (ipureintro; exact ⟨by rw [hfr_sd5_eq, hloc12, hloc11_eq]; exact hget5_5, rfl⟩)
  isplitl [Htok5]; · iexact Htok5
  isplitl [Hun5]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun5)
  iintro %locs12 %fr13 %st13 %⟨hrem5, _, _, _, hfn13, hloc13, hst13⟩
  have hloc12_eq : locs12 = fr4.locals := by
    rw [hfr_sd5_eq, hloc12, hloc11_eq, hloc5_eq] at hrem5
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr4.locals { raw := mkName 5 } _ hget5_none4] at hrem5
    injection hrem5 with _ h_eq; exact h_eq.symm
  -- [13] StorageLive 8
  iapply (last_storageLive_raw_fresh' hnot8 (by rw [hmfn_eq]; exact incChosenMfn_l8) borrows_u64_layout (borrows_u64_wf _))
  iintro %fr_sl8 %⟨hst_sl8, _, _⟩
  have hfr_sl8_eq : fr_sl8 = fr13 := by
    have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl8.symm.trans hst13)
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
    exact hrev.1
  isplitr; · (ipureintro; rw [hfr_sl8_eq, hloc13, hloc12_eq]; exact hget8_none4)
  iintro %id8 %ba8 %fr14 %st14 %⟨_, _, _, _, hfn14, hloc14, hother14, hst14⟩ Htok8 Hun8
  irevert Hun8; rw [borrows_stackPlace_widen_eq]; iintro Hun8
  icases stackSlotTok_extract_info id8 .Stack ba8 sz8 al8 $$ Htok8 with ⟨Htok8, #Hinfo8⟩
  have hget8_14 : fr14.locals.get { raw := mkName 8 } = some ⟨ba8, some (id8, ())⟩ := by
    rw [hloc14]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hget4_14 : fr14.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hother14 _ (by decide), hfr_sl8_eq, hloc13, hloc12_eq, hloc4_eq]
    exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  ihave #Hlp8_14 := mkLp fr14 8 id8 ba8 u64Ty sz8 al8 hfn14 hget8_14 incChosenMfn_l8 $$ Hinfo8
  ihave #Hlp4_14 := mkLp fr14 4 id4 ba4 refMutU64Ty sz8 al8 hfn14 hget4_14 incChosenMfn_l4 $$ Hinfo4
  -- Open Hmut_r
  iunfold borrowsMutRefD at Hmut_r
  iunfold mutRefHandle at Hmut_r
  icases Hmut_r with ⟨⟨Hr_pts, #Hir_pts⟩, Hback_r⟩
  -- [14] _8 := Copy(*_4)
  iapply (borrows_step_copyDeref_u64 (ctx := ctx) (ci := ci) (st := st14)
    hpc_bdl hpc_prog hcb 8 4 .Mut true fr14 (by rw [hst14, Thread.curFrame_append_singleton])
    id8 ba8 sz8 al8 id4 ba4 sz8 al8 refMutU64Ty pl_r (Int.ofNat v_r.toNat)
    hpl_r_meta (borrows_u64_canRepresent v_r.toNat v_r.toBitVec.isLt) (Or.inl rfl)) $$
    Hlp8_14 Hlp4_14 Hun8 Hp4_ret Hr_pts Hir_pts
  iintro Hp8 Hp4_15 Hr_pts %st15 %hst15
  rcases borrows_sameRuntime_frame hst15 hst14 with ⟨fr15, hst15_eq, hfn15, hloc15⟩
  have hfn15' : fr15.func = ctx.mfn := hfn15.trans hfn14
  have hget8_15 : fr15.locals.get { raw := mkName 8 } = some ⟨ba8, some (id8, ())⟩ := by
    rw [hloc15]; exact hget8_14
  have hget9_15 : fr15.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by
    rw [hloc15, hother14 _ (by decide), hfr_sl8_eq, hloc13, hloc12_eq,
      hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne, hloc9_eq]
    exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    decide
  ihave #Hlp8_15 := mkLp fr15 8 id8 ba8 u64Ty sz8 al8 hfn15' hget8_15 incChosenMfn_l8 $$ Hinfo8
  -- [15] _9 := Call(add_with_overflow<u64>, [Copy(_8), Const(1)])
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := 9) rfl rfl
      tupleU64BoolTy ⟨ba9, some (id9, ())⟩ (by rw [hmfn_eq]; exact incChosenMfn_l9)
      (borrows_tupleU64Bool_wf _) borrows_tupleU64Bool_noSafePtrs
      ⟨fr15, by rw [hst15_eq]; exact List.getLast?_concat, hget9_15⟩
      { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hcb.1, hcb.2, hpc_bdl] at hfp
        rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hci
        rcases borrows_fnPtrLowers_u64_arith hfp with rfl
        rcases borrows_calleeInst_u64_add hci with rfl
        exact hfn_dom0 _ _ (by rw [hpc_prog]; cbv))
      (intWithOverflowSpec .Add v_r 1) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hcb.1, hcb.2, hpc_bdl] at hfp
  rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hci
  rcases borrows_fnPtrLowers_u64_arith hfp with rfl
  rcases borrows_calleeInst_u64_add hci with rfl
  have hcallee_eq : callee_fn = addOverflowMfn := by
    have h : borrowsMonoProg.functions.get ⟨mkName 7⟩ = some addOverflowMfn := by cbv
    rw [hpc_prog, h] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hcb.1] at habi
    cases cc with | Rust => rfl | C => exfalso; revert habi; dsimp only [checkCallRegularAbi]; cbv; intro h; cases h
  subst hcc_eq
  rw [hcb.1, hcb.2, hpc_bdl] at hcargs
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;>
    simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
  rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hargs_inst
  rw [borrows_opLowers_copyLocal hca1, borrows_opLowers_constU64 hca2] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hnil =>
  cases hnil with | nil =>
  cases ha1 with | byValue _ mv1 hv1 =>
  cases ha2 with | byValue _ mv2 hv2 =>
  rw [borrows_valueInst_loadLocal hv1, borrows_valueInst_constU64 hv2]
  isplitr; · iapply (addOverflowMfn_lfn_spec pc0 hpc_prog TermPost v_r 1)
  isplitl [Hun9]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun9)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₂ := ci.entryMask) st15.th
    (.ByValue (.Load (.Local ⟨mkName 8⟩))) [.ByValue (.Constant (.Int 1) u64Ty)] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st15.th)
  iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st15.th (.Local ⟨mkName 8⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl8 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st15.th fr15 8 id8 ba8
    u64Ty sz8 al8 (by rw [hst15_eq, Thread.curFrame_append_singleton]) $$ Hlp8_15
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp8 Hp4_15 Hr_pts Hback_r Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok8 Htok9 Htok] Hpl8
  iintro %p8_ev %t8_ev ⟨%hp8_ev, %ht8_ev⟩; subst hp8_ev ht8_ev
  iexists (.own 1), (.Int (Int.ofNat v_r.toNat))
  isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
  isplitl [Hp8]; · iexact Hp8
  iintro Hp8
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₂ := ci.entryMask) st15.th
    (.ByValue (.Constant (.Int 1) u64Ty)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st15.th)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask)
    (Φ := fun mv mty => iprop(⌜mv = .Int 1 ∧ mty = u64Ty⌝))) $$
    [Hp8 Hp4_15 Hr_pts Hback_r Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok8 Htok9 Htok]
  · iintro %_ %_ ⟨%hmc, %htc⟩; subst hmc htc
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st15.th) (args := [])
      (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$
      [Hp8 Hp4_15 Hr_pts Hback_r Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok8 Htok9 Htok]
    · iintro %eval0 %heval0; subst heval0
      isplitr
      · ipureintro
        refine ⟨borrows_addOverflowMfn_wf, borrows_addOverflowMfn_localsValid, rfl, rfl, borrows_abi_tupleU64Bool, rfl, ?_⟩
        intro loc cval cty hmem
        dsimp only [Function.args, addOverflowMfn] at hmem
        rcases List.mem_cons.mp hmem with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64, borrows_u64_wf _⟩
        · rcases List.mem_cons.mp h with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64, borrows_u64_wf _⟩
          · cases h
      ihave ⟨Hp8, #Hv8⟩ := borrows_live_place_pts_extract_val_valid $$ Hp8
      have hv_const : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int 1) u64Ty) := by
        unfold val_valid u64Ty; ipureintro; exact borrows_u64_canRepresent 1 (by decide)
      ihave #Hv1 := hv_const
      isplitr; · (dsimp only [listSep]; iframe Hv8 Hv1)
      isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
      iintro %ret_val Hpost_ov Hp9 %st16 %hst16
      iunfold intWithOverflowSpec at Hpost_ov
      icases Hpost_ov with %hret_ov
      have hlt_vr : v_r.toNat + 1 < 2 ^ 64 := by cases b <;> exact hnoov
      have hraw_eq : ovRaw .Add v_r 1 = Int.ofNat (v_r.toNat + 1) := by
        dsimp only [ovRaw, ovRawInt]; rw [show (1 : UInt64).toNat = 1 from rfl]
        exact (Int.natCast_add v_r.toNat 1).symm
      have hcan_ov : u64IntTy.canRepresent (ovRaw .Add v_r 1) = true := by
        rw [hraw_eq]; exact borrows_u64_canRepresent _ hlt_vr
      have hbr_ov : u64IntTy.bringInBounds (ovRaw .Add v_r 1) = Int.ofNat (v_r + 1).toNat := by
        rw [hraw_eq]
        change u64IntTy.bringInBounds (Int.ofNat (v_r.toNat + 1)) = _
        rw [show Int.ofNat (v_r.toNat + 1) = ((v_r.toNat + 1 : Nat) : Int) from rfl,
          borrows_u64_bringInBounds_of_bounds (Int.natCast_nonneg _) (by omega),
          UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt_vr]
        rfl
      rw [hcan_ov, Bool.not_true, hbr_ov] at hret_ov
      subst hret_ov
      irevert Hp9; rw [borrows_stackPlace_widen_eq]; iintro Hp9
      rcases borrows_sameRuntime_frame hst16 hst15_eq with ⟨fr16, hst16_eq, hfn16, hloc16⟩
      have hfn16' : fr16.func = ctx.mfn := hfn16.trans hfn15'
      have hget9_16 : fr16.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by
        rw [hloc16]; exact hget9_15
      ihave #Hlp9_16 := mkLp fr16 9 id9 ba9 tupleU64BoolTy sz16 al8 hfn16' hget9_16 incChosenMfn_l9 $$ Hinfo9
      -- [16] Assert(Move(_9.f1) == false)
      iapply (borrows_step_assert_tupleU64Bool_false (ctx := ctx) (ci := ci) (st := st16)
        hpc_bdl hpc_prog hcb 9 llbcTupleU64Bool { statements := [.UndefinedBehavior] }
        rfl rfl rfl fr16 (by rw [hst16_eq, Thread.curFrame_append_singleton])
        id9 ba9 sz16 al8 (Int.ofNat (v_r + 1).toNat) hba9 hal9 hinb16_9) $$
        Hlp9_16 Hp9 Hinb9
      iintro Hp9 %st17 %hst17
      rcases borrows_sameRuntime_frame hst17 hst16_eq with ⟨fr17, hst17_eq, hfn17, hloc17⟩
      have hfn17' : fr17.func = ctx.mfn := hfn17.trans hfn16'
      have hget4_17 : fr17.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
        rw [hloc17, hloc16, hloc15]; exact hget4_14
      have hget9_17 : fr17.locals.get { raw := mkName 9 } = some ⟨ba9, some (id9, ())⟩ := by
        rw [hloc17]; exact hget9_16
      ihave #Hlp4_17 := mkLp fr17 4 id4 ba4 refMutU64Ty sz8 al8 hfn17' hget4_17 incChosenMfn_l4 $$ Hinfo4
      ihave #Hlp9_17 := mkLp fr17 9 id9 ba9 tupleU64BoolTy sz16 al8 hfn17' hget9_17 incChosenMfn_l9 $$ Hinfo9
      -- [17] (*_4) := Move(_9.f0)
      have hlt_vr1 : (v_r + 1).toNat < 2 ^ 64 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt_vr]
        exact hlt_vr
      iapply (borrows_step_derefStore_field0_u64 (ctx := ctx) (ci := ci) (st := st17)
        hpc_bdl hpc_prog hcb 4 9 .Mut llbcTupleU64Bool true rfl rfl rfl
        fr17 (by rw [hst17_eq, Thread.curFrame_append_singleton])
        id4 ba4 sz8 al8 id9 ba9 sz16 al8 pl_r (Int.ofNat v_r.toNat) (Int.ofNat (v_r + 1).toNat) false
        hpl_r_meta (borrows_u64_canRepresent _ hlt_vr1) hba9 hal9 hinb16_9) $$
        Hlp4_17 Hlp9_17 Hp4_15 Hr_pts Hir_pts Hp9 Hinb9
      iintro Hp4_18 Hr_pts Hp9 %st18 %hst18
      -- Close Back_r via last_fupd!
      iapply last_fupd
      ihave Hret_xy : |={⊤}=> Back_r (.Int (Int.ofNat (v_r + 1).toNat)) $$ [Hback_r Hr_pts]
      · iapply Hback_r; dsimp only; iframe Hr_pts Hir_pts
      imod Hret_xy with ⟨⟨Hx_out, #Hix_out⟩, ⟨Hy_out, #Hiy_out⟩⟩
      imodintro
      rcases borrows_sameRuntime_frame hst18 hst17_eq with ⟨fr18, hst18_eq, hfn18, hloc18⟩
      -- [18] StorageDead 8
      iapply (last_storageDead_raw_live' hnot8 (by rw [hmfn_eq]; exact incChosenMfn_l8) borrows_u64_layout (borrows_u64_wf _))
      iintro %fr_sd8 %⟨hst_sd8, _, _⟩
      have hfr_sd8_eq : fr_sd8 = fr18 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd8.symm.trans hst18_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
        exact hrev.1
      iexists id8, ⟨ba8, some (id8, ())⟩, (.Int (Int.ofNat v_r.toNat))
      isplitr; · (ipureintro; exact ⟨by rw [hfr_sd8_eq, hloc18, hloc17, hloc16, hloc15]; exact hget8_14, rfl⟩)
      isplitl [Htok8]; · iexact Htok8
      isplitl [Hp8]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp8)
      iintro %locs18 %fr19 %st19 %⟨hrem8, _, _, _, hfn19, hloc19, hst19⟩
      have hloc18_eq : locs18 = fr4.locals := by
        rw [hfr_sd8_eq, hloc18, hloc17, hloc16, hloc15, hloc14, hfr_sl8_eq, hloc13, hloc12_eq] at hrem8
        rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr4.locals { raw := mkName 8 } _ hget8_none4] at hrem8
        injection hrem8 with _ h_eq; exact h_eq.symm
      have hget0_19 : fr19.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
        rw [hloc19, hloc18_eq, hloc4_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
        rw [hloc9_eq, LLBC.IrisExt.specMap_get_insertOnly_ne]
        exact hloc0; decide; decide
      ihave #Hlp0_19 := mkLp fr19 0 id0 ret_ptr.addr unitTy sz0 al0 hfn19 hget0_19 incChosenMfn_l0 $$ Hinfo0
      -- [19] _0 := ()
      iapply (borrows_step_assign_unit (ctx := ctx) (ci := ci) (st := st19)
        hpc_bdl hpc_prog hcb 0 fr19 (by rw [hst19, Thread.curFrame_append_singleton])
        id0 ret_ptr.addr sz0 al0) $$ Hlp0_19 [Hun0]
      · iexact Hun0
      iintro Hp0 %st20 %hst20
      rcases borrows_sameRuntime_frame hst20 hst19 with ⟨fr20, hst20_eq, hfn20, hloc20⟩
      -- [20] StorageDead 4
      iapply (last_storageDead_raw_live' hnot4 (by rw [hmfn_eq]; exact incChosenMfn_l4) borrows_refMutU64_layout (borrows_refMutU64_wf _))
      iintro %fr_sd4 %⟨hst_sd4, _, _⟩
      have hfr_sd4_eq : fr_sd4 = fr20 := by
        have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sd4.symm.trans hst20_eq)
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
        exact hrev.1
      iexists id4, ⟨ba4, some (id4, ())⟩, (.Ptr pl_r.ptr)
      isplitr; · (ipureintro; exact ⟨by rw [hfr_sd4_eq, hloc20, hloc19, hloc18_eq, hloc4_eq]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _, rfl⟩)
      isplitl [Htok4]; · iexact Htok4
      isplitl [Hp4_18]; · (rw [borrows_stackPlace_widen_eq]; iexact Hp4_18)
      iintro %locs20 %fr21 %st21 %⟨hrem4, _, _, _, hfn21, hloc21, hst21⟩
      have hloc20_eq : locs20 = fr9.locals := by
        rw [hfr_sd4_eq, hloc20, hloc19, hloc18_eq, hloc4_eq] at hrem4
        rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none fr9.locals { raw := mkName 4 } _ hget4_none9] at hrem4
        injection hrem4 with _ h_eq; exact h_eq.symm
      -- [21] Return
      have hfr21_last : st21.th.stack.getLast? = some fr21 := by
        rw [hst21]; exact List.getLast?_concat
      have hperm_9 : fr9.locals.entries.Perm
          ((⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (ctx.mfn.ret, ret_ptr) ::
            [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)]) := by
        rw [hloc9_eq]
        exact (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr0.locals { raw := mkName 9 } _ (hget_none0 9 (by decide))).trans
          (hperm0.cons _)
      have hperm_ret : fr21.locals.entries.Perm
          ((ctx.mfn.ret, ret_ptr) ::
            [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3), (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩)]) := by
        rw [hloc21, hloc20_eq]
        refine hperm_9.trans ?_
        exact (List.perm_append_singleton _ _).symm
      have hlay_ret : ci.callee_ret_ty.layout? X86_64 = some (.Sized sz0 al0) := by
        rw [hret_ty_eq]; exact borrows_unit_layout
      have hwf_ret : ci.callee_ret_ty.Wf X86_64 pc0.env.prog := by
        rw [hret_ty_eq]; exact borrows_unit_wf _
      have hno_ret : ci.callee_ret_ty.hasNoSafePtrs = true := by
        rw [hret_ty_eq]; exact borrows_unit_noSafePtrs
      iapply (last_return_entry (ctx := ctx) (ci := ci)
        (Post := (incChosenSpec pc0 b plx ply vx vy hnoov).Post ci.γt)
        fr21 hfr21_last ret_ptr unitValue id0 sz0 al0
        [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3), (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩)]
        hperm_ret hprov0 hlay_ret hwf_ret hno_ret)
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · (irevert Hp0; unfold stackPlace; iintro Hp0; rw [hret_ty_eq, ← hret_eq]; dsimp only [unitValue]; iexact Hp0)
      isplitl [Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok9 Hp9]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 1 } p1 id1 sz1 al0
            (.Bool b) .Bool (by rw [hmfn_eq]; exact incChosenMfn_l1) borrows_bool_layout hprov1)
          isplitl [Htok1]; · iexact Htok1
          irevert Hp1; unfold stackPlace; iintro Hp1; rw [← hp1_eq]; iexact Hp1
        isplitl [Htok2 Hp2]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 2 } p2 id2 sz8 al8
            (.Ptr plx.ptr) refMutU64Ty (by rw [hmfn_eq]; exact incChosenMfn_l2) borrows_refMutU64_layout hprov2)
          isplitl [Htok2]; · iexact Htok2
          irevert Hp2; unfold stackPlace; iintro Hp2; rw [← hp2_eq]; iexact Hp2
        isplitl [Htok3 Hp3]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 3 } p3 id3 sz8 al8
            (.Ptr ply.ptr) refMutU64Ty (by rw [hmfn_eq]; exact incChosenMfn_l3) borrows_refMutU64_layout hprov3)
          isplitl [Htok3]; · iexact Htok3
          irevert Hp3; unfold stackPlace; iintro Hp3; rw [← hp3_eq]; iexact Hp3
        isplitl [Htok9 Hp9]
        · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn { raw := mkName 9 } ⟨ba9, some (id9, ())⟩ id9 sz16 al8
            tupleU64BoolTy (by rw [hmfn_eq]; exact incChosenMfn_l9) borrows_tupleU64Bool_layout rfl)
          isplitl [Htok9]; · iexact Htok9
          iapply (live_place_pts_to_uninit pc0.env _ (.own 1) _ tupleU64BoolTy)
          rw [borrows_stackPlace_widen_eq]; iexact Hp9
        · itrivial
      isplitl [Htok]; · iexact Htok
      iunfold incChosenSpec; dsimp only
      isplitr; · (ipureintro; rfl)
      cases b <;>
        (irevert Hx_out Hy_out; dsimp only [v_r]; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hx_out Hy_out;
         iframe Hx_out Hix_out Hy_out Hiy_out)
    · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st15.th)
      itrivial
  · iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st15.th 1 u64Ty)
    itrivial

private theorem incChosen_call {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hpc_bdl : pc0.bundle = borrowsBundle) (hpc_prog : pc0.env.prog = borrowsMonoProg)
    {sem : SemCtx X86_64 GF pc0} (ctx : AstFunCtx X86_64 GF pc0 sem) (ci : AstCallerInfo X86_64 ctx)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (htbl_eq : ctx.tbl = borrowsTbl) (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnv)
    (hmfn_eq : ctx.mfn = incChosenMfn) (hctx_sb : ctx.sb.argCount = 3)
    (hret_ty_eq : ci.callee_ret_ty = unitTy)
    (b : Bool) (plx ply : MrPlace) (vx vy : UInt64) (hnoov : (if b then vx else vy).toNat + 1 < 2 ^ 64)
    (ret_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit))
    (id0 id1 id2 id3 id4 id5 id6 id7 id9 : AllocId)
    (ba4 ba5 ba6 ba7 ba9 : Address)
    (hba9 : 0 < ba9) (hal9 : al8.isAligned ba9 = true)
    (hinb16_9 : SpecInt.inBounds (ba9 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hprov0 : ret_ptr.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hprov2 : p2.provenance = some (id2, ()))
    (hprov3 : p3.provenance = some (id3, ()))
    (hret_eq : { addr := ret_ptr.addr, provenance := some (id0, ()) } = ret_ptr)
    (hp1_eq : { addr := p1.addr, provenance := some (id1, ()) } = p1)
    (hp2_eq : { addr := p2.addr, provenance := some (id2, ()) } = p2)
    (hp3_eq : { addr := p3.addr, provenance := some (id3, ()) } = p3)
    (hplx_al : plx.aligned = true) (hplx_meta : plx.ptr.metadata = none)
    (hply_al : ply.aligned = true) (hply_meta : ply.ptr.metadata = none)
    (fr0 fr9 fr4 fr5 fr6 fr7 fr9' : StackFrame (BasicMem X86_64))
    (hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) })
    (hperm0 : fr0.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)]))
    (hget_none0 : ∀ k, k ∈ [4, 5, 6, 7, 8, 9] → fr0.locals.get ⟨mkName k⟩ = none)
    (hloc9_ins : fr9.locals = fr0.locals.insertOnly { raw := mkName 9 } ⟨ba9, some (id9, ())⟩)
    (hloc4_ins : fr4.locals = fr9.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩)
    (hloc5_ins : fr5.locals = fr4.locals.insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩)
    (hloc6_ins : fr6.locals = fr5.locals.insertOnly { raw := mkName 6 } ⟨ba6, some (id6, ())⟩)
    (hloc7_ins : fr7.locals = fr6.locals.insertOnly { raw := mkName 7 } ⟨ba7, some (id7, ())⟩)
    (hloc9'_eq : fr9'.locals = fr7.locals) (hfn9'' : fr9'.func = ctx.mfn)
    {st9 : AstState X86_64 ctx ci incChosenCallStmts}
    (hst9_eq : st9.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr9'], state := .Enabled, unwind_payloads := ci.up }) :
    let BackX : MrValue → IProp GF := fun w =>
      iprop(live_place_pts X86_64 pc0.env plx (.own 1) w u64Ty ∗ live_place_inbounds X86_64 plx sz8)
    let BackY : MrValue → IProp GF := fun w =>
      iprop(live_place_pts X86_64 pc0.env ply (.own 1) w u64Ty ∗ live_place_inbounds X86_64 ply sz8)
    alloc_info id0 .Stack ret_ptr.addr sz0 al0 -∗
    alloc_info id1 .Stack p1.addr sz1 al0 -∗
    alloc_info id2 .Stack p2.addr sz8 al8 -∗
    alloc_info id3 .Stack p3.addr sz8 al8 -∗
    alloc_info id4 .Stack ba4 sz8 al8 -∗
    alloc_info id5 .Stack ba5 sz1 al0 -∗
    alloc_info id6 .Stack ba6 sz8 al8 -∗
    alloc_info id7 .Stack ba7 sz8 al8 -∗
    stackSlotTok X86_64 id0 .Stack ret_ptr.addr sz0 al0 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) unitTy -∗
    stackSlotTok X86_64 id1 .Stack p1.addr sz1 al0 -∗
    live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Bool b) .Bool -∗
    stackSlotTok X86_64 id2 .Stack p2.addr sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id2 p2.addr) (.own 1) (.Ptr plx.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id3 .Stack p3.addr sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id3 p3.addr) (.own 1) (.Ptr ply.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id4 .Stack ba4 sz8 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id4 ba4) (.own 1) refMutU64Ty -∗
    stackSlotTok X86_64 id5 .Stack ba5 sz1 al0 -∗
    live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Bool b) .Bool -∗
    stackSlotTok X86_64 id6 .Stack ba6 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id6 ba6) (.own 1) (.Ptr plx.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id7 .Stack ba7 sz8 al8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id7 ba7) (.own 1) (.Ptr ply.ptr) refMutU64Ty -∗
    stackSlotTok X86_64 id9 .Stack ba9 sz16 al8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id9 ba9) (.own 1) tupleU64BoolTy -∗
    borrowsMutRefD pc0.env u64Ty sz8 plx (.Int (Int.ofNat vx.toNat)) BackX -∗
    borrowsMutRefD pc0.env u64Ty sz8 ply (.Int (Int.ofNat vy.toNat)) BackY -∗
    AstRetToken ctx ci TermPost ((incChosenSpec pc0 b plx ply vx vy hnoov).Post ci.γt) -∗
    LAstWP ctx ci TermPost ci.entryMask incChosenCallStmts LAstPost.empty st9 := by
  intro BackX BackY
  iintro #Hinfo0 #Hinfo1 #Hinfo2 #Hinfo3 #Hinfo4 #Hinfo5 #Hinfo6 #Hinfo7
    Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hun4 Htok5 Hp5 Htok6 Hp6 Htok7 Hp7 Htok9 Hun9 Hhx Hhy Htok
  have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
      (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
      frX.func = ctx.mfn → frX.locals.get ⟨mkName lid⟩ = some ⟨baX, some (idX, ())⟩ →
      incChosenMfn.locals.get ⟨mkName lid⟩ = some tyX →
      alloc_info idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
    intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
    unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfnX, hmfn_eq]; exact hmfnX, hlocX⟩)
    iexact H
  have hget7_9 : fr9'.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
    rw [hloc9'_eq, hloc7_ins]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  have hget6_9 : fr9'.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
    rw [hloc9'_eq, hloc7_ins, LLBC.IrisExt.specMap_get_insertOnly_ne, hloc6_ins]
    exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _; decide
  have hget5_9 : fr9'.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
    rw [hloc9'_eq, hloc7_ins, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc6_ins, LLBC.IrisExt.specMap_get_insertOnly_ne, hloc5_ins]
    exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _; decide; decide
  have hget4_9 : fr9'.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
    rw [hloc9'_eq, hloc7_ins, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc6_ins, LLBC.IrisExt.specMap_get_insertOnly_ne]
    rw [hloc5_ins, LLBC.IrisExt.specMap_get_insertOnly_ne, hloc4_ins]
    exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _; decide; decide; decide
  let pl_r := if b then plx else ply
  let v_r := if b then vx else vy
  let Back_r : MrValue → IProp GF := fun w =>
    iprop(BackX (if b then w else .Int (Int.ofNat vx.toNat)) ∗ BackY (if b then .Int (Int.ofNat vy.toNat) else w))
  have hpl_r_meta : pl_r.ptr.metadata = none := by cases b <;> assumption
  have hcomp_sz_x : pc0.env.computeSize u64Pointee.layout plx.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hplx_meta]; rfl
  have hcomp_sz_y : pc0.env.computeSize u64Pointee.layout ply.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hply_meta]; rfl
  have hcomp_sz_r : pc0.env.computeSize u64Pointee.layout pl_r.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpl_r_meta]; rfl
  -- [9] _4 := Call(choose_mut, [Move(_5), Move(_6), Move(_7)])
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_uninit (ctx := ctx) (ci := ci) (by rw [hcb.1]; rfl)
      { kind := .Fun 3, generics := { types := [], constGenerics := [], traitRefs := [], regions := [.Body 9] } } rfl
      (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hcb.1, hcb.2, hpc_bdl] at hfp
        rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_3] at hk; rw [← Option.some.inj hk]; exact hfn_dom0 _ _ (by rw [hpc_prog]; cbv))
      (chooseMutSpec pc0 b plx ply vx vy BackX BackY) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest
    %⟨hfp, habi, hcargs, hpl, hci, hfn_prog, hargs_inst, hdest_inst⟩
  rw [hcb.1, hcb.2, hpc_bdl] at hfp hcargs hpl
  rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hci hargs_inst hdest_inst
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn9_name : fnName = ⟨mkName 9⟩ := by
    have hk := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_3] at hk; exact (Option.some.inj hk).symm
  subst hfn9_name
  have hcallee_eq : callee_fn = chooseMutMfn := by
    have h : borrowsMonoProg.functions.get ⟨mkName 9⟩ = some chooseMutMfn := by cbv
    rw [hpc_prog, h] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hcb.1] at habi
    cases cc with | Rust => rfl | C => exfalso; revert habi; dsimp only [checkCallRegularAbi]; cbv; intro h; cases h
  subst hcc_eq
  have hmDest_eq : mDest = .Local 4 := borrows_placeLowers_local hpl
  subst hmDest_eq
  cases hdest_inst
  have hmargs_eq : mArgs = [.InPlace (.Local ⟨mkName 5⟩), .InPlace (.Local ⟨mkName 6⟩), .InPlace (.Local ⟨mkName 7⟩)] :=
    borrows_argsInst_threeMoveLocals 5 6 7 hcargs hargs_inst
  subst hmargs_eq
  isplitr; · iapply (chooseMut_lfn_spec pc0 hpc_bdl hpc_prog TermPost b plx ply vx vy BackX BackY)
  ihave #Hlp4_9 := mkLp fr9' 4 id4 ba4 refMutU64Ty sz8 al8 hfn9'' hget4_9 incChosenMfn_l4 $$ Hinfo4
  ihave #Hlp5_9 := mkLp fr9' 5 id5 ba5 .Bool sz1 al0 hfn9'' hget5_9 incChosenMfn_l5 $$ Hinfo5
  ihave #Hlp6_9 := mkLp fr9' 6 id6 ba6 refMutU64Ty sz8 al8 hfn9'' hget6_9 incChosenMfn_l6 $$ Hinfo6
  ihave #Hlp7_9 := mkLp fr9' 7 id7 ba7 refMutU64Ty sz8 al8 hfn9'' hget7_9 incChosenMfn_l7 $$ Hinfo7
  ihave Hpl4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th fr9' 4 id4 ba4
    refMutU64Ty sz8 al8 (by rw [hst9_eq, Thread.curFrame_append_singleton]) $$ Hlp4_9
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun4 Hp5 Hp6 Hp7 Hhx Hhy Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok] Hpl4
  iintro %ret_pl4 %ret_ty4 ⟨%hret4_pl, %hret4_ty⟩
  subst hret4_pl hret4_ty
  isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  isplitl [Hun4]; · iexact Hun4
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₂ := ci.entryMask) st9.th
    (.InPlace (.Local ⟨mkName 5⟩))
    [.InPlace (.Local ⟨mkName 6⟩), .InPlace (.Local ⟨mkName 7⟩)]
    _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th
    (.Local ⟨mkName 5⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl5 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th fr9' 5 id5 ba5
    .Bool sz1 al0 (by rw [hst9_eq, Thread.curFrame_append_singleton]) $$ Hlp5_9
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp5 Hp6 Hp7 Hhx Hhy Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok] Hpl5
  iintro %p5_ev %t5_ev ⟨%hp5_ev, %ht5_ev⟩; subst hp5_ev ht5_ev
  iexists (.Bool b)
  isplitr; · (ipureintro; exact ⟨borrows_bool_wf _, borrows_bool_noSafePtrs⟩)
  isplitl [Hp5]; · iexact Hp5
  iintro ⟨Hun5, #Hv5⟩
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₂ := ci.entryMask) st9.th
    (.InPlace (.Local ⟨mkName 6⟩)) [.InPlace (.Local ⟨mkName 7⟩)] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th
    (.Local ⟨mkName 6⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl6 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th fr9' 6 id6 ba6
    refMutU64Ty sz8 al8 (by rw [hst9_eq, Thread.curFrame_append_singleton]) $$ Hlp6_9
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun5 Hp6 Hp7 Hhx Hhy Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok] Hpl6
  iintro %p6_ev %t6_ev ⟨%hp6_ev, %ht6_ev⟩; subst hp6_ev ht6_ev
  iexists (.Ptr plx.ptr), (borrowsMutRefD pc0.env u64Ty sz8 plx (.Int (Int.ofNat vx.toNat)) BackX)
  isplitr
  · ipureintro
    refine ⟨borrows_refMutU64_wf _, ?_⟩
    exact borrows_checkValueDeref_mutRefHandle (threadWP pc0.env TermPost) NoErrPost ci.tid
      pc0.env plx (.Int (Int.ofNat vx.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 BackX
      rfl hcomp_sz_x borrows_u64_layout
  isplitl [Hp6]; · iexact Hp6
  isplitl [Hhx]; · iexact Hhx
  iintro ⟨Hun6, #Hv6, Hhx⟩
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₂ := ci.entryMask) st9.th
    (.InPlace (.Local ⟨mkName 7⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th
    (.Local ⟨mkName 7⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl7 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st9.th fr9' 7 id7 ba7
    refMutU64Ty sz8 al8 (by rw [hst9_eq, Thread.curFrame_append_singleton]) $$ Hlp7_9
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun5 Hun6 Hp7 Hhx Hhy Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok] Hpl7
  iintro %p7_ev %t7_ev ⟨%hp7_ev, %ht7_ev⟩; subst hp7_ev ht7_ev
  iexists (.Ptr ply.ptr), (borrowsMutRefD pc0.env u64Ty sz8 ply (.Int (Int.ofNat vy.toNat)) BackY)
  isplitr
  · ipureintro
    refine ⟨borrows_refMutU64_wf _, ?_⟩
    exact borrows_checkValueDeref_mutRefHandle (threadWP pc0.env TermPost) NoErrPost ci.tid
      pc0.env ply (.Int (Int.ofNat vy.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 BackY
      rfl hcomp_sz_y borrows_u64_layout
  isplitl [Hp7]; · iexact Hp7
  isplitl [Hhy]; · iexact Hhy
  iintro ⟨Hun7, #Hv7, Hhy⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st9.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$
    [Hhx Hhy Hun5 Hun6 Hun7 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok]
  · iintro %eval0 %heval0; subst heval0
    iexists refMutU64Ty
    isplitr
    · ipureintro
      refine ⟨by rw [hpc_prog]; exact borrows_chooseMutMfn_wf, borrows_chooseMutMfn_localsValid,
        rfl, rfl, borrows_abi_refMutU64, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, chooseMutMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨.Bool, rfl, borrows_abi_bool, borrows_bool_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64, borrows_refMutU64_wf _⟩
        · rcases List.mem_cons.mp h with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64, borrows_refMutU64_wf _⟩
          · cases h
    isplitr; · (dsimp only [listSep]; iframe Hv5 Hv6 Hv7)
    isplitl [Hhx Hhy]
    · iunfold chooseMutSpec
      isplitr; · (ipureintro; exact ⟨rfl, hplx_al, hplx_meta, hply_al, hply_meta⟩)
      unfold borrowsMutRefD at *; iframe Hhx Hhy
    iintro %ret_val Hpost Hp4_ret
    iunfold chooseMutSpec at Hpost
    icases Hpost with ⟨%hret_v_eq, Hmut_r⟩; subst hret_v_eq
    isplit
    · iintro %thV %mmDestV %⟨hstV, hdestV⟩
      rcases borrows_sameRuntime_frame hstV hst9_eq with ⟨frV, hstV_eq, hfnV, hlocV⟩
      have hfnV' : frV.func = ctx.mfn := hfnV.trans hfn9''
      have hget4V : frV.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
        rw [hlocV]; exact hget4_9
      rw [hpc_bdl, hpc_prog, htbl_eq, hmenv_eq] at hdestV
      cases hdestV
      ihave #Hlp4_V := mkLp frV 4 id4 ba4 refMutU64Ty sz8 al8 hfnV' hget4V incChosenMfn_l4 $$ Hinfo4
      iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        thV (.Local ⟨mkName 4⟩) false _ _ (BIBase.Entails.refl _))
      ihave Hpl4V := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV 4 id4 ba4
        refMutU64Ty sz8 al8 (by rw [hstV_eq, Thread.curFrame_append_singleton]) $$ Hlp4_V
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
        [Hp4_ret Hmut_r Hun5 Hun6 Hun7 Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok6 Htok7 Htok9 Hun9 Htok] Hpl4V
      iintro %p4V %t4V ⟨%hp4V, %ht4V⟩; subst hp4V ht4V
      iexists (.Ptr pl_r.ptr), (borrowsMutRefD pc0.env u64Ty sz8 pl_r (.Int (Int.ofNat v_r.toNat)) Back_r)
      isplitr
      · ipureintro
        refine ⟨borrows_refMutU64_wf _, borrows_widePtrWf,
          ⟨_, _, congrArg Thread.stack hstV_eq⟩,
          borrows_checkValueDeref_mutRefHandle (threadWP pc0.env TermPost) NoErrPost ci.tid
            pc0.env pl_r (.Int (Int.ofNat v_r.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 Back_r
            rfl hcomp_sz_r borrows_u64_layout⟩
      have h_if_ptr : (if b = true then plx else ply).ptr = (if b = true then plx.ptr else ply.ptr) := by
        cases b <;> rfl
      isplitl [Hp4_ret]; · (dsimp only [pl_r]; rw [h_if_ptr]; iexact Hp4_ret)
      isplitl [Hmut_r]; · (dsimp only [pl_r, v_r, Back_r, borrowsMutRefD]; iexact Hmut_r)
      iintro ⟨Hp4_ret, Hmut_r⟩
      isplitr; · (ipureintro; rfl)
      iintro %st10 %hst10
      have hst10' : Thread.SameRuntime st9.th st10.th := hst10
      rcases borrows_sameRuntime_frame hst10' hst9_eq with ⟨fr10, hst10_eq, hfn10, hloc10⟩
      have hfn10' : fr10.func = ctx.mfn := hfn10.trans hfn9''
      have hloc10_ins : fr10.locals = fr7.locals := by
        rw [hloc10, hloc9'_eq]
      irevert Hmut_r; dsimp only [pl_r, v_r, Back_r, BackX, BackY]; iintro Hmut_r
      have Htail := incChosen_tail (pc0 := pc0) hpc_bdl hpc_prog ctx ci TermPost hfn_dom0 hcb
        htbl_eq hmenv_eq hmfn_eq hctx_sb hret_ty_eq
        b plx ply vx vy hnoov ret_ptr p1 p2 p3 id0 id1 id2 id3 id4 id5 id6 id7 id9
        ba4 ba5 ba6 ba7 ba9 hba9 hal9 hinb16_9 hprov0 hprov1 hprov2 hprov3
        hret_eq hp1_eq hp2_eq hp3_eq hplx_meta hply_meta
        fr0 fr9 fr4 fr5 fr6 fr7 fr10 hloc0 hperm0 hget_none0
        hloc9_ins hloc4_ins hloc5_ins hloc6_ins hloc7_ins hloc10_ins
        hfn10' (reg4 := .Body 3) (st10 := st10) hst10_eq
      iapply Htail $$ Hinfo0 Hinfo1 Hinfo2 Hinfo3
        Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hp4_ret Htok5 Hun5 Htok6 Hun6
        Htok7 Hun7 Htok9 Hun9 Hmut_r Htok
    · iintro %lid %lty %⟨hmlid, hget_l, hnosafe⟩
      exfalso; injection hmlid with hlid; subst hlid
      rw [hmfn_eq, incChosenMfn_l4] at hget_l
      injection hget_l with hty_eq
      rw [← hty_eq, borrows_not_hasSafePtr_refMutU64] at hnosafe; cases hnosafe
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st9.th)
    itrivial

/-- Verified structured LLBC AST specification for `inc_chosen(cond: bool, x: &mut u64, y: &mut u64)`
    (`fd 4`, `mfn 2`), calling `choose_mut<'a>` and incrementing the selected place by `1` without overflow. -/
theorem incChosen_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle)
    (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (b : Bool) (plx ply : MrPlace) (vx vy : UInt64)
    (hnoov : (if b then vx else vy).toNat + 1 < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost incChosenMfn (incChosenSpec pc b plx ply vx vy hnoov) := by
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
  have hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr := hfn_dom
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} lfn_spec pc0 TermPost incChosenMfn (incChosenSpec pc0 b plx ply vx vy hnoov)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 incChosenFd incChosenPf incChosenMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args hap hargs
    iintro Hpre
    iunfold incChosenSpec at Hpre
    icases Hpre with ⟨%⟨heq_args, hplx_al, hplx_meta, hply_al, hply_meta⟩, Hx, #Hix, Hy, #Hiy⟩
    subst heq_args
    let D : IProp GF := iprop(
      live_place_pts X86_64 pc0.env plx (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
      live_place_inbounds X86_64 plx sz8 ∗
      live_place_pts X86_64 pc0.env ply (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
      live_place_inbounds X86_64 ply sz8)
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args
        [(.Bool b, .Bool), (.Ptr plx.ptr, refMutU64Ty), (.Ptr ply.ptr, refMutU64Ty)] := by
      refine ⟨.Bool, rfl, borrows_bool_wf _, rfl, .inl borrows_bool_noSafePtrs,
        ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_,
          ⟨refMutU64Ty, rfl, borrows_refMutU64_wf _, rfl, .inr ?_, trivial⟩⟩⟩
      · iintro ⟨Hx', #Hix', Hy', #Hiy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc0.env .Mutable
          plx (.own 1) (.Int (Int.ofNat vx.toNat)) hplx_meta $$ [Hx']
        · iframe Hx' Hix'
        iapply wpi_wand $$ Hchk
        iintro %_ ⟨Hx'', _⟩
        dsimp only [D]; iframe Hx'' Hix' Hy' Hiy'
      · iintro ⟨Hx', #Hix', Hy', #Hiy'⟩
        dsimp only [refMutU64Ty]
        ihave Hchk := borrows_iwp_checkValueDeref_ptr_u64 TermPost ci.tid pc0.env .Mutable
          ply (.own 1) (.Int (Int.ofNat vy.toNat)) hply_meta $$ [Hy']
        · iframe Hy' Hiy'
        iapply wpi_wand $$ Hchk
        iintro %_ ⟨Hy'', _⟩
        dsimp only [D]; iframe Hx' Hix' Hy'' Hiy'
    iexists D
    isplitr; · ipureintro; exact hDeref
    isplitl [Hx Hy]; · dsimp only [D]; iframe Hx Hix Hy Hiy
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hx, _, Hy, _⟩
    have hmfn_eq : ctx.mfn = incChosenMfn := rfl
    have hctx_krate : ctx.krate = borrowsCrate := rfl
    have hctx_ptr : ctx.ptrSize = 8 := rfl
    have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨rfl, rfl⟩
    have hctx_sb : ctx.sb.argCount = 3 := rfl
    have hpc_bdl : pc0.bundle = borrowsBundle := rfl
    have hpc_prog : pc0.env.prog = borrowsMonoProg := rfl
    have hap' : arg_ptrs.length = 3 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩ <;> simp at hap'
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }, { raw := mkName 2 }, { raw := mkName 3 }] := rfl
    ihave ⟨Ha1, Ha2, Ha3⟩ := borrows_unpack_args_3 pc0.env fr0 ctx.mfn.args
      { raw := mkName 1 } { raw := mkName 2 } { raw := mkName 3 } hmfn_args p1 p2 p3
      (.Bool b, .Bool) (.Ptr plx.ptr, refMutU64Ty) (.Ptr ply.ptr, refMutU64Ty) $$ Hargs
    have hret_ty_eq : ci.callee_ret_ty = unitTy :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some unitTy from rfl).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq] at hlay0
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    rw [borrows_unit_layout] at hlay0; injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0 hal0
    subst hsz0 hal0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    iunfold live_frame_arg_pts at Ha1 Ha2 Ha3
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = .Bool := by
      have h1 : fr0.func.locals.get { raw := mkName 1 } = some .Bool := by rw [hp.2.1]; rfl
      rw [h1] at hfty1; cases hfty1; rfl
    subst hfty1'
    rw [borrows_bool_layout] at hlay1; injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1 hal1
    subst hsz1 hal1
    icases Ha2 with ⟨%id2, %sz2', %al2', %ty2', %⟨hloc2, hfty2, _, hprov2, _, _, hlay2, _⟩, Htok2, Hp2⟩
    have hfty2' : ty2' = refMutU64Ty := by
      have h2 : fr0.func.locals.get { raw := mkName 2 } = some refMutU64Ty := by rw [hp.2.1]; rfl
      rw [h2] at hfty2; cases hfty2; rfl
    subst hfty2'
    rw [borrows_refMutU64_layout] at hlay2; injection hlay2 with hlay2_eq; injection hlay2_eq with hsz2 hal2
    subst hsz2 hal2
    icases Ha3 with ⟨%id3, %sz3', %al3', %ty3', %⟨hloc3, hfty3, _, hprov3, _, _, hlay3, _⟩, Htok3, Hp3⟩
    have hfty3' : ty3' = refMutU64Ty := by
      have h3 : fr0.func.locals.get { raw := mkName 3 } = some refMutU64Ty := by rw [hp.2.1]; rfl
      rw [h3] at hfty3; cases hfty3; rfl
    subst hfty3'
    rw [borrows_refMutU64_layout] at hlay3; injection hlay3 with hlay3_eq; injection hlay3_eq with hsz3 hal3
    subst hsz3 hal3
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    have hp2_eq : p2 = { addr := p2.addr, provenance := some (id2, ()) } := by
      cases p2; exact congrArg (ThinPointer.mk _) hprov2
    have hp3_eq : p3 = { addr := p3.addr, provenance := some (id3, ()) } := by
      cases p3; exact congrArg (ThinPointer.mk _) hprov3
    irevert Hp1 Hp2 Hp3; dsimp only
    rw [hp1_eq, hp2_eq, hp3_eq, borrows_stackPlace_widen_eq, borrows_stackPlace_widen_eq, borrows_stackPlace_widen_eq]
    iintro Hp1 Hp2 Hp3
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hloc1
    have hloc2' : fr0.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [← hp2_eq]; exact hloc2
    have hloc3' : fr0.locals.get { raw := mkName 3 } = some { addr := p3.addr, provenance := some (id3, ()) } := by
      rw [← hp3_eq]; exact hloc3
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hperm0 : fr0.locals.entries.Perm
        [(⟨mkName 0⟩, ret_ptr), (⟨mkName 1⟩, p1), (⟨mkName 2⟩, p2), (⟨mkName 3⟩, p3)] := by
      have hp_perm := hp.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm
      exact hp_perm
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz0 al0 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz1 al0 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    icases stackSlotTok_extract_info id2 .Stack p2.addr sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    icases stackSlotTok_extract_info id3 .Stack p3.addr sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
    have hget_none0 : ∀ k, k ∈ ([4, 5, 6, 7, 8, 9] : List Nat) → fr0.locals.get { raw := mkName k } = none := by
      intro k hk
      apply localName_specMap_get_none_of_perm hperm0
      intro p hpm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk hpm
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hpm with h | h | h | h <;> rw [h] <;> dsimp only <;> decide
    ast_unfold_body
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_sb]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hfr0_th
    have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
        (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
        frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
        ctx.mfn.locals.get { raw := mkName lid } = some tyX →
        alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
      intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
      unfold localPlace; iintro H; isplitr; · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
      iexact H
    -- [1] StorageLive 9 (tupleU64BoolTy)
    have hnot9 : Bool.or ((9 : Nat) == 0) (decide (9 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot9 incChosenMfn_l9 borrows_tupleU64Bool_layout (borrows_tupleU64Bool_wf _))
    iintro %fr_sl9 %⟨hst_sl9, _, _⟩
    have hfr_sl9_eq : fr_sl9 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl9.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl9_eq]; exact hget_none0 9 (by decide))
    iintro %id9 %ba9 %fr9 %st2 %⟨hba9, hal9, hinb16_9, _, hfn9, hloc9, hother9, hst2⟩ Htok9 Hun9
    irevert Hun9; rw [borrows_stackPlace_widen_eq]; iintro Hun9
    icases stackSlotTok_extract_info id9 .Stack ba9 sz16 al8 $$ Htok9 with ⟨Htok9, #Hinfo9⟩
    ihave #Hinb9 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id9 .Stack ba9 sz16 al8 $$ Hinfo9
    -- [2] StorageLive 4
    have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot4 incChosenMfn_l4 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl4 %⟨hst_sl4, _, _⟩
    have hfr_sl4_eq : fr_sl4 = fr9 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst2)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 4 (by decide))
    iintro %id4 %ba4 %fr4 %st3 %⟨_, _, _, _, hfn4, hloc4, hother4, hst3⟩ Htok4 Hun4
    irevert Hun4; rw [borrows_stackPlace_widen_eq]; iintro Hun4
    icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
    -- [3] StorageLive 5
    have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot5 incChosenMfn_l5 borrows_bool_layout (borrows_bool_wf _))
    iintro %fr_sl5 %⟨hst_sl5, _, _⟩
    have hfr_sl5_eq : fr_sl5 = fr4 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl5.symm.trans hst3)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hget_none0 5 (by decide))
    iintro %id5 %ba5 %fr5 %st4 %⟨_, _, _, _, hfn5, hloc5, hother5, hst4⟩ Htok5 Hun5
    irevert Hun5; rw [borrows_stackPlace_widen_eq]; iintro Hun5
    icases stackSlotTok_extract_info id5 .Stack ba5 sz1 al0 $$ Htok5 with ⟨Htok5, #Hinfo5⟩
    -- [4] _5 := Copy(_1)
    have hget1_5 : fr5.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hloc1'
    have hget5_5 : fr5.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
      rw [hloc5]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp5_4 := mkLp fr5 5 id5 ba5 .Bool sz1 al0 hfn5 hget5_5 incChosenMfn_l5 $$ Hinfo5
    ihave #Hlp1_4 := mkLp fr5 1 id1 p1.addr .Bool sz1 al0 hfn5 hget1_5 incChosenMfn_l1 $$ Hinfo1
    iapply (borrows_step_copyLocal_bool (ctx := ctx) (ci := ci) (st := st4)
      hpc_bdl hpc_prog hcb 5 1 true fr5 (by rw [hst4, Thread.curFrame_append_singleton])
      id5 ba5 sz1 al0 id1 p1.addr sz1 al0 b) $$ Hlp5_4 Hlp1_4 Hun5 Hp1
    iintro Hp5 Hp1 %st5 %hst5
    rcases borrows_sameRuntime_frame hst5 hst4 with ⟨fr5', hst5_eq, hfn5', hloc5'⟩
    have hfn5'' : fr5'.func = ctx.mfn := hfn5'.trans hfn5
    -- [5] StorageLive 6
    have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot6 incChosenMfn_l6 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl6 %⟨hst_sl6, _, _⟩
    have hfr_sl6_eq : fr_sl6 = fr5' := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl6.symm.trans hst5_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr
    · ipureintro; rw [hfr_sl6_eq, hloc5', hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]
      exact hget_none0 6 (by decide)
    iintro %id6 %ba6 %fr6 %st6 %⟨_, _, _, _, hfn6, hloc6, hother6, hst6⟩ Htok6 Hun6
    irevert Hun6; rw [borrows_stackPlace_widen_eq]; iintro Hun6
    icases stackSlotTok_extract_info id6 .Stack ba6 sz8 al8 $$ Htok6 with ⟨Htok6, #Hinfo6⟩
    -- Pack plx and ply into borrowsMutRefD
    let BackX : MrValue → IProp GF := fun w => iprop(live_place_pts X86_64 pc0.env plx (.own 1) w u64Ty ∗ live_place_inbounds X86_64 plx sz8)
    let BackY : MrValue → IProp GF := fun w => iprop(live_place_pts X86_64 pc0.env ply (.own 1) w u64Ty ∗ live_place_inbounds X86_64 ply sz8)
    have hget2_6 : fr6.locals.get { raw := mkName 2 } = some { addr := p2.addr, provenance := some (id2, ()) } := by
      rw [hother6 _ (by decide), hfr_sl6_eq, hloc5', hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hloc2'
    have hget6_6 : fr6.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
      rw [hloc6]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp6_6 := mkLp fr6 6 id6 ba6 refMutU64Ty sz8 al8 hfn6 hget6_6 incChosenMfn_l6 $$ Hinfo6
    ihave #Hlp2_6 := mkLp fr6 2 id2 p2.addr refMutU64Ty sz8 al8 hfn6 hget2_6 incChosenMfn_l2 $$ Hinfo2
    -- [6] _6 := Ref((*_2), TwoPhaseMut)
    iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st6)
      hpc_bdl hpc_prog hcb 6 2 .TwoPhaseMut (Or.inr rfl) fr6 (by rw [hst6, Thread.curFrame_append_singleton])
      id6 ba6 sz8 al8 id2 p2.addr sz8 al8 plx (.Int (Int.ofNat vx.toNat)) BackX) $$ Hlp6_6 Hlp2_6 Hun6 Hp2 [Hx]
    · iapply (borrowsMutRefD_pack pc0.env u64Ty sz8 plx (.Int (Int.ofNat vx.toNat)) BackX)
      iframe Hx Hix
      iintro %w Hw; imodintro; iexact Hw
    iintro Hp6 Hp2 Hhx %st7 %hst7
    rcases borrows_sameRuntime_frame hst7 hst6 with ⟨fr7', hst7_eq, hfn7', hloc7'⟩
    have hfn7'' : fr7'.func = ctx.mfn := hfn7'.trans hfn6
    -- [7] StorageLive 7
    have hnot7 : Bool.or ((7 : Nat) == 0) (decide (7 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot7 incChosenMfn_l7 borrows_refMutU64_layout (borrows_refMutU64_wf _))
    iintro %fr_sl7 %⟨hst_sl7, _, _⟩
    have hfr_sl7_eq : fr_sl7 = fr7' := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl7.symm.trans hst7_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev
      exact hrev.1
    isplitr
    · ipureintro; rw [hfr_sl7_eq, hloc7', hother6 _ (by decide), hfr_sl6_eq, hloc5', hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]
      exact hget_none0 7 (by decide)
    iintro %id7 %ba7 %fr7 %st8 %⟨_, _, _, _, hfn7, hloc7, hother7, hst8⟩ Htok7 Hun7
    irevert Hun7; rw [borrows_stackPlace_widen_eq]; iintro Hun7
    icases stackSlotTok_extract_info id7 .Stack ba7 sz8 al8 $$ Htok7 with ⟨Htok7, #Hinfo7⟩
    have hget3_7 : fr7.locals.get { raw := mkName 3 } = some { addr := p3.addr, provenance := some (id3, ()) } := by
      rw [hother7 _ (by decide), hfr_sl7_eq, hloc7', hother6 _ (by decide), hfr_sl6_eq, hloc5', hother5 _ (by decide), hfr_sl5_eq, hother4 _ (by decide), hfr_sl4_eq, hother9 _ (by decide), hfr_sl9_eq]; exact hloc3'
    have hget7_7 : fr7.locals.get { raw := mkName 7 } = some ⟨ba7, some (id7, ())⟩ := by
      rw [hloc7]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp7_8 := mkLp fr7 7 id7 ba7 refMutU64Ty sz8 al8 hfn7 hget7_7 incChosenMfn_l7 $$ Hinfo7
    ihave #Hlp3_8 := mkLp fr7 3 id3 p3.addr refMutU64Ty sz8 al8 hfn7 hget3_7 incChosenMfn_l3 $$ Hinfo3
    -- [8] _7 := Ref((*_3), TwoPhaseMut)
    iapply (borrows_step_reborrow_mut_u64 (ctx := ctx) (ci := ci) (st := st8)
      hpc_bdl hpc_prog hcb 7 3 .TwoPhaseMut (Or.inr rfl) fr7 (by rw [hst8, Thread.curFrame_append_singleton])
      id7 ba7 sz8 al8 id3 p3.addr sz8 al8 ply (.Int (Int.ofNat vy.toNat)) BackY) $$ Hlp7_8 Hlp3_8 Hun7 Hp3 [Hy]
    · iapply (borrowsMutRefD_pack pc0.env u64Ty sz8 ply (.Int (Int.ofNat vy.toNat)) BackY)
      iframe Hy Hiy
      iintro %w Hw; imodintro; iexact Hw
    iintro Hp7 Hp3 Hhy %st9 %hst9
    rcases borrows_sameRuntime_frame hst9 hst8 with ⟨fr9', hst9_eq, hfn9', hloc9'⟩
    have hfn9'' : fr9'.func = ctx.mfn := hfn9'.trans hfn7
    have hloc9_ins : fr9.locals = fr0.locals.insertOnly { raw := mkName 9 } ⟨ba9, some (id9, ())⟩ := by
      rw [hloc9, hfr_sl9_eq]
    have hloc4_ins : fr4.locals = fr9.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩ := by
      rw [hloc4, hfr_sl4_eq]
    have hloc5_ins : fr5.locals = fr4.locals.insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
      rw [hloc5, hfr_sl5_eq]
    have hloc6_ins : fr6.locals = fr5.locals.insertOnly { raw := mkName 6 } ⟨ba6, some (id6, ())⟩ := by
      rw [hloc6, hfr_sl6_eq, hloc5']
    have hloc7_ins : fr7.locals = fr6.locals.insertOnly { raw := mkName 7 } ⟨ba7, some (id7, ())⟩ := by
      rw [hloc7, hfr_sl7_eq, hloc7']
    have Hcall := incChosen_call (pc0 := pc0) rfl rfl ctx ci TermPost hfn_dom0 hcb rfl rfl hmfn_eq hctx_sb hret_ty_eq
      b plx ply vx vy hnoov ret_ptr p1 p2 p3 id0 id1 id2 id3 id4 id5 id6 id7 id9
      ba4 ba5 ba6 ba7 ba9 hba9 hal9 hinb16_9 hprov0 hprov1 hprov2 hprov3
      hret_eq.symm hp1_eq.symm hp2_eq.symm hp3_eq.symm hplx_al hplx_meta hply_al hply_meta
      fr0 fr9 fr4 fr5 fr6 fr7 fr9' hloc0 hperm0 hget_none0
      hloc9_ins hloc4_ins hloc5_ins hloc6_ins hloc7_ins hloc9' hfn9'' (st9 := st9) hst9_eq
    iapply Hcall $$ Hinfo0 Hinfo1 Hinfo2 Hinfo3 Hinfo4 Hinfo5 Hinfo6 Hinfo7
      Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Hun4 Htok5 Hp5 Htok6 Hp6
      Htok7 Hp7 Htok9 Hun9 Hhx Hhy Htok

end IncChosen

end LLBC.Showcases.BorrowsAndLoops
