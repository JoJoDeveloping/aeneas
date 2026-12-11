/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersMainHelpers

/-!
# Showcase #3: Generics, Arrays, Slices, `Box<u64>`, `NonZeroU64`, & `dyn Eval` — `main` & Closed `X86_64` Adequacy

Top-level umbrella, `containers::main` (`fun_decls[5]`) structured LLBC AST verification, and
closed parameter-free `X86_64` machine adequacy module for
`Proofs/LLBC/Showcases/rust_containers/containers.llbc` (extracted from `containers.rs` by Charon `0.1.341`):

1. **Companion Modules Re-Exported** (via `GenericsAndContainersMainHelpers`):
   - `GenericsAndContainersDefs`: concrete layout oracle `containersProgOracle`, unconditional
     `containersProgBundle_oracleValid`, `containersProgBundle_polyTysWf`,
     `containersProgBundle_oracleExact`, `containersProgBundle_noCycleStubs`, `printMfn_lfn_spec`,
     and `intWithOverflowMfn_lfn_spec`.
   - `GenericsAndContainersPolyDyn`: polymorphic `SemTyInterp`-quantified `firstOfTwo_poly_lfn_wp`,
     `firstOfTwo_nonZeroU64_lfn_spec`, `<ConstVal as Eval>::eval`, `<DoubleVal as Eval>::eval`,
     `VTableMethod` shims (`constValVtShim_lfn_spec`, `doubleValVtShim_lfn_spec`), and
     `evalDyn_lfn_spec`.
   - `GenericsAndContainersLoops`: `NonZeroU64::{new, get}`, niche-optimized
     `Option<NonZeroU64>::unwrap`, `slice::len`, const-generic `arraySum_constGeneric_lfn_wp` /
     `arraySum3_lfn_spec`, and arbitrary-length `sliceSum_lfn_spec` / `sliceSum3_lfn_spec`.
   - `GenericsAndContainersBox`: `PromotedCache` invariant `gcStaticCacheInv` &
     `gcStaticCacheInv_alloc`, `boxNewU64RealMfn_lfn_spec`, `boxDropGlueU64Mfn_lfn_spec`, and
     `boxAdd_lfn_spec`.
2. **`main_lfn_spec` (`fun_decls[5]`, `containers.rs:59-75`)**:
   - Verified **100% on `mainFd`'s structured LLBC AST** via `LAstWP` (zero raw CFG basic-block
     stepping on `main`), exercising `array_sum(&[10, 20, 30]) = 60`,
     `first_of_two([NonZeroU64::new(7).unwrap(), NonZeroU64::new(9).unwrap()]).get() = 7`,
     unsized coercion `&[u64; 3] -> &[u64]` + `slice_sum(xs) = 60`,
     heap `box_add(Box::new(3), Box::new(4)) = 7`,
     trait-object unsizing `&ConstVal(5) -> &dyn Eval` & `&DoubleVal(6) -> &dyn Eval` +
     `eval_dyn(&c) + eval_dyn(&d) = 5 + 12 = 17`, checked summation `total = 151`, and
     `minirust_print(151)` (`stdout = "151\n"`).
3. **`containers_verified_no_ub_panic_abort`**:
   - Closed, completely parameter-free, Iris-free `X86_64` `RawMachineTrace` adequacy theorem over
     `containersMonoProg`, proving zero panic, zero UB/abort/ill-formed states, and
     `out = "151\n" ∧ err = ""` upon termination.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace LLBC.Showcases.GenericsAndContainers

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Showcases

/-! ## Section 1: Function-Pointer Full Validity Extraction & `main` Checked-Add Wrapper -/

private theorem gcMain_mem_matchingPolyTysFast_u64 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle} {pt : PolyTyId}
    (h : checkTyLowers krate 8 bundle (.Scalar (.Integer (.Unsigned .U64))) pt = true) :
    pt ∈ gc_matchingPolyTysFast krate bundle (.Scalar (.Integer (.Unsigned .U64))) := by
  have h0 := h
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : bundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d => rw [hd] at h; refine List.mem_filter.mpr ⟨gcMain_mem_collectIdx hd ?_, h0⟩; dsimp only at h; cases d <;> exact h

private theorem gcMain_mem_matchingTraitRefsFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {tid : TraitRefId}
    (h : checkTraitRefLowers krate 8 bundle tr tid = true) :
    tid ∈ gc_matchingTraitRefsFast krate bundle tr := by
  have h0 := h
  dsimp only [checkTraitRefLowers] at h; unfold checkTraitRefLowersAux at h
  cases hd : bundle.traitRefs[tid]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; dsimp only at h; refine List.mem_filter.mpr ⟨gcMain_mem_collectIdx hd ?_, h0⟩
    unfold gcQuickTrCand; cases hk : tr.kind with
    | TraitImpl iref =>
      rw [hk] at h; dsimp only at h ⊢; cases d <;> try (cases h; done)
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1
    | BuiltinOrAuto isNoop _ _ _ =>
      rw [hk] at h; dsimp only at h ⊢; cases d <;> try (cases h; done)
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1).1
    | _ => rfl

private theorem gcMain_calleesResolve_1u64_3tr_of_Gc {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tbl : MonoTables} {monoEnv : MonoEnv} {fid : Nat} {regs : List MiniRust.LLBC.Region}
    {tr0 tr1 tr2 : MiniRust.LLBC.TraitRef} {expected : FnName}
    (hgc : checkAllLoweredCalleesResolveToGc krate bundle tbl monoEnv
      { kind := .Fun fid, generics := { regions := regs, types := [.Scalar (.Integer (.Unsigned .U64))], constGenerics := [], traitRefs := [tr0, tr1, tr2] } } expected = true) :
    checkAllLoweredCalleesResolveTo krate bundle tbl monoEnv
      { kind := .Fun fid, generics := { regions := regs, types := [.Scalar (.Integer (.Unsigned .U64))], constGenerics := [], traitRefs := [tr0, tr1, tr2] } } expected = true := by
  let ty0 : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
  let Lt := gc_matchingPolyTys krate 8 bundle ty0
  let L0 := gc_matchingTraitRefs krate 8 bundle tr0
  let L1 := gc_matchingTraitRefs krate 8 bundle tr1
  let L2 := gc_matchingTraitRefs krate 8 bundle tr2
  let cands : List PolyCallee :=
    (Lt.flatMap fun t => ([[]] : List (List PolyTyId)).map (t :: ·)).flatMap fun tArgs =>
      (L0.flatMap fun x0 => (L1.flatMap fun x1 => (L2.flatMap fun x2 =>
        ([[]] : List (List TraitRefId)).map (x2 :: ·)).map (x1 :: ·)).map (x0 :: ·)).map fun trArgs =>
        .Fun { funId := fid, typeArgs := tArgs, constArgs := [], traitRefs := trArgs }
  have hall : gc_allLoweredCallees? krate 8 bundle
      { kind := .Fun fid, generics := { regions := regs, types := [ty0], constGenerics := [], traitRefs := [tr0, tr1, tr2] } } =
      some cands := rfl
  let Ft := gc_matchingPolyTysFast krate bundle ty0
  let F0 := gc_matchingTraitRefsFast krate bundle tr0
  let F1 := gc_matchingTraitRefsFast krate bundle tr1
  let F2 := gc_matchingTraitRefsFast krate bundle tr2
  let fastCands : List PolyCallee :=
    (Ft.flatMap fun t => ([[]] : List (List PolyTyId)).map (t :: ·)).flatMap fun tArgs =>
      (F0.flatMap fun x0 => (F1.flatMap fun x1 => (F2.flatMap fun x2 =>
        ([[]] : List (List TraitRefId)).map (x2 :: ·)).map (x1 :: ·)).map (x0 :: ·)).map fun trArgs =>
        .Fun { funId := fid, typeArgs := tArgs, constArgs := [], traitRefs := trArgs }
  change fastCands.all _ = true at hgc; rw [List.all_eq_true] at hgc
  unfold checkAllLoweredCalleesResolveTo; rw [hall]; dsimp only
  rw [List.all_eq_true]; intro callee hmem
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_singleton] at hmem
  rcases hmem with ⟨_, ⟨t, ht, _, ⟨rfl, rfl⟩⟩, _, ⟨x0, hx0, _, ⟨⟨x1, hx1, _, ⟨⟨x2, hx2, _, ⟨rfl, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩, rfl⟩
  apply hgc; simp only [fastCands, List.mem_flatMap, List.mem_map, List.mem_singleton]
  exact ⟨[t], ⟨t, gcMain_mem_matchingPolyTysFast_u64 (List.mem_filter.mp ht).2, [], ⟨rfl, rfl⟩⟩,
    [x0, x1, x2], ⟨x0, gcMain_mem_matchingTraitRefsFast (List.mem_filter.mp hx0).2, [x1, x2],
      ⟨⟨x1, gcMain_mem_matchingTraitRefsFast (List.mem_filter.mp hx1).2, [x2],
        ⟨⟨x2, gcMain_mem_matchingTraitRefsFast (List.mem_filter.mp hx2).2, [], ⟨rfl, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩, rfl⟩

gc_def_main_phase mainPhase5a_eq := 66 15
gc_def_main_phase mainPhase5b_eq := 81 17

private theorem gcMain_res_u64 :
    checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (.Scalar (.Integer (.Unsigned .U64))) gcU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_constVal :
    checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 22) gcStructU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_constVal_allowPo :
    checkAllMatchingPolyTysResolveAllowPoGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 22) gcStructU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_shrRef_constVal :
    checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 22) gcRefShrStructU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_doubleVal :
    checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 23) gcStructU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_doubleVal_allowPo :
    checkAllMatchingPolyTysResolveAllowPoGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 23) gcStructU64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_shrRef_doubleVal :
    checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 23) gcRefShrStructU64Ty = true := by gc_kernel_cbv
private theorem gc_getD_of_eq_some {α : Type} {o : Option α} {x d : α} (h : o = some x) : o.getD d = x := by
  subst h; rfl
private theorem gc_subst_rhs {α : Type} (f : α → Bool) {a b : α} (hab : a = b) (ha : f a = true) : f b = true :=
  hab ▸ ha
private noncomputable def gcRefShrDynEvalFastTy : MiniRust.Ty :=
  (mainMfn.locals.get ⟨mkName 26⟩).getD gcUnitTy
private theorem gcRefShrDynEvalFastTy_eq : gcRefShrDynEvalFastTy = gcRefShrDynEvalTy :=
  gc_getD_of_eq_some mainMfn_l26
private theorem gcMain_evalDynName_eq : (⟨mkName 13⟩ : FnName) = evalDynName :=
  (beq_iff_eq.mp (by gc_kernel_cbv : (evalDynName == ⟨mkName 13⟩) = true)).symm
private theorem gcMain_addOvU64Name_eq : (⟨mkName 18⟩ : FnName) = addOverflowU64Name :=
  (beq_iff_eq.mp (by gc_kernel_cbv : (addOverflowU64Name == ⟨mkName 18⟩) = true)).symm
private theorem gcMain_res_refDyn26 :
    checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 26) gcRefShrDynEvalTy = true :=
  gc_subst_rhs (checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 26))
    gcRefShrDynEvalFastTy_eq (by gc_kernel_cbv)
private theorem gcMain_res_refDyn30 :
    checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 30) gcRefShrDynEvalTy = true :=
  gc_subst_rhs (checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv (gcSbLocalTy mainSb 30))
    gcRefShrDynEvalFastTy_eq (by gc_kernel_cbv)
private theorem gcMain_evalDyn79_res :
    checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv (gcSbCallFp mainSb 79) evalDynName = true :=
  gc_subst_rhs (checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv (gcSbCallFp mainSb 79))
    gcMain_evalDynName_eq (by gc_kernel_cbv)
private theorem gcMain_evalDyn89_res :
    checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv (gcSbCallFp mainSb 89) evalDynName = true :=
  gc_subst_rhs (checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv (gcSbCallFp mainSb 89))
    gcMain_evalDynName_eq (by gc_kernel_cbv)

private theorem gcMain_addOvU64_91_gc :
    checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv
      (gcSbCallFp mainSb 91) addOverflowU64Name = true :=
  gc_subst_rhs (checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv (gcSbCallFp mainSb 91))
    gcMain_addOvU64Name_eq (by gc_kernel_cbv)

private theorem gcMain_addOvU64_91 :
    checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv
      (gcSbCallFp mainSb 91) addOverflowU64Name = true :=
  gcMain_calleesResolve_1u64_3tr_of_Gc gcMain_addOvU64_91_gc

private theorem gcMain_calleesResolve_of_sameGen {fp1 fp2 : MiniRust.LLBC.FnPtr} {expected : FnName}
    (hk : fp1.kind = fp2.kind) (ht : fp1.generics.types = fp2.generics.types)
    (hc : fp1.generics.constGenerics = fp2.generics.constGenerics)
    (htr : fp1.generics.traitRefs = fp2.generics.traitRefs)
    (h : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp1 expected = true) :
    checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp2 expected = true := by
  unfold checkAllLoweredCalleesResolveTo gc_allLoweredCallees? at h ⊢
  rw [← hk, ← ht, ← hc, ← htr]; exact h

section MainAuxAndPhases4To6

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

/-- Full function-pointer table membership, address bounds, non-nullity, and `fnFromPtr` resolution
    extracted from `prog_init_resources` (`fn_init_res`). -/
def GcFnPtrFullValid (env : GlobalEnv (BasicMem X86_64))
    (fnName : FnName) (func : Function) (fnPtr : MrThinPtr) : Prop :=
  FnPtrDomValid env fnName fnPtr ∧
  0 < fnPtr.addr ∧
  SpecInt.inBounds fnPtr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
  (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok func)

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fn_init_res_extract_full_one
    {prog : Program} {m₀ : Machine (BasicMem X86_64)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem X86_64)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId)
    {fnName : FnName} {func : Function}
    (hfn : prog.functions.get fnName = some func) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      (∃ fnPtr : MrThinPtr, ⌜GcFnPtrFullValid m₀.toGlobalEnv fnName func fnPtr⌝) ∗
      listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries := by
  have hmem : (fnName, func) ∈ prog.functions.entries :=
    specMap_get_mem_entries prog.functions fnName func hfn
  iintro Hlist
  icases fn_init_res_extract_fnFromPtr hpost hfn $$ Hlist with
    ⟨%fnPtr, ⟨%hget, %hpos, %hinj, %hfrom⟩, Hlist⟩
  icases listSep_split_mem (fn_init_res X86_64 m₀.toGlobalEnv) hmem $$ Hlist with ⟨Hres, Hback⟩
  iunfold fn_init_res at Hres
  icases Hres with ⟨%fnPtr2, %fnId2, ⟨%hget2, %hprov2, %hpos2, %hinb2⟩, Hinfo2, Hal2⟩
  have hptr_eq : fnPtr2 = fnPtr := Option.some.inj (hget2.symm.trans hget)
  subst fnPtr2
  ihave Hlist' : listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries $$ [Hback Hinfo2 Hal2]
  · iapply Hback; iunfold fn_init_res; iexists fnPtr, fnId2
    isplitr; { ipureintro; exact ⟨hget, hprov2, hpos2, hinb2⟩ }
    iframe Hinfo2 Hal2
  isplitr [Hlist']
  · iexists fnPtr; ipureintro; exact ⟨⟨hget, hinj⟩, hpos, hinb2, hfrom⟩
  · iexact Hlist'

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem fn_init_res_extract_all_full_get
    {prog : Program} {m₀ : Machine (BasicMem X86_64)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem X86_64)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    ∀ l : List (FnName × Function),
      listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
        ⌜∀ fnName func, (fnName, func) ∈ l → prog.functions.get fnName = some func →
          ∃ fnPtr : MrThinPtr, GcFnPtrFullValid m₀.toGlobalEnv fnName func fnPtr⌝ ∗
        listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries := by
  intro l
  induction l with
  | nil =>
    iintro H; isplitr; { ipureintro; intro _ _ h; cases h }; iexact H
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    iintro H
    icases ih $$ H with ⟨%htl, H⟩
    by_cases hk : prog.functions.get k = some v
    · icases fn_init_res_extract_full_one hpost hk $$ H with ⟨⟨%fnPtr, %hfull⟩, H'⟩
      isplitr
      · ipureintro
        intro fnName func hmem hfn
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2; exact ⟨fnPtr, hfull⟩
        · exact htl fnName func hmem' hfn
      iexact H'
    · isplitr
      · ipureintro
        intro fnName func hmem hfn
        rcases List.mem_cons.mp hmem with h_eq | hmem'
        · injection h_eq with h1 h2; subst h1 h2; exact absurd hfn hk
        · exact htl fnName func hmem' hfn
      iexact H

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem fn_init_res_extract_all_full_dom
    {prog : Program} {m₀ : Machine (BasicMem X86_64)} {start_fn : Function} {ret_ty : MiniRust.Ty}
    {t₀ : Thread (BasicMem X86_64)} {retPtr : ThinPointer (BasicProvenance Unit)} {retId : AllocId}
    (hpost : MachineNewPost X86_64 prog .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries ⊢@{IProp GF}
      ⌜∀ fnName func, prog.functions.get fnName = some func →
        ∃ fnPtr : MrThinPtr, GcFnPtrFullValid m₀.toGlobalEnv fnName func fnPtr⌝ ∗
      listSep (fn_init_res X86_64 m₀.toGlobalEnv) prog.functions.entries := by
  iintro H
  icases fn_init_res_extract_all_full_get hpost prog.functions.entries $$ H with ⟨%hall, H'⟩
  isplitr
  · ipureintro
    intro fnName func hfn
    exact hall fnName func (specMap_get_mem_entries prog.functions fnName func hfn) hfn
  iexact H'

/-- Specialized 3-statement `u64 + u64` checked addition wrapper on `mainAstCtx` (`isLiveDst = false`). -/
private theorem gcMain_step_checked_add_u64
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid env0 fnName fnPtr)
    {fp : MiniRust.LLBC.FnPtr}
    (hcallee_chk : checkAllLoweredCalleesResolveTo containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp addOverflowU64Name = true)
    (hc_notC : checkCallRegularAbi containersCrate fp .C = false)
    {dst ov src1 src2 : Nat} {ovTy : MiniRust.LLBC.Ty}
    {adata : MiniRust.LLBC.AssertData} {uw1 uw2 : MiniRust.LLBC.Block}
    (x y : UInt64) (vx vy vsum : Int) (hnoov : x.toNat + y.toNat < 2 ^ 64)
    (hov_nn : isNonNullTy containersCrate ovTy = false)
    (hov_nb : isLoweredBoxTy containersCrate ovTy = false)
    (hov_nd : isDynMetadataTy containersCrate ovTy = false)
    (hadata_cond : adata.cond = .Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 1), ty := .Scalar .Bool })
    (hadata_exp : adata.expected = false)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp,
               args := [.Copy { kind := .Local src1, ty := .Scalar (.Integer (.Unsigned .U64)) },
                        .Copy { kind := .Local src2, ty := .Scalar (.Integer (.Unsigned .U64)) }] }
          { kind := .Local ov, ty := ovTy } uw1 ::
        .Assert adata uw2 ::
        .Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
          (.Use (.Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 0),
                         ty := .Scalar (.Integer (.Unsigned .U64)) }) true) ::
        rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hmfn_ov : mainMfn.locals.get ⟨mkName ov⟩ = some gcTupleU64BoolTy)
    (id_dst id_ov id_s1 id_s2 : AllocId) (ba_dst ba_ov ba_s1 ba_s2 : Address)
    (hget_ov : fr.locals.get ⟨mkName ov⟩ = some ⟨ba_ov, some (id_ov, ())⟩)
    (hba_ov : 0 < ba_ov) (hal_ov : gcAl8.isAligned ba_ov = true)
    (hinb_ov : SpecInt.inBounds (ba_ov + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hvx : vx = Int.ofNat x.toNat := by rfl) (hvy : vy = Int.ofNat y.toNat := by rfl)
    (hvsum : vsum = Int.ofNat (x.toNat + y.toNat) := by rfl) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 -∗
    localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16 -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int vx) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int vy) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int vsum) gcU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int vx) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int vy) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hvx hvy hvsum
  exact gc_step_checked_add false (ctx := mainAstCtx env0 hprog) rfl hprog rfl rfl hfn_dom
    hcallee_chk addOverflowU64Mfn_get addOverflowU64Mfn_wf addOverflowU64Mfn_vsz
    hc_notC addOverflowU64Mfn_cc addOverflowU64Mfn_start addOverflowU64Mfn_ret addOverflowU64Mfn_args
    addOverflowU64Mfn_l0 addOverflowU64Mfn_l1 addOverflowU64Mfn_l2 addOverflowU64Mfn_bb0
    x y hnoov (Or.inl rfl) hov_nn hov_nb hov_nd (Or.inl rfl) hadata_cond hadata_exp
    fr hst hmfn_ov id_dst id_ov id_s1 id_s2 ba_dst ba_ov ba_s1 ba_s2 hget_ov hba_ov hal_ov hinb_ov unitValue

/-! ## Section 2: Phases 4–6 of `containers::main` (`statements[55..151]`) -/

/-- Phase 4 (`statements[55..65]`): `s_box = box_add(Box::new(3), Box::new(4)) == 7`,
    exercising `boxNewU64RealMfn_lfn_spec` with `gcStaticCacheInv` and `boxAdd_lfn_spec`. -/
private theorem main_phase4_boxAdd
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    {post : LAstPost X86_64 GF}
    {live55 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot19 : gcHasLocal ⟨mkName 19⟩ live55 = false)
    (hnot20 : gcHasLocal ⟨mkName 20⟩ live55 = false)
    (hnot21 : gcHasLocal ⟨mkName 21⟩ live55 = false)
    {st55 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 55)}
    (fr55 : StackFrame (BasicMem X86_64))
    (hst55 : st55.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr55], state := .Enabled, unwind_payloads := ci.up })
    (hfn55 : fr55.func = mainMfn)
    (hlocs55 : MainLocals fr55.locals live55)
    (id49 : AllocId) (ba49 : Address)
    (hmem49 : (⟨mkName 49⟩, ⟨ba49, some (id49, ())⟩) ∈ live55) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    gcStaticCacheInv env0 -∗
    alloc_info (T := X86_64) id49 .Stack ba49 gcSz1 gcAl1 -∗
    live_place_pts X86_64 pc0.env (stackPlace id49 ba49) (.own 1) (.Bool false) .Bool -∗
    ((∀ (id19 : AllocId) (ba19 : Address)
        (fr66 : StackFrame (BasicMem X86_64))
        (st66 : AstState X86_64 ctx ci (mainSb.body.statements.drop 66)),
      ⌜fr66.func = mainMfn ∧
        MainLocals fr66.locals ((⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩) :: live55) ∧
        st66.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr66], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      live_place_pts X86_64 pc0.env (stackPlace id49 ba49) (.own 1) (.Bool false) .Bool -∗
      stackSlotTok X86_64 id19 .Stack ba19 gcSz8 gcAl8 -∗
      live_place_pts X86_64 pc0.env (stackPlace id19 ba19) (.own 1) (.Int 7) gcU64Ty -∗
      alloc_info (T := X86_64) id19 .Stack ba19 gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 66) post st66) -∗
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 55) post st55) := by
  intro pc0 ctx; iintro #Hcache #Hinfo49 Hp49 Hk
  iapply (gcMain_cast_phase_stmts mainPhase4_eq); iintro %st55' %hst55'
  have hst55_p : st55'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr55], state := .Enabled, unwind_payloads := ci.up } := hst55'.trans hst55
  -- [55..56] StorageLive 19, 20
  iapply (gc_step_sl 19 gcU64Ty gcSz8 gcAl8 fr55 hst55_p hfn55 hlocs55 rfl mainMfn_l19 gc_u64_layout (gc_u64_wf _) hnot19)
  iintro %id19 %ba19 %fr56 %st56 %⟨_, _, _, hfn56, hlocs56, hst56⟩ Htok19 Hun19 #Hinfo19
  iapply (gc_step_sl 20 gcBoxU64Ty gcSz8 gcAl8 fr56 hst56 hfn56 hlocs56 rfl mainMfn_l20 gc_boxU64_layout (gc_boxU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot20]))
  iintro %id20 %ba20 %fr57 %st57 %⟨_, _, _, hfn57, hlocs57, hst57⟩ Htok20 Hun20 #Hinfo20
  -- [57] Call _20 := Box::new(3u64)
  iapply (gcMain_step_call_box_new (cVal := 3) boxNewU64RealName boxNewU64RealMfn
    gcMain_boxNewU64RealMfn_get gcMain_boxNewU64RealMfn_cc gcMain_boxNewU64RealMfn_ret
    gcMain_boxNewU64RealMfn_args gcMain_boxNewU64RealMfn_l1
    (boxNewU64Spec pc0 (.Int (Int.ofNat (3 : UInt64).toNat)))
    (boxNewU64RealMfn_lfn_spec pc0 hprog TermPost hfn_dom (.Int (Int.ofNat (3 : UInt64).toNat)))
    (fun _ => .rfl) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv)
    hfn_dom mainMfn_l20 fr57 hst57 hfn57 id20 ba20 (hlocs57.get (by simp))) $$ Hinfo20 Hun20 []
  · iunfold boxNewU64Spec; isplitr; { ipureintro; rfl }; iexact Hcache
  iintro %aid20 %ptr20 %⟨hp20_pos, hp20_al, hp20_inb8, hp20_inb0, hp20_prov⟩ Hp20 Htok_h20 Hp_h20 %st58 %hsr58
  rcases gc_sameRuntime_frame hsr58 hst57 with ⟨fr58, hst58, hfn58, hloc58⟩
  have hlocs58 : MainLocals fr58.locals _ := hloc58 ▸ hlocs57
  have hfn58_m : fr58.func = mainMfn := hfn58.trans hfn57
  -- [58] _49 := true
  ihave #Hlp49_58 := gc_localPlace_of_allocInfo fr58 49 id49 ba49 .Bool gcSz1 gcAl1 (hfn58_m ▸ mainMfn_l49) (hlocs58.get (by simp [hmem49])) $$ Hinfo49
  iapply (gcMain_step_assign_bool true (by gc_kernel_cbv) fr58 (by rw [hst58, Thread.curFrame_append_singleton]) id49 ba49 (.Bool false)) $$ Hlp49_58 [Hp49]
  · dsimp only [cond]; iexact Hp49
  iintro Hp49 %st59 %hsr59
  rcases gc_sameRuntime_frame hsr59 hst58 with ⟨fr59, hst59, hfn59, hloc59⟩
  have hlocs59 : MainLocals fr59.locals _ := hloc59 ▸ hlocs58
  have hfn59_m : fr59.func = mainMfn := hfn59.trans hfn58_m
  -- [59..60] StorageLive 21; Call _21 := Box::new(4u64)
  iapply (gc_step_sl 21 gcBoxU64Ty gcSz8 gcAl8 fr59 hst59 hfn59_m hlocs59 rfl mainMfn_l21 gc_boxU64_layout (gc_boxU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot21]))
  iintro %id21 %ba21 %fr60 %st60 %⟨_, _, _, hfn60, hlocs60, hst60⟩ Htok21 Hun21 #Hinfo21
  iapply (gcMain_step_call_box_new (cVal := 4) boxNewU64RealName boxNewU64RealMfn
    gcMain_boxNewU64RealMfn_get gcMain_boxNewU64RealMfn_cc gcMain_boxNewU64RealMfn_ret
    gcMain_boxNewU64RealMfn_args gcMain_boxNewU64RealMfn_l1
    (boxNewU64Spec pc0 (.Int (Int.ofNat (4 : UInt64).toNat)))
    (boxNewU64RealMfn_lfn_spec pc0 hprog TermPost hfn_dom (.Int (Int.ofNat (4 : UInt64).toNat)))
    (fun _ => .rfl) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv)
    hfn_dom mainMfn_l21 fr60 hst60 hfn60 id21 ba21 (hlocs60.get (by simp))) $$ Hinfo21 Hun21 []
  · iunfold boxNewU64Spec; isplitr; { ipureintro; rfl }; iexact Hcache
  iintro %aid21 %ptr21 %⟨hp21_pos, hp21_al, hp21_inb8, hp21_inb0, hp21_prov⟩ Hp21 Htok_h21 Hp_h21 %st61 %hsr61
  rcases gc_sameRuntime_frame hsr61 hst60 with ⟨fr61, hst61, hfn61, hloc61⟩
  have hlocs61 : MainLocals fr61.locals _ := hloc61 ▸ hlocs60
  have hfn61_m : fr61.func = mainMfn := hfn61.trans hfn60
  -- [61] _49 := false
  ihave #Hlp49_61 := gc_localPlace_of_allocInfo fr61 49 id49 ba49 .Bool gcSz1 gcAl1 (hfn61_m ▸ mainMfn_l49) (hlocs61.get (by simp [hmem49])) $$ Hinfo49
  iapply (gcMain_step_assign_bool true (by gc_kernel_cbv) fr61 (by rw [hst61, Thread.curFrame_append_singleton]) id49 ba49 (.Bool true)) $$ Hlp49_61 [Hp49]
  · dsimp only [cond]; iexact Hp49
  iintro Hp49 %st62 %hsr62
  rcases gc_sameRuntime_frame hsr62 hst61 with ⟨fr62, hst62, hfn62, hloc62⟩
  have hlocs62 : MainLocals fr62.locals _ := hloc62 ▸ hlocs61
  have hfn62_m : fr62.func = mainMfn := hfn62.trans hfn61_m
  -- [62] Call _19 := box_add(Move _20, Move _21) (`s_box == 7`)
  ihave #Hlp20_62 := gc_localPlace_of_allocInfo fr62 20 id20 ba20 gcBoxU64Ty gcSz8 gcAl8 (hfn62_m ▸ mainMfn_l20) (hlocs62.get (by simp)) $$ Hinfo20
  ihave #Hlp21_62 := gc_localPlace_of_allocInfo fr62 21 id21 ba21 gcBoxU64Ty gcSz8 gcAl8 (hfn62_m ▸ mainMfn_l21) (hlocs62.get (by simp)) $$ Hinfo21
  ihave Hba62 := (gcMain_step_call_box_add (TermPost := TermPost) (post := post) boxAddName boxAddMfn
    gcMain_boxAddMfn_get gcMain_boxAddMfn_cc gcMain_boxAddMfn_ret gcMain_boxAddMfn_args
    gcMain_boxAddMfn_l1 gcMain_boxAddMfn_l2 aid20 aid21 ptr20 ptr21 3 4 hp20_prov hp21_prov
    (boxAddSpec pc0 aid20 aid21 ptr20 ptr21 3 4 (by decide))
    (boxAdd_lfn_spec pc0 hprog TermPost hfn_dom aid20 aid21 ptr20 ptr21 3 4 (by decide))
    (by gc_kernel_cbv) (by gc_kernel_cbv) hfn_dom mainMfn_l19
    fr62 hst62 id19 id20 id21 ba19 ba20 ba21 (hlocs62.get (by simp))) $$ Hlp20_62 Hlp21_62 Hun19
  ihave Hba62 := Hba62 $$ Hp20 Hp21 Htok_h20
  iapply Hba62 $$ Hp_h20 Htok_h21 Hp_h21 []
  · iintro Htok_h20 Hp_h20 Htok_h21 Hp_h21
    iunfold boxAddSpec
    isplitr
    · ipureintro
      exact ⟨rfl, hp20_pos, hp20_al, hp20_inb8, hp20_inb0, hp20_prov,
        hp21_pos, hp21_al, hp21_inb8, hp21_inb0, hp21_prov⟩
    iframe Htok_h20 Hp_h20 Htok_h21 Hp_h21 Hcache
  iintro %rv19 Hpost19 Hp19 Hun20 Hun21 %st63 %hsr63
  iunfold boxAddSpec at Hpost19; icases Hpost19 with %hrv19; subst hrv19
  ihave Hp19 := gcMain_cast_pts_val (.Int 7) $$ Hp19 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr63 hst62 with ⟨fr63, hst63, hfn63, hloc63⟩
  have hlocs63 : MainLocals fr63.locals _ := hloc63 ▸ hlocs62
  -- [63..65] StorageDead 21 (`uninit`); _49 := false; StorageDead 20 (`uninit`)
  iapply (gc_step_sd_uninit 21 gcBoxU64Ty gcSz8 gcAl8 fr63 hst63 (hfn63.trans hfn62_m) hlocs63 rfl
    mainMfn_l21 gc_boxU64_layout (gc_boxU64_wf _) id21 ba21 (by simp))
  isplitl [Htok21]; { iexact Htok21 }; isplitl [Hun21]; { iexact Hun21 }; iintro %fr64 %st64 %⟨hfn64, hlocs64, hst64⟩
  have hrem21 : gcRemoveLocal ⟨mkName 21⟩ ((⟨mkName 21⟩, ⟨ba21, some (id21, ())⟩) :: (⟨mkName 20⟩, ⟨ba20, some (id20, ())⟩) ::
      (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩) :: live55) =
      (⟨mkName 20⟩, ⟨ba20, some (id20, ())⟩) :: (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩) :: live55 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot21]
  rw [hrem21] at hlocs64
  ihave #Hlp49_64 := gc_localPlace_of_allocInfo fr64 49 id49 ba49 .Bool gcSz1 gcAl1 (hfn64 ▸ mainMfn_l49) (hlocs64.get (by simp [hmem49])) $$ Hinfo49
  iapply (gcMain_step_assign_bool true (by gc_kernel_cbv) fr64 (by rw [hst64, Thread.curFrame_append_singleton]) id49 ba49 (.Bool false)) $$ Hlp49_64 [Hp49]
  · dsimp only [cond]; iexact Hp49
  iintro Hp49 %st65 %hsr65
  rcases gc_sameRuntime_frame hsr65 hst64 with ⟨fr65, hst65, hfn65, hloc65⟩
  have hlocs65 : MainLocals fr65.locals _ := hloc65 ▸ hlocs64
  iapply (gc_step_sd_uninit 20 gcBoxU64Ty gcSz8 gcAl8 fr65 hst65 (hfn65.trans hfn64) hlocs65 rfl
    mainMfn_l20 gc_boxU64_layout (gc_boxU64_wf _) id20 ba20 (by simp))
  isplitl [Htok20]; { iexact Htok20 }; isplitl [Hun20]; { iexact Hun20 }; iintro %fr66 %st66 %⟨hfn66, hlocs66, hst66⟩
  have hrem20 : gcRemoveLocal ⟨mkName 20⟩ ((⟨mkName 20⟩, ⟨ba20, some (id20, ())⟩) :: (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩) :: live55) =
      (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩) :: live55 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot20]
  rw [hrem20] at hlocs66
  unfold mainSbTail at st66 ⊢
  ihave Hk := Hk $$ %id19 %ba19 %fr66 %st66 []; { ipureintro; exact ⟨hfn66, hlocs66, hst66⟩ }
  ihave Hk := Hk $$ Hp49 Htok19; iapply Hk $$ Hp19 Hinfo19

private theorem main_phase5a_constDyn
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_full : ∀ fnName func, env0.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, GcFnPtrFullValid env0 fnName func fnPtr)
    (hvt_dom : ∀ vtName vt, env0.prog.vtables.get vtName = some vt →
      ∃ vtPtr : MrThinPtr, VTablePtrDomValid env0 vtName vtPtr)
    {post : LAstPost X86_64 GF}
    {live66 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot22 : gcHasLocal ⟨mkName 22⟩ live66 = false) (hnot23 : gcHasLocal ⟨mkName 23⟩ live66 = false)
    (hnot24 : gcHasLocal ⟨mkName 24⟩ live66 = false) (hnot25 : gcHasLocal ⟨mkName 25⟩ live66 = false)
    (hnot26 : gcHasLocal ⟨mkName 26⟩ live66 = false) (hnot27 : gcHasLocal ⟨mkName 27⟩ live66 = false)
    (hnot28 : gcHasLocal ⟨mkName 28⟩ live66 = false)
    {st66 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 66)}
    (fr66 : StackFrame (BasicMem X86_64))
    (hst66 : st66.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr66], state := .Enabled, unwind_payloads := ci.up })
    (hfn66 : fr66.func = mainMfn)
    (hlocs66 : MainLocals fr66.locals live66) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    (∀ (id22 id23 id24 id25 id28 : AllocId) (ba22 ba23 ba24 ba25 ba28 : Address)
        (fr81 : StackFrame (BasicMem X86_64))
        (st81 : AstState X86_64 ctx ci (mainSb.body.statements.drop 81)),
      ⌜0 < ba23 ∧ gcAl8.isAligned ba23 = true ∧ SpecInt.inBounds (ba23 + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
        fr81.func = mainMfn ∧
        MainLocals fr81.locals
          ((⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
           (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) ::
           (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) ∧
        st81.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr81], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id22 .Stack ba22 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id22 ba22) (.own 1) (.Tuple [.Int 5]) gcStructU64Ty -∗
      stackSlotTok X86_64 id23 .Stack ba23 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id23 ba23) (.own 1) (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)]) gcStructU64Ty -∗ alloc_info (T := X86_64) id23 .Stack ba23 gcSz8 gcAl8 -∗
      stackSlotTok X86_64 id24 .Stack ba24 gcSz8 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id24 ba24) (.own 1) gcU64Ty -∗ alloc_info (T := X86_64) id24 .Stack ba24 gcSz8 gcAl8 -∗
      stackSlotTok X86_64 id25 .Stack ba25 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id25 ba25) (.own 1) (.Int 5) gcU64Ty -∗ alloc_info (T := X86_64) id25 .Stack ba25 gcSz8 gcAl8 -∗
      stackSlotTok X86_64 id28 .Stack ba28 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id28 ba28) (.own 1) (.Ptr (stackPlace id22 ba22).ptr) gcRefShrStructU64Ty -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 81) post st81) ⊢@{IProp GF}
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 66) post st66 := by
  intro pc0 ctx; iintro Hk
  have hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr :=
    fun nm fn h => let ⟨p, hf⟩ := hfn_full nm fn h; ⟨p, hf.1⟩
  obtain ⟨vtPtr0, hvt0_get, _, hvt0_inb, hvt0_from_all⟩ := hvt_dom ⟨mkName 0⟩ constValVt (hprog ▸ constValVt_get)
  have hvt0_from : (env0.vtableFromPtr vtPtr0).run = .ret (.ok constValVt) := hvt0_from_all constValVt (hprog ▸ constValVt_get)
  obtain ⟨fp_c, ⟨hfp_c_get, _⟩, hfp_c_pos, hfp_c_inb, hfp_c_from⟩ :=
    hfn_full constValVtShimName constValVtShimMfn (hprog ▸ gcMain_constValVtShimMfn_get)
  have ⟨hwf_c, hvsz_c⟩ := function_wf_of_initOk containersMonoProg_initOk gcMain_constValVtShimMfn_get
  iapply (gcMain_cast_phase_stmts mainPhase5a_eq); iintro %st66' %hst66'
  have hst66_p : st66'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr66], state := .Enabled, unwind_payloads := ci.up } := hst66'.trans hst66
  -- [66..69] SL 22; _22 := ConstVal(5); SL 23; _23 := DoubleVal(6)
  iapply (gc_step_sl 22 gcStructU64Ty gcSz8 gcAl8 fr66 hst66_p hfn66 hlocs66 rfl mainMfn_l22 gc_structU64_layout (gc_structU64_wf _) hnot22)
  iintro %id22 %ba22 %fr67 %st67 %⟨hb22, ha22, hi22, hfn67, hlocs67, hst67⟩ Htok22 Hun22 #Hinfo22
  ihave #Hinb22 := gcMain_inbounds_stack id22 ba22 gcSz8 gcAl8 $$ Hinfo22
  iapply (gcMain_step_assign_struct_u64 (v := 5) mainMfn_l22 (by gc_kernel_cbv) (by gc_kernel_cbv)
    (by exact gcMain_res_constVal) (by exact gcMain_res_u64)
    fr67 hst67 hfn67 id22 ba22 (hlocs67.get (by simp))) $$ Hinfo22 Hun22
  iintro Hp22 %st68 %hsr68
  rcases gc_sameRuntime_frame hsr68 hst67 with ⟨fr68, hst68, hfn68, hloc68⟩; have hlocs68 : MainLocals fr68.locals _ := hloc68 ▸ hlocs67
  iapply (gc_step_sl 23 gcStructU64Ty gcSz8 gcAl8 fr68 hst68 (hfn68.trans hfn67) hlocs68 rfl mainMfn_l23 gc_structU64_layout (gc_structU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot23]))
  iintro %id23 %ba23 %fr69 %st69 %⟨hb23, ha23, hi23, hfn69, hlocs69, hst69⟩ Htok23 Hun23 #Hinfo23
  iapply (gcMain_step_assign_struct_u64 (v := 6) mainMfn_l23 (by gc_kernel_cbv) (by gc_kernel_cbv)
    (by exact gcMain_res_doubleVal) (by exact gcMain_res_u64)
    fr69 hst69 hfn69 id23 ba23 (hlocs69.get (by simp))) $$ Hinfo23 Hun23
  iintro Hp23 %st70 %hsr70
  rcases gc_sameRuntime_frame hsr70 hst69 with ⟨fr70, hst70, hfn70, hloc70⟩; have hlocs70 : MainLocals fr70.locals _ := hloc70 ▸ hlocs69
  -- [70..74] StorageLive 24, 25, 26, 27, 28
  iapply (gc_step_sl 24 gcU64Ty gcSz8 gcAl8 fr70 hst70 (hfn70.trans hfn69) hlocs70 rfl mainMfn_l24 gc_u64_layout (gc_u64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot24]))
  iintro %id24 %ba24 %fr71 %st71 %⟨_, _, _, hfn71, hlocs71, hst71⟩ Htok24 Hun24 #Hinfo24
  iapply (gc_step_sl 25 gcU64Ty gcSz8 gcAl8 fr71 hst71 hfn71 hlocs71 rfl mainMfn_l25 gc_u64_layout (gc_u64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot25]))
  iintro %id25 %ba25 %fr72 %st72 %⟨_, _, _, hfn72, hlocs72, hst72⟩ Htok25 Hun25 #Hinfo25
  iapply (gc_step_sl 26 gcRefShrDynEvalTy gcSz16 gcAl8 fr72 hst72 hfn72 hlocs72 rfl mainMfn_l26 gcRefShrDynEval_layout (hprog ▸ gcRefShrDynEval_wf) (by simp [gcHasLocal, gcLocalEq_mkName, hnot26]))
  iintro %id26 %ba26 %fr73 %st73 %⟨_, _, _, hfn73, hlocs73, hst73⟩ Htok26 Hun26 #Hinfo26
  iapply (gc_step_sl 27 gcRefShrStructU64Ty gcSz8 gcAl8 fr73 hst73 hfn73 hlocs73 rfl mainMfn_l27 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot27]))
  iintro %id27 %ba27 %fr74 %st74 %⟨_, _, _, hfn74, hlocs74, hst74⟩ Htok27 Hun27 #Hinfo27
  iapply (gc_step_sl 28 gcRefShrStructU64Ty gcSz8 gcAl8 fr74 hst74 hfn74 hlocs74 rfl mainMfn_l28 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot28]))
  iintro %id28 %ba28 %fr75 %st75 %⟨_, _, _, hfn75, hlocs75, hst75⟩ Htok28 Hun28 #Hinfo28
  -- [75..78] _28 := &_22; _27 := &(*_28); _26 := Unsize(VTable gid=1)(Move _27); SD 27
  ihave #Hlp22_75 := gc_localPlace_of_allocInfo fr75 22 id22 ba22 gcStructU64Ty gcSz8 gcAl8 (hfn75 ▸ mainMfn_l22) (hlocs75.get (by simp)) $$ Hinfo22
  ihave Href75 := (gcMain_step_ref_local_sized (TermPost := TermPost) (post := post) gcStructU64Ty gcRefShrStructU64Ty gcStructU64Pointee gcSz8
    rfl rfl rfl (by decide) gc_structU64_layout (gc_refShrStructU64_wf _) (by exact gcMain_res_shrRef_constVal) mainMfn_l28
    fr75 hst75 hfn75 id28 id22 ba28 ba22 (hlocs75.get (by simp)) hb22 ha22 hi22 (.Tuple [.Int (Int.ofNat (5 : UInt64).toNat)])) $$ Hinfo28 Hlp22_75 Hun28
  iapply Href75 $$ Hp22 Hinb22
  iintro Hp28 Hp22 %st76 %hsr76
  rcases gc_sameRuntime_frame hsr76 hst75 with ⟨fr76, hst76, hfn76, hloc76⟩; have hlocs76 : MainLocals fr76.locals _ := hloc76 ▸ hlocs75
  ihave #Hlp28_76 := gc_localPlace_of_allocInfo fr76 28 id28 ba28 gcRefShrStructU64Ty gcSz8 gcAl8 ((hfn76.trans hfn75) ▸ mainMfn_l28) (hlocs76.get (by simp)) $$ Hinfo28
  ihave Hreb76 := (gcMain_step_reborrow_ref_sized (TermPost := TermPost) (post := post) gcStructU64Ty gcRefShrStructU64Ty gcStructU64Pointee gcSz8
    rfl rfl rfl (by decide) gc_structU64_layout (gc_refShrStructU64_wf _) (by exact gcMain_res_constVal_allowPo) (by exact gcMain_res_shrRef_constVal) mainMfn_l27
    fr76 hst76 (hfn76.trans hfn75) id27 id28 ba27 ba28 (hlocs76.get (by simp)) (stackPlace id22 ba22) (.own 1) (.Tuple [.Int (Int.ofNat (5 : UInt64).toNat)])
    rfl rfl hb22 ha22 hi22) $$ Hinfo27 Hlp28_76 Hun27
  iapply Hreb76 $$ Hp28 Hp22 Hinb22
  iintro Hp27 Hp28 Hp22 %st77 %hsr77
  rcases gc_sameRuntime_frame hsr77 hst76 with ⟨fr77, hst77, hfn77, hloc77⟩; have hlocs77 : MainLocals fr77.locals _ := hloc77 ▸ hlocs76
  have hfn77_m : fr77.func = mainMfn := hfn77.trans (hfn76.trans hfn75)
  ihave #Hlp27_77 := gc_localPlace_of_allocInfo fr77 27 id27 ba27 gcRefShrStructU64Ty gcSz8 gcAl8 (hfn77_m ▸ mainMfn_l27) (hlocs77.get (by simp)) $$ Hinfo27
  ihave Huns77 := (gcMain_step_unsize_vtable (TermPost := TermPost) (post := post) (gid := 1) ⟨mkName 0⟩ constValVt vtPtr0 mainMfn_l26
    (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl (by exact gcMain_res_refDyn26) containersFullMainTbl_vt1
    hvt0_get hvt0_inb hvt0_from constValVt_tr constValVt_sz constValVt_al
    fr77 hst77 hfn77_m id26 id27 id22 ba26 ba27 ba22 (hlocs77.get (by simp)) hb22 ha22 hi22 5) $$
    Hinfo26 Hlp27_77 Hun26
  iapply Huns77 $$ Hp27 Hp22 Hinb22
  iintro Hp26 Hp27 Hp22 %st78 %hsr78
  rcases gc_sameRuntime_frame hsr78 hst77 with ⟨fr78, hst78, hfn78, hloc78⟩; have hlocs78 : MainLocals fr78.locals _ := hloc78 ▸ hlocs77
  iapply (gc_step_sd_live 27 gcRefShrStructU64Ty gcSz8 gcAl8 fr78 hst78 (hfn78.trans hfn77_m) hlocs78 rfl
    mainMfn_l27 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) id27 ba27 (.Ptr (stackPlace id22 ba22).ptr) (by simp))
  isplitl [Htok27]; { iexact Htok27 }; isplitl [Hp27]; { iexact Hp27 }; iintro %fr79 %st79 %⟨hfn79, hlocs79, hst79⟩
  have hrem27 : gcRemoveLocal ⟨mkName 27⟩ ((⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 27⟩, ⟨ba27, some (id27, ())⟩) ::
      (⟨mkName 26⟩, ⟨ba26, some (id26, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 26⟩, ⟨ba26, some (id26, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot27]
  rw [hrem27] at hlocs79
  -- [79..80] Call _25 := eval_dyn(Move _26) (`== 5`); SD 26 (`uninit`)
  let wide22 := ({ addr := ba22, provenance := some (id22, ()) } : MrThinPtr).widen (some (.VTablePointer vtPtr0))
  let D22 : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id22 ba22) (.own 1) (.Tuple [.Int (Int.ofNat (5 : UInt64).toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 (stackPlace id22 ba22) gcSz8)
  ihave #Hlp26_79 := gc_localPlace_of_allocInfo fr79 26 id26 ba26 gcRefShrDynEvalTy gcSz16 gcAl8 (hfn79 ▸ mainMfn_l26) (hlocs79.get (by simp)) $$ Hinfo26
  ihave Hcall79 := (gcMain_step_call1_move_ptr_retU64 (TermPost := TermPost) (post := post) evalDynName evalDynMfn gcRefShrDynEvalTy gcSz16
    (.Ptr wide22) D22
    gcMain_evalDynMfn_get gcMain_evalDynMfn_cc gcMain_evalDynMfn_ret gcMain_evalDynMfn_args gcMain_evalDynMfn_l1
    gcMain_abi_refDyn gcRefShrDynEval_wf
    (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid env0 (stackPlace id22 ba22) (.own 1) (.Tuple [.Int (Int.ofNat (5 : UInt64).toNat)]) vtPtr0 constValVt hvt0_from constValVt_sz)
    (vtShimSpec pc0 (.own 1) (stackPlace id22 ba22) vtPtr0 constValVt 5 5)
    (evalDyn_lfn_spec pc0 hprog TermPost constValVtShimName constValVtShimMfn fp_c
      gcMain_constValVtShimMfn_get hwf_c hvsz_c gcMain_constValVtShimMfn_cc gcMain_constValVtShimMfn_ret
      gcMain_constValVtShimMfn_args gcMain_constValVtShimMfn_l1 hfp_c_get hfp_c_inb (Int.ne_of_gt hfp_c_pos) hfp_c_from
      (.own 1) (stackPlace id22 ba22) vtPtr0 constValVt 5 5 constValVt_m3
      (constValVtShim_lfn_spec pc0 hprog TermPost hfn_dom (.own 1) (stackPlace id22 ba22) vtPtr0 constValVt 5))
    (by gc_kernel_cbv) (by exact gcMain_evalDyn79_res) hfn_dom mainMfn_l25
    fr79 hst79 id25 id26 ba25 ba26 (hlocs79.get (by simp))) $$ Hlp26_79 Hun25 Hp26
  iapply Hcall79 $$ [Hp22] []
  · dsimp only [D22]; iframe Hp22 Hinb22
  · iintro ⟨Hp22, #Hinb22'⟩; iunfold vtShimSpec
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hb22, ha22, hi22, hvt0_inb, hvt0_from, constValVt_tr, constValVt_sz, constValVt_al⟩ }
    iframe Hp22 Hinb22'
  iintro %rv25 Hpost25 Hp25 Hun26 %st80 %hsr80
  iunfold vtShimSpec at Hpost25; icases Hpost25 with ⟨%hrv25, Hp22, _⟩; subst hrv25
  ihave Hp22 := gcMain_cast_pts_val (.Tuple [.Int 5]) $$ Hp22 []; { ipureintro; rfl }
  ihave Hp25 := gcMain_cast_pts_val (.Int 5) $$ Hp25 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr80 hst79 with ⟨fr80, hst80, hfn80, hloc80⟩; have hlocs80 : MainLocals fr80.locals _ := hloc80 ▸ hlocs79
  iapply (gc_step_sd_uninit 26 gcRefShrDynEvalTy gcSz16 gcAl8 fr80 hst80 (hfn80.trans hfn79) hlocs80 rfl
    mainMfn_l26 gcRefShrDynEval_layout (hprog ▸ gcRefShrDynEval_wf) id26 ba26 (by simp))
  isplitl [Htok26]; { iexact Htok26 }; isplitl [Hun26]; { iexact Hun26 }; iintro %fr81 %st81 %⟨hfn81, hlocs81, hst81⟩
  have hrem26 : gcRemoveLocal ⟨mkName 26⟩ ((⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 26⟩, ⟨ba26, some (id26, ())⟩) ::
      (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot26]
  rw [hrem26] at hlocs81
  unfold mainSbTail at st81 ⊢
  ihave Hk := Hk $$ %id22 %id23 %id24 %id25 %id28 %ba22 %ba23 %ba24 %ba25 %ba28 %fr81 %st81 []
  · ipureintro; exact ⟨hb23, ha23, hi23, hfn81, hlocs81, hst81⟩
  ihave Hk := Hk $$ Htok22 Hp22 Htok23; ihave Hk := Hk $$ Hp23 Hinfo23 Htok24
  ihave Hk := Hk $$ Hun24 Hinfo24 Htok25; ihave Hk := Hk $$ Hp25 Hinfo25 Htok28
  iapply Hk $$ Hp28

private theorem main_phase5b_doubleDynAdd
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_full : ∀ fnName func, env0.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, GcFnPtrFullValid env0 fnName func fnPtr)
    (hvt_dom : ∀ vtName vt, env0.prog.vtables.get vtName = some vt →
      ∃ vtPtr : MrThinPtr, VTablePtrDomValid env0 vtName vtPtr)
    {post : LAstPost X86_64 GF}
    {live66 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot25 : gcHasLocal ⟨mkName 25⟩ live66 = false) (hnot28 : gcHasLocal ⟨mkName 28⟩ live66 = false)
    (hnot29 : gcHasLocal ⟨mkName 29⟩ live66 = false) (hnot30 : gcHasLocal ⟨mkName 30⟩ live66 = false)
    (hnot31 : gcHasLocal ⟨mkName 31⟩ live66 = false) (hnot32 : gcHasLocal ⟨mkName 32⟩ live66 = false)
    (id22 id23 id24 id25 id28 id33 : AllocId) (ba22 ba23 ba24 ba25 ba28 ba33 : Address)
    (hb23 : 0 < ba23) (ha23 : gcAl8.isAligned ba23 = true) (hi23 : SpecInt.inBounds (ba23 + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (hmem33 : (⟨mkName 33⟩, ⟨ba33, some (id33, ())⟩) ∈ live66)
    (hb33 : 0 < ba33) (ha33 : gcAl8.isAligned ba33 = true) (hi33 : SpecInt.inBounds (ba33 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    {st81 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 81)}
    (fr81 : StackFrame (BasicMem X86_64))
    (hst81 : st81.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr81], state := .Enabled, unwind_payloads := ci.up })
    (hfn81 : fr81.func = mainMfn)
    (hlocs81 : MainLocals fr81.locals
      ((⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
       (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) ::
       (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66)) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id33 .Stack ba33 gcSz16 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗
    stackSlotTok X86_64 id22 .Stack ba22 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id22 ba22) (.own 1) (.Tuple [.Int 5]) gcStructU64Ty -∗
    stackSlotTok X86_64 id23 .Stack ba23 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id23 ba23) (.own 1) (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)]) gcStructU64Ty -∗ alloc_info (T := X86_64) id23 .Stack ba23 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id24 .Stack ba24 gcSz8 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id24 ba24) (.own 1) gcU64Ty -∗ alloc_info (T := X86_64) id24 .Stack ba24 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id25 .Stack ba25 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id25 ba25) (.own 1) (.Int 5) gcU64Ty -∗ alloc_info (T := X86_64) id25 .Stack ba25 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id28 .Stack ba28 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id28 ba28) (.own 1) (.Ptr (stackPlace id22 ba22).ptr) gcRefShrStructU64Ty -∗
    ((∀ (id22' id23' id24' : AllocId) (ba22' ba23' ba24' : Address)
        (fr98 : StackFrame (BasicMem X86_64))
        (st98 : AstState X86_64 ctx ci (mainSb.body.statements.drop 98)),
      ⌜fr98.func = mainMfn ∧
        MainLocals fr98.locals
          ((⟨mkName 24⟩, ⟨ba24', some (id24', ())⟩) :: (⟨mkName 23⟩, ⟨ba23', some (id23', ())⟩) ::
           (⟨mkName 22⟩, ⟨ba22', some (id22', ())⟩) :: live66) ∧
        st98.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr98], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗
      stackSlotTok X86_64 id22' .Stack ba22' gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id22' ba22') (.own 1) (.Tuple [.Int 5]) gcStructU64Ty -∗
      stackSlotTok X86_64 id23' .Stack ba23' gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id23' ba23') (.own 1) (.Tuple [.Int 6]) gcStructU64Ty -∗
      stackSlotTok X86_64 id24' .Stack ba24' gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id24' ba24') (.own 1) (.Int 17) gcU64Ty -∗ alloc_info (T := X86_64) id24' .Stack ba24' gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 98) post st98) -∗
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 81) post st81) := by
  intro pc0 ctx
  iintro #Hinfo33 Hun33 Htok22 Hp22 Htok23 Hp23 #Hinfo23 Htok24 Hun24 #Hinfo24 Htok25 Hp25 #Hinfo25 Htok28 Hp28 Hk
  have hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr :=
    fun nm fn h => let ⟨p, hf⟩ := hfn_full nm fn h; ⟨p, hf.1⟩
  obtain ⟨vtPtr2, hvt2_get, _, hvt2_inb, hvt2_from_all⟩ := hvt_dom ⟨mkName 2⟩ doubleValVt (hprog ▸ doubleValVt_get)
  have hvt2_from : (env0.vtableFromPtr vtPtr2).run = .ret (.ok doubleValVt) := hvt2_from_all doubleValVt (hprog ▸ doubleValVt_get)
  obtain ⟨fp_d, ⟨hfp_d_get, _⟩, hfp_d_pos, hfp_d_inb, hfp_d_from⟩ :=
    hfn_full doubleValVtShimRealName doubleValVtShimRealMfn (hprog ▸ gcMain_doubleValVtShimRealMfn_get)
  have ⟨hwf_d, hvsz_d⟩ := function_wf_of_initOk containersMonoProg_initOk gcMain_doubleValVtShimRealMfn_get
  ihave #Hinb33 := gcMain_inbounds_stack id33 ba33 gcSz16 gcAl8 $$ Hinfo33
  ihave #Hinb23 := gcMain_inbounds_stack id23 ba23 gcSz8 gcAl8 $$ Hinfo23
  iapply (gcMain_cast_phase_stmts mainPhase5b_eq); iintro %st81' %hst81'
  have hst81_p : st81'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr81], state := .Enabled, unwind_payloads := ci.up } := hst81'.trans hst81
  -- [81..88] SL 29, 30, 31, 32; _32 := &_23; _31 := &(*_32); _30 := Unsize(VTable gid=2)(Move _31); SD 31
  iapply (gc_step_sl 29 gcU64Ty gcSz8 gcAl8 fr81 hst81_p hfn81 hlocs81 rfl mainMfn_l29 gc_u64_layout (gc_u64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot29]))
  iintro %id29 %ba29 %fr82 %st82 %⟨_, _, _, hfn82, hlocs82, hst82⟩ Htok29 Hun29 #Hinfo29
  iapply (gc_step_sl 30 gcRefShrDynEvalTy gcSz16 gcAl8 fr82 hst82 hfn82 hlocs82 rfl mainMfn_l30 gcRefShrDynEval_layout (hprog ▸ gcRefShrDynEval_wf) (by simp [gcHasLocal, gcLocalEq_mkName, hnot30]))
  iintro %id30 %ba30 %fr83 %st83 %⟨_, _, _, hfn83, hlocs83, hst83⟩ Htok30 Hun30 #Hinfo30
  iapply (gc_step_sl 31 gcRefShrStructU64Ty gcSz8 gcAl8 fr83 hst83 hfn83 hlocs83 rfl mainMfn_l31 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot31]))
  iintro %id31 %ba31 %fr84 %st84 %⟨_, _, _, hfn84, hlocs84, hst84⟩ Htok31 Hun31 #Hinfo31
  iapply (gc_step_sl 32 gcRefShrStructU64Ty gcSz8 gcAl8 fr84 hst84 hfn84 hlocs84 rfl mainMfn_l32 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot32]))
  iintro %id32 %ba32 %fr85 %st85 %⟨_, _, _, hfn85, hlocs85, hst85⟩ Htok32 Hun32 #Hinfo32
  ihave #Hlp23_85 := gc_localPlace_of_allocInfo fr85 23 id23 ba23 gcStructU64Ty gcSz8 gcAl8 (hfn85 ▸ mainMfn_l23) (hlocs85.get (by simp)) $$ Hinfo23
  ihave Href85 := (gcMain_step_ref_local_sized (TermPost := TermPost) (post := post) gcStructU64Ty gcRefShrStructU64Ty gcStructU64Pointee gcSz8
    rfl rfl rfl (by decide) gc_structU64_layout (gc_refShrStructU64_wf _) (by exact gcMain_res_shrRef_doubleVal) mainMfn_l32
    fr85 hst85 hfn85 id32 id23 ba32 ba23 (hlocs85.get (by simp)) hb23 ha23 hi23 (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)])) $$ Hinfo32 Hlp23_85 Hun32
  iapply Href85 $$ Hp23 Hinb23
  iintro Hp32 Hp23 %st86 %hsr86
  rcases gc_sameRuntime_frame hsr86 hst85 with ⟨fr86, hst86, hfn86, hloc86⟩; have hlocs86 : MainLocals fr86.locals _ := hloc86 ▸ hlocs85
  ihave #Hlp32_86 := gc_localPlace_of_allocInfo fr86 32 id32 ba32 gcRefShrStructU64Ty gcSz8 gcAl8 ((hfn86.trans hfn85) ▸ mainMfn_l32) (hlocs86.get (by simp)) $$ Hinfo32
  ihave Hreb86 := (gcMain_step_reborrow_ref_sized (TermPost := TermPost) (post := post) gcStructU64Ty gcRefShrStructU64Ty gcStructU64Pointee gcSz8
    rfl rfl rfl (by decide) gc_structU64_layout (gc_refShrStructU64_wf _) (by exact gcMain_res_doubleVal_allowPo) (by exact gcMain_res_shrRef_doubleVal) mainMfn_l31
    fr86 hst86 (hfn86.trans hfn85) id31 id32 ba31 ba32 (hlocs86.get (by simp)) (stackPlace id23 ba23) (.own 1) (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)])
    rfl rfl hb23 ha23 hi23) $$ Hinfo31 Hlp32_86 Hun31
  iapply Hreb86 $$ Hp32 Hp23 Hinb23
  iintro Hp31 Hp32 Hp23 %st87 %hsr87
  rcases gc_sameRuntime_frame hsr87 hst86 with ⟨fr87, hst87, hfn87, hloc87⟩; have hlocs87 : MainLocals fr87.locals _ := hloc87 ▸ hlocs86
  have hfn87_m : fr87.func = mainMfn := hfn87.trans (hfn86.trans hfn85)
  ihave #Hlp31_87 := gc_localPlace_of_allocInfo fr87 31 id31 ba31 gcRefShrStructU64Ty gcSz8 gcAl8 (hfn87_m ▸ mainMfn_l31) (hlocs87.get (by simp)) $$ Hinfo31
  ihave Huns87 := (gcMain_step_unsize_vtable (TermPost := TermPost) (post := post) (gid := 2) ⟨mkName 2⟩ doubleValVt vtPtr2 mainMfn_l30
    (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl (by exact gcMain_res_refDyn30) containersFullMainTbl_vt2
    hvt2_get hvt2_inb hvt2_from doubleValVt_tr doubleValVt_sz doubleValVt_al
    fr87 hst87 hfn87_m id30 id31 id23 ba30 ba31 ba23 (hlocs87.get (by simp)) hb23 ha23 hi23 6) $$
    Hinfo30 Hlp31_87 Hun30
  iapply Huns87 $$ Hp31 Hp23 Hinb23
  iintro Hp30 Hp31 Hp23 %st88 %hsr88
  rcases gc_sameRuntime_frame hsr88 hst87 with ⟨fr88, hst88, hfn88, hloc88⟩; have hlocs88 : MainLocals fr88.locals _ := hloc88 ▸ hlocs87
  iapply (gc_step_sd_live 31 gcRefShrStructU64Ty gcSz8 gcAl8 fr88 hst88 (hfn88.trans hfn87_m) hlocs88 rfl
    mainMfn_l31 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) id31 ba31 (.Ptr (stackPlace id23 ba23).ptr) (by simp))
  isplitl [Htok31]; { iexact Htok31 }; isplitl [Hp31]; { iexact Hp31 }; iintro %fr89 %st89 %⟨hfn89, hlocs89, hst89⟩
  have hrem31 : gcRemoveLocal ⟨mkName 31⟩ ((⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 31⟩, ⟨ba31, some (id31, ())⟩) ::
      (⟨mkName 30⟩, ⟨ba30, some (id30, ())⟩) :: (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) ::
      (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 30⟩, ⟨ba30, some (id30, ())⟩) :: (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩) ::
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot31]
  rw [hrem31] at hlocs89
  -- [89..90] Call _29 := eval_dyn(Move _30) (`== 12`); SD 30 (`uninit`)
  let wide23 := ({ addr := ba23, provenance := some (id23, ()) } : MrThinPtr).widen (some (.VTablePointer vtPtr2))
  let D23 : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id23 ba23) (.own 1) (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 (stackPlace id23 ba23) gcSz8)
  ihave #Hlp30_89 := gc_localPlace_of_allocInfo fr89 30 id30 ba30 gcRefShrDynEvalTy gcSz16 gcAl8 (hfn89 ▸ mainMfn_l30) (hlocs89.get (by simp)) $$ Hinfo30
  ihave Hcall89 := (gcMain_step_call1_move_ptr_retU64 (TermPost := TermPost) (post := post) evalDynName evalDynMfn gcRefShrDynEvalTy gcSz16
    (.Ptr wide23) D23
    gcMain_evalDynMfn_get gcMain_evalDynMfn_cc gcMain_evalDynMfn_ret gcMain_evalDynMfn_args gcMain_evalDynMfn_l1
    gcMain_abi_refDyn gcRefShrDynEval_wf
    (gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid env0 (stackPlace id23 ba23) (.own 1) (.Tuple [.Int (Int.ofNat (6 : UInt64).toNat)]) vtPtr2 doubleValVt hvt2_from doubleValVt_sz)
    (vtShimSpec pc0 (.own 1) (stackPlace id23 ba23) vtPtr2 doubleValVt 6 12)
    (evalDyn_lfn_spec pc0 hprog TermPost doubleValVtShimRealName doubleValVtShimRealMfn fp_d
      gcMain_doubleValVtShimRealMfn_get hwf_d hvsz_d gcMain_doubleValVtShimRealMfn_cc gcMain_doubleValVtShimRealMfn_ret
      gcMain_doubleValVtShimRealMfn_args gcMain_doubleValVtShimRealMfn_l1 hfp_d_get hfp_d_inb (Int.ne_of_gt hfp_d_pos) hfp_d_from
      (.own 1) (stackPlace id23 ba23) vtPtr2 doubleValVt 6 12 doubleValVt_m3
      (doubleValVtShim_lfn_spec pc0 hprog TermPost hfn_dom (.own 1) (stackPlace id23 ba23) vtPtr2 doubleValVt 6 (by decide)))
    (by gc_kernel_cbv) (by exact gcMain_evalDyn89_res) hfn_dom mainMfn_l29
    fr89 hst89 id29 id30 ba29 ba30 (hlocs89.get (by simp))) $$ Hlp30_89 Hun29 Hp30
  iapply Hcall89 $$ [Hp23] []
  · dsimp only [D23]; iframe Hp23 Hinb23
  · iintro ⟨Hp23, #Hinb23'⟩; iunfold vtShimSpec
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hb23, ha23, hi23, hvt2_inb, hvt2_from, doubleValVt_tr, doubleValVt_sz, doubleValVt_al⟩ }
    iframe Hp23 Hinb23'
  iintro %rv29 Hpost29 Hp29 Hun30 %st90 %hsr90
  iunfold vtShimSpec at Hpost29; icases Hpost29 with ⟨%hrv29, Hp23, _⟩; subst hrv29
  ihave Hp23 := gcMain_cast_pts_val (.Tuple [.Int 6]) $$ Hp23 []; { ipureintro; rfl }
  ihave Hp29 := gcMain_cast_pts_val (.Int 12) $$ Hp29 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr90 hst89 with ⟨fr90, hst90, hfn90, hloc90⟩; have hlocs90 : MainLocals fr90.locals _ := hloc90 ▸ hlocs89
  iapply (gc_step_sd_uninit 30 gcRefShrDynEvalTy gcSz16 gcAl8 fr90 hst90 (hfn90.trans hfn89) hlocs90 rfl
    mainMfn_l30 gcRefShrDynEval_layout (hprog ▸ gcRefShrDynEval_wf) id30 ba30 (by simp))
  isplitl [Htok30]; { iexact Htok30 }; isplitl [Hun30]; { iexact Hun30 }; iintro %fr91 %st91 %⟨hfn91, hlocs91, hst91⟩
  have hrem30 : gcRemoveLocal ⟨mkName 30⟩ ((⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 30⟩, ⟨ba30, some (id30, ())⟩) ::
      (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩) ::
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot30]
  rw [hrem30] at hlocs91
  -- [91..93] Checked add `_24 := _25 + _29` (`5 + 12 == 17`) via `_33`
  ihave #Hlp24_91 := gc_localPlace_of_allocInfo fr91 24 id24 ba24 gcU64Ty gcSz8 gcAl8 (hfn91 ▸ mainMfn_l24) (hlocs91.get (by simp)) $$ Hinfo24
  ihave #Hlp33_91 := gc_localPlace_of_allocInfo fr91 33 id33 ba33 gcTupleU64BoolTy gcSz16 gcAl8 (hfn91 ▸ mainMfn_l33) (hlocs91.get (by simp [hmem33])) $$ Hinfo33
  ihave #Hlp25_91 := gc_localPlace_of_allocInfo fr91 25 id25 ba25 gcU64Ty gcSz8 gcAl8 (hfn91 ▸ mainMfn_l25) (hlocs91.get (by simp)) $$ Hinfo25
  ihave #Hlp29_91 := gc_localPlace_of_allocInfo fr91 29 id29 ba29 gcU64Ty gcSz8 gcAl8 (hfn91 ▸ mainMfn_l29) (hlocs91.get (by simp)) $$ Hinfo29
  ihave Hadd91 := (gcMain_step_checked_add_u64 (TermPost := TermPost) (post := post) hfn_dom
    (by exact gcMain_calleesResolve_of_sameGen rfl rfl rfl rfl gcMain_addOvU64_91) (by gc_kernel_cbv)
    5 12 5 12 17 (by decide) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl
    fr91 hst91 mainMfn_l33 id24 id33 id25 id29 ba24 ba33 ba25 ba29
    (hlocs91.get (by simp [hmem33])) hb33 ha33 hi33) $$ Hlp24_91 Hlp33_91 Hlp25_91
  ihave Hadd91 := Hadd91 $$ Hlp29_91 Hun24 Hun33
  iapply Hadd91 $$ Hinb33 Hp25 Hp29
  iintro Hp24 Hun33 Hp25 Hp29 %st94 %hsr94
  rcases gc_sameRuntime_frame hsr94 hst91 with ⟨fr94, hst94, hfn94, hloc94⟩; have hlocs94 : MainLocals fr94.locals _ := hloc94 ▸ hlocs91
  -- [94..97] StorageDead 29, 25, 32, 28 (`live`)
  iapply (gc_step_sd_live 29 gcU64Ty gcSz8 gcAl8 fr94 hst94 (hfn94.trans hfn91) hlocs94 rfl
    mainMfn_l29 gc_u64_layout (gc_u64_wf _) id29 ba29 (.Int 12) (by simp))
  isplitl [Htok29]; { iexact Htok29 }; isplitl [Hp29]; { iexact Hp29 }; iintro %fr95 %st95 %⟨hfn95, hlocs95, hst95⟩
  have hrem29 : gcRemoveLocal ⟨mkName 29⟩ ((⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 29⟩, ⟨ba29, some (id29, ())⟩) ::
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot29]
  rw [hrem29] at hlocs95
  iapply (gc_step_sd_live 25 gcU64Ty gcSz8 gcAl8 fr95 hst95 hfn95 hlocs95 rfl
    mainMfn_l25 gc_u64_layout (gc_u64_wf _) id25 ba25 (.Int 5) (by simp))
  isplitl [Htok25]; { iexact Htok25 }; isplitl [Hp25]; { iexact Hp25 }; iintro %fr96 %st96 %⟨hfn96, hlocs96, hst96⟩
  have hrem25 : gcRemoveLocal ⟨mkName 25⟩ ((⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) ::
      (⟨mkName 25⟩, ⟨ba25, some (id25, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot25]
  rw [hrem25] at hlocs96
  iapply (gc_step_sd_live 32 gcRefShrStructU64Ty gcSz8 gcAl8 fr96 hst96 hfn96 hlocs96 rfl
    mainMfn_l32 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) id32 ba32 (.Ptr (stackPlace id23 ba23).ptr) (by simp))
  isplitl [Htok32]; { iexact Htok32 }; isplitl [Hp32]; { iexact Hp32 }; iintro %fr97 %st97 %⟨hfn97, hlocs97, hst97⟩
  have hrem32 : gcRemoveLocal ⟨mkName 32⟩ ((⟨mkName 32⟩, ⟨ba32, some (id32, ())⟩) :: (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) :: (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) ::
      (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot32]
  rw [hrem32] at hlocs97
  iapply (gc_step_sd_live 28 gcRefShrStructU64Ty gcSz8 gcAl8 fr97 hst97 hfn97 hlocs97 rfl
    mainMfn_l28 gc_refShrStructU64_layout (gc_refShrStructU64_wf _) id28 ba28 (.Ptr (stackPlace id22 ba22).ptr) (by simp))
  isplitl [Htok28]; { iexact Htok28 }; isplitl [Hp28]; { iexact Hp28 }; iintro %fr98 %st98 %⟨hfn98, hlocs98, hst98⟩
  have hrem28 : gcRemoveLocal ⟨mkName 28⟩ ((⟨mkName 28⟩, ⟨ba28, some (id28, ())⟩) ::
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) =
      (⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) :: (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot28]
  rw [hrem28] at hlocs98
  unfold mainSbTail at st98 ⊢
  ihave Hk := Hk $$ %id22 %id23 %id24 %ba22 %ba23 %ba24 %fr98 %st98 []; { ipureintro; exact ⟨hfn98, hlocs98, hst98⟩ }
  ihave Hk := Hk $$ Hun33 Htok22 Hp22; ihave Hk := Hk $$ Htok23 Hp23 Htok24; iapply Hk $$ Hp24 Hinfo24

/-- Phase 5 (`statements[66..97]`): `c = ConstVal(5)`, `d = DoubleVal(6)`, trait-object unsizing
    `&c -> &dyn Eval` (`constValVt`) and `&d -> &dyn Eval` (`doubleValVt`), dynamic dispatch
    `eval_dyn(&c) == 5` and `eval_dyn(&d) == 12`, and checked addition `s_dyn = 5 + 12 == 17`. -/
private theorem main_phase5_dynEval
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_full : ∀ fnName func, env0.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, GcFnPtrFullValid env0 fnName func fnPtr)
    (hvt_dom : ∀ vtName vt, env0.prog.vtables.get vtName = some vt →
      ∃ vtPtr : MrThinPtr, VTablePtrDomValid env0 vtName vtPtr)
    {post : LAstPost X86_64 GF}
    {live66 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot22 : gcHasLocal ⟨mkName 22⟩ live66 = false) (hnot23 : gcHasLocal ⟨mkName 23⟩ live66 = false)
    (hnot24 : gcHasLocal ⟨mkName 24⟩ live66 = false) (hnot25 : gcHasLocal ⟨mkName 25⟩ live66 = false)
    (hnot26 : gcHasLocal ⟨mkName 26⟩ live66 = false) (hnot27 : gcHasLocal ⟨mkName 27⟩ live66 = false)
    (hnot28 : gcHasLocal ⟨mkName 28⟩ live66 = false) (hnot29 : gcHasLocal ⟨mkName 29⟩ live66 = false)
    (hnot30 : gcHasLocal ⟨mkName 30⟩ live66 = false) (hnot31 : gcHasLocal ⟨mkName 31⟩ live66 = false)
    (hnot32 : gcHasLocal ⟨mkName 32⟩ live66 = false)
    {st66 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 66)}
    (fr66 : StackFrame (BasicMem X86_64))
    (hst66 : st66.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr66], state := .Enabled, unwind_payloads := ci.up })
    (hfn66 : fr66.func = mainMfn)
    (hlocs66 : MainLocals fr66.locals live66)
    (id33 : AllocId) (ba33 : Address)
    (hmem33 : (⟨mkName 33⟩, ⟨ba33, some (id33, ())⟩) ∈ live66)
    (hb33 : 0 < ba33) (ha33 : gcAl8.isAligned ba33 = true)
    (hi33 : SpecInt.inBounds (ba33 + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id33 .Stack ba33 gcSz16 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗
    ((∀ (id22 id23 id24 : AllocId) (ba22 ba23 ba24 : Address)
        (fr98 : StackFrame (BasicMem X86_64))
        (st98 : AstState X86_64 ctx ci (mainSb.body.statements.drop 98)),
      ⌜fr98.func = mainMfn ∧
        MainLocals fr98.locals
          ((⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩) :: (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩) ::
           (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩) :: live66) ∧
        st98.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr98], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗
      stackSlotTok X86_64 id22 .Stack ba22 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id22 ba22) (.own 1) (.Tuple [.Int 5]) gcStructU64Ty -∗
      stackSlotTok X86_64 id23 .Stack ba23 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id23 ba23) (.own 1) (.Tuple [.Int 6]) gcStructU64Ty -∗
      stackSlotTok X86_64 id24 .Stack ba24 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id24 ba24) (.own 1) (.Int 17) gcU64Ty -∗ alloc_info (T := X86_64) id24 .Stack ba24 gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 98) post st98) -∗
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 66) post st66) := by
  intro pc0 ctx; iintro #Hinfo33 Hun33 Hk
  iapply (main_phase5a_constDyn hfn_full hvt_dom hnot22 hnot23 hnot24 hnot25 hnot26 hnot27 hnot28 fr66 hst66 hfn66 hlocs66)
  iintro %id22 %id23 %id24 %id25 %id28 %ba22 %ba23 %ba24 %ba25 %ba28 %fr81 %st81
    %⟨hb23, ha23, hi23, hfn81, hlocs81, hst81⟩
    Htok22 Hp22 Htok23 Hp23 #Hinfo23 Htok24 Hun24 #Hinfo24 Htok25 Hp25 #Hinfo25 Htok28 Hp28
  ihave H5b := (main_phase5b_doubleDynAdd (TermPost := TermPost) (post := post) hfn_full hvt_dom
    hnot25 hnot28 hnot29 hnot30 hnot31 hnot32
    id22 id23 id24 id25 id28 id33 ba22 ba23 ba24 ba25 ba28 ba33 hb23 ha23 hi23 hmem33 hb33 ha33 hi33
    fr81 hst81 hfn81 hlocs81) $$ Hinfo33 Hun33 Htok22
  ihave H5b := H5b $$ Hp22 Htok23 Hp23; ihave H5b := H5b $$ Hinfo23 Htok24 Hun24
  ihave H5b := H5b $$ Hinfo24 Htok25 Hp25; ihave H5b := H5b $$ Hinfo25 Htok28 Hp28
  iapply H5b $$ Hk

/-- Phase 6 (`statements[98..151]`): checked summation
    `total = 60 + 7 + 60 + 7 + 17 == 151`, `minirust_print(151)` (`stdout == "151\n"`),
    `_0 := ()`, LIFO `StorageDead` cleanup of all live locals, and `Return`. -/
private theorem main_phase6_totalPrintRet
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (ret_ptr : ThinPointer (BasicProvenance Unit))
    (id0 : AllocId) (ba0 : Address)
    (hret_eq : ret_ptr = ⟨ba0, some (id0, ())⟩)
    (hret_ty_eq : ci.callee_ret_ty = gcUnitTy)
    (id33 id40 id42 id44 id46 id49 id1 id2 id5 id7 id9 id14 id17 id19 id22 id23 id24 : AllocId)
    (ba33 ba40 ba42 ba44 ba46 ba49 ba1 ba2 ba5 ba7 ba9 ba14 ba17 ba19 ba22 ba23 ba24 : Address)
    (hb40 : 0 < ba40) (ha40 : gcAl8.isAligned ba40 = true) (hi40 : SpecInt.inBounds (ba40 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hb42 : 0 < ba42) (ha42 : gcAl8.isAligned ba42 = true) (hi42 : SpecInt.inBounds (ba42 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hb44 : 0 < ba44) (ha44 : gcAl8.isAligned ba44 = true) (hi44 : SpecInt.inBounds (ba44 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (hb46 : 0 < ba46) (ha46 : gcAl8.isAligned ba46 = true) (hi46 : SpecInt.inBounds (ba46 + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (wideSlPtr : MrPtr)
    {st98 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 98)}
    (fr98 : StackFrame (BasicMem X86_64))
    (hst98 : st98.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr98], state := .Enabled, unwind_payloads := ci.up })
    (hfn98 : fr98.func = mainMfn)
    (hlocs98 : MainLocals fr98.locals
      [(⟨mkName 24⟩, ⟨ba24, some (id24, ())⟩), (⟨mkName 23⟩, ⟨ba23, some (id23, ())⟩),
       (⟨mkName 22⟩, ⟨ba22, some (id22, ())⟩), (⟨mkName 19⟩, ⟨ba19, some (id19, ())⟩),
       (⟨mkName 17⟩, ⟨ba17, some (id17, ())⟩), (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩),
       (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩), (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩),
       (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩),
       (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩), (⟨mkName 49⟩, ⟨ba49, some (id49, ())⟩),
       (⟨mkName 46⟩, ⟨ba46, some (id46, ())⟩), (⟨mkName 44⟩, ⟨ba44, some (id44, ())⟩),
       (⟨mkName 42⟩, ⟨ba42, some (id42, ())⟩), (⟨mkName 40⟩, ⟨ba40, some (id40, ())⟩),
       (⟨mkName 33⟩, ⟨ba33, some (id33, ())⟩), (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)]) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id0 .Stack ba0 gcSz0 gcAl1 -∗
    stackSlotTok X86_64 id0 .Stack ba0 gcSz0 gcAl1 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ba0) (.own 1) gcUnitTy -∗
    stackSlotTok X86_64 id33 .Stack ba33 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗
    stackSlotTok X86_64 id40 .Stack ba40 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id40 ba40) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id40 .Stack ba40 gcSz16 gcAl8 -∗
    stackSlotTok X86_64 id42 .Stack ba42 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id42 ba42) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id42 .Stack ba42 gcSz16 gcAl8 -∗
    stackSlotTok X86_64 id44 .Stack ba44 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id44 ba44) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id44 .Stack ba44 gcSz16 gcAl8 -∗
    stackSlotTok X86_64 id46 .Stack ba46 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id46 ba46) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id46 .Stack ba46 gcSz16 gcAl8 -∗
    stackSlotTok X86_64 id49 .Stack ba49 gcSz1 gcAl1 -∗ live_place_pts X86_64 pc0.env (stackPlace id49 ba49) (.own 1) (.Bool false) .Bool -∗
    stackSlotTok X86_64 id1 .Stack ba1 gcSz24 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty -∗
    stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int 60) gcU64Ty -∗ alloc_info (T := X86_64) id2 .Stack ba2 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id5 .Stack ba5 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (nonZeroU64Val 7) gcNonZeroU64Ty -∗
    stackSlotTok X86_64 id7 .Stack ba7 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id7 ba7) (.own 1) (nonZeroU64Val 9) gcNonZeroU64Ty -∗
    stackSlotTok X86_64 id9 .Stack ba9 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id9 ba9) (.own 1) (.Int 7) gcU64Ty -∗ alloc_info (T := X86_64) id9 .Stack ba9 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id14 .Stack ba14 gcSz16 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id14 ba14) (.own 1) (.Ptr wideSlPtr) gcRefShrSliceU64Ty -∗
    stackSlotTok X86_64 id17 .Stack ba17 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id17 ba17) (.own 1) (.Int 60) gcU64Ty -∗ alloc_info (T := X86_64) id17 .Stack ba17 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id19 .Stack ba19 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id19 ba19) (.own 1) (.Int 7) gcU64Ty -∗ alloc_info (T := X86_64) id19 .Stack ba19 gcSz8 gcAl8 -∗
    stackSlotTok X86_64 id22 .Stack ba22 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id22 ba22) (.own 1) (.Tuple [.Int 5]) gcStructU64Ty -∗
    stackSlotTok X86_64 id23 .Stack ba23 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id23 ba23) (.own 1) (.Tuple [.Int 6]) gcStructU64Ty -∗
    stackSlotTok X86_64 id24 .Stack ba24 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id24 ba24) (.own 1) (.Int 17) gcU64Ty -∗ alloc_info (T := X86_64) id24 .Stack ba24 gcSz8 gcAl8 -∗
    output_is env0.stdout "" -∗
    output_is env0.stderr "" -∗
    AstRetToken ctx ci TermPost ((mainSpec env0).Post ci.γt) -∗
    LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 98) LAstPost.empty st98 := by
  intro pc0 ctx
  iintro #Hinfo0 Htok0 Hun0 Htok33 Hun33 Htok40 Hun40 #Hinfo40 Htok42 Hun42 #Hinfo42 Htok44 Hun44 #Hinfo44 Htok46 Hun46 #Hinfo46
    Htok49 Hp49 Htok1 Hp1 Htok2 Hp2 #Hinfo2 Htok5 Hp5 Htok7 Hp7 Htok9 Hp9 #Hinfo9 Htok14 Hp14 Htok17 Hp17 #Hinfo17
    Htok19 Hp19 #Hinfo19 Htok22 Hp22 Htok23 Hp23 Htok24 Hp24 #Hinfo24 Hout Herr Htok
  ihave #Hinb40 := gcMain_inbounds_stack id40 ba40 gcSz16 gcAl8 $$ Hinfo40
  ihave #Hinb42 := gcMain_inbounds_stack id42 ba42 gcSz16 gcAl8 $$ Hinfo42
  ihave #Hinb44 := gcMain_inbounds_stack id44 ba44 gcSz16 gcAl8 $$ Hinfo44
  ihave #Hinb46 := gcMain_inbounds_stack id46 ba46 gcSz16 gcAl8 $$ Hinfo46
  iapply (gcMain_cast_phase_stmts mainPhase6_eq); iintro %st98' %hst98'
  have hst98_p : st98'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr98], state := .Enabled, unwind_payloads := ci.up } := hst98'.trans hst98
  -- [98..102] StorageLive 34, 35, 36, 37, 38
  iapply (gc_step_sl 34 gcU64Ty gcSz8 gcAl8 fr98 hst98_p hfn98 hlocs98 rfl mainMfn_l34 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id34 %ba34 %fr99 %st99 %⟨_, _, _, hfn99, hlocs99, hst99⟩ Htok34 Hun34 #Hinfo34
  iapply (gc_step_sl 35 gcU64Ty gcSz8 gcAl8 fr99 hst99 hfn99 hlocs99 rfl mainMfn_l35 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id35 %ba35 %fr100 %st100 %⟨_, _, _, hfn100, hlocs100, hst100⟩ Htok35 Hun35 #Hinfo35
  iapply (gc_step_sl 36 gcU64Ty gcSz8 gcAl8 fr100 hst100 hfn100 hlocs100 rfl mainMfn_l36 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id36 %ba36 %fr101 %st101 %⟨_, _, _, hfn101, hlocs101, hst101⟩ Htok36 Hun36 #Hinfo36
  iapply (gc_step_sl 37 gcU64Ty gcSz8 gcAl8 fr101 hst101 hfn101 hlocs101 rfl mainMfn_l37 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id37 %ba37 %fr102 %st102 %⟨_, _, _, hfn102, hlocs102, hst102⟩ Htok37 Hun37 #Hinfo37
  iapply (gc_step_sl 38 gcU64Ty gcSz8 gcAl8 fr102 hst102 hfn102 hlocs102 rfl mainMfn_l38 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id38 %ba38 %fr103 %st103 %⟨_, _, _, hfn103, hlocs103, hst103⟩ Htok38 Hun38 #Hinfo38
  -- [103..110] _38 := Copy(_2); SL 39; _39 := Copy(_9); _37 := _38 + _39 (`60 + 7 == 67`) via `_40`; SD 39, 38
  ihave #Hlp2_103 := gc_localPlace_of_allocInfo fr103 2 id2 ba2 gcU64Ty gcSz8 gcAl8 (hfn103 ▸ mainMfn_l2) (hlocs103.get (by simp)) $$ Hinfo2
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l38 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr103 hst103 hfn103 id38 id2 ba38 ba2 (hlocs103.get (by simp)) (.Int 60) (gc_u64_val_valid env0 60)) $$ Hinfo38 Hlp2_103 Hun38 Hp2
  iintro Hp38 Hp2 %st104 %hsr104
  rcases gc_sameRuntime_frame hsr104 hst103 with ⟨fr104, hst104, hfn104, hloc104⟩
  have hlocs104 : MainLocals fr104.locals _ := hloc104 ▸ hlocs103
  iapply (gc_step_sl 39 gcU64Ty gcSz8 gcAl8 fr104 hst104 (hfn104.trans hfn103) hlocs104 rfl mainMfn_l39 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id39 %ba39 %fr105 %st105 %⟨_, _, _, hfn105, hlocs105, hst105⟩ Htok39 Hun39 #Hinfo39
  ihave #Hlp9_105 := gc_localPlace_of_allocInfo fr105 9 id9 ba9 gcU64Ty gcSz8 gcAl8 (hfn105 ▸ mainMfn_l9) (hlocs105.get (by simp)) $$ Hinfo9
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l39 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr105 hst105 hfn105 id39 id9 ba39 ba9 (hlocs105.get (by simp)) (.Int 7) (gc_u64_val_valid env0 7)) $$ Hinfo39 Hlp9_105 Hun39 Hp9
  iintro Hp39 Hp9 %st106 %hsr106
  rcases gc_sameRuntime_frame hsr106 hst105 with ⟨fr106, hst106, hfn106, hloc106⟩
  have hlocs106 : MainLocals fr106.locals _ := hloc106 ▸ hlocs105
  have hfn106_m : fr106.func = mainMfn := hfn106.trans hfn105
  ihave #Hlp37_106 := gc_localPlace_of_allocInfo fr106 37 id37 ba37 gcU64Ty gcSz8 gcAl8 (hfn106_m ▸ mainMfn_l37) (hlocs106.get (by simp)) $$ Hinfo37
  ihave #Hlp40_106 := gc_localPlace_of_allocInfo fr106 40 id40 ba40 gcTupleU64BoolTy gcSz16 gcAl8 (hfn106_m ▸ mainMfn_l40) (hlocs106.get (by simp)) $$ Hinfo40
  ihave #Hlp38_106 := gc_localPlace_of_allocInfo fr106 38 id38 ba38 gcU64Ty gcSz8 gcAl8 (hfn106_m ▸ mainMfn_l38) (hlocs106.get (by simp)) $$ Hinfo38
  ihave #Hlp39_106 := gc_localPlace_of_allocInfo fr106 39 id39 ba39 gcU64Ty gcSz8 gcAl8 (hfn106_m ▸ mainMfn_l39) (hlocs106.get (by simp)) $$ Hinfo39
  ihave Hadd106 := (gcMain_step_checked_add_u64 (TermPost := TermPost) (post := LAstPost.empty) hfn_dom
    (by exact gcMain_calleesResolve_of_sameGen rfl rfl rfl rfl gcMain_addOvU64_91) (by gc_kernel_cbv)
    60 7 60 7 67 (by decide) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl
    fr106 hst106 mainMfn_l40 id37 id40 id38 id39 ba37 ba40 ba38 ba39
    (hlocs106.get (by simp)) hb40 ha40 hi40) $$ Hlp37_106 Hlp40_106 Hlp38_106
  ihave Hadd106 := Hadd106 $$ Hlp39_106 Hun37 Hun40
  iapply Hadd106 $$ Hinb40 Hp38 Hp39
  iintro Hp37 Hun40 Hp38 Hp39 %st109 %hsr109
  rcases gc_sameRuntime_frame hsr109 hst106 with ⟨fr109, hst109, hfn109, hloc109⟩
  have hlocs109 : MainLocals fr109.locals _ := hloc109 ▸ hlocs106
  iapply (gc_step_sd_live 39 gcU64Ty gcSz8 gcAl8 fr109 hst109 (hfn109.trans hfn106_m) hlocs109 rfl
    mainMfn_l39 gc_u64_layout (gc_u64_wf _) id39 ba39 (.Int 7) (by simp))
  isplitl [Htok39]; { iexact Htok39 }; isplitl [Hp39]; { iexact Hp39 }; iintro %fr110 %st110 %⟨hfn110, hlocs110, hst110⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs110
  iapply (gc_step_sd_live 38 gcU64Ty gcSz8 gcAl8 fr110 hst110 hfn110 hlocs110 rfl
    mainMfn_l38 gc_u64_layout (gc_u64_wf _) id38 ba38 (.Int 60) (by simp))
  isplitl [Htok38]; { iexact Htok38 }; isplitl [Hp38]; { iexact Hp38 }; iintro %fr111 %st111 %⟨hfn111, hlocs111, hst111⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs111
  -- [111..117] SL 41; _41 := Copy(_17); _36 := _37 + _41 (`67 + 60 == 127`) via `_42`; SD 41, 37
  iapply (gc_step_sl 41 gcU64Ty gcSz8 gcAl8 fr111 hst111 hfn111 hlocs111 rfl mainMfn_l41 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id41 %ba41 %fr112 %st112 %⟨_, _, _, hfn112, hlocs112, hst112⟩ Htok41 Hun41 #Hinfo41
  ihave #Hlp17_112 := gc_localPlace_of_allocInfo fr112 17 id17 ba17 gcU64Ty gcSz8 gcAl8 (hfn112 ▸ mainMfn_l17) (hlocs112.get (by simp)) $$ Hinfo17
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l41 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr112 hst112 hfn112 id41 id17 ba41 ba17 (hlocs112.get (by simp)) (.Int 60) (gc_u64_val_valid env0 60)) $$ Hinfo41 Hlp17_112 Hun41 Hp17
  iintro Hp41 Hp17 %st113 %hsr113
  rcases gc_sameRuntime_frame hsr113 hst112 with ⟨fr113, hst113, hfn113, hloc113⟩
  have hlocs113 : MainLocals fr113.locals _ := hloc113 ▸ hlocs112
  have hfn113_m : fr113.func = mainMfn := hfn113.trans hfn112
  ihave #Hlp36_113 := gc_localPlace_of_allocInfo fr113 36 id36 ba36 gcU64Ty gcSz8 gcAl8 (hfn113_m ▸ mainMfn_l36) (hlocs113.get (by simp)) $$ Hinfo36
  ihave #Hlp42_113 := gc_localPlace_of_allocInfo fr113 42 id42 ba42 gcTupleU64BoolTy gcSz16 gcAl8 (hfn113_m ▸ mainMfn_l42) (hlocs113.get (by simp)) $$ Hinfo42
  ihave #Hlp37_113 := gc_localPlace_of_allocInfo fr113 37 id37 ba37 gcU64Ty gcSz8 gcAl8 (hfn113_m ▸ mainMfn_l37) (hlocs113.get (by simp)) $$ Hinfo37
  ihave #Hlp41_113 := gc_localPlace_of_allocInfo fr113 41 id41 ba41 gcU64Ty gcSz8 gcAl8 (hfn113_m ▸ mainMfn_l41) (hlocs113.get (by simp)) $$ Hinfo41
  ihave Hadd113 := (gcMain_step_checked_add_u64 (TermPost := TermPost) (post := LAstPost.empty) hfn_dom
    (by exact gcMain_calleesResolve_of_sameGen rfl rfl rfl rfl gcMain_addOvU64_91) (by gc_kernel_cbv)
    67 60 67 60 127 (by decide) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl
    fr113 hst113 mainMfn_l42 id36 id42 id37 id41 ba36 ba42 ba37 ba41
    (hlocs113.get (by simp)) hb42 ha42 hi42) $$ Hlp36_113 Hlp42_113 Hlp37_113
  ihave Hadd113 := Hadd113 $$ Hlp41_113 Hun36 Hun42
  iapply Hadd113 $$ Hinb42 Hp37 Hp41
  iintro Hp36 Hun42 Hp37 Hp41 %st116 %hsr116
  rcases gc_sameRuntime_frame hsr116 hst113 with ⟨fr116, hst116, hfn116, hloc116⟩
  have hlocs116 : MainLocals fr116.locals _ := hloc116 ▸ hlocs113
  iapply (gc_step_sd_live 41 gcU64Ty gcSz8 gcAl8 fr116 hst116 (hfn116.trans hfn113_m) hlocs116 rfl
    mainMfn_l41 gc_u64_layout (gc_u64_wf _) id41 ba41 (.Int 60) (by simp))
  isplitl [Htok41]; { iexact Htok41 }; isplitl [Hp41]; { iexact Hp41 }; iintro %fr117 %st117 %⟨hfn117, hlocs117, hst117⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs117
  iapply (gc_step_sd_live 37 gcU64Ty gcSz8 gcAl8 fr117 hst117 hfn117 hlocs117 rfl
    mainMfn_l37 gc_u64_layout (gc_u64_wf _) id37 ba37 (.Int 67) (by simp))
  isplitl [Htok37]; { iexact Htok37 }; isplitl [Hp37]; { iexact Hp37 }; iintro %fr118 %st118 %⟨hfn118, hlocs118, hst118⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs118
  -- [118..124] SL 43; _43 := Copy(_19); _35 := _36 + _43 (`127 + 7 == 134`) via `_44`; SD 43, 36
  iapply (gc_step_sl 43 gcU64Ty gcSz8 gcAl8 fr118 hst118 hfn118 hlocs118 rfl mainMfn_l43 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id43 %ba43 %fr119 %st119 %⟨_, _, _, hfn119, hlocs119, hst119⟩ Htok43 Hun43 #Hinfo43
  ihave #Hlp19_119 := gc_localPlace_of_allocInfo fr119 19 id19 ba19 gcU64Ty gcSz8 gcAl8 (hfn119 ▸ mainMfn_l19) (hlocs119.get (by simp)) $$ Hinfo19
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l43 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr119 hst119 hfn119 id43 id19 ba43 ba19 (hlocs119.get (by simp)) (.Int 7) (gc_u64_val_valid env0 7)) $$ Hinfo43 Hlp19_119 Hun43 Hp19
  iintro Hp43 Hp19 %st120 %hsr120
  rcases gc_sameRuntime_frame hsr120 hst119 with ⟨fr120, hst120, hfn120, hloc120⟩
  have hlocs120 : MainLocals fr120.locals _ := hloc120 ▸ hlocs119
  have hfn120_m : fr120.func = mainMfn := hfn120.trans hfn119
  ihave #Hlp35_120 := gc_localPlace_of_allocInfo fr120 35 id35 ba35 gcU64Ty gcSz8 gcAl8 (hfn120_m ▸ mainMfn_l35) (hlocs120.get (by simp)) $$ Hinfo35
  ihave #Hlp44_120 := gc_localPlace_of_allocInfo fr120 44 id44 ba44 gcTupleU64BoolTy gcSz16 gcAl8 (hfn120_m ▸ mainMfn_l44) (hlocs120.get (by simp)) $$ Hinfo44
  ihave #Hlp36_120 := gc_localPlace_of_allocInfo fr120 36 id36 ba36 gcU64Ty gcSz8 gcAl8 (hfn120_m ▸ mainMfn_l36) (hlocs120.get (by simp)) $$ Hinfo36
  ihave #Hlp43_120 := gc_localPlace_of_allocInfo fr120 43 id43 ba43 gcU64Ty gcSz8 gcAl8 (hfn120_m ▸ mainMfn_l43) (hlocs120.get (by simp)) $$ Hinfo43
  ihave Hadd120 := (gcMain_step_checked_add_u64 (TermPost := TermPost) (post := LAstPost.empty) hfn_dom
    (by exact gcMain_calleesResolve_of_sameGen rfl rfl rfl rfl gcMain_addOvU64_91) (by gc_kernel_cbv)
    127 7 127 7 134 (by decide) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl
    fr120 hst120 mainMfn_l44 id35 id44 id36 id43 ba35 ba44 ba36 ba43
    (hlocs120.get (by simp)) hb44 ha44 hi44) $$ Hlp35_120 Hlp44_120 Hlp36_120
  ihave Hadd120 := Hadd120 $$ Hlp43_120 Hun35 Hun44
  iapply Hadd120 $$ Hinb44 Hp36 Hp43
  iintro Hp35 Hun44 Hp36 Hp43 %st123 %hsr123
  rcases gc_sameRuntime_frame hsr123 hst120 with ⟨fr123, hst123, hfn123, hloc123⟩
  have hlocs123 : MainLocals fr123.locals _ := hloc123 ▸ hlocs120
  iapply (gc_step_sd_live 43 gcU64Ty gcSz8 gcAl8 fr123 hst123 (hfn123.trans hfn120_m) hlocs123 rfl
    mainMfn_l43 gc_u64_layout (gc_u64_wf _) id43 ba43 (.Int 7) (by simp))
  isplitl [Htok43]; { iexact Htok43 }; isplitl [Hp43]; { iexact Hp43 }; iintro %fr124 %st124 %⟨hfn124, hlocs124, hst124⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs124
  iapply (gc_step_sd_live 36 gcU64Ty gcSz8 gcAl8 fr124 hst124 hfn124 hlocs124 rfl
    mainMfn_l36 gc_u64_layout (gc_u64_wf _) id36 ba36 (.Int 127) (by simp))
  isplitl [Htok36]; { iexact Htok36 }; isplitl [Hp36]; { iexact Hp36 }; iintro %fr125 %st125 %⟨hfn125, hlocs125, hst125⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs125
  -- [125..131] SL 45; _45 := Copy(_24); _34 := _35 + _45 (`134 + 17 == 151`) via `_46`; SD 45, 35
  iapply (gc_step_sl 45 gcU64Ty gcSz8 gcAl8 fr125 hst125 hfn125 hlocs125 rfl mainMfn_l45 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id45 %ba45 %fr126 %st126 %⟨_, _, _, hfn126, hlocs126, hst126⟩ Htok45 Hun45 #Hinfo45
  ihave #Hlp24_126 := gc_localPlace_of_allocInfo fr126 24 id24 ba24 gcU64Ty gcSz8 gcAl8 (hfn126 ▸ mainMfn_l24) (hlocs126.get (by simp)) $$ Hinfo24
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l45 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr126 hst126 hfn126 id45 id24 ba45 ba24 (hlocs126.get (by simp)) (.Int 17) (gc_u64_val_valid env0 17)) $$ Hinfo45 Hlp24_126 Hun45 Hp24
  iintro Hp45 Hp24 %st127 %hsr127
  rcases gc_sameRuntime_frame hsr127 hst126 with ⟨fr127, hst127, hfn127, hloc127⟩
  have hlocs127 : MainLocals fr127.locals _ := hloc127 ▸ hlocs126
  have hfn127_m : fr127.func = mainMfn := hfn127.trans hfn126
  ihave #Hlp34_127 := gc_localPlace_of_allocInfo fr127 34 id34 ba34 gcU64Ty gcSz8 gcAl8 (hfn127_m ▸ mainMfn_l34) (hlocs127.get (by simp)) $$ Hinfo34
  ihave #Hlp46_127 := gc_localPlace_of_allocInfo fr127 46 id46 ba46 gcTupleU64BoolTy gcSz16 gcAl8 (hfn127_m ▸ mainMfn_l46) (hlocs127.get (by simp)) $$ Hinfo46
  ihave #Hlp35_127 := gc_localPlace_of_allocInfo fr127 35 id35 ba35 gcU64Ty gcSz8 gcAl8 (hfn127_m ▸ mainMfn_l35) (hlocs127.get (by simp)) $$ Hinfo35
  ihave #Hlp45_127 := gc_localPlace_of_allocInfo fr127 45 id45 ba45 gcU64Ty gcSz8 gcAl8 (hfn127_m ▸ mainMfn_l45) (hlocs127.get (by simp)) $$ Hinfo45
  ihave Hadd127 := (gcMain_step_checked_add_u64 (TermPost := TermPost) (post := LAstPost.empty) hfn_dom
    (by exact gcMain_calleesResolve_of_sameGen rfl rfl rfl rfl gcMain_addOvU64_91) (by gc_kernel_cbv)
    134 17 134 17 151 (by decide) (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) rfl rfl
    fr127 hst127 mainMfn_l46 id34 id46 id35 id45 ba34 ba46 ba35 ba45
    (hlocs127.get (by simp)) hb46 ha46 hi46) $$ Hlp34_127 Hlp46_127 Hlp35_127
  ihave Hadd127 := Hadd127 $$ Hlp45_127 Hun34 Hun46
  iapply Hadd127 $$ Hinb46 Hp35 Hp45
  iintro Hp34 Hun46 Hp35 Hp45 %st130 %hsr130
  rcases gc_sameRuntime_frame hsr130 hst127 with ⟨fr130, hst130, hfn130, hloc130⟩
  have hlocs130 : MainLocals fr130.locals _ := hloc130 ▸ hlocs127
  iapply (gc_step_sd_live 45 gcU64Ty gcSz8 gcAl8 fr130 hst130 (hfn130.trans hfn127_m) hlocs130 rfl
    mainMfn_l45 gc_u64_layout (gc_u64_wf _) id45 ba45 (.Int 17) (by simp))
  isplitl [Htok45]; { iexact Htok45 }; isplitl [Hp45]; { iexact Hp45 }; iintro %fr131 %st131 %⟨hfn131, hlocs131, hst131⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs131
  iapply (gc_step_sd_live 35 gcU64Ty gcSz8 gcAl8 fr131 hst131 hfn131 hlocs131 rfl
    mainMfn_l35 gc_u64_layout (gc_u64_wf _) id35 ba35 (.Int 134) (by simp))
  isplitl [Htok35]; { iexact Htok35 }; isplitl [Hp35]; { iexact Hp35 }; iintro %fr132 %st132 %⟨hfn132, hlocs132, hst132⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs132
  -- [132..138] SL 47, 48; _48 := Copy(_34); Call _47 := minirust_print(Move _48); SD 48, 47; _0 := ()
  iapply (gc_step_sl 47 gcUnitTy gcSz0 gcAl1 fr132 hst132 hfn132 hlocs132 rfl mainMfn_l47 gc_unit_layout (gc_unit_wf _) rfl)
  iintro %id47 %ba47 %fr133 %st133 %⟨_, _, _, hfn133, hlocs133, hst133⟩ Htok47 Hun47 #_
  iapply (gc_step_sl 48 gcU64Ty gcSz8 gcAl8 fr133 hst133 hfn133 hlocs133 rfl mainMfn_l48 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id48 %ba48 %fr134 %st134 %⟨_, _, _, hfn134, hlocs134, hst134⟩ Htok48 Hun48 #Hinfo48
  ihave #Hlp34_134 := gc_localPlace_of_allocInfo fr134 34 id34 ba34 gcU64Ty gcSz8 gcAl8 (hfn134 ▸ mainMfn_l34) (hlocs134.get (by simp)) $$ Hinfo34
  iapply (gcMain_step_copy_local gcU64Ty gcSz8 gcAl8 mainMfn_l48 (gc_u64_wf _) gc_u64_noSafePtrs (by gc_kernel_cbv)
    fr134 hst134 hfn134 id48 id34 ba48 ba34 (hlocs134.get (by simp)) (.Int 151) (gc_u64_val_valid env0 151)) $$ Hinfo48 Hlp34_134 Hun48 Hp34
  iintro Hp48 Hp34 %st135 %hsr135
  rcases gc_sameRuntime_frame hsr135 hst134 with ⟨fr135, hst135, hfn135, hloc135⟩
  have hlocs135 : MainLocals fr135.locals _ := hloc135 ▸ hlocs134
  have hfn135_m : fr135.func = mainMfn := hfn135.trans hfn134
  ihave #Hlp48_135 := gc_localPlace_of_allocInfo fr135 48 id48 ba48 gcU64Ty gcSz8 gcAl8 (hfn135_m ▸ mainMfn_l48) (hlocs135.get (by simp)) $$ Hinfo48
  iapply (gcMain_step_call1_move_noSafe printName printMfn .C gcU64Ty gcUnitTy gcSz8
    gcMain_printMfn_get gcMain_printMfn_cc gcMain_printMfn_ret_ty gcMain_printMfn_args_eq gcMain_printMfn_l1_ty
    gcMain_abi_u64 gcMain_abi_unit (gc_u64_wf _) gc_u64_noSafePtrs (gc_unit_wf _) gc_unit_noSafePtrs
    (printSpec env0 151 "") (printMfn_lfn_spec pc0 hprog TermPost 151 "")
    (gcMain_abi_c_of_notRust (by gc_kernel_cbv))
    (by gc_kernel_cbv) hfn_dom mainMfn_l47
    fr135 hst135 id47 id48 ba47 ba48 (hlocs135.get (by simp)) (.Int 151)) $$ Hlp48_135 Hun47 Hp48 [Hout]
  · iunfold printSpec; isplitr; { ipureintro; rfl }; iexact Hout
  iintro %rv47 Hpost47 Hp47 Hun48 %st136 %hsr136
  iunfold printSpec at Hpost47; icases Hpost47 with ⟨%hrv47, Hout⟩; subst hrv47
  rcases gc_sameRuntime_frame hsr136 hst135 with ⟨fr136, hst136, hfn136, hloc136⟩
  have hlocs136 : MainLocals fr136.locals _ := hloc136 ▸ hlocs135
  iapply (gc_step_sd_uninit 48 gcU64Ty gcSz8 gcAl8 fr136 hst136 (hfn136.trans hfn135_m) hlocs136 rfl
    mainMfn_l48 gc_u64_layout (gc_u64_wf _) id48 ba48 (by simp))
  isplitl [Htok48]; { iexact Htok48 }; isplitl [Hun48]; { iexact Hun48 }; iintro %fr137 %st137 %⟨hfn137, hlocs137, hst137⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs137
  iapply (gc_step_sd_live 47 gcUnitTy gcSz0 gcAl1 fr137 hst137 hfn137 hlocs137 rfl
    mainMfn_l47 gc_unit_layout (gc_unit_wf _) id47 ba47 unitValue (by simp))
  isplitl [Htok47]; { iexact Htok47 }; isplitl [Hp47]; { iexact Hp47 }; iintro %fr138 %st138 %⟨hfn138, hlocs138, hst138⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs138
  iapply (gcMain_step_assign_unit mainMfn_l0 (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv)
    fr138 hst138 hfn138 id0 ba0 (hlocs138.get (by simp))) $$ Hinfo0 Hun0
  iintro Hp0 %st139 %hsr139
  rcases gc_sameRuntime_frame hsr139 hst138 with ⟨fr139, hst139, hfn139, hloc139⟩
  have hlocs139 : MainLocals fr139.locals _ := hloc139 ▸ hlocs138
  -- [139..150] LIFO `StorageDead` 34, 24, 23, 22, 19, 17, 14, 9, 7, 5, 2, 1 (`live`)
  iapply (gc_step_sd_live 34 gcU64Ty gcSz8 gcAl8 fr139 hst139 (hfn139.trans hfn138) hlocs139 rfl mainMfn_l34 gc_u64_layout (gc_u64_wf _) id34 ba34 (.Int 151) (by simp))
  isplitl [Htok34]; { iexact Htok34 }; isplitl [Hp34]; { iexact Hp34 }; iintro %fr140 %st140 %⟨hfn140, hlocs140, hst140⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs140
  iapply (gc_step_sd_live 24 gcU64Ty gcSz8 gcAl8 fr140 hst140 hfn140 hlocs140 rfl mainMfn_l24 gc_u64_layout (gc_u64_wf _) id24 ba24 (.Int 17) (by simp))
  isplitl [Htok24]; { iexact Htok24 }; isplitl [Hp24]; { iexact Hp24 }; iintro %fr141 %st141 %⟨hfn141, hlocs141, hst141⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs141
  iapply (gc_step_sd_live 23 gcStructU64Ty gcSz8 gcAl8 fr141 hst141 hfn141 hlocs141 rfl mainMfn_l23 gc_structU64_layout (gc_structU64_wf _) id23 ba23 (.Tuple [.Int 6]) (by simp))
  isplitl [Htok23]; { iexact Htok23 }; isplitl [Hp23]; { iexact Hp23 }; iintro %fr142 %st142 %⟨hfn142, hlocs142, hst142⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs142
  iapply (gc_step_sd_live 22 gcStructU64Ty gcSz8 gcAl8 fr142 hst142 hfn142 hlocs142 rfl mainMfn_l22 gc_structU64_layout (gc_structU64_wf _) id22 ba22 (.Tuple [.Int 5]) (by simp))
  isplitl [Htok22]; { iexact Htok22 }; isplitl [Hp22]; { iexact Hp22 }; iintro %fr143 %st143 %⟨hfn143, hlocs143, hst143⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs143
  iapply (gc_step_sd_live 19 gcU64Ty gcSz8 gcAl8 fr143 hst143 hfn143 hlocs143 rfl mainMfn_l19 gc_u64_layout (gc_u64_wf _) id19 ba19 (.Int 7) (by simp))
  isplitl [Htok19]; { iexact Htok19 }; isplitl [Hp19]; { iexact Hp19 }; iintro %fr144 %st144 %⟨hfn144, hlocs144, hst144⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs144
  iapply (gc_step_sd_live 17 gcU64Ty gcSz8 gcAl8 fr144 hst144 hfn144 hlocs144 rfl mainMfn_l17 gc_u64_layout (gc_u64_wf _) id17 ba17 (.Int 60) (by simp))
  isplitl [Htok17]; { iexact Htok17 }; isplitl [Hp17]; { iexact Hp17 }; iintro %fr145 %st145 %⟨hfn145, hlocs145, hst145⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs145
  iapply (gc_step_sd_live 14 gcRefShrSliceU64Ty gcSz16 gcAl8 fr145 hst145 hfn145 hlocs145 rfl mainMfn_l14 gc_refShrSliceU64_layout (gcMain_refShrSliceU64_wf _) id14 ba14 (.Ptr wideSlPtr) (by simp))
  isplitl [Htok14]; { iexact Htok14 }; isplitl [Hp14]; { iexact Hp14 }; iintro %fr146 %st146 %⟨hfn146, hlocs146, hst146⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs146
  iapply (gc_step_sd_live 9 gcU64Ty gcSz8 gcAl8 fr146 hst146 hfn146 hlocs146 rfl mainMfn_l9 gc_u64_layout (gc_u64_wf _) id9 ba9 (.Int 7) (by simp))
  isplitl [Htok9]; { iexact Htok9 }; isplitl [Hp9]; { iexact Hp9 }; iintro %fr147 %st147 %⟨hfn147, hlocs147, hst147⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs147
  iapply (gc_step_sd_live 7 gcNonZeroU64Ty gcSz8 gcAl8 fr147 hst147 hfn147 hlocs147 rfl mainMfn_l7 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) id7 ba7 (nonZeroU64Val 9) (by simp))
  isplitl [Htok7]; { iexact Htok7 }; isplitl [Hp7]; { iexact Hp7 }; iintro %fr148 %st148 %⟨hfn148, hlocs148, hst148⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs148
  iapply (gc_step_sd_live 5 gcNonZeroU64Ty gcSz8 gcAl8 fr148 hst148 hfn148 hlocs148 rfl mainMfn_l5 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) id5 ba5 (nonZeroU64Val 7) (by simp))
  isplitl [Htok5]; { iexact Htok5 }; isplitl [Hp5]; { iexact Hp5 }; iintro %fr149 %st149 %⟨hfn149, hlocs149, hst149⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs149
  iapply (gc_step_sd_live 2 gcU64Ty gcSz8 gcAl8 fr149 hst149 hfn149 hlocs149 rfl mainMfn_l2 gc_u64_layout (gc_u64_wf _) id2 ba2 (.Int 60) (by simp))
  isplitl [Htok2]; { iexact Htok2 }; isplitl [Hp2]; { iexact Hp2 }; iintro %fr150 %st150 %⟨hfn150, hlocs150, hst150⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs150
  iapply (gc_step_sd_live 1 gcArr3U64Ty gcSz24 gcAl8 fr150 hst150 hfn150 hlocs150 rfl mainMfn_l1 gc_arr3U64_layout (gcMain_arr3U64_wf _) id1 ba1 (.Tuple [.Int 10, .Int 20, .Int 30]) (by simp))
  isplitl [Htok1]; { iexact Htok1 }; isplitl [Hp1]; { iexact Hp1 }; iintro %fr151 %st151 %⟨_, hlocs151, hst151⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs151
  -- [151] Return (`rv == ()`, `stdout == "151\n"`, deallocating `_49, _46, _44, _42, _40, _33`)
  let remLocs : List (LocalName × ThinPointer (BasicProvenance Unit)) :=
    [(⟨mkName 49⟩, ⟨ba49, some (id49, ())⟩), (⟨mkName 46⟩, ⟨ba46, some (id46, ())⟩),
     (⟨mkName 44⟩, ⟨ba44, some (id44, ())⟩), (⟨mkName 42⟩, ⟨ba42, some (id42, ())⟩),
     (⟨mkName 40⟩, ⟨ba40, some (id40, ())⟩), (⟨mkName 33⟩, ⟨ba33, some (id33, ())⟩)]
  have hperm151 : fr151.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) :: remLocs) := by
    rw [show ctx.mfn.ret = ⟨mkName 0⟩ from mainMfn_ret, hret_eq]
    exact hlocs151.perm.trans (@List.perm_middle (LocalName × ThinPointer (BasicProvenance Unit))
      (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩) remLocs [])
  iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := (mainSpec env0).Post ci.γt)
    fr151 (by rw [hst151]; exact List.getLast?_concat) ret_ptr unitValue id0 gcSz0 gcAl1
    remLocs hperm151 (by rw [hret_eq]) (hret_ty_eq ▸ gc_unit_layout)
    (hret_ty_eq ▸ gc_unit_wf _) (hret_ty_eq ▸ gc_unit_noSafePtrs))
  isplitl [Htok0]; { rw [hret_eq]; iexact Htok0 }
  isplitl [Hp0]; { rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0 }
  isplitl [Htok49 Hp49 Htok46 Hun46 Htok44 Hun44 Htok42 Hun42 Htok40 Hun40 Htok33 Hun33]
  · dsimp only [remLocs, listSep]
    isplitl [Htok49 Hp49]
    · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 49⟩ ⟨ba49, some (id49, ())⟩ id49 gcSz1 gcAl1 (.Bool false) .Bool mainMfn_l49 gc_bool_layout rfl)
      isplitl [Htok49]; { iexact Htok49 }; rw [gc_stackPlace_widen_eq]; iexact Hp49
    isplitl [Htok46 Hun46]
    · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 46⟩ ⟨ba46, some (id46, ())⟩ id46 gcSz16 gcAl8 gcTupleU64BoolTy mainMfn_l46 gc_tupleU64Bool_layout rfl)
      isplitl [Htok46]; { iexact Htok46 }; rw [gc_stackPlace_widen_eq]; iexact Hun46
    isplitl [Htok44 Hun44]
    · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 44⟩ ⟨ba44, some (id44, ())⟩ id44 gcSz16 gcAl8 gcTupleU64BoolTy mainMfn_l44 gc_tupleU64Bool_layout rfl)
      isplitl [Htok44]; { iexact Htok44 }; rw [gc_stackPlace_widen_eq]; iexact Hun44
    isplitl [Htok42 Hun42]
    · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 42⟩ ⟨ba42, some (id42, ())⟩ id42 gcSz16 gcAl8 gcTupleU64BoolTy mainMfn_l42 gc_tupleU64Bool_layout rfl)
      isplitl [Htok42]; { iexact Htok42 }; rw [gc_stackPlace_widen_eq]; iexact Hun42
    isplitl [Htok40 Hun40]
    · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 40⟩ ⟨ba40, some (id40, ())⟩ id40 gcSz16 gcAl8 gcTupleU64BoolTy mainMfn_l40 gc_tupleU64Bool_layout rfl)
      isplitl [Htok40]; { iexact Htok40 }; rw [gc_stackPlace_widen_eq]; iexact Hun40
    isplitl [Htok33 Hun33]
    · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 33⟩ ⟨ba33, some (id33, ())⟩ id33 gcSz16 gcAl8 gcTupleU64BoolTy mainMfn_l33 gc_tupleU64Bool_layout rfl)
      isplitl [Htok33]; { iexact Htok33 }; rw [gc_stackPlace_widen_eq]; iexact Hun33
    itrivial
  isplitl [Htok]; { iexact Htok }
  iunfold mainSpec
  isplitr; { ipureintro; rfl }
  have hout_eq : ("" ++ toString (151 : UInt64).toNat ++ "\n") = "151\n" := rfl
  irevert Hout; rw [hout_eq]; iintro Hout
  iframe Hout Herr

/-! ## Section 3: End-to-End `main_lfn_spec` & Closed `X86_64` Machine Adequacy -/

/-- Verified **100% structured LLBC AST** (`LAstWP`, zero raw CFG basic-block stepping)
    specification of `containers::main` (`fun_decls[5]`, `containers.rs:59-75`), composing all
    verified Showcase #3 companion specifications and proving `stdout = "151\n" ∧ stderr = ""`. -/
theorem main_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_full : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, GcFnPtrFullValid pc.env fnName func fnPtr)
    (hvt_dom : ∀ vtName vt, pc.env.prog.vtables.get vtName = some vt →
      ∃ vtPtr : MrThinPtr, VTablePtrDomValid pc.env vtName vtPtr) :
    ⊢@{IProp GF} lfn_spec pc TermPost mainMfn (mainSpec pc.env) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hprog hfn_full hvt_dom; subst hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := containersMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 := gcProgCtxOf env0 rfl
  rw [lfn_spec_env_eq
    (pc₁ := { bundle := bundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs })
    (pc₂ := pc0) rfl]
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty := mainAstCtx env0 rfl
  have hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid env0 fnName fnPtr :=
    fun nm fn h => let ⟨p, hf⟩ := hfn_full nm fn h; ⟨p, hf.1⟩
  change ⊢@{IProp GF} lfn_spec pc0 TermPost ctx.mfn (mainSpec env0)
  apply (lfn_spec_of_AstFun ctx)
  apply (lfn_wp_of_AstFun ctx TermPost (mainSpec env0))
  intro ci ret_ptr arg_ptrs args hap _
  iintro Hpre
  iunfold mainSpec at Hpre
  icases Hpre with ⟨%ha_eq, #Hcache, Hout, Herr⟩
  subst ha_eq
  have hap0 : arg_ptrs.length = 0 := hap
  rcases arg_ptrs with _ | _ <;> simp at hap0
  have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn iprop(emp) ctx.mfn.args [] := by
    rw [show ctx.mfn.args = [] from mainMfn_args]; trivial
  iexists iprop(emp)
  isplitr; { ipureintro; exact hDeref }
  isplitr; { itrivial }
  iintro %fr0 %st0 %⟨hst0, hfn0, _, _, hperm0, hsort0, _⟩ Hret _ Htok _
  have hret_ty_eq : ci.callee_ret_ty = gcUnitTy :=
    Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcUnitTy by
      rw [show ctx.mfn.ret = ⟨mkName 0⟩ from mainMfn_ret]; exact mainMfn_l0).symm.trans ci.hret_ty))
  iunfold live_frame_ret_pts at Hret
  icases Hret with ⟨%id0, %sz0, %al0, %⟨_, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
  rw [hret_ty_eq, gc_unit_layout] at hlay0
  rcases LayoutStrategy.Sized.inj (Option.some.inj hlay0.symm) with ⟨rfl, rfl⟩
  have hret_eq : ret_ptr = ⟨ret_ptr.addr, some (id0, ())⟩ := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
  let ba0 : Address := ret_ptr.addr
  irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
  icases stackSlotTok_extract_info id0 .Stack ba0 gcSz0 gcAl1 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
  have hperm0' : fr0.locals.entries.Perm [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)] := by
    rwa [show ctx.mfn.ret = ⟨mkName 0⟩ from mainMfn_ret,
      show ctx.mfn.args = [] from mainMfn_args, List.zip_nil_left, hret_eq] at hperm0
  have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)] :=
    MainLocals.of_perm_sorted hsort0 hperm0'
  -- Chain Phases 1 → 2 → 3 → 4 → 5 → 6 across all 152 structured LLBC AST statements of `main`
  let st0m : AstState X86_64 ctx ci mainSb.body.statements := st0
  rw [show LAstWP ctx ci TermPost ci.entryMask ctx.sb.body.statements LAstPost.empty st0 =
      LAstWP ctx ci TermPost ci.entryMask mainSb.body.statements LAstPost.empty st0m from rfl]
  iapply (main_phase1_arrSum hfn_dom fr0 id0 ba0 hst0 hfn0 hlocs0)
  iintro %id33 %id40 %id42 %id44 %id46 %id49 %id1 %id2 %ba33 %ba40 %ba42 %ba44 %ba46 %ba49 %ba1 %ba2 %fr18 %st18
    %⟨hb33, ha33, hi33, hb40, ha40, hi40, hb42, ha42, hi42, hb44, ha44, hi44, hb46, ha46, hi46, hb1, ha1, hi1, hfn18, hlocs18, hst18⟩
    Htok33 Hun33 #Hinfo33 Htok40 Hun40 #Hinfo40 Htok42 Hun42 #Hinfo42 Htok44 Hun44 #Hinfo44 Htok46 Hun46 #Hinfo46
    Htok49 Hp49 #Hinfo49 Htok1 Hp1 #Hinfo1 Htok2 Hp2 #Hinfo2
  iapply (main_phase2_nonZero hfn_dom rfl rfl rfl rfl rfl rfl rfl rfl rfl fr18 hst18 hfn18 hlocs18)
  iintro %id5 %id7 %id9 %ba5 %ba7 %ba9 %fr42 %st42 %⟨hfn42, hlocs42, hst42⟩
    Htok5 Hp5 #_ Htok7 Hp7 #_ Htok9 Hp9 #Hinfo9
  iapply (main_phase3_sliceSum hfn_dom rfl rfl rfl rfl rfl fr42 hst42 hfn42 hlocs42 id1 ba1 (by simp) hb1 ha1 hi1) $$
    Hinfo1 Hp1
  iintro %id14 %id17 %ba14 %ba17 %fr55 %st55 %⟨hfn55, hlocs55, hst55⟩ Hp1 Htok14 Hp14 Htok17 Hp17 #Hinfo17
  iapply (main_phase4_boxAdd hfn_dom rfl rfl rfl fr55 hst55 hfn55 hlocs55 id49 ba49 (by simp)) $$
    Hcache Hinfo49 Hp49
  iintro %id19 %ba19 %fr66 %st66 %⟨hfn66, hlocs66, hst66⟩ Hp49 Htok19 Hp19 #Hinfo19
  iapply (main_phase5_dynEval hfn_full hvt_dom rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    fr66 hst66 hfn66 hlocs66 id33 ba33 (by simp) hb33 ha33 hi33) $$ Hinfo33 Hun33
  iintro %id22 %id23 %id24 %ba22 %ba23 %ba24 %fr98 %st98 %⟨hfn98, hlocs98, hst98⟩
    Hun33 Htok22 Hp22 Htok23 Hp23 Htok24 Hp24 #Hinfo24
  let wideSlPtr := ({ addr := ba1, provenance := some (id1, ()) } : MrThinPtr).widen (some (.ElementCount 3))
  ihave H6 := (main_phase6_totalPrintRet (TermPost := TermPost) hfn_dom ret_ptr id0 ba0 hret_eq hret_ty_eq
    id33 id40 id42 id44 id46 id49 id1 id2 id5 id7 id9 id14 id17 id19 id22 id23 id24
    ba33 ba40 ba42 ba44 ba46 ba49 ba1 ba2 ba5 ba7 ba9 ba14 ba17 ba19 ba22 ba23 ba24
    hb40 ha40 hi40 hb42 ha42 hi42 hb44 ha44 hi44 hb46 ha46 hi46 wideSlPtr
    fr98 hst98 hfn98 hlocs98) $$ Hinfo0 Htok0 Hun0
  ihave H6 := H6 $$ Htok33 Hun33 Htok40; ihave H6 := H6 $$ Hun40 Hinfo40 Htok42
  ihave H6 := H6 $$ Hun42 Hinfo42 Htok44; ihave H6 := H6 $$ Hun44 Hinfo44 Htok46
  ihave H6 := H6 $$ Hun46 Hinfo46 Htok49; ihave H6 := H6 $$ Hp49 Htok1 Hp1
  ihave H6 := H6 $$ Htok2 Hp2 Hinfo2; ihave H6 := H6 $$ Htok5 Hp5 Htok7
  ihave H6 := H6 $$ Hp7 Htok9 Hp9; ihave H6 := H6 $$ Hinfo9 Htok14 Hp14
  ihave H6 := H6 $$ Htok17 Hp17 Hinfo17; ihave H6 := H6 $$ Htok19 Hp19 Hinfo19
  ihave H6 := H6 $$ Htok22 Hp22 Htok23; ihave H6 := H6 $$ Hp23 Htok24 Hp24
  ihave H6 := H6 $$ Hinfo24 Hout Herr; iapply H6 $$ Htok

end MainAuxAndPhases4To6

section ClosedAdequacy

private noncomputable def containersTermPost [InvGS LLBCGF] [OutputGS LLBCGF]
    [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF]
    (info : TerminationInfo) : IProp LLBCGF :=
  iprop(⌜info = .MachineStop ∨ info = .MemoryLeak⌝ ∗
    output_is .Stdout "151\n" ∗
    output_is .Stderr "")

private theorem containers_start_fn_eq :
    containersMonoProg.functions.get containersMonoProg.start = some (makeStartFunction mainName) := by
  cbv

private theorem containers_main_fn_eq :
    containersMonoProg.functions.get mainName = some mainMfn :=
  gc_get_eq_some_getD (by gc_kernel_cbv)

private theorem mainMfn_ret_unit :
    mainMfn.locals.get mainMfn.ret = some MiniRust.unitTy := by
  rw [mainMfn_ret]; exact mainMfn_l0

/-- Closed, completely parameter-free, Iris-free `X86_64` `RawMachineTrace` adequacy theorem for
    the Charon-imported `containers.rs` crate (`containersMonoProg`):
    starting from `Machine.new (BasicMem X86_64) containersMonoProg () .Stdout .Stderr`, execution
    never panics, never triggers UB, `Abort`, or `IllFormed`, and on termination produces
    `(info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "151\n" ∧ err = ""`. -/
theorem containers_verified_no_ub_panic_abort :
    ∃ (angel : AngelicResolver (BasicProvenance Unit) (Machine (BasicMem X86_64)) TerminationInfo),
      ∀ (k : Nat) (res : RawTraceResult (Machine (BasicMem X86_64)) TerminationInfo),
        RawMachineTrace (fun s => (Machine.step s).run) angel k
          (Machine.new (BasicMem X86_64) containersMonoProg () .Stdout .Stderr).run res →
        (∀ d msg, res ≠ .panicked d msg) ∧
        (∀ d info out err, res = .terminated d info out err →
          d ≤ k ∧
          ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "151\n" ∧ err = "") ∧
          (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg)) ∧
        (∀ d m_k out_k err_k, res = .running d m_k out_k err_k →
          d = k ∧
          ∀ res1, RawTreeStep angel out_k err_k (Machine.step m_k).run res1 →
            (∀ msg, res1 ≠ .panic msg) ∧
            (∀ info out' err', res1 = .terminated info out' err' →
              ((info = .MachineStop ∨ info = .MemoryLeak) ∧ out' = "151\n" ∧ err' = "") ∧
              (∀ msg, info ≠ .Ub msg) ∧ info ≠ .Abort ∧ (∀ msg, info ≠ .IllFormed msg))) := by
  refine llbc_verified_program_no_ub_panic_abort_x86_64
    containersMonoProg containersMonoProg_initOk
    (fun [InvGS LLBCGF] [OutputGS LLBCGF] [ThreadStatusGS LLBCGF] [ParLockGS LLBCGF] => containersTermPost)
    (fun info out err => (info = .MachineStop ∨ info = .MemoryLeak) ∧ out = "151\n" ∧ err = "")
    ?_ (fun _ _ _ h => by rcases h with ⟨rfl | rfl, _⟩ <;> simp) ?_
  · intro _ _ _ _ info out err
    iintro ⟨Ha, Htp⟩
    iunfold containersTermPost at Htp
    icases Htp with ⟨%hinfo, Hout, Herr⟩
    ihave %h1 := output_agree .Stdout out err "151\n" $$ Ha Hout
    ihave %h2 := output_agree .Stderr out err "" $$ Ha Herr
    imodintro; ipureintro; exact ⟨hinfo, h1.symm, h2.symm⟩
  · intro _ _ _ _ _ γt m₀ start_fn ret_ty t₀ retPtr retId
    iintro Hpool %hpost Hinit _ _ Hout Herr
    have hstart : start_fn = makeStartFunction mainName := by
      have h := hpost.start_fn_eq; rw [containers_start_fn_eq] at h; exact (Option.some.inj h).symm
    let pc : ProgCtx X86_64 := gcProgCtxOf m₀.toGlobalEnv hpost.prog_eq
    ihave Hwp := threadWP_makeStartFunction_of_main_spec pc (fun info => containersTermPost info)
      containersMonoProg m₀ start_fn ret_ty t₀ retPtr retId mainName mainMfn γt
      containersMonoProg_initOk containers_widePtrWf hpost.prog_eq rfl hpost hstart containers_main_fn_eq $$
      Hpool Hinit
    iapply Hwp
    iintro Hpool Hglobs Hfns Hvts
    icases fn_init_res_extract_all_full_dom (GF := LLBCGF) hpost $$ Hfns with ⟨%hfn_full, _⟩
    icases LLBC.IrisExt.vtable_init_res_extract_all_dom (GF := LLBCGF) hpost $$ Hvts with ⟨%hvt_dom, _⟩
    imod (gcStaticCacheInv_alloc (GF := LLBCGF) m₀.toGlobalEnv) $$ Hglobs with #Hcache
    imodintro
    iexists mainSpec (GF := LLBCGF) m₀.toGlobalEnv
    isplitr; · (ipureintro; exact MainFnAbiOk.of_unit mainMfn_cc mainMfn_args mainMfn_ret_unit)
    isplitl [Hpool]; · iexact Hpool
    isplitr
    · iapply (main_lfn_spec pc hpost.prog_eq (fun info => containersTermPost info)
        (fun fnName func hfn => hfn_full fnName func (hpost.prog_eq ▸ hfn))
        (fun vtName vt hvt => hvt_dom vtName vt (hpost.prog_eq ▸ hvt)))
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
      · iunfold containersTermPost
        isplitr; · (ipureintro; exact Or.inl rfl)
        iframe Hout' Herr'
      · iunfold containersTermPost
        isplitr; · (ipureintro; exact Or.inr rfl)
        iframe Hout' Herr'

end ClosedAdequacy

end LLBC.Showcases.GenericsAndContainers
