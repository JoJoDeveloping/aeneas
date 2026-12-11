/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersPolyDyn
import Proofs.LLBC.Showcases.GenericsAndContainersLoops
import Proofs.LLBC.Showcases.GenericsAndContainersBox
import Proofs.LLBC.ImportedAdequacy

/-!
# Showcase #3 Companion (`GenericsAndContainersMainHelpers`): `main` AST Steppers & Phases 1–3

Top-level umbrella, `containers::main` (`fun_decls[5]`) structured LLBC AST verification, and
closed parameter-free `X86_64` machine adequacy module for
`Proofs/LLBC/Showcases/rust_containers/containers.llbc` (extracted from `containers.rs` by Charon `0.1.341`):

1. **Companion Modules Re-Exported**:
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

/-! ## Section 1: `containersFullMainTbl`, `mainAstCtx`, & Abstract Lowering/Instantiation Helpers -/

section MainCtxAndLowers

/-- Extended `MonoTables` for `containers::main`, refining `containersMainTbl` so `vtOfKey` maps
    both vtable globals (`globalId = 1` `ConstVal as Eval` ↦ `⟨mkName 0⟩` and `globalId = 2`
    `DoubleVal as Eval` ↦ `⟨mkName 2⟩`) uniformly across all 0-arg `MonoEnv` witnesses. -/
noncomputable def containersFullMainTbl : MonoTables :=
  { containersMainTbl with
    vtOfKey := fun k =>
      if k.globalId == 2 && k.env.tyArgs.isEmpty && k.env.constArgs.isEmpty && k.env.traitArgs.isEmpty then
        some ⟨mkName 2⟩
      else if k.globalId == 1 && k.env.tyArgs.isEmpty && k.env.constArgs.isEmpty && k.env.traitArgs.isEmpty then
        some ⟨mkName 0⟩
      else containersMainTbl.vtOfKey k }

theorem containersFullMainTbl_vt1 (vtEnv : MonoEnv)
    (ht : vtEnv.tyArgs = []) (hc : vtEnv.constArgs = []) (htr : vtEnv.traitArgs = []) :
    containersFullMainTbl.vtOfKey { globalId := 1, env := vtEnv } = some ⟨mkName 0⟩ := by
  simp [containersFullMainTbl, ht, hc, htr]

theorem containersFullMainTbl_vt2 (vtEnv : MonoEnv)
    (ht : vtEnv.tyArgs = []) (hc : vtEnv.constArgs = []) (htr : vtEnv.traitArgs = []) :
    containersFullMainTbl.vtOfKey { globalId := 2, env := vtEnv } = some ⟨mkName 2⟩ := by
  simp [containersFullMainTbl, ht, hc, htr]

gc_def_sb mainSb mainFd_body := mainFd

theorem main_lowered :
    AstFunLowered containersCrate 8 containersProgBundle mainFd mainPf := by
  gc_prove_lowered

theorem main_inst :
    AstFunInst X86_64 containersProgBundle containersMonoProg containersFullMainTbl mainPf emptyMonoEnv mainMfn := by
  gc_prove_inst

noncomputable def mainAstCtx {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (env0 : GlobalEnv (BasicMem X86_64)) (hprog : env0.prog = containersMonoProg) :
    AstFunCtx X86_64 GF (gcProgCtxOf env0 hprog) SemCtx.empty :=
  AstFunCtx.mk InstCtx.empty containersFullMainTbl containersCrate 8 mainFd mainSb mainPf mainMfn
    containers_widePtrWf mainFd_body main_lowered (hprog ▸ main_inst)

private def gcFastTyBeq : Nat → MiniRust.Ty → MiniRust.Ty → Bool
  | 0, _, _ => false
  | f + 1, a, b =>
    let rec fieldsEq : List (Offset × MiniRust.Ty) → List (Offset × MiniRust.Ty) → Bool
      | [], [] => true
      | (o1, t1) :: r1, (o2, t2) :: r2 => o1 == o2 && gcFastTyBeq f t1 t2 && fieldsEq r1 r2
      | _, _ => false
    match a, b with
    | .Int x, .Int y => x == y
    | .Bool, .Bool => true
    | .Ptr x, .Ptr y => x == y
    | .PatternedPrim t1 p1, .PatternedPrim t2 p2 => gcFastTyBeq f t1 t2 && p1 == p2
    | .Tuple f1 l1 none, .Tuple f2 l2 none => fieldsEq f1 f2 && l1 == l2
    | .Array e1 c1, .Array e2 c2 => gcFastTyBeq f e1 e2 && c1 == c2
    | .Slice e1, .Slice e2 => gcFastTyBeq f e1 e2
    | .TraitObject n1, .TraitObject n2 => n1 == n2
    | _, _ => false

private theorem gcFastTyBeq_sound : ∀ (f : Nat) {a b : MiniRust.Ty}, gcFastTyBeq f a b = true → a = b
  | 0, _, _, h => by unfold gcFastTyBeq at h; cases h
  | f + 1, a, b, h => by
    have hfl : ∀ {xs ys : List (Offset × MiniRust.Ty)}, gcFastTyBeq.fieldsEq f xs ys = true → xs = ys := by
      intro xs; induction xs with
      | nil => intro ys hy; cases ys with | nil => rfl | cons => cases hy
      | cons p1 r1 ih =>
        intro ys hy; rcases p1 with ⟨o1, t1⟩; cases ys with
        | nil => cases hy
        | cons p2 r2 =>
          rcases p2 with ⟨o2, t2⟩; dsimp only [gcFastTyBeq.fieldsEq] at hy
          simp only [Bool.and_eq_true, beq_iff_eq] at hy
          rw [hy.1.1, gcFastTyBeq_sound f hy.1.2, ih hy.2]
    unfold gcFastTyBeq at h
    rcases a with x | _ | x | ⟨t1, p1⟩ | ⟨f1, l1, _ | _⟩ | ⟨e1, c1⟩ | ⟨e1⟩ | _ | _ | n1 <;>
    rcases b with y | _ | y | ⟨t2, p2⟩ | ⟨f2, l2, _ | _⟩ | ⟨e2, c2⟩ | ⟨e2⟩ | _ | _ | n2 <;>
    try (cases h; done)
    all_goals (dsimp only at h; try simp only [Bool.and_eq_true, beq_iff_eq] at h)
    · rw [h]
    · rfl
    · rw [h]
    · rw [gcFastTyBeq_sound f h.1, h.2]
    · rw [hfl h.1, h.2]
    · rw [gcFastTyBeq_sound f h.1, h.2]
    · rw [gcFastTyBeq_sound f h]
    · rw [h]

private def gc_isOkMiniTy (x : Except String MiniRust.Ty) (t : MiniRust.Ty) : Bool :=
  match x with | .ok t1 => gcFastTyBeq 16 t1 t | .error _ => false

private theorem gc_isOkMiniTy_sound {x : Except String MiniRust.Ty} {t : MiniRust.Ty}
    (h : gc_isOkMiniTy x t = true) : x = .ok t := by
  cases x with | error _ => cases h | ok t1 => exact congrArg Except.ok (gcFastTyBeq_sound 16 h)

private theorem gc_rvalLowers_unitTuple {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hnn : isNonNullRef krate ref = false)
    (hbox : (isLoweredBoxTy krate dty || isDynMetadataTy krate dty) = false)
    (hrl : RvalueLowers krate 8 bundle (.Aggregate (.Adt ref none none) []) dty mR) :
    ∃ pt, mR = .Tuple [] pt ∧ TyLowers krate 8 bundle dty pt := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  rw [hnn, hbox] at hrl; simp only [Bool.false_eq_true, ↓reduceIte] at hrl
  cases mR <;> try (cases hrl; done)
  next vals tyId =>
    simp only [Bool.and_eq_true] at hrl
    cases vals with | nil => exact ⟨tyId, rfl, hrl.1⟩ | cons => cases hrl.2

private theorem gc_rvalLowers_struct1Const {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ref : MiniRust.LLBC.TypeDeclRef} {dty cty : MiniRust.LLBC.Ty} {v : Int} {mR : PolyValueExpr}
    (hnn : isNonNullRef krate ref = false)
    (hbox : (isLoweredBoxTy krate dty || isDynMetadataTy krate dty) = false)
    (hrl : RvalueLowers krate 8 bundle
      (.Aggregate (.Adt ref none none)
        [.Const { kind := .Integer { value := v, ty := .Unsigned .U64 }, ty := cty }]) dty mR) :
    ∃ pt_s pt_c, mR = .Tuple [.Constant (.Int v gcU64Int) pt_c] pt_s ∧
      TyLowers krate 8 bundle dty pt_s ∧ TyLowers krate 8 bundle cty pt_c := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  rw [hnn, hbox] at hrl; simp only [Bool.false_eq_true, ↓reduceIte] at hrl
  cases mR <;> try (cases hrl; done)
  next vals tyId =>
    rcases vals with _ | ⟨e1, _ | _⟩
    · simp [checkOperandListLowers] at hrl
    · dsimp only [checkOperandListLowers] at hrl; simp only [Bool.and_eq_true, _root_.and_true] at hrl
      obtain ⟨pt_c, hm1, hty_c⟩ := gc_opLowers_constInt hrl.2; subst hm1
      exact ⟨tyId, pt_c, rfl, hrl.1, hty_c⟩
    · simp [checkOperandListLowers] at hrl

private theorem gc_rvalLowers_arr3Const {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {dty ety cty : MiniRust.LLBC.Ty} {cg : MiniRust.LLBC.ConstExpr} {v0 v1 v2 : Int} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.Aggregate (.Array ety cg)
        [.Const { kind := .Integer { value := v0, ty := .Unsigned .U64 }, ty := cty },
         .Const { kind := .Integer { value := v1, ty := .Unsigned .U64 }, ty := cty },
         .Const { kind := .Integer { value := v2, ty := .Unsigned .U64 }, ty := cty }]) dty mR) :
    ∃ pt_a pt0 pt1 pt2,
      mR = .Tuple [.Constant (.Int v0 gcU64Int) pt0, .Constant (.Int v1 gcU64Int) pt1, .Constant (.Int v2 gcU64Int) pt2] pt_a ∧
      TyLowers krate 8 bundle dty pt_a ∧
      TyLowers krate 8 bundle cty pt0 ∧ TyLowers krate 8 bundle cty pt1 ∧ TyLowers krate 8 bundle cty pt2 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR <;> try (cases hrl; done)
  next vals tyId =>
    rcases vals with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩⟩
    · simp [checkOperandListLowers] at hrl
    · simp [checkOperandListLowers] at hrl
    · simp [checkOperandListLowers] at hrl
    · dsimp only [checkOperandListLowers] at hrl; simp only [Bool.and_eq_true, _root_.and_true] at hrl
      rcases hrl with ⟨hty_a, hc0, hc1, hc2⟩
      obtain ⟨pt0, hm0, h0⟩ := gc_opLowers_constInt hc0; subst hm0
      obtain ⟨pt1, hm1, h1⟩ := gc_opLowers_constInt hc1; subst hm1
      obtain ⟨pt2, hm2, h2⟩ := gc_opLowers_constInt hc2; subst hm2
      exact ⟨tyId, pt0, pt1, pt2, rfl, hty_a, h0, h1, h2⟩
    · simp [checkOperandListLowers] at hrl

private theorem gc_rvalLowers_arr2Move {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {dty ety : MiniRust.LLBC.Ty} {cg : MiniRust.LLBC.ConstExpr} {s1 s2 : Nat} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.Aggregate (.Array ety cg)
        [.Move { kind := .Local s1, ty := ety }, .Move { kind := .Local s2, ty := ety }]) dty mR) :
    ∃ pt_a, mR = .Tuple [.Load (.Local s1), .Load (.Local s2)] pt_a ∧ TyLowers krate 8 bundle dty pt_a := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR <;> try (cases hrl; done)
  next vals tyId =>
    rcases vals with _ | ⟨e0, _ | ⟨e1, _ | _⟩⟩
    · simp [checkOperandListLowers] at hrl
    · simp [checkOperandListLowers] at hrl
    · dsimp only [checkOperandListLowers] at hrl; simp only [Bool.and_eq_true, _root_.and_true] at hrl
      rcases hrl with ⟨hty_a, hm0, hm1⟩
      rw [gc_opLowers_moveLocal hm0, gc_opLowers_moveLocal hm1]
      exact ⟨tyId, rfl, hty_a⟩
    · simp [checkOperandListLowers] at hrl

private theorem gc_valueInst_tuple0 {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {pt : PolyTyId} {expTy : MiniRust.Ty} {mmR : ValueExpr}
    (hr : resolvePolyTy? X86_64 bundle env pt = .ok expTy)
    (hvi : ValueInst X86_64 bundle prog tbl env (.Tuple [] pt) mmR) :
    mmR = .Tuple [] expTy := by
  cases hvi with
  | tuple _ _ _ mTy hrT hlist =>
    rw [hr] at hrT; injection hrT with hm; subst hm; cases hlist; rfl

private theorem gc_valueInst_tuple1ConstInt {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {v : Int} {pt_c pt_s : PolyTyId} {expTy : MiniRust.Ty} {mmR : ValueExpr}
    (hr_s : resolvePolyTy? X86_64 bundle env pt_s = .ok expTy)
    (hr_c : resolvePolyTy? X86_64 bundle env pt_c = .ok gcU64Ty)
    (hvi : ValueInst X86_64 bundle prog tbl env (.Tuple [.Constant (.Int v gcU64Int) pt_c] pt_s) mmR) :
    mmR = .Tuple [.Constant (.Int v) gcU64Ty] expTy := by
  cases hvi with
  | tuple _ _ _ mTy hrT hlist =>
    rw [hr_s] at hrT; injection hrT with hm; subst hm
    cases hlist with
    | cons _ _ _ _ h1 hnil =>
      cases hnil; rw [gc_valueInst_constInt hr_c rfl h1]; rfl

private theorem gc_valueInst_tuple3ConstInt {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {v0 v1 v2 : Int} {pt0 pt1 pt2 pt_a : PolyTyId} {expTy : MiniRust.Ty} {mmR : ValueExpr}
    (hr_a : resolvePolyTy? X86_64 bundle env pt_a = .ok expTy)
    (hr0 : resolvePolyTy? X86_64 bundle env pt0 = .ok gcU64Ty)
    (hr1 : resolvePolyTy? X86_64 bundle env pt1 = .ok gcU64Ty)
    (hr2 : resolvePolyTy? X86_64 bundle env pt2 = .ok gcU64Ty)
    (hvi : ValueInst X86_64 bundle prog tbl env
      (.Tuple [.Constant (.Int v0 gcU64Int) pt0, .Constant (.Int v1 gcU64Int) pt1, .Constant (.Int v2 gcU64Int) pt2] pt_a) mmR) :
    mmR = .Tuple [.Constant (.Int v0) gcU64Ty, .Constant (.Int v1) gcU64Ty, .Constant (.Int v2) gcU64Ty] expTy := by
  cases hvi with
  | tuple _ _ _ mTy hrT hlist =>
    rw [hr_a] at hrT; injection hrT with hm; subst hm
    cases hlist with
    | cons _ _ _ _ h0 l1 => cases l1 with
      | cons _ _ _ _ h1 l2 => cases l2 with
        | cons _ _ _ _ h2 l3 =>
          cases l3
          rw [gc_valueInst_constInt hr0 rfl h0, gc_valueInst_constInt hr1 rfl h1, gc_valueInst_constInt hr2 rfl h2]; rfl

private theorem gc_valueInst_tuple2LoadLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {s1 s2 : Nat} {pt_a : PolyTyId} {expTy : MiniRust.Ty} {mmR : ValueExpr}
    (hr_a : resolvePolyTy? X86_64 bundle env pt_a = .ok expTy)
    (hvi : ValueInst X86_64 bundle prog tbl env (.Tuple [.Load (.Local s1), .Load (.Local s2)] pt_a) mmR) :
    mmR = .Tuple [.Load (.Local ⟨mkName s1⟩), .Load (.Local ⟨mkName s2⟩)] expTy := by
  cases hvi with
  | tuple _ _ _ mTy hrT hlist =>
    rw [hr_a] at hrT; injection hrT with hm; subst hm
    cases hlist with
    | cons _ _ _ _ h0 l1 => cases l1 with
      | cons _ _ _ _ h1 l2 =>
        cases l2; rw [gc_valueInst_loadLocal h0, gc_valueInst_loadLocal h1]

def gcMainCollectIdx {α : Type} (p : α → Bool) : Nat → List α → List Nat
  | _, [] => []
  | i, x :: xs => if p x then i :: gcMainCollectIdx p (i + 1) xs else gcMainCollectIdx p (i + 1) xs

private theorem gcMain_mem_collectIdx_aux {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {off k : Nat} {x : α}, xs[k]? = some x → p x = true → off + k ∈ gcMainCollectIdx p off xs
  | _ :: _, off, 0, _, h, hp => by
    cases h; rw [Nat.add_zero]; unfold gcMainCollectIdx; rw [hp]; exact List.mem_cons_self
  | _ :: xs, off, k + 1, _, h, hp => by
    unfold gcMainCollectIdx; have ih := gcMain_mem_collectIdx_aux (xs := xs) (off := off + 1) h hp
    rw [show off + 1 + k = off + (k + 1) by omega] at ih; split; { exact List.mem_cons_of_mem _ ih }; exact ih

theorem gcMain_mem_collectIdx {α : Type} {p : α → Bool} {arr : Array α} {k : Nat} {x : α}
    (h : arr[k]? = some x) (hp : p x = true) : k ∈ gcMainCollectIdx p 0 arr.toList := by
  simpa using gcMain_mem_collectIdx_aux (off := 0) (Array.getElem?_toList.trans h) hp

def gcQuickTyCand (ty : MiniRust.LLBC.Ty) (def_ : PolyTyDef) : Bool :=
  match ty with
  | .Scalar (.Integer it) => match def_ with | .Int mit => mit == integerTyToMini 8 it | _ => false
  | .Scalar .Bool => match def_ with | .Bool => true | _ => false
  | .Array _ _ => match def_ with | .Array _ _ => true | _ => false
  | .Slice _ => match def_ with | .Slice _ => true | _ => false
  | .Ref _ rk _ => match def_ with | .Ref mrk _ => mrk == refKindToMini rk | .VTablePtr _ => true | _ => false
  | .DynTrait (some tid) _ _ _ => match def_ with | .DynTrait ptid _ _ _ _ => tid == ptid | _ => false
  | .Adt ref =>
    match def_ with
    | .Adt did _ _ _ => ref.id == did
    | .Box _ _ | .Pattern _ _ | .DynMetadata _ | .Slice _ => true
    | _ => false
  | _ => true

private theorem gcQuickTyCand_of_lowers {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {pt : PolyTyId} (h : checkTyLowers krate 8 bundle ty pt = true) :
    ∃ d, bundle.polyTypes[pt]? = some d ∧ gcQuickTyCand ty d = true := by
  dsimp only [checkTyLowers] at h; unfold checkTyLowersAux at h
  cases hd : bundle.polyTypes[pt]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; refine ⟨d, rfl, ?_⟩
    cases ty with
    | Scalar sc =>
      cases sc with
      | Integer it => dsimp only at h; cases d <;> exact h
      | Bool => dsimp only at h; cases d <;> first | rfl | cases h
      | _ => rfl
    | Array _ _ => dsimp only at h; cases d <;> first | rfl | cases h
    | Slice _ => dsimp only at h; cases d <;> first | rfl | cases h
    | Ref _ rk _ =>
      dsimp only at h; cases d <;> try (cases h; done)
      · exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
      · rfl
    | DynTrait tid? _ _ _ =>
      cases tid? with
      | none => rfl
      | some tid =>
        dsimp only at h; cases d <;> try (cases h; done)
        exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1).1).1
    | Adt ref =>
      dsimp only [gcQuickTyCand] at h ⊢
      split at h; { cases d <;> first | rfl | cases h }
      split at h; { cases d <;> first | rfl | cases h }
      split at h; { cases d <;> first | rfl | cases h }
      split at h; { cases d <;> first | rfl | cases h }
      cases d <;> first | rfl | cases h | exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1
    | _ => rfl

def gcQuickTrCand (tr : MiniRust.LLBC.TraitRef) (def_ : PolyTraitRefDef) : Bool :=
  match tr.kind with
  | .TraitImpl iref => match def_ with | .TraitImpl pid ptid _ _ _ => iref.id == pid && tr.traitDeclId == ptid | _ => false
  | .BuiltinOrAuto isNoop _ _ _ => match def_ with | .BuiltinOrAuto ptid pisNoop _ _ _ _ => tr.traitDeclId == ptid && isNoop == pisNoop | _ => false
  | _ => true

private theorem gcQuickTrCand_of_lowers {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {tid : TraitRefId} (h : checkTraitRefLowers krate 8 bundle tr tid = true) :
    ∃ d, bundle.traitRefs[tid]? = some d ∧ gcQuickTrCand tr d = true := by
  dsimp only [checkTraitRefLowers] at h; unfold checkTraitRefLowersAux at h
  cases hd : bundle.traitRefs[tid]? with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h; dsimp only at h; refine ⟨d, rfl, ?_⟩
    unfold gcQuickTrCand
    cases hk : tr.kind with
    | TraitImpl iref =>
      rw [hk] at h; dsimp only at h ⊢
      cases d <;> try (cases h; done)
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1
    | BuiltinOrAuto isNoop _ _ _ =>
      rw [hk] at h; dsimp only at h ⊢
      cases d <;> try (cases h; done)
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1).1).1
    | _ => rfl

def gc_matchingPolyTysFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle) (ty : MiniRust.LLBC.Ty) : List PolyTyId :=
  (gcMainCollectIdx (gcQuickTyCand ty) 0 bundle.polyTypes.toList).filter (checkTyLowers krate 8 bundle ty)

private theorem gc_mem_matchingPolyTysFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {ty : MiniRust.LLBC.Ty} {pt : PolyTyId} (h : checkTyLowers krate 8 bundle ty pt = true) :
    pt ∈ gc_matchingPolyTysFast krate bundle ty := by
  obtain ⟨d, hd, hq⟩ := gcQuickTyCand_of_lowers h
  exact List.mem_filter.mpr ⟨gcMain_mem_collectIdx hd hq, h⟩

def gc_matchingTraitRefsFast (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle) (tr : MiniRust.LLBC.TraitRef) : List TraitRefId :=
  (gcMainCollectIdx (gcQuickTrCand tr) 0 bundle.traitRefs.toList).filter (checkTraitRefLowers krate 8 bundle tr)

private theorem gc_mem_matchingTraitRefsFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tr : MiniRust.LLBC.TraitRef} {tid : TraitRefId} (h : checkTraitRefLowers krate 8 bundle tr tid = true) :
    tid ∈ gc_matchingTraitRefsFast krate bundle tr := by
  obtain ⟨d, hd, hq⟩ := gcQuickTrCand_of_lowers h
  exact List.mem_filter.mpr ⟨gcMain_mem_collectIdx hd hq, h⟩

def checkAllMatchingPolyTysResolveGc (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  (gc_matchingPolyTysFast krate bundle ty).all fun pt =>
    gc_isOkMiniTy (resolvePolyTy? X86_64 bundle env pt) expectedTy

theorem resolvePolyTy_of_tyLowers_checkGc {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {ty : MiniRust.LLBC.Ty} {expectedTy : MiniRust.Ty} {pt : PolyTyId}
    (hchk : checkAllMatchingPolyTysResolveGc krate bundle env ty expectedTy = true)
    (hlow : TyLowers krate 8 bundle ty pt) :
    resolvePolyTy? X86_64 bundle env pt = .ok expectedTy := by
  unfold checkAllMatchingPolyTysResolveGc at hchk; rw [List.all_eq_true] at hchk
  exact gc_isOkMiniTy_sound (hchk pt (gc_mem_matchingPolyTysFast hlow))

private def gc_listProductFast {α : Type _} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (gc_listProductFast xss).map (x :: ·)

def checkAllLoweredCalleesResolveToGc (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (tbl : MonoTables) (monoEnv : MonoEnv) (fp : MiniRust.LLBC.FnPtr) (expected : FnName) : Bool :=
  match fp.kind, fp.generics.constGenerics.mapM (gc_lowerConstSimple? 8) with
  | .Fun fid, some cArgs =>
    let tLists := gc_listProductFast (fp.generics.types.map (gc_matchingPolyTysFast krate bundle))
    let trLists := gc_listProductFast (fp.generics.traitRefs.map (gc_matchingTraitRefsFast krate bundle))
    (tLists.flatMap fun tArgs => trLists.map fun trArgs =>
      PolyCallee.Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }).all fun callee =>
      match resolveCalleeFull? X86_64 bundle monoEnv callee with
      | .ok (.mono key) => tbl.fnOfKey key == some expected
      | _ => false
  | _, _ => false

private theorem gc_checkTyListLowersAux_memFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {tys : List MiniRust.LLBC.Ty} {pts : List PolyTyId}
    (h : checkTyListLowersAux krate 8 bundle tys pts 64 = true) :
    pts ∈ gc_listProductFast (tys.map (gc_matchingPolyTysFast krate bundle)) := by
  induction tys generalizing pts with
  | nil =>
    cases pts with
    | nil => simp [gc_listProductFast]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases pts with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTyLowersAux krate 8 bundle t p 64 && checkTyListLowersAux krate 8 bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, gc_listProductFast, List.mem_flatMap, List.mem_map]
      exact ⟨p, gc_mem_matchingPolyTysFast h.1, ps, ih h.2, rfl⟩

private theorem gc_checkTraitRefListLowersAux_memFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {trs : List MiniRust.LLBC.TraitRef} {tids : List TraitRefId}
    (h : checkTraitRefListLowersAux krate 8 bundle trs tids 64 = true) :
    tids ∈ gc_listProductFast (trs.map (gc_matchingTraitRefsFast krate bundle)) := by
  induction trs generalizing tids with
  | nil =>
    cases tids with
    | nil => simp [gc_listProductFast]
    | cons => change false = true at h; cases h
  | cons t ts ih =>
    cases tids with
    | nil => change false = true at h; cases h
    | cons p ps =>
      change (checkTraitRefLowersAux krate 8 bundle t p 64 && checkTraitRefListLowersAux krate 8 bundle ts ps 64) = true at h
      simp only [Bool.and_eq_true] at h
      simp only [List.map_cons, gc_listProductFast, List.mem_flatMap, List.mem_map]
      exact ⟨p, gc_mem_matchingTraitRefsFast h.1, ps, ih h.2, rfl⟩

private theorem gc_checkConstListLowersAux_eqFast {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {cs : List MiniRust.LLBC.ConstExpr} {pcs cArgs : List PolyConst}
    (hmap : cs.mapM (gc_lowerConstSimple? 8) = some cArgs)
    (h : checkConstListLowersAux krate 8 bundle cs pcs 64 = true) :
    pcs = cArgs := by
  induction cs generalizing pcs cArgs with
  | nil =>
    cases pcs with
    | nil => simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at hmap; exact hmap
    | cons => change false = true at h; cases h
  | cons c cs ih =>
    cases pcs with
    | nil => change false = true at h; cases h
    | cons pc pcs' =>
      change (checkConstLowersAux krate 8 bundle c pc 64 && checkConstListLowersAux krate 8 bundle cs pcs' 64) = true at h
      simp only [Bool.and_eq_true] at h
      cases hc0 : gc_lowerConstSimple? 8 c with
      | none => simp [List.mapM_cons, hc0, bind, Option.bind] at hmap
      | some c0 =>
        cases hcs0 : cs.mapM (gc_lowerConstSimple? 8) with
        | none => simp [List.mapM_cons, hc0, hcs0, bind, Option.bind] at hmap
        | some cs0 =>
          simp only [List.mapM_cons, hc0, hcs0, bind, Option.bind, Pure.pure, Option.some.injEq] at hmap
          subst hmap
          have hpc : pc = c0 := by
            unfold gc_lowerConstSimple? at hc0
            cases hck : c.kind <;> rw [hck] at hc0 <;> try cases hc0
            · exact gc_constLowers_bool (show ConstLowers krate 8 bundle { kind := .Bool _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
            · exact gc_constLowers_int (show ConstLowers krate 8 bundle { kind := .Integer _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
            · exact gc_constLowers_var (show ConstLowers krate 8 bundle { kind := .Var _, ty := c.ty } pc by
                rcases c with ⟨ck, cty⟩; dsimp only at hck; subst hck; exact h.1)
          rw [hpc, ih hcs0 h.2]

theorem gc_regularDirectCall_of_checkGc
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    (ctx : AstFunCtx X86_64 GF pc0 sem)
    {fp : MiniRust.LLBC.FnPtr} {calleeName : FnName}
    (hchk : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle ctx.tbl ctx.κ.monoEnv fp calleeName = true) :
    RegularDirectCall ctx fp := by
  rcases fp with ⟨fk, fg⟩
  cases fk with
  | Fun _ => exact regularDirectCall_of_funId ctx
  | _ => unfold checkAllLoweredCalleesResolveToGc at hchk; cases hchk

theorem gc_calleeInst_of_fnPtrGc {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {monoEnv : MonoEnv}
    {fp : MiniRust.LLBC.FnPtr} {expected fnName : FnName} {callee : PolyCallee}
    (hchk : checkAllLoweredCalleesResolveToGc krate bundle tbl monoEnv fp expected = true)
    (hfp : FnPtrLowers krate 8 bundle fp callee)
    (hci : CalleeInst X86_64 bundle prog tbl monoEnv callee (some fnName)) :
    fnName = expected := by
  unfold checkAllLoweredCalleesResolveToGc at hchk
  rcases fp with ⟨fk, fg⟩
  cases fk with
  | Fun fid =>
    cases hm : fg.constGenerics.mapM (gc_lowerConstSimple? 8) with
    | none => simp [hm] at hchk
    | some cArgs =>
      simp only [hm] at hchk
      rw [List.all_eq_true] at hchk
      unfold FnPtrLowers checkFnPtrLowers at hfp
      cases callee with
      | Fun fr =>
        rcases fr with ⟨fid', ta, ca, tra⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp
        rcases hfp with ⟨⟨⟨rfl, hta⟩, hca⟩, htra⟩
        have hca_eq := gc_checkConstListLowersAux_eqFast hm hca; subst ca
        have hmem : PolyCallee.Fun { funId := fid, typeArgs := ta, constArgs := cArgs, traitRefs := tra } ∈
            (gc_listProductFast (fg.types.map (gc_matchingPolyTysFast krate bundle))).flatMap (fun tArgs =>
              (gc_listProductFast (fg.traitRefs.map (gc_matchingTraitRefsFast krate bundle))).map fun trArgs =>
                PolyCallee.Fun { funId := fid, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) :=
          List.mem_flatMap.mpr ⟨ta, gc_checkTyListLowersAux_memFast hta,
            List.mem_map.mpr ⟨tra, gc_checkTraitRefListLowersAux_memFast htra, rfl⟩⟩
        have h1 := hchk _ hmem
        cases hr : resolveCalleeFull? X86_64 bundle monoEnv (.Fun { funId := fid, typeArgs := ta, constArgs := cArgs, traitRefs := tra }) with
        | error _ => rw [hr] at h1; cases h1
        | ok rc =>
          rw [hr] at h1; cases rc <;> try (cases h1; done)
          dsimp only at h1; rw [beq_iff_eq] at h1; cases hci <;> simp_all
      | _ => cases hfp
  | _ => cases hchk

def isSharedRefPolyTyLowering (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (pointeeLlbcTy : MiniRust.LLBC.Ty) (ptrTy : PolyTyId) : Bool :=
  match (bundle.polyTypes[ptrTy]? : Option PolyTyDef) with
  | some (.Ref m pt) => m == .Immutable && checkTyLowers krate 8 bundle pointeeLlbcTy pt
  | _ => false

def checkAllMatchingSharedRefPolyTysResolveGc (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (pointeeLlbcTy : MiniRust.LLBC.Ty) (expectedRefTy : MiniRust.Ty) : Bool :=
  (gcMainCollectIdx (fun | .Ref .Immutable pt => checkTyLowers krate 8 bundle pointeeLlbcTy pt | _ => false)
    0 bundle.polyTypes.toList).all fun ptrTy =>
    gc_isOkMiniTy (resolvePolyTy? X86_64 bundle env ptrTy) expectedRefTy

private theorem gc_resolveSharedRef_of_check {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {pointeeLlbcTy : MiniRust.LLBC.Ty} {expectedRefTy : MiniRust.Ty} {ptrTy : PolyTyId}
    (hchk : checkAllMatchingSharedRefPolyTysResolveGc krate bundle env pointeeLlbcTy expectedRefTy = true)
    (href : isSharedRefPolyTyLowering krate bundle pointeeLlbcTy ptrTy = true) :
    resolvePolyTy? X86_64 bundle env ptrTy = .ok expectedRefTy := by
  unfold checkAllMatchingSharedRefPolyTysResolveGc at hchk
  unfold isSharedRefPolyTyLowering at href
  rw [List.all_eq_true] at hchk
  cases hgp : bundle.polyTypes[ptrTy]? with
  | none => rw [hgp] at href; cases href
  | some pd =>
    rw [hgp] at href
    let f : PolyTyDef → Bool := fun | .Ref .Immutable pt => checkTyLowers krate 8 bundle pointeeLlbcTy pt | _ => false
    have hflt : f pd = true := by
      cases pd <;> try (cases href; done)
      rename_i m pt; cases m <;> simp_all [f]
    exact gc_isOkMiniTy_sound (hchk ptrTy (gcMain_mem_collectIdx hgp hflt))

private theorem gc_rvalLowers_refLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {sty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle (.Ref { kind := .Local src, ty := sty } .Shared) dty mR) :
    ∃ ptrTy, mR = .AddrOf (.Local src) ptrTy ∧ isSharedRefPolyTyLowering krate bundle sty ptrTy = true := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR <;> try (cases hrl; done)
  next target ptrTy =>
    simp only [Bool.and_eq_true] at hrl
    rw [gc_placeLowers_local hrl.1]
    exact ⟨ptrTy, rfl, hrl.2⟩

private theorem gc_rvalLowers_refDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {rty sty dty : MiniRust.LLBC.Ty} {mR : PolyValueExpr}
    (hrl : RvalueLowers krate 8 bundle
      (.Ref { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } .Shared) dty mR) :
    ∃ pt_s ptrTy, mR = .AddrOf (.Deref (.Load (.Local src)) pt_s) ptrTy ∧
      TyLowers krate 8 bundle sty pt_s ∧ isSharedRefPolyTyLowering krate bundle sty ptrTy = true := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR <;> try (cases hrl; done)
  next target ptrTy =>
    simp only [Bool.and_eq_true] at hrl
    rcases hrl with ⟨hpl, href⟩
    dsimp only [PlaceLowers, checkPlaceLowers] at hpl; unfold checkPlaceLowersAux at hpl
    cases target <;> try (dsimp only at hpl; simp at hpl; done)
    next mOp pt_s =>
      cases mOp <;> try (dsimp only at hpl; simp at hpl; done)
      next mLoc =>
        dsimp only at hpl; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl
        rw [gc_placeLowersAux_local hpl.1]
        exact ⟨pt_s, ptrTy, rfl, hpl.2, href⟩

private theorem gc_valueInst_addrOfLocal {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {src : Nat} {ptrTy : PolyTyId} {pi : PointeeInfo} {mmR : ValueExpr}
    (hr : resolvePolyTy? X86_64 bundle env ptrTy = .ok (.Ptr (.Ref .Immutable pi)))
    (hvi : ValueInst X86_64 bundle prog tbl env (.AddrOf (.Local src) ptrTy) mmR) :
    mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pi) := by
  cases hvi with
  | addrOf _ _ mT pt hpi hrP =>
    rw [hr] at hrP; injection hrP with h1; injection h1 with h2; subst h2
    rw [gc_placeInst_local hpi]

def checkAllMatchingPolyTysResolveAllowPoGc (krate : MiniRust.LLBC.Crate) (bundle : PolyBundle)
    (env : MonoEnv) (ty : MiniRust.LLBC.Ty) (expectedTy : MiniRust.Ty) : Bool :=
  (gc_matchingPolyTysFast krate bundle ty).all fun pt =>
    gc_isOkMiniTy ((resolvePoly? X86_64 bundle env pt true).map (·.ty)) expectedTy &&
    gc_isOkMiniTy (resolvePolyTy? X86_64 bundle env pt) expectedTy

private theorem gc_valueInst_addrOfDerefLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {prog : Program} {tbl : MonoTables} {env : MonoEnv}
    {src : Nat} {sty : MiniRust.LLBC.Ty} {pt_s ptrTy : PolyTyId} {valTy : MiniRust.Ty} {pi : PointeeInfo} {mmR : ValueExpr}
    (hchk_s : checkAllMatchingPolyTysResolveAllowPoGc krate bundle env sty valTy = true)
    (hty_s : TyLowers krate 8 bundle sty pt_s)
    (hr_p : resolvePolyTy? X86_64 bundle env ptrTy = .ok (.Ptr (.Ref .Immutable pi)))
    (hvi : ValueInst X86_64 bundle prog tbl env (.AddrOf (.Deref (.Load (.Local src)) pt_s) ptrTy) mmR) :
    mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) valTy) (.Ref .Immutable pi) := by
  unfold checkAllMatchingPolyTysResolveAllowPoGc at hchk_s
  rw [List.all_eq_true] at hchk_s
  obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp (hchk_s pt_s (gc_mem_matchingPolyTysFast hty_s))
  have heq1 := gc_isOkMiniTy_sound hb1
  have heq2 := gc_isOkMiniTy_sound hb2
  cases hvi with
  | addrOf _ _ mT pt hpi hrP =>
    rw [hr_p] at hrP; injection hrP with h1; injection h1 with h2; subst h2
    cases hpi with
    | deref _ _ mOp mTy hvl hrD =>
      have hmTy : mTy = valTy := by
        split at hrD
        · exact Except.ok.inj (hrD.symm.trans heq1)
        · exact Except.ok.inj (hrD.symm.trans heq2)
      subst hmTy; rw [gc_valueInst_loadLocal hvl]

private theorem gc_resolveUsizePolyTy {bundle : PolyBundle} {env : MonoEnv} {pt : PolyTyId}
    (h : isUsizePolyTy 8 bundle pt = true) :
    resolvePolyTy? X86_64 bundle env pt = .ok gcU64Ty := by
  unfold isUsizePolyTy at h
  cases hg : (bundle.polyTypes[pt]? : Option PolyTyDef) with
  | none => rw [hg] at h; cases h
  | some pd =>
    rw [hg] at h; cases pd <;> try (cases h; done)
    next it =>
      have hit : it = gcU64Int := beq_iff_eq.mp h; subst hit
      obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hg
      unfold resolvePolyTy? MiniRust.Poly.resolvePoly? getPolyTy?
      simp [hlt, hget, Pure.pure, Except.pure]; rfl

private theorem gc_resolveVTablePtrPolyTy {bundle : PolyBundle} {env : MonoEnv} {tid : Nat} {pt : PolyTyId}
    (h : isVTablePtrPolyTy bundle tid pt = true) :
    resolvePolyTy? X86_64 bundle env pt = .ok (.Ptr (.VTablePtr ⟨mkName tid⟩)) := by
  unfold isVTablePtrPolyTy at h
  cases hg : (bundle.polyTypes[pt]? : Option PolyTyDef) with
  | none => rw [hg] at h; cases h
  | some pd =>
    rw [hg] at h; cases pd <;> try (cases h; done)
    next tid' =>
      have htid : tid' = tid := beq_iff_eq.mp h; subst htid
      obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hg
      unfold resolvePolyTy? MiniRust.Poly.resolvePoly? getPolyTy?
      simp [hlt, hget, Pure.pure, Except.pure]; rfl

private theorem gc_rvalLowers_unsizeLength {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {srcTy castTy destTy cty : MiniRust.LLBC.Ty} {n : Int} {mR : PolyValueExpr}
    (hnw_s : needsRawPtrWrap krate srcTy = false)
    (hnw_d : needsRawPtrWrap krate destTy = false)
    (hrl : RvalueLowers krate 8 bundle
      (.UnaryOp (.Cast (.Unsize castTy (.Length { kind := .Integer { value := n, ty := .Unsigned .Usize }, ty := cty }) []))
        (.Move { kind := .Local src, ty := srcTy })) destTy mR) :
    ∃ tgt usizeId,
      mR = .BinOp (.ConstructWidePointer tgt false) (.UnOp .GetThinPointer (.Load (.Local src)))
             (.Constant (.Int n gcU64Int) usizeId) ∧
      TyLowers krate 8 bundle destTy tgt ∧
      isUsizePolyTy 8 bundle usizeId = true := by
  dsimp only [RvalueLowers, checkRvalueLowers, checkCastLowers, operandTy] at hrl
  simp only [Bool.and_eq_true] at hrl
  have hul := hrl.2; unfold checkUnsizeLeafLowers at hul
  simp only [hnw_d, hnw_s, Bool.not_false, ↓reduceIte] at hul
  cases mR <;> try (cases hul; done)
  next bOp thin metaVal =>
    cases bOp <;> try (cases hul; done)
    next tgt fromU =>
      cases fromU <;> try (cases hul; done)
      dsimp only at hul
      cases thin <;> try (simp [Bool.and_false] at hul; done)
      next uOp inner =>
        cases uOp <;> try (simp [Bool.and_false] at hul; done)
        cases metaVal <;> try (simp [Bool.and_false] at hul; done)
        next pc usizeId =>
          dsimp only at hul; simp only [Bool.and_eq_true] at hul
          rcases hul with ⟨⟨htgt, hop⟩, husz, hcl⟩
          rw [gc_opLowers_moveLocal hop, gc_constLowers_int hcl]
          exact ⟨tgt, usizeId, rfl, htgt, husz⟩

private theorem gc_rvalLowers_unsizeVTable0 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src gid tid : Nat} {srcTy castTy destTy : MiniRust.LLBC.Ty}
    {tr : MiniRust.LLBC.TraitRef} {vtc : MiniRust.LLBC.ConstExpr} {mR : PolyValueExpr}
    (hnw_s : needsRawPtrWrap krate srcTy = false)
    (hnw_d : needsRawPtrWrap krate destTy = false)
    (htid : tr.traitDeclId = tid)
    (hvtc : (unwrapConstCast vtc).kind = .RefGlobal gid { regions := [], types := [], constGenerics := [], traitRefs := [] })
    (hrl : RvalueLowers krate 8 bundle
      (.UnaryOp (.Cast (.Unsize castTy (.VTable tr vtc) []))
        (.Move { kind := .Local src, ty := srcTy })) destTy mR) :
    ∃ tgt metaTyId,
      mR = .BinOp (.ConstructWidePointer tgt false) (.UnOp .GetThinPointer (.Load (.Local src)))
             (.Constant (.VTablePtr gid tid [] [] []) metaTyId) ∧
      TyLowers krate 8 bundle destTy tgt ∧
      isVTablePtrPolyTy bundle tid metaTyId = true := by
  dsimp only [RvalueLowers, checkRvalueLowers, checkCastLowers, operandTy] at hrl
  simp only [Bool.and_eq_true] at hrl
  have hul := hrl.2; unfold checkUnsizeLeafLowers at hul
  simp only [hnw_d, hnw_s, Bool.not_false, ↓reduceIte] at hul
  cases mR <;> try (cases hul; done)
  next bOp thin metaVal =>
    cases bOp <;> try (cases hul; done)
    next tgt fromU =>
      cases fromU <;> try (cases hul; done)
      dsimp only at hul
      cases thin <;> try (simp [Bool.and_false] at hul; done)
      next uOp inner =>
        cases uOp <;> try (simp [Bool.and_false] at hul; done)
        cases metaVal <;> try (simp [Bool.and_false] at hul; done)
        next pc metaTyId =>
          cases pc with
          | VTablePtr mgid mtid tA cA trA =>
            dsimp only at hul; rw [hvtc, htid] at hul; dsimp only at hul
            simp only [Bool.and_eq_true, beq_iff_eq] at hul
            rcases hul with ⟨⟨htgt, hop⟩, ⟨rfl, hvtTy⟩, ⟨⟨rfl, htA⟩, hcA⟩, htrA⟩
            cases tA with | cons => cases htA | nil =>
            cases cA with | cons => cases hcA | nil =>
            cases trA with | cons => cases htrA | nil =>
            rw [gc_opLowers_moveLocal hop]
            exact ⟨tgt, metaTyId, rfl, htgt, hvtTy⟩
          | TraitVTablePtr _ _ =>
            dsimp only at hul; rw [hvtc] at hul; simp [Bool.and_false] at hul
          | _ =>
            dsimp only at hul; simp [Bool.and_false] at hul

private theorem gc_valueInst_unsizeSlice {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {tgt usizeId : PolyTyId} {src : Nat} {n : Int} {pt : PtrType} {mmR : ValueExpr}
    (hr_t : resolvePolyTy? X86_64 bundle env tgt = .ok (.Ptr pt))
    (hr_u : resolvePolyTy? X86_64 bundle env usizeId = .ok gcU64Ty)
    (hvi : ValueInst X86_64 bundle prog tbl env
      (.BinOp (.ConstructWidePointer tgt false) (.UnOp .GetThinPointer (.Load (.Local src)))
        (.Constant (.Int n gcU64Int) usizeId)) mmR) :
    mmR = .BinOp (.ConstructWidePointer pt)
      (.UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)))
      (.Constant (.Int n) gcU64Ty) := by
  cases hvi with
  | binOp _ _ _ mL mR' _ hvl hvr hlow =>
    rw [gc_valueInst_constInt hr_u rfl hvr] at hlow
    have hmL : mL = .UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)) := by
      cases hvl with | unOp _ _ _ _ hvOp hlowU => rw [gc_valueInst_loadLocal hvOp] at hlowU; injection hlowU with hu; exact hu.symm
    subst hmL; unfold lowerBinOpExpr? at hlow; dsimp only at hlow; rw [hr_t] at hlow
    simp only [Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    exact hlow.symm

private theorem gc_valueInst_unsizeVTable0 {bundle : PolyBundle} {prog : Program} {tbl : MonoTables}
    {tgt metaTyId : PolyTyId} {src gid tid : Nat} {vtName : VTableName} {pt : PtrType} {mmR : ValueExpr}
    (hr_t : resolvePolyTy? X86_64 bundle emptyMonoEnv tgt = .ok (.Ptr pt))
    (hr_m : resolvePolyTy? X86_64 bundle emptyMonoEnv metaTyId = .ok (.Ptr (.VTablePtr ⟨mkName tid⟩)))
    (hvt_tbl : ∀ vtEnv : MonoEnv,
      vtEnv.tyArgs = [] → vtEnv.constArgs = [] → vtEnv.traitArgs = [] →
      tbl.vtOfKey { globalId := gid, env := vtEnv } = some vtName)
    (hvi : ValueInst X86_64 bundle prog tbl emptyMonoEnv
      (.BinOp (.ConstructWidePointer tgt false) (.UnOp .GetThinPointer (.Load (.Local src)))
        (.Constant (.VTablePtr gid tid [] [] []) metaTyId)) mmR) :
    mmR = .BinOp (.ConstructWidePointer pt)
      (.UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)))
      (.Constant (.VTablePointer vtName) (.Ptr (.VTablePtr ⟨mkName tid⟩))) := by
  cases hvi with
  | binOp _ _ _ mL mR' _ hvl hvr hlow =>
    have hmL : mL = .UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)) := by
      cases hvl with | unOp _ _ _ _ hvOp hlowU => rw [gc_valueInst_loadLocal hvOp] at hlowU; injection hlowU with hu; exact hu.symm
    subst hmL
    have hmR' : mR' = .Constant (.VTablePointer vtName) (.Ptr (.VTablePtr ⟨mkName tid⟩)) := by
      cases hvr with
      | constant _ _ mTy _ hrM _ hci =>
        rw [hr_m] at hrM; injection hrM with hm; subst hm
        cases hci with
        | vtablePtr _ _ _ _ _ vtEnv _ vtN _ hvtEnv hvtK _ =>
          rcases hvtEnv with ⟨rTys, mCs, rTrs, htM, hcM, htrM, heT, heC, heTr⟩
          simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at htM hcM; subst htM hcM
          have hrTrs : rTrs = [] := by
            rcases htrM with h1 | ⟨_, h2⟩
            · simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h1; exact h1.symm
            · unfold resolveTraitRefsWithParents? at h2
              dsimp only [List.mapM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.map] at h2
              injection h2 with h2'; exact (Prod.mk.inj h2').1.symm
          subst hrTrs; rw [hvt_tbl vtEnv heT heC heTr] at hvtK; injection hvtK with hvn; subst hvn; rfl
    subst hmR'; unfold lowerBinOpExpr? at hlow; dsimp only at hlow; rw [hr_t] at hlow
    simp only [Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
    exact hlow.symm

private theorem gc_callArgsLowers_1constInt {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {v : Int} {cty : MiniRust.LLBC.Ty} {cargs : List PolyArgumentExpr}
    (hc : CallArgsLowers krate 8 bundle
      [.Const { kind := .Integer { value := v, ty := .Unsigned .U64 }, ty := cty }] cargs) :
    ∃ pt_c, cargs = [.ByValue (.Constant (.Int v gcU64Int) pt_c)] ∧ TyLowers krate 8 bundle cty pt_c := by
  rcases cargs with _ | ⟨ca1, _ | _⟩
  · cases hc
  · cases ca1 with
    | InPlace _ => dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hc; cases hc
    | ByValue pv1 =>
      dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hc; simp only [Bool.and_true] at hc
      obtain ⟨pt_c, rfl, hty_c⟩ := gc_opLowers_constInt hc; exact ⟨pt_c, rfl, hty_c⟩
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc

private theorem gc_callArgsLowers_1moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {src : Nat} {sty : MiniRust.LLBC.Ty} {cargs : List PolyArgumentExpr}
    (hc : CallArgsLowers krate 8 bundle [.Move { kind := .Local src, ty := sty }] cargs) :
    cargs = [.InPlace (.Local src)] := by
  rcases cargs with _ | ⟨ca1, _ | _⟩
  · cases hc
  · cases ca1 with
    | InPlace mp =>
      dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hc
      simp only [Bool.and_eq_true, Bool.and_true] at hc
      exact congrArg (fun x => [PolyArgumentExpr.InPlace x]) (gc_placeLowers_local hc.2)
    | ByValue _ =>
      dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers, packedSubsliceInfoAny?] at hc; cases hc
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc

private theorem gc_callArgsLowers_2moveLocal {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {s1 s2 : Nat} {t1 t2 : MiniRust.LLBC.Ty} {cargs : List PolyArgumentExpr}
    (hc : CallArgsLowers krate 8 bundle
      [.Move { kind := .Local s1, ty := t1 }, .Move { kind := .Local s2, ty := t2 }] cargs) :
    cargs = [.InPlace (.Local s1), .InPlace (.Local s2)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩
  · cases hc
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_eq_true, Bool.and_true] at hc
    rcases hc with ⟨hc1, hc2⟩
    have h1 : ca1 = .InPlace (.Local s1) := by
      cases ca1 with
      | InPlace mp => dsimp only [checkCallArgLowers] at hc1; simp only [Bool.and_eq_true] at hc1; exact congrArg PolyArgumentExpr.InPlace (gc_placeLowers_local hc1.2)
      | ByValue _ => dsimp only [checkCallArgLowers, packedSubsliceInfoAny?] at hc1; cases hc1
    have h2 : ca2 = .InPlace (.Local s2) := by
      cases ca2 with
      | InPlace mp => dsimp only [checkCallArgLowers] at hc2; simp only [Bool.and_eq_true] at hc2; exact congrArg PolyArgumentExpr.InPlace (gc_placeLowers_local hc2.2)
      | ByValue _ => dsimp only [checkCallArgLowers, packedSubsliceInfoAny?] at hc2; cases hc2
    rw [h1, h2]
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hc; simp only [Bool.and_false] at hc; cases hc

end MainCtxAndLowers

/-! ## Section 2: Reusable Structured LLBC AST (`LAstWP`) Step Combinators for `main` -/

section MainAstSteppers

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

theorem gcMain_arr3U64_wf (prog : Program) : gcArr3U64Ty.Wf X86_64 prog := by
  unfold MiniRust.Ty.Wf gcArr3U64Ty gcU64Ty gcU64Int; cbv

theorem gcMain_arr2NonZero_layout :
    (MiniRust.Ty.Array gcNonZeroU64Ty 2).layout? X86_64 = some (.Sized gcSz16 gcAl8) := by
  rw [gcNonZeroU64Ty_eq]; decide

theorem gcMain_arr2NonZero_wf (prog : Program) :
    (MiniRust.Ty.Array gcNonZeroU64Ty 2).Wf X86_64 prog := by
  rw [gcNonZeroU64Ty_eq]; unfold MiniRust.Ty.Wf gcNonZeroInnerU64Ty gcNonZeroPrimU64Ty gcU64Ty gcU64Int; cbv

theorem gcMain_arr2NonZero_noSafePtrs :
    (MiniRust.Ty.Array gcNonZeroU64Ty 2).hasNoSafePtrs = true := by
  simp [MiniRust.Ty.hasNoSafePtrs, gc_nonZeroU64_noSafePtrs]

theorem gcMain_refShrArr3U64_wf (prog : Program) : gcRefShrArr3U64Ty.Wf X86_64 prog := by
  unfold MiniRust.Ty.Wf gcRefShrArr3U64Ty MiniRust.Ty.checkWf PtrType.checkWf gcArr3U64Pointee
    PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf Target.validSize; rfl

theorem gcMain_refShrSliceU64_wf (prog : Program) : gcRefShrSliceU64Ty.Wf X86_64 prog := by
  unfold MiniRust.Ty.Wf gcRefShrSliceU64Ty MiniRust.Ty.checkWf PtrType.checkWf gcSliceU64Pointee
    PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

theorem gcMain_computeSize_sliceU64_3 (env : GlobalEnv (BasicMem X86_64)) :
    env.computeSize gcSliceU64Pointee.layout (some (.ElementCount 3)) = .ret gcSz24 := rfl

omit [LLBCBaseGS GF] in
theorem gcMain_iwp_checkValueDeref_ptr_sliceU64_3
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (thinPtr : MrThinPtr) (dq : DFrac) (v0 v1 v2 : MrValue) :
    let widePtr := thinPtr.widen (some (.ElementCount 3))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(live_typed_slice_pts X86_64 env pl dq [v0, v1, v2] gcU64Ty ∗ live_place_inbounds X86_64 pl gcSz24) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr widePtr) gcRefShrSliceU64Ty).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun _ => iprop(live_typed_slice_pts X86_64 env pl dq [v0, v1, v2] gcU64Ty ∗ live_place_inbounds X86_64 pl gcSz24) }} := by
  intro widePtr pl; unfold gcRefShrSliceU64Ty
  apply iwp_checkValueDerefLang_ptr (threadWP env TermPost) NoErrPost tid env widePtr (.Ref .Immutable gcSliceU64Pointee)
  iintro ⟨Hsl0, #Hinb0⟩
  ihave Hchk := iwp_checkPtrDerefLang_slice_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    env pl dq [v0, v1, v2] gcU64Ty gcSz8 gcAl8 (.Ref .Immutable gcSliceU64Pointee) gcSliceU64Pointee
    rfl (gcMain_computeSize_sliceU64_3 env) gc_u64_layout $$ [Hsl0]
  · isplitl [Hsl0]; { iexact Hsl0 }; dsimp only [gcSz24, gcSz8]; iexact Hinb0
  iapply wpi_wand $$ Hchk; iintro %_ Hsl1; iframe Hsl1 Hinb0

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem gcMain_heapPlace_inbounds8 (aid : AllocId) (ptr : MrThinPtr) (hp : ptr.provenance = some (aid, ())) :
    alloc_info (T := X86_64) aid .Heap ptr.addr gcSz8 gcAl8 ⊢@{IProp GF}
      live_place_inbounds X86_64 { ptr := ptr.widen none, aligned := true } gcSz8 := by
  iintro #Hi; unfold live_place_inbounds; simp only [(by decide : ¬(gcSz8.bytesNat = 0)), ↓reduceIte]
  iexists aid, .Heap, ptr.addr, gcSz8, gcAl8
  isplitr
  · ipureintro
    refine ⟨hp, ?_, ?_⟩
    · dsimp only [ThinPointer.widen]; rw [Int.sub_self]; decide
    · dsimp only [ThinPointer.widen, gcSz8, Size.bytes]; rw [Int.sub_self]; decide
  iexact Hi

theorem gcMain_finish_noSafe_retag
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dstTy : MiniRust.Ty} {sz : Specr.Size} {al : Specr.Align}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some dstTy)
    {condB : Bool} {v : MrValue}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st_th : Thread (BasicMem X86_64)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st_th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d : AllocId) (ba_d : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d sz al -∗
    (live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
      ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
    (if condB = true then
      iprop(live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
        (∀ thV mmDestV,
          ⌜Thread.SameRuntime st_th thV ∧
            PlaceInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv (.Local dst) mmDestV⌝ -∗
          LPlaceWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask thV mmDestV
            (fun p' ty' => iprop(⌜p' = stackPlace id_d ba_d ∧ ty' = dstTy⌝ ∗
              live_place_pts X86_64 pc0.env p' (.own 1) v ty' ∗
              (live_place_pts X86_64 pc0.env p' (.own 1) v ty' -∗
                ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
                  LAstWP ctx ci TermPost ci.entryMask rest post st')))) ∧
        (∀ lid lty,
          ⌜(PolyPlaceExpr.Local dst : PolyPlaceExpr) = .Local lid ∧
            ctx.mfn.locals.get ⟨mkName lid⟩ = some lty ∧ (!tyHasSafePtr lty) = true⌝ -∗
          ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
            LAstWP ctx ci TermPost ci.entryMask rest post st'))
    else
      iprop(live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v dstTy -∗
        ∀ st' : AstState X86_64 ctx ci rest, ⌜Thread.SameRuntime st_th st'.th⌝ -∗
          LAstWP ctx ci TermPost ci.entryMask rest post st')) := by
  intro pc0 ctx; iintro #Hinfo_d Hk
  cases condB <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iexact Hk
  · iintro Hp_d; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d dstTy sz al (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d dstTy sz al (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; iexact Hk
    · iintro %_ %_ %_ %st' %hsr'; iapply Hk $$ Hp_d %st' []; ipureintro; exact hsr'

theorem gcMain_step_assign_bool (isLive : Bool)
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {b : Bool} {cty : MiniRust.LLBC.Ty} {withRetag : Bool}
    (hres_b : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv cty .Bool = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := .Scalar .Bool }
        (.Use (.Const { kind := .Bool b, ty := cty }) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_d : AllocId) (ba_d : Address) (v_old : MrValue) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    localPlace X86_64 fr dst id_d ba_d .Bool gcSz1 gcAl1 -∗
    (cond isLive (live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v_old .Bool)
      (live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) .Bool)) -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Bool b) .Bool -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hlp_d Hdst Hk
  cases isLive
  · irevert Hdst; dsimp only [cond]; iintro Hdst
    iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
    rw [gc_placeLowers_local hpl] at hpi; rw [gc_placeInst_local hpi]
    obtain ⟨pt_b, rfl, hty_b⟩ := gc_opLowers_constBool hrl
    rw [gc_valueInst_constBool (resolvePolyTy_of_tyLowers_checkGc hres_b hty_b) hvi]
    ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d .Bool gcSz1 gcAl1 hcur $$ Hlp_d
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hpl_d
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    ihave Hcb := lval_const_bool ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th b .Bool $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hcb
    iintro %vb %tyb ⟨%hvb, %htyb⟩; subst hvb htyb
    isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_bool_wf _, gc_bool_noSafePtrs⟩)
    isplitl [Hdst]; · iexact Hdst
    isplitr; · (unfold val_valid; itrivial)
    dsimp only [rvalueNeedsRetag, tyDefinitelyNoRetag]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iexact Hk
  · irevert Hdst; dsimp only [cond]; iintro Hdst
    iapply (last_assign_noSafePtrs_live' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
    iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
    rw [gc_placeLowers_local hpl] at hpi; rw [gc_placeInst_local hpi]
    obtain ⟨pt_b, rfl, hty_b⟩ := gc_opLowers_constBool hrl
    rw [gc_valueInst_constBool (resolvePolyTy_of_tyLowers_checkGc hres_b hty_b) hvi]
    ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d .Bool gcSz1 gcAl1 hcur $$ Hlp_d
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hpl_d
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    ihave Hcb := lval_const_bool ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th b .Bool $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hk] Hcb
    iintro %vb %tyb ⟨%hvb, %htyb⟩; subst hvb htyb
    iexists v_old
    isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_bool_wf _, gc_bool_noSafePtrs⟩)
    isplitl [Hdst]; · iexact Hdst
    isplitr; · (unfold val_valid; itrivial)
    dsimp only [rvalueNeedsRetag, tyDefinitelyNoRetag]; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iexact Hk

theorem gcMain_step_assign_unit
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcUnitTy)
    (hnn : isNonNullRef containersCrate ref = false)
    (hbox : (isLoweredBoxTy containersCrate dty || isDynMetadataTy containersCrate dty) = false)
    (hres : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv dty gcUnitTy = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty } (.Aggregate (.Adt ref none none) []) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d : AllocId) (ba_d : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz0 gcAl1 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcUnitTy -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) unitValue gcUnitTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hinfo_d Hun_d Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcUnitTy gcSz0 gcAl1 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (Bool.or_eq_false_iff.mp hbox).1⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD := gc_placeLowers_local hpl; subst hmD; rw [gc_placeInst_local hpi]
  obtain ⟨pt_u, rfl, hty_u⟩ := gc_rvalLowers_unitTuple hnn hbox hrl
  rw [gc_valueInst_tuple0 (resolvePolyTy_of_tyLowers_checkGc hres hty_u) hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcUnitTy gcSz0 gcAl1 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Htup : ⊢@{IProp GF} LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
      (.Tuple [] gcUnitTy) (fun vr tyr => iprop(⌜vr = unitValue ∧ tyr = gcUnitTy⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th [] gcUnitTy _ iprop(emp) ?_
    iintro _
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vals %hvals; subst hvals; ipureintro; exact ⟨rfl, rfl⟩
  ihave Ht := Htup
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Ht
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_unit_wf _, gc_unit_noSafePtrs⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (unfold val_valid gcUnitTy MiniRust.unitTy unitValue tuple_fields_valid; isplitr; { ipureintro; rfl }; itrivial)
  iapply (gcMain_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d Hk

theorem gcMain_step_assign_struct_u64
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {ref : MiniRust.LLBC.TypeDeclRef} {v : UInt64} {iv : Int}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcStructU64Ty)
    (hnn : isNonNullRef containersCrate ref = false)
    (hbox : (isLoweredBoxTy containersCrate dty || isDynMetadataTy containersCrate dty) = false)
    (hres_s : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv dty gcStructU64Ty = true)
    (hres_c : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv cty gcU64Ty = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Aggregate (.Adt ref none none)
          [.Const { kind := .Integer { value := iv, ty := .Unsigned .U64 }, ty := cty }]) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d : AllocId) (ba_d : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hiv : iv = Int.ofNat v.toNat := by rfl) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcStructU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Tuple [.Int (Int.ofNat v.toNat)]) gcStructU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hiv; intro pc0 ctx; iintro #Hinfo_d Hun_d Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcStructU64Ty gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (Bool.or_eq_false_iff.mp hbox).1⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD := gc_placeLowers_local hpl; subst hmD; rw [gc_placeInst_local hpi]
  obtain ⟨pt_s, pt_c, rfl, hty_s, hty_c⟩ := gc_rvalLowers_struct1Const hnn hbox hrl
  rw [gc_valueInst_tuple1ConstInt (resolvePolyTy_of_tyLowers_checkGc hres_s hty_s)
    (resolvePolyTy_of_tyLowers_checkGc hres_c hty_c) hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcStructU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Htup : ⊢@{IProp GF} LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
      (.Tuple [.Constant (.Int (Int.ofNat v.toNat)) gcU64Ty] gcStructU64Ty)
      (fun vr tyr => iprop(⌜vr = .Tuple [.Int (Int.ofNat v.toNat)] ∧ tyr = gcStructU64Ty⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ gcStructU64Ty _ iprop(emp) ?_
    refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ [] _ iprop(emp) ?_
    iintro _
    ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat v.toNat) gcU64Ty $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc
    iintro %vc %tc ⟨%hvc, %htc⟩; subst hvc htc
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th $$ []; · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vs %hvs; subst hvs; ipureintro; exact ⟨rfl, rfl⟩
  ihave Ht := Htup
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Ht
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gc_structU64_wf _, gc_structU64_noSafePtrs⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · unfold val_valid gcStructU64Ty tuple_fields_valid
    isplitr; · (ipureintro; rfl)
    isplitr; · iapply (gc_u64_val_valid pc0.env v)
    unfold tuple_fields_valid; itrivial
  iapply (gcMain_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d Hk

theorem gcMain_step_assign_arr3_u64
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty ety cty : MiniRust.LLBC.Ty} {cg : MiniRust.LLBC.ConstExpr} {v0 v1 v2 : UInt64} {iv0 iv1 iv2 : Int}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcArr3U64Ty)
    (hres_a : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv dty gcArr3U64Ty = true)
    (hres_c : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv cty gcU64Ty = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Aggregate (.Array ety cg)
          [.Const { kind := .Integer { value := iv0, ty := .Unsigned .U64 }, ty := cty },
           .Const { kind := .Integer { value := iv1, ty := .Unsigned .U64 }, ty := cty },
           .Const { kind := .Integer { value := iv2, ty := .Unsigned .U64 }, ty := cty }]) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d : AllocId) (ba_d : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hiv0 : iv0 = Int.ofNat v0.toNat := by rfl)
    (hiv1 : iv1 = Int.ofNat v1.toNat := by rfl)
    (hiv2 : iv2 = Int.ofNat v2.toNat := by rfl) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz24 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcArr3U64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1)
        (.Tuple [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)]) gcArr3U64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hiv0 hiv1 hiv2; intro pc0 ctx; iintro #Hinfo_d Hun_d Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcArr3U64Ty gcSz24 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD := gc_placeLowers_local hpl; subst hmD; rw [gc_placeInst_local hpi]
  obtain ⟨pt_a, pt0, pt1, pt2, rfl, hty_a, hty0, hty1, hty2⟩ := gc_rvalLowers_arr3Const hrl
  rw [gc_valueInst_tuple3ConstInt
    (resolvePolyTy_of_tyLowers_checkGc hres_a hty_a)
    (resolvePolyTy_of_tyLowers_checkGc hres_c hty0)
    (resolvePolyTy_of_tyLowers_checkGc hres_c hty1)
    (resolvePolyTy_of_tyLowers_checkGc hres_c hty2) hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcArr3U64Ty gcSz24 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Htup : ⊢@{IProp GF} LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
      (.Tuple [.Constant (.Int (Int.ofNat v0.toNat)) gcU64Ty,
               .Constant (.Int (Int.ofNat v1.toNat)) gcU64Ty,
               .Constant (.Int (Int.ofNat v2.toNat)) gcU64Ty] gcArr3U64Ty)
      (fun vr tyr => iprop(⌜vr = .Tuple [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)] ∧ tyr = gcArr3U64Ty⌝)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ gcArr3U64Ty _ iprop(emp) ?_
    refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ iprop(emp) ?_
    iintro _
    ihave H0 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th (Int.ofNat v0.toNat) gcU64Ty $$ []; { itrivial }
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] H0
    iintro %x0 %t0 ⟨%hx0, %ht0⟩; subst hx0 ht0
    refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ iprop(emp) ?_
    iintro _
    ihave H1 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th (Int.ofNat v1.toNat) gcU64Ty $$ []; { itrivial }
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] H1
    iintro %x1 %t1 ⟨%hx1, %ht1⟩; subst hx1 ht1
    refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ [] _ iprop(emp) ?_
    iintro _
    ihave H2 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th (Int.ofNat v2.toNat) gcU64Ty $$ []; { itrivial }
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] H2
    iintro %x2 %t2 ⟨%hx2, %ht2⟩; subst hx2 ht2
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %vs %hvs; subst hvs; ipureintro; exact ⟨rfl, rfl⟩
  ihave Ht := Htup
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Ht
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, gcMain_arr3U64_wf _, gc_arr3U64_noSafePtrs⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · unfold val_valid gcArr3U64Ty array_elems_valid
    isplitr; · (ipureintro; rfl)
    isplitr; · iapply (gc_u64_val_valid pc0.env v0)
    unfold array_elems_valid
    isplitr; · iapply (gc_u64_val_valid pc0.env v1)
    unfold array_elems_valid
    isplitr; · iapply (gc_u64_val_valid pc0.env v2)
    unfold array_elems_valid; itrivial
  iapply (gcMain_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d Hk

theorem gcMain_step_copy_local
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {withRetag : Bool}
    (valTy : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some valTy)
    (hwf : valTy.Wf X86_64 containersMonoProg) (hnsp : valTy.hasNoSafePtrs = true)
    (hbox : isLoweredBoxTy containersCrate dty = false)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Use (.Copy { kind := .Local src, ty := sty }) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (v : MrValue)
    (hvv : ⊢@{IProp GF} val_valid X86_64 env0 v valTy) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d sz al -∗
    localPlace X86_64 fr src id_s ba_s valTy sz al -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) valTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) v valTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hinfo_d #Hlp_s Hun_d Hp_s Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d valTy sz al (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl hbox⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD := gc_placeLowers_local hpl; subst hmD; rw [gc_placeInst_local hpi]
  rw [gc_opLowers_copyLocal hrl] at hvi; rw [gc_valueInst_loadLocal hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d valTy sz al hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd; rw [htyd]
  ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st.th fr src id_s ba_s valTy sz al (.own 1) v hcur (hprog ▸ hwf) hnsp $$ Hlp_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hlv_s
  iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s⟩; subst vs; rw [htys]
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ hwf, hnsp⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · iapply hvv
  iapply (gcMain_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d [Hp_s Hk]
  iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s %st' []; ipureintro; exact hsr'

theorem gcMain_step_assign_arr2_move
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst s1 s2 : Nat} {dty ety : MiniRust.LLBC.Ty} {cg : MiniRust.LLBC.ConstExpr}
    (elemTy : MiniRust.Ty)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some (.Array elemTy 2))
    (hwf_e : elemTy.Wf X86_64 containersMonoProg) (hnsp_e : elemTy.hasNoSafePtrs = true)
    (hwf_a : (MiniRust.Ty.Array elemTy 2).Wf X86_64 containersMonoProg)
    (hres_a : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv dty (.Array elemTy 2) = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Aggregate (.Array ety cg) [.Move { kind := .Local s1, ty := ety }, .Move { kind := .Local s2, ty := ety }]) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_1 id_2 : AllocId) (ba_d ba_1 ba_2 : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (v1 v2 : MrValue)
    (hvv1 : ⊢@{IProp GF} val_valid X86_64 env0 v1 elemTy)
    (hvv2 : ⊢@{IProp GF} val_valid X86_64 env0 v2 elemTy) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz16 gcAl8 -∗
    localPlace X86_64 fr s1 id_1 ba_1 elemTy gcSz8 gcAl8 -∗
    localPlace X86_64 fr s2 id_2 ba_2 elemTy gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Array elemTy 2) -∗
    live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) v1 elemTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) v2 elemTy -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Tuple [v1, v2]) (.Array elemTy 2) -∗
      live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) v1 elemTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) v2 elemTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hinfo_d #Hlp_1 #Hlp_2 Hun_d Hp_1 Hp_2 Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d (.Array elemTy 2) gcSz16 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hnsp_a : (MiniRust.Ty.Array elemTy 2).hasNoSafePtrs = true := by simp [MiniRust.Ty.hasNoSafePtrs, hnsp_e]
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  have hmD := gc_placeLowers_local hpl; subst hmD; rw [gc_placeInst_local hpi]
  obtain ⟨pt_a, rfl, hty_a⟩ := gc_rvalLowers_arr2Move hrl
  rw [gc_valueInst_tuple2LoadLocal (resolvePolyTy_of_tyLowers_checkGc hres_a hty_a) hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d (.Array elemTy 2) gcSz16 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_1 Hp_2 Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd; rw [htyd]
  have Htup : iprop(localPlace X86_64 fr s1 id_1 ba_1 elemTy gcSz8 gcAl8 ∗
      localPlace X86_64 fr s2 id_2 ba_2 elemTy gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) v1 elemTy ∗
      live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) v2 elemTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.Tuple [.Load (.Local ⟨mkName s1⟩), .Load (.Local ⟨mkName s2⟩)] (.Array elemTy 2))
        (fun vr tyr => iprop(⌜vr = .Tuple [v1, v2] ∧ tyr = .Array elemTy 2⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) v1 elemTy ∗
          live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) v2 elemTy)) := by
    refine lval_tuple ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ (.Array elemTy 2) _ _ ?_
    refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ _ _ _ ?_
    iintro ⟨#Hlp_1i, #Hlp_2i, Hp_1, Hp_2⟩
    ihave Hl1 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th fr s1 id_1 ba_1 elemTy gcSz8 gcAl8 (.own 1) v1 hcur (hprog ▸ hwf_e) hnsp_e $$ Hlp_1i Hp_1
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_2] Hl1
    iintro %x1 %t1 ⟨⟨%hx1, %_⟩, Hp_1⟩; subst x1
    iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F₂ := ci.entryMask) st.th _ [] _
      iprop(localPlace X86_64 fr s2 id_2 ba_2 elemTy gcSz8 gcAl8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) v1 elemTy ∗
        live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) v2 elemTy) ?_)
    · iintro ⟨#Hlp_2i', Hp_1, Hp_2⟩
      ihave Hl2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
        st.th fr s2 id_2 ba_2 elemTy gcSz8 gcAl8 (.own 1) v2 hcur (hprog ▸ hwf_e) hnsp_e $$ Hlp_2i' Hp_2
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_1] Hl2
      iintro %x2 %t2 ⟨⟨%hx2, %_⟩, Hp_2⟩; subst x2
      ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
      iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_1 Hp_2] Hnil
      iintro %vs %hvs; subst vs; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_1 Hp_2
    · iframe Hlp_2i Hp_1 Hp_2
  ihave Ht := Htup $$ [Hp_1 Hp_2]; · iframe Hlp_1 Hlp_2 Hp_1 Hp_2
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Ht
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_1, Hp_2⟩; subst vr; rw [htyr]
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ hwf_a, hnsp_a⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · unfold val_valid array_elems_valid
    isplitr; · (ipureintro; rfl)
    isplitr; · iapply hvv1
    unfold array_elems_valid
    isplitr; · iapply hvv2
    unfold array_elems_valid; itrivial
  iapply (gcMain_finish_noSafe_retag hmfn_dst fr hst hfn id_d ba_d hget_d) $$ Hinfo_d [Hp_1 Hp_2 Hk]
  iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_1 Hp_2 %st' []; ipureintro; exact hsr'

theorem gcMain_step_ref_local_sized
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty}
    (valTy refTy : MiniRust.Ty) (pi : PointeeInfo) (sz : Specr.Size)
    (href_eq : refTy = .Ptr (.Ref .Immutable pi))
    (hpi_lay : pi.layout = .Sized sz gcAl8)
    (hpi_inh : pi.inhabited = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hval_lay : valTy.layout? X86_64 = some (.Sized sz gcAl8))
    (href_wf : refTy.Wf X86_64 containersMonoProg)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv sty refTy = true)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some refTy)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Local src, ty := sty } .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hpos_s : 0 < ba_s) (hal_s : gcAl8.isAligned ba_s = true)
    (hinb_s : SpecInt.inBounds (ba_s + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (v : MrValue) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗
    localPlace X86_64 fr src id_s ba_s valTy sz gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) refTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) refTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hinfo_d #Hlp_s Hun_d Hp_s #Hinb_s Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d refTy gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hsz_nonneg : (0 : Int) ≤ sz.bytes := Int.natCast_nonneg _
  have hinb_s0 : SpecInt.inBounds ba_s .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_s) (Int.le_add_of_nonneg_right hsz_nonneg) hinb_s
  have hnz_s : ba_s ≠ 0 := Int.ne_of_gt hpos_s
  let D : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy ∗ live_place_inbounds X86_64 (stackPlace id_s ba_s) sz)
  have hDeref_s : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (stackPlace id_s ba_s).ptr) refTy).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    rw [href_eq]
    have hcomp_sz : pc0.env.computeSize pi.layout (stackPlace id_s ba_s).ptr.metadata = .ret sz := by
      rw [hpi_lay]; rfl
    exact live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env (stackPlace id_s ba_s) (.own 1) v valTy
      (.Ref .Immutable pi) pi sz gcAl8 rfl hcomp_sz hval_lay
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD := gc_placeLowers_local hplD; subst hmD; rw [gc_placeInst_local hpiD]
  change RvalueLowers containersCrate 8 containersProgBundle _ _ _ at hrlR
  obtain ⟨ptrTy, rfl, href_d⟩ := gc_rvalLowers_refLocal hrlR
  have hr_d := (gc_resolveSharedRef_of_check hres_d href_d).trans (congrArg Except.ok href_eq)
  rw [gc_valueInst_addrOfLocal hr_d hviR]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d refTy gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd; rw [htyd]
  have Haddr : iprop(localPlace X86_64 fr src id_s ba_s valTy sz gcAl8 ∗
      live_place_inbounds X86_64 (stackPlace id_s ba_s) sz ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pi))
        (fun vr tyr => iprop(⌜vr = .Ptr (stackPlace id_s ba_s).ptr ∧ tyr = refTy⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) v valTy)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable pi) pi rfl _ _ ?_
    iintro ⟨#Hlp_si, #Hinb_si, Hp_s⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s valTy sz gcAl8 hcur $$ Hlp_si
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s] Hpl_s
    iintro %ps %tys ⟨%hps, %_⟩; subst ps
    icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env (stackPlace id_s ba_s) (.own 1) v valTy sz gcAl8 hval_lay $$ [Hp_s] with ⟨%dq_al, Hpi, Hclose_pi⟩
    · iframe Hp_s Hinb_si
    iexists sz, gcAl8, dq_al
    isplitr
    · ipureintro
      have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by unfold PtrType.metaKind; dsimp only; rw [hpi_lay]; rfl
      exact ⟨by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        hinb_s0, by rw [hmk]; trivial, by rw [hpi_lay]; rfl, by rw [hpi_lay]; rfl, hsz_inb, hnz_s, hal_s, hpi_inh⟩
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    ihave Hp_s := Hclose_pi $$ Hpi'
    isplitr; · (ipureintro; exact ⟨rfl, href_eq.symm⟩)
    iexact Hp_s
  ihave Ha := Haddr $$ [Hp_s]; · iframe Hlp_s Hinb_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Ha
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s⟩; subst vr; rw [htyr]
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ href_wf⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · rw [href_eq]; unfold val_valid ptr_valid
    have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by unfold PtrType.metaKind; dsimp only; rw [hpi_lay]; rfl
    isplitr; · (ipureintro; exact hinb_s0)
    isplitr; · (ipureintro; rw [hmk]; trivial)
    dsimp only [PtrType.safePointee]; iexists sz, gcAl8; ipureintro
    exact ⟨by rw [hpi_lay]; rfl, by rw [hpi_lay]; rfl, hsz_inb, hnz_s, hal_s, hpi_inh⟩
  split
  · iexists D; isplitr; { ipureintro; exact hDeref_s }; isplitl [Hp_s]; { dsimp only [D]; iframe Hp_s Hinb_s }
    iintro Hp_d HD; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d refTy gcSz8 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d refTy gcSz8 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d HD Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst pV; rw [htyV]
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD]; { iexact HD }
      iintro Hp_d ⟨Hp_s, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s %st' []; ipureintro; exact hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD with ⟨Hp_s, _⟩; iapply Hk $$ Hp_d Hp_s %st' []; ipureintro; exact hsr'
  · iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s %st' []; ipureintro; exact hsr'

theorem gcMain_step_reborrow_ref_sized
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty : MiniRust.LLBC.Ty}
    (valTy refTy : MiniRust.Ty) (pi : PointeeInfo) (sz : Specr.Size)
    (href_eq : refTy = .Ptr (.Ref .Immutable pi))
    (hpi_lay : pi.layout = .Sized sz gcAl8)
    (hpi_inh : pi.inhabited = true)
    (hsz_inb : SpecInt.inBounds sz.bytes .Signed (Target.ptrSize X86_64) = true)
    (hval_lay : valTy.layout? X86_64 = some (.Sized sz gcAl8))
    (href_wf : refTy.Wf X86_64 containersMonoProg)
    (hres_s : checkAllMatchingPolyTysResolveAllowPoGc containersCrate containersProgBundle emptyMonoEnv sty valTy = true)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv sty refTy = true)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some refTy)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (pl : MrPlace) (dq : DFrac) (v : MrValue)
    (hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hpos_p : 0 < pl.ptr.thin_pointer.addr) (hal_p : gcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hinb_p : SpecInt.inBounds (pl.ptr.thin_pointer.addr + sz.bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗
    localPlace X86_64 fr src id_s ba_s refTy gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) refTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refTy -∗
    live_place_pts X86_64 pc0.env pl dq v valTy -∗
    live_place_inbounds X86_64 pl sz -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr pl.ptr) refTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refTy -∗
      live_place_pts X86_64 pc0.env pl dq v valTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hinfo_d #Hlp_s Hun_d Hp_s Hpl #Hinb_p Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d refTy gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hsz_nonneg : (0 : Int) ≤ sz.bytes := Int.natCast_nonneg _
  have hinb_p0 : SpecInt.inBounds pl.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_p) (Int.le_add_of_nonneg_right hsz_nonneg) hinb_p
  have hnz_p : pl.ptr.thin_pointer.addr ≠ 0 := Int.ne_of_gt hpos_p
  have hpl_eq : ({ ptr := pl.ptr, aligned := gcAl8.isAligned pl.ptr.thin_pointer.addr } : MrPlace) = pl := by
    rcases pl with ⟨p0, a0⟩; dsimp only at hpl_al hal_p ⊢; rw [hal_p, hpl_al]
  let D : IProp GF := iprop(live_place_pts X86_64 pc0.env pl dq v valTy ∗ live_place_inbounds X86_64 pl sz)
  have hDeref : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr pl.ptr) refTy).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
    rw [href_eq]
    have hcomp_sz : pc0.env.computeSize pi.layout pl.ptr.metadata = .ret sz := by
      rw [hpi_lay, hpl_meta]; rfl
    exact live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env pl dq v valTy
      (.Ref .Immutable pi) pi sz gcAl8 rfl hcomp_sz hval_lay
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD := gc_placeLowers_local hplD; subst hmD; rw [gc_placeInst_local hpiD]
  change RvalueLowers containersCrate 8 containersProgBundle _ _ _ at hrlR
  obtain ⟨pt_s, ptrTy, rfl, hty_s, href_d⟩ := gc_rvalLowers_refDerefLocal hrlR
  have hr_d := (gc_resolveSharedRef_of_check hres_d href_d).trans (congrArg Except.ok href_eq)
  rw [gc_valueInst_addrOfDerefLocal hres_s hty_s hr_d hviR]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d refTy gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hpl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst pd; rw [htyd]
  have Hreb : iprop(localPlace X86_64 fr src id_s ba_s refTy gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refTy ∗ D) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) valTy) (.Ref .Immutable pi))
        (fun vr tyr => iprop(⌜vr = .Ptr pl.ptr ∧ tyr = refTy⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl.ptr) refTy ∗ D)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable pi) pi rfl _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ valTy _ _ ?_
    iintro ⟨#Hlp_si, Hp_s, HD⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s refTy gcSz8 gcAl8 (.own 1) (.Ptr pl.ptr) D hcur (hprog ▸ href_wf) hDeref $$ Hlp_si Hp_s HD
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hpl, #Hinb_pi⟩; subst vs; rw [htys]
    iexists (.Ref .Immutable pi), pi, pl, dq, v, valTy, sz, gcAl8, (.Sized sz gcAl8), gcAl8
    isplitr
    · ipureintro
      exact ⟨rfl, href_eq, rfl, by rw [hpi_lay, hpl_meta]; rfl, by rw [hpi_lay, hpl_meta]; rfl, hval_lay,
        Ty.layout_eq_ret_of_layout? X86_64 valTy (.Sized sz gcAl8) hval_lay, by rw [hpl_meta]; rfl, hal_p⟩
    isplitl [Hpl]; · iexact Hpl
    isplitr; · iexact Hinb_pi
    iintro Hpl
    icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env pl dq v valTy sz gcAl8 hval_lay $$ [Hpl] with ⟨%dq_al, Hpi, Hclose_pi⟩
    · iframe Hpl Hinb_pi
    iexists sz, gcAl8, dq_al
    isplitr
    · ipureintro
      have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by unfold PtrType.metaKind; dsimp only; rw [hpi_lay]; rfl
      exact ⟨by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
        hinb_p0, by rw [hmk, hpl_meta]; trivial,
        by rw [hpi_lay, hpl_meta]; rfl, by rw [hpi_lay, hpl_meta]; rfl, hsz_inb, hnz_p, hal_p, hpi_inh⟩
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    ihave Hpl := Hclose_pi $$ Hpi'
    try rw [hpl_eq]
    isplitr; · (ipureintro; exact ⟨rfl, href_eq.symm⟩)
    dsimp only [D]; iframe Hp_s Hpl Hinb_pi
  ihave Hr := Hreb $$ [Hp_s Hpl]; · (dsimp only [D]; iframe Hlp_s Hp_s Hpl Hinb_p)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hr
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, HD⟩; subst vr; rw [htyr]
  isplitr; · (ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ href_wf⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · rw [href_eq]; unfold val_valid ptr_valid
    have hmk : (PtrType.Ref .Immutable pi).metaKind = .None := by unfold PtrType.metaKind; dsimp only; rw [hpi_lay]; rfl
    isplitr; · (ipureintro; exact hinb_p0)
    isplitr; · (ipureintro; rw [hmk, hpl_meta]; trivial)
    dsimp only [PtrType.safePointee]; iexists sz, gcAl8; ipureintro
    exact ⟨by rw [hpi_lay, hpl_meta]; rfl, by rw [hpi_lay, hpl_meta]; rfl, hsz_inb, hnz_p, hal_p, hpi_inh⟩
  split
  · iexists D; isplitr; { ipureintro; exact hDeref }; isplitl [HD]; { iexact HD }
    iintro Hp_d HD; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d refTy gcSz8 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d refTy gcSz8 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hp_s HD Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst pV; rw [htyV]
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD]; { iexact HD }
      iintro Hp_d ⟨Hpl, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hpl %st' []; ipureintro; exact hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD with ⟨Hpl, _⟩; iapply Hk $$ Hp_d Hp_s Hpl %st' []; ipureintro; exact hsr'
  · iintro Hp_d %st' %hsr'; icases HD with ⟨Hpl, _⟩; iapply Hk $$ Hp_d Hp_s Hpl %st' []; ipureintro; exact hsr'

theorem gcMain_step_reborrow_slice3
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty rty sty : MiniRust.LLBC.Ty}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcRefShrSliceU64Ty)
    (hres_s : checkAllMatchingPolyTysResolveAllowPoGc containersCrate containersProgBundle emptyMonoEnv sty (.Slice gcU64Ty) = true)
    (hres_d : checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv sty gcRefShrSliceU64Ty = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := dty }
        (.Ref { kind := .Projection { kind := .Local src, ty := rty } .Deref, ty := sty } .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (thinPtr : MrThinPtr) (dq : DFrac) (v0 v1 v2 : MrValue)
    (hpos_p : 0 < thinPtr.addr) (hal_p : gcAl8.isAligned thinPtr.addr = true)
    (hinb_p : SpecInt.inBounds (thinPtr.addr + 24) .Unsigned (Target.ptrSize X86_64) = true) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    let widePtr := thinPtr.widen (some (.ElementCount 3))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz16 gcAl8 -∗
    localPlace X86_64 fr src id_s ba_s gcRefShrSliceU64Ty gcSz16 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcRefShrSliceU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
    live_typed_slice_pts X86_64 pc0.env pl dq [v0, v1, v2] gcU64Ty -∗
    live_place_inbounds X86_64 pl gcSz24 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_typed_slice_pts X86_64 pc0.env pl dq [v0, v1, v2] gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx widePtr pl; iintro #Hinfo_d #Hlp_s Hun_d Hp_s Hsl #Hinb Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hinb_p0 : SpecInt.inBounds thinPtr.addr .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_p) (by omega) hinb_p
  have hpv_sl : ⊢@{IProp GF} ptr_valid X86_64 pc0.env widePtr (.Ref .Immutable gcSliceU64Pointee) := by
    unfold ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; { ipureintro; exact hinb_p0 }
    isplitr; { ipureintro; rfl }
    iexists gcSz24, gcAl8; ipureintro
    exact ⟨gcMain_computeSize_sliceU64_3 pc0.env, rfl, by decide, Int.ne_of_gt hpos_p, hal_p, rfl⟩
  ihave #Hpv_sl := hpv_sl
  let D : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env pl dq [v0, v1, v2] gcU64Ty ∗ live_place_inbounds X86_64 pl gcSz24)
  have hDeref_sl := gcMain_iwp_checkValueDeref_ptr_sliceU64_3 (GF := GF) TermPost ci.tid pc0.env thinPtr dq v0 v1 v2
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD := gc_placeLowers_local hplD; subst hmD; rw [gc_placeInst_local hpiD]
  change RvalueLowers containersCrate 8 containersProgBundle _ _ _ at hrlR
  obtain ⟨pt_s, ptrTy, rfl, hty_s, href_d⟩ := gc_rvalLowers_refDerefLocal hrlR
  have hr_d := gc_resolveSharedRef_of_check hres_d href_d
  rw [gc_valueInst_addrOfDerefLocal hres_s hty_s hr_d hviR]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hsl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hreb : iprop(localPlace X86_64 fr src id_s ba_s gcRefShrSliceU64Ty gcSz16 gcAl8 ∗
      live_place_inbounds X86_64 pl gcSz24 ∗
      ptr_valid X86_64 pc0.env widePtr (.Ref .Immutable gcSliceU64Pointee) ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) (.Slice gcU64Ty)) (.Ref .Immutable gcSliceU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr widePtr ∧ tyr = gcRefShrSliceU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D)) := by
    refine lval_addrOf_safe_valid ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable gcSliceU64Pointee) gcSliceU64Pointee rfl _ _ ?_
    refine lplace_deref_slice_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th (.Load (.Local ⟨mkName src⟩)) (.Slice gcU64Ty) _ _ ?_
    iintro ⟨#Hlp_si, #Hinb_i, #Hpv_i, Hp_s, HD⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s gcRefShrSliceU64Ty gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D hcur (gcMain_refShrSliceU64_wf _) hDeref_sl $$ Hlp_si Hp_s HD
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %v1 %ty1 ⟨⟨%hv1, %hty1⟩, Hp_s, Hsl, _⟩; subst hv1 hty1
    iexists (.Ref .Immutable gcSliceU64Pointee), gcSliceU64Pointee, pl, dq, [v0, v1, v2], gcU64Ty, gcSz8, gcAl8, (.Slice gcSz8 gcAl8), gcAl8
    have hsz24_sl : ({ raw := ([v0, v1, v2] : List MrValue).length * gcSz8.raw } : Specr.Size) = gcSz24 := rfl
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, gcMain_computeSize_sliceU64_3 pc0.env, gc_u64_layout, rfl, rfl, hal_p⟩ }
    isplitl [Hsl]; { iexact Hsl }; isplitr; { rw [hsz24_sl]; iexact Hinb_i }
    iintro Hsl
    icases live_typed_slice_pts_to_ptr_inbounds_acc pc0.env pl dq [v0, v1, v2] gcU64Ty gcSz8 gcAl8 gc_u64_layout $$ [Hsl] with
      ⟨%dq_al, Hraw_sl, Hpi_full, Hclose_sl⟩
    · isplitl [Hsl]; { iexact Hsl }; rw [hsz24_sl]; iexact Hinb_i
    iexists gcSz24, dq_al
    have hpi_eq_sl : ptr_inbounds_alive (GF := GF) X86_64 pl.ptr.thin_pointer ({ raw := ([v0, v1, v2] : List MrValue).length * gcSz8.raw } : Specr.Size).bytes dq_al =
        ptr_inbounds_alive X86_64 pl.ptr.thin_pointer gcSz24.bytes dq_al := rfl
    isplitr; { ipureintro; exact ⟨by rw [hst]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), gcMain_computeSize_sliceU64_3 pc0.env⟩ }
    isplitr; { iexact Hpv_i }; isplitl [Hpi_full]; { rw [← hpi_eq_sl]; iexact Hpi_full }
    rw [← hpi_eq_sl]; iintro Hpi_full'; ihave Hsl := Hclose_sl $$ Hraw_sl Hpi_full'
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; dsimp only [D]; iframe Hp_s Hsl Hinb_i
  ihave Hr := Hreb $$ [Hp_s Hsl]
  · isplitr; { iexact Hlp_s }; isplitr; { iexact Hinb }; isplitr; { iexact Hpv_sl }
    isplitl [Hp_s]; { iexact Hp_s }; isplitl [Hsl]; { iexact Hsl }; iexact Hinb
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hr
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, HD⟩; subst hvr htyr
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gcMain_refShrSliceU64_wf _⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { rw [val_valid.eq_def]; dsimp only [gcRefShrSliceU64Ty]; iexact Hpv_sl }
  split
  · iexists D; isplitr; { ipureintro; exact hDeref_sl }; isplitl [HD]; { iexact HD }
    iintro Hp_d HD; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hp_s HD Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD]; { iexact HD }
      iintro Hp_d ⟨Hsl, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hsl %st' []; ipureintro; exact hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl %st' []; ipureintro; exact hsr'
  · iintro Hp_d %st' %hsr'; icases HD with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl %st' []; ipureintro; exact hsr'

theorem gcMain_step_unsize_arr3_to_slice
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {destTy castTy srcTy cty : MiniRust.LLBC.Ty}
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcRefShrSliceU64Ty)
    (hnw_s : needsRawPtrWrap containersCrate srcTy = false)
    (hnw_d : needsRawPtrWrap containersCrate destTy = false)
    (hres_d : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv destTy gcRefShrSliceU64Ty = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := destTy }
        (.UnaryOp (.Cast (.Unsize castTy (.Length { kind := .Integer { value := 3, ty := .Unsigned .Usize }, ty := cty }) []))
          (.Move { kind := .Local src, ty := srcTy })) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s id_a : AllocId) (ba_d ba_s ba_a : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hpos_a : 0 < ba_a) (hal_a : gcAl8.isAligned ba_a = true)
    (hinb_a : SpecInt.inBounds (ba_a + 24) .Unsigned (Target.ptrSize X86_64) = true)
    (v0 v1 v2 : MrValue) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    let thinPtr : MrThinPtr := ⟨ba_a, some (id_a, ())⟩
    let widePtr := thinPtr.widen (some (.ElementCount 3))
    let slPlace : MrPlace := { ptr := widePtr, aligned := true }
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz16 gcAl8 -∗
    localPlace X86_64 fr src id_s ba_s gcRefShrArr3U64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcRefShrSliceU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_a ba_a).ptr) gcRefShrArr3U64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Tuple [v0, v1, v2]) gcArr3U64Ty -∗
    live_place_inbounds X86_64 (stackPlace id_a ba_a) gcSz24 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_a ba_a).ptr) gcRefShrArr3U64Ty -∗
      live_typed_slice_pts X86_64 pc0.env slPlace (.own 1) [v0, v1, v2] gcU64Ty -∗
      live_place_inbounds X86_64 slPlace gcSz24 -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx thinPtr widePtr slPlace
  iintro #Hinfo_d #Hlp_s Hun_d Hp_s Harr #Hinb_a Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hinb_a0 : SpecInt.inBounds ba_a .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_a) (by omega) hinb_a
  have hnz_a : ba_a ≠ 0 := Int.ne_of_gt hpos_a
  have hinb_sl_ent : live_place_inbounds X86_64 (stackPlace id_a ba_a) gcSz24 ⊢@{IProp GF}
      live_place_inbounds X86_64 slPlace gcSz24 := by
    unfold live_place_inbounds; dsimp only [stackPlace, slPlace, widePtr, thinPtr, ThinPointer.widen]; exact .rfl
  ihave #Hinb_sl := hinb_sl_ent $$ Hinb_a
  let D_arr : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Tuple [v0, v1, v2]) gcArr3U64Ty ∗
    live_place_inbounds X86_64 (stackPlace id_a ba_a) gcSz24)
  have hDeref_arr : D_arr ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (stackPlace id_a ba_a).ptr) gcRefShrArr3U64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_arr }} :=
    live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env (stackPlace id_a ba_a) (.own 1)
      (.Tuple [v0, v1, v2]) gcArr3U64Ty (.Ref .Immutable gcArr3U64Pointee) gcArr3U64Pointee gcSz24 gcAl8 rfl rfl gc_arr3U64_layout
  let D_sl : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env slPlace (.own 1) [v0, v1, v2] gcU64Ty ∗
    live_place_inbounds X86_64 slPlace gcSz24)
  have hDeref_sl := gcMain_iwp_checkValueDeref_ptr_sliceU64_3 (GF := GF) TermPost ci.tid pc0.env thinPtr (.own 1) v0 v1 v2
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD := gc_placeLowers_local hplD; subst hmD; rw [gc_placeInst_local hpiD]
  obtain ⟨tgt, usizeId, rfl, hty_d, husz⟩ := gc_rvalLowers_unsizeLength hnw_s hnw_d hrlR
  rw [gc_valueInst_unsizeSlice (resolvePolyTy_of_tyLowers_checkGc hres_d hty_d) (gc_resolveUsizePolyTy husz) hviR]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Harr Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hwide : iprop(localPlace X86_64 fr src id_s ba_s gcRefShrArr3U64Ty gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_a ba_a).ptr) gcRefShrArr3U64Ty ∗
      D_arr) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.BinOp (.ConstructWidePointer (.Ref .Immutable gcSliceU64Pointee))
          (.UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)))
          (.Constant (.Int 3) gcU64Ty))
        (fun vr tyr => iprop(⌜vr = .Ptr widePtr ∧ tyr = gcRefShrSliceU64Ty⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_a ba_a).ptr) gcRefShrArr3U64Ty ∗
          D_sl)) := by
    refine lval_constructWidePointer_slice_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₂ := ci.entryMask) st.th (.Ref .Immutable gcSliceU64Pointee) gcSliceU64Pointee gcSz8 gcAl8 _ _ rfl rfl _ _ ?_
    refine lval_getThinPointer ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    iintro ⟨#Hlp_si, Hp_s, HD_a⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s gcRefShrArr3U64Ty gcSz8 gcAl8 (.own 1) (.Ptr (stackPlace id_a ba_a).ptr) D_arr
      hcur (gcMain_refShrArr3U64_wf _) hDeref_arr $$ Hlp_si Hp_s HD_a
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Harr, #Hinb_ai⟩; subst hvs htys
    iexists (stackPlace id_a ba_a).ptr, (.Ref .Immutable gcArr3U64Pointee)
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    ihave Hc3 := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th 3 gcU64Ty $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s Harr] Hc3
    iintro %vc %tc ⟨%hvc, _⟩; subst hvc
    icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env (stackPlace id_a ba_a) (.own 1) (.Tuple [v0, v1, v2])
      gcArr3U64Ty gcSz24 gcAl8 gc_arr3U64_layout $$ [Harr] with ⟨%dq_a, Hpi24, Hclose_pi⟩
    · iframe Harr Hinb_ai
    iexists thinPtr, 3, dq_a
    isplitr; { ipureintro; exact ⟨rfl, rfl, hinb_a0, by decide, by decide, hnz_a, hal_a, rfl⟩ }
    have hpi24_eq : ptr_inbounds_alive (GF := GF) X86_64 (stackPlace id_a ba_a).ptr.thin_pointer gcSz24.bytes dq_a =
        ptr_inbounds_alive X86_64 thinPtr ({ raw := gcSz8.bytesNat * Int.toNat 3 } : Specr.Size).bytes dq_a := rfl
    isplitl [Hpi24]; { rw [hpi24_eq]; iexact Hpi24 }
    rw [← hpi24_eq]; iintro Hpi24'
    ihave Harr := Hclose_pi $$ Hpi24'
    irevert Harr; unfold gcArr3U64Ty; iintro Harr
    ihave Hsl := live_place_pts_array_to_slice pc0.env (stackPlace id_a ba_a) (.own 1) [v0, v1, v2] gcU64Ty 3 (gcMain_arr3U64_wf _) $$ Harr
    ihave #Hinb_sli := hinb_sl_ent $$ Hinb_ai
    have hsl_eq : live_typed_slice_pts (GF := GF) X86_64 pc0.env
        { ptr := (stackPlace id_a ba_a).ptr.thin_pointer.widen (some (.ElementCount 3)),
          aligned := (stackPlace id_a ba_a).aligned } (.own 1) [v0, v1, v2] gcU64Ty =
        live_typed_slice_pts (GF := GF) X86_64 pc0.env slPlace (.own 1) [v0, v1, v2] gcU64Ty := rfl
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    isplitl [Hp_s]; { iexact Hp_s }
    isplitl [Hsl]; { rw [← hsl_eq]; iexact Hsl }
    iexact Hinb_sli
  ihave Hw := Hwide $$ [Hp_s Harr]; · (dsimp only [D_arr]; iframe Hlp_s Hp_s Harr Hinb_a)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hw
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, HD_sl⟩; subst vr tyr
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gcMain_refShrSliceU64_wf _⟩ }
  isplitl [Hun_d]; { iexact Hun_d }
  isplitr
  · unfold val_valid gcRefShrSliceU64Ty ptr_valid PtrType.metaKind PtrType.safePointee
    isplitr; { ipureintro; exact hinb_a0 }
    isplitr; { ipureintro; rfl }
    iexists gcSz24, gcAl8; ipureintro
    exact ⟨gcMain_computeSize_sliceU64_3 pc0.env, rfl, by decide, hnz_a, hal_a, rfl⟩
  split
  · iexists D_sl; isplitr; { ipureintro; exact hDeref_sl }; isplitl [HD_sl]; { iexact HD_sl }
    iintro Hp_d HD_sl; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d gcRefShrSliceU64Ty gcSz16 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hp_s HD_sl Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD_sl]; { iexact HD_sl }
      iintro Hp_d ⟨Hsl, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hsl Hinb_sl %st' []; ipureintro; exact hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD_sl with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl Hinb_sl %st' []; ipureintro; exact hsr'
  · iintro Hp_d %st' %hsr'; icases HD_sl with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl Hinb_sl %st' []; ipureintro; exact hsr'

theorem gcMain_step_unsize_vtable
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst src gid : Nat} {destTy castTy srcTy : MiniRust.LLBC.Ty}
    {tr : MiniRust.LLBC.TraitRef} {vtc : MiniRust.LLBC.ConstExpr}
    (vtName : VTableName) (vt : VTable) (vtPtr : MrThinPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcRefShrDynEvalTy)
    (hnw_s : needsRawPtrWrap containersCrate srcTy = false)
    (hnw_d : needsRawPtrWrap containersCrate destTy = false)
    (htid : tr.traitDeclId = 0)
    (hvtc : (unwrapConstCast vtc).kind = .RefGlobal gid { regions := [], types := [], constGenerics := [], traitRefs := [] })
    (hres_d : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv destTy gcRefShrDynEvalTy = true)
    (hvt_tbl : ∀ vtEnv : MonoEnv,
      vtEnv.tyArgs = [] → vtEnv.constArgs = [] → vtEnv.traitArgs = [] →
      containersFullMainTbl.vtOfKey { globalId := gid, env := vtEnv } = some vtName)
    (hvt_ptr : env0.vtable_ptrs.get vtName = some vtPtr)
    (hvt_inb : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hvt_from : (env0.vtableFromPtr vtPtr).run = .ret (.ok vt))
    (hvt_tr : vt.trait_name = gcDynEvalTraitName)
    (hvt_sz : vt.size = gcSz8) (hvt_al : vt.align = gcAl8)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Assign { kind := .Local dst, ty := destTy }
        (.UnaryOp (.Cast (.Unsize castTy (.VTable tr vtc) []))
          (.Move { kind := .Local src, ty := srcTy })) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d id_s id_c : AllocId) (ba_d ba_s ba_c : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hpos_c : 0 < ba_c) (hal_c : gcAl8.isAligned ba_c = true)
    (hinb_c : SpecInt.inBounds (ba_c + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (v_c : UInt64) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    let thinPtr : MrThinPtr := ⟨ba_c, some (id_c, ())⟩
    let widePtr := thinPtr.widen (some (.VTablePointer vtPtr))
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz16 gcAl8 -∗
    localPlace X86_64 fr src id_s ba_s gcRefShrStructU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcRefShrDynEvalTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_c ba_c).ptr) gcRefShrStructU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_c ba_c) (.own 1) (.Tuple [.Int (Int.ofNat v_c.toNat)]) gcStructU64Ty -∗
    live_place_inbounds X86_64 (stackPlace id_c ba_c) gcSz8 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr widePtr) gcRefShrDynEvalTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_c ba_c).ptr) gcRefShrStructU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_c ba_c) (.own 1) (.Tuple [.Int (Int.ofNat v_c.toNat)]) gcStructU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx thinPtr widePtr
  iintro #Hinfo_d #Hlp_s Hun_d Hp_s Hc #Hinb_c Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcRefShrDynEvalTy gcSz16 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hinb_c0 : SpecInt.inBounds ba_c .Unsigned (Target.ptrSize X86_64) = true :=
    specInt_inBounds_unsigned_le (Int.le_of_lt hpos_c) (by omega) hinb_c
  have hnz_c : ba_c ≠ 0 := Int.ne_of_gt hpos_c
  have hvtl : env0.vtableLookup vtPtr = .ret vt := vtableLookup_of_vtableFromPtr env0 vtPtr vt hvt_from
  have hcomp_sz : env0.computeSize gcDynEvalPointee.layout (some (.VTablePointer vtPtr)) = .ret gcSz8 := by
    unfold GlobalEnv.computeSize; rw [gcDynEvalPointee_layout]; unfold LayoutStrategy.computeSizeAndAlign
    rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_sz]; rfl
  have hcomp_al : env0.computeAlign gcDynEvalPointee.layout (some (.VTablePointer vtPtr)) = .ret gcAl8 := by
    unfold GlobalEnv.computeAlign; rw [gcDynEvalPointee_layout]; unfold LayoutStrategy.computeSizeAndAlign
    rw [hvtl]; dsimp only [bind, Monad.toBind, ITree.bind, Pure.pure]; rw [hvt_al]; rfl
  let D_c : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id_c ba_c) (.own 1) (.Tuple [.Int (Int.ofNat v_c.toNat)]) gcStructU64Ty ∗
    live_place_inbounds X86_64 (stackPlace id_c ba_c) gcSz8)
  have hDeref_st : D_c ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (stackPlace id_c ba_c).ptr) gcRefShrStructU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_c }} :=
    gc_iwp_checkValueDeref_ptr_structU64 TermPost ci.tid pc0.env (stackPlace id_c ba_c) (.own 1) (.Tuple [.Int (Int.ofNat v_c.toNat)]) rfl
  have hDeref_dyn : D_c ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr widePtr) gcRefShrDynEvalTy).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_c }} :=
    gc_iwp_checkValueDeref_ptr_dynEval TermPost ci.tid pc0.env (stackPlace id_c ba_c) (.own 1) (.Tuple [.Int (Int.ofNat v_c.toNat)]) vtPtr vt hvt_from hvt_sz
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  have hmD := gc_placeLowers_local hplD; subst hmD; rw [gc_placeInst_local hpiD]
  obtain ⟨tgt, metaTyId, rfl, hty_d, hvtTy⟩ := gc_rvalLowers_unsizeVTable0 hnw_s hnw_d htid hvtc hrlR
  have hr_t : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv tgt = .ok (.Ptr (.Ref .Immutable gcDynEvalPointee)) :=
    (resolvePolyTy_of_tyLowers_checkGc hres_d hty_d).trans (congrArg Except.ok gcRefShrDynEvalTy_eq)
  rw [gc_valueInst_unsizeVTable0 hr_t (gc_resolveVTablePtrPolyTy hvtTy) hvt_tbl hviR]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcRefShrDynEvalTy gcSz16 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hc Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd; rw [htyd]
  have Hwide : iprop(localPlace X86_64 fr src id_s ba_s gcRefShrStructU64Ty gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_c ba_c).ptr) gcRefShrStructU64Ty ∗
      D_c) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask st.th
        (.BinOp (.ConstructWidePointer (.Ref .Immutable gcDynEvalPointee))
          (.UnOp .GetThinPointer (.Load (.Local ⟨mkName src⟩)))
          (.Constant (.VTablePointer vtName) (.Ptr (.VTablePtr gcDynEvalTraitName))))
        (fun vr tyr => iprop(⌜vr = .Ptr widePtr ∧ tyr = gcRefShrDynEvalTy⌝ ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Ptr (stackPlace id_c ba_c).ptr) gcRefShrStructU64Ty ∗
          D_c)) := by
    refine lval_constructWidePointer_vtable_safe ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₂ := ci.entryMask) st.th (.Ref .Immutable gcDynEvalPointee) gcDynEvalPointee gcDynEvalTraitName _ _ rfl gcDynEvalPointee_layout _ _ ?_
    refine lval_getThinPointer ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    iintro ⟨#Hlp_si, Hp_s, HD_c⟩
    ihave Hld_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr
      src id_s ba_s gcRefShrStructU64Ty gcSz8 gcAl8 (.own 1) (.Ptr (stackPlace id_c ba_c).ptr) D_c
      hcur (gc_refShrStructU64_wf _) hDeref_st $$ Hlp_si Hp_s HD_c
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hld_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, Hc, #Hinb_ci⟩; subst hvs htys
    iexists (stackPlace id_c ba_c).ptr, (.Ref .Immutable gcStructU64Pointee)
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }
    ihave Hvt := lval_const_vtablePointer_pure ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th
      vtName (.Ptr (.VTablePtr gcDynEvalTraitName)) vtPtr hvt_ptr $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s Hc] Hvt
    iintro %vvt %tvt ⟨%hvvt, _⟩; subst hvvt
    icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env (stackPlace id_c ba_c) (.own 1)
      (.Tuple [.Int (Int.ofNat v_c.toNat)]) gcStructU64Ty gcSz8 gcAl8 gc_structU64_layout $$ [Hc] with ⟨%dq_c, Hpi8, Hclose_pi⟩
    · iframe Hc Hinb_ci
    iexists thinPtr, vtPtr, vt, dq_c
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, hinb_c0, hvt_inb, hvt_from, hvt_tr, by rw [hvt_sz]; decide, hnz_c, by rw [hvt_al]; exact hal_c, gcDynEvalPointee_inhabited⟩
    have hpi8_eq : ptr_inbounds_alive (GF := GF) X86_64 (stackPlace id_c ba_c).ptr.thin_pointer gcSz8.bytes dq_c =
        ptr_inbounds_alive X86_64 thinPtr gcSz8.bytes dq_c := rfl
    isplitl [Hpi8]; { rw [hvt_sz, hpi8_eq]; iexact Hpi8 }
    rw [hvt_sz, ← hpi8_eq]; iintro Hpi8'
    ihave Hc := Hclose_pi $$ Hpi8'
    isplitr; { ipureintro; exact ⟨rfl, gcRefShrDynEvalTy_eq.symm⟩ }
    dsimp only [D_c]; iframe Hp_s Hc Hinb_ci
  have htr_name0 : gcDynEvalTraitName = ⟨mkName 0⟩ := by gc_eq
  rw [htr_name0] at Hwide
  ihave Hw := Hwide $$ [Hp_s Hc]; · (dsimp only [D_c]; iframe Hlp_s Hp_s Hc Hinb_c)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hw
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hp_s, HD_c⟩; subst hvr; rw [htyr]
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, hprog ▸ gcRefShrDynEval_wf⟩ }
  isplitl [Hun_d]; { iexact Hun_d }
  isplitr
  · rw [gcRefShrDynEvalTy_eq]; unfold val_valid ptr_valid PtrType.metaKind PtrType.safePointee; dsimp only
    isplitr; { ipureintro; exact hinb_c0 }
    isplitr; { rw [gcDynEvalPointee_layout]; dsimp only [LayoutStrategy.metaKind, widePtr, ThinPointer.widen]; ipureintro; exact ⟨hvt_inb, vt, hvt_from, hvt_tr⟩ }
    iexists gcSz8, gcAl8; ipureintro
    exact ⟨hcomp_sz, hcomp_al, by decide, hnz_c, hal_c, gcDynEvalPointee_inhabited⟩
  split
  · iexists D_c; isplitr; { ipureintro; exact hDeref_dyn }; isplitl [HD_c]; { iexact HD_c }
    iintro Hp_d HD_c; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
      ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d gcRefShrDynEvalTy gcSz16 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hp_s HD_c Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV; rw [htyV]
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD_c]; { iexact HD_c }
      iintro Hp_d ⟨Hc, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hc %st' []; ipureintro; exact hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD_c with ⟨Hc, _⟩; iapply Hk $$ Hp_d Hp_s Hc %st' []; ipureintro; exact hsr'
  · iintro Hp_d %st' %hsr'; icases HD_c with ⟨Hc, _⟩; iapply Hk $$ Hp_d Hp_s Hc %st' []; ipureintro; exact hsr'

theorem gcMain_step_call1_const_noSafe
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {cVal : UInt64} {iv : Int}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp,
               args := [.Const { kind := .Integer { value := iv, ty := .Unsigned .U64 }, ty := cty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function) (retTy : MiniRust.Ty)
    (hcallee_get0 : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = .Rust)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some retTy)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty)
    (hret_abi : checkAbiCompatibility retTy retTy = .ret true)
    (hret_wf : retTy.Wf X86_64 containersMonoProg)
    (hret_noSafe : retTy.hasNoSafePtrs = true)
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec (gcProgCtxOf env0 hprog) TermPost calleeMfn spec)
    (hno_c : checkCallRegularAbi containersCrate fp .C = false)
    (hcallee_gc : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp calleeName = true)
    (hres_c : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv cty gcU64Ty = true)
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some retTy)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hiv : iv = Int.ofNat cVal.toNat := by rfl) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) retTy -∗
    spec.Pre ci.γt [(.Int (Int.ofNat cVal.toNat), gcU64Ty)] -∗
    ((∀ rv, spec.Post ci.γt rv -∗
      live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv retTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hiv; intro pc0 ctx; iintro Hun_d Hpre Hk
  have hcallee_get : env0.prog.functions.get calleeName = some calleeMfn := hprog ▸ hcallee_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hcallee_get0
  have hdom_c : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci]
    exact hfn_dom calleeName calleeMfn hcallee_get
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl rfl retTy
    ⟨ba_d, some (id_d, ())⟩ hmfn_dst (hprog ▸ hret_wf) hret_noSafe
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_d⟩ fp rfl
    (gc_regularDirectCall_of_checkGc ctx hcallee_gc) hdom_c spec _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq := gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci; subst hfn_eq
  rw [hcallee_get] at hfn_p; injection hfn_p with hcf; subst hcf
  have hcc_eq : cc = .Rust := by
    cases cc with | Rust => rfl | C => exfalso; change checkCallRegularAbi containersCrate fp .C = true at habi; rw [hno_c] at habi; cases habi
  subst hcc_eq
  obtain ⟨pt_c, rfl, hty_c⟩ := gc_callArgsLowers_1constInt hcargs
  have hr_c := resolvePolyTy_of_tyLowers_checkGc hres_c hty_c
  cases hargs_i with
  | cons ha1 hnil =>
    cases hnil
    cases ha1 with
    | byValue _ mv1 hvi1 =>
      rw [gc_valueInst_constInt (expectedTy := gcU64Ty) hr_c rfl hvi1]
      isplitr; · iapply hspec
      isplitl [Hun_d]; · (rw [gc_stackPlace_widen_eq]; iexact Hun_d)
      have Hargs1 : ⊢@{IProp GF}
          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid ci.entryMask ci.entryMask st.th
            [.ByValue (.Constant (.Int (Int.ofNat cVal.toNat)) gcU64Ty)]
            (fun evalArgs => iprop(⌜evalArgs = [(.Int (Int.ofNat cVal.toNat), gcU64Ty)]⌝)) := by
        iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ [] _ iprop(emp) ?_)
        · iintro _; iapply larg_byValue
          ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat cVal.toNat) gcU64Ty $$ []; { itrivial }
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc
          iintro %vc %tc ⟨%hvc, %htc⟩; subst hvc htc
          ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [] Hnil
          iintro %vs %hvs; subst hvs; ipureintro; rfl
        · itrivial
      ihave Ha1 := Hargs1
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hpre Hk] Ha1
      iintro %vs %hvs; subst hvs
      isplitr
      · ipureintro
        refine ⟨hprog ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, hret_abi, by rw [hcallee_args]; rfl, ?_⟩
        intro loc cval cty' hmem
        rw [hcallee_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl, rfl⟩
        exact ⟨gcU64Ty, hcallee_arg1, by cbv, gc_u64_wf _⟩
      isplitr; · (dsimp only [listSep]; isplitr; { iapply gc_u64_val_valid }; itrivial)
      isplitl [Hpre]; · iexact Hpre
      iintro %rv Hpost Hp_d %st' %hsr'
      irevert Hp_d; rw [gc_stackPlace_widen_eq]; iintro Hp_d
      iapply Hk $$ %rv Hpost Hp_d %st' []; ipureintro; exact hsr'

theorem gcMain_step_call_box_new
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst : Nat} {dty cty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {cVal : UInt64} {iv : Int}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp,
               args := [.Const { kind := .Integer { value := iv, ty := .Unsigned .U64 }, ty := cty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function)
    (hcallee_get0 : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = .Rust)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some gcBoxU64Ty)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty)
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec (gcProgCtxOf env0 hprog) TermPost calleeMfn spec)
    (hpost_box : ∀ rv, spec.Post ci.γt rv ⊢@{IProp GF}
      ∃ (aid : AllocId) (ptr : MrThinPtr),
        ⌜rv = .Ptr (ptr.widen none) ∧ 0 < ptr.addr ∧ gcAl8.isAligned ptr.addr = true ∧
          SpecInt.inBounds (ptr.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
          SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
          ptr.provenance = some (aid, ())⌝ ∗
        stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 ∗
        live_place_pts X86_64 env0 { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Int (Int.ofNat cVal.toNat)) gcU64Ty)
    (hno_c : checkCallRegularAbi containersCrate fp .C = false)
    (hcallee_gc : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp calleeName = true)
    (hres_c : checkAllMatchingPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv cty gcU64Ty = true)
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcBoxU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = mainMfn)
    (id_d : AllocId) (ba_d : Address) (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (hiv : iv = Int.ofNat cVal.toNat := by rfl) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    alloc_info (T := X86_64) id_d .Stack ba_d gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcBoxU64Ty -∗
    spec.Pre ci.γt [(.Int (Int.ofNat cVal.toNat), gcU64Ty)] -∗
    ((∀ (aid : AllocId) (ptr : MrThinPtr),
      ⌜0 < ptr.addr ∧ gcAl8.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + 8) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ())⌝ -∗
      live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) (.Ptr (ptr.widen none)) gcBoxU64Ty -∗
      stackSlotTok X86_64 aid .Heap ptr.addr gcSz8 gcAl8 -∗
      live_place_pts X86_64 pc0.env { ptr := ptr.widen none, aligned := true } (.own 1)
        (.Int (Int.ofNat cVal.toNat)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  subst hiv; intro pc0 ctx; iintro #Hinfo_d Hun_d Hpre Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gc_localPlace_of_allocInfo fr dst id_d ba_d gcBoxU64Ty gcSz8 gcAl8 (hfn ▸ hmfn_dst) hget_d $$ Hinfo_d
  have hcallee_get : env0.prog.functions.get calleeName = some calleeMfn := hprog ▸ hcallee_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hcallee_get0
  have hdom_c : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci]
    exact hfn_dom calleeName calleeMfn hcallee_get
  iapply (Iris.BI.later_intro.trans (last_call_lfn_uninit rfl fp rfl (gc_regularDirectCall_of_checkGc ctx hcallee_gc) hdom_c spec _ (.refl _)))
  iintro %callee %cc %cargs %mDest %fnName %callee_fn %mArgs %mmDest %⟨hfp, habi, hcargs, hdest_l, hci, hfn_p, hargs_i, hdest_i⟩
  have hmDest := gc_placeLowers_local hdest_l; subst hmDest; rw [gc_placeInst_local hdest_i]
  have hfn_eq := gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci; subst hfn_eq
  rw [hcallee_get] at hfn_p; injection hfn_p with hcf; subst hcf
  have hcc_eq : cc = .Rust := by
    cases cc with | Rust => rfl | C => exfalso; change checkCallRegularAbi containersCrate fp .C = true at habi; rw [hno_c] at habi; cases habi
  subst hcc_eq
  obtain ⟨pt_c, rfl, hty_c⟩ := gc_callArgsLowers_1constInt hcargs
  have hr_c := resolvePolyTy_of_tyLowers_checkGc hres_c hty_c
  cases hargs_i with
  | cons ha1 hnil =>
    cases hnil
    cases ha1 with
    | byValue _ mv1 hvi1 =>
      rw [gc_valueInst_constInt (expectedTy := gcU64Ty) hr_c rfl hvi1]
      isplitr; · iapply hspec
      ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d gcBoxU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpre Hk] Hpl_d
      iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      isplitl [Hun_d]; · iexact Hun_d
      have Hargs1 : ⊢@{IProp GF}
          LArgListWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid ci.entryMask ci.entryMask st.th
            [.ByValue (.Constant (.Int (Int.ofNat cVal.toNat)) gcU64Ty)]
            (fun evalArgs => iprop(⌜evalArgs = [(.Int (Int.ofNat cVal.toNat), gcU64Ty)]⌝)) := by
        iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th _ [] _ iprop(emp) ?_)
        · iintro _; iapply larg_byValue
          ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat cVal.toNat) gcU64Ty $$ []; { itrivial }
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hc
          iintro %vc %tc ⟨%hvc, %htc⟩; subst hvc htc
          ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; { itrivial }
          iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [] Hnil
          iintro %vs %hvs; subst hvs; ipureintro; rfl
        · itrivial
      ihave Ha1 := Hargs1
      iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hpre Hk] Ha1
      iintro %vs %hvs; subst hvs
      iexists gcBoxU64Ty
      isplitr
      · ipureintro
        refine ⟨hprog ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, by cbv, by rw [hcallee_args]; rfl, ?_⟩
        intro loc cval cty' hmem
        rw [hcallee_args] at hmem; simp at hmem; rcases hmem with ⟨rfl, rfl, rfl⟩
        exact ⟨gcU64Ty, hcallee_arg1, by cbv, gc_u64_wf _⟩
      isplitr; · (dsimp only [listSep]; isplitr; { iapply gc_u64_val_valid }; itrivial)
      isplitl [Hpre]; · iexact Hpre
      iintro %rv Hpost Hp_d
      icases hpost_box rv $$ Hpost with ⟨%aid, %ptr, %⟨hrv, hp_pos, hp_al, hp_inb8, hp_inb0, hp_prov⟩, Htok_h, Hp_h⟩
      subst hrv
      icases stackSlotTok_extract_info aid .Heap ptr.addr gcSz8 gcAl8 $$ Htok_h with ⟨Htok_h, #Hinfo_h⟩
      let hPlace : MrPlace := { ptr := ptr.widen none, aligned := true }
      ihave #Hinb_h := gcMain_heapPlace_inbounds8 aid ptr hp_prov $$ Hinfo_h
      let D_box : IProp GF := iprop(live_place_pts X86_64 pc0.env hPlace (.own 1) (.Int (Int.ofNat cVal.toNat)) gcU64Ty ∗
        live_place_inbounds X86_64 hPlace gcSz8)
      have hDeref_box : D_box ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr.widen none)) gcBoxU64Ty).run) @>
          langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_box }} :=
        live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPlace (.own 1)
          (.Int (Int.ofNat cVal.toNat)) gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout
      isplit
      · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
        rcases gc_sameRuntime_frame hsrV hst with ⟨frV, hstV, hfnV, hlocV⟩
        ihave #Hlp_dV := gc_localPlace_of_allocInfo frV dst id_d ba_d gcBoxU64Ty gcSz8 gcAl8 (by rw [hfnV, hfn]; exact hmfn_dst) (hlocV ▸ hget_d) $$ Hinfo_d
        iapply (lstmt_validate_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV (.Local ⟨mkName dst⟩) false _ _ .rfl)
        ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_d ba_d gcBoxU64Ty gcSz8 gcAl8 (by rw [hstV, Thread.curFrame_append_singleton]) $$ Hlp_dV
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Htok_h Hp_h Hk] Hpl_dV
        iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
        iexists (.Ptr (ptr.widen none)), D_box
        isplitr
        · ipureintro
          exact ⟨gc_boxU64_wf _, containers_widePtrWf, ⟨ci.callers ++ [ci.caller_fr], frV, congrArg Thread.stack hstV⟩, hDeref_box⟩
        isplitl [Hp_d]; · iexact Hp_d
        isplitl [Hp_h]; · (dsimp only [D_box]; iframe Hp_h Hinb_h)
        iintro ⟨Hp_d, Hp_h, _⟩
        isplitr; · (ipureintro; rfl)
        iintro %st' %hsr'
        iapply Hk $$ %aid %ptr [] Hp_d Htok_h Hp_h %st' []
        · ipureintro; exact ⟨hp_pos, hp_al, hp_inb8, hp_inb0, hp_prov⟩
        · ipureintro; exact hsr'
      · iintro %_ %_ %_ %st' %hsr'
        iapply Hk $$ %aid %ptr [] Hp_d Htok_h Hp_h %st' []
        · ipureintro; exact ⟨hp_pos, hp_al, hp_inb8, hp_inb0, hp_prov⟩
        · ipureintro; exact hsr'

theorem gcMain_step_call1_move_noSafe
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function) (expCc : CallingConvention)
    (argTy retTy : MiniRust.Ty) (argSz : Specr.Size)
    (hcallee_get0 : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = expCc)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some retTy)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some argTy)
    (harg_abi : checkAbiCompatibility argTy argTy = .ret true)
    (hret_abi : checkAbiCompatibility retTy retTy = .ret true)
    (harg_wf : argTy.Wf X86_64 containersMonoProg) (harg_noSafe : argTy.hasNoSafePtrs = true)
    (hret_wf : retTy.Wf X86_64 containersMonoProg) (hret_noSafe : retTy.hasNoSafePtrs = true)
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec (gcProgCtxOf env0 hprog) TermPost calleeMfn spec)
    (habi_chk : ∀ cc, checkCallRegularAbi containersCrate fp cc = true → cc = expCc)
    (hcallee_gc : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp calleeName = true)
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some retTy)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩)
    (argVal : MrValue) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    localPlace X86_64 fr src id_s ba_s argTy argSz gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) retTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argVal argTy -∗
    spec.Pre ci.γt [(argVal, argTy)] -∗
    ((∀ rv, spec.Post ci.γt rv -∗
      live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv retTy -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hlp_s Hun_d Hp_s Hpre Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  have hcallee_get : env0.prog.functions.get calleeName = some calleeMfn := hprog ▸ hcallee_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hcallee_get0
  have hdom_c : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci]
    exact hfn_dom calleeName calleeMfn hcallee_get
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl rfl retTy
    ⟨ba_d, some (id_d, ())⟩ hmfn_dst (hprog ▸ hret_wf) hret_noSafe
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_d⟩ fp rfl
    (gc_regularDirectCall_of_checkGc ctx hcallee_gc) hdom_c spec _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq := gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci; subst hfn_eq
  rw [hcallee_get] at hfn_p; injection hfn_p with hcf; subst hcf
  have hcc_eq : cc = expCc := habi_chk cc habi
  subst hcc_eq
  rw [gc_callArgsLowers_1moveLocal hcargs] at hargs_i
  cases hargs_i with
  | cons ha1 hnil =>
    cases hnil
    cases ha1 with
    | inPlace _ mmP hpi1 =>
      rw [gc_placeInst_local hpi1]
      isplitr; · iapply hspec
      isplitl [Hun_d]; · (rw [gc_stackPlace_widen_eq]; iexact Hun_d)
      iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
        st.th (.InPlace (.Local ⟨mkName src⟩)) [] _
        iprop(localPlace X86_64 fr src id_s ba_s argTy argSz gcAl8 ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argVal argTy ∗
          spec.Pre ci.γt [(argVal, argTy)] ∗
          (∀ rv, spec.Post ci.γt rv -∗
            live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv retTy -∗
            live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argTy -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))
      · refine larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st.th (.Local ⟨mkName src⟩) _ _ ?_
        iintro ⟨#Hlp_si, Hp_s, Hpre, Hk⟩
        ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st.th fr src id_s ba_s argTy argSz gcAl8 hcur $$ Hlp_si
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s Hpre Hk] Hpl_s
        iintro %ps %tys ⟨%hps, %htys⟩; subst ps; rw [htys]
        iexists argVal
        isplitr; · (ipureintro; exact ⟨hprog ▸ harg_wf, harg_noSafe⟩)
        isplitl [Hp_s]; · iexact Hp_s
        iintro ⟨Hun_s, #Hvv_s⟩
        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; · itrivial
        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun_s Hpre Hk] Hnil
        iintro %restA %hrestA; subst restA
        isplitr
        · ipureintro
          refine ⟨hprog ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, hret_abi, by rw [hcallee_args]; rfl, ?_⟩
          intro loc cval cty' hmem
          rw [hcallee_args, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
          have hloc_eq := congrArg Prod.fst hmem
          have hcty_eq := congrArg (fun p : LocalName × MrValue × MiniRust.Ty => p.2.2) hmem
          dsimp only at hloc_eq hcty_eq; rw [hloc_eq, hcty_eq]
          exact ⟨argTy, hcallee_arg1, harg_abi, hprog ▸ harg_wf⟩
        isplitr; · (dsimp only [listSep]; isplitr; { iexact Hvv_s }; itrivial)
        isplitl [Hpre]; · iexact Hpre
        iintro %rv Hpost Hp_d %st' %hsr'
        irevert Hp_d; rw [gc_stackPlace_widen_eq]; iintro Hp_d
        iapply Hk $$ %rv Hpost Hp_d Hun_s %st' []; ipureintro; exact hsr'
      · iframe Hlp_s Hp_s Hpre Hk

theorem gcMain_step_call1_move_ptr_retU64
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst src : Nat} {dty sty : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp, args := [.Move { kind := .Local src, ty := sty }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function)
    (argTy : MiniRust.Ty) (argSz : Specr.Size) (argVal : MrValue) (D : IProp GF)
    (hcallee_get0 : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = .Rust)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some gcU64Ty)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some argTy)
    (harg_abi : checkAbiCompatibility argTy argTy = .ret true)
    (harg_wf : argTy.Wf X86_64 containersMonoProg)
    (hDeref : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (env0.checkValueDerefLang argVal argTy).run) @>
      langH X86_64 (threadWP env0 TermPost) NoErrPost; ⊤ {{ fun _ => D }})
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec (gcProgCtxOf env0 hprog) TermPost calleeMfn spec)
    (hno_c : checkCallRegularAbi containersCrate fp .C = false)
    (hcallee_gc : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp calleeName = true)
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d id_s : AllocId) (ba_d ba_s : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    localPlace X86_64 fr src id_s ba_s argTy argSz gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argVal argTy -∗
    D -∗
    (D -∗ spec.Pre ci.γt [(argVal, argTy)]) -∗
    ((∀ rv, spec.Post ci.γt rv -∗
      live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv gcU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx; iintro #Hlp_s Hun_d Hp_s HD HmkPre Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  have hcallee_get : env0.prog.functions.get calleeName = some calleeMfn := hprog ▸ hcallee_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hcallee_get0
  have hdom_c : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci]
    exact hfn_dom calleeName calleeMfn hcallee_get
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl rfl gcU64Ty
    ⟨ba_d, some (id_d, ())⟩ hmfn_dst (gc_u64_wf _) gc_u64_noSafePtrs
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_d⟩ fp rfl
    (gc_regularDirectCall_of_checkGc ctx hcallee_gc) hdom_c spec _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq := gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci; subst hfn_eq
  rw [hcallee_get] at hfn_p; injection hfn_p with hcf; subst hcf
  have hcc_eq : cc = .Rust := by
    cases cc with | Rust => rfl | C => exfalso; change checkCallRegularAbi containersCrate fp .C = true at habi; rw [hno_c] at habi; cases habi
  subst hcc_eq
  rw [gc_callArgsLowers_1moveLocal hcargs] at hargs_i
  cases hargs_i with
  | cons ha1 hnil =>
    cases hnil
    cases ha1 with
    | inPlace _ mmP hpi1 =>
      rw [gc_placeInst_local hpi1]
      isplitr; · iapply hspec
      isplitl [Hun_d]; · (rw [gc_stackPlace_widen_eq]; iexact Hun_d)
      iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
        st.th (.InPlace (.Local ⟨mkName src⟩)) [] _
        iprop(localPlace X86_64 fr src id_s ba_s argTy argSz gcAl8 ∗
          live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argVal argTy ∗ D ∗
          (D -∗ spec.Pre ci.γt [(argVal, argTy)]) ∗
          (∀ rv, spec.Post ci.γt rv -∗
            live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv gcU64Ty -∗
            live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) argTy -∗
            ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))
      · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st.th (.Local ⟨mkName src⟩) _ _ ?_
        iintro ⟨#Hlp_si, Hp_s, HD, HmkPre, Hk⟩
        ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
          st.th fr src id_s ba_s argTy argSz gcAl8 hcur $$ Hlp_si
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s HD HmkPre Hk] Hpl_s
        iintro %ps %tys ⟨%hps, %htys⟩; subst ps; rw [htys]
        iexists argVal, D
        isplitr; · (ipureintro; exact ⟨hprog ▸ harg_wf, hDeref⟩)
        isplitl [Hp_s]; · iexact Hp_s
        isplitl [HD]; · iexact HD
        iintro ⟨Hun_s, #Hvv_s, HD⟩
        ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; · itrivial
        iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun_s HD HmkPre Hk] Hnil
        iintro %restA %hrestA; subst restA
        isplitr
        · ipureintro
          refine ⟨hprog ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, by cbv, by rw [hcallee_args]; rfl, ?_⟩
          intro loc cval cty' hmem
          rw [hcallee_args, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hmem
          have hloc_eq := congrArg Prod.fst hmem
          have hcty_eq := congrArg (fun p : LocalName × MrValue × MiniRust.Ty => p.2.2) hmem
          dsimp only at hloc_eq hcty_eq; rw [hloc_eq, hcty_eq]
          exact ⟨argTy, hcallee_arg1, harg_abi, hprog ▸ harg_wf⟩
        isplitr; · (dsimp only [listSep]; isplitr; { iexact Hvv_s }; itrivial)
        isplitl [HD HmkPre]; · (iapply HmkPre $$ HD)
        iintro %rv Hpost Hp_d %st' %hsr'
        irevert Hp_d; rw [gc_stackPlace_widen_eq]; iintro Hp_d
        iapply Hk $$ %rv Hpost Hp_d Hun_s %st' []; ipureintro; exact hsr'
      · iframe Hlp_s Hp_s HD HmkPre Hk

theorem gcMain_step_call_box_add
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)}
    {TermPost : TerminationInfo → IProp GF}
    {dst s1 s2 : Nat} {dty t1 t2 : MiniRust.LLBC.Ty} {fp : MiniRust.LLBC.FnPtr}
    {onUnwind : MiniRust.LLBC.Block} {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 (mainAstCtx env0 hprog) ci
      (.Call { func := .Regular fp,
               args := [.Move { kind := .Local s1, ty := t1 }, .Move { kind := .Local s2, ty := t2 }] }
        { kind := .Local dst, ty := dty } onUnwind :: rest)}
    (calleeName : FnName) (calleeMfn : Function)
    (hcallee_get0 : containersMonoProg.functions.get calleeName = some calleeMfn)
    (hcallee_cc : calleeMfn.calling_convention = .Rust)
    (hcallee_ret : calleeMfn.locals.get calleeMfn.ret = some gcU64Ty)
    (hcallee_args : calleeMfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩])
    (hcallee_arg1 : calleeMfn.locals.get ⟨mkName 1⟩ = some gcBoxU64Ty)
    (hcallee_arg2 : calleeMfn.locals.get ⟨mkName 2⟩ = some gcBoxU64Ty)
    (aid1 aid2 : AllocId) (ptr1 ptr2 : MrThinPtr) (x y : UInt64)
    (hp1_prov : ptr1.provenance = some (aid1, ()))
    (hp2_prov : ptr2.provenance = some (aid2, ()))
    (spec : LFnSpec GF)
    (hspec : ⊢@{IProp GF} lfn_spec (gcProgCtxOf env0 hprog) TermPost calleeMfn spec)
    (hno_c : checkCallRegularAbi containersCrate fp .C = false)
    (hcallee_gc : checkAllLoweredCalleesResolveToGc containersCrate containersProgBundle containersFullMainTbl emptyMonoEnv fp calleeName = true)
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    (hmfn_dst : mainMfn.locals.get ⟨mkName dst⟩ = some gcU64Ty)
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_d id_1 id_2 : AllocId) (ba_d ba_1 ba_2 : Address)
    (hget_d : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_d, some (id_d, ())⟩) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    let hPl1 : MrPlace := { ptr := ptr1.widen none, aligned := true }
    let hPl2 : MrPlace := { ptr := ptr2.widen none, aligned := true }
    localPlace X86_64 fr s1 id_1 ba_1 gcBoxU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr s2 id_2 ba_2 gcBoxU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) (.Ptr (ptr1.widen none)) gcBoxU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) (.Ptr (ptr2.widen none)) gcBoxU64Ty -∗
    stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 -∗
    live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
    stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 -∗
    live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
    (stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 -∗
      live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
      stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 -∗
      live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
      spec.Pre ci.γt [(.Ptr (ptr1.widen none), gcBoxU64Ty), (.Ptr (ptr2.widen none), gcBoxU64Ty)]) -∗
    ((∀ rv, spec.Post ci.γt rv -∗
      live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv gcU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) gcBoxU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) gcBoxU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro pc0 ctx hPl1 hPl2
  iintro #Hlp_1 #Hlp_2 Hun_d Hp_1 Hp_2 Htok_h1 Hp_h1 Htok_h2 Hp_h2 HmkPre Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  icases stackSlotTok_extract_info aid1 .Heap ptr1.addr gcSz8 gcAl8 $$ Htok_h1 with ⟨Htok_h1, #Hinfo_h1⟩
  icases stackSlotTok_extract_info aid2 .Heap ptr2.addr gcSz8 gcAl8 $$ Htok_h2 with ⟨Htok_h2, #Hinfo_h2⟩
  ihave #Hinb_h1 := gcMain_heapPlace_inbounds8 aid1 ptr1 hp1_prov $$ Hinfo_h1
  ihave #Hinb_h2 := gcMain_heapPlace_inbounds8 aid2 ptr2 hp2_prov $$ Hinfo_h2
  let D1 : IProp GF := iprop(live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗ live_place_inbounds X86_64 hPl1 gcSz8)
  let D2 : IProp GF := iprop(live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty ∗ live_place_inbounds X86_64 hPl2 gcSz8)
  have hDeref1 : D1 ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr1.widen none)) gcBoxU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D1 }} :=
    live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPl1 (.own 1)
      (.Int (Int.ofNat x.toNat)) gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout
  have hDeref2 : D2 ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr (ptr2.widen none)) gcBoxU64Ty).run) @>
      langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D2 }} :=
    live_checkValueDeref_ptr_sized (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env hPl2 (.own 1)
      (.Int (Int.ofNat y.toNat)) gcU64Ty (.Box gcU64Pointee) gcU64Pointee gcSz8 gcAl8 rfl rfl gc_u64_layout
  have hcallee_get : env0.prog.functions.get calleeName = some calleeMfn := hprog ▸ hcallee_get0
  have hwf_vsz := function_wf_of_initOk containersMonoProg_initOk hcallee_get0
  have hdom_c : ∀ callee fnName,
      FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun callee fnName hfp hci => by
    rw [gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci]
    exact hfn_dom calleeName calleeMfn hcallee_get
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := dst) rfl rfl gcU64Ty
    ⟨ba_d, some (id_d, ())⟩ hmfn_dst (gc_u64_wf _) gc_u64_noSafePtrs
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_d⟩ fp rfl
    (gc_regularDirectCall_of_checkGc ctx hcallee_gc) hdom_c spec _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_p, hargs_i⟩
  have hfn_eq := gc_calleeInst_of_fnPtrGc hcallee_gc hfp hci; subst hfn_eq
  rw [hcallee_get] at hfn_p; injection hfn_p with hcf; subst hcf
  have hcc_eq : cc = .Rust := by
    cases cc with | Rust => rfl | C => exfalso; change checkCallRegularAbi containersCrate fp .C = true at habi; rw [hno_c] at habi; cases habi
  subst hcc_eq
  rw [gc_callArgsLowers_2moveLocal hcargs] at hargs_i
  cases hargs_i with
  | cons ha1 hl2 =>
    cases hl2 with
    | cons ha2 hnil =>
      cases hnil
      cases ha1 with
      | inPlace _ mmP1 hpi1 =>
        cases ha2 with
        | inPlace _ mmP2 hpi2 =>
          rw [gc_placeInst_local hpi1, gc_placeInst_local hpi2]
          isplitr; · iapply hspec
          isplitl [Hun_d]; · (rw [gc_stackPlace_widen_eq]; iexact Hun_d)
          let RestBoxAdd : IProp GF := iprop(
            localPlace X86_64 fr s2 id_2 ba_2 gcBoxU64Ty gcSz8 gcAl8 ∗
            live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) (.Ptr (ptr2.widen none)) gcBoxU64Ty ∗
            stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 ∗
            stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 ∗ D2 ∗
            (stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 -∗
              live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
              stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 -∗
              live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
              spec.Pre ci.γt [(.Ptr (ptr1.widen none), gcBoxU64Ty), (.Ptr (ptr2.widen none), gcBoxU64Ty)]) ∗
            (∀ rv, spec.Post ci.γt rv -∗
              live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv gcU64Ty -∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) gcBoxU64Ty -∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) gcBoxU64Ty -∗
              ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st'))
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
            st.th (.InPlace (.Local ⟨mkName s1⟩)) [.InPlace (.Local ⟨mkName s2⟩)] _
            iprop(localPlace X86_64 fr s1 id_1 ba_1 gcBoxU64Ty gcSz8 gcAl8 ∗
              live_place_pts X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) (.Ptr (ptr1.widen none)) gcBoxU64Ty ∗ D1 ∗ RestBoxAdd))
          · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st.th (.Local ⟨mkName s1⟩) _ _ ?_
            iintro ⟨#Hlp_1i, Hp_1, HD1, Hrest⟩
            ihave Hpl_1 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st.th fr s1 id_1 ba_1 gcBoxU64Ty gcSz8 gcAl8 hcur $$ Hlp_1i
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_1 HD1 Hrest] Hpl_1
            iintro %p1 %ty1 ⟨%hp1, %hty1⟩; subst p1 ty1
            iexists (.Ptr (ptr1.widen none)), D1
            isplitr; · (ipureintro; exact ⟨gc_boxU64_wf _, hDeref1⟩)
            isplitl [Hp_1]; · iexact Hp_1
            isplitl [HD1]; · iexact HD1
            iintro ⟨Hun_1, #Hvv_1, Hp_h1, _⟩
            icases Hrest with ⟨#Hlp_2i, Hp_2, Htok_h1, Htok_h2, HD2, HmkPre, Hk⟩
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
              st.th (.InPlace (.Local ⟨mkName s2⟩)) [] _
              iprop(localPlace X86_64 fr s2 id_2 ba_2 gcBoxU64Ty gcSz8 gcAl8 ∗
                val_valid X86_64 pc0.env (.Ptr (ptr1.widen none)) gcBoxU64Ty ∗
                live_place_pts X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) (.Ptr (ptr2.widen none)) gcBoxU64Ty ∗ D2 ∗
                live_place_pts_uninit X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) gcBoxU64Ty ∗
                stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 ∗
                live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
                stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 ∗
                (stackSlotTok X86_64 aid1 .Heap ptr1.addr gcSz8 gcAl8 -∗
                  live_place_pts X86_64 pc0.env hPl1 (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
                  stackSlotTok X86_64 aid2 .Heap ptr2.addr gcSz8 gcAl8 -∗
                  live_place_pts X86_64 pc0.env hPl2 (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty -∗
                  spec.Pre ci.γt [(.Ptr (ptr1.widen none), gcBoxU64Ty), (.Ptr (ptr2.widen none), gcBoxU64Ty)]) ∗
                (∀ rv, spec.Post ci.γt rv -∗
                  live_place_pts X86_64 pc0.env (stackPlace id_d ba_d) (.own 1) rv gcU64Ty -∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id_1 ba_1) (.own 1) gcBoxU64Ty -∗
                  live_place_pts_uninit X86_64 pc0.env (stackPlace id_2 ba_2) (.own 1) gcBoxU64Ty -∗
                  ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')))
            · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st.th (.Local ⟨mkName s2⟩) _ _ ?_
              iintro ⟨#Hlp_2i', #Hvv_1, Hp_2, HD2, Hun_1, Htok_h1, Hp_h1, Htok_h2, HmkPre, Hk⟩
              ihave Hpl_2 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st.th fr s2 id_2 ba_2 gcBoxU64Ty gcSz8 gcAl8 hcur $$ Hlp_2i'
              iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                [Hp_2 HD2 Hun_1 Htok_h1 Hp_h1 Htok_h2 HmkPre Hk] Hpl_2
              iintro %p2 %ty2 ⟨%hp2, %hty2⟩; subst p2 ty2
              iexists (.Ptr (ptr2.widen none)), D2
              isplitr; · (ipureintro; exact ⟨gc_boxU64_wf _, hDeref2⟩)
              isplitl [Hp_2]; · iexact Hp_2
              isplitl [HD2]; · iexact HD2
              iintro ⟨Hun_2, #Hvv_2, Hp_h2, _⟩
              ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; · itrivial
              iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$
                [Hun_1 Hun_2 Htok_h1 Hp_h1 Htok_h2 Hp_h2 HmkPre Hk] Hnil
              iintro %restA %hrestA; subst restA
              isplitr
              · ipureintro
                refine ⟨hprog ▸ hwf_vsz.1, hwf_vsz.2, hcallee_cc.symm, hcallee_ret, by cbv, by rw [hcallee_args]; rfl, ?_⟩
                intro loc cval cty' hmem
                rw [hcallee_args] at hmem
                change (loc, cval, cty') ∈ [(⟨mkName 1⟩, .Ptr (ptr1.widen none), gcBoxU64Ty), (⟨mkName 2⟩, .Ptr (ptr2.widen none), gcBoxU64Ty)] at hmem
                simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hmem
                rcases hmem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
                · exact ⟨gcBoxU64Ty, hcallee_arg1, by cbv, gc_boxU64_wf _⟩
                · exact ⟨gcBoxU64Ty, hcallee_arg2, by cbv, gc_boxU64_wf _⟩
              isplitr; · (dsimp only [listSep]; isplitr; { iexact Hvv_1 }; isplitr; { iexact Hvv_2 }; itrivial)
              isplitl [Htok_h1 Hp_h1 Htok_h2 Hp_h2 HmkPre]
              · iapply HmkPre $$ Htok_h1 Hp_h1 Htok_h2 Hp_h2
              iintro %rv Hpost Hp_d %st' %hsr'
              irevert Hp_d; rw [gc_stackPlace_widen_eq]; iintro Hp_d
              iapply Hk $$ %rv Hpost Hp_d Hun_1 Hun_2 %st' []; ipureintro; exact hsr'
            · iframe Hlp_2i Hvv_1 Hp_2 HD2 Hun_1 Htok_h1 Hp_h1 Htok_h2 HmkPre Hk
          · dsimp only [D1, D2, RestBoxAdd]
            iframe Hlp_1 Hlp_2 Hp_1 Hp_h1 Hinb_h1 Hp_2 Htok_h1 Htok_h2 Hp_h2 Hinb_h2 HmkPre Hk

end MainAstSteppers

/-! ## Section 3: Cached `mainMfn` Local Types, Callee/VTable Metadata, & Phases 1–3 -/

section MainCachedFacts

theorem mainMfn_ret : mainMfn.ret = ⟨mkName 0⟩ := by gc_eq
theorem mainMfn_args : mainMfn.args = [] := by gc_eq
theorem mainMfn_cc : mainMfn.calling_convention = .Rust := by gc_eq

theorem mainMfn_l0 : mainMfn.locals.get ⟨mkName 0⟩ = some gcUnitTy := by gc_eq
theorem mainMfn_l1 : mainMfn.locals.get ⟨mkName 1⟩ = some gcArr3U64Ty := by gc_eq
theorem mainMfn_l2 : mainMfn.locals.get ⟨mkName 2⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l3 : mainMfn.locals.get ⟨mkName 3⟩ = some gcRefShrArr3U64Ty := by gc_eq
theorem mainMfn_l4 : mainMfn.locals.get ⟨mkName 4⟩ = some gcRefShrArr3U64Ty := by gc_eq
theorem mainMfn_l5 : mainMfn.locals.get ⟨mkName 5⟩ = some gcNonZeroU64Ty := by gc_eq
theorem mainMfn_l6 : mainMfn.locals.get ⟨mkName 6⟩ = some gcOptNonZeroU64Ty := by gc_eq
theorem mainMfn_l7 : mainMfn.locals.get ⟨mkName 7⟩ = some gcNonZeroU64Ty := by gc_eq
theorem mainMfn_l8 : mainMfn.locals.get ⟨mkName 8⟩ = some gcOptNonZeroU64Ty := by gc_eq
theorem mainMfn_l9 : mainMfn.locals.get ⟨mkName 9⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l10 : mainMfn.locals.get ⟨mkName 10⟩ = some gcNonZeroU64Ty := by gc_eq
theorem mainMfn_l11 : mainMfn.locals.get ⟨mkName 11⟩ = some (.Array gcNonZeroU64Ty 2) := by gc_eq
theorem mainMfn_l12 : mainMfn.locals.get ⟨mkName 12⟩ = some gcNonZeroU64Ty := by gc_eq
theorem mainMfn_l13 : mainMfn.locals.get ⟨mkName 13⟩ = some gcNonZeroU64Ty := by gc_eq
theorem mainMfn_l14 : mainMfn.locals.get ⟨mkName 14⟩ = some gcRefShrSliceU64Ty := by gc_eq
theorem mainMfn_l15 : mainMfn.locals.get ⟨mkName 15⟩ = some gcRefShrArr3U64Ty := by gc_eq
theorem mainMfn_l16 : mainMfn.locals.get ⟨mkName 16⟩ = some gcRefShrArr3U64Ty := by gc_eq
theorem mainMfn_l17 : mainMfn.locals.get ⟨mkName 17⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l18 : mainMfn.locals.get ⟨mkName 18⟩ = some gcRefShrSliceU64Ty := by gc_eq
theorem mainMfn_l19 : mainMfn.locals.get ⟨mkName 19⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l20 : mainMfn.locals.get ⟨mkName 20⟩ = some gcBoxU64Ty := by gc_eq
theorem mainMfn_l21 : mainMfn.locals.get ⟨mkName 21⟩ = some gcBoxU64Ty := by gc_eq
theorem mainMfn_l22 : mainMfn.locals.get ⟨mkName 22⟩ = some gcStructU64Ty := by gc_eq
theorem mainMfn_l23 : mainMfn.locals.get ⟨mkName 23⟩ = some gcStructU64Ty := by gc_eq
theorem mainMfn_l24 : mainMfn.locals.get ⟨mkName 24⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l25 : mainMfn.locals.get ⟨mkName 25⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l26 : mainMfn.locals.get ⟨mkName 26⟩ = some gcRefShrDynEvalTy := by gc_eq
theorem mainMfn_l27 : mainMfn.locals.get ⟨mkName 27⟩ = some gcRefShrStructU64Ty := by gc_eq
theorem mainMfn_l28 : mainMfn.locals.get ⟨mkName 28⟩ = some gcRefShrStructU64Ty := by gc_eq
theorem mainMfn_l29 : mainMfn.locals.get ⟨mkName 29⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l30 : mainMfn.locals.get ⟨mkName 30⟩ = some gcRefShrDynEvalTy := by gc_eq
theorem mainMfn_l31 : mainMfn.locals.get ⟨mkName 31⟩ = some gcRefShrStructU64Ty := by gc_eq
theorem mainMfn_l32 : mainMfn.locals.get ⟨mkName 32⟩ = some gcRefShrStructU64Ty := by gc_eq
theorem mainMfn_l33 : mainMfn.locals.get ⟨mkName 33⟩ = some gcTupleU64BoolTy := by gc_eq
theorem mainMfn_l34 : mainMfn.locals.get ⟨mkName 34⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l35 : mainMfn.locals.get ⟨mkName 35⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l36 : mainMfn.locals.get ⟨mkName 36⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l37 : mainMfn.locals.get ⟨mkName 37⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l38 : mainMfn.locals.get ⟨mkName 38⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l39 : mainMfn.locals.get ⟨mkName 39⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l40 : mainMfn.locals.get ⟨mkName 40⟩ = some gcTupleU64BoolTy := by gc_eq
theorem mainMfn_l41 : mainMfn.locals.get ⟨mkName 41⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l42 : mainMfn.locals.get ⟨mkName 42⟩ = some gcTupleU64BoolTy := by gc_eq
theorem mainMfn_l43 : mainMfn.locals.get ⟨mkName 43⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l44 : mainMfn.locals.get ⟨mkName 44⟩ = some gcTupleU64BoolTy := by gc_eq
theorem mainMfn_l45 : mainMfn.locals.get ⟨mkName 45⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l46 : mainMfn.locals.get ⟨mkName 46⟩ = some gcTupleU64BoolTy := by gc_eq
theorem mainMfn_l47 : mainMfn.locals.get ⟨mkName 47⟩ = some gcUnitTy := by gc_eq
theorem mainMfn_l48 : mainMfn.locals.get ⟨mkName 48⟩ = some gcU64Ty := by gc_eq
theorem mainMfn_l49 : mainMfn.locals.get ⟨mkName 49⟩ = some .Bool := by gc_eq

private theorem arraySum3Mfn_get : containersMonoProg.functions.get arraySum3Name = some arraySum3Mfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem arraySum3Mfn_cc : arraySum3Mfn.calling_convention = .Rust := by gc_eq
private theorem arraySum3Mfn_ret : arraySum3Mfn.locals.get arraySum3Mfn.ret = some gcU64Ty := by gc_eq
private theorem arraySum3Mfn_args : arraySum3Mfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem arraySum3Mfn_l1 : arraySum3Mfn.locals.get ⟨mkName 1⟩ = some gcRefShrArr3U64Ty := by gc_eq
private theorem nonZeroNewMfn_get : containersMonoProg.functions.get nonZeroNewName = some nonZeroNewMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem nonZeroNewMfn_cc : nonZeroNewMfn.calling_convention = .Rust := by gc_eq
private theorem nonZeroNewMfn_ret : nonZeroNewMfn.locals.get nonZeroNewMfn.ret = some gcOptNonZeroU64Ty := by gc_eq
private theorem nonZeroNewMfn_args : nonZeroNewMfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem nonZeroNewMfn_l1 : nonZeroNewMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty := by gc_eq
private theorem optUnwrapNzMfn_get : containersMonoProg.functions.get optUnwrapNzName = some optUnwrapNzMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem optUnwrapNzMfn_cc : optUnwrapNzMfn.calling_convention = .Rust := by gc_eq
private theorem optUnwrapNzMfn_ret : optUnwrapNzMfn.locals.get optUnwrapNzMfn.ret = some gcNonZeroU64Ty := by gc_eq
private theorem optUnwrapNzMfn_args : optUnwrapNzMfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem optUnwrapNzMfn_l1 : optUnwrapNzMfn.locals.get ⟨mkName 1⟩ = some gcOptNonZeroU64Ty := by gc_eq
private theorem firstOfTwoNzMfn_get : containersMonoProg.functions.get firstOfTwoNzName = some firstOfTwoNzMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem firstOfTwoNzMfn_cc : firstOfTwoNzMfn.calling_convention = .Rust := by gc_eq
private theorem firstOfTwoNzMfn_ret : firstOfTwoNzMfn.locals.get firstOfTwoNzMfn.ret = some gcNonZeroU64Ty := by gc_eq
private theorem firstOfTwoNzMfn_args : firstOfTwoNzMfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem firstOfTwoNzMfn_l1 : firstOfTwoNzMfn.locals.get ⟨mkName 1⟩ = some (.Array gcNonZeroU64Ty 2) := by gc_eq
private theorem nonZeroGetMfn_get : containersMonoProg.functions.get nonZeroGetName = some nonZeroGetMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem nonZeroGetMfn_cc : nonZeroGetMfn.calling_convention = .Rust := by gc_eq
private theorem nonZeroGetMfn_ret : nonZeroGetMfn.locals.get nonZeroGetMfn.ret = some gcU64Ty := by gc_eq
private theorem nonZeroGetMfn_args : nonZeroGetMfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem nonZeroGetMfn_l1 : nonZeroGetMfn.locals.get ⟨mkName 1⟩ = some gcNonZeroU64Ty := by gc_eq
private theorem sliceSumMfn_get : containersMonoProg.functions.get sliceSumName = some sliceSumMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
private theorem sliceSumMfn_cc : sliceSumMfn.calling_convention = .Rust := by gc_eq
private theorem sliceSumMfn_ret : sliceSumMfn.locals.get sliceSumMfn.ret = some gcU64Ty := by gc_eq
private theorem sliceSumMfn_args : sliceSumMfn.args = [⟨mkName 1⟩] := by gc_eq
private theorem sliceSumMfn_l1 : sliceSumMfn.locals.get ⟨mkName 1⟩ = some gcRefShrSliceU64Ty := by gc_eq
theorem gcMain_boxNewU64RealMfn_get : containersMonoProg.functions.get boxNewU64RealName = some boxNewU64RealMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_boxNewU64RealMfn_cc : boxNewU64RealMfn.calling_convention = .Rust := by gc_eq
theorem gcMain_boxNewU64RealMfn_ret : boxNewU64RealMfn.locals.get boxNewU64RealMfn.ret = some gcBoxU64Ty := by gc_eq
theorem gcMain_boxNewU64RealMfn_args : boxNewU64RealMfn.args = [⟨mkName 1⟩] := by gc_eq
theorem gcMain_boxNewU64RealMfn_l1 : boxNewU64RealMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty := by gc_eq
theorem gcMain_boxAddMfn_get : containersMonoProg.functions.get boxAddName = some boxAddMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_boxAddMfn_cc : boxAddMfn.calling_convention = .Rust := by gc_eq
theorem gcMain_boxAddMfn_ret : boxAddMfn.locals.get boxAddMfn.ret = some gcU64Ty := by gc_eq
theorem gcMain_boxAddMfn_args : boxAddMfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] := by gc_eq
theorem gcMain_boxAddMfn_l1 : boxAddMfn.locals.get ⟨mkName 1⟩ = some gcBoxU64Ty := by gc_eq
theorem gcMain_boxAddMfn_l2 : boxAddMfn.locals.get ⟨mkName 2⟩ = some gcBoxU64Ty := by gc_eq
theorem gcMain_evalDynMfn_get : containersMonoProg.functions.get evalDynName = some evalDynMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_evalDynMfn_cc : evalDynMfn.calling_convention = .Rust := by gc_eq
theorem gcMain_evalDynMfn_ret : evalDynMfn.locals.get evalDynMfn.ret = some gcU64Ty := by gc_eq
theorem gcMain_evalDynMfn_args : evalDynMfn.args = [⟨mkName 1⟩] := by gc_eq
theorem gcMain_evalDynMfn_l1 : evalDynMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy := by gc_eq
theorem gcMain_constValVtShimMfn_get : containersMonoProg.functions.get constValVtShimName = some constValVtShimMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_constValVtShimMfn_cc : constValVtShimMfn.calling_convention = .Rust := by gc_eq
theorem gcMain_constValVtShimMfn_ret : constValVtShimMfn.locals.get constValVtShimMfn.ret = some gcU64Ty := by gc_eq
theorem gcMain_constValVtShimMfn_args : constValVtShimMfn.args = [⟨mkName 1⟩] := by gc_eq
theorem gcMain_constValVtShimMfn_l1 : constValVtShimMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy := by gc_eq
theorem gcMain_doubleValVtShimRealMfn_get : containersMonoProg.functions.get doubleValVtShimRealName = some doubleValVtShimRealMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_doubleValVtShimRealMfn_cc : doubleValVtShimRealMfn.calling_convention = .Rust := by gc_eq
theorem gcMain_doubleValVtShimRealMfn_ret : doubleValVtShimRealMfn.locals.get doubleValVtShimRealMfn.ret = some gcU64Ty := by gc_eq
theorem gcMain_doubleValVtShimRealMfn_args : doubleValVtShimRealMfn.args = [⟨mkName 1⟩] := by gc_eq
theorem gcMain_doubleValVtShimRealMfn_l1 : doubleValVtShimRealMfn.locals.get ⟨mkName 1⟩ = some gcRefShrDynEvalTy := by gc_eq
theorem gcMain_printMfn_get : containersMonoProg.functions.get printName = some printMfn := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem gcMain_printMfn_cc : printMfn.calling_convention = .C := by gc_eq
theorem gcMain_printMfn_ret_ty : printMfn.locals.get printMfn.ret = some gcUnitTy := by gc_eq
theorem gcMain_printMfn_args_eq : printMfn.args = [⟨mkName 1⟩] := by gc_eq
theorem gcMain_printMfn_l1_ty : printMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty := by gc_eq

private def gcDummyVt : VTable :=
  { trait_name := ⟨mkName 0⟩, size := gcSz8, align := gcAl8, cells := [], methods := SpecMap.empty }
noncomputable def constValVt : VTable := (containersMonoProg.vtables.get ⟨mkName 0⟩).getD gcDummyVt
noncomputable def doubleValVt : VTable := (containersMonoProg.vtables.get ⟨mkName 2⟩).getD gcDummyVt
theorem constValVt_get : containersMonoProg.vtables.get ⟨mkName 0⟩ = some constValVt := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem constValVt_tr : constValVt.trait_name = gcDynEvalTraitName := by gc_eq
theorem constValVt_sz : constValVt.size = gcSz8 := by gc_eq
theorem constValVt_al : constValVt.align = gcAl8 := by gc_eq
theorem constValVt_m3 : constValVt.methods.get ⟨mkName 3⟩ = some constValVtShimName := by gc_eq
theorem doubleValVt_get : containersMonoProg.vtables.get ⟨mkName 2⟩ = some doubleValVt := gc_get_eq_some_getD (by gc_kernel_cbv)
theorem doubleValVt_tr : doubleValVt.trait_name = gcDynEvalTraitName := by gc_eq
theorem doubleValVt_sz : doubleValVt.size = gcSz8 := by gc_eq
theorem doubleValVt_al : doubleValVt.align = gcAl8 := by gc_eq
theorem doubleValVt_m3 : doubleValVt.methods.get ⟨mkName 3⟩ = some doubleValVtShimRealName := by gc_eq

theorem gcMain_abi_u64 : checkAbiCompatibility gcU64Ty gcU64Ty = .ret true := by cbv
theorem gcMain_abi_unit : checkAbiCompatibility gcUnitTy gcUnitTy = .ret true := by cbv
theorem gcMain_abi_nonZero : checkAbiCompatibility gcNonZeroU64Ty gcNonZeroU64Ty = .ret true := by
  rw [gcNonZeroU64Ty_eq]; cbv
theorem gcMain_abi_arr2NonZero :
    checkAbiCompatibility (.Array gcNonZeroU64Ty 2) (.Array gcNonZeroU64Ty 2) = .ret true := by
  rw [gcNonZeroU64Ty_eq]; cbv
private def gcIsRetTrue (t : PanicM Bool) : Bool :=
  match t with | .ret true => true | _ => false

private theorem gcIsRetTrue_sound {t : PanicM Bool} (h : gcIsRetTrue t = true) : t = .ret true := by
  unfold gcIsRetTrue at h; split at h <;> first | rfl | cases h

theorem gcMain_abi_optNonZero :
    checkAbiCompatibility gcOptNonZeroU64Ty gcOptNonZeroU64Ty = .ret true :=
  gcIsRetTrue_sound (by gc_kernel_cbv)
theorem gcMain_abi_refArr3 : checkAbiCompatibility gcRefShrArr3U64Ty gcRefShrArr3U64Ty = .ret true := by cbv
theorem gcMain_abi_refSlice : checkAbiCompatibility gcRefShrSliceU64Ty gcRefShrSliceU64Ty = .ret true := by cbv
theorem gcMain_abi_refDyn : checkAbiCompatibility gcRefShrDynEvalTy gcRefShrDynEvalTy = .ret true := by
  rw [gcRefShrDynEvalTy_eq, checkAbiCompatibility.eq_def]
  dsimp only [PtrType.metaKind]; rw [gcDynEvalPointee_layout]; rfl

end MainCachedFacts

/-! ## Section 4: Modular Structured LLBC AST Verification of `containers::main` (`fun[5]`) -/

section MainAstPhases

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem gcMain_inbounds_stack (id : AllocId) (ba : Address) (sz : Specr.Size) (al : Specr.Align) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF}
      live_place_inbounds X86_64 (stackPlace id ba) sz :=
  live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id .Stack ba sz al

noncomputable def mainSbTail (k : Nat) : List MiniRust.LLBC.Statement :=
  mainSb.body.statements.drop k

theorem gcRemoveLocal_of_hasLocal_false {α : Type} {loc : LocalName} {l : List (LocalName × α)}
    (h : gcHasLocal loc l = false) : gcRemoveLocal loc l = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩; dsimp only [gcHasLocal, gcRemoveLocal] at h ⊢
    cases heq : gcLocalEq k loc
    · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; rw [ih h]
    · rw [heq] at h; cases h

theorem gcMain_abi_rust_of_notC {fp : MiniRust.LLBC.FnPtr}
    (hf : checkCallRegularAbi containersCrate fp .C = false)
    (cc : CallingConvention) (h : checkCallRegularAbi containersCrate fp cc = true) : cc = .Rust := by
  cases cc with | Rust => rfl | C => exact Bool.noConfusion (hf.symm.trans h)

theorem gcMain_abi_c_of_notRust {fp : MiniRust.LLBC.FnPtr}
    (hf : checkCallRegularAbi containersCrate fp .Rust = false)
    (cc : CallingConvention) (h : checkCallRegularAbi containersCrate fp cc = true) : cc = .C := by
  cases cc with | C => rfl | Rust => exact Bool.noConfusion (hf.symm.trans h)

end MainAstPhases

section GcMainPhaseSlices
open Lean Meta Elab Command

private partial def gcUnpackListExpr (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  if e.isAppOfArity ``List.cons 3 then
    gcUnpackListExpr (e.getAppArgs[2]!) (acc.push (e.getAppArgs[1]!))
  else if e.isAppOfArity ``List.nil 1 then
    return acc
  else
    let e' ← whnf e
    if e'.isAppOfArity ``List.cons 3 then
      gcUnpackListExpr (e'.getAppArgs[2]!) (acc.push (e'.getAppArgs[1]!))
    else if e'.isAppOfArity ``List.nil 1 then
      return acc
    else
      throwError "gcUnpackListExpr: expected List.cons/nil, got {e'}"

elab "gc_def_main_phase " thmId:ident " := " offStx:num lenStx:num : command =>
  Command.liftTermElabM do
    let off := offStx.getNat
    let len := lenStx.getNat
    let env ← getEnv
    let some ci := env.find? ``LLBC.Showcases.GenericsAndContainers.mainSb
      | throwError "mainSb not found"
    let some sbVal := ci.value?
      | throwError "mainSb has no value"
    let stmtsExpr ← whnf
      (mkApp (mkConst ``MiniRust.LLBC.Block.statements)
        (mkApp (mkConst ``MiniRust.LLBC.StructuredBody.body) sbVal))
    let arr ← gcUnpackListExpr stmtsExpr
    let stmtTy := mkConst ``MiniRust.LLBC.Statement
    let listStmtTy := mkApp (mkConst ``List [Level.zero]) stmtTy
    let endIdx := Nat.min (off + len) arr.size
    let mut rhs : Expr :=
      if off + len ≥ arr.size then
        mkApp (mkConst ``List.nil [Level.zero]) stmtTy
      else
        mkApp (mkConst ``LLBC.Showcases.GenericsAndContainers.mainSbTail) (mkNatLit (off + len))
    let mut i := endIdx
    while i > off do
      i := i - 1
      rhs := mkApp3 (mkConst ``List.cons [Level.zero]) stmtTy arr[i]! rhs
    let mainSbStmts :=
      mkApp (mkConst ``MiniRust.LLBC.Block.statements)
        (mkApp (mkConst ``MiniRust.LLBC.StructuredBody.body)
          (mkConst ``LLBC.Showcases.GenericsAndContainers.mainSb))
    let lhs : Expr :=
      if off == 0 then mainSbStmts
      else mkApp3 (mkConst ``List.drop [Level.zero]) stmtTy (mkNatLit off) mainSbStmts
    let eqTy := mkApp3 (mkConst ``Eq [Level.one]) listStmtTy lhs rhs
    let eqPf := mkApp2 (mkConst ``Eq.refl [Level.one]) listStmtTy rhs
    let fullName := (← getCurrNamespace) ++ thmId.getId
    addDecl (.thmDecl { name := fullName, levelParams := [], type := eqTy, value := eqPf })

gc_def_main_phase mainPhase1_eq := 0 18
gc_def_main_phase mainPhase2_eq := 18 24
gc_def_main_phase mainPhase3_eq := 42 13
gc_def_main_phase mainPhase4_eq := 55 11
gc_def_main_phase mainPhase5_eq := 66 32
gc_def_main_phase mainPhase6_eq := 98 54

end GcMainPhaseSlices

section MainAstPhasesImpl

variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

theorem gcMain_cast_phase_stmts
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    {s1 s2 : List MiniRust.LLBC.Statement} (heq : s1 = s2)
    {post : LAstPost X86_64 GF} {st : AstState X86_64 (mainAstCtx env0 hprog) ci s1} :
    (∀ st' : AstState X86_64 (mainAstCtx env0 hprog) ci s2,
      ⌜st'.th = st.th⌝ -∗ LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask s2 post st') ⊢@{IProp GF}
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask s1 post st := by
  subst heq; iintro H; iapply H $$ %st []; ipureintro; rfl

/-- End-to-end `LFnSpec` for `containers::main` (`mainMfn`), requiring the persistent promoted-cache
    invariant `gcStaticCacheInv env`, valid vtable pointers in `env`, and empty `stdout` / `stderr`,
    and guaranteeing `stdout = "151\n"` and `stderr = ""` upon return. -/
noncomputable def mainSpec (env : GlobalEnv (BasicMem X86_64)) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = []⌝ ∗
    gcStaticCacheInv env ∗
    output_is env.stdout "" ∗
    output_is env.stderr "")
  Post := fun _ rv => iprop(
    ⌜rv = unitValue⌝ ∗
    output_is env.stdout "151\n" ∗
    output_is env.stderr "")

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem gcMain_cast_pts_val (v2 : MrValue) {pl : MrPlace} {dq : DFrac} {v1 : MrValue} {ty : MiniRust.Ty}
    {env : GlobalEnv (BasicMem X86_64)} :
    live_place_pts (GF := GF) X86_64 env pl dq v1 ty ⊢
      ⌜v1 = v2⌝ -∗ live_place_pts X86_64 env pl dq v2 ty := by
  iintro Hp %hv; subst hv; iexact Hp

omit [InvGS_gen hlc GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem gcMain_cast_slice_pts (p2 : MrPlace) (vs2 : List MrValue)
    {p1 : MrPlace} {dq : DFrac} {vs1 : List MrValue} {ty : MiniRust.Ty}
    {env : GlobalEnv (BasicMem X86_64)} :
    live_typed_slice_pts (GF := GF) X86_64 env p1 dq vs1 ty ⊢
      ⌜p1 = p2 ∧ vs1 = vs2⌝ -∗ live_typed_slice_pts X86_64 env p2 dq vs2 ty := by
  iintro Hsl %⟨hp, hv⟩; subst hp hv; iexact Hsl

private abbrev gcU64LlbcTy : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev gcUsizeLlbcTy : MiniRust.LLBC.Ty := .Scalar (.Integer (.Unsigned .Usize))
private abbrev gcArr3LlbcTy : MiniRust.LLBC.Ty :=
  .Array gcU64LlbcTy { kind := .Integer { value := 3, ty := .Unsigned .Usize }, ty := gcUsizeLlbcTy }
private theorem gcMain_res_arr3_allowPo :
    checkAllMatchingPolyTysResolveAllowPoGc containersCrate containersProgBundle emptyMonoEnv gcArr3LlbcTy gcArr3U64Ty = true := by gc_kernel_cbv
private theorem gcMain_res_shrRef_arr3 :
    checkAllMatchingSharedRefPolyTysResolveGc containersCrate containersProgBundle emptyMonoEnv gcArr3LlbcTy gcRefShrArr3U64Ty = true := by gc_kernel_cbv

/-- Phase 1 (`statements[0..17]`): allocate frame temporaries `_33, _40, _42, _44, _46, _49 := false`,
    initialize `arr = [10, 20, 30]`, and verify `s_arr = array_sum::<3>(&arr) == 60`. -/
theorem main_phase1_arrSum
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    {post : LAstPost X86_64 GF}
    {st0 : AstState X86_64 (mainAstCtx env0 hprog) ci mainSb.body.statements}
    (fr0 : StackFrame (BasicMem X86_64)) (id0 : AllocId) (ba0 : Address)
    (hst0 : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up })
    (hfn0 : fr0.func = mainMfn)
    (hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)]) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    (∀ (id33 id40 id42 id44 id46 id49 id1 id2 : AllocId)
       (ba33 ba40 ba42 ba44 ba46 ba49 ba1 ba2 : Address)
       (fr18 : StackFrame (BasicMem X86_64))
       (st18 : AstState X86_64 ctx ci (mainSb.body.statements.drop 18)),
      ⌜0 < ba33 ∧ gcAl8.isAligned ba33 = true ∧ SpecInt.inBounds (ba33 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba40 ∧ gcAl8.isAligned ba40 = true ∧ SpecInt.inBounds (ba40 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba42 ∧ gcAl8.isAligned ba42 = true ∧ SpecInt.inBounds (ba42 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba44 ∧ gcAl8.isAligned ba44 = true ∧ SpecInt.inBounds (ba44 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba46 ∧ gcAl8.isAligned ba46 = true ∧ SpecInt.inBounds (ba46 + 16) .Unsigned (Target.ptrSize X86_64) = true ∧
        0 < ba1 ∧ gcAl8.isAligned ba1 = true ∧ SpecInt.inBounds (ba1 + 24) .Unsigned (Target.ptrSize X86_64) = true ∧
        fr18.func = mainMfn ∧
        MainLocals fr18.locals
          [(⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩), (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩),
           (⟨mkName 49⟩, ⟨ba49, some (id49, ())⟩), (⟨mkName 46⟩, ⟨ba46, some (id46, ())⟩),
           (⟨mkName 44⟩, ⟨ba44, some (id44, ())⟩), (⟨mkName 42⟩, ⟨ba42, some (id42, ())⟩),
           (⟨mkName 40⟩, ⟨ba40, some (id40, ())⟩), (⟨mkName 33⟩, ⟨ba33, some (id33, ())⟩),
           (⟨mkName 0⟩, ⟨ba0, some (id0, ())⟩)] ∧
        st18.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr18], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id33 .Stack ba33 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id33 ba33) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id33 .Stack ba33 gcSz16 gcAl8 -∗
      stackSlotTok X86_64 id40 .Stack ba40 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id40 ba40) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id40 .Stack ba40 gcSz16 gcAl8 -∗
      stackSlotTok X86_64 id42 .Stack ba42 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id42 ba42) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id42 .Stack ba42 gcSz16 gcAl8 -∗
      stackSlotTok X86_64 id44 .Stack ba44 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id44 ba44) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id44 .Stack ba44 gcSz16 gcAl8 -∗
      stackSlotTok X86_64 id46 .Stack ba46 gcSz16 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id46 ba46) (.own 1) gcTupleU64BoolTy -∗ alloc_info (T := X86_64) id46 .Stack ba46 gcSz16 gcAl8 -∗
      stackSlotTok X86_64 id49 .Stack ba49 gcSz1 gcAl1 -∗ live_place_pts X86_64 pc0.env (stackPlace id49 ba49) (.own 1) (.Bool false) .Bool -∗ alloc_info (T := X86_64) id49 .Stack ba49 gcSz1 gcAl1 -∗
      stackSlotTok X86_64 id1 .Stack ba1 gcSz24 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty -∗ alloc_info (T := X86_64) id1 .Stack ba1 gcSz24 gcAl8 -∗
      stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int 60) gcU64Ty -∗ alloc_info (T := X86_64) id2 .Stack ba2 gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 18) post st18) ⊢@{IProp GF}
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask mainSb.body.statements post st0 := by
  intro pc0 ctx; iintro Hk
  iapply (gcMain_cast_phase_stmts mainPhase1_eq)
  iintro %st0' %hst0'
  have hst0_p : st0'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } :=
    hst0'.trans hst0
  -- [0] StorageLive 0 (skip)
  iapply (last_storageLive_skip (ctx := ctx) (st := st0') (loc := 0) rfl); iintro %st1 %hst1
  -- [1..6] StorageLive 33, 40, 42, 44, 46, 49
  iapply (gc_step_sl 33 gcTupleU64BoolTy gcSz16 gcAl8 fr0 (hst1.trans hst0_p) hfn0 hlocs0 rfl mainMfn_l33 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id33 %ba33 %fr_33 %st_33 %⟨hb33, ha33, hi33, hfn_33, hlocs_33, hst_33⟩ Htok33 Hun33 #Hinfo33
  iapply (gc_step_sl 40 gcTupleU64BoolTy gcSz16 gcAl8 fr_33 hst_33 hfn_33 hlocs_33 rfl mainMfn_l40 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id40 %ba40 %fr_40 %st_40 %⟨hb40, ha40, hi40, hfn_40, hlocs_40, hst_40⟩ Htok40 Hun40 #Hinfo40
  iapply (gc_step_sl 42 gcTupleU64BoolTy gcSz16 gcAl8 fr_40 hst_40 hfn_40 hlocs_40 rfl mainMfn_l42 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id42 %ba42 %fr_42 %st_42 %⟨hb42, ha42, hi42, hfn_42, hlocs_42, hst_42⟩ Htok42 Hun42 #Hinfo42
  iapply (gc_step_sl 44 gcTupleU64BoolTy gcSz16 gcAl8 fr_42 hst_42 hfn_42 hlocs_42 rfl mainMfn_l44 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id44 %ba44 %fr_44 %st_44 %⟨hb44, ha44, hi44, hfn_44, hlocs_44, hst_44⟩ Htok44 Hun44 #Hinfo44
  iapply (gc_step_sl 46 gcTupleU64BoolTy gcSz16 gcAl8 fr_44 hst_44 hfn_44 hlocs_44 rfl mainMfn_l46 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
  iintro %id46 %ba46 %fr_46 %st_46 %⟨hb46, ha46, hi46, hfn_46, hlocs_46, hst_46⟩ Htok46 Hun46 #Hinfo46
  iapply (gc_step_sl 49 .Bool gcSz1 gcAl1 fr_46 hst_46 hfn_46 hlocs_46 rfl mainMfn_l49 gc_bool_layout (gc_bool_wf _) rfl)
  iintro %id49 %ba49 %fr_49 %st_49 %⟨_, _, _, hfn_49, hlocs_49, hst_49⟩ Htok49 Hun49 #Hinfo49
  -- [7] _49 := false
  ihave #Hlp49_7 := gc_localPlace_of_allocInfo fr_49 49 id49 ba49 .Bool gcSz1 gcAl1 (hfn_49 ▸ mainMfn_l49) (hlocs_49.get (by simp)) $$ Hinfo49
  iapply (gcMain_step_assign_bool false (by gc_kernel_cbv) fr_49 (by rw [hst_49, Thread.curFrame_append_singleton]) id49 ba49 unitValue) $$ Hlp49_7 [Hun49]
  · dsimp only [cond]; iexact Hun49
  iintro Hp49 %st8 %hsr8
  rcases gc_sameRuntime_frame hsr8 hst_49 with ⟨fr8, hst8, hfn8, hloc8⟩
  have hlocs8 : MainLocals fr8.locals _ := hloc8 ▸ hlocs_49
  -- [8..9] StorageLive 1; _1 := [10, 20, 30]
  iapply (gc_step_sl 1 gcArr3U64Ty gcSz24 gcAl8 fr8 hst8 (hfn8.trans hfn_49) hlocs8 rfl mainMfn_l1 gc_arr3U64_layout (gcMain_arr3U64_wf _) rfl)
  iintro %id1 %ba1 %fr9 %st9 %⟨hb1, ha1, hi1, hfn9, hlocs9, hst9⟩ Htok1 Hun1 #Hinfo1
  ihave #Hinb1 := gcMain_inbounds_stack id1 ba1 gcSz24 gcAl8 $$ Hinfo1
  iapply (gcMain_step_assign_arr3_u64 (v0 := 10) (v1 := 20) (v2 := 30) mainMfn_l1 (by gc_kernel_cbv) (by gc_kernel_cbv)
    fr9 hst9 hfn9 id1 ba1 (hlocs9.get (by simp))) $$ Hinfo1 Hun1
  iintro Hp1 %st10 %hsr10; ihave Hp1 := gcMain_cast_pts_val (.Tuple [.Int 10, .Int 20, .Int 30]) $$ Hp1 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr10 hst9 with ⟨fr10, hst10, hfn10, hloc10⟩; have hlocs10 : MainLocals fr10.locals _ := hloc10 ▸ hlocs9
  -- [10..12] StorageLive 2, 3, 4
  iapply (gc_step_sl 2 gcU64Ty gcSz8 gcAl8 fr10 hst10 (hfn10.trans hfn9) hlocs10 rfl mainMfn_l2 gc_u64_layout (gc_u64_wf _) rfl)
  iintro %id2 %ba2 %fr11 %st11 %⟨_, _, _, hfn11, hlocs11, hst11⟩ Htok2 Hun2 #Hinfo2
  iapply (gc_step_sl 3 gcRefShrArr3U64Ty gcSz8 gcAl8 fr11 hst11 hfn11 hlocs11 rfl mainMfn_l3 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) rfl)
  iintro %id3 %ba3 %fr12 %st12 %⟨_, _, _, hfn12, hlocs12, hst12⟩ Htok3 Hun3 #Hinfo3
  iapply (gc_step_sl 4 gcRefShrArr3U64Ty gcSz8 gcAl8 fr12 hst12 hfn12 hlocs12 rfl mainMfn_l4 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) rfl)
  iintro %id4 %ba4 %fr13 %st13 %⟨_, _, _, hfn13, hlocs13, hst13⟩ Htok4 Hun4 #Hinfo4
  -- [13] _4 := &_1
  ihave #Hlp1_13 := gc_localPlace_of_allocInfo fr13 1 id1 ba1 gcArr3U64Ty gcSz24 gcAl8 (hfn13 ▸ mainMfn_l1) (hlocs13.get (by simp)) $$ Hinfo1
  ihave Href13 := (gcMain_step_ref_local_sized (TermPost := TermPost) (post := post) gcArr3U64Ty gcRefShrArr3U64Ty gcArr3U64Pointee gcSz24
    rfl rfl rfl (by decide) gc_arr3U64_layout (gcMain_refShrArr3U64_wf _) gcMain_res_shrRef_arr3 mainMfn_l4
    fr13 hst13 hfn13 id4 id1 ba4 ba1 (hlocs13.get (by simp)) hb1 ha1 hi1 (.Tuple [.Int 10, .Int 20, .Int 30])) $$ Hinfo4 Hlp1_13 Hun4
  iapply Href13 $$ Hp1 Hinb1
  iintro Hp4 Hp1 %st14 %hsr14
  rcases gc_sameRuntime_frame hsr14 hst13 with ⟨fr14, hst14, hfn14, hloc14⟩; have hlocs14 : MainLocals fr14.locals _ := hloc14 ▸ hlocs13
  -- [14] _3 := &(*_4)
  ihave #Hlp4_14 := gc_localPlace_of_allocInfo fr14 4 id4 ba4 gcRefShrArr3U64Ty gcSz8 gcAl8 ((hfn14.trans hfn13) ▸ mainMfn_l4) (hlocs14.get (by simp)) $$ Hinfo4
  ihave Hreb14 := (gcMain_step_reborrow_ref_sized (TermPost := TermPost) (post := post) gcArr3U64Ty gcRefShrArr3U64Ty gcArr3U64Pointee gcSz24
    rfl rfl rfl (by decide) gc_arr3U64_layout (gcMain_refShrArr3U64_wf _) gcMain_res_arr3_allowPo gcMain_res_shrRef_arr3 mainMfn_l3
    fr14 hst14 (hfn14.trans hfn13) id3 id4 ba3 ba4 (hlocs14.get (by simp)) (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30])
    rfl rfl hb1 ha1 hi1) $$ Hinfo3 Hlp4_14 Hun3
  iapply Hreb14 $$ Hp4 Hp1 Hinb1
  iintro Hp3 Hp4 Hp1 %st15 %hsr15
  rcases gc_sameRuntime_frame hsr15 hst14 with ⟨fr15, hst15, hfn15, hloc15⟩; have hlocs15 : MainLocals fr15.locals _ := hloc15 ▸ hlocs14
  have hfn15_m : fr15.func = mainMfn := hfn15.trans (hfn14.trans hfn13)
  -- [15] Call _2 := array_sum::<3>(Move _3) (`s_arr == 60`)
  ihave #Hlp3_15 := gc_localPlace_of_allocInfo fr15 3 id3 ba3 gcRefShrArr3U64Ty gcSz8 gcAl8 (hfn15_m ▸ mainMfn_l3) (hlocs15.get (by simp)) $$ Hinfo3
  let D_arr3 : IProp GF := iprop(live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty ∗
    live_place_inbounds X86_64 (stackPlace id1 ba1) gcSz24)
  have hDeref_arr3 : D_arr3 ⊢@{IProp GF} WPi (embedLangStep ci.tid (env0.checkValueDerefLang (.Ptr (stackPlace id1 ba1).ptr) gcRefShrArr3U64Ty).run) @>
      langH X86_64 (threadWP env0 TermPost) NoErrPost; ⊤ {{ fun _ => D_arr3 }} :=
    live_checkValueDeref_ptr_sized (threadWP env0 TermPost) NoErrPost ci.tid env0 (stackPlace id1 ba1) (.own 1)
      (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty (.Ref .Immutable gcArr3U64Pointee) gcArr3U64Pointee gcSz24 gcAl8 rfl rfl gc_arr3U64_layout
  iapply (gcMain_step_call1_move_ptr_retU64 arraySum3Name arraySum3Mfn gcRefShrArr3U64Ty gcSz8
    (.Ptr (stackPlace id1 ba1).ptr) D_arr3
    arraySum3Mfn_get arraySum3Mfn_cc arraySum3Mfn_ret arraySum3Mfn_args arraySum3Mfn_l1
    gcMain_abi_refArr3 (gcMain_refShrArr3U64_wf _) hDeref_arr3
    (arraySum3Spec pc0 (.own 1) (stackPlace id1 ba1) 10 20 30 (by decide))
    (arraySum3_lfn_spec pc0 hprog TermPost hfn_dom (.own 1) (stackPlace id1 ba1) 10 20 30 (by decide))
    (by gc_kernel_cbv) (by gc_kernel_cbv) hfn_dom mainMfn_l2
    fr15 hst15 id2 id3 ba2 ba3 (hlocs15.get (by simp))) $$ Hlp3_15 Hun2 Hp3 [Hp1] []
  · dsimp only [D_arr3]; iframe Hp1 Hinb1
  · iintro ⟨Hp1, #Hinb1'⟩; iunfold arraySum3Spec
    ihave Hp1 := gcMain_cast_pts_val (.Tuple [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (20 : UInt64).toNat), .Int (Int.ofNat (30 : UInt64).toNat)]) $$ Hp1 []; { ipureintro; rfl }
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, hb1, ha1, hi1⟩ }; iframe Hp1 Hinb1'
  iintro %rv2 Hpost2 Hp2 Hun3 %st16 %hsr16
  iunfold arraySum3Spec at Hpost2; icases Hpost2 with ⟨%hrv2, Hp1, _⟩; subst hrv2
  ihave Hp1 := gcMain_cast_pts_val (.Tuple [.Int 10, .Int 20, .Int 30]) $$ Hp1 []; { ipureintro; rfl }
  ihave Hp2 := gcMain_cast_pts_val (.Int 60) $$ Hp2 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr16 hst15 with ⟨fr16, hst16, hfn16, hloc16⟩; have hlocs16 : MainLocals fr16.locals _ := hloc16 ▸ hlocs15
  -- [16..17] StorageDead 3 (`uninit`), StorageDead 4 (`live`)
  iapply (gc_step_sd_uninit 3 gcRefShrArr3U64Ty gcSz8 gcAl8 fr16 hst16 (hfn16.trans hfn15_m) hlocs16 rfl
    mainMfn_l3 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) id3 ba3 (by simp))
  isplitl [Htok3]; { iexact Htok3 }; isplitl [Hun3]; { iexact Hun3 }; iintro %fr17 %st17 %⟨hfn17, hlocs17, hst17⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs17
  iapply (gc_step_sd_live 4 gcRefShrArr3U64Ty gcSz8 gcAl8 fr17 hst17 hfn17 hlocs17 rfl
    mainMfn_l4 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) id4 ba4 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok4]; { iexact Htok4 }; isplitl [Hp4]; { iexact Hp4 }; iintro %fr18 %st18 %⟨hfn18, hlocs18, hst18⟩
  simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs18
  unfold mainSbTail at st18 ⊢
  ihave Hk := Hk $$ %id33 %id40 %id42 %id44 %id46 %id49 %id1 %id2 %ba33 %ba40 %ba42 %ba44 %ba46 %ba49 %ba1 %ba2 %fr18 %st18 []
  · ipureintro; exact ⟨hb33, ha33, hi33, hb40, ha40, hi40, hb42, ha42, hi42, hb44, ha44, hi44, hb46, ha46, hi46, hb1, ha1, hi1, hfn18, hlocs18, hst18⟩
  ihave Hk := Hk $$ Htok33 Hun33 Hinfo33; ihave Hk := Hk $$ Htok40 Hun40 Hinfo40
  ihave Hk := Hk $$ Htok42 Hun42 Hinfo42; ihave Hk := Hk $$ Htok44 Hun44 Hinfo44
  ihave Hk := Hk $$ Htok46 Hun46 Hinfo46; ihave Hk := Hk $$ Htok49 Hp49 Hinfo49
  ihave Hk := Hk $$ Htok1 Hp1 Hinfo1; iapply Hk $$ Htok2 Hp2 Hinfo2

/-- Phase 2 (`statements[18..41]`): `nz1 = NonZeroU64::new(7).unwrap()`, `nz2 = NonZeroU64::new(9).unwrap()`,
    `s_nz = first_of_two([nz1, nz2]).get() == 7`. -/
theorem main_phase2_nonZero
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    {post : LAstPost X86_64 GF}
    {live18 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot5 : gcHasLocal ⟨mkName 5⟩ live18 = false) (hnot6 : gcHasLocal ⟨mkName 6⟩ live18 = false)
    (hnot7 : gcHasLocal ⟨mkName 7⟩ live18 = false) (hnot8 : gcHasLocal ⟨mkName 8⟩ live18 = false)
    (hnot9 : gcHasLocal ⟨mkName 9⟩ live18 = false) (hnot10 : gcHasLocal ⟨mkName 10⟩ live18 = false)
    (hnot11 : gcHasLocal ⟨mkName 11⟩ live18 = false) (hnot12 : gcHasLocal ⟨mkName 12⟩ live18 = false)
    (hnot13 : gcHasLocal ⟨mkName 13⟩ live18 = false)
    {st18 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 18)}
    (fr18 : StackFrame (BasicMem X86_64))
    (hst18 : st18.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr18], state := .Enabled, unwind_payloads := ci.up })
    (hfn18 : fr18.func = mainMfn)
    (hlocs18 : MainLocals fr18.locals live18) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    (∀ (id5 id7 id9 : AllocId) (ba5 ba7 ba9 : Address)
       (fr42 : StackFrame (BasicMem X86_64))
       (st42 : AstState X86_64 ctx ci (mainSb.body.statements.drop 42)),
      ⌜fr42.func = mainMfn ∧
        MainLocals fr42.locals
          ((⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) ::
           (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) ∧
        st42.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr42], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      stackSlotTok X86_64 id5 .Stack ba5 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (nonZeroU64Val 7) gcNonZeroU64Ty -∗ alloc_info (T := X86_64) id5 .Stack ba5 gcSz8 gcAl8 -∗
      stackSlotTok X86_64 id7 .Stack ba7 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id7 ba7) (.own 1) (nonZeroU64Val 9) gcNonZeroU64Ty -∗ alloc_info (T := X86_64) id7 .Stack ba7 gcSz8 gcAl8 -∗
      stackSlotTok X86_64 id9 .Stack ba9 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id9 ba9) (.own 1) (.Int 7) gcU64Ty -∗ alloc_info (T := X86_64) id9 .Stack ba9 gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 42) post st42) ⊢@{IProp GF}
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 18) post st18 := by
  intro pc0 ctx; iintro Hk
  iapply (gcMain_cast_phase_stmts mainPhase2_eq)
  iintro %st18' %hst18'
  have hst18_p : st18'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr18], state := .Enabled, unwind_payloads := ci.up } :=
    hst18'.trans hst18
  have hn7 : (7 : UInt64) ≠ 0 := by decide
  have hn9 : (9 : UInt64) ≠ 0 := by decide
  -- [18..22] SL 5, 6; _6 := NonZeroU64::new(7); _5 := Option::unwrap(Move _6); SD 6
  iapply (gc_step_sl 5 gcNonZeroU64Ty gcSz8 gcAl8 fr18 hst18_p hfn18 hlocs18 rfl mainMfn_l5 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) hnot5)
  iintro %id5 %ba5 %fr19 %st19 %⟨_, _, _, hfn19, hlocs19, hst19⟩ Htok5 Hun5 #Hinfo5
  iapply (gc_step_sl 6 gcOptNonZeroU64Ty gcSz8 gcAl8 fr19 hst19 hfn19 hlocs19 rfl mainMfn_l6 gc_optNonZeroU64_layout (hprog ▸ gc_optNonZeroU64_wf) (by simp [gcHasLocal, gcLocalEq_mkName, hnot6]))
  iintro %id6 %ba6 %fr20 %st20 %⟨_, _, _, hfn20, hlocs20, hst20⟩ Htok6 Hun6 #Hinfo6
  iapply (gcMain_step_call1_const_noSafe (cVal := 7) nonZeroNewName nonZeroNewMfn gcOptNonZeroU64Ty
    nonZeroNewMfn_get nonZeroNewMfn_cc nonZeroNewMfn_ret nonZeroNewMfn_args nonZeroNewMfn_l1
    gcMain_abi_optNonZero gc_optNonZeroU64_wf gc_optNonZeroU64_noSafePtrs
    (nonZeroNewSpec 7) (nonZeroNewMfn_lfn_spec pc0 hprog TermPost 7)
    (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) hfn_dom mainMfn_l6
    fr20 hst20 id6 ba6 (hlocs20.get (by simp))) $$ Hun6 []
  · iunfold nonZeroNewSpec; ipureintro; rfl
  iintro %rv6 Hpost6 Hp6 %st21 %hsr21
  iunfold nonZeroNewSpec at Hpost6; icases Hpost6 with %hrv6; subst hrv6
  rcases gc_sameRuntime_frame hsr21 hst20 with ⟨fr21, hst21, hfn21, hloc21⟩
  have hlocs21 : MainLocals fr21.locals _ := hloc21 ▸ hlocs20
  ihave #Hlp6_21 := gc_localPlace_of_allocInfo fr21 6 id6 ba6 gcOptNonZeroU64Ty gcSz8 gcAl8 ((hfn21.trans hfn20) ▸ mainMfn_l6) (hlocs21.get (by simp)) $$ Hinfo6
  iapply (gcMain_step_call1_move_noSafe optUnwrapNzName optUnwrapNzMfn .Rust gcOptNonZeroU64Ty gcNonZeroU64Ty gcSz8
    optUnwrapNzMfn_get optUnwrapNzMfn_cc optUnwrapNzMfn_ret optUnwrapNzMfn_args optUnwrapNzMfn_l1
    gcMain_abi_optNonZero gcMain_abi_nonZero gc_optNonZeroU64_wf gc_optNonZeroU64_noSafePtrs
    (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs (optUnwrapNzSpec 7)
    (optUnwrapNzMfn_lfn_spec pc0 hprog TermPost 7 hn7)
    (gcMain_abi_rust_of_notC (by gc_kernel_cbv))
    (by gc_kernel_cbv) hfn_dom mainMfn_l5 fr21 hst21 id5 id6 ba5 ba6 (hlocs21.get (by simp)) (optNonZeroU64Val 7)) $$
    Hlp6_21 Hun5 Hp6 []
  · iunfold optUnwrapNzSpec; ipureintro; rfl
  iintro %rv5 Hpost5 Hp5 Hun6 %st22 %hsr22
  iunfold optUnwrapNzSpec at Hpost5; icases Hpost5 with %hrv5; subst hrv5
  rcases gc_sameRuntime_frame hsr22 hst21 with ⟨fr22, hst22, hfn22, hloc22⟩
  have hlocs22 : MainLocals fr22.locals _ := hloc22 ▸ hlocs21
  iapply (gc_step_sd_uninit 6 gcOptNonZeroU64Ty gcSz8 gcAl8 fr22 hst22 (hfn22.trans (hfn21.trans hfn20)) hlocs22 rfl
    mainMfn_l6 gc_optNonZeroU64_layout (hprog ▸ gc_optNonZeroU64_wf) id6 ba6 (by simp))
  isplitl [Htok6]; { iexact Htok6 }; isplitl [Hun6]; { iexact Hun6 }; iintro %fr23 %st23 %⟨hfn23, hlocs23, hst23⟩
  have hrem6 : gcRemoveLocal ⟨mkName 6⟩ ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot6]
  rw [hrem6] at hlocs23
  -- [23..27] SL 7, 8; _8 := NonZeroU64::new(9); _7 := Option::unwrap(Move _8); SD 8
  iapply (gc_step_sl 7 gcNonZeroU64Ty gcSz8 gcAl8 fr23 hst23 hfn23 hlocs23 rfl mainMfn_l7 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot7]))
  iintro %id7 %ba7 %fr24 %st24 %⟨_, _, _, hfn24, hlocs24, hst24⟩ Htok7 Hun7 #Hinfo7
  iapply (gc_step_sl 8 gcOptNonZeroU64Ty gcSz8 gcAl8 fr24 hst24 hfn24 hlocs24 rfl mainMfn_l8 gc_optNonZeroU64_layout (hprog ▸ gc_optNonZeroU64_wf) (by simp [gcHasLocal, gcLocalEq_mkName, hnot8]))
  iintro %id8 %ba8 %fr25 %st25 %⟨_, _, _, hfn25, hlocs25, hst25⟩ Htok8 Hun8 #Hinfo8
  iapply (gcMain_step_call1_const_noSafe (cVal := 9) nonZeroNewName nonZeroNewMfn gcOptNonZeroU64Ty
    nonZeroNewMfn_get nonZeroNewMfn_cc nonZeroNewMfn_ret nonZeroNewMfn_args nonZeroNewMfn_l1
    gcMain_abi_optNonZero gc_optNonZeroU64_wf gc_optNonZeroU64_noSafePtrs
    (nonZeroNewSpec 9) (nonZeroNewMfn_lfn_spec pc0 hprog TermPost 9)
    (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv) hfn_dom mainMfn_l8
    fr25 hst25 id8 ba8 (hlocs25.get (by simp))) $$ Hun8 []
  · iunfold nonZeroNewSpec; ipureintro; rfl
  iintro %rv8 Hpost8 Hp8 %st26 %hsr26
  iunfold nonZeroNewSpec at Hpost8; icases Hpost8 with %hrv8; subst hrv8
  rcases gc_sameRuntime_frame hsr26 hst25 with ⟨fr26, hst26, hfn26, hloc26⟩
  have hlocs26 : MainLocals fr26.locals _ := hloc26 ▸ hlocs25
  ihave #Hlp8_26 := gc_localPlace_of_allocInfo fr26 8 id8 ba8 gcOptNonZeroU64Ty gcSz8 gcAl8 ((hfn26.trans hfn25) ▸ mainMfn_l8) (hlocs26.get (by simp)) $$ Hinfo8
  iapply (gcMain_step_call1_move_noSafe optUnwrapNzName optUnwrapNzMfn .Rust gcOptNonZeroU64Ty gcNonZeroU64Ty gcSz8
    optUnwrapNzMfn_get optUnwrapNzMfn_cc optUnwrapNzMfn_ret optUnwrapNzMfn_args optUnwrapNzMfn_l1
    gcMain_abi_optNonZero gcMain_abi_nonZero gc_optNonZeroU64_wf gc_optNonZeroU64_noSafePtrs
    (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs (optUnwrapNzSpec 9)
    (optUnwrapNzMfn_lfn_spec pc0 hprog TermPost 9 hn9)
    (gcMain_abi_rust_of_notC (by gc_kernel_cbv))
    (by gc_kernel_cbv) hfn_dom mainMfn_l7 fr26 hst26 id7 id8 ba7 ba8 (hlocs26.get (by simp)) (optNonZeroU64Val 9)) $$
    Hlp8_26 Hun7 Hp8 []
  · iunfold optUnwrapNzSpec; ipureintro; rfl
  iintro %rv7 Hpost7 Hp7 Hun8 %st27 %hsr27
  iunfold optUnwrapNzSpec at Hpost7; icases Hpost7 with %hrv7; subst hrv7
  rcases gc_sameRuntime_frame hsr27 hst26 with ⟨fr27, hst27, hfn27, hloc27⟩
  have hlocs27 : MainLocals fr27.locals _ := hloc27 ▸ hlocs26
  iapply (gc_step_sd_uninit 8 gcOptNonZeroU64Ty gcSz8 gcAl8 fr27 hst27 (hfn27.trans (hfn26.trans hfn25)) hlocs27 rfl
    mainMfn_l8 gc_optNonZeroU64_layout (hprog ▸ gc_optNonZeroU64_wf) id8 ba8 (by simp))
  isplitl [Htok8]; { iexact Htok8 }; isplitl [Hun8]; { iexact Hun8 }; iintro %fr28 %st28 %⟨hfn28, hlocs28, hst28⟩
  have hrem8 : gcRemoveLocal ⟨mkName 8⟩ ((⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot8]
  rw [hrem8] at hlocs28
  -- [28..37] SL 9, 10, 11, 12; _12 := Copy(_5); SL 13; _13 := Copy(_7); _11 := [Move _12, Move _13]; SD 13, 12
  iapply (gc_step_sl 9 gcU64Ty gcSz8 gcAl8 fr28 hst28 hfn28 hlocs28 rfl mainMfn_l9 gc_u64_layout (gc_u64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot9]))
  iintro %id9 %ba9 %fr29 %st29 %⟨_, _, _, hfn29, hlocs29, hst29⟩ Htok9 Hun9 #Hinfo9
  iapply (gc_step_sl 10 gcNonZeroU64Ty gcSz8 gcAl8 fr29 hst29 hfn29 hlocs29 rfl mainMfn_l10 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot10]))
  iintro %id10 %ba10 %fr30 %st30 %⟨_, _, _, hfn30, hlocs30, hst30⟩ Htok10 Hun10 #Hinfo10
  iapply (gc_step_sl 11 (.Array gcNonZeroU64Ty 2) gcSz16 gcAl8 fr30 hst30 hfn30 hlocs30 rfl mainMfn_l11 gcMain_arr2NonZero_layout (gcMain_arr2NonZero_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot11]))
  iintro %id11 %ba11 %fr31 %st31 %⟨_, _, _, hfn31, hlocs31, hst31⟩ Htok11 Hun11 #Hinfo11
  iapply (gc_step_sl 12 gcNonZeroU64Ty gcSz8 gcAl8 fr31 hst31 hfn31 hlocs31 rfl mainMfn_l12 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot12]))
  iintro %id12 %ba12 %fr32 %st32 %⟨_, _, _, hfn32, hlocs32, hst32⟩ Htok12 Hun12 #Hinfo12
  ihave #Hlp5_32 := gc_localPlace_of_allocInfo fr32 5 id5 ba5 gcNonZeroU64Ty gcSz8 gcAl8 (hfn32 ▸ mainMfn_l5) (hlocs32.get (by simp)) $$ Hinfo5
  iapply (gcMain_step_copy_local gcNonZeroU64Ty gcSz8 gcAl8 mainMfn_l12 (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs (by gc_kernel_cbv)
    fr32 hst32 hfn32 id12 id5 ba12 ba5 (hlocs32.get (by simp)) (nonZeroU64Val 7) (nonZeroU64_val_valid env0 hn7)) $$
    Hinfo12 Hlp5_32 Hun12 Hp5
  iintro Hp12 Hp5 %st33 %hsr33
  rcases gc_sameRuntime_frame hsr33 hst32 with ⟨fr33, hst33, hfn33, hloc33⟩
  have hlocs33 : MainLocals fr33.locals _ := hloc33 ▸ hlocs32
  iapply (gc_step_sl 13 gcNonZeroU64Ty gcSz8 gcAl8 fr33 hst33 (hfn33.trans hfn32) hlocs33 rfl mainMfn_l13 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot13]))
  iintro %id13 %ba13 %fr34 %st34 %⟨_, _, _, hfn34, hlocs34, hst34⟩ Htok13 Hun13 #Hinfo13
  ihave #Hlp7_34 := gc_localPlace_of_allocInfo fr34 7 id7 ba7 gcNonZeroU64Ty gcSz8 gcAl8 (hfn34 ▸ mainMfn_l7) (hlocs34.get (by simp)) $$ Hinfo7
  iapply (gcMain_step_copy_local gcNonZeroU64Ty gcSz8 gcAl8 mainMfn_l13 (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs (by gc_kernel_cbv)
    fr34 hst34 hfn34 id13 id7 ba13 ba7 (hlocs34.get (by simp)) (nonZeroU64Val 9) (nonZeroU64_val_valid env0 hn9)) $$
    Hinfo13 Hlp7_34 Hun13 Hp7
  iintro Hp13 Hp7 %st35 %hsr35
  rcases gc_sameRuntime_frame hsr35 hst34 with ⟨fr35, hst35, hfn35, hloc35⟩
  have hlocs35 : MainLocals fr35.locals _ := hloc35 ▸ hlocs34
  ihave #Hlp12_35 := gc_localPlace_of_allocInfo fr35 12 id12 ba12 gcNonZeroU64Ty gcSz8 gcAl8 ((hfn35.trans hfn34) ▸ mainMfn_l12) (hlocs35.get (by simp)) $$ Hinfo12
  ihave #Hlp13_35 := gc_localPlace_of_allocInfo fr35 13 id13 ba13 gcNonZeroU64Ty gcSz8 gcAl8 ((hfn35.trans hfn34) ▸ mainMfn_l13) (hlocs35.get (by simp)) $$ Hinfo13
  ihave Harr35 := (gcMain_step_assign_arr2_move (TermPost := TermPost) (post := post) gcNonZeroU64Ty mainMfn_l11 (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs
    (gcMain_arr2NonZero_wf _) (by gc_kernel_cbv) fr35 hst35 (hfn35.trans hfn34) id11 id12 id13 ba11 ba12 ba13
    (hlocs35.get (by simp)) (nonZeroU64Val 7) (nonZeroU64Val 9)
    (nonZeroU64_val_valid env0 hn7) (nonZeroU64_val_valid env0 hn9)) $$
    Hinfo11 Hlp12_35 Hlp13_35
  iapply Harr35 $$ Hun11 Hp12 Hp13
  iintro Hp11 Hp12 Hp13 %st36 %hsr36
  rcases gc_sameRuntime_frame hsr36 hst35 with ⟨fr36, hst36, hfn36, hloc36⟩
  have hlocs36 : MainLocals fr36.locals _ := hloc36 ▸ hlocs35
  iapply (gc_step_sd_live 13 gcNonZeroU64Ty gcSz8 gcAl8 fr36 hst36 (hfn36.trans (hfn35.trans hfn34)) hlocs36 rfl
    mainMfn_l13 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) id13 ba13 (nonZeroU64Val 9) (by simp))
  isplitl [Htok13]; { iexact Htok13 }; isplitl [Hp13]; { iexact Hp13 }; iintro %fr37 %st37 %⟨hfn37, hlocs37, hst37⟩
  have hrem13 : gcRemoveLocal ⟨mkName 13⟩ ((⟨mkName 13⟩, ⟨ba13, some (id13, ())⟩) :: (⟨mkName 12⟩, ⟨ba12, some (id12, ())⟩) ::
      (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) ::
      (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 12⟩, ⟨ba12, some (id12, ())⟩) :: (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) ::
      (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot13]
  rw [hrem13] at hlocs37
  iapply (gc_step_sd_live 12 gcNonZeroU64Ty gcSz8 gcAl8 fr37 hst37 hfn37 hlocs37 rfl
    mainMfn_l12 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) id12 ba12 (nonZeroU64Val 7) (by simp))
  isplitl [Htok12]; { iexact Htok12 }; isplitl [Hp12]; { iexact Hp12 }; iintro %fr38 %st38 %⟨hfn38, hlocs38, hst38⟩
  have hrem12 : gcRemoveLocal ⟨mkName 12⟩ ((⟨mkName 12⟩, ⟨ba12, some (id12, ())⟩) :: (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) ::
      (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) ::
      (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) ::
      (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot12]
  rw [hrem12] at hlocs38
  -- [38..41] _10 := first_of_two(Move _11); SD 11; _9 := NonZeroU64::get(Move _10); SD 10
  ihave #Hlp11_38 := gc_localPlace_of_allocInfo fr38 11 id11 ba11 (.Array gcNonZeroU64Ty 2) gcSz16 gcAl8 (hfn38 ▸ mainMfn_l11) (hlocs38.get (by simp)) $$ Hinfo11
  iapply (gcMain_step_call1_move_noSafe firstOfTwoNzName firstOfTwoNzMfn .Rust (.Array gcNonZeroU64Ty 2) gcNonZeroU64Ty gcSz16
    firstOfTwoNzMfn_get firstOfTwoNzMfn_cc firstOfTwoNzMfn_ret firstOfTwoNzMfn_args firstOfTwoNzMfn_l1
    gcMain_abi_arr2NonZero gcMain_abi_nonZero (gcMain_arr2NonZero_wf _) gcMain_arr2NonZero_noSafePtrs
    (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs
    { Pre := fun _ args => iprop(⌜args = [(.Tuple [nonZeroU64Val 7, nonZeroU64Val 9], .Array gcNonZeroU64Ty 2)]⌝)
      Post := fun _ rv => iprop(⌜rv = nonZeroU64Val 7⌝) }
    (firstOfTwo_nonZeroU64_lfn_spec pc0 hprog TermPost 7 9 (nonZeroU64Val 7) (nonZeroU64Val 9)
      (nonZeroU64_val_valid env0 hn7) (nonZeroU64_val_valid env0 hn9))
    (gcMain_abi_rust_of_notC (by gc_kernel_cbv))
    (by gc_kernel_cbv) hfn_dom mainMfn_l10 fr38 hst38 id10 id11 ba10 ba11 (hlocs38.get (by simp))
    (.Tuple [nonZeroU64Val 7, nonZeroU64Val 9])) $$ Hlp11_38 Hun10 Hp11 []
  · ipureintro; rfl
  iintro %rv10 %hrv10 Hp10 Hun11 %st39 %hsr39; subst hrv10
  rcases gc_sameRuntime_frame hsr39 hst38 with ⟨fr39, hst39, hfn39, hloc39⟩
  have hlocs39 : MainLocals fr39.locals _ := hloc39 ▸ hlocs38
  iapply (gc_step_sd_uninit 11 (.Array gcNonZeroU64Ty 2) gcSz16 gcAl8 fr39 hst39 (hfn39.trans hfn38) hlocs39 rfl
    mainMfn_l11 gcMain_arr2NonZero_layout (gcMain_arr2NonZero_wf _) id11 ba11 (by simp))
  isplitl [Htok11]; { iexact Htok11 }; isplitl [Hun11]; { iexact Hun11 }; iintro %fr40 %st40 %⟨hfn40, hlocs40, hst40⟩
  have hrem11 : gcRemoveLocal ⟨mkName 11⟩ ((⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) ::
      (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) ::
      (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot11]
  rw [hrem11] at hlocs40
  ihave #Hlp10_40 := gc_localPlace_of_allocInfo fr40 10 id10 ba10 gcNonZeroU64Ty gcSz8 gcAl8 (hfn40 ▸ mainMfn_l10) (hlocs40.get (by simp)) $$ Hinfo10
  iapply (gcMain_step_call1_move_noSafe nonZeroGetName nonZeroGetMfn .Rust gcNonZeroU64Ty gcU64Ty gcSz8
    nonZeroGetMfn_get nonZeroGetMfn_cc nonZeroGetMfn_ret nonZeroGetMfn_args nonZeroGetMfn_l1
    gcMain_abi_nonZero gcMain_abi_u64 (gc_nonZeroU64_wf _) gc_nonZeroU64_noSafePtrs
    (gc_u64_wf _) gc_u64_noSafePtrs (nonZeroGetSpec 7) (nonZeroGetMfn_lfn_spec pc0 hprog TermPost 7)
    (gcMain_abi_rust_of_notC (by gc_kernel_cbv))
    (by gc_kernel_cbv) hfn_dom mainMfn_l9 fr40 hst40 id9 id10 ba9 ba10 (hlocs40.get (by simp)) (nonZeroU64Val 7)) $$
    Hlp10_40 Hun9 Hp10 []
  · iunfold nonZeroGetSpec; ipureintro; rfl
  iintro %rv9 Hpost9 Hp9 Hun10 %st41 %hsr41
  iunfold nonZeroGetSpec at Hpost9; icases Hpost9 with %hrv9; subst hrv9
  ihave Hp9 := gcMain_cast_pts_val (.Int 7) $$ Hp9 []; { ipureintro; rfl }
  rcases gc_sameRuntime_frame hsr41 hst40 with ⟨fr41, hst41, hfn41, hloc41⟩; have hlocs41 : MainLocals fr41.locals _ := hloc41 ▸ hlocs40
  iapply (gc_step_sd_uninit 10 gcNonZeroU64Ty gcSz8 gcAl8 fr41 hst41 (hfn41.trans hfn40) hlocs41 rfl
    mainMfn_l10 gc_nonZeroU64_layout (gc_nonZeroU64_wf _) id10 ba10 (by simp))
  isplitl [Htok10]; { iexact Htok10 }; isplitl [Hun10]; { iexact Hun10 }; iintro %fr42 %st42 %⟨hfn42, hlocs42, hst42⟩
  have hrem10 : gcRemoveLocal ⟨mkName 10⟩ ((⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) ::
      (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18) =
      (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: live18 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot10]
  rw [hrem10] at hlocs42
  unfold mainSbTail at st42 ⊢
  ihave Hk := Hk $$ %id5 %id7 %id9 %ba5 %ba7 %ba9 %fr42 %st42 []
  · ipureintro; exact ⟨hfn42, hlocs42, hst42⟩
  ihave Hk := Hk $$ Htok5 Hp5 Hinfo5; ihave Hk := Hk $$ Htok7 Hp7 Hinfo7; iapply Hk $$ Htok9 Hp9 Hinfo9

/-- Phase 3 (`statements[42..54]`): `xs: &[u64] = &arr` (unsized coercion `[u64; 3] -> [u64]`) and
    `s_slice = slice_sum(xs) == 60`, restoring `live_place_pts` on `arr`. -/
theorem main_phase3_sliceSum
    {env0 : GlobalEnv (BasicMem X86_64)} {hprog : env0.prog = containersMonoProg}
    {ci : AstCallerInfo X86_64 (mainAstCtx env0 hprog)} {TermPost : TerminationInfo → IProp GF}
    (hfn_dom : ∀ fnName func, env0.prog.functions.get fnName = some func → ∃ fnPtr, FnPtrDomValid env0 fnName fnPtr)
    {post : LAstPost X86_64 GF}
    {live42 : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hnot14 : gcHasLocal ⟨mkName 14⟩ live42 = false) (hnot15 : gcHasLocal ⟨mkName 15⟩ live42 = false)
    (hnot16 : gcHasLocal ⟨mkName 16⟩ live42 = false) (hnot17 : gcHasLocal ⟨mkName 17⟩ live42 = false)
    (hnot18 : gcHasLocal ⟨mkName 18⟩ live42 = false)
    {st42 : AstState X86_64 (mainAstCtx env0 hprog) ci (mainSb.body.statements.drop 42)}
    (fr42 : StackFrame (BasicMem X86_64))
    (hst42 : st42.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr42], state := .Enabled, unwind_payloads := ci.up })
    (hfn42 : fr42.func = mainMfn)
    (hlocs42 : MainLocals fr42.locals live42)
    (id1 : AllocId) (ba1 : Address)
    (hmem1 : (⟨mkName 1⟩, ⟨ba1, some (id1, ())⟩) ∈ live42)
    (hb1 : 0 < ba1) (ha1 : gcAl8.isAligned ba1 = true)
    (hi1 : SpecInt.inBounds (ba1 + 24) .Unsigned (Target.ptrSize X86_64) = true) :
    let pc0 := gcProgCtxOf env0 hprog
    let ctx := mainAstCtx env0 hprog
    let wideSlPtr := ({ addr := ba1, provenance := some (id1, ()) } : MrThinPtr).widen (some (.ElementCount 3))
    alloc_info (T := X86_64) id1 .Stack ba1 gcSz24 gcAl8 -∗
    live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty -∗
    ((∀ (id14 id17 : AllocId) (ba14 ba17 : Address)
        (fr55 : StackFrame (BasicMem X86_64))
        (st55 : AstState X86_64 ctx ci (mainSb.body.statements.drop 55)),
      ⌜fr55.func = mainMfn ∧
        MainLocals fr55.locals
          ((⟨mkName 17⟩, ⟨ba17, some (id17, ())⟩) :: (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42) ∧
        st55.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr55], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      live_place_pts X86_64 pc0.env (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30]) gcArr3U64Ty -∗
      stackSlotTok X86_64 id14 .Stack ba14 gcSz16 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id14 ba14) (.own 1) (.Ptr wideSlPtr) gcRefShrSliceU64Ty -∗
      stackSlotTok X86_64 id17 .Stack ba17 gcSz8 gcAl8 -∗ live_place_pts X86_64 pc0.env (stackPlace id17 ba17) (.own 1) (.Int 60) gcU64Ty -∗ alloc_info (T := X86_64) id17 .Stack ba17 gcSz8 gcAl8 -∗
      LAstWP ctx ci TermPost ci.entryMask (mainSb.body.statements.drop 55) post st55) -∗
      LAstWP (mainAstCtx env0 hprog) ci TermPost ci.entryMask (mainSb.body.statements.drop 42) post st42) := by
  intro pc0 ctx wideSlPtr; iintro #Hinfo1 Hp1 Hk
  iapply (gcMain_cast_phase_stmts mainPhase3_eq)
  iintro %st42' %hst42'
  have hst42_p : st42'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr42], state := .Enabled, unwind_payloads := ci.up } :=
    hst42'.trans hst42
  ihave #Hinb1 := gcMain_inbounds_stack id1 ba1 gcSz24 gcAl8 $$ Hinfo1
  -- [42..44] StorageLive 14, 15, 16
  iapply (gc_step_sl 14 gcRefShrSliceU64Ty gcSz16 gcAl8 fr42 hst42_p hfn42 hlocs42 rfl mainMfn_l14 gc_refShrSliceU64_layout (gcMain_refShrSliceU64_wf _) hnot14)
  iintro %id14 %ba14 %fr43 %st43 %⟨_, _, _, hfn43, hlocs43, hst43⟩ Htok14 Hun14 #Hinfo14
  iapply (gc_step_sl 15 gcRefShrArr3U64Ty gcSz8 gcAl8 fr43 hst43 hfn43 hlocs43 rfl mainMfn_l15 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot15]))
  iintro %id15 %ba15 %fr44 %st44 %⟨_, _, _, hfn44, hlocs44, hst44⟩ Htok15 Hun15 #Hinfo15
  iapply (gc_step_sl 16 gcRefShrArr3U64Ty gcSz8 gcAl8 fr44 hst44 hfn44 hlocs44 rfl mainMfn_l16 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot16]))
  iintro %id16 %ba16 %fr45 %st45 %⟨_, _, _, hfn45, hlocs45, hst45⟩ Htok16 Hun16 #Hinfo16
  -- [45..47] _16 := &_1; _15 := &(*_16); _14 := Cast(Unsize Length 3)(Move _15)
  ihave #Hlp1_45 := gc_localPlace_of_allocInfo fr45 1 id1 ba1 gcArr3U64Ty gcSz24 gcAl8 (hfn45 ▸ mainMfn_l1) (hlocs45.get (by simp [hmem1])) $$ Hinfo1
  ihave Href45 := (gcMain_step_ref_local_sized (TermPost := TermPost) (post := post) gcArr3U64Ty gcRefShrArr3U64Ty gcArr3U64Pointee gcSz24
    rfl rfl rfl (by decide) gc_arr3U64_layout (gcMain_refShrArr3U64_wf _) gcMain_res_shrRef_arr3 mainMfn_l16
    fr45 hst45 hfn45 id16 id1 ba16 ba1 (hlocs45.get (by simp)) hb1 ha1 hi1 (.Tuple [.Int 10, .Int 20, .Int 30])) $$ Hinfo16 Hlp1_45 Hun16
  iapply Href45 $$ Hp1 Hinb1
  iintro Hp16 Hp1 %st46 %hsr46
  rcases gc_sameRuntime_frame hsr46 hst45 with ⟨fr46, hst46, hfn46, hloc46⟩; have hlocs46 : MainLocals fr46.locals _ := hloc46 ▸ hlocs45
  ihave #Hlp16_46 := gc_localPlace_of_allocInfo fr46 16 id16 ba16 gcRefShrArr3U64Ty gcSz8 gcAl8 ((hfn46.trans hfn45) ▸ mainMfn_l16) (hlocs46.get (by simp)) $$ Hinfo16
  ihave Hreb46 := (gcMain_step_reborrow_ref_sized (TermPost := TermPost) (post := post) gcArr3U64Ty gcRefShrArr3U64Ty gcArr3U64Pointee gcSz24
    rfl rfl rfl (by decide) gc_arr3U64_layout (gcMain_refShrArr3U64_wf _) gcMain_res_arr3_allowPo gcMain_res_shrRef_arr3 mainMfn_l15
    fr46 hst46 (hfn46.trans hfn45) id15 id16 ba15 ba16 (hlocs46.get (by simp)) (stackPlace id1 ba1) (.own 1) (.Tuple [.Int 10, .Int 20, .Int 30])
    rfl rfl hb1 ha1 hi1) $$ Hinfo15 Hlp16_46 Hun15
  iapply Hreb46 $$ Hp16 Hp1 Hinb1
  iintro Hp15 Hp16 Hp1 %st47 %hsr47
  rcases gc_sameRuntime_frame hsr47 hst46 with ⟨fr47, hst47, hfn47, hloc47⟩; have hlocs47 : MainLocals fr47.locals _ := hloc47 ▸ hlocs46
  have hfn47_m : fr47.func = mainMfn := hfn47.trans (hfn46.trans hfn45)
  ihave #Hlp15_47 := gc_localPlace_of_allocInfo fr47 15 id15 ba15 gcRefShrArr3U64Ty gcSz8 gcAl8 (hfn47_m ▸ mainMfn_l15) (hlocs47.get (by simp)) $$ Hinfo15
  ihave Huns47 := (gcMain_step_unsize_arr3_to_slice (TermPost := TermPost) (post := post) mainMfn_l14 (by gc_kernel_cbv) (by gc_kernel_cbv) (by gc_kernel_cbv)
    fr47 hst47 hfn47_m id14 id15 id1 ba14 ba15 ba1 (hlocs47.get (by simp)) hb1 ha1 hi1 (.Int 10) (.Int 20) (.Int 30)) $$
    Hinfo14 Hlp15_47 Hun14
  iapply Huns47 $$ Hp15 Hp1 Hinb1
  iintro Hp14 Hp15 Hsl #Hinb_sl %st48 %hsr48
  rcases gc_sameRuntime_frame hsr48 hst47 with ⟨fr48, hst48, hfn48, hloc48⟩
  have hlocs48 : MainLocals fr48.locals _ := hloc48 ▸ hlocs47
  -- [48..49] StorageDead 15, 16 (`live`)
  iapply (gc_step_sd_live 15 gcRefShrArr3U64Ty gcSz8 gcAl8 fr48 hst48 (hfn48.trans hfn47_m) hlocs48 rfl
    mainMfn_l15 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) id15 ba15 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok15]; { iexact Htok15 }; isplitl [Hp15]; { iexact Hp15 }; iintro %fr49 %st49 %⟨hfn49, hlocs49, hst49⟩
  have hrem15 : gcRemoveLocal ⟨mkName 15⟩ ((⟨mkName 16⟩, ⟨ba16, some (id16, ())⟩) :: (⟨mkName 15⟩, ⟨ba15, some (id15, ())⟩) ::
      (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42) =
      (⟨mkName 16⟩, ⟨ba16, some (id16, ())⟩) :: (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot15]
  rw [hrem15] at hlocs49
  iapply (gc_step_sd_live 16 gcRefShrArr3U64Ty gcSz8 gcAl8 fr49 hst49 hfn49 hlocs49 rfl
    mainMfn_l16 gc_refShrArr3U64_layout (gcMain_refShrArr3U64_wf _) id16 ba16 (.Ptr (stackPlace id1 ba1).ptr) (by simp))
  isplitl [Htok16]; { iexact Htok16 }; isplitl [Hp16]; { iexact Hp16 }; iintro %fr50 %st50 %⟨hfn50, hlocs50, hst50⟩
  have hrem16 : gcRemoveLocal ⟨mkName 16⟩ ((⟨mkName 16⟩, ⟨ba16, some (id16, ())⟩) :: (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42) =
      (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot16]
  rw [hrem16] at hlocs50
  -- [50..54] SL 17, 18; _18 := &(*_14); Call _17 := slice_sum(Move _18); SD 18
  iapply (gc_step_sl 17 gcU64Ty gcSz8 gcAl8 fr50 hst50 hfn50 hlocs50 rfl mainMfn_l17 gc_u64_layout (gc_u64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot17]))
  iintro %id17 %ba17 %fr51 %st51 %⟨_, _, _, hfn51, hlocs51, hst51⟩ Htok17 Hun17 #Hinfo17
  iapply (gc_step_sl 18 gcRefShrSliceU64Ty gcSz16 gcAl8 fr51 hst51 hfn51 hlocs51 rfl mainMfn_l18 gc_refShrSliceU64_layout (gcMain_refShrSliceU64_wf _) (by simp [gcHasLocal, gcLocalEq_mkName, hnot18]))
  iintro %id18 %ba18 %fr52 %st52 %⟨_, _, _, hfn52, hlocs52, hst52⟩ Htok18 Hun18 #Hinfo18
  let thin1 : MrThinPtr := ⟨ba1, some (id1, ())⟩
  ihave #Hlp14_52 := gc_localPlace_of_allocInfo fr52 14 id14 ba14 gcRefShrSliceU64Ty gcSz16 gcAl8 (hfn52 ▸ mainMfn_l14) (hlocs52.get (by simp)) $$ Hinfo14
  ihave Hreb52 := (gcMain_step_reborrow_slice3 (TermPost := TermPost) (post := post) mainMfn_l18 (by gc_kernel_cbv) (by gc_kernel_cbv)
    fr52 hst52 hfn52 id18 id14 ba18 ba14 (hlocs52.get (by simp)) thin1 (.own 1) (.Int 10) (.Int 20) (.Int 30) hb1 ha1 hi1) $$
    Hinfo18 Hlp14_52 Hun18
  iapply Hreb52 $$ Hp14 Hsl Hinb_sl
  iintro Hp18 Hp14 Hsl %st53 %hsr53
  rcases gc_sameRuntime_frame hsr53 hst52 with ⟨fr53, hst53, hfn53, hloc53⟩; have hlocs53 : MainLocals fr53.locals _ := hloc53 ▸ hlocs52
  have hfn53_m : fr53.func = mainMfn := hfn53.trans hfn52
  ihave #Hlp18_53 := gc_localPlace_of_allocInfo fr53 18 id18 ba18 gcRefShrSliceU64Ty gcSz16 gcAl8 (hfn53_m ▸ mainMfn_l18) (hlocs53.get (by simp)) $$ Hinfo18
  let slPlace : MrPlace := { ptr := wideSlPtr, aligned := true }
  let D_sl3 : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env slPlace (.own 1) [.Int 10, .Int 20, .Int 30] gcU64Ty ∗
    live_place_inbounds X86_64 slPlace gcSz24)
  iapply (gcMain_step_call1_move_ptr_retU64 sliceSumName sliceSumMfn gcRefShrSliceU64Ty gcSz16
    (.Ptr wideSlPtr) D_sl3
    sliceSumMfn_get sliceSumMfn_cc sliceSumMfn_ret sliceSumMfn_args sliceSumMfn_l1
    gcMain_abi_refSlice (gcMain_refShrSliceU64_wf _)
    (gcMain_iwp_checkValueDeref_ptr_sliceU64_3 TermPost ci.tid env0 thin1 (.own 1) (.Int 10) (.Int 20) (.Int 30))
    (sliceSum3Spec pc0 (.own 1) thin1 10 20 30 (by decide))
    (sliceSum3_lfn_spec pc0 hprog TermPost hfn_dom (.own 1) thin1 10 20 30 (by decide))
    (by gc_kernel_cbv) (by gc_kernel_cbv) hfn_dom mainMfn_l17
    fr53 hst53 id17 id18 ba17 ba18 (hlocs53.get (by simp))) $$ Hlp18_53 Hun17 Hp18 [Hsl] []
  · dsimp only [D_sl3]; iframe Hsl Hinb_sl
  · iintro ⟨Hsl, #Hinb_sl'⟩; iunfold sliceSum3Spec
    ihave Hsl := gcMain_cast_slice_pts { ptr := thin1.widen (some (.ElementCount 3)), aligned := true }
      [.Int (Int.ofNat (10 : UInt64).toNat), .Int (Int.ofNat (20 : UInt64).toNat), .Int (Int.ofNat (30 : UInt64).toNat)] $$ Hsl []
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; { ipureintro; exact ⟨rfl, hb1, ha1, hi1⟩ }; iframe Hsl Hinb_sl'
  iintro %rv17 Hpost17 Hp17 Hun18 %st54 %hsr54
  iunfold sliceSum3Spec at Hpost17; icases Hpost17 with ⟨%hrv17, Hsl, _⟩; subst hrv17
  ihave Hsl := gcMain_cast_slice_pts { ptr := (stackPlace id1 ba1).ptr.thin_pointer.widen (some (.ElementCount 3)), aligned := (stackPlace id1 ba1).aligned }
    [.Int 10, .Int 20, .Int 30] $$ Hsl []; { ipureintro; exact ⟨rfl, rfl⟩ }
  ihave Hp17 := gcMain_cast_pts_val (.Int 60) $$ Hp17 []; { ipureintro; rfl }
  ihave Hp1 := (live_typed_slice_pts_iff_array pc0.env (stackPlace id1 ba1) (.own 1) [.Int 10, .Int 20, .Int 30] gcU64Ty 3 (gcMain_arr3U64_wf _)).2 $$ Hsl
  irevert Hp1; rw [show MiniRust.Ty.Array gcU64Ty 3 = gcArr3U64Ty from rfl]; iintro Hp1
  rcases gc_sameRuntime_frame hsr54 hst53 with ⟨fr54, hst54, hfn54, hloc54⟩; have hlocs54 : MainLocals fr54.locals _ := hloc54 ▸ hlocs53
  iapply (gc_step_sd_uninit 18 gcRefShrSliceU64Ty gcSz16 gcAl8 fr54 hst54 (hfn54.trans hfn53_m) hlocs54 rfl
    mainMfn_l18 gc_refShrSliceU64_layout (gcMain_refShrSliceU64_wf _) id18 ba18 (by simp))
  isplitl [Htok18]; { iexact Htok18 }; isplitl [Hun18]; { iexact Hun18 }; iintro %fr55 %st55 %⟨hfn55, hlocs55, hst55⟩
  have hrem18 : gcRemoveLocal ⟨mkName 18⟩ ((⟨mkName 18⟩, ⟨ba18, some (id18, ())⟩) :: (⟨mkName 17⟩, ⟨ba17, some (id17, ())⟩) ::
      (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42) =
      (⟨mkName 17⟩, ⟨ba17, some (id17, ())⟩) :: (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩) :: live42 := by
    simp [gcRemoveLocal, gcLocalEq_mkName, gcRemoveLocal_of_hasLocal_false hnot18]
  rw [hrem18] at hlocs55
  unfold mainSbTail at st55 ⊢
  ihave Hk := Hk $$ %id14 %id17 %ba14 %ba17 %fr55 %st55 []
  · ipureintro; exact ⟨hfn55, hlocs55, hst55⟩
  ihave Hk := Hk $$ Hp1 Htok14 Hp14; iapply Hk $$ Htok17 Hp17 Hinfo17

end MainAstPhasesImpl

end LLBC.Showcases.GenericsAndContainers
