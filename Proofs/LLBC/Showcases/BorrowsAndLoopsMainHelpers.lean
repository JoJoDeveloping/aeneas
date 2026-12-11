/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.BorrowsAndLoopsCtrl

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Structured LLBC AST Verification: `main` Helpers & Call Wrappers (`borrows.llbc`)

Companion AST step and call-wrapper lemmas (`Pair<u64>` / `Maybe<u64>` borrows, aggregates, and
direct calls to `swap_u64`, `inc_chosen`, `swap_pair<u64>`, `split_shared_sum`, `mut_reborrow_loop`,
`unwrap_or`, `add_with_overflow<u64>`, and `minirust_print`) supporting `main_lfn_spec` and the
parameter-free closed machine adequacy theorem `borrows_verified_no_ub_panic_abort` in
`Proofs/LLBC/Showcases/BorrowsAndLoops.lean`.
-/

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

section MainHelpers

@[reducible] def llbcLocalPairU64 (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcPairU64 }

@[reducible] def llbcRefMutPairU64 (n : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Ref llbcPairU64 .Mut reg }

@[reducible] def llbcDerefLocalPairU64 (n : Nat) (rk : MiniRust.LLBC.RefKind)
    (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection { kind := .Local n, ty := .Ref llbcPairU64 rk reg } .Deref, ty := llbcPairU64 }

@[reducible] def llbcPairU64Ref : MiniRust.LLBC.TypeDeclRef :=
  { id := 1, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64CopyTraits } }

@[reducible] def llbcMaybeU64Ref : MiniRust.LLBC.TypeDeclRef :=
  { id := 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64CopyTraits } }

theorem borrows_mainMfn_locals (n : Nat) :
    (n = 0 ∨ n = 3 ∨ n = 8 ∨ n = 16 ∨ n = 32 → mainMfn.locals.get { raw := mkName n } = some unitTy) ∧
    (n = 1 ∨ n = 2 ∨ n = 14 ∨ n = 15 ∨ n = 19 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 30 ∨ n = 33 →
      mainMfn.locals.get { raw := mkName n } = some u64Ty) ∧
    (n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 →
      mainMfn.locals.get { raw := mkName n } = some refMutU64Ty) ∧
    (n = 13 → mainMfn.locals.get { raw := mkName n } = some pairU64Ty) ∧
    (n = 17 ∨ n = 18 → mainMfn.locals.get { raw := mkName n } = some refMutPairU64Ty) ∧
    (n = 20 ∨ n = 21 → mainMfn.locals.get { raw := mkName n } = some refShrPairU64Ty) ∧
    (n = 24 → mainMfn.locals.get { raw := mkName n } = some maybeU64MonoTy) ∧
    (n = 29 ∨ n = 31 → mainMfn.locals.get { raw := mkName n } = some tupleU64BoolTy) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hn
  · rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · subst hn; rfl
  · rcases hn with rfl | rfl <;> rfl
  · rcases hn with rfl | rfl <;> rfl
  · subst hn; rfl
  · rcases hn with rfl | rfl <;> rfl

private theorem borrows_tbl_fnOfKey_0 :
    borrowsTbl.fnOfKey { funId := 0, env := emptyMonoEnvOps } = some ⟨mkName 1⟩ := by cbv

private def borrows_r_u64_main : ResolvedTy :=
  { ty := u64Ty, pointee := u64Pointee, nominalKey := .int u64IntTy }

private def u64CopyMonoEnv : MonoEnv :=
  { tyArgs := [borrows_r_u64_main], constArgs := [],
    traitArgs := [.Builtin 0 [] false, .Impl 0 [] [] [], .NoopDestruct],
    traitArgParents := [.ofBuiltin [(.Builtin 3 [] false, .empty)], .empty, .empty] }

private theorem borrows_resolveCalleeFull_swapPairU64 :
    resolveCalleeFull? X86_64 borrowsBundle emptyMonoEnvOps
      (.Fun { funId := 2, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] }) =
    .ok (.mono { funId := 2, env := u64CopyMonoEnv }) := by
  cbv

private theorem borrows_tbl_fnOfKey_2_u64 :
    borrowsTbl.fnOfKey { funId := 2, env := u64CopyMonoEnv } = some ⟨mkName 3⟩ := by cbv

private theorem borrows_monoProg_fun0 :
    borrowsMonoProg.functions.get ⟨mkName 0⟩ = some mainMfn := rfl
private theorem borrows_monoProg_fun1 :
    borrowsMonoProg.functions.get ⟨mkName 1⟩ = some swapU64Mfn := rfl
private theorem borrows_monoProg_fun2 :
    borrowsMonoProg.functions.get ⟨mkName 2⟩ = some incChosenMfn := rfl
private theorem borrows_monoProg_fun3 :
    borrowsMonoProg.functions.get ⟨mkName 3⟩ = some swapPairU64Mfn := rfl
private theorem borrows_monoProg_fun4 :
    borrowsMonoProg.functions.get ⟨mkName 4⟩ = some splitSharedSumMfn := rfl
private theorem borrows_monoProg_fun5 :
    borrowsMonoProg.functions.get ⟨mkName 5⟩ = some mutReborrowLoopMfn := rfl
private theorem borrows_monoProg_fun6 :
    borrowsMonoProg.functions.get ⟨mkName 6⟩ = some unwrapOrMfn := rfl
private theorem borrows_monoProg_fun7 :
    borrowsMonoProg.functions.get ⟨mkName 7⟩ = some addOverflowMfn := rfl
private theorem borrows_monoProg_fun8 :
    borrowsMonoProg.functions.get ⟨mkName 8⟩ = some printMfn := rfl

private theorem borrows_callAbi_fun2_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 2, generics := g } .C = false := by cbv
private theorem borrows_callAbi_fun5_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 5, generics := g } .C = false := by cbv
private theorem borrows_callAbi_fun6_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 6, generics := g } .C = false := by cbv
private theorem borrows_callAbi_fun7_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 7, generics := g } .C = false := by cbv
private theorem borrows_callAbi_fun9_not_Rust (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 9, generics := g } .Rust = false := by cbv
private theorem borrows_callAbi_fun10_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 10, generics := g } .C = false := by cbv

private theorem borrows_abi_pairU64 : checkAbiCompatibility pairU64Ty pairU64Ty = .ret true := by cbv
private theorem borrows_abi_unit : checkAbiCompatibility unitTy unitTy = .ret true := by cbv
private theorem borrows_abi_refMutPairU64 : checkAbiCompatibility refMutPairU64Ty refMutPairU64Ty = .ret true := by cbv

private theorem borrows_calleeInst_swapPairU64 {fnName : FnName}
    (hci : CalleeInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps
      (.Fun { funId := 2, typeArgs := [5], constArgs := [], traitRefs := [4, 8, 2] }) (some fnName)) :
    fnName = ⟨mkName 3⟩ := by
  cases hci
  · rename_i key _ hres htbl _
    rw [borrows_resolveCalleeFull_swapPairU64] at hres
    injection hres with h'; cases h'
    rw [borrows_tbl_fnOfKey_2_u64] at htbl
    exact (Option.some.inj htbl).symm
  · rename_i hres _ _; rw [borrows_resolveCalleeFull_swapPairU64] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_swapPairU64] at hres; cases hres
  · rename_i hres _ _ _ _; rw [borrows_resolveCalleeFull_swapPairU64] at hres; cases hres
  · rename_i hres _ _ _; rw [borrows_resolveCalleeFull_swapPairU64] at hres; cases hres

private theorem borrows_tyLowers_refMutPairU64 {reg : MiniRust.LLBC.Region} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle (.Ref llbcPairU64 .Mut reg) pt) : pt = 18 := by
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
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_refMutPairU64_polyIdx {pt : PolyTyId}
    (h : (match borrowsBundle.polyTypes[pt]? with
      | some (.Ref m p) => m == .Mutable && checkTyLowers borrowsCrate 8 borrowsBundle llbcPairU64 p
      | _ => false) = true) :
    pt = 18 := by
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
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_refShrPairU64_polyIdx {pt : PolyTyId}
    (h : (match borrowsBundle.polyTypes[pt]? with
      | some (.Ref m p) => m == .Immutable && checkTyLowers borrowsCrate 8 borrowsBundle llbcPairU64 p
      | _ => false) = true) :
    pt = 16 := by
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
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_rvalueLowers_refLocalPairU64 {src : Nat} {reg : MiniRust.LLBC.Region}
    {bk : MiniRust.LLBC.BorrowKind} {mR : PolyValueExpr}
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    (hr : RvalueLowers borrowsCrate 8 borrowsBundle (.Ref (llbcLocalPairU64 src) bk) (.Ref llbcPairU64 .Mut reg) mR) :
    mR = .AddrOf (.Local src) 18 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hr
  rcases hbk with rfl | rfl <;>
  · cases mR with
    | AddrOf mp pt =>
      dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      rw [borrows_placeLowers_local hr.1, borrows_refMutPairU64_polyIdx hr.2]
    | _ => dsimp only at hr; cases hr

private theorem borrows_rvalueLowers_refDerefPairU64 {src : Nat} {regSrc regDst : MiniRust.LLBC.Region}
    {bk : MiniRust.LLBC.BorrowKind} {mR : PolyValueExpr}
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    (hr : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Ref (llbcDerefLocalPairU64 src .Mut regSrc) bk) (.Ref llbcPairU64 .Mut regDst) mR) :
    mR = .AddrOf (.Deref (.Load (.Local src)) 15) 18 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hr
  rcases hbk with rfl | rfl <;>
  · cases mR with
    | AddrOf mp pt =>
      dsimp only at hr
      simp only [Bool.and_eq_true] at hr
      obtain ⟨pt', rfl, hpt_ty⟩ := borrows_placeLowers_derefLocal hr.1
      have hty1 : TyLowers borrowsCrate 8 borrowsBundle llbcPairU64 pt' := hpt_ty
      rw [borrows_tyLowers_pairU64 hty1, borrows_refMutPairU64_polyIdx hr.2]
    | _ => dsimp only at hr; cases hr

private theorem borrows_rvalueLowers_refLocalShrPairU64 {src : Nat} {reg : MiniRust.LLBC.Region}
    {mR : PolyValueExpr}
    (hr : RvalueLowers borrowsCrate 8 borrowsBundle (.Ref (llbcLocalPairU64 src) .Shared) (.Ref llbcPairU64 .Shared reg) mR) :
    mR = .AddrOf (.Local src) 16 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hr
  cases mR with
  | AddrOf mp pt =>
    dsimp only at hr
    simp only [Bool.and_eq_true] at hr
    rw [borrows_placeLowers_local hr.1, borrows_refShrPairU64_polyIdx hr.2]
  | _ => dsimp only at hr; cases hr

private theorem borrows_rvalueLowers_refDerefShrPairU64 {src : Nat} {regSrc regDst : MiniRust.LLBC.Region}
    {mR : PolyValueExpr}
    (hr : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Ref (llbcDerefLocalPairU64 src .Shared regSrc) .Shared) (.Ref llbcPairU64 .Shared regDst) mR) :
    mR = .AddrOf (.Deref (.Load (.Local src)) 15) 16 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hr
  cases mR with
  | AddrOf mp pt =>
    dsimp only at hr
    simp only [Bool.and_eq_true] at hr
    obtain ⟨pt', rfl, hpt_ty⟩ := borrows_placeLowers_derefLocal hr.1
    have hty1 : TyLowers borrowsCrate 8 borrowsBundle llbcPairU64 pt' := hpt_ty
    rw [borrows_tyLowers_pairU64 hty1, borrows_refShrPairU64_polyIdx hr.2]
  | _ => dsimp only at hr; cases hr

private theorem borrows_rvalueInst_addrOf_local_mutPair {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv (.AddrOf (.Local src) 18) mmR) :
    mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Mutable pairU64Pointee) := by
  subst hmenv
  cases hvi with
  | addrOf _ _ mTarget pt hpl hres =>
    rw [borrows_placeInst_local hpl]
    have hpt : resolvePolyTy? X86_64 borrowsBundle emptyMonoEnvOps 18 = .ok refMutPairU64Ty := by cbv
    rw [hpt] at hres; cases hres; rfl

private theorem borrows_rvalueInst_addrOf_deref_mutPair {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.AddrOf (.Deref (.Load (.Local src)) 15) 18) mmR) :
    mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Mutable pairU64Pointee) := by
  subst hmenv
  cases hvi with
  | addrOf _ _ mTarget pt hpl hres =>
    have hpt : resolvePolyTy? X86_64 borrowsBundle emptyMonoEnvOps 18 = .ok refMutPairU64Ty := by cbv
    rw [hpt] at hres; cases hres
    cases hpl with
    | deref _ mmP mTy _ hop hres_p =>
      have hp15 : Except.map (fun x => x.ty)
          (MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 true) = .ok pairU64Ty := by cbv
      simp only [↓reduceIte, hp15] at hres_p; cases hres_p
      cases hop with
      | load _ _ hloc => rw [borrows_placeInst_local hloc]

private theorem borrows_rvalueInst_addrOf_local_shrPair {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv (.AddrOf (.Local src) 16) mmR) :
    mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pairU64Pointee) := by
  subst hmenv
  cases hvi with
  | addrOf _ _ mTarget pt hpl hres =>
    rw [borrows_placeInst_local hpl]
    have hpt : resolvePolyTy? X86_64 borrowsBundle emptyMonoEnvOps 16 = .ok refShrPairU64Ty := by cbv
    rw [hpt] at hres; cases hres; rfl

private theorem borrows_rvalueInst_addrOf_deref_shrPair {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.AddrOf (.Deref (.Load (.Local src)) 15) 16) mmR) :
    mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Immutable pairU64Pointee) := by
  subst hmenv
  cases hvi with
  | addrOf _ _ mTarget pt hpl hres =>
    have hpt : resolvePolyTy? X86_64 borrowsBundle emptyMonoEnvOps 16 = .ok refShrPairU64Ty := by cbv
    rw [hpt] at hres; cases hres
    cases hpl with
    | deref _ mmP mTy _ hop hres_p =>
      have hp15 : Except.map (fun x => x.ty)
          (MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 true) = .ok pairU64Ty := by cbv
      simp only [↓reduceIte, hp15] at hres_p; cases hres_p
      cases hop with
      | load _ _ hloc => rw [borrows_placeInst_local hloc]

private theorem borrows_rvalueLowers_aggrMaybeJust {v : Nat} {mR : PolyValueExpr}
    (hrv : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
        [.Const { kind := .Integer { ty := .Unsigned .U64, value := v }, ty := llbcU64 }])
      llbcMaybeU64 mR) :
    mR = .Variant 2 1 (.Tuple [.Constant (.Int (Int.ofNat v) u64IntTy) 5] 13) 13 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrv
  cases mR with
  | Variant adtId mvid data tyId2 =>
    cases data with
    | Tuple vals tyId1 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hrv
      rcases hrv with ⟨⟨⟨⟨rfl, rfl⟩, hty_eq⟩, hty⟩, hops⟩
      have hty' : TyLowers borrowsCrate 8 borrowsBundle llbcMaybeU64 tyId2 := by
        unfold TyLowers checkTyLowers; exact hty
      cases vals with
      | nil => unfold checkOperandListLowers at hops; cases hops
      | cons v0 rest =>
        cases rest with
        | cons _ _ => unfold checkOperandListLowers at hops; simp only [Bool.and_eq_true] at hops; unfold checkOperandListLowers at hops; cases hops.2
        | nil =>
          unfold checkOperandListLowers at hops; simp only [Bool.and_eq_true] at hops
          have hv0' : OperandLowers borrowsCrate 8 borrowsBundle
              (.Const { kind := .Integer { ty := .Unsigned .U64, value := v }, ty := llbcU64 }) v0 := by
            unfold OperandLowers checkOperandLowers; exact hops.1
          have hty2' := borrows_tyLowers_maybeU64 hty'
          rw [borrows_opLowers_constU64 hv0', hty2']
          rw [hty2'] at hty_eq; rw [hty_eq]
    | _ => simp only at hrv; cases hrv
  | _ => cases hrv

/-- Generic `LAstWP` step for `_dst := Const(v : u64)`. -/
theorem borrows_step_assign_const_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst : Nat) (v : UInt64)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst) (.Use (.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align) :
    localPlace X86_64 fr dst id_dst ba_dst u64Ty sz_dst al_dst -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat v.toNat)) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst) (.Use (.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }) true) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d Hun_d Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  rw [borrows_opLowers_constU64 (borrows_rvalueLowers_use hrl)] at hvi
  rw [borrows_valueInst_constU64 hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    u64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hlv : ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Constant (.Int (Int.ofNat v.toNat)) u64Ty)
        (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat v.toNat) ∧ tyr = u64Ty⌝)) := by
    iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th
      (Int.ofNat v.toNat) u64Ty)
    itrivial
  ihave Hlv' := Hlv
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int (Int.ofNat v.toNat)) u64Ty) := by
    unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ v.toBitVec.isLt
  isplitr; · iapply Hvv
  have hretag_eq : (rvalueNeedsRetag (.Use (.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }) true) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty) = false := rfl
  rw [hk, hretag_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hst'
  iapply Hcont $$ Hp_d %st' %hst'

/-- Generic `LAstWP` step for `_dst := Aggr(Pair<u64>, [Move(_a), Move(_b)])`. -/
theorem borrows_step_aggr_pairU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst a b : Nat) (va vb : UInt64)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalPairU64 dst)
        (.Aggregate (.Adt llbcPairU64Ref none none) [.Move (llbcLocalU64 a), .Move (llbcLocalU64 b)]) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_a : AllocId) (ba_a : Address) (sz_a : Specr.Size) (al_a : Specr.Align)
    (id_b : AllocId) (ba_b : Address) (sz_b : Specr.Size) (al_b : Specr.Align) :
    localPlace X86_64 fr dst id_dst ba_dst pairU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr a id_a ba_a u64Ty sz_a al_a -∗
    localPlace X86_64 fr b id_b ba_b u64Ty sz_b al_b -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) pairU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) u64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1)
        (.Tuple [.Int (Int.ofNat va.toNat), .Int (Int.ofNat vb.toNat)]) pairU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_a ba_a) (.own 1) u64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_b ba_b) (.own 1) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalPairU64 dst)
          (.Aggregate (.Adt llbcPairU64Ref none none) [.Move (llbcLocalU64 a), .Move (llbcLocalU64 b)]) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_a #Hlp_b Hun_d Hp_a Hp_b Hcont
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcPairU64Ref none none)
        [.Move (llbcLocalU64 a), .Move (llbcLocalU64 b)] ≠ .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (.Adt llbcPairU64Ref) = false ∨
        ∀ ref ptrOp extraOps, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcPairU64Ref none none)
          [.Move (llbcLocalU64 a), .Move (llbcLocalU64 b)] ≠ .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :=
    ⟨(fun _ h => by cases h), Or.inl (by rw [hk]; rfl)⟩
  iapply (last_assign_noSafePtrs_uninit' hnot_box)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  obtain ⟨mOp_a, mOp_b, pt, rfl, htyl, hop_a, hop_b⟩ :=
    borrows_rvalueLowers_adt2 rfl rfl rfl hrl
  rw [borrows_tyLowers_pairU64 htyl, borrows_opLowers_moveLocal hop_a, borrows_opLowers_moveLocal hop_b] at hvi
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    pairU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hp_a Hp_b Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let Φ_tup : MrValue → MiniRust.Ty → IProp GF := fun vr tyr =>
    iprop(⌜vr = .Tuple [.Int (Int.ofNat va.toNat), .Int (Int.ofNat vb.toNat)] ∧ tyr = pairU64Ty⌝ ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_a ba_a) (.own 1) u64Ty ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_b ba_b) (.own 1) u64Ty)
  let P_tup : IProp GF := iprop(
    localPlace X86_64 fr a id_a ba_a u64Ty sz_a al_a ∗
    localPlace X86_64 fr b id_b ba_b u64Ty sz_b al_b ∗
    live_place_pts X86_64 pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) u64Ty ∗
    live_place_pts X86_64 pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) u64Ty)
  have Hlv : P_tup ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmR Φ_tup := by
    rw [← hbundle, ← hprog] at hvi
    refine lval_valueInst_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th hvi Φ_tup P_tup (fun mElems mTy hres hvs => ?_)
    have hmTy_eq : mTy = pairU64Ty := by
      rw [hbundle, hmenv_eq] at hres
      change (fun x => x.ty) <$> MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 false 64 = .ok mTy at hres
      have h15 : (fun x => x.ty) <$> MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 false 64 = .ok pairU64Ty := by cbv
      rw [h15] at hres; cases hres; rfl
    subst hmTy_eq
    cases hvs
    rename_i hva hrest
    cases hrest
    rename_i hvb hnil
    cases hnil
    rw [hbundle, hprog] at hva hvb
    rw [borrows_valueInst_loadLocal hva, borrows_valueInst_loadLocal hvb]
    iintro ⟨#Hlp_a', #Hlp_b', Hp_a', Hp_b'⟩
    iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName a⟩)) [.Load (.Local ⟨mkName b⟩)] _ _ (BIBase.Entails.refl _))
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
      u64Ty sz_a al_a hcur $$ Hlp_a'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_a' Hp_b'] Hpl_a
    iintro %pa %ta ⟨%hpa, %hta⟩; subst hpa hta
    iexists (.own 1), (.Int (Int.ofNat va.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp_a']; · iexact Hp_a'
    iintro Hp_a''
    iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName b⟩)) [] _ _ (BIBase.Entails.refl _))
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName b⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl_b := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr b id_b ba_b
      u64Ty sz_b al_b hcur $$ Hlp_b'
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hp_a'' Hp_b'] Hpl_b
    iintro %pb %tb ⟨%hpb, %htb⟩; subst hpb htb
    iexists (.own 1), (.Int (Int.ofNat vb.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp_b']; · iexact Hp_b'
    iintro Hp_b''
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F := F) st.th $$ []
    · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hp_a'' Hp_b''] Hnil
    iintro %mvs %hmvs; subst hmvs
    dsimp only [Φ_tup]
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    ihave Hun_a := live_place_pts_to_uninit pc.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat va.toNat)) u64Ty $$ Hp_a''
    ihave Hun_b := live_place_pts_to_uninit pc.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat vb.toNat)) u64Ty $$ Hp_b''
    iframe Hun_a Hun_b
  ihave Hlv' := Hlv $$ [Hp_a Hp_b]
  · dsimp only [P_tup]; iframe Hlp_a Hlp_b Hp_a Hp_b
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hun_a, Hun_b⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, ⟨by rw [hprog]; exact borrows_pairU64_wf _, borrows_pairU64_noSafePtrs⟩⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv : (⊢@{IProp GF} val_valid X86_64 pc.env
      (.Tuple [.Int (Int.ofNat va.toNat), .Int (Int.ofNat vb.toNat)]) pairU64Ty) := by
    unfold val_valid pairU64Ty; dsimp only [u64Ty]
    isplitr; · (ipureintro; rfl)
    rw [tuple_fields_valid, tuple_fields_valid, tuple_fields_valid]
    unfold val_valid; dsimp only
    isplitr; · (ipureintro; exact borrows_u64_canRepresent _ va.toBitVec.isLt)
    isplitr; · (ipureintro; exact borrows_u64_canRepresent _ vb.toBitVec.isLt)
    itrivial
  isplitr; · iapply Hvv
  have hretag_eq : (rvalueNeedsRetag (.Aggregate (.Adt llbcPairU64Ref none none)
        [.Move (llbcLocalU64 a), .Move (llbcLocalU64 b)]) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcLocalPairU64 dst).ty) = false := rfl
  rw [hk, hretag_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hst'
  iapply Hcont $$ Hp_d Hun_a Hun_b %st' %hst'

/-- Generic `LAstWP` step for `_dst := Aggr(Maybe<u64>::Just, [Const(v : u64)])`. -/
theorem borrows_step_aggr_maybeU64_just {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst : Nat) (v : UInt64)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalMaybeU64 dst)
        (.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
          [.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }]) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align) :
    localPlace X86_64 fr dst id_dst ba_dst maybeU64MonoTy sz_dst al_dst -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) maybeU64MonoTy -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (maybeU64Val (some v)) maybeU64MonoTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalMaybeU64 dst)
          (.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
            [.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }]) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d Hun_d Hcont
  have hnot_box : (∀ op, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
        [.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }] ≠
        .UnaryOp (.Cast (.Other "BoxDerefTransmute")) op) ∧
      (isLoweredBoxTy ctx.krate (.Adt llbcMaybeU64Ref) = false ∨
        ∀ ref ptrOp extraOps, MiniRust.LLBC.Rvalue.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
          [.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }] ≠
          .Aggregate (.Adt ref none none) (ptrOp :: extraOps)) :=
    ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩
  iapply (last_assign_noSafePtrs_uninit' hnot_box)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  rw [borrows_rvalueLowers_aggrMaybeJust hrl] at hvi
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    maybeU64MonoTy sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let Φ_var : MrValue → MiniRust.Ty → IProp GF := fun vr tyr =>
    iprop(⌜vr = maybeU64Val (some v) ∧ tyr = maybeU64MonoTy⌝)
  have Hlv : ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th mmR Φ_var := by
    rw [← hbundle, ← hprog] at hvi
    refine lval_valueInst_variantTuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th hvi Φ_var iprop(emp) (fun mEnumTy variantTy disc mElems hres hdisc hex hvs => ?_)
    have hmEnum_eq : mEnumTy = maybeU64MonoTy := by
      rw [hbundle, hmenv_eq] at hres
      change (fun x => x.ty) <$> MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 13 false 64 = .ok mEnumTy at hres
      have h13 : (fun x => x.ty) <$> MiniRust.Poly.resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 13 false 64 = .ok maybeU64MonoTy := by cbv
      rw [h13] at hres; cases hres; rfl
    have hdisc_eq : disc = 1 := by
      rw [hbundle] at hdisc
      have hdv : variantDiscriminant? borrowsBundle 2 1 = .ok 1 := by cbv
      rw [hdv] at hdisc; cases hdisc; rfl
    subst hmEnum_eq hdisc_eq
    cases hvs
    rename_i hv0 hnil
    cases hnil
    rw [hbundle, hprog] at hv0
    rw [borrows_valueInst_constU64 hv0]
    iintro _
    iapply (LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Constant (.Int (Int.ofNat v.toNat)) u64Ty) [] _ _ (BIBase.Entails.refl _))
    ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th
      (Int.ofNat v.toNat) u64Ty $$ []
    · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hc
    iintro %mv %mty ⟨%hmv, %hmty⟩; subst hmv hmty
    ihave Hnil := LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (F := F) st.th $$ []
    · itrivial
    iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hnil
    iintro %mvs %hmvs; subst hmvs
    ipureintro; exact ⟨rfl, rfl⟩
  ihave Hlv' := Hlv
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, ⟨by rw [hprog]; exact borrows_maybeU64Mono_wf _, borrows_maybeU64Mono_noSafePtrs⟩⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv : (⊢@{IProp GF} val_valid X86_64 pc.env (maybeU64Val (some v)) maybeU64MonoTy) := by
    unfold maybeU64Val maybeU64MonoTy
    rw [val_valid.eq_def]
    dsimp only [u64Ty]
    have hget1 : ({ entries := [(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)] } :
        SpecMap Int MiniRust.Variant).get 1 = some maybeU64MonoVar1 := rfl
    rw [hget1]
    dsimp only [maybeU64MonoVar1]
    rw [val_valid.eq_def]
    dsimp only [u64Ty]
    isplitr; · (ipureintro; rfl)
    rw [tuple_fields_valid, tuple_fields_valid]
    unfold val_valid; dsimp only
    isplitr; · (ipureintro; exact borrows_u64_canRepresent _ v.toBitVec.isLt)
    itrivial
  isplitr; · iapply Hvv
  have hretag_eq : (rvalueNeedsRetag (.Aggregate (.Adt llbcMaybeU64Ref (some 1) none)
        [.Const { kind := .Integer { ty := .Unsigned .U64, value := Int.ofNat v.toNat }, ty := llbcU64 }]) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcLocalMaybeU64 dst).ty) = false := rfl
  rw [hk, hretag_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hst'
  iapply Hcont $$ Hp_d %st' %hst'

/-- Generic `LAstWP` step for `_dst := Ref(_src : Pair<u64>, bk)` (`Mut` or `TwoPhaseMut`). -/
theorem borrows_step_borrow_mut_local_pairU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src : Nat) {reg : MiniRust.LLBC.Region} (bk : MiniRust.LLBC.BorrowKind) (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefMutPairU64 dst reg) (.Ref (llbcLocalPairU64 src) bk) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (hba_s : 0 < ba_s) (hal_s : al8.isAligned ba_s = true)
    (hinb_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (v_s : MrValue) (Back : MrValue → IProp GF) :
    localPlace X86_64 fr dst id_dst ba_dst refMutPairU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s pairU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refMutPairU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s pairU64Ty -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    (∀ w, (live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) w pairU64Ty ∗
      live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16) -∗ |={⊤}=> Back w) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) refMutPairU64Ty -∗
      borrowsMutRefD pc.env pairU64Ty sz16 (stackPlace id_s ba_s) v_s Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefMutPairU64 dst reg) (.Ref (llbcLocalPairU64 src) bk) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s #Hinb_s Hback Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, _, _⟩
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
  rw [borrows_rvalueLowers_refLocalPairU64 hbk hrl] at hvi
  rw [borrows_rvalueInst_addrOf_local_mutPair hmenv_eq hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refMutPairU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hback Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  have hba_nz : ba_s ≠ 0 := Int.ne_of_gt hba_s
  have hinb_addr : SpecInt.inBounds (stackPlace id_s ba_s).ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using
      borrows_inBounds_u64_add_le hba_s (a := 0) (b := 16) (by decide) (by decide) hinb_s
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s pairU64Ty sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s pairU64Ty ∗
        live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Local ⟨mkName src⟩) (.Ref .Mutable pairU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr (stackPlace id_s ba_s).ptr ∧ tyr = refMutPairU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s pairU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) (.Ref .Mutable pairU64Pointee) pairU64Pointee rfl _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, #Hinb_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      pairU64Ty sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    icases live_place_pts_to_ptr_inbounds_acc pc.env (stackPlace id_s ba_s) (.own 1) v_s pairU64Ty sz16 al8
        borrows_pairU64_layout $$ [Hpt_s0] with ⟨%dq_al, Hraw, Hpi, Hclose⟩
    · iframe Hpt_s0 Hinb_s0
    iexists sz16, al8, dq_al
    isplitr
    · ipureintro
      refine ⟨hst_ne, hinb_addr, trivial, rfl, rfl, by decide, ?_, ?_, rfl⟩
      · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hba_nz
      · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hal_s
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hclose $$ Hraw Hpi'
  ihave Hlv' := Hlv $$ [Hpt_s]
  · iframe Hlp_s Hpt_s Hinb_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hback Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refMutPairU64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv : (⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (stackPlace id_s ba_s).ptr) refMutPairU64Ty) := by
    unfold val_valid refMutPairU64Ty ptr_valid
    dsimp only
    isplitr; · (ipureintro; exact hinb_addr)
    isplitr; · (ipureintro; trivial)
    rw [show ((PtrType.Ref .Mutable pairU64Pointee).safePointee) = some pairU64Pointee from rfl]
    dsimp only
    iexists sz16, al8; ipureintro
    refine ⟨rfl, rfl, by decide, ?_, ?_, rfl⟩
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hba_nz
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hal_s
  isplitr; · iapply Hvv
  have hretag_eq : (rvalueNeedsRetag (.Ref (llbcLocalPairU64 src) bk) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcRefMutPairU64 dst reg).ty) = false := by
    rcases hbk with rfl | rfl <;> (unfold rvalueNeedsRetag; rfl)
  rw [hk, hretag_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hp_d %st' %hst'
  ihave Hmut : borrowsMutRefD pc.env pairU64Ty sz16 (stackPlace id_s ba_s) v_s Back $$ [Hpt_s' Hback]
  · iapply (borrowsMutRefD_pack pc.env pairU64Ty sz16 (stackPlace id_s ba_s) v_s Back)
    iframe Hpt_s' Hinb_s Hback
  iapply Hcont $$ Hp_d Hmut %st' %hst'

/-- Generic `LAstWP` step for `_dst := Ref((*_src : Pair<u64>), bk)` (`Mut` or `TwoPhaseMut`). -/
theorem borrows_step_reborrow_mut_pairU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src : Nat) {regDst regSrc : MiniRust.LLBC.Region} (bk : MiniRust.LLBC.BorrowKind) (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefMutPairU64 dst regDst) (.Ref (llbcDerefLocalPairU64 src .Mut regSrc) bk) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pl_tgt : MrPlace) (v_tgt : MrValue) (Back : MrValue → IProp GF) :
    localPlace X86_64 fr dst id_dst ba_dst refMutPairU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refMutPairU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refMutPairU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty -∗
    borrowsMutRefD pc.env pairU64Ty sz16 pl_tgt v_tgt Back -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty -∗
      borrowsMutRefD pc.env pairU64Ty sz16 pl_tgt v_tgt Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefMutPairU64 dst regDst) (.Ref (llbcDerefLocalPairU64 src .Mut regSrc) bk) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s Hmut Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, _, _⟩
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
  rw [borrows_rvalueLowers_refDerefPairU64 hbk hrl] at hvi
  rw [borrows_rvalueInst_addrOf_deref_mutPair hmenv_eq hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refMutPairU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpt_s Hmut Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty $$ Hpt_s with
    ⟨Hpt_s', #Hvv_s⟩
  have Hpv_tgt_raw : val_valid X86_64 pc.env (.Ptr pl_tgt.ptr) refMutPairU64Ty ⊢@{IProp GF}
      ptr_valid X86_64 pc.env pl_tgt.ptr (.Ref .Mutable pairU64Pointee) := by
    unfold val_valid refMutPairU64Ty; iintro H; iexact H
  ihave #Hpv_tgt := Hpv_tgt_raw $$ Hvv_s
  ihave #Hpv_tgt_cp := Hpv_tgt
  iunfold ptr_valid at Hpv_tgt_cp
  icases Hpv_tgt_cp with ⟨%hinb_ptr, %hmeta_ptr, Hpt_ex⟩
  irevert Hpt_ex
  rw [show ((PtrType.Ref .Mutable pairU64Pointee).safePointee) = some pairU64Pointee from rfl]
  iintro ⟨%pSz_v, %pAl_v, %⟨_, _, _, _, _, _⟩⟩
  have hpmeta_none : pl_tgt.ptr.metadata = none := by
    cases hpm : pl_tgt.ptr.metadata with
    | none => rfl
    | some _ => rw [hpm] at hmeta_ptr; cases hmeta_ptr
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  iunfold borrowsMutRefD at Hmut
  iunfold mutRefHandle at Hmut
  icases Hmut with ⟨⟨Hpt_tgt, #Hinb_tgt⟩, Hback_tgt⟩
  have Hlv_addr : iprop(localPlace X86_64 fr src id_s ba_s refMutPairU64Ty sz_s al_s ∗
        ptr_valid X86_64 pc.env pl_tgt.ptr (.Ref .Mutable pairU64Pointee) ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty ∗
        live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt pairU64Ty ∗
        live_place_inbounds X86_64 pl_tgt sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Mutable pairU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl_tgt.ptr ∧ tyr = refMutPairU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt pairU64Ty)) := by
    refine lval_addrOf_safe_valid ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Mutable pairU64Pointee) pairU64Pointee rfl _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName src⟩)) pairU64Ty _ _ ?_
    iintro ⟨#Hlp_s0, #Hpv_tgt0, Hs, Ht, #Hit⟩
    icases live_place_pts_extract_layout pc.env pl_tgt (.own 1) v_tgt pairU64Ty $$ Ht with
      ⟨%sz_p, %al_p, ⟨%hlay_p, _, %hal_p_ok, %hpl_al_eq⟩, Ht'⟩
    have hsz_eq : sz_p = sz16 ∧ al_p = al8 := by
      rw [borrows_pairU64_layout] at hlay_p; cases hlay_p; exact ⟨rfl, rfl⟩
    obtain ⟨hsz_eq', hal_eq'⟩ := hsz_eq; subst hsz_eq' hal_eq'
    have hcomp_sz : pc.env.computeSize pairU64Pointee.layout pl_tgt.ptr.metadata = .ret sz16 := by
      unfold GlobalEnv.computeSize pairU64Pointee; rw [hpmeta_none]; rfl
    have hcomp_al : pc.env.computeAlign pairU64Pointee.layout pl_tgt.ptr.metadata = .ret al8 := by
      unfold GlobalEnv.computeAlign pairU64Pointee; rw [hpmeta_none]; rfl
    have hlay_p_r : pairU64Ty.layout X86_64 = .ret (.Sized sz16 al8) :=
      Ty.layout_eq_ret_of_layout? X86_64 pairU64Ty (.Sized sz16 al8) borrows_pairU64_layout
    have hcomp_al_t : pc.env.computeAlign (.Sized sz16 al8) pl_tgt.ptr.metadata = .ret al8 := by
      unfold GlobalEnv.computeAlign; rw [hpmeta_none]; rfl
    have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s refMutPairU64Ty sz_s al_s ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt pairU64Ty ∗
          live_place_inbounds X86_64 pl_tgt sz16) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Local ⟨mkName src⟩))
          (fun vl tyl => iprop(⌜vl = .Ptr pl_tgt.ptr ∧ tyl = refMutPairU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutPairU64Ty ∗
            live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt pairU64Ty)) := by
      refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName src⟩) _ _ ?_
      iintro ⟨#Hlp_s', Hs', Ht'', #Hit'⟩
      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
        refMutPairU64Ty sz_s al_s hcur $$ Hlp_s'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hs' Ht''] Hpl_s
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists (.own 1), (.Ptr pl_tgt.ptr), (iprop(live_place_pts X86_64 pc.env pl_tgt (.own 1) v_tgt pairU64Ty ∗
        live_place_inbounds X86_64 pl_tgt sz16))
      isplitr
      · ipureintro; refine ⟨by rw [hprog]; exact borrows_refMutPairU64_wf _, ?_⟩
        iintro ⟨Ht0, #Hit0⟩
        ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
          pl_tgt (.own 1) v_tgt pairU64Ty (.Ref .Mutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz borrows_pairU64_layout $$ [Ht0]
        · iframe Ht0 Hit0
        dsimp only [refMutPairU64Ty]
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
    iexists (.Ref .Mutable pairU64Pointee), pairU64Pointee, pl_tgt, (.own 1), v_tgt, pairU64Ty, sz16, al8, (.Sized sz16 al8), al8
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hcomp_sz, borrows_pairU64_layout, hlay_p_r, hcomp_al_t, hal_p_ok⟩
    isplitl [Ht'']; · iexact Ht''
    isplitr; · iexact Hit
    iintro Ht_back
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl_tgt (.own 1) v_tgt pairU64Ty sz16 al8
      borrows_pairU64_layout $$ [Ht_back Hit] with ⟨%dq_al, Hpi, Hclose⟩
    · iframe Ht_back Hit
    iexists sz16, dq_al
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
  isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refMutPairU64_wf _⟩
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · iexact Hvv_s
  have hretag_eq : (rvalueNeedsRetag (.Ref (llbcDerefLocalPairU64 src .Mut regSrc) bk) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcRefMutPairU64 dst regDst).ty) = false := by
    rcases hbk with rfl | rfl <;> (unfold rvalueNeedsRetag; rfl)
  rw [hk, hretag_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hs_back [Htgt_back Hback_tgt]
  iapply (borrowsMutRefD_pack pc.env pairU64Ty sz16 pl_tgt v_tgt Back); iframe Htgt_back Hinb_tgt Hback_tgt

/-- Generic `LAstWP` step for `_dst := Ref(_src : Pair<u64>, Shared)`. -/
theorem borrows_step_borrow_shr_local_pairU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src : Nat) {reg : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefShrPairU64 dst reg) (.Ref (llbcLocalPairU64 src) .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (hba_s : 0 < ba_s) (hal_s : al8.isAligned ba_s = true)
    (hinb_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true)
    (dq_s : DFrac) (v_s : MrValue) :
    localPlace X86_64 fr dst id_dst ba_dst refShrPairU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s pairU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refShrPairU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) dq_s v_s pairU64Ty -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) refShrPairU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) dq_s v_s pairU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefShrPairU64 dst reg) (.Ref (llbcLocalPairU64 src) .Shared) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s #Hinb_s Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, _, _⟩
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
  rw [borrows_rvalueLowers_refLocalShrPairU64 hrl] at hvi
  rw [borrows_rvalueInst_addrOf_local_shrPair hmenv_eq hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refShrPairU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  have hba_nz : ba_s ≠ 0 := Int.ne_of_gt hba_s
  have hinb_addr : SpecInt.inBounds (stackPlace id_s ba_s).ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using
      borrows_inBounds_u64_add_le hba_s (a := 0) (b := 16) (by decide) (by decide) hinb_s
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s pairU64Ty sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) dq_s v_s pairU64Ty ∗
        live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Local ⟨mkName src⟩) (.Ref .Immutable pairU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr (stackPlace id_s ba_s).ptr ∧ tyr = refShrPairU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) dq_s v_s pairU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) (.Ref .Immutable pairU64Pointee) pairU64Pointee rfl _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, #Hinb_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      pairU64Ty sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    icases live_place_pts_to_ptr_inbounds_acc pc.env (stackPlace id_s ba_s) dq_s v_s pairU64Ty sz16 al8
        borrows_pairU64_layout $$ [Hpt_s0] with ⟨%dq_al, Hraw, Hpi, Hclose⟩
    · iframe Hpt_s0 Hinb_s0
    iexists sz16, al8, dq_al
    isplitr
    · ipureintro
      refine ⟨hst_ne, hinb_addr, trivial, rfl, rfl, by decide, ?_, ?_, rfl⟩
      · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hba_nz
      · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hal_s
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi'
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iapply Hclose $$ Hraw Hpi'
  ihave Hlv' := Hlv $$ [Hpt_s]
  · iframe Hlp_s Hpt_s Hinb_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refShrPairU64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr
  · unfold val_valid refShrPairU64Ty ptr_valid
    isplitr; · (ipureintro; exact hinb_addr)
    isplitr; · (ipureintro; trivial)
    rw [show ((PtrType.Ref .Immutable pairU64Pointee).safePointee) = some pairU64Pointee from rfl]
    iexists sz16, al8
    ipureintro
    refine ⟨rfl, rfl, by decide, ?_, ?_, rfl⟩
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hba_nz
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hal_s
  have hretag_eq : (rvalueNeedsRetag (.Ref (llbcLocalPairU64 src) .Shared) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcRefShrPairU64 dst reg).ty) = false := by
    unfold rvalueNeedsRetag; rfl
  rw [hk, hretag_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hpt_s'

/-- Generic `LAstWP` step for `_dst := Ref((*_src : Pair<u64>), Shared)`. -/
theorem borrows_step_reborrow_shr_pairU64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src : Nat) {regDst regSrc : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefShrPairU64 dst regDst) (.Ref (llbcDerefLocalPairU64 src .Shared regSrc) .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pl_p : MrPlace) (dq_p : DFrac) (v_p : MrValue) :
    localPlace X86_64 fr dst id_dst ba_dst refShrPairU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refShrPairU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
    live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty -∗
    live_place_inbounds X86_64 pl_p sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
      live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefShrPairU64 dst regDst) (.Ref (llbcDerefLocalPairU64 src .Shared regSrc) .Shared) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s Hpt_p #Hinb_p Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, _, _⟩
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
  rw [borrows_rvalueLowers_refDerefShrPairU64 hrl] at hvi
  rw [borrows_rvalueInst_addrOf_deref_shrPair hmenv_eq hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refShrPairU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hpt_s Hpt_p Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty $$ Hpt_s with
    ⟨Hpt_s', #Hvv_s⟩
  have Hpv_p_raw : val_valid X86_64 pc.env (.Ptr pl_p.ptr) refShrPairU64Ty ⊢@{IProp GF}
      ptr_valid X86_64 pc.env pl_p.ptr (.Ref .Immutable pairU64Pointee) := by
    unfold val_valid refShrPairU64Ty; iintro H; iexact H
  ihave #Hpv_p := Hpv_p_raw $$ Hvv_s
  ihave #Hpv_p_cp := Hpv_p
  iunfold ptr_valid at Hpv_p_cp
  icases Hpv_p_cp with ⟨%hinb_ptr, %hmeta_ptr, Hpt_ex⟩
  irevert Hpt_ex
  rw [show ((PtrType.Ref .Immutable pairU64Pointee).safePointee) = some pairU64Pointee from rfl]
  iintro ⟨%pSz_v, %pAl_v, %⟨_, _, _, _, _, _⟩⟩
  have hpmeta_none : pl_p.ptr.metadata = none := by
    cases hpm : pl_p.ptr.metadata with
    | none => rfl
    | some _ => rw [hpm] at hmeta_ptr; cases hmeta_ptr
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  have hcomp_sz : pc.env.computeSize pairU64Pointee.layout pl_p.ptr.metadata = .ret sz16 := by
    unfold GlobalEnv.computeSize pairU64Pointee; rw [hpmeta_none]; rfl
  have hcomp_al : pc.env.computeAlign pairU64Pointee.layout pl_p.ptr.metadata = .ret al8 := by
    unfold GlobalEnv.computeAlign pairU64Pointee; rw [hpmeta_none]; rfl
  have hlay_p_r : pairU64Ty.layout X86_64 = .ret (.Sized sz16 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 pairU64Ty (.Sized sz16 al8) borrows_pairU64_layout
  have hcomp_al_t : pc.env.computeAlign (.Sized sz16 al8) pl_p.ptr.metadata = .ret al8 := by
    unfold GlobalEnv.computeAlign; rw [hpmeta_none]; rfl
  have Hlv_addr : iprop(localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s ∗
        ptr_valid X86_64 pc.env pl_p.ptr (.Ref .Immutable pairU64Pointee) ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
        live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty ∗
        live_place_inbounds X86_64 pl_p sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Immutable pairU64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl_p.ptr ∧ tyr = refShrPairU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty)) := by
    refine lval_addrOf_safe_valid ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (.Ref .Immutable pairU64Pointee) pairU64Pointee rfl _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName src⟩)) pairU64Ty _ _ ?_
    iintro ⟨#Hlp_s0, #Hpv_p0, Hs, Ht, #Hit⟩
    icases live_place_pts_extract_layout pc.env pl_p dq_p v_p pairU64Ty $$ Ht with
      ⟨%sz_p, %al_p, ⟨%hlay_p, _, %hal_p_ok, %hpl_al_eq⟩, Ht'⟩
    have hsz_eq : sz_p = sz16 ∧ al_p = al8 := by
      rw [borrows_pairU64_layout] at hlay_p; cases hlay_p; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hsz_eq
    have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty ∗
          live_place_inbounds X86_64 pl_p sz16) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Local ⟨mkName src⟩))
          (fun vl tyl => iprop(⌜vl = .Ptr pl_p.ptr ∧ tyl = refShrPairU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
            live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty)) := by
      refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName src⟩) _ _ ?_
      iintro ⟨#Hlp_s', Hs', Ht'', #Hit'⟩
      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
        refShrPairU64Ty sz_s al_s hcur $$ Hlp_s'
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hs' Ht''] Hpl_s
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists (.own 1), (.Ptr pl_p.ptr), (iprop(live_place_pts X86_64 pc.env pl_p dq_p v_p pairU64Ty ∗
        live_place_inbounds X86_64 pl_p sz16))
      isplitr
      · ipureintro; refine ⟨by rw [hprog]; exact borrows_refShrPairU64_wf _, ?_⟩
        iintro ⟨Ht0, #Hit0⟩
        ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
          pl_p dq_p v_p pairU64Ty (.Ref .Immutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz borrows_pairU64_layout $$ [Ht0]
        · iframe Ht0 Hit0
        dsimp only [refShrPairU64Ty]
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
    iexists (.Ref .Immutable pairU64Pointee), pairU64Pointee, pl_p, dq_p, v_p, pairU64Ty, sz16, al8, (.Sized sz16 al8), al8
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al, hcomp_sz, borrows_pairU64_layout, hlay_p_r, hcomp_al_t, hal_p_ok⟩
    isplitl [Ht'']; · iexact Ht''
    isplitr; · iexact Hit
    iintro Ht_back
    icases ptr_inbounds_alive_of_live_place_pts_sized pc.env pl_p dq_p v_p pairU64Ty sz16 al8
      borrows_pairU64_layout $$ [Ht_back Hit] with ⟨%dq_al, Hpi, Hclose⟩
    · iframe Ht_back Hit
    iexists sz16, dq_al
    isplitr; · ipureintro; exact ⟨hst_ne, hcomp_sz⟩
    isplitr; · iexact Hpv_p0
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi_back
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iframe Hs'
    iapply Hclose $$ Hpi_back
  ihave Hlv := Hlv_addr $$ [Hpt_s' Hpt_p]
  · iframe Hlp_s Hpv_p Hpt_s' Hpt_p Hinb_p
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hcont] Hlv
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hs_back, Hp_back⟩
  subst hvr htyr
  isplitr; · ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refShrPairU64_wf _⟩
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · iexact Hvv_s
  have hretag_eq : (rvalueNeedsRetag (.Ref (llbcDerefLocalPairU64 src .Shared regSrc) .Shared) &&
      !tyDefinitelyNoRetag borrowsCrate (llbcRefShrPairU64 dst regDst).ty) = false := by
    unfold rvalueNeedsRetag; rfl
  rw [hk, hretag_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d'
  iapply Hcont $$ Hpt_d' Hs_back Hp_back

/-- Generic `LAstWP` step for `_dst := Call(add_with_overflow<u64>, [Copy(_a), Copy(_b)])`. -/
theorem borrows_step_call_u64_add {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst a b : Nat)
    {st : AstState X86_64 ctx ci
      (.Call
        { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
          args := [.Copy (llbcLocalU64 a), .Copy (llbcLocalU64 b)] }
        { kind := .Local dst, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst_eq : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (id_dst : AllocId) (ba_dst : Address) (hmfn_dst : ctx.mfn.locals.get { raw := mkName dst } = some tupleU64BoolTy)
    (hget_dst : fr.locals.get { raw := mkName dst } = some ⟨ba_dst, some (id_dst, ())⟩)
    (id_a : AllocId) (ba_a : Address) (sz_a : Specr.Size) (al_a : Specr.Align)
    (id_b : AllocId) (ba_b : Address) (sz_b : Specr.Size) (al_b : Specr.Align)
    (v_a v_b : UInt64) :
    localPlace X86_64 fr a id_a ba_a u64Ty sz_a al_a -∗
    localPlace X86_64 fr b id_b ba_b u64Ty sz_b al_b -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) tupleU64BoolTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat v_a.toNat)) u64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat v_b.toNat)) u64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1)
        (.Tuple [.Int (u64IntTy.bringInBounds (ovRaw .Add v_a v_b)), .Bool (!u64IntTy.canRepresent (ovRaw .Add v_a v_b))]) tupleU64BoolTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Int (Int.ofNat v_a.toNat)) u64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Int (Int.ofNat v_b.toNat)) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call
          { func := .Regular { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } },
            args := [.Copy (llbcLocalU64 a), .Copy (llbcLocalU64 b)] }
          { kind := .Local dst, ty := llbcTupleU64Bool } { statements := [.UndefinedBehavior] } :: rest) post st) := by
  have hcur : st.th.curFrame = .ret fr := by rw [hst_eq, Thread.curFrame_append_singleton]
  have hlast : st.th.stack.getLast? = some fr := by rw [hst_eq]; exact List.getLast?_concat
  iintro #Hlp_a #Hlp_b Hun_dst Hp_a Hp_b Hcont
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      tupleU64BoolTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_tupleU64Bool_wf _) borrows_tupleU64Bool_noSafePtrs_ops
      ⟨fr, hlast, hget_dst⟩
      { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_u64_arith hfp with rfl
        rcases borrows_calleeInst_u64_add hci with rfl
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun7))
      (intWithOverflowSpec .Add v_a v_b) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_u64_arith hfp with rfl
  rcases borrows_calleeInst_u64_add hci with rfl
  have hcallee_eq : callee_fn = addOverflowMfn := by
    rw [hprog, borrows_monoProg_fun7] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun10_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_opLowers_copyLocal hca1, borrows_opLowers_copyLocal hca2] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hnil =>
  cases hnil with | nil =>
  cases ha1 with | byValue _ mv1 hv1 =>
  cases ha2 with | byValue _ mv2 hv2 =>
  rw [borrows_valueInst_loadLocal hv1, borrows_valueInst_loadLocal hv2]
  isplitr; · iapply (addOverflowMfn_lfn_spec pc0 hprog TermPost v_a v_b)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Load (.Local ⟨mkName a⟩))) [.ByValue (.Load (.Local ⟨mkName b⟩))] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st.th (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
    u64Ty sz_a al_a hcur $$ Hlp_a
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hp_b Hcont] Hpl_a
  iintro %pa_ev %ta_ev ⟨%hpa_ev, %hta_ev⟩; subst hpa_ev hta_ev
  iexists (.own 1), (.Int (Int.ofNat v_a.toNat))
  isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
  isplitl [Hp_a]; · iexact Hp_a
  iintro Hp_a
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Load (.Local ⟨mkName b⟩))) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    st.th (.Local ⟨mkName b⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_b := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr b id_b ba_b
    u64Ty sz_b al_b hcur $$ Hlp_b
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hp_b Hcont] Hpl_b
  iintro %pb_ev %tb_ev ⟨%hpb_ev, %htb_ev⟩; subst hpb_ev htb_ev
  iexists (.own 1), (.Int (Int.ofNat v_b.toNat))
  isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
  isplitl [Hp_b]; · iexact Hp_b
  iintro Hp_b
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hp_a Hp_b Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨borrows_addOverflowMfn_wf_ops, borrows_addOverflowMfn_localsValid_ops, rfl, rfl,
        borrows_abi_tupleU64Bool_ops, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, addOverflowMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
        · cases h
    ihave ⟨Hp_a, #Hv_a⟩ := borrows_live_place_pts_extract_val_valid $$ Hp_a
    ihave ⟨Hp_b, #Hv_b⟩ := borrows_live_place_pts_extract_val_valid $$ Hp_b
    isplitr; · (dsimp only [listSep]; iframe Hv_a Hv_b)
    isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
    iintro %ret_val Hpost_ov Hp_dst %st' %hst'
    iunfold intWithOverflowSpec at Hpost_ov; icases Hpost_ov with %hret_ov; subst hret_ov
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    iapply Hcont $$ Hp_dst Hp_a Hp_b %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

end MainHelpers

section MainCallWrappers

@[reducible] def llbcLocalUnit (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Adt llbcUnitRef }

private theorem borrows_swapU64Mfn_wf : Function.Wf X86_64 swapU64Mfn borrowsMonoProg := by cbv
private theorem borrows_swapU64Mfn_localsValid : Function.localsValidSize X86_64 swapU64Mfn = true := by cbv
private theorem borrows_incChosenMfn_wf : Function.Wf X86_64 incChosenMfn borrowsMonoProg := by cbv
private theorem borrows_incChosenMfn_localsValid : Function.localsValidSize X86_64 incChosenMfn = true := by cbv
private theorem borrows_swapPairU64Mfn_wf : Function.Wf X86_64 swapPairU64Mfn borrowsMonoProg := by cbv
private theorem borrows_swapPairU64Mfn_localsValid : Function.localsValidSize X86_64 swapPairU64Mfn = true := by cbv
private theorem borrows_splitSharedSumMfn_wf : Function.Wf X86_64 splitSharedSumMfn borrowsMonoProg := by cbv
private theorem borrows_splitSharedSumMfn_localsValid : Function.localsValidSize X86_64 splitSharedSumMfn = true := by cbv
private theorem borrows_mutReborrowLoopMfn_wf : Function.Wf X86_64 mutReborrowLoopMfn borrowsMonoProg := by cbv
private theorem borrows_mutReborrowLoopMfn_localsValid : Function.localsValidSize X86_64 mutReborrowLoopMfn = true := by cbv
private theorem borrows_unwrapOrMfn_wf : Function.Wf X86_64 unwrapOrMfn borrowsMonoProg := by cbv
private theorem borrows_unwrapOrMfn_localsValid : Function.localsValidSize X86_64 unwrapOrMfn = true := by cbv
private theorem borrows_printMfn_wf : Function.Wf X86_64 printMfn borrowsMonoProg := by cbv
private theorem borrows_printMfn_localsValid : Function.localsValidSize X86_64 printMfn = true := by cbv

private theorem borrows_abi_refMutU64_main : checkAbiCompatibility refMutU64Ty refMutU64Ty = .ret true := by cbv

private theorem borrows_callAbi_fun0_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 0, generics := g } .C = false := by cbv
private theorem borrows_callAbi_fun4_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 4, generics := g } .C = false := by cbv

private theorem borrows_argsInst_oneMoveLocal (n1 : Nat) (t1 : MiniRust.LLBC.Ty)
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle [.Move { kind := .Local n1, ty := t1 }] cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps) cargs mArgs) :
    mArgs = [.InPlace (.Local ⟨mkName n1⟩)] := by
  rcases cargs with _ | ⟨ca1, _ | _⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hcargs
  rw [borrows_placeLowers_local hcargs] at hargs_inst
  cases hargs_inst with | cons ha1 hnil =>
  cases hnil with | nil =>
  cases ha1 with | inPlace _ mp1 hp1 =>
  rw [borrows_placeInst_local hp1]

private theorem borrows_argsInst_twoMoveLocals (n1 n2 : Nat) (t1 t2 : MiniRust.LLBC.Ty)
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle
      [.Move { kind := .Local n1, ty := t1 }, .Move { kind := .Local n2, ty := t2 }] cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps) cargs mArgs) :
    mArgs = [.InPlace (.Local ⟨mkName n1⟩), .InPlace (.Local ⟨mkName n2⟩)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca2
  rw [borrows_placeLowers_local hca1, borrows_placeLowers_local hca2] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hnil =>
  cases hnil with | nil =>
  cases ha1 with | inPlace _ mp1 hp1 =>
  cases ha2 with | inPlace _ mp2 hp2 =>
  rw [borrows_placeInst_local hp1, borrows_placeInst_local hp2]

private theorem borrows_argsInst_constBool_twoMoveLocals (b : Bool) (n2 n3 : Nat) (t2 t3 : MiniRust.LLBC.Ty)
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle
      [.Const { kind := .Bool b, ty := llbcBool },
       .Move { kind := .Local n2, ty := t2 }, .Move { kind := .Local n3, ty := t3 }] cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps) cargs mArgs) :
    mArgs = [.ByValue (.Constant (.Bool b) .Bool), .InPlace (.Local ⟨mkName n2⟩), .InPlace (.Local ⟨mkName n3⟩)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | ⟨ca3, _ | _⟩⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2, hca3⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca2
  rcases ca3 with ⟨pv3⟩ | ⟨pp3⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca3
  have hcb : pv1 = .Constant (.Bool b) 6 := by
    cases pv1 with
    | Constant c pt =>
      cases c with
      | Bool bv =>
        unfold checkOperandLowers at hca1
        rw [checkOperandLowersAux.eq_def] at hca1
        dsimp only at hca1
        rw [checkConstOperandLowers.eq_def] at hca1
        dsimp only at hca1
        unfold checkConstLowers at hca1
        rw [checkConstLowersAux.eq_def] at hca1
        dsimp only at hca1
        simp only [Bool.and_eq_true, beq_iff_eq] at hca1
        rw [hca1.1, borrows_tyLowers_bool hca1.2]
      | _ => cases hca1
    | _ => cases hca1
  rw [hcb, borrows_placeLowers_local hca2, borrows_placeLowers_local hca3] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hrest2 =>
  cases hrest2 with | cons ha3 hnil =>
  cases hnil with | nil =>
  cases ha1 with | byValue _ mv1 hv1 =>
  cases ha2 with | inPlace _ mp2 hp2 =>
  cases ha3 with | inPlace _ mp3 hp3 =>
  have hmv1 : mv1 = .Constant (.Bool b) .Bool := by
    cases hv1 with
    | constant _ _ _ _ hres _ hci =>
      rw [borrows_resolvePolyTy_bool] at hres; cases hres
      cases hci with | bool _ => rfl
  rw [hmv1, borrows_placeInst_local hp2, borrows_placeInst_local hp3]

private theorem borrows_argsInst_twoConstU64 (a b : Nat)
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle
      [.Const { kind := .Integer { ty := .Unsigned .U64, value := a }, ty := llbcU64 },
       .Const { kind := .Integer { ty := .Unsigned .U64, value := b }, ty := llbcU64 }] cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps) cargs mArgs) :
    mArgs = [.ByValue (.Constant (.Int (Int.ofNat a)) u64Ty), .ByValue (.Constant (.Int (Int.ofNat b)) u64Ty)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
  rw [borrows_opLowers_constU64 hca1, borrows_opLowers_constU64 hca2] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hnil =>
  cases hnil with | nil =>
  cases ha1 with | byValue _ mv1 hv1 =>
  cases ha2 with | byValue _ mv2 hv2 =>
  rw [borrows_valueInst_constU64 hv1, borrows_valueInst_constU64 hv2]

private theorem borrows_argsInst_move_constU64 (n1 : Nat) (t1 : MiniRust.LLBC.Ty) (b : Nat)
    {cargs : List PolyArgumentExpr} {mArgs : List ArgumentExpr}
    (hcargs : CallArgsLowers borrowsCrate 8 borrowsBundle
      [.Move { kind := .Local n1, ty := t1 },
       .Const { kind := .Integer { ty := .Unsigned .U64, value := b }, ty := llbcU64 }] cargs)
    (hargs_inst : ListRel (ArgInst X86_64 borrowsBundle borrowsMonoProg borrowsTbl emptyMonoEnvOps) cargs mArgs) :
    mArgs = [.InPlace (.Local ⟨mkName n1⟩), .ByValue (.Constant (.Int (Int.ofNat b)) u64Ty)] := by
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
  rcases hcargs with ⟨hca1, hca2⟩
  rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers, packedSubsliceInfoAny?, placePackedMinAlignAny?] at hca1
  rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
  rw [borrows_placeLowers_local hca1, borrows_opLowers_constU64 hca2] at hargs_inst
  cases hargs_inst with | cons ha1 hrest1 =>
  cases hrest1 with | cons ha2 hnil =>
  cases hnil with | nil =>
  cases ha1 with | inPlace _ mp1 hp1 =>
  cases ha2 with | byValue _ mv2 hv2 =>
  rw [borrows_placeInst_local hp1, borrows_valueInst_constU64 hv2]

/-- Call step for `swap_u64` (`Fun 0`). -/
theorem borrows_step_call_swap_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst a b : Nat) (id_dst id_a id_b id_x id_y : AllocId) (ba_dst ba_a ba_b : Address)
    (_sz_dst sz_a sz_b : Specr.Size) (_al_dst al_a al_b : Specr.Align)
    (pl_x pl_y : MrPlace) (vx vy : UInt64)
    (hpx_eq : pl_x = { ptr := (⟨pl_x.ptr.thin_pointer.addr, some (id_x, ())⟩ : ThinPointer _).widen none, aligned := true })
    (hpy_eq : pl_y = { ptr := (⟨pl_y.ptr.thin_pointer.addr, some (id_y, ())⟩ : ThinPointer _).widen none, aligned := true })
    (hpx_meta : pl_x.ptr.metadata = none) (hpy_meta : pl_y.ptr.metadata = none)
    (BackX BackY : MrValue → IProp GF)
    {regs : List MiniRust.LLBC.Region} {regA regB : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
               args := [.Move (llbcRefMutU64 a regA), .Move (llbcRefMutU64 b regB)] }
             (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some unitTy)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr a id_a ba_a refMutU64Ty sz_a al_a -∗
    localPlace X86_64 fr b id_b ba_b refMutU64Ty sz_b al_b -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Ptr pl_x.ptr) refMutU64Ty -∗
    borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat vx.toNat)) BackX -∗
    live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr pl_y.ptr) refMutU64Ty -∗
    borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vy.toNat)) BackY -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) refMutU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) refMutU64Ty -∗
      borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat vy.toNat)) BackX -∗
      borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vx.toNat)) BackY -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
                 args := [.Move (llbcRefMutU64 a regA), .Move (llbcRefMutU64 b regB)] }
               (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  let px : ThinPointer (BasicProvenance Unit) := ⟨pl_x.ptr.thin_pointer.addr, some (id_x, ())⟩
  let py : ThinPointer (BasicProvenance Unit) := ⟨pl_y.ptr.thin_pointer.addr, some (id_y, ())⟩
  iintro #Hlp_a #Hlp_b Hun_dst Hp_a Hmx Hp_b Hmy Hcont
  iunfold borrowsMutRefD at Hmx Hmy; iunfold mutRefHandle at Hmx Hmy
  icases Hmx with ⟨⟨Hx, #Hix⟩, Hback_x⟩
  icases Hmy with ⟨⟨Hy, #Hiy⟩, Hback_y⟩
  have hcomp_sz_x : pc0.env.computeSize u64Pointee.layout pl_x.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpx_meta]; rfl
  have hcomp_sz_y : pc0.env.computeSize u64Pointee.layout pl_y.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpy_meta]; rfl
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      unitTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_unit_wf _) borrows_unit_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 0, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk0 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_0] at hk0
        rw [← Option.some.inj hk0]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun1))
      (swapU64Spec pc0 px py vx vy) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 1⟩ := by
    have hk0 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_0] at hk0; exact (Option.some.inj hk0).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = swapU64Mfn := by
    rw [hprog, borrows_monoProg_fun1] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun0_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_twoMoveLocals a b (.Ref llbcU64 .Mut regA) (.Ref llbcU64 .Mut regB) hcargs hargs_inst]
  isplitr; · iapply (swapU64_lfn_spec pc0 hbundle hprog TermPost px py vx vy)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName a⟩)) [.InPlace (.Local ⟨mkName b⟩)] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
    refMutU64Ty sz_a al_a hcur $$ Hlp_a
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_a Hx Hback_x Hp_b Hy Hback_y Hcont] Hpl_a
  iintro %pa %ta ⟨%hpa, %hta⟩; subst hpa hta
  iexists (.Ptr pl_x.ptr), (iprop(live_place_pts X86_64 pc0.env pl_x (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
    live_place_inbounds X86_64 pl_x sz8))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl_x (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8
      rfl hcomp_sz_x borrows_u64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refMutU64Ty]; iapply wpi_wand $$ Hchk0; iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_a]; · iexact Hp_a
  isplitl [Hx]; · iframe Hx Hix
  iintro ⟨Hun_a, #Hv_a, Hx, _⟩
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName b⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName b⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_b := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr b id_b ba_b
    refMutU64Ty sz_b al_b hcur $$ Hlp_b
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun_a Hx Hback_x Hp_b Hy Hback_y Hcont] Hpl_b
  iintro %pb %tb ⟨%hpb, %htb⟩; subst hpb htb
  iexists (.Ptr pl_y.ptr), (iprop(live_place_pts X86_64 pc0.env pl_y (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
    live_place_inbounds X86_64 pl_y sz8))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl_y (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8
      rfl hcomp_sz_y borrows_u64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refMutU64Ty]; iapply wpi_wand $$ Hchk0; iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_b]; · iexact Hp_b
  isplitl [Hy]; · iframe Hy Hiy
  iintro ⟨Hun_b, #Hv_b, Hy, _⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_a Hx Hback_x Hun_b Hy Hback_y Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_swapU64Mfn_wf, borrows_swapU64Mfn_localsValid, rfl, rfl, borrows_abi_unit, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, swapU64Mfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64_main, borrows_refMutU64_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64_main, borrows_refMutU64_wf _⟩
        · cases h
    isplitr; · (dsimp only [listSep]; iframe Hv_a Hv_b)
    isplitl [Hx Hy]
    · iunfold swapU64Spec
      isplitr; · (ipureintro; rw [← hpx_eq, ← hpy_eq])
      rw [← hpx_eq, ← hpy_eq]
      iframe Hx Hix Hy Hiy
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold swapU64Spec at Hpost
    icases Hpost with ⟨%hret_eq, Hx', #Hix', Hy', #Hiy'⟩; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    irevert Hx' Hix'; dsimp only [stackPlace]; rw [← hpx_eq]; iintro Hx' #Hix'
    irevert Hy' Hiy'; dsimp only [py]; rw [← hpy_eq]; iintro Hy' #Hiy'
    ihave Hmx' : borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat vy.toNat)) BackX $$ [Hx' Hback_x]
    · unfold borrowsMutRefD mutRefHandle; dsimp only; isplitl [Hx']
      · iframe Hx' Hix'
      · iexact Hback_x
    ihave Hmy' : borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vx.toNat)) BackY $$ [Hy' Hback_y]
    · unfold borrowsMutRefD mutRefHandle; dsimp only; isplitl [Hy']
      · iframe Hy' Hiy'
      · iexact Hback_y
    iapply Hcont $$ Hp_dst Hun_a Hun_b Hmx' Hmy' %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `inc_chosen(true, ...)` (`Fun 4`). -/
theorem borrows_step_call_inc_chosen_true {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst a b : Nat) (id_dst id_a id_b : AllocId) (ba_dst ba_a ba_b : Address)
    (_sz_dst sz_a sz_b : Specr.Size) (_al_dst al_a al_b : Specr.Align)
    (pl_x pl_y : MrPlace) (vx vy : UInt64) (hnoov : vx.toNat + 1 < 2 ^ 64)
    (hpx_al : pl_x.aligned = true) (hpx_meta : pl_x.ptr.metadata = none)
    (hpy_al : pl_y.aligned = true) (hpy_meta : pl_y.ptr.metadata = none)
    (BackX BackY : MrValue → IProp GF)
    {regs : List MiniRust.LLBC.Region} {regA regB : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 4, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
               args := [.Const { kind := .Bool true, ty := llbcBool }, .Move (llbcRefMutU64 a regA), .Move (llbcRefMutU64 b regB)] }
             (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some unitTy)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr a id_a ba_a refMutU64Ty sz_a al_a -∗
    localPlace X86_64 fr b id_b ba_b refMutU64Ty sz_b al_b -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Ptr pl_x.ptr) refMutU64Ty -∗
    borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat vx.toNat)) BackX -∗
    live_place_pts X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) (.Ptr pl_y.ptr) refMutU64Ty -∗
    borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vy.toNat)) BackY -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) refMutU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_b ba_b) (.own 1) refMutU64Ty -∗
      borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat (vx + 1).toNat)) BackX -∗
      borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vy.toNat)) BackY -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 4, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
                 args := [.Const { kind := .Bool true, ty := llbcBool }, .Move (llbcRefMutU64 a regA), .Move (llbcRefMutU64 b regB)] }
               (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro #Hlp_a #Hlp_b Hun_dst Hp_a Hmx Hp_b Hmy Hcont
  iunfold borrowsMutRefD at Hmx Hmy; iunfold mutRefHandle at Hmx Hmy
  icases Hmx with ⟨⟨Hx, #Hix⟩, Hback_x⟩
  icases Hmy with ⟨⟨Hy, #Hiy⟩, Hback_y⟩
  have hcomp_sz_x : pc0.env.computeSize u64Pointee.layout pl_x.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpx_meta]; rfl
  have hcomp_sz_y : pc0.env.computeSize u64Pointee.layout pl_y.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpy_meta]; rfl
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      unitTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_unit_wf _) borrows_unit_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 4, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk4 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_4] at hk4
        rw [← Option.some.inj hk4]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun2))
      (incChosenSpec pc0 true pl_x pl_y vx vy hnoov) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 2⟩ := by
    have hk4 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_4] at hk4; exact (Option.some.inj hk4).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = incChosenMfn := by
    rw [hprog, borrows_monoProg_fun2] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun4_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_constBool_twoMoveLocals true a b (.Ref llbcU64 .Mut regA) (.Ref llbcU64 .Mut regB) hcargs hargs_inst]
  isplitr; · iapply (incChosen_lfn_spec pc0 hbundle hprog TermPost hfn_dom0 true pl_x pl_y vx vy hnoov)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Constant (.Bool true) .Bool)) [.InPlace (.Local ⟨mkName a⟩), .InPlace (.Local ⟨mkName b⟩)]
    _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  ihave Hcb := lval_const_bool ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th true $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_a Hx Hback_x Hp_b Hy Hback_y Hcont] Hcb
  iintro %vb %tb ⟨%hvb, %htb⟩; subst hvb htb
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName a⟩)) [.InPlace (.Local ⟨mkName b⟩)] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
    refMutU64Ty sz_a al_a hcur $$ Hlp_a
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_a Hx Hback_x Hp_b Hy Hback_y Hcont] Hpl_a
  iintro %pa %ta ⟨%hpa, %hta⟩; subst hpa hta
  iexists (.Ptr pl_x.ptr), (iprop(live_place_pts X86_64 pc0.env pl_x (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty ∗
    live_place_inbounds X86_64 pl_x sz8))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl_x (.own 1) (.Int (Int.ofNat vx.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8
      rfl hcomp_sz_x borrows_u64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refMutU64Ty]; iapply wpi_wand $$ Hchk0; iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_a]; · iexact Hp_a
  isplitl [Hx]; · iframe Hx Hix
  iintro ⟨Hun_a, #Hv_a, Hx, _⟩
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName b⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName b⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_b := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr b id_b ba_b
    refMutU64Ty sz_b al_b hcur $$ Hlp_b
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hun_a Hx Hback_x Hp_b Hy Hback_y Hcont] Hpl_b
  iintro %pb %tb ⟨%hpb, %htb⟩; subst hpb htb
  iexists (.Ptr pl_y.ptr), (iprop(live_place_pts X86_64 pc0.env pl_y (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty ∗
    live_place_inbounds X86_64 pl_y sz8))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refMutU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl_y (.own 1) (.Int (Int.ofNat vy.toNat)) u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8
      rfl hcomp_sz_y borrows_u64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refMutU64Ty]; iapply wpi_wand $$ Hchk0; iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_b]; · iexact Hp_b
  isplitl [Hy]; · iframe Hy Hiy
  iintro ⟨Hun_b, #Hv_b, Hy, _⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_a Hx Hback_x Hun_b Hy Hback_y Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_incChosenMfn_wf, borrows_incChosenMfn_localsValid, rfl, rfl, borrows_abi_unit, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, incChosenMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨.Bool, rfl, borrows_abi_bool_ops, borrows_bool_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64_main, borrows_refMutU64_wf _⟩
        · rcases List.mem_cons.mp h with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutU64Ty, rfl, borrows_abi_refMutU64_main, borrows_refMutU64_wf _⟩
          · cases h
    have Hv_true : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Bool true) .Bool) := by
      unfold val_valid; ipureintro; trivial
    ihave #Hvt := Hv_true
    isplitr; · (dsimp only [listSep]; iframe Hvt Hv_a Hv_b)
    isplitl [Hx Hy]
    · iunfold incChosenSpec
      isplitr; · (ipureintro; exact ⟨rfl, hpx_al, hpx_meta, hpy_al, hpy_meta⟩)
      iframe Hx Hix Hy Hiy
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold incChosenSpec at Hpost
    icases Hpost with ⟨%hret_eq, Hx', #Hix', Hy', #Hiy'⟩; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    irevert Hx' Hy'; simp only [↓reduceIte]; iintro Hx' Hy'
    ihave Hmx' : borrowsMutRefD pc0.env u64Ty sz8 pl_x (.Int (Int.ofNat (vx + 1).toNat)) BackX $$ [Hx' Hback_x]
    · unfold borrowsMutRefD mutRefHandle; dsimp only; isplitl [Hx']
      · iframe Hx' Hix'
      · iexact Hback_x
    ihave Hmy' : borrowsMutRefD pc0.env u64Ty sz8 pl_y (.Int (Int.ofNat vy.toNat)) BackY $$ [Hy' Hback_y]
    · unfold borrowsMutRefD mutRefHandle; dsimp only; isplitl [Hy']
      · iframe Hy' Hiy'
      · iexact Hback_y
    iapply Hcont $$ Hp_dst Hun_a Hun_b Hmx' Hmy' %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `swap_pair<u64>` (`Fun 2`). -/
theorem borrows_step_call_swap_pair_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst a : Nat) (id_dst id_a : AllocId) (ba_dst ba_a : Address)
    (_sz_dst sz_a : Specr.Size) (_al_dst al_a : Specr.Align)
    (p_tgt : MrPlace) (vx vy : UInt64)
    (htgt_al : p_tgt.aligned = true) (htgt_meta : p_tgt.ptr.metadata = none)
    (htgt_al8 : al8.isAligned p_tgt.ptr.thin_pointer.addr = true)
    (htgt_inb : SpecInt.inBounds (p_tgt.ptr.thin_pointer.addr + sz16.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (htgt_pos : 0 < p_tgt.ptr.thin_pointer.addr)
    (Back : MrValue → IProp GF)
    {regs : List MiniRust.LLBC.Region} {regA : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs, regions := regs } },
               args := [.Move (llbcRefMutPairU64 a regA)] }
             (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some unitTy)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr a id_a ba_a refMutPairU64Ty sz_a al_a -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Ptr p_tgt.ptr) refMutPairU64Ty -∗
    borrowsMutRefD pc0.env pairU64Ty sz16 p_tgt (.Tuple [.Int (Int.ofNat vx.toNat), .Int (Int.ofNat vy.toNat)]) Back -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) refMutPairU64Ty -∗
      borrowsMutRefD pc0.env pairU64Ty sz16 p_tgt (.Tuple [.Int (Int.ofNat vy.toNat), .Int (Int.ofNat vx.toNat)]) Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs, regions := regs } },
                 args := [.Move (llbcRefMutPairU64 a regA)] }
               (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro #Hlp_a Hun_dst Hp_a Hm Hcont
  iunfold borrowsMutRefD at Hm; iunfold mutRefHandle at Hm
  icases Hm with ⟨⟨Hp_p, #Hip⟩, Hback⟩
  have hcomp_sz : pc0.env.computeSize pairU64Pointee.layout p_tgt.ptr.metadata = .ret sz16 := by
    unfold GlobalEnv.computeSize pairU64Pointee; rw [htgt_meta]; rfl
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      unitTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_unit_wf _) borrows_unit_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs, regions := regs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_u64_arith hfp with rfl
        rcases borrows_calleeInst_swapPairU64 hci with rfl
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun3))
      (swapPairU64Spec pc0 p_tgt vx vy) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_u64_arith hfp with rfl
  rcases borrows_calleeInst_swapPairU64 hci with rfl
  have hcallee_eq : callee_fn = swapPairU64Mfn := by
    rw [hprog, borrows_monoProg_fun3] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun2_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_oneMoveLocal a (.Ref llbcPairU64 .Mut regA) hcargs hargs_inst]
  isplitr; · iapply (swapPairU64_lfn_spec pc0 (by rw [hbundle]; exact borrowsBundle_fuelStable _) hbundle hprog TermPost p_tgt vx vy)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName a⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
    refMutPairU64Ty sz_a al_a hcur $$ Hlp_a
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_a Hp_p Hback Hcont] Hpl_a
  iintro %pa %ta ⟨%hpa, %hta⟩; subst hpa hta
  iexists (.Ptr p_tgt.ptr), (iprop(live_place_pts X86_64 pc0.env p_tgt (.own 1)
    (.Tuple [.Int (Int.ofNat vx.toNat), .Int (Int.ofNat vy.toNat)]) pairU64Ty ∗ live_place_inbounds X86_64 p_tgt sz16))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refMutPairU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk0 := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      p_tgt (.own 1) (.Tuple [.Int (Int.ofNat vx.toNat), .Int (Int.ofNat vy.toNat)]) pairU64Ty
      (.Ref .Mutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz borrows_pairU64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refMutPairU64Ty]; iapply wpi_wand $$ Hchk0; iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_a]; · iexact Hp_a
  isplitl [Hp_p]; · iframe Hp_p Hip
  iintro ⟨Hun_a, #Hv_a, Hp_p, _⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_a Hp_p Hback Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_swapPairU64Mfn_wf, borrows_swapPairU64Mfn_localsValid, rfl, rfl, borrows_abi_unit, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, swapPairU64Mfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨refMutPairU64Ty, rfl, borrows_abi_refMutPairU64, borrows_refMutPairU64_wf _⟩
      · cases h
    isplitr; · (dsimp only [listSep]; iframe Hv_a)
    isplitl [Hp_p]
    · iunfold swapPairU64Spec
      isplitr; · (ipureintro; exact ⟨rfl, htgt_al, htgt_meta, htgt_al8, htgt_inb, htgt_pos⟩)
      iframe Hp_p Hip
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold swapPairU64Spec at Hpost
    icases Hpost with ⟨%hret_eq, Hp', #Hip'⟩; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    ihave Hm' : borrowsMutRefD pc0.env pairU64Ty sz16 p_tgt
        (.Tuple [.Int (Int.ofNat vy.toNat), .Int (Int.ofNat vx.toNat)]) Back $$ [Hp' Hback]
    · unfold borrowsMutRefD mutRefHandle; dsimp only; isplitl [Hp']
      · iframe Hp' Hip'
      · iexact Hback
    iapply Hcont $$ Hp_dst Hun_a Hm' %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `split_shared_sum` (`Fun 7`). -/
theorem borrows_step_call_split_shared_sum {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst a : Nat) (id_dst id_a : AllocId) (ba_dst ba_a : Address)
    (_sz_dst sz_a : Specr.Size) (_al_dst al_a : Specr.Align)
    (dq_p : DFrac) (pl_p : MrPlace) (vf vs : UInt64) (hnoov : vf.toNat + vs.toNat < 2 ^ 64)
    (hp_al : pl_p.aligned = true) (hp_meta : pl_p.ptr.metadata = none)
    (hp_pos : 0 < pl_p.ptr.thin_pointer.addr) (hp_al8 : al8.isAligned pl_p.ptr.thin_pointer.addr = true)
    (hp_inb16 : SpecInt.inBounds (pl_p.ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true)
    {regs : List MiniRust.LLBC.Region} {regA : MiniRust.LLBC.Region}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 7, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
               args := [.Move (llbcRefShrPairU64 a regA)] }
             (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some u64Ty)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr a id_a ba_a refShrPairU64Ty sz_a al_a -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
    live_place_pts X86_64 pc0.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
    live_place_inbounds X86_64 pl_p sz16 -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (vf + vs).toNat)) u64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_a ba_a) (.own 1) refShrPairU64Ty -∗
      live_place_pts X86_64 pc0.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 7, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } },
                 args := [.Move (llbcRefShrPairU64 a regA)] }
               (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro #Hlp_a Hun_dst Hp_a Hp_p #Hinb_p Hcont
  have hcomp_sz : pc0.env.computeSize pairU64Pointee.layout pl_p.ptr.metadata = .ret sz16 := by
    unfold GlobalEnv.computeSize pairU64Pointee; rw [hp_meta]; rfl
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      u64Ty ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_u64_wf _) borrows_u64_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 7, generics := { types := [], constGenerics := [], traitRefs := [], regions := regs } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk7 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_7] at hk7
        rw [← Option.some.inj hk7]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun4))
      (splitSharedSumSpec pc0 dq_p pl_p vf vs hnoov) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 4⟩ := by
    have hk7 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_7] at hk7; exact (Option.some.inj hk7).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = splitSharedSumMfn := by
    rw [hprog, borrows_monoProg_fun4] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun7_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_oneMoveLocal a (.Ref llbcPairU64 .Shared regA) hcargs hargs_inst]
  isplitr; · iapply (splitSharedSum_lfn_spec pc0 hbundle hprog TermPost hfn_dom0 dq_p pl_p vf vs hnoov)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName a⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName a⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_a := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr a id_a ba_a
    refShrPairU64Ty sz_a al_a hcur $$ Hlp_a
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_a Hp_p Hcont] Hpl_a
  iintro %pa %ta ⟨%hpa, %hta⟩; subst hpa hta
  iexists (.Ptr pl_p.ptr), (iprop(live_place_pts X86_64 pc0.env pl_p dq_p
    (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗ live_place_inbounds X86_64 pl_p sz16))
  isplitr
  · ipureintro
    refine ⟨by rw [hprog]; exact borrows_refShrPairU64_wf _, ?_⟩
    iintro ⟨Ht0, #Hit0⟩
    ihave Hchk := iwp_checkValueDerefLang_ptr_live (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
      pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty
      (.Ref .Immutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz borrows_pairU64_layout $$ [Ht0]
    · iframe Ht0 Hit0
    dsimp only [refShrPairU64Ty]
    iapply wpi_wand $$ Hchk
    iintro %_ Ht1; iframe Ht1 Hit0
  isplitl [Hp_a]; · iexact Hp_a
  isplitl [Hp_p]; · iframe Hp_p Hinb_p
  iintro ⟨Hun_a, #Hv_a, Hp_p, _⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_a Hp_p Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_splitSharedSumMfn_wf, borrows_splitSharedSumMfn_localsValid, rfl, rfl, borrows_abi_u64_ops, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, splitSharedSumMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨refShrPairU64Ty, rfl, borrows_abi_refShrPairU64_ops, borrows_refShrPairU64_wf _⟩
      · cases h
    isplitr; · (dsimp only [listSep]; iframe Hv_a)
    isplitl [Hp_p]
    · iunfold splitSharedSumSpec
      isplitr; · (ipureintro; exact ⟨rfl, hp_al, hp_meta, hp_pos, hp_al8, hp_inb16⟩)
      iframe Hp_p Hinb_p
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold splitSharedSumSpec at Hpost
    icases Hpost with ⟨%hret_eq, Hp_p', _⟩; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    iapply Hcont $$ Hp_dst Hun_a Hp_p' %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `mut_reborrow_loop` (`Fun 5`) with constant arguments. -/
theorem borrows_step_call_mut_reborrow_loop {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst : Nat) (id_dst : AllocId) (ba_dst : Address) (x steps : UInt64)
    (hnoov : x.toNat + steps.toNat < 2 ^ 64)
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 5, generics := { types := [], constGenerics := [], traitRefs := [] } },
               args := [.Const { kind := .Integer { ty := .Unsigned .U64, value := x.toNat }, ty := llbcU64 },
                        .Const { kind := .Integer { ty := .Unsigned .U64, value := steps.toNat }, ty := llbcU64 }] }
             (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some u64Ty)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (x + steps).toNat)) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 5, generics := { types := [], constGenerics := [], traitRefs := [] } },
                 args := [.Const { kind := .Integer { ty := .Unsigned .U64, value := x.toNat }, ty := llbcU64 },
                          .Const { kind := .Integer { ty := .Unsigned .U64, value := steps.toNat }, ty := llbcU64 }] }
               (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro Hun_dst Hcont
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      u64Ty ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_u64_wf _) borrows_u64_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 5, generics := { types := [], constGenerics := [], traitRefs := [] } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk5 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_5] at hk5
        rw [← Option.some.inj hk5]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun5))
      (mutReborrowLoopSpec x steps hnoov) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 5⟩ := by
    have hk5 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_5] at hk5; exact (Option.some.inj hk5).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = mutReborrowLoopMfn := by
    rw [hprog, borrows_monoProg_fun5] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun5_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_twoConstU64 x.toNat steps.toNat hcargs hargs_inst]
  isplitr; · iapply (mutReborrowLoop_lfn_spec pc0 hbundle hprog TermPost hfn_dom0 x steps hnoov)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Constant (.Int (Int.ofNat x.toNat)) u64Ty))
    [.ByValue (.Constant (.Int (Int.ofNat steps.toNat)) u64Ty)] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  ihave Hcx := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (Int.ofNat x.toNat) u64Ty $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hcont] Hcx
  iintro %vx %tx ⟨%hvx, %htx⟩; subst hvx htx
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Constant (.Int (Int.ofNat steps.toNat)) u64Ty)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  ihave Hcs := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (Int.ofNat steps.toNat) u64Ty $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hcont] Hcs
  iintro %vs %ts ⟨%hvs, %hts⟩; subst hvs hts
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_mutReborrowLoopMfn_wf, borrows_mutReborrowLoopMfn_localsValid, rfl, rfl, borrows_abi_u64_ops, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, mutReborrowLoopMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
        · cases h
    have Hvx_v : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat x.toNat)) u64Ty) := by
      unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ x.toBitVec.isLt
    have Hvs_v : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat steps.toNat)) u64Ty) := by
      unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ steps.toBitVec.isLt
    ihave #Hvx := Hvx_v
    ihave #Hvs := Hvs_v
    isplitr; · (dsimp only [listSep]; iframe Hvx Hvs)
    isplitr; · (iunfold mutReborrowLoopSpec; ipureintro; rfl)
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold mutReborrowLoopSpec at Hpost
    icases Hpost with %hret_eq; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    iapply Hcont $$ Hp_dst %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `unwrap_or` (`Fun 6`) on `[Move(m : Maybe<u64>), Const(d : u64)]`. -/
theorem borrows_step_call_unwrap_or {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst src : Nat) (id_dst id_s : AllocId) (ba_dst ba_s : Address)
    (sz_s : Specr.Size) (al_s : Specr.Align)
    (m : Option UInt64) (d : UInt64)
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 6, generics := { types := [], constGenerics := [], traitRefs := [] } },
               args := [.Move (llbcLocalMaybeU64 src),
                        .Const { kind := .Integer { ty := .Unsigned .U64, value := d.toNat }, ty := llbcU64 }] }
             (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some u64Ty)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr src id_s ba_s maybeU64MonoTy sz_s al_s -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (maybeU64Val m) maybeU64MonoTy -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1)
        (.Int (Int.ofNat (match m with | none => d | some v => v).toNat)) u64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) maybeU64MonoTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 6, generics := { types := [], constGenerics := [], traitRefs := [] } },
                 args := [.Move (llbcLocalMaybeU64 src),
                          .Const { kind := .Integer { ty := .Unsigned .U64, value := d.toNat }, ty := llbcU64 }] }
               (llbcLocalU64 dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro #Hlp_s Hun_dst Hp_s Hcont
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      u64Ty ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_u64_wf _) borrows_u64_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 6, generics := { types := [], constGenerics := [], traitRefs := [] } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk6 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_6] at hk6
        rw [← Option.some.inj hk6]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun6))
      (unwrapOrSpec m d) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 6⟩ := by
    have hk6 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_6] at hk6; exact (Option.some.inj hk6).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = unwrapOrMfn := by
    rw [hprog, borrows_monoProg_fun6] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .Rust := by
    rw [hk] at habi
    cases cc with | Rust => rfl | C => rw [borrows_callAbi_fun6_not_C] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_move_constU64 src llbcMaybeU64 d.toNat hcargs hargs_inst]
  isplitr; · iapply (unwrapOr_lfn_spec pc0 hbundle hprog TermPost m d)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName src⟩))
    [.ByValue (.Constant (.Int (Int.ofNat d.toNat)) u64Ty)] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
    maybeU64MonoTy sz_s al_s hcur $$ Hlp_s
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_s Hcont] Hpl_s
  iintro %ps %ts ⟨%hps, %hts⟩; subst hps hts
  iexists (maybeU64Val m)
  isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_maybeU64Mono_wf _, borrows_maybeU64Mono_noSafePtrs⟩)
  isplitl [Hp_s]; · iexact Hp_s
  iintro ⟨Hun_s, #Hv_s⟩
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.ByValue (.Constant (.Int (Int.ofNat d.toNat)) u64Ty)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th)
  ihave Hcd := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (Int.ofNat d.toNat) u64Ty $$ []
  · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_s Hcont] Hcd
  iintro %vd %td ⟨%hvd, %htd⟩; subst hvd htd
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_s Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_unwrapOrMfn_wf, borrows_unwrapOrMfn_localsValid, rfl, rfl, borrows_abi_u64_ops, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, unwrapOrMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨maybeU64MonoTy, rfl, borrows_abi_maybeU64Mono_ops, borrows_maybeU64Mono_wf _⟩
      · rcases List.mem_cons.mp h with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
        · cases h
    have Hvd_v : (⊢@{IProp GF} val_valid X86_64 pc0.env (.Int (Int.ofNat d.toNat)) u64Ty) := by
      unfold val_valid u64Ty; dsimp only; ipureintro; exact borrows_u64_canRepresent _ d.toBitVec.isLt
    ihave #Hvd := Hvd_v
    isplitr; · (dsimp only [listSep]; iframe Hv_s Hvd)
    isplitr; · (iunfold unwrapOrSpec; ipureintro; rfl)
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold unwrapOrSpec at Hpost
    icases Hpost with %hret_eq; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    iapply Hcont $$ [Hp_dst] [Hun_s] %st' %hst'
    · cases m <;> iexact Hp_dst
    · iexact Hun_s
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

/-- Call step for `minirust_print` (`Fun 9`, ABI `.C`). -/
theorem borrows_step_call_print {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} (hbundle : pc0.bundle = borrowsBundle) (hprog : pc0.env.prog = borrowsMonoProg)
    {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    (hk : ctx.krate = borrowsCrate) (hp : ctx.ptrSize = 8)
    (htbl : ctx.tbl = borrowsTbl) (hmenv : ctx.κ.monoEnv = emptyMonoEnvOps)
    (hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (dst src : Nat) (id_dst id_s : AllocId) (ba_dst ba_s : Address)
    (sz_s : Specr.Size) (al_s : Specr.Align)
    (x : UInt64) (s : String)
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular { kind := .Fun 9, generics := { types := [], constGenerics := [], traitRefs := [] } },
               args := [.Move (llbcLocalU64 src)] }
             (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (hfr_last : st.th.stack.getLast? = some fr)
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some unitTy)
    (hget_dst : fr.locals.get ⟨mkName dst⟩ = some ⟨ba_dst, some (id_dst, ())⟩) :
    localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitTy -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty -∗
    output_is pc0.env.stdout s -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) unitValue unitTy -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_s ba_s) (.own 1) u64Ty -∗
      output_is pc0.env.stdout (s ++ toString x.toNat ++ "\n") -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask
        (.Call { func := .Regular { kind := .Fun 9, generics := { types := [], constGenerics := [], traitRefs := [] } },
                 args := [.Move (llbcLocalU64 src)] }
               (llbcLocalUnit dst) { statements := [.UndefinedBehavior] } :: rest) post st) := by
  iintro #Hlp_s Hun_dst Hp_s Hout Hcont
  iapply (Iris.BI.later_intro.trans
    (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := dst) rfl rfl
      unitTy ⟨ba_dst, some (id_dst, ())⟩ hmfn_dst
      (by rw [hprog]; exact borrows_unit_wf _) borrows_unit_noSafePtrs
      ⟨fr, hfr_last, hget_dst⟩
      { kind := .Fun 9, generics := { types := [], constGenerics := [], traitRefs := [] } }
      rfl (regularDirectCall_of_funId ctx)
      (fun callee fnName hfp hci => by
        rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
        rcases borrows_fnPtrLowers_fun_empty hfp with rfl
        have hk9 := borrows_calleeInst_fun_empty hci
        rw [borrows_tbl_fnOfKey_9] at hk9
        rw [← Option.some.inj hk9]
        exact hfn_dom0 _ _ (by rw [hprog]; exact borrows_monoProg_fun8))
      (printSpec pc0.env x s) _ (BIBase.Entails.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp, hbundle] at hfp; rw [hbundle, hprog, htbl, hmenv] at hci
  rcases borrows_fnPtrLowers_fun_empty hfp with rfl
  have hfn_eq : fnName = ⟨mkName 8⟩ := by
    have hk9 := borrows_calleeInst_fun_empty hci
    rw [borrows_tbl_fnOfKey_9] at hk9; exact (Option.some.inj hk9).symm
  subst hfn_eq
  have hcallee_eq : callee_fn = printMfn := by
    rw [hprog, borrows_monoProg_fun8] at hfn_prog; exact (Option.some.inj hfn_prog).symm
  subst hcallee_eq
  have hcc_eq : cc = .C := by
    rw [hk] at habi
    cases cc with | C => rfl | Rust => rw [borrows_callAbi_fun9_not_Rust] at habi; cases habi
  subst hcc_eq
  rw [hk, hp, hbundle] at hcargs
  rw [hbundle, hprog, htbl, hmenv] at hargs_inst
  rw [borrows_argsInst_oneMoveLocal src llbcU64 hcargs hargs_inst]
  isplitr; · iapply (printMfn_lfn_spec pc0 hprog TermPost x s)
  isplitl [Hun_dst]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun_dst)
  iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th
    (.InPlace (.Local ⟨mkName src⟩)) [] _ _ (BIBase.Entails.refl _))
  iapply (larg_inPlace_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th
    (.Local ⟨mkName src⟩) _ _ (BIBase.Entails.refl _))
  ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
    u64Ty sz_s al_s hcur $$ Hlp_s
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
    [Hp_s Hout Hcont] Hpl_s
  iintro %ps %ts ⟨%hps, %hts⟩; subst hps hts
  iexists (.Int (Int.ofNat x.toNat))
  isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
  isplitl [Hp_s]; · iexact Hp_s
  iintro ⟨Hun_s, #Hv_s⟩
  iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
    (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st.th) (args := [])
    (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$ [Hun_s Hout Hcont]
  · iintro %eval0 %heval0; subst heval0
    isplitr
    · ipureintro
      refine ⟨by rw [hprog]; exact borrows_printMfn_wf, borrows_printMfn_localsValid, rfl, rfl, borrows_abi_unit, rfl, ?_⟩
      intro loc cval cty hmem
      dsimp only [Function.args, printMfn] at hmem
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
      · cases h
    isplitr; · (dsimp only [listSep]; iframe Hv_s)
    isplitl [Hout]
    · iunfold printSpec; isplitr; · (ipureintro; rfl)
      iexact Hout
    iintro %ret_val Hpost Hp_dst %st' %hst'
    iunfold printSpec at Hpost
    icases Hpost with ⟨%hret_eq, Hout'⟩; subst hret_eq
    irevert Hp_dst; rw [borrows_stackPlace_widen_eq]; iintro Hp_dst
    iapply Hcont $$ Hp_dst Hun_s Hout' %st' %hst'
  · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st.th)
    itrivial

end MainCallWrappers

end LLBC.Showcases.BorrowsAndLoops
