/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.BorrowsAndLoopsRefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

/-!
# Structured LLBC AST Verification: Shared Borrow, Reborrow & Enum Step Helpers + `split_shared_sum` (`borrows.llbc`)

Provides reusable AST-level step lemmas for mutable/shared borrows, integer comparisons, and enum
discriminants/projections, and verifies `split_shared_sum` (`fd 7`, `mfn 4`) **100% at the
structured LLBC AST level** (`LAstWP` via `Proofs.LLBC.AstWP` and `Proofs.LLBC.AstTactics`),
with zero raw CFG basic-block stepping.
-/

namespace LLBC.Showcases.BorrowsAndLoops

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt

section OpsHelpers

@[reducible] def llbcIsize : MiniRust.LLBC.Ty :=
  .Scalar (.Integer (.Signed .Isize))

@[reducible] def llbcU64CopyTraits : List MiniRust.LLBC.TraitRef :=
  [ { kind := .BuiltinOrAuto false
        [{ kind := .BuiltinOrAuto false [] [] false, traitDeclId := 3,
           traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } }]
        [] false,
      traitDeclId := 0,
      traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } },
    { kind := .BuiltinOrAuto true [] [] false,
      traitDeclId := 1,
      traitGenerics := { types := [llbcU64], constGenerics := [], traitRefs := [] } } ]

@[reducible] def llbcPairU64 : MiniRust.LLBC.Ty :=
  .Adt { id := 1, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64CopyTraits }, builtin := none }

@[reducible] def llbcMaybeU64 : MiniRust.LLBC.Ty :=
  .Adt { id := 2, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64CopyTraits }, builtin := none }

@[reducible] def llbcRefShrPairU64 (n : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Ref llbcPairU64 .Shared reg }

@[reducible] def llbcRefShrU64 (n : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := .Ref llbcU64 .Shared reg }

@[reducible] def llbcFieldDerefShrPair (src idx : Nat) (reg : MiniRust.LLBC.Region := .Erased) : MiniRust.LLBC.Place :=
  { kind := .Projection ({ kind := .Projection (llbcRefShrPairU64 src reg) .Deref, ty := llbcPairU64 }) (.Field none idx),
    ty := llbcU64 }

@[reducible] def llbcLocalIsize (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcIsize }

@[reducible] def llbcLocalMaybeU64 (n : Nat) : MiniRust.LLBC.Place :=
  { kind := .Local n, ty := llbcMaybeU64 }

@[reducible] def emptyMonoEnvOps : MonoEnv :=
  { tyArgs := [], constArgs := [], traitArgs := [] }

def maybeU64MonoVar0 : Variant :=
  { ty := .Tuple [] { «end» := sz16, align := al8, packed_align := none } none,
    tagger := ⟨[(sz0, (u64IntTy, 0))]⟩ }

def maybeU64MonoVar1 : Variant :=
  { ty := .Tuple [({ raw := 8 }, u64Ty)] { «end» := sz16, align := al8, packed_align := none } none,
    tagger := ⟨[(sz0, (u64IntTy, 1))]⟩ }

def maybeU64MonoTy : MiniRust.Ty :=
  .Enum ⟨[(0, maybeU64MonoVar0), (1, maybeU64MonoVar1)]⟩ i64IntTy
    (.Branch sz0 u64IntTy .Invalid ⟨[((0, 1), .Known 0), ((1, 2), .Known 1)]⟩) sz16 al8

theorem borrows_maybeU64Mono_eq_oracle :
    (borrowsBundle.oracle.entries[2]'(by decide)).monoTy = maybeU64MonoTy := rfl

theorem borrows_maybeU64Mono_layout : maybeU64MonoTy.layout? X86_64 = some (.Sized sz16 al8) := by
  decide

theorem borrows_maybeU64Mono_wf (prog : Program) : maybeU64MonoTy.Wf X86_64 prog := by
  unfold Ty.Wf maybeU64MonoTy maybeU64MonoVar0 maybeU64MonoVar1 u64Ty u64IntTy i64IntTy; cbv

theorem borrows_maybeU64Mono_noSafePtrs : maybeU64MonoTy.hasNoSafePtrs = true := by cbv

def maybeU64Val (m : Option UInt64) : MrValue :=
  match m with
  | none => .Variant 0 (.Tuple [])
  | some v => .Variant 1 (.Tuple [.Int (Int.ofNat v.toNat)])

theorem borrows_i64_wf (prog : Program) : (.Int i64IntTy : MiniRust.Ty).Wf X86_64 prog := by
  unfold Ty.Wf Ty.checkWf IntType.checkWf; rfl

theorem borrows_i64_layout : (.Int i64IntTy : MiniRust.Ty).layout? X86_64 = some (.Sized sz8 al8) := by
  decide

theorem borrows_i64_noSafePtrs : (.Int i64IntTy : MiniRust.Ty).hasNoSafePtrs = true := by cbv

theorem borrows_refShrU64_noSafePtrs : (!tyHasSafePtr refShrU64Ty) = false := by cbv
theorem borrows_refMutU64_noSafePtrs : (!tyHasSafePtr refMutU64Ty) = false := by cbv
theorem borrows_refShrPairU64_noSafePtrs : (!tyHasSafePtr refShrPairU64Ty) = false := by cbv
theorem borrows_tupleU64Bool_noSafePtrs_ops : tupleU64BoolTy.hasNoSafePtrs = true := by cbv

theorem borrows_abi_u64_ops : checkAbiCompatibility u64Ty u64Ty = .ret true := by cbv
theorem borrows_abi_bool_ops : checkAbiCompatibility .Bool .Bool = .ret true := by cbv
theorem borrows_abi_tupleU64Bool_ops : checkAbiCompatibility tupleU64BoolTy tupleU64BoolTy = .ret true := by cbv
theorem borrows_abi_refShrPairU64_ops : checkAbiCompatibility refShrPairU64Ty refShrPairU64Ty = .ret true := by cbv
theorem borrows_abi_maybeU64Mono_ops : checkAbiCompatibility maybeU64MonoTy maybeU64MonoTy = .ret true := by cbv

theorem borrows_addOverflowMfn_wf_ops : Function.Wf X86_64 addOverflowMfn borrowsMonoProg := by cbv
theorem borrows_addOverflowMfn_localsValid_ops : Function.localsValidSize X86_64 addOverflowMfn = true := by cbv
theorem borrows_subOverflowMfn_wf_ops : Function.Wf X86_64 subOverflowMfn borrowsMonoProg := by cbv
theorem borrows_subOverflowMfn_localsValid_ops : Function.localsValidSize X86_64 subOverflowMfn = true := by cbv

theorem borrows_variantDiscriminant_maybe_1 :
    variantDiscriminant? borrowsBundle 2 1 = .ok 1 := rfl

theorem borrows_tyLowers_pairU64 {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle llbcPairU64 pt) : pt = 15 := by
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
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_tyLowers_maybeU64 {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle llbcMaybeU64 pt) : pt = 13 := by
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
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_al8_add8_ops {a : Int} (h : al8.isAligned a = true) :
    al8.isAligned (a + 8) = true := by
  change (a % 8 == 0) = true at h
  change ((a + 8) % 8 == 0) = true
  simp only [beq_iff_eq] at h ⊢
  omega

theorem borrows_resolvePolyTy_pairU64_po_empty (b : Bool) :
    (resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 b).map (·.ty) = .ok pairU64Ty := by
  cases b <;> cbv

theorem borrows_resolvePolyTy_maybeU64_empty :
    resolvePolyTy? X86_64 borrowsBundle emptyMonoEnvOps 13 = .ok maybeU64MonoTy := by cbv

theorem borrows_resolvePolyTy_i64 (monoEnv : MonoEnv) :
    resolvePolyTy? X86_64 borrowsBundle monoEnv 14 = .ok (.Int i64IntTy) := rfl

/-- Generic `StorageDead` helper on an uninitialized local. -/
theorem borrows_step_dead_uninit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {k : Nat} {ty : MiniRust.Ty} {sz : Specr.Size} {al : Specr.Align}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead k :: rest)}
    {th_prev : Thread (BasicMem X86_64)} {fr_prev : StackFrame (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th_prev st.th)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false)
    (hmfn_loc : ctx.mfn.locals.get ⟨mkName k⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (expected_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfr_locs : fr_prev.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩)
    (hnone_exp : expected_locs.get ⟨mkName k⟩ = none) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = expected_locs ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead k :: rest) post st := by
  iintro ⟨Htok, Hun, Hk⟩
  iapply (last_storageDead_raw_uninit' hns hmfn_loc hlay hwf)
  iintro %fr_a %⟨hst_a, _, _⟩
  have hfr_a_locs : fr_a.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩ := by
    have hcl := Thread.SameRuntime.curFrame_locals_eq hsr
    rw [hst_prev, hst_a, List.getLast?_concat, List.getLast?_concat] at hcl
    dsimp only [Option.map] at hcl
    rw [Option.some.inj hcl, hfr_locs]
  have hget : fr_a.locals.get ⟨mkName k⟩ = some ⟨ba, some (id, ())⟩ := by
    rw [hfr_a_locs]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
  iexists id, ⟨ba, some (id, ())⟩
  isplitr; · (ipureintro; exact ⟨hget, rfl⟩)
  isplitl [Htok]; · iexact Htok
  isplitl [Hun]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun)
  iintro %locs' %fr' %st' %⟨hrem, _, _, _, hfunc', hloc', hst'⟩
  have hlocs' : fr'.locals = expected_locs := by
    rw [hloc']; rw [hfr_a_locs] at hrem
    rw [LLBC.IrisExt.specMap_insertOnly_remove_of_get_none expected_locs ⟨mkName k⟩ _ hnone_exp] at hrem
    injection hrem with _ h_eq; exact h_eq.symm
  iapply Hk $$ %fr' %st' []; · (ipureintro; exact ⟨hfunc', hlocs', hst'⟩)

/-- Generic `StorageDead` helper on a live local (converting `live_place_pts` to `uninit`). -/
theorem borrows_step_dead_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc0 : ProgCtx X86_64} {ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    {k : Nat} {ty : MiniRust.Ty} {sz : Specr.Size} {al : Specr.Align}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead k :: rest)}
    {th_prev : Thread (BasicMem X86_64)} {fr_prev : StackFrame (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th_prev st.th)
    (hst_prev : th_prev = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_prev], state := .Enabled, unwind_payloads := ci.up })
    (hns : Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false)
    (hmfn_loc : ctx.mfn.locals.get ⟨mkName k⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (v : MrValue) (expected_locs : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hfr_locs : fr_prev.locals = expected_locs.insertOnly ⟨mkName k⟩ ⟨ba, some (id, ())⟩)
    (hnone_exp : expected_locs.get ⟨mkName k⟩ = none) :
    (stackSlotTok X86_64 id .Stack ba sz al ∗
      live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) v ty ∗
      (∀ fr' st', ⌜fr'.func = ctx.mfn ∧ fr'.locals = expected_locs ∧
          st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
        LAstWP ctx ci TermPost ci.entryMask rest post st')) ⊢@{IProp GF}
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead k :: rest) post st := by
  iintro ⟨Htok, Hp, Hk⟩
  ihave Hun := live_place_pts_to_uninit pc0.env (stackPlace id ba) (.own 1) v ty $$ Hp
  iapply (borrows_step_dead_uninit hsr hst_prev hns hmfn_loc hlay hwf id ba expected_locs hfr_locs hnone_exp)
  iframe Htok Hun Hk

private theorem borrows_refMutU64_polyIdx {pt : PolyTyId}
    (h : (match borrowsBundle.polyTypes[pt]? with
      | some (.Ref m inner) => m == .Mutable && checkTyLowers borrowsCrate 8 borrowsBundle llbcU64 inner
      | _ => false) = true) : pt = 7 := by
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
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

/-- Helper for `RvalueLowers` of `Ref (.Local src) .Mut` on `u64`. -/
theorem borrows_rvalueLowers_refLocalU64 {src : Nat} {reg : MiniRust.LLBC.Region}
    {bk : MiniRust.LLBC.BorrowKind} {mR : PolyValueExpr}
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    (hrl : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Ref { kind := .Local src, ty := llbcU64 } bk) (.Ref llbcU64 .Mut reg) mR) :
    mR = .AddrOf (.Local src) 7 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  rcases hbk with rfl | rfl <;>
  · cases mR with
    | AddrOf mp pt =>
      dsimp only at hrl
      simp only [Bool.and_eq_true] at hrl
      rw [borrows_placeLowers_local hrl.1, borrows_refMutU64_polyIdx hrl.2]
    | _ => dsimp only at hrl; cases hrl

theorem borrows_rvalueInst_addrOf_local_u64 {tbl : MonoTables} {monoEnv : MonoEnv}
    {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv (.AddrOf (.Local src) 7) mmR) :
    mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Mutable u64Pointee) := by
  cases hvi with
  | addrOf _ _ mmP _ hp hres =>
    rw [borrows_placeInst_local hp]
    rw [borrows_resolvePolyTy_refMutU64] at hres
    cases hres; rfl

theorem borrows_tyLowers_refShrU64 {reg : MiniRust.LLBC.Region} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle (.Ref llbcU64 .Shared reg) pt) : pt = 17 := by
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
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

theorem borrows_tyLowers_refShrPairU64 {reg : MiniRust.LLBC.Region} {pt : PolyTyId}
    (h : TyLowers borrowsCrate 8 borrowsBundle (.Ref llbcPairU64 .Shared reg) pt) : pt = 16 := by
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
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

private theorem borrows_refShrU64_polyIdx {pt : PolyTyId}
    (h : (match borrowsBundle.polyTypes[pt]? with
      | some (.Ref m inner) => m == .Immutable && checkTyLowers borrowsCrate 8 borrowsBundle llbcU64 inner
      | _ => false) = true) : pt = 17 := by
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
  · rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · have hnone : borrowsBundle.polyTypes[k + 22]? = none :=
      Array.getElem?_eq_none (by change 22 ≤ k + 22; omega)
    rw [hnone] at h; cases h

/-- Helper for `RvalueLowers` of `Ref ((*src).f_i) .Shared` on `&Pair<u64>`. -/
theorem borrows_rvalueLowers_refFieldShrPair {src i : Nat}
    {regSrc regDst : MiniRust.LLBC.Region} {mR : PolyValueExpr}
    (hi : i = 0 ∨ i = 1)
    (hrl : RvalueLowers borrowsCrate 8 borrowsBundle (.Ref (llbcFieldDerefShrPair src i regSrc) .Shared)
      (.Ref llbcU64 .Shared regDst) mR) :
    mR = .AddrOf (.Field (.Deref (.Load (.Local src)) 15) i) 17 := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | AddrOf mp pt =>
    dsimp only at hrl
    simp only [Bool.and_eq_true] at hrl
    obtain ⟨ptBase, hmp, htyBase⟩ :=
      borrows_placeLowers_fieldDerefLocal hi (by decide) (by decide) (by decide) hrl.1
    rw [hmp, borrows_tyLowers_pairU64 htyBase, borrows_refShrU64_polyIdx hrl.2]
  | _ => dsimp only at hrl; cases hrl

theorem borrows_rvalueInst_addrOf_derefField_shr_u64 {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src i : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.AddrOf (.Field (.Deref (.Load (.Local src)) 15) i) 17) mmR) :
    mmR = .AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (Int.ofNat i))
      (.Ref .Immutable u64Pointee) := by
  subst hmenv
  cases hvi with
  | addrOf _ _ mmP _ hp hres =>
    cases hp with
    | field _ _ mmBase hbase =>
      cases hbase with
      | deref _ _ _ _ hop htyBase =>
        cases hop with
        | load _ _ hloc =>
          rw [borrows_placeInst_local hloc]
          have hty_pair : (resolvePoly? X86_64 borrowsBundle emptyMonoEnvOps 15 true).map (·.ty) = .ok pairU64Ty :=
            borrows_resolvePolyTy_pairU64_po_empty true
          rw [hty_pair] at htyBase
          rw [borrows_resolvePolyTy_refShrU64] at hres
          cases htyBase; cases hres; rfl

theorem borrows_rvalueLowers_neU64Const0 {src : Nat} {mR : PolyValueExpr}
    (hrl : RvalueLowers borrowsCrate 8 borrowsBundle
      (.BinaryOp .Ne (.Move (llbcLocalU64 src))
        (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := llbcU64 }))
      llbcBool mR) :
    mR = .BinOp (.Rel .Ne) (.Load (.Local src)) (.Constant (.Int 0 u64IntTy) 5) := by
  dsimp only [RvalueLowers, checkRvalueLowers] at hrl
  cases mR with
  | BinOp pbo mop1 mop2 =>
    dsimp only [operandTy, llbcLocalU64, llbcU64, unwrapPatternTy] at hrl
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
    rcases hrl with ⟨hchk, hop1, hop2⟩
    have hpbo : pbo = .Rel .Ne := by
      cases pbo with
      | Rel a => cases a <;> first | rfl | cases hchk
      | _ => cases hchk
    subst hpbo
    rw [borrows_opLowers_moveLocal hop1, borrows_opLowers_constU64 hop2]
    rfl
  | _ => dsimp only at hrl; cases hrl

theorem borrows_valueInst_neU64Const0 {tbl : MonoTables} {monoEnv : MonoEnv}
    {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.BinOp (.Rel .Ne) (.Load (.Local src)) (.Constant (.Int 0 u64IntTy) 5)) mmR) :
    mmR = .BinOp (.Rel .Ne) (.Load (.Local ⟨mkName src⟩)) (.Constant (.Int 0) u64Ty) := by
  cases hvi with
  | binOp _ _ _ mm1 mm2 _ h1 h2 hlow =>
    rw [borrows_valueInst_loadLocal h1, borrows_valueInst_constU64 h2] at hlow
    cases hlow; rfl

theorem borrows_rvalueLowers_discrLocal {src : Nat} {mR : PolyValueExpr}
    (hrl : RvalueLowers borrowsCrate 8 borrowsBundle
      (.Discriminant (llbcLocalMaybeU64 src)) llbcIsize mR) :
    mR = .UnOp (.Cast (.IntToInt i64IntTy)) (.GetDiscriminant (.Local src) (some 13)) := by
  dsimp only [RvalueLowers, checkRvalueLowers, llbcIsize, unwrapPatternTy] at hrl
  cases mR with
  | UnOp uop inner =>
    cases uop with
    | Cast cop =>
      cases cop with
      | IntToInt mit =>
        cases inner with
        | GetDiscriminant mp ptOpt =>
          cases ptOpt with
          | none => dsimp only at hrl; simp at hrl
          | some ptId =>
            dsimp only at hrl
            simp only [Bool.and_eq_true, beq_iff_eq] at hrl
            rcases hrl with ⟨rfl, hpl, hty⟩
            rw [borrows_placeLowers_local hpl, borrows_tyLowers_maybeU64 hty]
            rfl
        | _ => dsimp only at hrl; simp at hrl
      | _ => dsimp only at hrl; cases hrl
    | _ => dsimp only at hrl; cases hrl
  | _ => dsimp only at hrl; cases hrl

theorem borrows_valueInst_discrLocal {tbl : MonoTables} {monoEnv : MonoEnv}
    (hmenv : monoEnv = emptyMonoEnvOps) {src : Nat} {mmR : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.UnOp (.Cast (.IntToInt i64IntTy)) (.GetDiscriminant (.Local src) (some 13))) mmR) :
    mmR = .UnOp (.Cast (.IntToInt i64IntTy)) (.GetDiscriminant (.Local ⟨mkName src⟩)) := by
  subst hmenv
  cases hvi with
  | unOp _ _ mmIn _ h1 hlow =>
    cases h1 with
    | getDiscriminant _ _ mmP hp _ =>
      rw [borrows_placeInst_local hp] at hlow
      cases hlow; rfl
    | getDiscriminantNonEnum _ _ mPt _ _ hres hmne =>
      exfalso; rw [borrows_resolvePolyTy_maybeU64_empty] at hres
      cases hres; exact hmne _ _ _ _ _ rfl

theorem borrows_opLowers_copyVar1Field0 {src : Nat} {mOp : PolyValueExpr}
    (hop : OperandLowers borrowsCrate 8 borrowsBundle
      (.Copy { kind := .Projection (llbcLocalMaybeU64 src) (.Field (some 1) 0), ty := llbcU64 }) mOp) :
    mOp = .Load (.Field (.Downcast (.Local src) 2 1) 0) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop
  unfold checkOperandLowersAux at hop
  dsimp only at hop
  cases mOp with
  | Load mp =>
    cases mp with
    | Field base fid =>
      cases base with
      | Downcast r adtId vid =>
        unfold checkPlaceLowersAux at hop
        have hpk : packedSubsliceInfoAny? borrowsCrate
            { kind := .Projection (llbcLocalMaybeU64 src) (.Field (some 1) 0), ty := llbcU64 } = none := rfl
        rw [hpk] at hop
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hop
        rcases hop with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hr⟩
        cases r with
        | Local rid =>
          unfold checkPlaceLowersAux at hr
          simp only [beq_iff_eq] at hr
          rw [hr]
        | _ => unfold checkPlaceLowersAux at hr; cases hr
      | _ => unfold checkPlaceLowersAux at hop; cases hop
    | _ => unfold checkPlaceLowersAux at hop; cases hop
  | _ => cases hop

theorem borrows_valueInst_loadVar1Field0 {tbl : MonoTables} {monoEnv : MonoEnv}
    {src : Nat} {mmOp : ValueExpr}
    (hvi : ValueInst X86_64 borrowsBundle borrowsMonoProg tbl monoEnv
      (.Load (.Field (.Downcast (.Local src) 2 1) 0)) mmOp) :
    mmOp = .Load (.Field (.Downcast (.Local ⟨mkName src⟩) 1) 0) := by
  cases hvi with
  | load _ mmP hp =>
    cases hp with
    | field _ _ mmB hb =>
      cases hb with
      | downcast _ _ _ mmR disc hr hdisc =>
        rw [borrows_placeInst_local hr]
        rw [borrows_variantDiscriminant_maybe_1] at hdisc
        cases hdisc; rfl

theorem borrows_tbl_fnOfKey_4 :
    borrowsTbl.fnOfKey { funId := 4, env := emptyMonoEnvOps } = some ⟨mkName 2⟩ := by cbv
theorem borrows_tbl_fnOfKey_5 :
    borrowsTbl.fnOfKey { funId := 5, env := emptyMonoEnvOps } = some ⟨mkName 5⟩ := by cbv
theorem borrows_tbl_fnOfKey_6 :
    borrowsTbl.fnOfKey { funId := 6, env := emptyMonoEnvOps } = some ⟨mkName 6⟩ := by cbv
theorem borrows_tbl_fnOfKey_7 :
    borrowsTbl.fnOfKey { funId := 7, env := emptyMonoEnvOps } = some ⟨mkName 4⟩ := by cbv
theorem borrows_tbl_fnOfKey_8 :
    borrowsTbl.fnOfKey { funId := 8, env := emptyMonoEnvOps } = some ⟨mkName 0⟩ := by cbv
theorem borrows_tbl_fnOfKey_9 :
    borrowsTbl.fnOfKey { funId := 9, env := emptyMonoEnvOps } = some ⟨mkName 8⟩ := by cbv

/-- Generic `LAstWP` step for `_dst := Ref(_src, bk)` (`Mut` or `TwoPhaseMut`) on local `u64`. -/
theorem borrows_step_borrow_mut_local_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) {reg : MiniRust.LLBC.Region} (bk : MiniRust.LLBC.BorrowKind)
    (hbk : bk = .Mut ∨ bk = .TwoPhaseMut)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefMutU64 dst reg) (.Ref (llbcLocalU64 src) bk) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (hba_s : 0 < ba_s) (hal_s : al8.isAligned ba_s = true)
    (hinb_s : SpecInt.inBounds (ba_s + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (v_s : MrValue) (Back : MrValue → IProp GF) :
    localPlace X86_64 fr dst id_dst ba_dst refMutU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refMutU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s u64Ty -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz8 -∗
    (∀ w, (live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) w u64Ty ∗
      live_place_inbounds X86_64 (stackPlace id_s ba_s) sz8) -∗ |={⊤}=> Back w) -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr (stackPlace id_s ba_s).ptr) refMutU64Ty -∗
      borrowsMutRefD pc.env u64Ty sz8 (stackPlace id_s ba_s) v_s Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefMutU64 dst reg) (.Ref (llbcLocalU64 src) bk) :: rest) post st) := by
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
  have hmR_eq : mR = .AddrOf (.Local src) 7 := borrows_rvalueLowers_refLocalU64 hbk hrl
  subst hmR_eq
  have hmmR_eq : mmR = .AddrOf (.Local ⟨mkName src⟩) (.Ref .Mutable u64Pointee) :=
    borrows_rvalueInst_addrOf_local_u64 hvi
  subst hmmR_eq
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refMutU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hback Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  have hba_nz : ba_s ≠ 0 := Int.ne_of_gt hba_s
  have hinb_addr : SpecInt.inBounds (stackPlace id_s ba_s).ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
    simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using
      borrows_inBounds_u64_add_le hba_s (a := 0) (b := 8) (by decide) (by decide) hinb_s
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s u64Ty ∗
        live_place_inbounds X86_64 (stackPlace id_s ba_s) sz8) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Local ⟨mkName src⟩) (.Ref .Mutable u64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr (stackPlace id_s ba_s).ptr ∧ tyr = refMutU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) v_s u64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) (.Ref .Mutable u64Pointee) u64Pointee rfl _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, #Hinb_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      u64Ty sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    icases live_place_pts_to_ptr_inbounds_acc pc.env (stackPlace id_s ba_s) (.own 1) v_s u64Ty sz8 al8
        borrows_u64_layout $$ [Hpt_s0] with ⟨%dq_al, Hraw, Hpi, Hclose⟩
    · iframe Hpt_s0 Hinb_s0
    iexists sz8, al8, dq_al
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
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hback Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refMutU64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv : (⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr (stackPlace id_s ba_s).ptr) refMutU64Ty) := by
    unfold val_valid refMutU64Ty ptr_valid
    dsimp only
    isplitr; · (ipureintro; exact hinb_addr)
    isplitr; · (ipureintro; trivial)
    rw [show ((PtrType.Ref .Mutable u64Pointee).safePointee) = some u64Pointee from rfl]
    dsimp only
    iexists sz8, al8; ipureintro
    refine ⟨rfl, rfl, by decide, ?_, ?_, rfl⟩
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hba_nz
    · simpa [stackPlace, ThinPointer.widen, Pointer.thin_pointer] using hal_s
  isplitr; · iapply Hvv
  have hretag : (Bool.and (rvalueNeedsRetag (.Ref (llbcLocalU64 src) bk))
      (!tyDefinitelyNoRetag borrowsCrate (llbcRefMutU64 dst reg).ty)) = false := by
    rcases hbk with rfl | rfl <;> rfl
  rw [hk, hretag]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d %st' %hst'
  iapply Hcont $$ Hpt_d [Hpt_s' Hback] %st' %hst'
  iapply (borrowsMutRefD_pack pc.env u64Ty sz8 (stackPlace id_s ba_s) v_s Back)
  iframe Hpt_s' Hinb_s Hback

/-- Generic `LAstWP` step for `_dst := Move(_src)` on live `&mut u64` locals, overwriting `_dst`'s old handle slot
    and preserving `borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back`. -/
theorem borrows_step_moveLocal_refMutU64_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) {regDst regSrc : MiniRust.LLBC.Region} (withRetag : Bool)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefMutU64 dst regDst) (.Use (.Move (llbcRefMutU64 src regSrc)) withRetag) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (pl_tgt : MrPlace) (v_old v_tgt : MrValue) (Back : MrValue → IProp GF)
    (hpl_meta : pl_tgt.ptr.metadata = none) :
    localPlace X86_64 fr dst id_dst ba_dst refMutU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refMutU64Ty sz_s al_s -∗
    live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) v_old refMutU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
    borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) refMutU64Ty -∗
      borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefMutU64 dst regDst) (.Use (.Move (llbcRefMutU64 src regSrc)) withRetag) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hpt_d Hpt_s Hmut Hcont
  rcases st.exists_frame with ⟨fr_ex, hst_ex, hfn_ex, _⟩
  have hfr_ex_eq : fr_ex = fr := by
    have hcur_ex : st.th.curFrame = .ret fr_ex := by rw [hst_ex, Thread.curFrame_append_singleton]
    rw [hcur] at hcur_ex; cases hcur_ex; rfl
  subst fr_ex
  iunfold localPlace at Hlp_d
  icases Hlp_d with ⟨⟨%hf_dst, %hloc_dst⟩, #Hinf_dst⟩
  ihave #Hlp_d_rec : localPlace X86_64 fr dst id_dst ba_dst refMutU64Ty sz_dst al_dst $$ []
  · unfold localPlace; isplitr
    · (ipureintro; exact ⟨hf_dst, hloc_dst⟩)
    · iexact Hinf_dst
  last_assign_live
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Local src) :=
    borrows_opLowers_moveLocal (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  rw [borrows_valueInst_loadLocal hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refMutU64Ty sz_dst al_dst hcur $$ Hlp_d_rec
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hpt_d Hpt_s Hmut Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty $$ Hpt_s with
    ⟨Hpt_s', #Hvv_s⟩
  have hcomp_sz : pc.env.computeSize u64Pointee.layout pl_tgt.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hpl_meta]; rfl
  have hd_chk : (borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back : IProp GF) ⊢
      WPi (embedLangStep ci.tid (pc.env.checkValueDerefLang (.Ptr pl_tgt.ptr) refMutU64Ty).run) @>
        langH X86_64 (threadWP pc.env TermPost) NoErrPost; ⊤
        {{ fun () => borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back }} :=
    borrows_checkValueDeref_mutRefHandle (threadWP pc.env TermPost) NoErrPost ci.tid
      pc.env pl_tgt v_tgt u64Ty (.Ref .Mutable u64Pointee) u64Pointee sz8 al8 Back
      rfl hcomp_sz borrows_u64_layout
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s refMutU64Ty sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
        borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.Load (.Local ⟨mkName src⟩))
        (fun vr tyr => iprop(⌜vr = .Ptr pl_tgt.ptr ∧ tyr = refMutU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty ∗
          borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back)) := by
    refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0, Hmut0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      refMutU64Ty sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hpt_s0 Hmut0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    iexists (.own 1), (.Ptr pl_tgt.ptr), (borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back)
    isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_refMutU64_wf _, hd_chk⟩)
    isplitl [Hpt_s0]; · iexact Hpt_s0
    isplitl [Hmut0]; · iexact Hmut0
    iintro ⟨Hpt_s1, Hmut1⟩
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hpt_s1 Hmut1
  ihave Hlv' := Hlv $$ [Hpt_s' Hmut]
  · iframe Hlp_s Hpt_s' Hmut
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hpt_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'', Hmut'⟩; subst hvr htyr
  ihave Hun_s := live_place_pts_to_uninit pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_tgt.ptr) refMutU64Ty $$ Hpt_s''
  iexists v_old
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refMutU64_wf _⟩)
  isplitl [Hpt_d]; · iexact Hpt_d
  isplitr; · iexact Hvv_s
  cases withRetag
  · have hretag : (Bool.and (rvalueNeedsRetag (.Use (.Move (llbcRefMutU64 src regSrc)) false))
        (!tyDefinitelyNoRetag borrowsCrate (llbcRefMutU64 dst regDst).ty)) = false := rfl
    rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hpt_d' %st' %hst'
    iapply Hcont $$ Hpt_d' Hun_s Hmut' %st' %hst'
  · have hretag : (Bool.and (rvalueNeedsRetag (.Use (.Move (llbcRefMutU64 src regSrc)) true))
        (!tyDefinitelyNoRetag borrowsCrate (llbcRefMutU64 dst regDst).ty)) = true := rfl
    rw [hk, hretag]; simp only [↓reduceIte]
    iexists (borrowsMutRefD pc.env u64Ty sz8 pl_tgt v_tgt Back)
    isplitr; · (ipureintro; exact hd_chk)
    isplitl [Hmut']; · iexact Hmut'
    iintro Hpt_d' Hmut''
    isplit
    · iintro %thV %mmDV %⟨hstV, hpiV⟩
      rcases borrows_sameRuntime_frame hstV hst_ex with ⟨frV, hstV_eq, hfnV, hlocV⟩
      have hcurV : thV.curFrame = .ret frV := by rw [hstV_eq, Thread.curFrame_append_singleton]
      rw [hbundle, hprog] at hpiV
      cases hpiV
      ihave #Hlp_dV : localPlace X86_64 frV dst id_dst ba_dst refMutU64Ty sz_dst al_dst $$ []
      · unfold localPlace; isplitr
        · (ipureintro; exact ⟨by rw [hfnV]; exact hf_dst, by rw [hlocV]; exact hloc_dst⟩)
        · iexact Hinf_dst
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid thV frV dst id_dst ba_dst
        refMutU64Ty sz_dst al_dst hcurV $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Hpt_d' Hmut'' Hun_s Hcont] Hpl_dV
      iintro %pV %tV ⟨%hpV, %htV⟩; subst hpV htV
      isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      isplitl [Hpt_d']; · iexact Hpt_d'
      isplitl [Hmut'']; · iexact Hmut''
      iintro Hpt_d'' Hmut''' %st' %hst'
      iapply Hcont $$ Hpt_d'' Hun_s Hmut''' %st' %hst'
    · iintro %lid %lty %⟨hmlid, hget_l, hnosafe⟩
      exfalso; injection hmlid with hlid; subst hlid
      rw [← hfn_ex, hf_dst] at hget_l
      injection hget_l with hty_eq
      rw [← hty_eq, borrows_refMutU64_noSafePtrs] at hnosafe; cases hnosafe

/-- Generic `LAstWP` step for `_dst := BinOp(.Ne, Move(_src), Const(0 : u64))`. -/
theorem borrows_step_ne_u64_zero {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalBool dst) (.BinaryOp .Ne (.Move (llbcLocalU64 src))
        (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := llbcU64 })) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (x : UInt64) :
    localPlace X86_64 fr dst id_dst ba_dst .Bool sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) .Bool -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Bool (decide (x ≠ 0))) .Bool -∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id_s ba_s) (.own 1) u64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalBool dst) (.BinaryOp .Ne (.Move (llbcLocalU64 src))
          (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := llbcU64 })) :: rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  rw [borrows_rvalueLowers_neU64Const0 hrl] at hvi
  rw [borrows_valueInst_neU64Const0 hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    .Bool sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s u64Ty sz_s al_s ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.BinOp (.Rel .Ne) (.Load (.Local ⟨mkName src⟩)) (.Constant (.Int 0) u64Ty))
        (fun vr tyr => iprop(⌜vr = .Bool (decide (x ≠ 0)) ∧ tyr = .Bool⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty)) := by
    refine lval_binOp_rel_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid (F₂ := F)
      st.th .Ne (.Load (.Local ⟨mkName src⟩)) (.Constant (.Int 0) u64Ty) _ _ ?_
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Local ⟨mkName src⟩) _ _ ?_
    iintro ⟨#Hlp_s0, Hpt_s0⟩
    ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
      u64Ty sz_s al_s hcur $$ Hlp_s0
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s0] Hpl_s
    iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
    iexists (.own 1), (.Int (Int.ofNat x.toNat))
    isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hpt_s0]; · iexact Hpt_s0
    iintro Hpt_s1
    ihave Hconst := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      (E := ⊤) (F := F) st.th 0 u64Ty $$ []
    · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_s1] Hconst
    iintro %mv %mty ⟨%hmv, %hmty⟩; subst hmv hmty
    iexists u64IntTy, (Int.ofNat x.toNat), 0
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
    have hrel_eq : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Ne (compare (Int.ofNat x.toNat) 0) =
        (.Bool (decide (x ≠ 0)), .Bool) := by
      unfold GlobalEnv.evalRelOp
      by_cases hx : x = 0
      · subst hx; simp
      · have hxn : x.toNat ≠ 0 := by
          rcases x with ⟨⟨⟨n, hn⟩⟩⟩
          intro hn0
          change n = 0 at hn0
          subst hn0; exact hx rfl
        have hcmp : compare (Int.ofNat x.toNat) (0 : Int) = .gt := by
          change compareOfLessAndEq ((x.toNat : Nat) : Int) (0 : Int) = .gt
          unfold compareOfLessAndEq
          have h1 : ¬((x.toNat : Int) < (0 : Int)) := by omega
          have h2 : (x.toNat : Int) ≠ (0 : Int) := by omega
          simp only [h1, h2, ↓reduceIte]
        rw [hcmp]; simp [hx]
    rw [hrel_eq]
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iexact Hpt_s1
  ihave Hlv' := Hlv $$ [Hpt_s]
  · iframe Hlp_s Hpt_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'⟩; subst hvr htyr
  ihave Hun_s := live_place_pts_to_uninit pc.env (stackPlace id_s ba_s) (.own 1) (.Int (Int.ofNat x.toNat)) u64Ty $$ Hpt_s'
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_bool_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  isplitr; · (unfold val_valid; ipureintro; trivial)
  have hretag : (Bool.and (rvalueNeedsRetag (.BinaryOp .Ne (.Move (llbcLocalU64 src))
      (.Const { kind := .Integer { ty := .Unsigned .U64, value := 0 }, ty := llbcU64 })))
      (!tyDefinitelyNoRetag borrowsCrate (llbcLocalBool dst).ty)) = false := rfl
  rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d %st' %hst'
  iapply Hcont $$ Hpt_d Hun_s %st' %hst'

/-- Generic `LAstWP` step for `_dst := Ref((*_src).f_idx, .Shared)` on `&Pair<u64>` (`idx ∈ {0, 1}`),
    preserving `live_place_pts ... pl_p dq_p (.Tuple [.Int vf, .Int vs]) pairU64Ty`. -/
theorem borrows_step_borrow_shr_pair_field_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (hmenv_eq : ctx.κ.monoEnv = emptyMonoEnvOps)
    (dst src idx : Nat) {regDst regSrc : MiniRust.LLBC.Region} (hidx : idx = 0 ∨ idx = 1)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcRefShrU64 dst regDst) (.Ref (llbcFieldDerefShrPair src idx regSrc) .Shared) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (dq_p : DFrac) (pl_p : MrPlace) (vf vs : UInt64)
    (hpl_meta : pl_p.ptr.metadata = none)
    (hpl_pos : 0 < pl_p.ptr.thin_pointer.addr)
    (hpl_al : al8.isAligned pl_p.ptr.thin_pointer.addr = true)
    (hpl_inb : SpecInt.inBounds (pl_p.ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    let foff : Offset := if idx = 0 then sz0 else sz8
    let pl_f := placeOffset pl_p foff
    localPlace X86_64 fr dst id_dst ba_dst refShrU64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) refShrU64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
    live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
    live_place_inbounds X86_64 pl_p sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty -∗
      live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcRefShrU64 dst regDst) (.Ref (llbcFieldDerefShrPair src idx regSrc) .Shared) :: rest) post st) := by
  intro foff pl_f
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
  rw [borrows_rvalueLowers_refFieldShrPair hidx hrl] at hvi
  rw [borrows_rvalueInst_addrOf_derefField_shr_u64 hmenv_eq hvi]
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
    refShrU64Ty sz_dst al_dst hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hpt_s Hpt_p Hcont] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty $$ Hpt_s with
    ⟨Hpt_s', #Hvv_s⟩
  have Hpv_p_raw : val_valid X86_64 pc.env (.Ptr pl_p.ptr) refShrPairU64Ty ⊢@{IProp GF}
      ptr_valid X86_64 pc.env pl_p.ptr (.Ref .Immutable pairU64Pointee) := by
    unfold val_valid refShrPairU64Ty; iintro H; iexact H
  ihave #Hpv_p := Hpv_p_raw $$ Hvv_s
  have hst_ne : st.th.stack ≠ [] := by rw [hst_ex]; simp
  have hcomp_sz_p : pc.env.computeSize pairU64Pointee.layout pl_p.ptr.metadata = .ret sz16 := by
    unfold GlobalEnv.computeSize pairU64Pointee; rw [hpl_meta]; rfl
  have hcomp_al_p : pc.env.computeAlign pairU64Pointee.layout pl_p.ptr.metadata = .ret al8 := by
    unfold GlobalEnv.computeAlign pairU64Pointee; rw [hpl_meta]; rfl
  have hlay_p_r : pairU64Ty.layout X86_64 = .ret (.Sized sz16 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 pairU64Ty (.Sized sz16 al8) borrows_pairU64_layout
  have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) :=
    Ty.layout_eq_ret_of_layout? X86_64 u64Ty (.Sized sz8 al8) borrows_u64_layout
  have hfoff_fit : foff.raw + sz8.raw ≤ sz16.raw := by
    rcases hidx with rfl | rfl <;> change _ ≤ 16 <;> decide
  have hinb_f_addr : SpecInt.inBounds pl_f.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true := by
    dsimp only [pl_f, foff, placeOffset, ThinPointer.widen, Pointer.thin_pointer]
    rcases hidx with rfl | rfl
    · exact borrows_inBounds_u64_add_le hpl_pos (by decide) (by decide) hpl_inb
    · exact borrows_inBounds_u64_add_le hpl_pos (by decide) (by decide) hpl_inb
  have hnz_f : pl_f.ptr.thin_pointer.addr ≠ 0 := by
    have hpos' : (0 : Int) < pl_p.ptr.thin_pointer.addr := hpl_pos
    rcases hidx with rfl | rfl
    · change (pl_p.ptr.thin_pointer.addr : Int) + 0 ≠ 0
      simpa using Int.ne_of_gt hpos'
    · change (pl_p.ptr.thin_pointer.addr : Int) + 8 ≠ 0
      exact Int.ne_of_gt (Int.add_pos hpos' (by decide))
  have hal_f : al8.isAligned pl_f.ptr.thin_pointer.addr = true := by
    dsimp only [pl_f, foff, placeOffset, ThinPointer.widen, Pointer.thin_pointer]
    rcases hidx with rfl | rfl
    · simpa [sz0, Size.bytes] using hpl_al
    · exact borrows_al8_add8_ops hpl_al
  have hmeta_f : pl_f.ptr.metadata = none := by
    dsimp only [pl_f, placeOffset, ThinPointer.widen, Pointer.metadata]
  have hcomp_sz_f : pc.env.computeSize u64Pointee.layout pl_f.ptr.metadata = .ret sz8 := by
    unfold GlobalEnv.computeSize u64Pointee; rw [hmeta_f]; rfl
  have hcomp_al_f : pc.env.computeAlign u64Pointee.layout pl_f.ptr.metadata = .ret al8 := by
    unfold GlobalEnv.computeAlign u64Pointee; rw [hmeta_f]; rfl
  have Hlv : iprop(localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s ∗
        ptr_valid X86_64 pc.env pl_p.ptr (.Ref .Immutable pairU64Pointee) ∗
        live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
        live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗
        live_place_inbounds X86_64 pl_p sz16) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
        (.AddrOf (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (Int.ofNat idx))
          (.Ref .Immutable u64Pointee))
        (fun vr tyr => iprop(⌜vr = .Ptr pl_f.ptr ∧ tyr = refShrU64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty)) := by
    refine lval_addrOf_safe ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Field (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (Int.ofNat idx))
      (.Ref .Immutable u64Pointee) u64Pointee rfl _ _ ?_
    refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Deref (.Load (.Local ⟨mkName src⟩)) pairU64Ty) (Int.ofNat idx) _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName src⟩)) pairU64Ty _ _ ?_
    iintro ⟨#Hlp_s0, #Hpv_p0, Hs, Ht, #Hit⟩
    icases live_place_pts_extract_layout pc.env pl_p dq_p _ pairU64Ty $$ Ht with
      ⟨%sz_p, %al_p, ⟨%hlay_p, _, %hal_p_ok, %hpl_al_eq⟩, Ht'⟩
    have hszal : sz_p = sz16 ∧ al_p = al8 := by
      rw [borrows_pairU64_layout] at hlay_p; cases hlay_p; exact ⟨rfl, rfl⟩
    rcases hszal with ⟨rfl, rfl⟩
    have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s refShrPairU64Ty sz_s al_s ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
          live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗
          live_place_inbounds X86_64 pl_p sz16) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
          (.Load (.Local ⟨mkName src⟩))
          (fun vl tyl => iprop(⌜vl = .Ptr pl_p.ptr ∧ tyl = refShrPairU64Ty⌝ ∗
            live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_p.ptr) refShrPairU64Ty ∗
            live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty)) := by
      refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st.th (.Local ⟨mkName src⟩) _ _ ?_
      iintro ⟨#Hlp_s1, Hs1, Ht1, #Hit1⟩
      ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
        refShrPairU64Ty sz_s al_s hcur $$ Hlp_s1
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hs1 Ht1] Hpl_s
      iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
      iexists (.own 1), (.Ptr pl_p.ptr), iprop(live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗ live_place_inbounds X86_64 pl_p sz16)
      isplitr
      · ipureintro; refine ⟨by rw [hprog]; exact borrows_refShrPairU64_wf _, ?_⟩
        iintro ⟨HtD, #HitD⟩
        ihave Hw := iwp_checkValueDerefLang_ptr_live (Ms := ⊤) (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
          pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty
          (.Ref .Immutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz_p borrows_pairU64_layout $$ [HtD]
        · iframe HtD HitD
        dsimp only [refShrPairU64Ty]
        iapply wpi_wand $$ Hw
        iintro %_ HtD'; iframe HtD' HitD
      isplitl [Hs1]; · iexact Hs1
      isplitl [Ht1]; · iframe Ht1 Hit1
      iintro ⟨Hs2, Ht2, _⟩; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      iframe Hs2 Ht2
    ihave Hlv_s' := Hlv_s $$ [Hs Ht']
    · iframe Hlp_s0 Hs Ht' Hit
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s'
    iintro %vl %tyl ⟨⟨%hvl, %htyl⟩, Hs', Ht''⟩; subst hvl htyl
    iexists (.Ref .Immutable pairU64Pointee), pairU64Pointee, pl_p, dq_p,
      (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]), pairU64Ty, sz16, al8, (.Sized sz16 al8), al8
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al_p, hcomp_sz_p, borrows_pairU64_layout, hlay_p_r, hcomp_al_p, hal_p_ok⟩)
    isplitl [Ht'']; · iexact Ht''
    isplitr; · iexact Hit
    iintro Ht_back
    have hfoff_fit0 : sz0.raw + foff.raw ≤ sz16.raw := by
      rcases hidx with rfl | rfl <;> (dsimp only [foff, sz0, sz8, sz16]; decide)
    have hfoff_le16 : foff ≤ sz16 := by
      rcases hidx with rfl | rfl <;> (dsimp only [foff, sz0, sz8, sz16]; decide)
    have hfoff_inb_s : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize X86_64) = true := by
      rcases hidx with rfl | rfl <;> (dsimp only [foff, sz0, sz8]; decide)
    icases live_place_pts_to_ptr_inbounds_offset_acc pc.env pl_p dq_p
        (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty sz16 al8 sz0 foff
        borrows_pairU64_layout hfoff_fit0 $$ [Ht_back] with
      ⟨%dq_al_0, Hraw0, Hpi0, Hclose0⟩
    · iframe Ht_back Hit
    have hidx_m : SpecList.indexAtM [(sz0, u64Ty), (sz8, u64Ty)] (Int.ofNat idx) = .ret (foff, u64Ty) := by
      rcases hidx with rfl | rfl <;> rfl
    iexists [(sz0, u64Ty), (sz8, u64Ty)], ⟨sz16, al8, none⟩, none, foff, u64Ty,
      (.Sized sz16 al8), sz16, sz8, al8, dq_al_0
    have hpo0 : (placeOffset pl_p sz0).ptr.thin_pointer = pl_p.ptr.thin_pointer := by
      rcases pl_p with ⟨⟨⟨pa, pprov⟩, pmeta⟩, pal⟩
      simp [placeOffset, sz0, Size.bytes, ThinPointer.widen]
    isplitr
    · ipureintro
      refine ⟨rfl, by rcases hidx with rfl | rfl <;> decide, by rcases hidx with rfl | rfl <;> decide,
        hidx_m, hlay_p_r, hcomp_sz_p, hfoff_le16, hlay_u64_r, hfoff_inb_s, hinb_f_addr⟩
    isplitl [Hpi0]
    · irevert Hpi0; rw [hpo0]; iintro Hpi0; iexact Hpi0
    iintro Hpi0'
    ihave Hpt_mid := Hclose0 $$ Hraw0 [Hpi0']
    · irevert Hpi0'; rw [hpo0]; iintro Hpi0'; iexact Hpi0'
    icases live_place_pts_to_ptr_inbounds_offset_acc pc.env pl_p dq_p
        (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty sz16 al8 foff sz8
        borrows_pairU64_layout hfoff_fit $$ [Hpt_mid] with ⟨%dq_al, Hraw, Hpi, Hclose⟩
    · iframe Hpt_mid Hit
    iexists sz8, al8, dq_al
    isplitr
    · ipureintro; exact ⟨hst_ne, hinb_f_addr, by rw [hmeta_f]; trivial, hcomp_sz_f, hcomp_al_f, by decide, hnz_f, hal_f, rfl⟩
    isplitl [Hpi]; · iexact Hpi
    iintro Hpi''
    isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
    iframe Hs'
    iapply Hclose $$ Hraw Hpi''
  ihave Hlv' := Hlv $$ [Hpt_s' Hpt_p]
  · iframe Hlp_s Hpv_p Hpt_s' Hpt_p Hinb_p
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
    [Hun_d Hcont] Hlv'
  iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'', Hpt_p'⟩; subst hvr htyr
  isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_refShrU64_wf _⟩)
  isplitl [Hun_d]; · iexact Hun_d
  have Hvv_f : (⊢@{IProp GF} val_valid X86_64 pc.env (.Ptr pl_f.ptr) refShrU64Ty) := by
    unfold val_valid refShrU64Ty ptr_valid
    dsimp only
    isplitr; · (ipureintro; exact hinb_f_addr)
    isplitr; · (ipureintro; rw [hmeta_f]; trivial)
    rw [show ((PtrType.Ref .Immutable u64Pointee).safePointee) = some u64Pointee from rfl]
    dsimp only
    iexists sz8, al8; ipureintro
    exact ⟨hcomp_sz_f, hcomp_al_f, by decide, hnz_f, hal_f, rfl⟩
  isplitr; · iapply Hvv_f
  have hretag : (Bool.and (rvalueNeedsRetag (.Ref { kind := .Projection { kind := .Projection (llbcRefShrPairU64 src regSrc) .Deref, ty := llbcPairU64 } (.Field none idx), ty := llbcU64 } .Shared))
      (!tyDefinitelyNoRetag borrowsCrate (llbcRefShrU64 dst regDst).ty)) = false := rfl
  rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpt_d %st' %hst'
  iapply Hcont $$ Hpt_d Hpt_s'' Hpt_p' %st' %hst'

/-- Generic `LAstWP` step for `_dst := Copy((*_src))` where `_src : &u64` points to field `idx ∈ {0, 1}`
    of a live `Pair<u64>` place `pl_p` with fractional permission `dq_p`. -/
theorem borrows_step_copyDeref_shr_pair_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src idx : Nat) {reg : MiniRust.LLBC.Region} (hidx : idx = 0 ∨ idx = 1)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst) (.Use (.Copy { kind := .Projection (llbcRefShrU64 src reg) .Deref, ty := llbcU64 }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst : AllocId) (ba_dst : Address) (sz_dst : Specr.Size) (al_dst : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (dq_p : DFrac) (pl_p : MrPlace) (vf vs : UInt64)
    (hpl_al : al8.isAligned pl_p.ptr.thin_pointer.addr = true) :
    let foff : Offset := if idx = 0 then sz0 else sz8
    let pl_f := placeOffset pl_p foff
    let val_f := if idx = 0 then vf else vs
    localPlace X86_64 fr dst id_dst ba_dst u64Ty sz_dst al_dst -∗
    localPlace X86_64 fr src id_s ba_s refShrU64Ty sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty -∗
    live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
    live_place_inbounds X86_64 pl_p sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat val_f.toNat)) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty -∗
      live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst) (.Use (.Copy { kind := .Projection (llbcRefShrU64 src reg) .Deref, ty := llbcU64 }) true) :: rest) post st) := by
  intro foff pl_f val_f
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
  obtain ⟨pt_u, hmR_eq, hty_u⟩ := borrows_opLowers_copyDerefLocal (borrows_rvalueLowers_use hrl)
  rw [borrows_tyLowers_u64 hty_u] at hmR_eq
  subst hmR_eq
  cases hvi with
  | load _ mmP hp =>
    cases hp with
    | deref _ _ _ _ hop hres =>
      cases hop with
      | load _ _ hloc =>
        rw [borrows_placeInst_local hloc]
        rw [borrows_resolvePolyTy_u64] at hres; cases hres
        ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst
          u64Ty sz_dst al_dst hcur $$ Hlp_d
        iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
          [Hun_d Hpt_s Hpt_p Hcont] Hpl_d
        iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
        icases borrows_live_place_pts_extract_val_valid pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty $$ Hpt_s with
          ⟨Hpt_s', #Hvv_s⟩
        have Hpv_f_raw : val_valid X86_64 pc.env (.Ptr pl_f.ptr) refShrU64Ty ⊢@{IProp GF}
            ptr_valid X86_64 pc.env pl_f.ptr (.Ref .Immutable u64Pointee) := by
          unfold val_valid refShrU64Ty; iintro H; iexact H
        ihave #Hpv_f := Hpv_f_raw $$ Hvv_s
        have hmeta_f : pl_f.ptr.metadata = none := rfl
        have hcomp_sz_f : pc.env.computeSize u64Pointee.layout pl_f.ptr.metadata = .ret sz8 := by
          unfold GlobalEnv.computeSize u64Pointee; rw [hmeta_f]; rfl
        have hcomp_al_f : pc.env.computeAlign u64Pointee.layout pl_f.ptr.metadata = .ret al8 := by
          unfold GlobalEnv.computeAlign u64Pointee; rw [hmeta_f]; rfl
        have hlay_u64_r : u64Ty.layout X86_64 = .ret (.Sized sz8 al8) :=
          Ty.layout_eq_ret_of_layout? X86_64 u64Ty (.Sized sz8 al8) borrows_u64_layout
        have hwf_p : pairU64Ty.Wf X86_64 pc.env.prog := by rw [hprog]; exact borrows_pairU64_wf _
        have hal_fields : ∀ f ∈ ([(sz0, u64Ty), (sz8, u64Ty)] : List (Offset × MiniRust.Ty)),
            ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
              fal.isAligned (pl_p.ptr.thin_pointer.addr + f.1.bytes) = true := by
          intro f hf fsz fal hflay
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
          rcases hf with rfl | rfl <;> (rw [borrows_u64_layout] at hflay; cases hflay)
          · simpa [sz0, Size.bytes] using hpl_al
          · exact borrows_al8_add8_ops hpl_al
        have hfld_mem : ([(sz0, u64Ty), (sz8, u64Ty)] : List (Offset × MiniRust.Ty))[idx]? = some (foff, u64Ty) := by
          rcases hidx with rfl | rfl <;> rfl
        have hacc := live_place_pts_tuple_field_acc_read (GF := GF) pc.env pl_p dq_p
          [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)] [(sz0, u64Ty), (sz8, u64Ty)]
          ⟨sz16, al8, none⟩ idx foff u64Ty hwf_p hal_fields hfld_mem
        change live_place_pts X86_64 pc.env pl_p dq_p
          (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ⊢ _ at hacc
        icases hacc $$ Hpt_p with ⟨%v_ext, %hv_ext, Hfld, Hclose_p⟩
        have hv_eq : v_ext = .Int (Int.ofNat val_f.toNat) := by
          rcases hidx with rfl | rfl <;> cases hv_ext <;> rfl
        subst hv_eq
        ihave #Hinb_f : live_place_inbounds X86_64 pl_f sz8 $$ []
        · iapply (live_place_inbounds_offset pl_p sz16 foff sz8 (by rcases hidx with rfl | rfl <;> change _ ≤ 16 <;> decide))
          iexact Hinb_p
        have Hlv : iprop(localPlace X86_64 fr src id_s ba_s refShrU64Ty sz_s al_s ∗
              ptr_valid X86_64 pc.env pl_f.ptr (.Ref .Immutable u64Pointee) ∗
              live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty ∗
              live_place_pts X86_64 pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty ∗
              live_place_inbounds X86_64 pl_f sz8) ⊢@{IProp GF}
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
              (.Load (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty))
              (fun vr tyr => iprop(⌜vr = .Int (Int.ofNat val_f.toNat) ∧ tyr = u64Ty⌝ ∗
                live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty ∗
                live_place_pts X86_64 pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty)) := by
          refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
            st.th (.Deref (.Load (.Local ⟨mkName src⟩)) u64Ty) _ _ ?_
          refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
            st.th (.Load (.Local ⟨mkName src⟩)) u64Ty _ _ ?_
          iintro ⟨#Hlp_s0, #Hpv_f0, Hs0, Hf0, #Hif0⟩
          icases live_place_pts_extract_layout pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty $$ Hf0 with
            ⟨%sz_f0, %al_f0, ⟨%hlay_f0, _, %hal_f0_ok, _⟩, Hf0'⟩
          have hszal0 : sz_f0 = sz8 ∧ al_f0 = al8 := by
            rw [borrows_u64_layout] at hlay_f0; cases hlay_f0; exact ⟨rfl, rfl⟩
          rcases hszal0 with ⟨rfl, rfl⟩
          have Hlv_s : iprop(localPlace X86_64 fr src id_s ba_s refShrU64Ty sz_s al_s ∗
                live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty ∗
                live_place_pts X86_64 pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty ∗
                live_place_inbounds X86_64 pl_f sz8) ⊢@{IProp GF}
              LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F st.th
                (.Load (.Local ⟨mkName src⟩))
                (fun vl tyl => iprop(⌜vl = .Ptr pl_f.ptr ∧ tyl = refShrU64Ty⌝ ∗
                  live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1) (.Ptr pl_f.ptr) refShrU64Ty ∗
                  live_place_pts X86_64 pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty)) := by
            refine lval_load_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
              st.th (.Local ⟨mkName src⟩) _ _ ?_
            iintro ⟨#Hlp_s1, Hs1, Hf1, #Hif1⟩
            ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr src id_s ba_s
              refShrU64Ty sz_s al_s hcur $$ Hlp_s1
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hs1 Hf1] Hpl_s
            iintro %ps %tys ⟨%hps, %htys⟩; subst hps htys
            iexists (.own 1), (.Ptr pl_f.ptr), iprop(live_place_pts X86_64 pc.env pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty ∗ live_place_inbounds X86_64 pl_f sz8)
            isplitr
            · ipureintro; refine ⟨by rw [hprog]; exact borrows_refShrU64_wf _, ?_⟩
              iintro ⟨HfD, #HifD⟩
              ihave Hw := iwp_checkValueDerefLang_ptr_live (Ms := ⊤) (threadWP pc.env TermPost) NoErrPost ci.tid pc.env
                pl_f dq_p (.Int (Int.ofNat val_f.toNat)) u64Ty (.Ref .Immutable u64Pointee) u64Pointee
                sz8 al8 rfl hcomp_sz_f borrows_u64_layout $$ [HfD]
              · iframe HfD HifD
              dsimp only [refShrU64Ty]
              iapply wpi_wand $$ Hw
              iintro %_ HfD'; iframe HfD' HifD
            isplitl [Hs1]; · iexact Hs1
            isplitl [Hf1]; · iframe Hf1 Hif1
            iintro ⟨Hs2, Hf2, _⟩; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
            iframe Hs2 Hf2
          ihave Hlv_s' := Hlv_s $$ [Hs0 Hf0']
          · iframe Hlp_s0 Hs0 Hf0' Hif0
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s'
          iintro %vl %tyl ⟨⟨%hvl, %htyl⟩, Hs', Hf''⟩; subst hvl htyl
          iexists (.Ref .Immutable u64Pointee), u64Pointee, pl_f, dq_p,
            (.Int (Int.ofNat val_f.toNat)), u64Ty, sz8, al8, (.Sized sz8 al8), al8
          isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, hcomp_al_f, hcomp_sz_f, borrows_u64_layout, hlay_u64_r, hcomp_al_f, hal_f0_ok⟩)
          isplitl [Hf'']; · iexact Hf''
          isplitr; · iexact Hif0
          iintro Hf_back
          iexists dq_p, (.Int (Int.ofNat val_f.toNat))
          isplitr; · (ipureintro; exact ⟨by rw [hprog]; exact borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
          isplitl [Hf_back]; · iexact Hf_back
          iintro Hf_back'
          isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
          iframe Hs' Hf_back'
        ihave Hlv' := Hlv $$ [Hpt_s' Hfld]
        · iframe Hlp_s Hpv_f Hpt_s' Hfld Hinb_f
        iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
          [Hun_d Hclose_p Hcont] Hlv'
        iintro %vr %tyr ⟨⟨%hvr, %htyr⟩, Hpt_s'', Hfld'⟩; subst hvr htyr
        ihave Hpt_p' := Hclose_p $$ Hfld'
        isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
        isplitl [Hun_d]; · iexact Hun_d
        have Hvv_u64 : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int (Int.ofNat val_f.toNat)) u64Ty) := by
          unfold val_valid u64Ty
          dsimp only
          ipureintro
          exact borrows_u64_canRepresent _ val_f.toBitVec.isLt
        isplitr; · iapply Hvv_u64
        have hretag : (Bool.and (rvalueNeedsRetag (.Use (.Copy { kind := .Projection (llbcRefShrU64 src reg) .Deref, ty := llbcU64 }) true))
            (!tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty)) = false := rfl
        rw [hk, hretag]; simp only [Bool.false_eq_true, ↓reduceIte]
        iintro Hpt_d %st' %hst'
        iapply Hcont $$ Hpt_d Hpt_s'' [Hpt_p'] %st' %hst'
        irevert Hpt_p'; dsimp only [sz0, sz8]
        rw [show (Ty.Tuple [({ raw := 0 }, u64Ty), ({ raw := 8 }, u64Ty)]
            { «end» := sz16, align := al8, packed_align := none } none) = pairU64Ty from rfl]
        iintro Hpt_p'; iexact Hpt_p'

private theorem borrows_lval_load_field0_tupleU64Bool {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hprog : pc.env.prog = borrowsMonoProg)
    (src : Nat) (th : Thread (BasicMem X86_64)) (fr : StackFrame (BasicMem X86_64)) (hcur : th.curFrame = .ret fr)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (v_new : Int) (b_f : Bool)
    (hba_s : 0 < ba_s) (hal8_s : al8.isAligned ba_s = true)
    (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    (localPlace X86_64 fr src id_s ba_s tupleU64BoolTy sz_s al_s ∗
      live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 ∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
        (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid ⊤ F F th
        (.Load (.Field (.Local ⟨mkName src⟩) 0))
        (fun vs tys => iprop(⌜vs = .Int v_new ∧ tys = u64Ty⌝ ∗
          live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
            (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy)) := by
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
  refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    th (.Field (.Local ⟨mkName src⟩) 0) _ _ ?_
  refine lplace_field_sized ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    th (.Local ⟨mkName src⟩) 0 _ _ ?_
  iintro ⟨#Hlp_s', #Hinb_s', Hpt⟩
  ihave Hpl_s := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid th fr src id_s ba_s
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
  icases hacc_f $$ Hpt_back with ⟨%vf, %hvf, Hfld, Hclose_f⟩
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

/-- Generic `LAstWP` step for `_dst := Move(_src.f0)` (`u64`) on an uninitialized local `_dst` when `_src : (u64, bool)`. -/
theorem borrows_step_localStore_field0_u64 {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) (tupTy : MiniRust.LLBC.Ty) (withRetag : Bool)
    (hnn : isNonNullTy borrowsCrate tupTy = false)
    (hnb : isLoweredBoxTy borrowsCrate tupTy = false)
    (hnd : isDynMetadataTy borrowsCrate tupTy = false)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst)
        (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) ::
        rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_d : AllocId) (ba_d : Address) (sz_d : Specr.Size) (al_d : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (v_new : Int) (b_f : Bool) (hval : u64IntTy.canRepresent v_new = true)
    (hba_s : 0 < ba_s) (hal8_s : al8.isAligned ba_s = true)
    (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_d ba_d u64Ty sz_d al_d -∗
    localPlace X86_64 fr src id_s ba_s tupleU64BoolTy sz_s al_s -∗
    live_place_pts_uninit X86_64 pc.env (stackPlace id_d ba_d) (.own 1) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
      (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int v_new) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
        (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst)
          (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) ::
          rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hun_d Hpt_s #Hinb_s Hcont
  last_assign_uninit
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Field (.Local src) 0) :=
    borrows_opLowers_moveFieldLocal (Or.inl rfl) hnn hnb hnd (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  cases hvi with
  | load _ mmP hplP =>
    rw [borrows_placeInst_fieldLocal hplP]
    ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d
      u64Ty sz_d al_d hcur $$ Hlp_d
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hun_d Hpt_s Hcont] Hpl_d
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    ihave Hlv_s := borrows_lval_load_field0_tupleU64Bool (ctx := ctx) (ci := ci) (F := F) hprog
      src st.th fr hcur id_s ba_s sz_s al_s v_new b_f hba_s hal8_s hinb16_s $$ [Hpt_s]
    · iframe Hlp_s Hinb_s Hpt_s
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hcont] Hlv_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hpt_s'⟩; subst hvs htys
    isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
    isplitl [Hun_d]; · iexact Hun_d
    have Hvv_u : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int v_new) u64Ty) := by
      unfold val_valid u64Ty; dsimp only; ipureintro; exact hval
    isplitr; · iapply Hvv_u
    rw [hk, show rvalueNeedsRetag (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) = withRetag from rfl,
      show tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty = true from rfl]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro Hpt_d %st' %hst'
    iapply Hcont $$ Hpt_d Hpt_s' %st' %hst'

/-- Generic `LAstWP` step for `_dst := Move(_src.f0)` (`u64`) on a live local `_dst` when `_src : (u64, bool)`. -/
theorem borrows_step_localStore_field0_u64_live {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    {pc : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc}
    {ctx : AstFunCtx X86_64 GF pc sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8)
    (dst src : Nat) (tupTy : MiniRust.LLBC.Ty) (withRetag : Bool)
    (hnn : isNonNullTy borrowsCrate tupTy = false)
    (hnb : isLoweredBoxTy borrowsCrate tupTy = false)
    (hnd : isDynMetadataTy borrowsCrate tupTy = false)
    {st : AstState X86_64 ctx ci
      (.Assign (llbcLocalU64 dst)
        (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) ::
        rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_d : AllocId) (ba_d : Address) (sz_d : Specr.Size) (al_d : Specr.Align)
    (id_s : AllocId) (ba_s : Address) (sz_s : Specr.Size) (al_s : Specr.Align)
    (v_old v_new : Int) (b_f : Bool) (hval : u64IntTy.canRepresent v_new = true)
    (hba_s : 0 < ba_s) (hal8_s : al8.isAligned ba_s = true)
    (hinb16_s : SpecInt.inBounds (ba_s + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_d ba_d u64Ty sz_d al_d -∗
    localPlace X86_64 fr src id_s ba_s tupleU64BoolTy sz_s al_s -∗
    live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int v_old) u64Ty -∗
    live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
      (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_s ba_s) sz16 -∗
    ((live_place_pts X86_64 pc.env (stackPlace id_d ba_d) (.own 1) (.Int v_new) u64Ty -∗
      live_place_pts X86_64 pc.env (stackPlace id_s ba_s) (.own 1)
        (.Tuple [.Int v_new, .Bool b_f]) tupleU64BoolTy -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F
        (.Assign (llbcLocalU64 dst)
          (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) ::
          rest) post st) := by
  rcases hcb with ⟨hk, hp⟩
  iintro #Hlp_d #Hlp_s Hpt_d Hpt_s #Hinb_s Hcont
  last_assign_live
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl
  rw [hbundle, hprog] at hpi hvi
  have hmD_eq : mD = .Local dst := borrows_placeLowers_local hpl
  subst hmD_eq; cases hpi
  have hmR_eq : mR = .Load (.Field (.Local src) 0) :=
    borrows_opLowers_moveFieldLocal (Or.inl rfl) hnn hnb hnd (borrows_rvalueLowers_use hrl)
  subst hmR_eq
  cases hvi with
  | load _ mmP hplP =>
    rw [borrows_placeInst_fieldLocal hplP]
    ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid st.th fr dst id_d ba_d
      u64Ty sz_d al_d hcur $$ Hlp_d
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
      [Hpt_d Hpt_s Hcont] Hpl_d
    iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
    ihave Hlv_s := borrows_lval_load_field0_tupleU64Bool (ctx := ctx) (ci := ci) (F := F) hprog
      src st.th fr hcur id_s ba_s sz_s al_s v_new b_f hba_s hal8_s hinb16_s $$ [Hpt_s]
    · iframe Hlp_s Hinb_s Hpt_s
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$ [Hpt_d Hcont] Hlv_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hpt_s'⟩; subst hvs htys
    iexists (.Int v_old)
    isplitr; · (ipureintro; exact ⟨rfl, borrows_widePtrWf, by rw [hprog]; exact borrows_u64_wf _⟩)
    isplitl [Hpt_d]; · iexact Hpt_d
    have Hvv_u : (⊢@{IProp GF} val_valid X86_64 pc.env (.Int v_new) u64Ty) := by
      unfold val_valid u64Ty; dsimp only; ipureintro; exact hval
    isplitr; · iapply Hvv_u
    rw [hk, show rvalueNeedsRetag (.Use (.Move { kind := .Projection { kind := .Local src, ty := tupTy } (.Field none 0), ty := llbcU64 }) withRetag) = withRetag from rfl,
      show tyDefinitelyNoRetag borrowsCrate (llbcLocalU64 dst).ty = true from rfl]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    iintro Hpt_d' %st' %hst'
    iapply Hcont $$ Hpt_d' Hpt_s' %st' %hst'

end OpsHelpers

/-! ## Section 2: Structured LLBC AST Verification of `split_shared_sum` (`fd 7`, `mfn 4`) -/

section SplitSharedSum

private theorem borrows_splitSharedSumMfn_l0 : splitSharedSumMfn.locals.get { raw := mkName 0 } = some u64Ty := rfl
private theorem borrows_splitSharedSumMfn_l1 : splitSharedSumMfn.locals.get { raw := mkName 1 } = some refShrPairU64Ty := rfl
private theorem borrows_splitSharedSumMfn_l2 : splitSharedSumMfn.locals.get { raw := mkName 2 } = some refShrU64Ty := rfl
private theorem borrows_splitSharedSumMfn_l3 : splitSharedSumMfn.locals.get { raw := mkName 3 } = some refShrU64Ty := rfl
private theorem borrows_splitSharedSumMfn_l4 : splitSharedSumMfn.locals.get { raw := mkName 4 } = some u64Ty := rfl
private theorem borrows_splitSharedSumMfn_l5 : splitSharedSumMfn.locals.get { raw := mkName 5 } = some u64Ty := rfl
private theorem borrows_splitSharedSumMfn_l6 : splitSharedSumMfn.locals.get { raw := mkName 6 } = some tupleU64BoolTy := rfl

private theorem borrows_monoProg_fun7 :
    borrowsMonoProg.functions.get ⟨mkName 7⟩ = some addOverflowMfn := by cbv

private theorem borrows_monoProg_fun10 :
    borrowsMonoProg.functions.get ⟨mkName 10⟩ = some subOverflowMfn := by cbv

private theorem borrows_callAbi_fun10_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 10, generics := g } .C = false := by
  cbv

private theorem borrows_callAbi_fun12_not_C (g : MiniRust.LLBC.GenericArgs) :
    checkCallRegularAbi borrowsCrate { kind := .Fun 12, generics := g } .C = false := by
  cbv

def splitSharedSumSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (dq_p : DFrac) (pl_p : MrPlace) (vf vs : UInt64)
    (_hnoov : vf.toNat + vs.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl_p.ptr, refShrPairU64Ty)] ∧
      pl_p.aligned = true ∧ pl_p.ptr.metadata = none ∧
      0 < pl_p.ptr.thin_pointer.addr ∧ al8.isAligned pl_p.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl_p.ptr.thin_pointer.addr + 16) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗
    live_place_inbounds X86_64 pl_p sz16)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat (vf + vs).toNat)⌝ ∗
    live_place_pts X86_64 pc.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗
    live_place_inbounds X86_64 pl_p sz16)

/-- Verified structured LLBC AST specification for `split_shared_sum(p: &Pair<u64>) -> u64`
    (`fd 7`, `mfn 4`), splitting `&Pair<u64>` into shared field borrows `&p.fst` and `&p.snd`
    under arbitrary fractional permission `dq_p` and returning their checked sum. -/
theorem splitSharedSum_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hbundle : pc.bundle = borrowsBundle) (hprog : pc.env.prog = borrowsMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq_p : DFrac) (pl_p : MrPlace) (vf vs : UInt64)
    (hnoov : vf.toNat + vs.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost splitSharedSumMfn (splitSharedSumSpec pc dq_p pl_p vf vs hnoov) := by
  rcases pc with ⟨bundle, env, ov, ptw, oe, ncs⟩
  rcases env with ⟨prog, g_ptrs, f_ptrs, v_ptrs, out, err⟩
  dsimp only at hbundle hprog; subst hbundle hprog
  let env0 : GlobalEnv (BasicMem X86_64) :=
    { prog := borrowsMonoProg, global_ptrs := g_ptrs, fn_ptrs := f_ptrs,
      vtable_ptrs := v_ptrs, stdout := out, stderr := err }
  let pc0 : ProgCtx X86_64 :=
    { bundle := borrowsBundle, env := env0, oracleValid := ov, polyTysWf := ptw, oracleExact := oe, noCycleStubs := ncs }
  have hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr := hfn_dom
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  change ⊢@{IProp GF} lfn_spec pc0 TermPost splitSharedSumMfn (splitSharedSumSpec pc0 dq_p pl_p vf vs hnoov)
  last_let_ctx ctx := κ borrowsTbl borrowsCrate 8 splitSharedSumFd splitSharedSumPf splitSharedSumMfn
  last_enter ctx
  · intro ci ret_ptr arg_ptrs args hap hargs
    iintro Hpre
    iunfold splitSharedSumSpec at Hpre
    icases Hpre with ⟨⟨%hargs_eq, %hpl_al, %hpl_meta, %hpl_pos, %hpl_al8, %hpl_inb⟩, Hp, #Hip⟩
    subst hargs_eq
    have hcb : ctx.krate = borrowsCrate ∧ ctx.ptrSize = 8 := ⟨rfl, rfl⟩
    have hmfn_eq : ctx.mfn = splitSharedSumMfn := rfl
    have hctx_sb : ctx.sb.argCount = 1 := rfl
    have hmfn_args : ctx.mfn.args = [{ raw := mkName 1 }] := rfl
    have hret_ty_eq : ci.callee_ret_ty = u64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some u64Ty from rfl).symm.trans ci.hret_ty))
    have hap' : arg_ptrs.length = 1 := hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    let D : IProp GF := iprop(
      live_place_pts X86_64 pc0.env pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty ∗
      live_place_inbounds X86_64 pl_p sz16)
    have hcomp_sz_p : pc0.env.computeSize pairU64Pointee.layout pl_p.ptr.metadata = .ret sz16 := by
      unfold GlobalEnv.computeSize pairU64Pointee; rw [hpl_meta]; rfl
    have hDeref : AstEntryDerefAll pc0 TermPost ci.tid ctx.mfn D ctx.mfn.args [(.Ptr pl_p.ptr, refShrPairU64Ty)] := by
      rw [hmfn_args]
      refine ⟨refShrPairU64Ty, borrows_splitSharedSumMfn_l1, borrows_refShrPairU64_wf _, rfl, Or.inr ?_, trivial⟩
      iintro ⟨Hp', #Hip'⟩
      ihave Hw := iwp_checkValueDerefLang_ptr_live (Ms := ⊤) (threadWP pc0.env TermPost) NoErrPost ci.tid pc0.env
        pl_p dq_p (.Tuple [.Int (Int.ofNat vf.toNat), .Int (Int.ofNat vs.toNat)]) pairU64Ty
        (.Ref .Immutable pairU64Pointee) pairU64Pointee sz16 al8 rfl hcomp_sz_p borrows_pairU64_layout $$ [Hp']
      · iframe Hp' Hip'
      dsimp only [refShrPairU64Ty]
      iapply wpi_wand $$ Hw
      iintro %_ Hp''
      dsimp only [D]; iframe Hp'' Hip'
    iexists D
    isplitr; · (ipureintro; exact hDeref)
    isplitl [Hp]; · (dsimp only [D]; iframe Hp Hip)
    iintro %fr0 %st0 %hp Hret Hargs Htok ⟨Hp, _⟩
    have hfr0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := hp.1
    have hperm0 : fr0.locals.entries.Perm [(ctx.mfn.ret, ret_ptr), (⟨mkName 1⟩, p1)] := by
      have hp_perm := hp.2.2.2.2.1
      rw [show ctx.mfn.ret = { raw := mkName 0 } from rfl, hmfn_args] at hp_perm; exact hp_perm
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, borrows_u64_layout] at hlay0
    injection hlay0 with hlay0_eq; injection hlay0_eq with hsz0' hal0'; subst hsz0' hal0'
    irevert Hun0; rw [hret_ty_eq]; iintro Hun0
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    irevert Hun0; rw [hret_eq, borrows_stackPlace_widen_eq]; iintro Hun0
    have hloc0 : fr0.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
      rw [← hret_eq, ← show fr0.func.ret = { raw := mkName 0 } from by rw [hp.2.1]; rfl]
      exact hget0
    irevert Hargs
    rw [hmfn_args]
    dsimp only [live_frame_args_pts, List.zip_cons_cons, List.zip_nil_left, listSep]
    iintro Hargs
    icases Hargs with ⟨Ha1, _⟩
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hloc1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = refShrPairU64Ty := by
      rw [hp.2.1, hmfn_eq, borrows_splitSharedSumMfn_l1] at hfty1; exact (Option.some.inj hfty1).symm
    subst hfty1'
    rw [borrows_refShrPairU64_layout] at hlay1
    injection hlay1 with hlay1_eq; injection hlay1_eq with hsz1' hal1'; subst hsz1' hal1'
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
      cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hp1; rw [hp1_eq, borrows_stackPlace_widen_eq]; iintro Hp1
    have hloc1' : fr0.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [← hp1_eq]; exact hloc1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr sz8 al8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr sz8 al8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hperm0' : fr0.locals.entries.Perm [({ raw := mkName 0 }, ret_ptr), ({ raw := mkName 1 }, p1)] := by
      simpa [show ctx.mfn.ret = { raw := mkName 0 } from rfl] using hperm0
    have hget_none0 : ∀ k, k ∈ ([2, 3, 4, 5, 6] : List Nat) → fr0.locals.get { raw := mkName k } = none := by
      intro k hk; apply localName_specMap_get_none_of_perm hperm0'
      intro p hpm
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk hpm
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> rcases hpm with h | h <;> rw [h] <;>
        (intro heq; injection heq with hr; simp [mkName] at hr)
    have mkLp : ∀ (frX : StackFrame (BasicMem X86_64)) (lid : Nat) (idX : AllocId) (baX : Address)
        (tyX : MiniRust.Ty) (szX : Specr.Size) (alX : Specr.Align),
        frX.func = ctx.mfn → frX.locals.get { raw := mkName lid } = some ⟨baX, some (idX, ())⟩ →
        ctx.mfn.locals.get { raw := mkName lid } = some tyX →
        alloc_info (T := X86_64) idX .Stack baX szX alX ⊢@{IProp GF} localPlace X86_64 frX lid idX baX tyX szX alX := by
      intro frX lid idX baX tyX szX alX hfnX hlocX hmfnX
      unfold localPlace; iintro H; isplitr
      · (ipureintro; exact ⟨by rw [hfnX]; exact hmfnX, hlocX⟩)
      · iexact H
    have hnot2 : Bool.or ((2 : Nat) == 0) (decide (2 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot3 : Bool.or ((3 : Nat) == 0) (decide (3 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot4 : Bool.or ((4 : Nat) == 0) (decide (4 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    have hnot5 : Bool.or ((5 : Nat) == 0) (decide (5 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    ast_unfold_body
    -- [0] StorageLive 0 (skip)
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) (by rw [hctx_sb]; decide))
    iintro %st1 %hst1
    have hst1_th : st1.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      rw [hst1]; exact hfr0_th
    -- [1] StorageLive 6
    have hnot6 : Bool.or ((6 : Nat) == 0) (decide (6 ≤ ctx.sb.argCount)) = false := by rw [hctx_sb]; decide
    iapply (last_storageLive_raw_fresh' hnot6 borrows_splitSharedSumMfn_l6 borrows_tupleU64Bool_layout (borrows_tupleU64Bool_wf _))
    iintro %fr_sl6 %⟨hst_sl6, _, _⟩
    have hfr_sl6_eq : fr_sl6 = fr0 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl6.symm.trans hst1_th)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl6_eq]; exact hget_none0 6 (by decide))
    iintro %id6 %ba6 %fr6 %st2 %⟨hba6, hal6, hinb16_6, _, hfn6, hloc6, hother6, hst2⟩ Htok6 Hun6
    irevert Hun6; rw [borrows_stackPlace_widen_eq]; iintro Hun6
    icases stackSlotTok_extract_info id6 .Stack ba6 sz16 al8 $$ Htok6 with ⟨Htok6, #Hinfo6⟩
    ihave #Hinb6_raw := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id6 .Stack ba6 sz16 al8 $$ Hinfo6
    ihave #Hinb6 : live_place_inbounds X86_64 (stackPlace id6 ba6) sz16 $$ []
    · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb6_raw
    -- [2] StorageLive 2
    iapply (last_storageLive_raw_fresh' hnot2 borrows_splitSharedSumMfn_l2 borrows_refShrU64_layout (borrows_refShrU64_wf _))
    iintro %fr_sl2 %⟨hst_sl2, _, _⟩
    have hfr_sl2_eq : fr_sl2 = fr6 := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl2.symm.trans hst2)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr; · (ipureintro; rw [hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]; exact hget_none0 2 (by decide))
    iintro %id2 %ba2 %fr2 %st3 %⟨_, _, _, _, hfn2, hloc2, hother2, hst3⟩ Htok2 Hun2
    irevert Hun2; rw [borrows_stackPlace_widen_eq]; iintro Hun2
    icases stackSlotTok_extract_info id2 .Stack ba2 sz8 al8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
    -- [3] _2 := Ref((*_1).f0, .Shared)
    have hget1_3 : fr2.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]; exact hloc1'
    have hget2_3 : fr2.locals.get { raw := mkName 2 } = some ⟨ba2, some (id2, ())⟩ := by
      rw [hloc2]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp2_3 := mkLp fr2 2 id2 ba2 refShrU64Ty sz8 al8 hfn2 hget2_3 borrows_splitSharedSumMfn_l2 $$ Hinfo2
    ihave #Hlp1_3 := mkLp fr2 1 id1 p1.addr refShrPairU64Ty sz8 al8 hfn2 hget1_3 borrows_splitSharedSumMfn_l1 $$ Hinfo1
    iapply (borrows_step_borrow_shr_pair_field_u64 (ctx := ctx) (ci := ci) (st := st3)
      rfl rfl hcb rfl 2 1 0 (Or.inl rfl) fr2 (by rw [hst3, Thread.curFrame_append_singleton])
      id2 ba2 sz8 al8 id1 p1.addr sz8 al8 dq_p pl_p vf vs hpl_meta hpl_pos hpl_al8 hpl_inb) $$
      Hlp2_3 Hlp1_3 Hun2 Hp1 Hp Hip
    iintro Hp2 Hp1 Hp %st4 %hst4
    rcases borrows_sameRuntime_frame hst4 hst3 with ⟨fr4', hst4_eq, hfn4', hloc4'⟩
    have hfn4'' : fr4'.func = ctx.mfn := hfn4'.trans hfn2
    -- [4] StorageLive 3
    iapply (last_storageLive_raw_fresh' hnot3 borrows_splitSharedSumMfn_l3 borrows_refShrU64_layout (borrows_refShrU64_wf _))
    iintro %fr_sl3 %⟨hst_sl3, _, _⟩
    have hfr_sl3_eq : fr_sl3 = fr4' := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl3.symm.trans hst4_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr
    · ipureintro; rw [hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]
      exact hget_none0 3 (by decide)
    iintro %id3 %ba3 %fr3 %st5 %⟨_, _, _, _, hfn3, hloc3, hother3, hst5⟩ Htok3 Hun3
    irevert Hun3; rw [borrows_stackPlace_widen_eq]; iintro Hun3
    icases stackSlotTok_extract_info id3 .Stack ba3 sz8 al8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
    -- [5] _3 := Ref((*_1).f1, .Shared)
    have hget1_5 : fr3.locals.get { raw := mkName 1 } = some { addr := p1.addr, provenance := some (id1, ()) } := by
      rw [hother3 _ (by decide), hfr_sl3_eq, hloc4']; exact hget1_3
    have hget3_5 : fr3.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hloc3]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp3_5 := mkLp fr3 3 id3 ba3 refShrU64Ty sz8 al8 hfn3 hget3_5 borrows_splitSharedSumMfn_l3 $$ Hinfo3
    ihave #Hlp1_5 := mkLp fr3 1 id1 p1.addr refShrPairU64Ty sz8 al8 hfn3 hget1_5 borrows_splitSharedSumMfn_l1 $$ Hinfo1
    iapply (borrows_step_borrow_shr_pair_field_u64 (ctx := ctx) (ci := ci) (st := st5)
      rfl rfl hcb rfl 3 1 1 (Or.inr rfl) fr3 (by rw [hst5, Thread.curFrame_append_singleton])
      id3 ba3 sz8 al8 id1 p1.addr sz8 al8 dq_p pl_p vf vs hpl_meta hpl_pos hpl_al8 hpl_inb) $$
      Hlp3_5 Hlp1_5 Hun3 Hp1 Hp Hip
    iintro Hp3 Hp1 Hp %st6 %hst6
    rcases borrows_sameRuntime_frame hst6 hst5 with ⟨fr6', hst6_eq, hfn6', hloc6'⟩
    have hfn6'' : fr6'.func = ctx.mfn := hfn6'.trans hfn3
    -- [6] StorageLive 4
    iapply (last_storageLive_raw_fresh' hnot4 borrows_splitSharedSumMfn_l4 borrows_u64_layout (borrows_u64_wf _))
    iintro %fr_sl4 %⟨hst_sl4, _, _⟩
    have hfr_sl4_eq : fr_sl4 = fr6' := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl4.symm.trans hst6_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr
    · ipureintro; rw [hfr_sl4_eq, hloc6', hother3 _ (by decide), hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]
      exact hget_none0 4 (by decide)
    iintro %id4 %ba4 %fr4 %st7 %⟨_, _, _, _, hfn4, hloc4, hother4, hst7⟩ Htok4 Hun4
    irevert Hun4; rw [borrows_stackPlace_widen_eq]; iintro Hun4
    icases stackSlotTok_extract_info id4 .Stack ba4 sz8 al8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
    -- [7] _4 := Copy((*_2))
    have hget2_7 : fr4.locals.get { raw := mkName 2 } = some ⟨ba2, some (id2, ())⟩ := by
      rw [hother4 _ (by decide), hfr_sl4_eq, hloc6', hother3 _ (by decide), hfr_sl3_eq, hloc4']; exact hget2_3
    have hget4_7 : fr4.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hloc4]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp4_7 := mkLp fr4 4 id4 ba4 u64Ty sz8 al8 hfn4 hget4_7 borrows_splitSharedSumMfn_l4 $$ Hinfo4
    ihave #Hlp2_7 := mkLp fr4 2 id2 ba2 refShrU64Ty sz8 al8 hfn4 hget2_7 borrows_splitSharedSumMfn_l2 $$ Hinfo2
    iapply (borrows_step_copyDeref_shr_pair_u64 (ctx := ctx) (ci := ci) (st := st7)
      rfl rfl hcb 4 2 0 (Or.inl rfl) fr4 (by rw [hst7, Thread.curFrame_append_singleton])
      id4 ba4 sz8 al8 id2 ba2 sz8 al8 dq_p pl_p vf vs hpl_al8) $$
      Hlp4_7 Hlp2_7 Hun4 Hp2 Hp Hip
    iintro Hp4 Hp2 Hp %st8 %hst8
    rcases borrows_sameRuntime_frame hst8 hst7 with ⟨fr8', hst8_eq, hfn8', hloc8'⟩
    -- [8] StorageLive 5
    iapply (last_storageLive_raw_fresh' hnot5 borrows_splitSharedSumMfn_l5 borrows_u64_layout (borrows_u64_wf _))
    iintro %fr_sl5 %⟨hst_sl5, _, _⟩
    have hfr_sl5_eq : fr_sl5 = fr8' := by
      have hrev := congrArg (fun th : Thread (BasicMem X86_64) => th.stack.reverse) (hst_sl5.symm.trans hst8_eq)
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at hrev; exact hrev.1
    isplitr
    · ipureintro; rw [hfr_sl5_eq, hloc8', hother4 _ (by decide), hfr_sl4_eq, hloc6', hother3 _ (by decide), hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]
      exact hget_none0 5 (by decide)
    iintro %id5 %ba5 %fr5 %st9 %⟨_, _, _, _, hfn5, hloc5, hother5, hst9⟩ Htok5 Hun5
    irevert Hun5; rw [borrows_stackPlace_widen_eq]; iintro Hun5
    icases stackSlotTok_extract_info id5 .Stack ba5 sz8 al8 $$ Htok5 with ⟨Htok5, #Hinfo5⟩
    -- [9] _5 := Copy((*_3))
    have hget3_9 : fr5.locals.get { raw := mkName 3 } = some ⟨ba3, some (id3, ())⟩ := by
      rw [hother5 _ (by decide), hfr_sl5_eq, hloc8', hother4 _ (by decide), hfr_sl4_eq, hloc6']; exact hget3_5
    have hget5_9 : fr5.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
      rw [hloc5]; exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    ihave #Hlp5_9 := mkLp fr5 5 id5 ba5 u64Ty sz8 al8 hfn5 hget5_9 borrows_splitSharedSumMfn_l5 $$ Hinfo5
    ihave #Hlp3_9 := mkLp fr5 3 id3 ba3 refShrU64Ty sz8 al8 hfn5 hget3_9 borrows_splitSharedSumMfn_l3 $$ Hinfo3
    iapply (borrows_step_copyDeref_shr_pair_u64 (ctx := ctx) (ci := ci) (st := st9)
      rfl rfl hcb 5 3 1 (Or.inr rfl) fr5 (by rw [hst9, Thread.curFrame_append_singleton])
      id5 ba5 sz8 al8 id3 ba3 sz8 al8 dq_p pl_p vf vs hpl_al8) $$
      Hlp5_9 Hlp3_9 Hun5 Hp3 Hp Hip
    iintro Hp5 Hp3 Hp %st10 %hst10
    rcases borrows_sameRuntime_frame hst10 hst9 with ⟨fr10', hst10_eq, hfn10', hloc10'⟩
    have hfn10'' : fr10'.func = ctx.mfn := hfn10'.trans hfn5
    -- [10] _6 := Call(add_with_overflow<u64>, [Copy(_4), Copy(_5)])
    have hget6_10 : fr10'.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
      rw [hloc10', hother5 _ (by decide), hfr_sl5_eq, hloc8', hother4 _ (by decide), hfr_sl4_eq, hloc6',
        hother3 _ (by decide), hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq, hloc6]
      exact LLBC.IrisExt.specMap_get_insertOnly_self _ _ _
    have hget4_10 : fr10'.locals.get { raw := mkName 4 } = some ⟨ba4, some (id4, ())⟩ := by
      rw [hloc10', hother5 _ (by decide), hfr_sl5_eq, hloc8']; exact hget4_7
    have hget5_10 : fr10'.locals.get { raw := mkName 5 } = some ⟨ba5, some (id5, ())⟩ := by
      rw [hloc10']; exact hget5_9
    ihave #Hlp4_10 := mkLp fr10' 4 id4 ba4 u64Ty sz8 al8 hfn10'' hget4_10 borrows_splitSharedSumMfn_l4 $$ Hinfo4
    ihave #Hlp5_10 := mkLp fr10' 5 id5 ba5 u64Ty sz8 al8 hfn10'' hget5_10 borrows_splitSharedSumMfn_l5 $$ Hinfo5
    iapply (Iris.BI.later_intro.trans
      (last_call_lfn_local_uninit (ctx := ctx) (ci := ci) (lid := 6) rfl rfl
        tupleU64BoolTy ⟨ba6, some (id6, ())⟩ borrows_splitSharedSumMfn_l6
        (borrows_tupleU64Bool_wf _) borrows_tupleU64Bool_noSafePtrs_ops
        ⟨fr10', by rw [hst10_eq]; exact List.getLast?_concat, hget6_10⟩
        { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } }
        rfl (regularDirectCall_of_funId ctx)
        (fun callee fnName hfp hci => by
          rcases borrows_fnPtrLowers_u64_arith hfp with rfl
          rcases borrows_calleeInst_u64_add hci with rfl
          exact hfn_dom0 _ _ borrows_monoProg_fun7)
        (intWithOverflowSpec .Add vf vs) _ (BIBase.Entails.refl _)))
    iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp, habi, hcargs, hci, hfn_prog, hargs_inst⟩
    rcases borrows_fnPtrLowers_u64_arith hfp with rfl
    rcases borrows_calleeInst_u64_add hci with rfl
    have hcallee_eq : callee_fn = addOverflowMfn := by
      rw [borrows_monoProg_fun7] at hfn_prog; exact (Option.some.inj hfn_prog).symm
    subst hcallee_eq
    have hcc_eq : cc = .Rust := by
      cases cc with
      | Rust => rfl
      | C =>
        exfalso
        have habi' : checkCallRegularAbi borrowsCrate
            { kind := .Fun 10, generics := { types := [llbcU64], constGenerics := [], traitRefs := llbcU64TraitRefs } } .C = true := habi
        rw [borrows_callAbi_fun10_not_C] at habi'
        cases habi'
    subst hcc_eq
    rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | _⟩⟩ <;> simp [CallArgsLowers, checkCallArgsLowers] at hcargs
    rcases hcargs with ⟨hca1, hca2⟩
    rcases ca1 with ⟨pv1⟩ | ⟨pp1⟩ <;> simp [checkCallArgLowers] at hca1
    rcases ca2 with ⟨pv2⟩ | ⟨pp2⟩ <;> simp [checkCallArgLowers] at hca2
    rw [borrows_opLowers_copyLocal hca1, borrows_opLowers_copyLocal hca2] at hargs_inst
    cases hargs_inst with | cons ha1 hrest1 =>
    cases hrest1 with | cons ha2 hnil =>
    cases hnil with | nil =>
    cases ha1 with | byValue _ mv1 hv1 =>
    cases ha2 with | byValue _ mv2 hv2 =>
    rw [borrows_valueInst_loadLocal hv1, borrows_valueInst_loadLocal hv2]
    isplitr; · iapply (addOverflowMfn_lfn_spec pc0 rfl TermPost vf vs)
    isplitl [Hun6]; · (rw [borrows_stackPlace_widen_eq]; iexact Hun6)
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st10.th
      (.ByValue (.Load (.Local ⟨mkName 4⟩))) [.ByValue (.Load (.Local ⟨mkName 5⟩))] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th)
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st10.th (.Local ⟨mkName 4⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl4 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th fr10' 4 id4 ba4
      u64Ty sz8 al8 (by rw [hst10_eq, Thread.curFrame_append_singleton]) $$ Hlp4_10
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hp4 Hp5 Hp2 Hp3 Hp Hp1 Htok0 Hun0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok6 Htok] Hpl4
    iintro %p4_ev %t4_ev ⟨%hp4_ev, %ht4_ev⟩; subst hp4_ev ht4_ev
    iexists (.own 1), (.Int (Int.ofNat vf.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp4]; · (irevert Hp4; simp only [ite_true]; iintro Hp4; iexact Hp4)
    iintro Hp4
    iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st10.th
      (.ByValue (.Load (.Local ⟨mkName 5⟩))) [] _ _ (BIBase.Entails.refl _))
    iapply (larg_byValue ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th)
    iapply (lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st10.th (.Local ⟨mkName 5⟩) _ _ (BIBase.Entails.refl _))
    ihave Hpl5 := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st10.th fr10' 5 id5 ba5
      u64Ty sz8 al8 (by rw [hst10_eq, Thread.curFrame_append_singleton]) $$ Hlp5_10
    iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
      [Hp4 Hp5 Hp2 Hp3 Hp Hp1 Htok0 Hun0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok6 Htok] Hpl5
    iintro %p5_ev %t5_ev ⟨%hp5_ev, %ht5_ev⟩; subst hp5_ev ht5_ev
    iexists (.own 1), (.Int (Int.ofNat vs.toNat))
    isplitr; · (ipureintro; exact ⟨borrows_u64_wf _, borrows_u64_noSafePtrs⟩)
    isplitl [Hp5]; · (irevert Hp5; rw [show (if (1 : Nat) = 0 then vf else vs) = vs from rfl]; iintro Hp5; iexact Hp5)
    iintro Hp5
    iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) (self := st10.th) (args := [])
      (Φ := fun evalArgs => iprop(⌜evalArgs = []⌝))) $$
      [Hp4 Hp5 Hp2 Hp3 Hp Hp1 Htok0 Hun0 Htok1 Htok2 Htok3 Htok4 Htok5 Htok6 Htok]
    · iintro %eval0 %heval0; subst heval0
      isplitr
      · ipureintro
        refine ⟨borrows_addOverflowMfn_wf_ops, borrows_addOverflowMfn_localsValid_ops, rfl, rfl, borrows_abi_tupleU64Bool_ops, rfl, ?_⟩
        intro loc cval cty hmem
        dsimp only [Function.args, addOverflowMfn] at hmem
        rcases List.mem_cons.mp hmem with h | h
        · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
        · rcases List.mem_cons.mp h with h | h
          · injection h with h1 h2; cases h1; cases h2; exact ⟨u64Ty, rfl, borrows_abi_u64_ops, borrows_u64_wf _⟩
          · cases h
      ihave ⟨Hp4, #Hv4⟩ := borrows_live_place_pts_extract_val_valid $$ Hp4
      ihave ⟨Hp5, #Hv5⟩ := borrows_live_place_pts_extract_val_valid $$ Hp5
      isplitr; · (dsimp only [listSep]; iframe Hv4 Hv5)
      isplitr; · (iunfold intWithOverflowSpec; ipureintro; rfl)
      iintro %ret_val Hpost_ov Hp6 %st11 %hst11
      iunfold intWithOverflowSpec at Hpost_ov
      icases Hpost_ov with %hret_ov
      have hraw_eq : ovRaw .Add vf vs = Int.ofNat (vf.toNat + vs.toNat) := by
        dsimp only [ovRaw, ovRawInt]; exact (Int.natCast_add vf.toNat vs.toNat).symm
      have hcan_ov : u64IntTy.canRepresent (ovRaw .Add vf vs) = true := by
        rw [hraw_eq]; exact borrows_u64_canRepresent _ hnoov
      have hbr_ov : u64IntTy.bringInBounds (ovRaw .Add vf vs) = Int.ofNat (vf + vs).toNat := by
        rw [hraw_eq]
        change u64IntTy.bringInBounds ((vf.toNat + vs.toNat : Nat) : Int) = _
        rw [borrows_u64_bringInBounds_of_bounds (Int.natCast_nonneg _) (by omega),
          UInt64.toNat_add, Nat.mod_eq_of_lt hnoov]
        rfl
      rw [hcan_ov, Bool.not_true, hbr_ov] at hret_ov
      subst hret_ov
      irevert Hp6; rw [borrows_stackPlace_widen_eq]; iintro Hp6
      rcases borrows_sameRuntime_frame hst11 hst10_eq with ⟨fr11, hst11_eq, hfn11, hloc11⟩
      have hfn11' : fr11.func = ctx.mfn := hfn11.trans hfn10''
      have hget6_11 : fr11.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
        rw [hloc11]; exact hget6_10
      ihave #Hlp6_11 := mkLp fr11 6 id6 ba6 tupleU64BoolTy sz16 al8 hfn11' hget6_11 borrows_splitSharedSumMfn_l6 $$ Hinfo6
      -- [11] Assert(Move(_6.f1) == false)
      iapply (borrows_step_assert_tupleU64Bool_false (ctx := ctx) (ci := ci) (st := st11)
        rfl rfl hcb 6 llbcTupleU64Bool { statements := [.UndefinedBehavior] }
        rfl rfl rfl fr11 (by rw [hst11_eq, Thread.curFrame_append_singleton])
        id6 ba6 sz16 al8 (Int.ofNat (vf + vs).toNat) hba6 hal6 hinb16_6) $$
        Hlp6_11 Hp6 Hinb6
      iintro Hp6 %st12 %hst12
      rcases borrows_sameRuntime_frame hst12 hst11_eq with ⟨fr12, hst12_eq, hfn12, hloc12⟩
      have hfn12' : fr12.func = ctx.mfn := hfn12.trans hfn11'
      have hget0_12 : fr12.locals.get { raw := mkName 0 } = some { addr := ret_ptr.addr, provenance := some (id0, ()) } := by
        rw [hloc12, hloc11, hloc10', hother5 _ (by decide), hfr_sl5_eq, hloc8', hother4 _ (by decide), hfr_sl4_eq,
          hloc6', hother3 _ (by decide), hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq,
          hother6 _ (by decide), hfr_sl6_eq]
        exact hloc0
      have hget6_12 : fr12.locals.get { raw := mkName 6 } = some ⟨ba6, some (id6, ())⟩ := by
        rw [hloc12]; exact hget6_11
      ihave #Hlp0_12 := mkLp fr12 0 id0 ret_ptr.addr u64Ty sz8 al8 hfn12' hget0_12 borrows_splitSharedSumMfn_l0 $$ Hinfo0
      ihave #Hlp6_12 := mkLp fr12 6 id6 ba6 tupleU64BoolTy sz16 al8 hfn12' hget6_12 borrows_splitSharedSumMfn_l6 $$ Hinfo6
      -- [12] _0 := Move(_6.f0)
      iapply (borrows_step_localStore_field0_u64 (ctx := ctx) (ci := ci) (st := st12)
        rfl rfl hcb 0 6 llbcTupleU64Bool true rfl rfl rfl fr12 (by rw [hst12_eq, Thread.curFrame_append_singleton])
        id0 ret_ptr.addr sz8 al8 id6 ba6 sz16 al8 (Int.ofNat (vf + vs).toNat) false
        (borrows_u64_canRepresent _ (vf + vs).toBitVec.isLt) hba6 hal6 hinb16_6) $$
        Hlp0_12 Hlp6_12 Hun0 Hp6 Hinb6
      iintro Hp0 Hp6 %st13 %hst13
      rcases borrows_sameRuntime_frame hst13 hst12_eq with ⟨fr13, hst13_eq, hfn13, hloc13⟩
      -- Chain of expected local maps for SD 5, 4, 3, 2
      have hget5_none : fr4.locals.get { raw := mkName 5 } = none := by
        rw [hother4 _ (by decide), hfr_sl4_eq, hloc6', hother3 _ (by decide), hfr_sl3_eq, hloc4',
          hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]; exact hget_none0 5 (by decide)
      have hget4_none : fr3.locals.get { raw := mkName 4 } = none := by
        rw [hother3 _ (by decide), hfr_sl3_eq, hloc4', hother2 _ (by decide), hfr_sl2_eq,
          hother6 _ (by decide), hfr_sl6_eq]; exact hget_none0 4 (by decide)
      have hget3_none : fr2.locals.get { raw := mkName 3 } = none := by
        rw [hother2 _ (by decide), hfr_sl2_eq, hother6 _ (by decide), hfr_sl6_eq]; exact hget_none0 3 (by decide)
      have hget2_none : fr6.locals.get { raw := mkName 2 } = none := by
        rw [hother6 _ (by decide), hfr_sl6_eq]; exact hget_none0 2 (by decide)
      have hloc13_eq : fr13.locals = fr4.locals.insertOnly { raw := mkName 5 } ⟨ba5, some (id5, ())⟩ := by
        rw [hloc13, hloc12, hloc11, hloc10', hloc5, hfr_sl5_eq, hloc8']
      -- [13] StorageDead 5
      iapply (borrows_step_dead_live (ctx := ctx) (ci := ci) (st := st13)
        (by rw [hst13_eq]; exact Thread.SameRuntime_refl)
        hst13_eq hnot5 borrows_splitSharedSumMfn_l5 borrows_u64_layout (borrows_u64_wf _)
        id5 ba5 (.Int (Int.ofNat vs.toNat)) fr4.locals hloc13_eq hget5_none)
      isplitl [Htok5]; · iexact Htok5
      isplitl [Hp5]; · iexact Hp5
      iintro %fr14 %st14 %⟨hfn14, hloc14, hst14_eq⟩
      have hloc14_eq : fr14.locals = fr3.locals.insertOnly { raw := mkName 4 } ⟨ba4, some (id4, ())⟩ := by
        rw [hloc14, hloc4, hfr_sl4_eq, hloc6']
      -- [14] StorageDead 4
      iapply (borrows_step_dead_live (ctx := ctx) (ci := ci) (st := st14)
        (by rw [hst14_eq]; exact Thread.SameRuntime_refl)
        hst14_eq hnot4 borrows_splitSharedSumMfn_l4 borrows_u64_layout (borrows_u64_wf _)
        id4 ba4 (.Int (Int.ofNat vf.toNat)) fr3.locals hloc14_eq hget4_none)
      isplitl [Htok4]; · iexact Htok4
      isplitl [Hp4]; · iexact Hp4
      iintro %fr15 %st15 %⟨hfn15, hloc15, hst15_eq⟩
      have hloc15_eq : fr15.locals = fr2.locals.insertOnly { raw := mkName 3 } ⟨ba3, some (id3, ())⟩ := by
        rw [hloc15, hloc3, hfr_sl3_eq, hloc4']
      -- [15] StorageDead 3
      iapply (borrows_step_dead_live (ctx := ctx) (ci := ci) (st := st15)
        (by rw [hst15_eq]; exact Thread.SameRuntime_refl)
        hst15_eq hnot3 borrows_splitSharedSumMfn_l3 borrows_refShrU64_layout (borrows_refShrU64_wf _)
        id3 ba3 (.Ptr (placeOffset pl_p sz8).ptr) fr2.locals hloc15_eq hget3_none)
      isplitl [Htok3]; · iexact Htok3
      isplitl [Hp3]; · (irevert Hp3; rw [show (if (1 : Nat) = 0 then sz0 else sz8) = sz8 from rfl]; iintro Hp3; iexact Hp3)
      iintro %fr16 %st16 %⟨hfn16, hloc16, hst16_eq⟩
      have hloc16_eq : fr16.locals = fr6.locals.insertOnly { raw := mkName 2 } ⟨ba2, some (id2, ())⟩ := by
        rw [hloc16, hloc2, hfr_sl2_eq]
      -- [16] StorageDead 2
      iapply (borrows_step_dead_live (ctx := ctx) (ci := ci) (st := st16)
        (by rw [hst16_eq]; exact Thread.SameRuntime_refl)
        hst16_eq hnot2 borrows_splitSharedSumMfn_l2 borrows_refShrU64_layout (borrows_refShrU64_wf _)
        id2 ba2 (.Ptr (placeOffset pl_p sz0).ptr) fr6.locals hloc16_eq hget2_none)
      isplitl [Htok2]; · iexact Htok2
      isplitl [Hp2]; · (irevert Hp2; simp only [ite_true]; iintro Hp2; iexact Hp2)
      iintro %fr17 %st17 %⟨hfn17, hloc17, hst17_eq⟩
      -- [17] Return
      have hfr17_last : st17.th.stack.getLast? = some fr17 := by
        rw [hst17_eq]; exact List.getLast?_concat
      have hperm_6 : fr6.locals.entries.Perm
          ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: (ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1)]) := by
        rw [hloc6, hfr_sl6_eq]
        exact (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr0.locals { raw := mkName 6 } _ (hget_none0 6 (by decide))).trans
          (hperm0.cons _)
      have hperm_ret : fr17.locals.entries.Perm
          ((ctx.mfn.ret, ret_ptr) :: [(⟨mkName 1⟩, p1), (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩)]) := by
        rw [hloc17]
        refine hperm_6.trans ?_
        exact (List.perm_append_singleton _ _).symm
      iapply (last_return_entry (ctx := ctx) (ci := ci)
        (Post := (splitSharedSumSpec pc0 dq_p pl_p vf vs hnoov).Post ci.γt)
        fr17 hfr17_last ret_ptr (.Int (Int.ofNat (vf + vs).toNat)) id0 sz8 al8
        [(⟨mkName 1⟩, p1), (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩)]
        hperm_ret hprov0 (by rw [hret_ty_eq]; exact borrows_u64_layout)
        (by rw [hret_ty_eq]; exact borrows_u64_wf _) (by rw [hret_ty_eq]; exact borrows_u64_noSafePtrs))
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · (irevert Hp0; unfold stackPlace; iintro Hp0; rw [hret_ty_eq, ← hret_eq]; iexact Hp0)
      isplitl [Htok1 Hp1 Htok6 Hp6]
      · dsimp only [listSep]
        isplitl [Htok1 Hp1]
        · iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn { raw := mkName 1 } p1 id1 sz8 al8
            (.Ptr pl_p.ptr) refShrPairU64Ty borrows_splitSharedSumMfn_l1 borrows_refShrPairU64_layout hprov1)
          isplitl [Htok1]; · iexact Htok1
          irevert Hp1; unfold stackPlace; iintro Hp1; rw [← hp1_eq]; iexact Hp1
        isplitl [Htok6 Hp6]
        · iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn { raw := mkName 6 } ⟨ba6, some (id6, ())⟩ id6 sz16 al8
            tupleU64BoolTy borrows_splitSharedSumMfn_l6 borrows_tupleU64Bool_layout rfl)
          isplitl [Htok6]; · iexact Htok6
          iapply (live_place_pts_to_uninit pc0.env _ (.own 1) _ tupleU64BoolTy)
          rw [borrows_stackPlace_widen_eq]; iexact Hp6
        · itrivial
      isplitl [Htok]; · iexact Htok
      iunfold splitSharedSumSpec; dsimp only
      isplitr; · (ipureintro; rfl)
      iframe Hp Hip
    · iapply (LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid st10.th)
      itrivial

end SplitSharedSum

end LLBC.Showcases.BorrowsAndLoops


