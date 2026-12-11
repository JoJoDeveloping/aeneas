/-
Copyright (c) 2026 MiniRust Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MiniRust Contributors
-/

import Proofs.LLBC.Showcases.GenericsAndContainersDefs

/-!
# Showcase #3 Companion: Const-Generic `array_sum<N>`, Unsized `slice_sum`, & `NonZeroU64` Callees (`containers.llbc`)

Verifies:
1. **`NonZeroU64` & Niche-Optimized `Option<NonZeroU64>` + `slice::len` Stdlib Callee Specs**:
   - `nonZeroNewSpec` / `nonZeroNewMfn_lfn_spec` (`NonZeroU64::new`, handling both `n = 0` and `n ≠ 0`).
   - `optUnwrapNzSpec` / `optUnwrapNzMfn_lfn_spec` (`Option::<NonZeroU64>::unwrap` on `Some`).
   - `nonZeroGetSpec` / `nonZeroGetMfn_lfn_spec` (`NonZeroU64::get`).
   - `sliceLenSpec` / `sliceLenMfn_lfn_spec` (`<[u64]>::len`).
2. **Const-Generic `array_sum<const N: usize>(arr: &[u64; N]) -> u64`** (`fun[0]`):
   - Parametric `arraySum_constGeneric_lfn_wp` & `arraySum_constGeneric_lfn_spec` verified 100% on
     `arraySumFd`'s structured LLBC AST via `LAstWP` (`last_loop_loeb`) over arbitrary `(N : Nat)`,
     `(vals : List UInt64)`, and `mfn : Function` satisfying `StandardFunInst`.
   - Concrete `N = 3` `arraySum3Spec` & `arraySum3_lfn_spec` corollary for `arraySum3Mfn`.
3. **Arbitrary-Length `slice_sum(xs: &[u64]) -> u64`** (`fun[2]`):
   - Parametric `sliceSum_lfn_spec` verified 100% on `sliceSumFd`'s structured LLBC AST via `LAstWP`
     (`last_loop_loeb`) over arbitrary `(vals : List UInt64)` and `live_typed_slice_pts`.
   - Concrete length-3 `sliceSum3Spec` & `sliceSum3_lfn_spec` corollary for `sliceSumMfn`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
local stepindex Nat

namespace LLBC.Showcases.GenericsAndContainers

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly
open LLBC LLBC.IrisExt LLBC.Showcases

private theorem gcLoops_opt_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with | none => cases h | some _ => rfl

private def gcLoops_optBbEq (o : Option BasicBlock) (bb : BasicBlock) : Bool :=
  match o with | some b => b.statements == bb.statements && b.terminator == bb.terminator && b.kind == bb.kind | none => false

private theorem gcLoops_optBbEq_sound {o : Option BasicBlock} {bb : BasicBlock} (h : gcLoops_optBbEq o bb = true) : o = some bb := by
  cases o with
  | none => cases h
  | some b =>
    rcases b with ⟨ss, tm, kd⟩; rcases bb with ⟨ss', tm', kd'⟩
    simp only [gcLoops_optBbEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]

private def gcLoops_optFnNameEq : Option FnName → FnName → Bool
  | some a, b => a.raw.raw == b.raw.raw
  | none, _ => false

private theorem gcLoops_optFnNameEq_sound {o : Option FnName} {b : FnName}
    (h : gcLoops_optFnNameEq o b = true) : o = some b := by
  cases o with
  | none => cases h
  | some a =>
    rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩
    exact congrArg (fun x => some (FnName.mk (Name.mk x))) (beq_iff_eq.mp h)

private theorem gcLoops_ok_inj {α : Type} {a b : α} (h : (Except.ok a : Except String α) = .ok b) : a = b := by
  cases h; rfl

private theorem gcLoops_ok_ptr_inj {p1 p2 : PtrType}
    (h : (Except.ok (MiniRust.Ty.Ptr p1) : Except String MiniRust.Ty) = .ok (.Ptr p2)) : p1 = p2 := by
  cases h; rfl

private def gcLoops_signedEq : Signedness → Signedness → Bool | .Signed, .Signed | .Unsigned, .Unsigned => true | _, _ => false
private theorem gcLoops_signedEq_sound {a b : Signedness} (h : gcLoops_signedEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private def gcLoops_intTyEq (a b : IntType) : Bool := gcLoops_signedEq a.signed b.signed && Nat.beq a.size.raw b.size.raw
private theorem gcLoops_intTyEq_sound {a b : IntType} (h : gcLoops_intTyEq a b = true) : a = b := by
  rcases a with ⟨sa, ⟨ra⟩⟩; rcases b with ⟨sb, ⟨rb⟩⟩; dsimp only [gcLoops_intTyEq] at h
  obtain ⟨hs, hr⟩ := (Bool.and_eq_true _ _).mp h; rw [gcLoops_signedEq_sound hs, Nat.beq_eq.mp hr]

private def gcLoops_mutEq : Mutability → Mutability → Bool | .Mutable, .Mutable | .Immutable, .Immutable => true | _, _ => false
private theorem gcLoops_mutEq_sound {a b : Mutability} (h : gcLoops_mutEq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private def gcLoops_natListEq : List Nat → List Nat → Bool
  | [], [] => true | x :: xs, y :: ys => Nat.beq x y && gcLoops_natListEq xs ys | _, _ => false

private theorem gcLoops_natListEq_sound : ∀ {xs ys : List Nat}, gcLoops_natListEq xs ys = true → xs = ys
  | [], [], _ => rfl | _ :: _, [], h => by cases h | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by
    obtain ⟨hxy, hrest⟩ := (Bool.and_eq_true _ _).mp h; rw [Nat.beq_eq.mp hxy, gcLoops_natListEq_sound hrest]

private def gcLoops_isSomePolyTy : Option PolyTyDef → PolyTyDef → Bool
  | some (.Int a), .Int b => gcLoops_intTyEq a b
  | some .Bool, .Bool => true
  | some (.Ref m1 p1), .Ref m2 p2 => gcLoops_mutEq m1 m2 && Nat.beq p1 p2
  | some (.Array e1 (.Var d1 i1)), .Array e2 (.Var d2 i2) => Nat.beq e1 e2 && Nat.beq d1 d2 && Nat.beq i1 i2
  | some (.Adt id1 t1 [] tr1), .Adt id2 t2 [] tr2 => Nat.beq id1 id2 && gcLoops_natListEq t1 t2 && gcLoops_natListEq tr1 tr2
  | _, _ => false

private theorem gcLoops_isSomePolyTy_sound {x : Option PolyTyDef} {d : PolyTyDef}
    (h : gcLoops_isSomePolyTy x d = true) : x = some d := by
  cases x with
  | none => cases h
  | some a =>
    cases a with
    | Int i1 => cases d with | Int _ => exact congrArg (some ∘ PolyTyDef.Int) (gcLoops_intTyEq_sound h) | _ => cases h
    | Bool => cases d with | Bool => rfl | _ => cases h
    | Ref m1 p1 =>
      cases d with
      | Ref _ _ => obtain ⟨hm, hp⟩ := (Bool.and_eq_true _ _).mp h; rw [gcLoops_mutEq_sound hm, Nat.beq_eq.mp hp]
      | _ => cases h
    | Array e1 c1 =>
      cases c1 with
      | Var d1 i1 =>
        cases d with
        | Array e2 c2 =>
          cases c2 with
          | Var _ _ =>
            obtain ⟨hed, hi⟩ := (Bool.and_eq_true _ _).mp h; obtain ⟨he, hd⟩ := (Bool.and_eq_true _ _).mp hed
            rw [Nat.beq_eq.mp he, Nat.beq_eq.mp hd, Nat.beq_eq.mp hi]
          | _ => cases h
        | _ => cases h
      | _ => cases d <;> cases h
    | Adt i1 t1 c1 tr1 =>
      cases c1 with
      | nil =>
        cases d with
        | Adt i2 t2 c2 tr2 =>
          cases c2 with
          | nil =>
            obtain ⟨hit, htr⟩ := (Bool.and_eq_true _ _).mp h; obtain ⟨hi, ht⟩ := (Bool.and_eq_true _ _).mp hit
            rw [Nat.beq_eq.mp hi, gcLoops_natListEq_sound ht, gcLoops_natListEq_sound htr]
          | cons _ _ => cases h
        | _ => cases h
      | cons _ _ => cases d <;> cases h
    | _ => cases d <;> cases h

private theorem gcLoops_getPolyTy?_of_toList {b : PolyBundle}
    (hb_pt : b.polyTypes = containersBundle.polyTypes) {id : PolyTyId} {d : PolyTyDef}
    (h : gcLoops_isSomePolyTy containersBundle.polyTypes.toList[id]? d = true) :
    getPolyTy? b id = .ok d := by
  have ha : b.polyTypes[id]? = some d := by
    rw [hb_pt, ← Array.getElem?_toList]; exact gcLoops_isSomePolyTy_sound h
  obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp ha
  unfold getPolyTy?; simp only [hlt, ↓reduceDIte, hget]; rfl

private theorem gcLoops_mem_of_contains {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α}
    (h : l.contains x = true) : x ∈ l :=
  List.contains_iff_mem.mp h

local macro "gc_cbv" : tactic => `(tactic| (
  try dsimp only [AstFunCtx.mfn, AstFunCtx.sb, AstFunCtx.krate, AstFunCtx.ptrSize, AstFunCtx.tbl]
  first
  | (gc_kernel_cbv; done)
  | (apply beq_iff_eq.mp; gc_kernel_cbv; done)
  | (apply gcLoops_optBbEq_sound; gc_kernel_cbv; done)
  | (apply gcLoops_optFnNameEq_sound; gc_kernel_cbv; done)
  | (apply gcLoops_mem_of_contains; gc_kernel_cbv; done)))

/-! ## Section 1: `NonZeroU64`, Niche-Optimized `Option<NonZeroU64>`, & `slice::len` Stdlib Callees -/

section StdlibCalleeSpecs

private theorem gcLoops_lfn_spec_of_live_fn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF)
    (P : SpecList (MrValue × MiniRust.Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hpre : ∀ γt args, spec.Pre γt args = P args) (hpost : ∀ γt rv, spec.Post γt rv = Q rv) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre] Hret Hargs Hdst [Hpool Hcont]
  · ipureintro; exact hp
  · rw [← hpre γt args]; iexact Hpre
  · iintro %rv %cth %hjmp Hpost Hpts
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · dsimp only; rw [hpost γt rv]; iframe Hpost Hpool

def gcNonZeroPrimU64Ty : MiniRust.Ty := .PatternedPrim gcU64Ty (.PatternedInt [(0, 1)])
def gcNonZeroInnerU64Ty : MiniRust.Ty :=
  .Tuple [({ raw := 0 }, gcNonZeroPrimU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none
def nonZeroU64Val (n : UInt64) : MrValue := .Tuple [.Tuple [.Int (Int.ofNat n.toNat)]]
def optNonZeroU64Val (n : UInt64) : MrValue :=
  if n = 0 then .Variant 0 (.Tuple []) else .Variant 1 (.Tuple [nonZeroU64Val n])

@[simp] theorem optNonZeroU64Val_zero : optNonZeroU64Val 0 = .Variant 0 (.Tuple []) := rfl
theorem optNonZeroU64Val_of_ne_zero {n : UInt64} (hn : n ≠ 0) :
    optNonZeroU64Val n = .Variant 1 (.Tuple [nonZeroU64Val n]) := by unfold optNonZeroU64Val; simp [hn]
theorem gcNonZeroU64Ty_eq : gcNonZeroU64Ty =
    .Tuple [({ raw := 0 }, gcNonZeroInnerU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none := rfl
theorem gc_nonZeroU64_layout : gcNonZeroU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by gc_cbv
theorem gc_optNonZeroU64_layout : gcOptNonZeroU64Ty.layout? X86_64 = some (.Sized gcSz8 gcAl8) := by gc_cbv
theorem gc_nonZeroU64_noSafePtrs : gcNonZeroU64Ty.hasNoSafePtrs = true := by rw [gcNonZeroU64Ty_eq]; cbv
theorem gc_nonZeroU64_wf (prog : Program) : gcNonZeroU64Ty.Wf X86_64 prog := by
  rw [gcNonZeroU64Ty_eq]; unfold MiniRust.Ty.Wf gcNonZeroInnerU64Ty gcNonZeroPrimU64Ty gcU64Ty gcU64Int; cbv
theorem gc_optNonZeroU64_wf : gcOptNonZeroU64Ty.Wf X86_64 containersMonoProg := by
  have hfn : containersMonoProg.functions.get mainName = some mainMfn :=
    gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hloc6 : mainMfn.locals.get ⟨mkName 6⟩ = some gcOptNonZeroU64Ty := gcLoops_opt_getD (d := gcUnitTy) (by gc_kernel_cbv)
  exact (Function.wf_locals_get (function_wf_of_initOk containersMonoProg_initOk hfn).1 hloc6).1

private theorem gcLoops_niche_false_of_ne_zero {n : UInt64} (hn : n ≠ 0) :
    ([(0, 1)] : List (Int × Int)).any (fun (s, e) => decide (s ≤ Int.ofNat n.toNat) && decide (Int.ofNat n.toNat < e)) = false := by
  have hpos : 0 < n.toNat := Nat.pos_of_ne_zero fun h0 => hn (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; right; omega
private theorem gcLoops_u64_valueValid (prog : Program) (n : UInt64) :
    ValueValid X86_64 prog (.Int (Int.ofNat n.toNat) : MrValue) gcU64Ty := by
  rw [ValueValid.eq_def]; exact gc_u64_canRepresent_uint64 n
private theorem gcLoops_nonZeroU64_valueValid (prog : Program) {n : UInt64} (hn : n ≠ 0) :
    ValueValid X86_64 prog (nonZeroU64Val n) gcNonZeroU64Ty := by
  rw [gcNonZeroU64Ty_eq]; unfold nonZeroU64Val gcNonZeroInnerU64Ty gcNonZeroPrimU64Ty
  rw [ValueValid.eq_def]; dsimp only; rw [TupleFieldsValid.eq_def]; dsimp only
  refine ⟨?_, by rw [TupleFieldsValid.eq_def]; trivial⟩
  rw [ValueValid.eq_def]; dsimp only; rw [TupleFieldsValid.eq_def]; dsimp only
  refine ⟨?_, by rw [TupleFieldsValid.eq_def]; trivial⟩
  rw [ValueValid.eq_def]; exact ⟨gcLoops_u64_valueValid prog n, gcLoops_niche_false_of_ne_zero hn⟩

theorem nonZeroU64_val_valid {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] (env : GlobalEnv (BasicMem X86_64)) {n : UInt64} (hn : n ≠ 0) :
    ⊢@{IProp GF} val_valid X86_64 env (nonZeroU64Val n) gcNonZeroU64Ty := by
  rw [gcNonZeroU64Ty_eq]; unfold nonZeroU64Val gcNonZeroInnerU64Ty gcNonZeroPrimU64Ty
  rw [val_valid.eq_def]; dsimp only; isplitr; { ipureintro; rfl }; rw [tuple_fields_valid.eq_def]; dsimp only
  isplitr
  · rw [val_valid.eq_def]; dsimp only; isplitr; { ipureintro; rfl }; rw [tuple_fields_valid.eq_def]; dsimp only
    isplitr
    · rw [val_valid.eq_def]; dsimp only; isplitr
      · rw [val_valid.eq_def]; dsimp only [gcU64Ty]; ipureintro; exact gc_u64_canRepresent_uint64 n
      · ipureintro; exact gcLoops_niche_false_of_ne_zero hn
    · rw [tuple_fields_valid.eq_def]; itrivial
  · rw [tuple_fields_valid.eq_def]; itrivial

private noncomputable def gcOptNzVariants : SpecMap Int Variant := match gcOptNonZeroU64Ty with | .Enum vs _ _ _ _ => vs | _ => SpecMap.empty
private noncomputable def gcOptNzDiscrTy : IntType := match gcOptNonZeroU64Ty with | .Enum _ dt _ _ _ => dt | _ => gcI64Int
private noncomputable def gcOptNzDisc : Discriminator := match gcOptNonZeroU64Ty with | .Enum _ _ d _ _ => d | _ => .Invalid
private theorem gcOptNonZeroU64Ty_enum_eq : gcOptNonZeroU64Ty = .Enum gcOptNzVariants gcOptNzDiscrTy gcOptNzDisc gcSz8 gcAl8 := rfl
private noncomputable def gcOptNzVar0 : Variant := (gcOptNzVariants.get 0).getD { ty := gcUnitTy, tagger := SpecMap.empty }
private noncomputable def gcOptNzVar1 : Variant := (gcOptNzVariants.get 1).getD { ty := gcUnitTy, tagger := SpecMap.empty }
private theorem gcOptNzVariants_get0 : gcOptNzVariants.get 0 = some gcOptNzVar0 := rfl
private theorem gcOptNzVariants_get1 : gcOptNzVariants.get 1 = some gcOptNzVar1 := rfl
private theorem gcOptNzVar0_ty_eq : gcOptNzVar0.ty = .Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none := rfl
private theorem gcOptNzVar1_ty_eq : gcOptNzVar1.ty =
    .Tuple [({ raw := 0 }, gcNonZeroU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none := rfl
private theorem gcOptNzVar1_tagger_empty : gcOptNzVar1.tagger.entries = [] := rfl

theorem gc_optNonZeroU64_noSafePtrs : gcOptNonZeroU64Ty.hasNoSafePtrs = true := by
  have hvs : gcOptNzVariants = ⟨[(0, gcOptNzVar0), (1, gcOptNzVar1)]⟩ := rfl
  have hv0 : gcOptNzVar0 = { ty := .Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none, tagger := gcOptNzVar0.tagger } := rfl
  have hv1 : gcOptNzVar1 = { ty := .Tuple [({ raw := 0 }, gcNonZeroU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none, tagger := gcOptNzVar1.tagger } := rfl
  rw [gcOptNonZeroU64Ty_enum_eq, hvs, hv0, hv1, MiniRust.Ty.hasNoSafePtrs.eq_def]; dsimp only
  have h0 : (MiniRust.Ty.Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none).hasNoSafePtrs = true := by cbv
  have h1 : (MiniRust.Ty.Tuple [({ raw := 0 }, gcNonZeroU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none).hasNoSafePtrs = true := by rw [gcNonZeroU64Ty_eq]; cbv
  rw [MiniRust.Ty.hasNoSafePtrsVariants.eq_def]; dsimp only
  rw [MiniRust.Ty.hasNoSafePtrsVariants.eq_def]; dsimp only
  rw [MiniRust.Ty.hasNoSafePtrsVariants.eq_def]; dsimp only; rw [h0, h1]; rfl

private theorem gcLoops_optNonZeroU64_valueValid (n : UInt64) :
    ValueValid X86_64 containersMonoProg (optNonZeroU64Val n) gcOptNonZeroU64Ty := by
  rw [gcOptNonZeroU64Ty_enum_eq]; by_cases hn : n = 0
  · subst hn; rw [optNonZeroU64Val_zero, ValueValid.eq_def]; dsimp only
    split
    · next hvar => rw [gcOptNzVariants_get0] at hvar; cases hvar
    · next vty0 _ hvar =>
      rw [gcOptNzVariants_get0] at hvar; injection hvar with hv0
      have hty0 : vty0 = .Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none :=
        (congrArg Variant.ty hv0).symm.trans gcOptNzVar0_ty_eq
      subst hty0; rw [ValueValid.eq_def]; dsimp only; rw [TupleFieldsValid.eq_def]; trivial
  · rw [optNonZeroU64Val_of_ne_zero hn, ValueValid.eq_def]; dsimp only
    split
    · next hvar => rw [gcOptNzVariants_get1] at hvar; cases hvar
    · next vty1 _ hvar =>
      rw [gcOptNzVariants_get1] at hvar; injection hvar with hv1
      have hty1 : vty1 = .Tuple [({ raw := 0 }, gcNonZeroU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none :=
        (congrArg Variant.ty hv1).symm.trans gcOptNzVar1_ty_eq
      subst hty1; rw [ValueValid.eq_def]; dsimp only; rw [TupleFieldsValid.eq_def]; dsimp only
      exact ⟨gcLoops_nonZeroU64_valueValid containersMonoProg hn, by rw [TupleFieldsValid.eq_def]; trivial⟩

theorem optNonZeroU64_val_valid {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] (env : GlobalEnv (BasicMem X86_64)) (n : UInt64) :
    ⊢@{IProp GF} val_valid X86_64 env (optNonZeroU64Val n) gcOptNonZeroU64Ty := by
  rw [gcOptNonZeroU64Ty_enum_eq]; by_cases hn : n = 0
  · subst hn; rw [optNonZeroU64Val_zero, val_valid.eq_def]; dsimp only
    split
    · next hvar => rw [gcOptNzVariants_get0] at hvar; cases hvar
    · next vty0 _ hvar =>
      rw [gcOptNzVariants_get0] at hvar; injection hvar with hv0
      have hty0 : vty0 = .Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none :=
        (congrArg Variant.ty hv0).symm.trans gcOptNzVar0_ty_eq
      subst hty0; rw [val_valid.eq_def]; dsimp only; isplitr; { ipureintro; rfl }; rw [tuple_fields_valid.eq_def]; itrivial
  · rw [optNonZeroU64Val_of_ne_zero hn, val_valid.eq_def]; dsimp only
    split
    · next hvar => rw [gcOptNzVariants_get1] at hvar; cases hvar
    · next vty1 _ hvar =>
      rw [gcOptNzVariants_get1] at hvar; injection hvar with hv1
      have hty1 : vty1 = .Tuple [({ raw := 0 }, gcNonZeroU64Ty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none :=
        (congrArg Variant.ty hv1).symm.trans gcOptNzVar1_ty_eq
      subst hty1; rw [val_valid.eq_def]; dsimp only; isplitr; { ipureintro; rfl }
      rw [tuple_fields_valid.eq_def]; dsimp only; isplitr; { iapply (nonZeroU64_val_valid env hn) }; rw [tuple_fields_valid.eq_def]; itrivial

private theorem gcLoops_encode_1tuple_8
    {fty : MiniRust.Ty} {v : MrValue} {bs : List (AbstractByte (BasicProvenance Unit))}
    (hbs_len : bs.length = 8) (henc : fty.encode X86_64 v = .ret bs) :
    (MiniRust.Ty.Tuple [({ raw := 0 }, fty)] { «end» := gcSz8, align := gcAl8, packed_align := none } none).encode X86_64 (.Tuple [v]) = .ret bs := by
  have hw := writeSubsliceAtIndexM_eq_ret (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) bs 0 (by decide) (by simp [hbs_len])
  have hwb : SpecList.writeSubsliceAtIndexM (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) 0 bs = .ret bs := by rw [hw]; simp [hbs_len]
  unfold MiniRust.Ty.encode; dsimp only [TupleHeadLayout.headSizeAndAlign, gcSz8, Size.bytesNat]
  rw [show (assertM (none : Option MiniRust.Ty).isNone "encode of Type::Tuple with unsized field") = .ret () from rfl]
  rw [show (assertM (SpecList.len [v] == SpecList.len [(({ raw := 0 } : Offset), fty)]) "encode of Type::Tuple: values/fields length mismatch") = .ret () from rfl]
  rw [show ({ raw := 8 } : Size).alignTo gcAl8 = { raw := 8 } by decide]
  simp only [MiniRust.Ty.encodeTupleFields, henc, Size.bytes, Bind.bind, Specr.ITree.bind, Pure.pure]
  change (SpecList.writeSubsliceAtIndexM (List.replicate 8 AbstractByte.Uninit) 0 bs).bind (fun bytes' => ITree.pure bytes') = .ret bs
  rw [hwb]; rfl

private theorem gcLoops_nonZeroU64_encode_eq (n : UInt64) {bs : List (AbstractByte (BasicProvenance Unit))}
    (hbs_len : bs.length = 8) (henc : gcU64Ty.encode X86_64 (.Int (Int.ofNat n.toNat)) = .ret bs) :
    gcNonZeroU64Ty.encode X86_64 (nonZeroU64Val n) = .ret bs := by
  rw [gcNonZeroU64Ty_eq]; apply gcLoops_encode_1tuple_8 hbs_len
  apply gcLoops_encode_1tuple_8 hbs_len; unfold gcNonZeroPrimU64Ty MiniRust.Ty.encode; exact henc

private theorem gcLoops_optNonZeroU64_some_encode_eq {n : UInt64} {bs : List (AbstractByte (BasicProvenance Unit))}
    (hbs_len : bs.length = 8) (henc : gcU64Ty.encode X86_64 (.Int (Int.ofNat n.toNat)) = .ret bs) :
    gcOptNonZeroU64Ty.encode X86_64 (.Variant 1 (.Tuple [nonZeroU64Val n])) = .ret bs := by
  have henc_var1 : gcOptNzVar1.ty.encode X86_64 (.Tuple [nonZeroU64Val n]) = .ret bs := by
    rw [gcOptNzVar1_ty_eq]; exact gcLoops_encode_1tuple_8 hbs_len (gcLoops_nonZeroU64_encode_eq n hbs_len henc)
  rw [gcOptNonZeroU64Ty_enum_eq, MiniRust.Ty.encode.eq_def]; dsimp only
  split
  · next hvar => rw [gcOptNzVariants_get1] at hvar; cases hvar
  · next vty1 vtag1 hvar =>
    rw [gcOptNzVariants_get1] at hvar; injection hvar with hv1
    have hty1 : vty1 = gcOptNzVar1.ty := (congrArg Variant.ty hv1).symm
    have htag1 : vtag1.entries = [] := (congrArg (fun v => v.tagger.entries) hv1).symm.trans gcOptNzVar1_tagger_empty
    subst hty1; rw [henc_var1]; unfold encodeDiscriminant; rw [htag1]; rfl

private theorem gcLoops_u64_zero_encode_decode_opt :
    ∃ bs : List (AbstractByte (BasicProvenance Unit)),
      gcU64Ty.encode X86_64 (.Int 0) = .ret bs ∧
      OptionT.run (@MiniRust.Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd gcOptNonZeroU64Ty bs) =
        .ret (some (.Variant 0 (.Tuple []))) := by
  let bs0 : List (AbstractByte (BasicProvenance Unit)) := List.replicate 8 (.Init 0 none)
  have henc_u : gcU64Ty.encode X86_64 (.Int 0) = .ret bs0 := by cbv
  have henc_opt : gcOptNonZeroU64Ty.encode X86_64 (optNonZeroU64Val 0) = .ret bs0 := by
    rw [gcOptNonZeroU64Ty_enum_eq, optNonZeroU64Val_zero, MiniRust.Ty.encode.eq_def]; dsimp only
    split
    · next hvar => rw [gcOptNzVariants_get0] at hvar; cases hvar
    · next vty0 vtag0 hvar =>
      rw [gcOptNzVariants_get0] at hvar; injection hvar with hv0
      have hty0 : vty0 = .Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none :=
        (congrArg Variant.ty hv0).symm.trans gcOptNzVar0_ty_eq
      have htag0 : vtag0 = gcOptNzVar0.tagger := (congrArg Variant.tagger hv0).symm
      subst hty0 htag0
      have henc0 : (MiniRust.Ty.Tuple [] { «end» := gcSz8, align := gcAl8, packed_align := none } none).encode X86_64 (.Tuple [] : MrValue) =
          .ret (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) := by cbv
      rw [henc0]; rfl
  exact ⟨bs0, henc_u, MiniRust.Ty.decode_encode_roundtrip_ret (T := X86_64) (Prov := BasicProvenance Unit)
    containersMonoProg gcOptNonZeroU64Ty (optNonZeroU64Val 0) bs0
    gc_optNonZeroU64_wf (gcLoops_optNonZeroU64_valueValid 0) ((runPanic_eq_ok_iff _ _).mpr henc_opt)⟩

private theorem gcLoops_u64_to_optNonZero_bytes (n : UInt64) :
    ∃ bs : List (AbstractByte (BasicProvenance Unit)),
      gcU64Ty.encode X86_64 (.Int (Int.ofNat n.toNat)) = .ret bs ∧
      OptionT.run (@MiniRust.Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd gcOptNonZeroU64Ty bs) =
        .ret (some (optNonZeroU64Val n)) := by
  by_cases hn : n = 0
  · subst hn; simpa using gcLoops_u64_zero_encode_decode_opt
  · obtain ⟨bs, henc_u⟩ := ty_encode_exists X86_64 containers_widePtrWf containersMonoProg gcU64Ty
      (.Int (Int.ofNat n.toNat)) (gc_u64_wf _) (gcLoops_u64_valueValid _ n)
    have hbs_len := MiniRust.Ty.encode_length containersMonoProg gcU64Ty (.Int (Int.ofNat n.toNat)) bs gcSz8 gcAl8
      (gc_u64_wf _) gc_u64_layout ((runPanic_eq_ok_iff _ _).mpr henc_u)
    have henc_opt : gcOptNonZeroU64Ty.encode X86_64 (optNonZeroU64Val n) = .ret bs := by
      rw [optNonZeroU64Val_of_ne_zero hn]; exact gcLoops_optNonZeroU64_some_encode_eq hbs_len henc_u
    exact ⟨bs, henc_u, MiniRust.Ty.decode_encode_roundtrip_ret (T := X86_64) (Prov := BasicProvenance Unit) containersMonoProg
      gcOptNonZeroU64Ty (optNonZeroU64Val n) bs gc_optNonZeroU64_wf (gcLoops_optNonZeroU64_valueValid n) ((runPanic_eq_ok_iff _ _).mpr henc_opt)⟩

private theorem gcLoops_nonZero_to_u64_bytes (n : UInt64) :
    ∃ bs : List (AbstractByte (BasicProvenance Unit)),
      gcNonZeroU64Ty.encode X86_64 (nonZeroU64Val n) = .ret bs ∧
      OptionT.run (@MiniRust.Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd gcU64Ty bs) =
        .ret (some (.Int (Int.ofNat n.toNat))) := by
  obtain ⟨bs, henc_u⟩ := ty_encode_exists X86_64 containers_widePtrWf containersMonoProg gcU64Ty
    (.Int (Int.ofNat n.toNat)) (gc_u64_wf _) (gcLoops_u64_valueValid _ n)
  have hbs_len := MiniRust.Ty.encode_length containersMonoProg gcU64Ty (.Int (Int.ofNat n.toNat)) bs gcSz8 gcAl8
    (gc_u64_wf _) gc_u64_layout ((runPanic_eq_ok_iff _ _).mpr henc_u)
  exact ⟨bs, gcLoops_nonZeroU64_encode_eq n hbs_len henc_u,
    MiniRust.Ty.decode_encode_roundtrip_ret (T := X86_64) (Prov := BasicProvenance Unit) containersMonoProg gcU64Ty
      (.Int (Int.ofNat n.toNat)) bs (gc_u64_wf _) (gcLoops_u64_valueValid _ n) ((runPanic_eq_ok_iff _ _).mpr henc_u)⟩

/-- Specification for `NonZeroU64::new(n)` (`nonZeroNewMfn`), handling both `n = 0` (`None`) and `n ≠ 0` (`Some`). -/
def nonZeroNewSpec {GF : BundledGFunctors} (n : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(.Int (Int.ofNat n.toNat), gcU64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = optNonZeroU64Val n⌝)

private def gcDummyBb : BasicBlock := { statements := [], terminator := .Return, kind := .Regular }
private def gcLoops_fnNameEq (a b : FnName) : Bool := a.raw.raw == b.raw.raw
private theorem gcLoops_fnNameEq_sound {a b : FnName} (h : gcLoops_fnNameEq a b = true) : a = b := by
  rcases a with ⟨⟨a⟩⟩; rcases b with ⟨⟨b⟩⟩; exact congrArg (fun x => FnName.mk (Name.mk x)) (beq_iff_eq.mp h)
private noncomputable def gcFastMfn (k : Nat) : Function :=
  (containersMonoProg.functions.get ⟨mkName k⟩).getD (makeStartFunction ⟨mkName 0⟩)
private theorem gcLoops_stdlibNames_eq :
    gcLoops_fnNameEq nonZeroNewName ⟨mkName 2⟩ = true ∧ gcLoops_fnNameEq optUnwrapNzName ⟨mkName 3⟩ = true ∧
    gcLoops_fnNameEq nonZeroGetName ⟨mkName 5⟩ = true ∧ gcLoops_fnNameEq sliceLenName ⟨mkName 22⟩ = true := by
  simpa only [Bool.and_eq_true, and_assoc] using (by gc_kernel_cbv :
    (gcLoops_fnNameEq nonZeroNewName ⟨mkName 2⟩ && (gcLoops_fnNameEq optUnwrapNzName ⟨mkName 3⟩ &&
     (gcLoops_fnNameEq nonZeroGetName ⟨mkName 5⟩ && gcLoops_fnNameEq sliceLenName ⟨mkName 22⟩))) = true)
private theorem nonZeroNewMfn_fast : nonZeroNewMfn = gcFastMfn 2 := by
  unfold nonZeroNewMfn; rw [gcLoops_fnNameEq_sound gcLoops_stdlibNames_eq.1]; rfl
private theorem optUnwrapNzMfn_fast : optUnwrapNzMfn = gcFastMfn 3 := by
  unfold optUnwrapNzMfn; rw [gcLoops_fnNameEq_sound gcLoops_stdlibNames_eq.2.1]; rfl
private theorem nonZeroGetMfn_fast : nonZeroGetMfn = gcFastMfn 5 := by
  unfold nonZeroGetMfn; rw [gcLoops_fnNameEq_sound gcLoops_stdlibNames_eq.2.2.1]; rfl
private theorem sliceLenMfn_fast : sliceLenMfn = gcFastMfn 22 := by
  unfold sliceLenMfn; rw [gcLoops_fnNameEq_sound gcLoops_stdlibNames_eq.2.2.2]; rfl

private noncomputable def nonZeroNewRetag : Bool :=
  (((gcFastMfn 2).blocks.get (gcFastMfn 2).start).getD gcDummyBb).statements.length == 6

theorem nonZeroNewMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF) (n : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost nonZeroNewMfn (nonZeroNewSpec n) := by
  rw [nonZeroNewMfn_fast]
  have hget : containersMonoProg.functions.get ⟨mkName 2⟩ = some (gcFastMfn 2) :=
    gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hwf : (gcFastMfn 2).Wf X86_64 pc.env.prog := hprog ▸ (function_wf_of_initOk containersMonoProg_initOk hget).1
  obtain ⟨bs, henc, hdec⟩ := gcLoops_u64_to_optNonZero_bytes n
  iapply (gcLoops_lfn_spec_of_live_fn_spec pc TermPost (gcFastMfn 2) (nonZeroNewSpec n) _ _ (fun _ _ => rfl) (fun _ _ => rfl))
  exact live_fn_spec_nonZeroU64_new containers_widePtrWf pc.env TermPost (gcFastMfn 2)
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ (gcFastMfn 2).start gcU64Ty gcOptNonZeroU64Ty
    gcSz8 gcAl8 gcAl8 (Int.ofNat n.toNat) (optNonZeroU64Val n) bs nonZeroNewRetag
    hwf (by gc_cbv) (by gc_cbv) rfl (by decide) (by decide) (by gc_cbv) (by gc_cbv) (by gc_cbv)
    gc_u64_layout gc_optNonZeroU64_layout gc_u64_noSafePtrs gc_optNonZeroU64_noSafePtrs
    henc hdec (optNonZeroU64_val_valid pc.env n) (by gc_cbv)

/-- Specification for `Option::<NonZeroU64>::unwrap` (`optUnwrapNzMfn`) on `Some(NonZeroU64(n))` (`n ≠ 0`). -/
def optUnwrapNzSpec {GF : BundledGFunctors} (n : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(optNonZeroU64Val n, gcOptNonZeroU64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = nonZeroU64Val n⌝)

private noncomputable def optUnwrapB0 : BasicBlock := ((gcFastMfn 3).blocks.get (gcFastMfn 3).start).getD gcDummyBb
private noncomputable def optUnwrapCases : SpecMap Int BbName := match optUnwrapB0.terminator with | .Switch _ cs _ => cs | _ => SpecMap.empty
private noncomputable def optUnwrapBUb : BbName := match optUnwrapB0.terminator with | .Switch _ _ fb => fb | _ => ⟨mkName 0⟩
private noncomputable def optUnwrapBSome : BbName := (optUnwrapCases.get 1).getD ⟨mkName 0⟩
private noncomputable def optUnwrapRetag : Bool := (((gcFastMfn 3).blocks.get optUnwrapBSome).getD gcDummyBb).statements.length == 6

theorem optUnwrapNzMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF) (n : UInt64) (hn : n ≠ 0) :
    ⊢@{IProp GF} lfn_spec pc TermPost optUnwrapNzMfn (optUnwrapNzSpec n) := by
  rw [optUnwrapNzMfn_fast]
  have hget : containersMonoProg.functions.get ⟨mkName 3⟩ = some (gcFastMfn 3) :=
    gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hwf : (gcFastMfn 3).Wf X86_64 pc.env.prog := hprog ▸ (function_wf_of_initOk containersMonoProg_initOk hget).1
  iapply (gcLoops_lfn_spec_of_live_fn_spec pc TermPost (gcFastMfn 3) (optUnwrapNzSpec n)
    (fun args => iprop(⌜args = [(.Variant 1 (.Tuple [nonZeroU64Val n]), .Enum gcOptNzVariants gcOptNzDiscrTy gcOptNzDisc gcSz8 gcAl8)]⌝))
    (fun rv => iprop(⌜rv = nonZeroU64Val n⌝))
    (fun _ args => by dsimp only [optUnwrapNzSpec]; exact congrArg (fun p => iprop(⌜args = [p]⌝)) (Prod.ext (optNonZeroU64Val_of_ne_zero hn) gcOptNonZeroU64Ty_enum_eq.symm))
    (fun _ _ => rfl))
  exact live_fn_spec_option_unwrap containers_widePtrWf pc.env TermPost (gcFastMfn 3)
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 3⟩ (gcFastMfn 3).start optUnwrapBSome optUnwrapBUb
    optUnwrapCases gcOptNzVariants gcOptNzDiscrTy gcOptNzDisc gcSz8 gcSz8 gcSz8 gcAl8 gcAl8 gcAl8
    gcOptNzVar1 { «end» := gcSz8, align := gcAl8, packed_align := none } { raw := 0 } gcNonZeroU64Ty
    1 (nonZeroU64Val n) optUnwrapRetag hwf (by gc_cbv) (by gc_cbv) rfl ⟨by decide, by decide, by decide, by decide, by decide⟩ (by gc_cbv)
    (gcOptNonZeroU64Ty_enum_eq ▸ (show (gcFastMfn 3).locals.get ⟨mkName 1⟩ = some gcOptNonZeroU64Ty by gc_cbv)) (by gc_cbv) (by gc_cbv)
    (gcOptNonZeroU64Ty_enum_eq ▸ gc_optNonZeroU64_noSafePtrs) gc_nonZeroU64_noSafePtrs
    gc_optNonZeroU64_layout gc_nonZeroU64_layout gcOptNzVariants_get1 gcOptNzVar1_tagger_empty gcOptNzVar1_ty_eq
    (Nat.zero_le _) (by decide) (by decide) (fun addr h => by simpa [Size.bytes] using h)
    (by gc_cbv) (by gc_cbv) (beq_iff_eq.mp (by gc_kernel_cbv)) (by gc_cbv)

/-- Specification for `NonZeroU64::get(nz)` (`nonZeroGetMfn`). -/
def nonZeroGetSpec {GF : BundledGFunctors} (n : UInt64) : LFnSpec GF where
  Pre := fun _ args => iprop(⌜args = [(nonZeroU64Val n, gcNonZeroU64Ty)]⌝)
  Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat n.toNat)⌝)

private noncomputable def nonZeroGetRetag : Bool := (((gcFastMfn 5).blocks.get (gcFastMfn 5).start).getD gcDummyBb).statements.length == 6

theorem nonZeroGetMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF) (n : UInt64) :
    ⊢@{IProp GF} lfn_spec pc TermPost nonZeroGetMfn (nonZeroGetSpec n) := by
  rw [nonZeroGetMfn_fast]
  have hget : containersMonoProg.functions.get ⟨mkName 5⟩ = some (gcFastMfn 5) :=
    gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hwf : (gcFastMfn 5).Wf X86_64 pc.env.prog := hprog ▸ (function_wf_of_initOk containersMonoProg_initOk hget).1
  obtain ⟨bs, henc, hdec⟩ := gcLoops_nonZero_to_u64_bytes n
  iapply (gcLoops_lfn_spec_of_live_fn_spec pc TermPost (gcFastMfn 5) (nonZeroGetSpec n) _ _ (fun _ _ => rfl) (fun _ _ => rfl))
  exact live_fn_spec_nonZeroU64_get containers_widePtrWf pc.env TermPost (gcFastMfn 5)
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ (gcFastMfn 5).start gcNonZeroU64Ty gcU64Ty gcSz8 gcAl8 gcAl8 (nonZeroU64Val n) (Int.ofNat n.toNat) bs nonZeroGetRetag
    hwf (by gc_cbv) (by gc_cbv) rfl (by decide) (by decide) (by gc_cbv) (by gc_cbv) (by gc_cbv)
    gc_nonZeroU64_layout gc_u64_layout gc_nonZeroU64_noSafePtrs gc_u64_noSafePtrs henc hdec (gc_u64_val_valid pc.env n) (by gc_cbv)

/-- Specification for `core::slice::<impl [u64]>::len` (`sliceLenMfn`) over `live_typed_slice_pts`. -/
def sliceLenSpec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (pc : ProgCtx X86_64) (dq : DFrac) (thinPtr : MrThinPtr) (vals : List MrValue) : LFnSpec GF where
  Pre := fun _ args =>
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length))); let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜args = [(.Ptr widePtr, gcRefShrSliceU64Ty)]⌝ ∗ live_typed_slice_pts X86_64 pc.env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)
  Post := fun _ rv =>
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length))); let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜rv = .Int (Int.ofNat vals.length)⌝ ∗ live_typed_slice_pts X86_64 pc.env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)

private noncomputable def sliceLenB0 : BasicBlock := ((gcFastMfn 22).blocks.get (gcFastMfn 22).start).getD gcDummyBb
private noncomputable def sliceMetaName : FnName := match sliceLenB0.terminator with | .Call (.Constant (.FnPointer nm) _) _ _ _ _ _ => nm | _ => ⟨mkName 0⟩
private noncomputable def sliceMetaMfn : Function := (containersMonoProg.functions.get sliceMetaName).getD (makeStartFunction ⟨mkName 0⟩)
private noncomputable def sliceLenB3 : BbName := match sliceLenB0.terminator with | .Call _ _ _ _ (some b3) _ => b3 | _ => ⟨mkName 0⟩
private noncomputable def sliceLenBu : Option BbName := match sliceLenB0.terminator with | .Call _ _ _ _ _ bu => bu | _ => none
private noncomputable def sliceLenB3Blk : BasicBlock := ((gcFastMfn 22).blocks.get sliceLenB3).getD gcDummyBb
private noncomputable def sliceLenB1 : BbName := match sliceLenB3Blk.terminator with | .Goto b1 => b1 | _ => ⟨mkName 0⟩

theorem sliceLenMfn_lfn_spec {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (thinPtr : MrThinPtr) (vals : List MrValue)
    (haddr : SpecInt.inBounds thinPtr.addr .Unsigned (Target.ptrSize X86_64) = true) (hcnt : gcU64Int.canRepresent (Int.ofNat vals.length) = true) :
    ⊢@{IProp GF} lfn_spec pc TermPost sliceLenMfn (sliceLenSpec pc dq thinPtr vals) := by
  rw [sliceLenMfn_fast]
  have hget_len : containersMonoProg.functions.get ⟨mkName 22⟩ = some (gcFastMfn 22) := gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hget_meta : containersMonoProg.functions.get sliceMetaName = some sliceMetaMfn := gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
  have hwf_len : (gcFastMfn 22).Wf X86_64 pc.env.prog := hprog ▸ (function_wf_of_initOk containersMonoProg_initOk hget_len).1
  have ⟨hwf_meta0, hloc_meta⟩ := function_wf_of_initOk containersMonoProg_initOk hget_meta
  have hwf_meta : sliceMetaMfn.Wf X86_64 pc.env.prog := hprog ▸ hwf_meta0
  obtain ⟨metaPtr, hdom_meta⟩ := hfn_dom sliceMetaName sliceMetaMfn (hprog ▸ hget_meta)
  have hfrom_meta := fnFromPtr_of_fn_ptrs_dom_basicMem pc.env sliceMetaName sliceMetaMfn metaPtr (hprog ▸ hget_meta) hdom_meta.1 hdom_meta.2
  have hb3_cases : sliceLenB3Blk.statements = [] ∨ sliceLenB3Blk.statements = [.Validate (.Local ⟨mkName 0⟩) false] := Or.inl (beq_iff_eq.mp (by gc_kernel_cbv))
  let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length))); let pl : MrPlace := { ptr := widePtr, aligned := true }
  iapply (gcLoops_lfn_spec_of_live_fn_spec pc TermPost (gcFastMfn 22) (sliceLenSpec pc dq thinPtr vals)
    (fun args => iprop(⌜args = [(.Ptr widePtr, .Ptr (.Ref .Immutable gcSliceU64Pointee))]⌝ ∗ live_typed_slice_pts X86_64 pc.env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩))
    (fun rv => iprop(⌜rv = .Int (Int.ofNat vals.length)⌝ ∗ live_typed_slice_pts X86_64 pc.env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩))
    (fun _ _ => rfl) (fun _ _ => rfl))
  iapply (live_fn_spec_slice_len containers_widePtrWf pc.env TermPost (gcFastMfn 22) sliceMetaMfn
    sliceMetaName ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ ⟨mkName 1⟩ (gcFastMfn 22).start sliceLenB1 sliceLenB3
    sliceLenBu sliceLenB3Blk.statements gcSliceU64Pointee gcU64Ty gcSz8 gcAl8 thinPtr dq vals
    hwf_len (by gc_cbv) (by gc_cbv) rfl ⟨by decide, by decide⟩ (by gc_cbv) (by gc_cbv) (by gc_cbv) rfl gc_u64_layout rfl
    (by gc_cbv) (by gc_cbv) hb3_cases (by gc_cbv) metaPtr hdom_meta.1 hfrom_meta hwf_meta hloc_meta (by gc_cbv) (by gc_cbv) (by gc_cbv) (by gc_cbv))
  exact live_fn_spec_ptr_metadata containers_widePtrWf pc.env TermPost sliceMetaMfn
    ⟨mkName 0⟩ ⟨mkName 1⟩ ⟨mkName 2⟩ sliceMetaMfn.start (.Raw .ElementCount)
    thinPtr (Int.ofNat vals.length) hwf_meta (by gc_cbv) (by gc_cbv) rfl ⟨by decide, by decide⟩ (by gc_cbv) (by gc_cbv) (by gc_cbv) rfl rfl haddr hcnt (by gc_cbv)
end StdlibCalleeSpecs

/-! ## Section 2: Reusable `LAstWP` Loop, Indexing, Metadata, & Checked-Add Step Combinators -/
section LoopCombinators
variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

private theorem gcLoops_abi_tup : checkAbiCompatibility gcTupleU64BoolTy gcTupleU64BoolTy = .ret true := by cbv
private theorem gcLoops_abi_u64 : checkAbiCompatibility gcU64Ty gcU64Ty = .ret true := by cbv
private theorem gcLoops_abi_refSlice : checkAbiCompatibility gcRefShrSliceU64Ty gcRefShrSliceU64Ty = .ret true := by cbv

private theorem gcLoops_resolveUsizeOrU64 {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {env : MonoEnv} {intTy : MiniRust.LLBC.Ty} {pt : PolyTyId}
    (hint : intTy = .Scalar (.Integer (.Unsigned .U64)) ∨ intTy = .Scalar (.Integer (.Unsigned .Usize)))
    (hlow : TyLowers krate 8 bundle intTy pt) : resolvePolyTy? X86_64 bundle env pt = .ok gcU64Ty := by
  have hget : getPolyTy? bundle pt = .ok (.Int gcU64Int) := by
    dsimp only [TyLowers, checkTyLowers] at hlow; rw [checkTyLowersAux.eq_def] at hlow; unfold getPolyTy?
    rcases hint with rfl | rfl <;> (
      cases hp : bundle.polyTypes[pt]? with
      | none => simp [hp] at hlow
      | some pd =>
        rw [hp] at hlow
        obtain ⟨hlt, hget_p⟩ := Array.getElem?_eq_some_iff.mp hp
        simp only [hlt, ↓reduceDIte, hget_p]
        cases pd <;> try (cases hlow; done)
        next mit => dsimp only at hlow; rw [beq_iff_eq] at hlow; rw [hlow]; rfl)
  unfold resolvePolyTy? MiniRust.Poly.resolvePoly?; rw [hget]; rfl

private theorem gcLoops_evalRelOp_lt (a b : Nat) :
    @GlobalEnv.evalRelOp (BasicProvenance Unit) .Lt (compare (Int.ofNat a) (Int.ofNat b)) =
      (Value.Bool (decide (a < b)), MiniRust.Ty.Bool) := by
  unfold GlobalEnv.evalRelOp; by_cases hlt : a < b
  · simp [compare, compareOfLessAndEq, Int.ofNat_lt.mpr hlt, hlt]
  · have hge : ¬ (Int.ofNat a < Int.ofNat b) := fun h => hlt (Int.ofNat_lt.mp h)
    simp only [compare, compareOfLessAndEq, hge, ↓reduceIte, hlt, decide_false]
    split <;> rfl

/-- Step `_dst := Const(v : u64/usize)` into an `uninit` local slot. -/
private theorem gcLoops_step_assign_const_u64
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {dst : Nat} {intTy : MiniRust.LLBC.Ty} {it : MiniRust.LLBC.IntegerTy} {v_int : Int}
    (hint : intTy = .Scalar (.Integer (.Unsigned .U64)) ∨ intTy = .Scalar (.Integer (.Unsigned .Usize)))
    (hit : integerTyToMini 8 it = gcU64Int) (v : Nat) (hv : v < 2 ^ 64) (hv_int : v_int = Int.ofNat v)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := intTy }
      (.Use (.Const { kind := .Integer { value := v_int, ty := it }, ty := intTy }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_dst : AllocId) (ba_dst : Address) :
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat v)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign { kind := .Local dst, ty := intTy }
        (.Use (.Const { kind := .Integer { value := v_int, ty := it }, ty := intTy }) true) :: rest) post st) := by
  subst hv_int
  iintro #Hlp_d Hun_d Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by rcases hint with rfl | rfl <;> rfl)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩; rw [hk, hp] at hpl hrl
  have hmD := gc_placeLowers_local hpl; subst hmD; have hmmD := gc_placeInst_local hpi; subst hmmD
  obtain ⟨pt_u, rfl, htyl_u⟩ := gc_opLowers_constInt hrl; rw [hit] at hvi
  have hmmR := gc_valueInst_constInt (gcLoops_resolveUsizeOrU64 hint htyl_u) rfl hvi; subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := F) st.th (Int.ofNat v) (.Int gcU64Int) $$ []; · itrivial
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hc
  iintro %vc %tyc ⟨%hvc, %htyc⟩; subst hvc htyc
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }
  isplitr; { rw [val_valid.eq_def]; dsimp only [gcU64Ty]; ipureintro; exact gc_u64_canRepresent_of_lt hv }
  rcases hint with rfl | rfl <;> (
    rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate _)) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d %st' %hsr')

/-- Step `_dst := Copy(_src)` on `u64`/`usize` into an `uninit` local slot. -/
private theorem gcLoops_step_copy_u64
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {dst src : Nat} {intTy : MiniRust.LLBC.Ty}
    (hint : intTy = .Scalar (.Integer (.Unsigned .U64)) ∨ intTy = .Scalar (.Integer (.Unsigned .Usize)))
    (v : Nat) (hv : v < 2 ^ 64) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := intTy } (.Use (.Copy { kind := .Local src, ty := intTy }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_dst id_src : AllocId) (ba_dst ba_src : Address) :
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr src id_src ba_src gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat v)) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat v)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat v)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign { kind := .Local dst, ty := intTy } (.Use (.Copy { kind := .Local src, ty := intTy }) true) :: rest) post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl (by rcases hint with rfl | rfl <;> rfl)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩; rw [hk, hp] at hpl hrl
  have hmD := gc_placeLowers_local hpl; subst hmD; have hmmD := gc_placeInst_local hpi; subst hmmD
  have hmR := gc_opLowers_copyLocal hrl; subst hmR; have hmmR := gc_valueInst_loadLocal hvi; subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    (F := F) st.th fr src id_src ba_src gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat v)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s Hp_s
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hlv_s
  iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s⟩; subst hvs htys
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }
  isplitr; { rw [val_valid.eq_def]; dsimp only [gcU64Ty]; ipureintro; exact gc_u64_canRepresent_of_lt hv }
  rcases hint with rfl | rfl <;> (
    rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate _)) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s %st' %hsr')

/-- Step `_dst := (Move/Copy _src) < Const(.Var 0 0)` (`usize -> bool`), used in `array_sum<N>`. -/
private theorem gcLoops_step_lt_constVar
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {N : Nat} (hc0 : ctx.κ.monoEnv.constArgs[0]? = some (Int.ofNat N))
    {dst src : Nat} {op1 : MiniRust.LLBC.Operand}
    (hop1 : op1 = .Move { kind := .Local src, ty := .Scalar (.Integer (.Unsigned .Usize)) } ∨
            op1 = .Copy { kind := .Local src, ty := .Scalar (.Integer (.Unsigned .Usize)) })
    (i : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := .Scalar .Bool }
      (.BinaryOp .Lt op1 (.Const { kind := .Var { depth := 0, id := 0 }, ty := .Scalar (.Integer (.Unsigned .Usize)) })) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_dst id_src : AllocId) (ba_dst ba_src : Address) :
    localPlace X86_64 fr dst id_dst ba_dst .Bool gcSz1 gcAl1 -∗
    localPlace X86_64 fr src id_src ba_src gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) .Bool -∗
    live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Bool (decide (i < N))) .Bool -∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign { kind := .Local dst, ty := .Scalar .Bool }
        (.BinaryOp .Lt op1 (.Const { kind := .Var { depth := 0, id := 0 }, ty := .Scalar (.Integer (.Unsigned .Usize)) })) :: rest) post st) := by
  iintro #Hlp_d #Hlp_s Hun_d Hp_s Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩; rw [hk, hp] at hpl hrl
  have hmD := gc_placeLowers_local hpl; subst hmD; have hmmD := gc_placeInst_local hpi; subst hmmD
  have hop1_ty : unwrapPatternTy (operandTy op1) = .Scalar (.Integer (.Unsigned .Usize)) := by rcases hop1 with rfl | rfl <;> rfl
  have hmR_inv : ∃ pt_u, mR = .BinOp (.Rel .Lt) (.Load (.Local src)) (.Constant (.Var 0 0) pt_u) ∧
      TyLowers containersCrate 8 pc0.bundle (.Scalar (.Integer (.Unsigned .Usize))) pt_u := by
    dsimp only [RvalueLowers, checkRvalueLowers] at hrl
    cases mR with
    | BinOp pbo ml mr =>
      rw [hop1_ty] at hrl; dsimp only at hrl; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
      have hpbo : pbo = .Rel .Lt := by
        cases pbo with
        | Rel r => cases r <;> first | rfl | (cases hrl.1)
        | _ => cases hrl.1
      subst hpbo
      have hml : ml = .Load (.Local src) := by
        rcases hop1 with rfl | rfl
        · exact gc_opLowers_moveLocal hrl.2.1
        · exact gc_opLowers_copyLocal hrl.2.1
      subst hml; obtain ⟨pt_u, hmr, htyl⟩ := gc_opLowers_constVar hrl.2.2
      exact ⟨pt_u, congrArg (PolyValueExpr.BinOp (.Rel .Lt) (.Load (.Local src))) hmr, htyl⟩
    | _ => dsimp only at hrl; cases hrl
  rcases hmR_inv with ⟨pt_u, rfl, htyl_u⟩
  have hmmR : mmR = .BinOp (.Rel .Lt) (.Load (.Local ⟨mkName src⟩)) (.Constant (.Int (Int.ofNat N)) gcU64Ty) := by
    cases hvi with
    | binOp _ _ _ _ _ _ hvl hvr hlow =>
      rw [gc_valueInst_loadLocal hvl, gc_valueInst_constVar (gcLoops_resolveUsizeOrU64 (Or.inr rfl) htyl_u) hc0 hvr] at hlow
      injection hlow with h; exact h.symm
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst .Bool gcSz1 gcAl1 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  iapply (lval_binOp_rel_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    (F₂ := F) st.th .Lt (.Load (.Local ⟨mkName src⟩)) (.Constant (.Int (Int.ofNat N)) gcU64Ty) _
    iprop(localPlace X86_64 fr src id_src ba_src gcU64Ty gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) .Bool ∗
      (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Bool (decide (i < N))) .Bool -∗
        live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))
  · iintro ⟨#Hlp_s_i, Hp_s, Hun_d, Hk⟩
    ihave Hlv_s := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr src id_src ba_src gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat i)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s_i Hp_s
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hlv_s
    iintro %vl %tyl ⟨⟨%hvl, %htyl⟩, Hp_s⟩; subst hvl htyl
    ihave Hrv := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := F) st.th (Int.ofNat N) gcU64Ty $$ []; · itrivial
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s Hun_d Hk] Hrv
    iintro %vr %tyr ⟨%hvr, _⟩; subst hvr; iexists gcU64Int, (Int.ofNat i), (Int.ofNat N)
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }
    rw [gcLoops_evalRelOp_lt i N]; dsimp only
    isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_bool_wf _, gc_bool_noSafePtrs⟩ }
    isplitl [Hun_d]; { iexact Hun_d }; isplitr; { rw [val_valid.eq_def]; itrivial }
    rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate _)) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s %st' %hsr'
  · iframe Hlp_s Hp_s Hun_d Hk

/-- Step `_dst := (Move/Copy _src1) < (Move/Copy _src2)` (`usize -> bool`), used in `slice_sum`. -/
private theorem gcLoops_step_lt_locals
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) {dst src1 src2 : Nat} {op1 op2 : MiniRust.LLBC.Operand}
    (hop1 : op1 = .Move { kind := .Local src1, ty := .Scalar (.Integer (.Unsigned .Usize)) } ∨
            op1 = .Copy { kind := .Local src1, ty := .Scalar (.Integer (.Unsigned .Usize)) })
    (hop2 : op2 = .Move { kind := .Local src2, ty := .Scalar (.Integer (.Unsigned .Usize)) } ∨
            op2 = .Copy { kind := .Local src2, ty := .Scalar (.Integer (.Unsigned .Usize)) })
    (i len : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := .Scalar .Bool } (.BinaryOp .Lt op1 op2) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_dst id_s1 id_s2 : AllocId) (ba_dst ba_s1 ba_s2 : Address) :
    localPlace X86_64 fr dst id_dst ba_dst .Bool gcSz1 gcAl1 -∗ localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) .Bool -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat len)) gcU64Ty -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Bool (decide (i < len))) .Bool -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat len)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assign { kind := .Local dst, ty := .Scalar .Bool } (.BinaryOp .Lt op1 op2) :: rest) post st) := by
  iintro #Hlp_d #Hlp_s1 #Hlp_s2 Hun_d Hp_s1 Hp_s2 Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩; rw [hk, hp] at hpl hrl
  have hmD := gc_placeLowers_local hpl; subst hmD; have hmmD := gc_placeInst_local hpi; subst hmmD
  have hop1_ty : unwrapPatternTy (operandTy op1) = .Scalar (.Integer (.Unsigned .Usize)) := by rcases hop1 with rfl | rfl <;> rfl
  have hmR_eq : mR = .BinOp (.Rel .Lt) (.Load (.Local src1)) (.Load (.Local src2)) := by
    dsimp only [RvalueLowers, checkRvalueLowers] at hrl
    cases mR with
    | BinOp pbo ml mr =>
      rw [hop1_ty] at hrl; dsimp only at hrl; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrl
      have hpbo : pbo = .Rel .Lt := by
        cases pbo with
        | Rel r => cases r <;> first | rfl | (cases hrl.1)
        | _ => cases hrl.1
      subst hpbo
      have hml : ml = .Load (.Local src1) := by rcases hop1 with rfl | rfl; { exact gc_opLowers_moveLocal hrl.2.1 }; { exact gc_opLowers_copyLocal hrl.2.1 }
      have hmr : mr = .Load (.Local src2) := by rcases hop2 with rfl | rfl; { exact gc_opLowers_moveLocal hrl.2.2 }; { exact gc_opLowers_copyLocal hrl.2.2 }
      rw [hml, hmr]
    | _ => dsimp only at hrl; cases hrl
  subst hmR_eq
  have hmmR : mmR = .BinOp (.Rel .Lt) (.Load (.Local ⟨mkName src1⟩)) (.Load (.Local ⟨mkName src2⟩)) := by
    cases hvi with | binOp _ _ _ _ _ _ hvl hvr hlow => rw [gc_valueInst_loadLocal hvl, gc_valueInst_loadLocal hvr] at hlow; injection hlow with h; exact h.symm
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst .Bool gcSz1 gcAl1 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s1 Hp_s2 Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  iapply (lval_binOp_rel_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    (F₂ := F) st.th .Lt (.Load (.Local ⟨mkName src1⟩)) (.Load (.Local ⟨mkName src2⟩)) _
    iprop(localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 ∗ localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
      live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat len)) gcU64Ty ∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) .Bool ∗
      (live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Bool (decide (i < len))) .Bool -∗
        live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
        live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat len)) gcU64Ty -∗
        ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st')))
  · iintro ⟨#Hlp_s1_i, #Hlp_s2_i, Hp_s1, Hp_s2, Hun_d, Hk⟩
    ihave Hlv1 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat i)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s1_i Hp_s1
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s2 Hun_d Hk] Hlv1
    iintro %vl %tyl ⟨⟨%hvl, %htyl⟩, Hp_s1⟩; subst hvl htyl
    ihave Hlv2 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat len)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s2_i Hp_s2
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s1 Hun_d Hk] Hlv2
    iintro %vr %tyr ⟨⟨%hvr, _⟩, Hp_s2⟩; subst hvr; iexists gcU64Int, (Int.ofNat i), (Int.ofNat len)
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }
    rw [gcLoops_evalRelOp_lt i len]; dsimp only
    isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_bool_wf _, gc_bool_noSafePtrs⟩ }
    isplitl [Hun_d]; { iexact Hun_d }; isplitr; { rw [val_valid.eq_def]; itrivial }
    rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate _)) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s1 Hp_s2 %st' %hsr'
  · iframe Hlp_s1 Hlp_s2 Hp_s1 Hp_s2 Hun_d Hk

/-- Step `Assert(Move(_cond) == true)` and degrade `_cond` back to `uninit`. -/
private theorem gcLoops_step_assert_bool_true
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {condLoc : Nat} {adata : MiniRust.LLBC.AssertData} {uw : MiniRust.LLBC.Block}
    (hcond : adata.cond = .Move { kind := .Local condLoc, ty := .Scalar .Bool }) (hexp : adata.expected = true)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assert adata uw :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_c : AllocId) (ba_c : Address) :
    localPlace X86_64 fr condLoc id_c ba_c .Bool gcSz1 gcAl1 -∗
    live_place_pts X86_64 pc0.env (stackPlace id_c ba_c) (.own 1) (.Bool true) .Bool -∗
    ((live_place_pts_uninit X86_64 pc0.env (stackPlace id_c ba_c) (.own 1) .Bool -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F (.Assert adata uw :: rest) post st) := by
  iintro #Hlp_c Hp_c Hk; iapply last_assert'; iintro %mCond %mmCond %⟨hcond_l, hcond_i⟩
  rw [hk, hp, hcond] at hcond_l; have hmCond := gc_opLowers_moveLocal hcond_l; subst hmCond
  have hmmCond := gc_valueInst_loadLocal hcond_i; subst hmmCond
  ihave Hlv_c := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
    (F := F) st.th fr condLoc id_c ba_c .Bool gcSz1 gcAl1 (.own 1) (.Bool true) hcur (gc_bool_wf _) gc_bool_noSafePtrs $$ Hlp_c Hp_c
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hk] Hlv_c
  iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp_c⟩; subst hvb htyb
  iexists true; isplitr; { ipureintro; exact ⟨rfl, rfl, hexp.symm⟩ }
  ihave Hun_c := live_place_pts_to_uninit pc0.env (stackPlace id_c ba_c) (.own 1) (.Bool true) .Bool $$ Hp_c
  iintro %st' %hsr'; iapply Hk $$ Hun_c %st' %hsr'

private theorem gcLoops_opLowers_copyDerefIndex {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {arrLoc idxLoc : Nat} {refTy pointeeTy idxTy elemTy : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hop : OperandLowers krate 8 bundle
      (.Copy
        { kind := .Projection { kind := .Projection { kind := .Local arrLoc, ty := refTy } .Deref, ty := pointeeTy }
            (.Index (.Copy { kind := .Local idxLoc, ty := idxTy }) false), ty := elemTy }) mOp) :
    ∃ pt_p, mOp = .Load (.Index (.Deref (.Load (.Local arrLoc)) pt_p) (.Load (.Local idxLoc))) ∧ TyLowers krate 8 bundle pointeeTy pt_p := by
  dsimp only [OperandLowers, checkOperandLowers] at hop; unfold checkOperandLowersAux at hop
  have hpk : packedSubsliceInfoAny? krate
      { kind := .Projection { kind := .Projection { kind := .Local arrLoc, ty := refTy } .Deref, ty := pointeeTy }
          (.Index (.Copy { kind := .Local idxLoc, ty := idxTy }) false), ty := elemTy } = none := rfl
  dsimp only at hop; rw [hpk] at hop; dsimp only at hop
  cases mOp with
  | Load mp =>
    dsimp only at hop
    unfold checkPlaceLowersAux at hop
    cases mp with
    | Index mBase mOff =>
      dsimp only at hop; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hop
      rw [gc_opLowersAux_copyLocal hop.2]; unfold checkPlaceLowersAux at hop
      cases mBase with
      | Deref mOp' pt_p =>
        cases mOp' with
        | Load mLoc =>
          dsimp only at hop; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hop
          rw [gc_placeLowersAux_local hop.1.1]; exact ⟨pt_p, rfl, hop.1.2⟩
        | _ => dsimp only at hop; simp at hop
      | _ => dsimp only at hop; simp at hop
    | _ => dsimp only at hop; simp only [Bool.false_eq_true, ↓reduceIte] at hop
  | _ => cases hop

private theorem gcLoops_placeLowersAux_localField {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {loc idx fuel : Nat} {sty fty : MiniRust.LLBC.Ty} {mp : PolyPlaceExpr}
    (hidx : idx = 0 ∨ idx = 1) (hnn : isNonNullTy krate sty = false)
    (hnb : isLoweredBoxTy krate sty = false) (hnd : isDynMetadataTy krate sty = false)
    (hpl : checkPlaceLowersAux krate 8 bundle
      { kind := .Projection { kind := .Local loc, ty := sty } (.Field none idx), ty := fty } mp (fuel + 2) = true) :
    mp = .Field (.Local loc) idx := by
  unfold checkPlaceLowersAux at hpl
  rcases hidx with rfl | rfl
  · cases mp with
    | Field mBase j =>
      dsimp only at hpl; simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
      cases j with
      | zero => rw [gc_placeLowersAux_local hpl]
      | succ j' => cases j' <;> simp at hpl
    | _ => dsimp only at hpl; simp only [hnn, hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
  · cases mp with
    | Field mBase j =>
      dsimp only at hpl; simp only [hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl
      cases j with
      | zero => cases hpl
      | succ j' =>
        cases j' with
        | zero => rw [gc_placeLowersAux_local hpl]
        | succ _ => simp at hpl
    | _ => dsimp only at hpl; simp only [hnb, hnd, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hpl

private theorem gcLoops_opLowers_moveLocalField {krate : MiniRust.LLBC.Crate} {bundle : PolyBundle}
    {loc idx : Nat} {sty fty : MiniRust.LLBC.Ty} {mOp : PolyValueExpr}
    (hidx : idx = 0 ∨ idx = 1) (hnn : isNonNullTy krate sty = false)
    (hnb : isLoweredBoxTy krate sty = false) (hnd : isDynMetadataTy krate sty = false)
    (hop : OperandLowers krate 8 bundle (.Move { kind := .Projection { kind := .Local loc, ty := sty } (.Field none idx), ty := fty }) mOp) :
    mOp = .Load (.Field (.Local loc) idx) := by
  dsimp only [OperandLowers, checkOperandLowers] at hop; unfold checkOperandLowersAux at hop
  have hpk : packedSubsliceInfoAny? krate { kind := .Projection { kind := .Local loc, ty := sty } (.Field none idx), ty := fty } = none := rfl
  dsimp only at hop; rw [hpk] at hop; dsimp only at hop
  cases mOp with
  | Load mp => exact congrArg PolyValueExpr.Load (gcLoops_placeLowersAux_localField (fuel := 61) hidx hnn hnb hnd hop)
  | _ => cases hop

def AddOverflowCalleeReady (pc : ProgCtx X86_64) (TermPost : TerminationInfo → IProp GF) (calleeMfn : Function) : Prop :=
  Function.Wf X86_64 calleeMfn pc.env.prog ∧ Function.localsValidSize X86_64 calleeMfn = true ∧
  calleeMfn.calling_convention = .Rust ∧ calleeMfn.ret = ⟨mkName 0⟩ ∧ calleeMfn.args = [⟨mkName 1⟩, ⟨mkName 2⟩] ∧
  calleeMfn.locals.get ⟨mkName 0⟩ = some gcTupleU64BoolTy ∧ calleeMfn.locals.get ⟨mkName 1⟩ = some gcU64Ty ∧
  calleeMfn.locals.get ⟨mkName 2⟩ = some gcU64Ty ∧
  ∀ x y : UInt64, ⊢@{IProp GF} lfn_spec pc TermPost calleeMfn (intWithOverflowSpec (GF := GF) .Add x y)

/-- Reusable `LAstWP` step for `ov := add_with_overflow(Copy src1, op2); Assert(!ov.1); dst := Move(ov.0)`. -/
private theorem gcLoops_step_checked_add (isConst2 : Bool)
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    (hfn_dom : ∀ fnName func, pc0.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr)
    {fp : MiniRust.LLBC.FnPtr} (hfp_fun : ∃ fid, fp.kind = .Fun fid) (hc_notC : checkCallRegularAbi containersCrate fp .C = false)
    (hcallee_ready : ∀ callee fnName calleeMfn, FnPtrLowers containersCrate 8 pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      pc0.env.prog.functions.get fnName = some calleeMfn → AddOverflowCalleeReady pc0 TermPost calleeMfn)
    {dst ov src1 src2 : Nat} {intTy ovTy : MiniRust.LLBC.Ty} {op2 : MiniRust.LLBC.Operand} {adata : MiniRust.LLBC.AssertData} {uw1 uw2 : MiniRust.LLBC.Block}
    (x y : UInt64) (hnoov : x.toNat + y.toNat < 2 ^ 64)
    (hintTy : intTy = .Scalar (.Integer (.Unsigned .U64)) ∨ intTy = .Scalar (.Integer (.Unsigned .Usize)))
    (hov_nn : isNonNullTy containersCrate ovTy = false) (hov_nb : isLoweredBoxTy containersCrate ovTy = false) (hov_nd : isDynMetadataTy containersCrate ovTy = false)
    (hop2 : cond isConst2
      (∃ it_c v_c, integerTyToMini 8 it_c = gcU64Int ∧ v_c = Int.ofNat y.toNat ∧
        op2 = .Const { kind := .Integer { value := v_c, ty := it_c }, ty := intTy })
      (op2 = .Copy { kind := .Local src2, ty := intTy }))
    (hadata_cond : adata.cond = .Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 1), ty := .Scalar .Bool })
    (hadata_exp : adata.expected = false) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Call { func := .Regular fp, args := [.Copy { kind := .Local src1, ty := intTy }, op2] } { kind := .Local ov, ty := ovTy } uw1 ::
        .Assert adata uw2 ::
        .Assign { kind := .Local dst, ty := intTy } (.Use (.Move { kind := .Projection { kind := .Local ov, ty := ovTy } (.Field none 0), ty := intTy }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hmfn_ov : ctx.mfn.locals.get ⟨mkName ov⟩ = some gcTupleU64BoolTy)
    (id_dst id_ov id_s1 id_s2 : AllocId) (ba_dst ba_ov ba_s1 ba_s2 : Address)
    (hget_ov : fr.locals.get ⟨mkName ov⟩ = some ⟨ba_ov, some (id_ov, ())⟩)
    (hba_ov : 0 < ba_ov) (hal_ov : gcAl8.isAligned ba_ov = true)
    (hinb_ov : SpecInt.inBounds (ba_ov + 16) .Unsigned (Target.ptrSize X86_64) = true) (v_old : MrValue) :
    let Src2Res : IProp GF := cond isConst2 iprop(emp) (live_place_pts X86_64 pc0.env (stackPlace id_s2 ba_s2) (.own 1) (.Int (Int.ofNat y.toNat)) gcU64Ty)
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗ localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 -∗
    localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 -∗ (cond isConst2 iprop(emp) (localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8)) -∗
    live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcU64Ty -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
    live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16 -∗
    live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗ Src2Res -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty -∗
      live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
      live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
      Src2Res -∗ ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro Src2Res; iintro #Hlp_dst #Hlp_ov #Hlp_s1 Hlp_s2 Hdst Hun_ov #Hinb_ov Hp_s1 Hp_s2 Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  have hlast : ∃ fr' : StackFrame (BasicMem X86_64),
      st.th.stack.getLast? = some fr' ∧ fr'.locals.get ⟨mkName ov⟩ = some ⟨ba_ov, some (id_ov, ())⟩ :=
    ⟨fr, by rw [hst]; exact List.getLast?_concat, hget_ov⟩
  have hdom_fp : ∀ callee fnName, FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) →
      ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr := fun _ fnName _ hci =>
    let ⟨callee_fn, hfn_prog⟩ := calleeInst_some_fn hci; hfn_dom fnName callee_fn hfn_prog
  have hrdc : RegularDirectCall ctx fp := by
    rcases hfp_fun with ⟨fid, hfk⟩; rcases fp with ⟨_, g⟩; dsimp only at hfk; subst hfk
    exact regularDirectCall_of_funId ctx
  iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := ov) rfl rfl gcTupleU64BoolTy
    ⟨ba_ov, some (id_ov, ())⟩ hmfn_ov (gc_tupleU64Bool_wf _) gc_tupleU64Bool_noSafePtrs hlast
    fp rfl hrdc hdom_fp (intWithOverflowSpec (GF := GF) .Add x y) _ (.refl _)))
  iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp_l, habi, hcargs, hci, hfn_prog, hargs_inst⟩
  rw [hk, hp] at hfp_l hcargs; rw [hk] at habi
  obtain ⟨hc_wf, hc_vsz, hc_cc, hc_ret, hc_args, hc_l0, hc_l1, hc_l2, hc_spec⟩ := hcallee_ready callee fnName callee_fn hfp_l hci hfn_prog
  have hcc_rust : cc = .Rust := by
    cases cc with
    | Rust => rfl
    | C => rw [hc_notC] at habi; cases habi
  isplitr; { iapply (hc_spec x y) }
  isplitl [Hun_ov]; { rw [gc_stackPlace_widen_eq]; iexact Hun_ov }
  change CallArgsLowers containersCrate 8 pc0.bundle [.Copy { kind := .Local src1, ty := intTy }, op2] cargs at hcargs
  rcases cargs with _ | ⟨ca1, _ | ⟨ca2, _ | ⟨_, _⟩⟩⟩
  · cases hcargs
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs; rw [Bool.and_false] at hcargs; cases hcargs
  · cases ca1 <;> try (cases hcargs; done)
    next mv1 =>
    dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hcargs
    obtain ⟨hc1, hc23⟩ := (Bool.and_eq_true _ _).mp hcargs
    obtain ⟨hc2, _⟩ := (Bool.and_eq_true _ _).mp hc23
    have hmv1 := gc_opLowers_copyLocal hc1; subst hmv1
    cases ca2 with
    | InPlace _ =>
      cases isConst2
      · dsimp only [cond] at hop2; subst hop2; cases hc2
      · dsimp only [cond] at hop2; rcases hop2 with ⟨_, _, _, rfl, rfl⟩; cases hc2
    | ByValue mv2 =>
      cases hargs_inst with
      | cons ha1 hrest1 => cases hrest1 with
        | cons ha2 hnil =>
          cases hnil; cases ha1 with | byValue _ _ hvi1 => cases ha2 with | byValue _ mm2 hvi2 =>
          rw [gc_valueInst_loadLocal hvi1]
          have hlv2_ent :
              ((cond isConst2 iprop(emp) (localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8)) ∗ Src2Res ⊢@{IProp GF}
                LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                  st.th mm2 (fun v2 t2 => iprop(⌜v2 = .Int (Int.ofNat y.toNat) ∧ t2 = gcU64Ty⌝ ∗ Src2Res))) := by
            cases isConst2
            · dsimp only [cond, Src2Res] at hop2 ⊢; subst hop2
              dsimp only [checkCallArgLowers] at hc2
              have hmv2 := gc_opLowers_copyLocal hc2; subst hmv2
              rw [gc_valueInst_loadLocal hvi2]; iintro ⟨#Hlp2, Hp2⟩
              iapply (lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st.th fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat y.toNat)) hcur (gc_u64_wf _) gc_u64_noSafePtrs) $$ Hlp2 Hp2
            · dsimp only [cond, Src2Res] at hop2 ⊢; rcases hop2 with ⟨it_c, _, hit_c, rfl, rfl⟩
              dsimp only [checkCallArgLowers] at hc2
              obtain ⟨pt_c, hmv2, htyl_c⟩ := gc_opLowers_constInt hc2; subst hmv2
              rw [hit_c] at hvi2; rw [gc_valueInst_constInt (gcLoops_resolveUsizeOrU64 hintTy htyl_c) rfl hvi2]
              iintro ⟨_, Hp2⟩
              ihave Hc := lval_const_int ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid (E := ⊤) (F := ci.entryMask) st.th (Int.ofNat y.toNat) (.Int gcU64Int) $$ []; · itrivial
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp2] Hc
              iintro %vc %tyc %hvc; isplitr; { ipureintro; exact hvc }; iexact Hp2
          let PlacesProp : IProp GF := iprop(
            localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 ∗
            localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
            localPlace X86_64 fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 ∗
            live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16)
          let ContProp : IProp GF := iprop(
            live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (x.toNat + y.toNat))) gcU64Ty -∗
            live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy -∗
            live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty -∗
            Src2Res -∗ ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st')
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask)
            st.th (.ByValue (.Load (.Local ⟨mkName src1⟩))) [.ByValue mm2] _
            iprop(PlacesProp ∗ live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
              (cond isConst2 iprop(emp) (localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8)) ∗ Src2Res ∗
              live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcU64Ty ∗ ContProp))
          · iintro ⟨#⟨Hlp_dst, Hlp_ov, Hlp_s1, Hinb_ov⟩, Hp_s1, Hlp_s2, Hp_s2, Hdst, Hk⟩; iapply larg_byValue
            ihave Hlv1 := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
              st.th fr src1 id_s1 ba_s1 gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat x.toNat)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_s1 Hp_s1
            iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hlp_s2 Hp_s2 Hdst Hk] Hlv1
            iintro %v1 %t1 ⟨⟨%hv1, %ht1⟩, Hp_s1⟩; subst hv1 ht1
            iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st.th (.ByValue mm2) [] _
              iprop(PlacesProp ∗ live_place_pts X86_64 pc0.env (stackPlace id_s1 ba_s1) (.own 1) (.Int (Int.ofNat x.toNat)) gcU64Ty ∗
                (cond isConst2 iprop(emp) (localPlace X86_64 fr src2 id_s2 ba_s2 gcU64Ty gcSz8 gcAl8)) ∗ Src2Res ∗
                live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) v_old gcU64Ty ∗ ContProp))
            · iintro ⟨#⟨Hlp_dst, Hlp_ov, Hlp_s1, Hinb_ov⟩, Hp_s1, Hlp_s2, Hp_s2, Hdst, Hk⟩; iapply larg_byValue
              ihave Hlv2 := hlv2_ent $$ [Hlp_s2 Hp_s2]; · iframe Hlp_s2 Hp_s2
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s1 Hdst Hk] Hlv2
              iintro %v2 %t2 ⟨⟨%hv2, %ht2⟩, Hp_s2⟩; subst hv2 ht2
              ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st.th $$ []; · itrivial
              iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hp_s1 Hp_s2 Hdst Hk] Hnil
              iintro %restArgs %hrestArgs; subst hrestArgs
              isplitr
              · ipureintro
                refine ⟨hc_wf, hc_vsz, hcc_rust.trans hc_cc.symm, by rw [hc_ret]; exact hc_l0, gcLoops_abi_tup, by rw [hc_args]; rfl, ?_⟩
                intro loc cval cty hmem; rw [hc_args] at hmem; simp at hmem
                rcases hmem with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
                · exact ⟨gcU64Ty, hc_l1, gcLoops_abi_u64, gc_u64_wf _⟩
                · exact ⟨gcU64Ty, hc_l2, gcLoops_abi_u64, gc_u64_wf _⟩
              isplitr; { dsimp only [listSep]; isplitr; { iapply (gc_u64_val_valid pc0.env x) }; isplitr; { iapply (gc_u64_val_valid pc0.env y) }; itrivial }
              isplitr; { iunfold intWithOverflowSpec; ipureintro; rfl }
              iintro %ret_val Hrv Hp_ov %st1 %hsr1; iunfold intWithOverflowSpec at Hrv; icases Hrv with %hrv
              have hraw_eq : ovRaw .Add x y = Int.ofNat (x.toNat + y.toNat) := by
                simp [ovRaw, ovRawInt, Int.ofNat_eq_natCast, Int.natCast_add]
              rw [show gcU64Int.bringInBounds (ovRaw .Add x y) = Int.ofNat (x.toNat + y.toNat) from hraw_eq ▸ gc_u64_bringInBounds_of_lt hnoov,
                  show (!gcU64Int.canRepresent (ovRaw .Add x y)) = false from by rw [hraw_eq, gc_u64_canRepresent_of_lt hnoov]; rfl] at hrv
              subst hrv; irevert Hp_ov; rw [gc_stackPlace_widen_eq]; iintro Hp_ov
              rcases gc_sameRuntime_frame hsr1 hst with ⟨fr1, hst1_th, hfn1, hloc1⟩
              have hcur1 : st1.th.curFrame = .ret fr1 := by rw [hst1_th, Thread.curFrame_append_singleton]
              have hal_ov_flds : ∀ f ∈ ([({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)] : List (Offset × MiniRust.Ty)),
                  ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) →
                    fal.isAligned ((stackPlace id_ov ba_ov).ptr.thin_pointer.addr + f.1.bytes) = true := by
                intro f hf fsz fal hfl; simp at hf; rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [gc_u64_layout] at hfl; cases hfl; simpa [stackPlace, ThinPointer.widen, Size.bytes] using hal_ov
                · rw [gc_bool_layout] at hfl; cases hfl
                  simp only [Align.isAligned, Align.bytes, Align.bytesNat, gcAl1, beq_iff_eq]
                  exact Int.emod_one _
              have Hlp_ov1 : localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨hfn1 ▸ hf, hloc1 ▸ hg⟩ }; iexact Hi
              ihave #Hlp_ov_1 := Hlp_ov1 $$ Hlp_ov
              iapply last_assert'; iintro %mCond %mmCond %⟨hcond_l, hcond_i⟩
              rw [hk, hp, hadata_cond] at hcond_l
              have hmCond := gcLoops_opLowers_moveLocalField (Or.inr rfl) hov_nn hov_nb hov_nd hcond_l; subst hmCond
              have hmmCond : mmCond = .Load (.Field (.Local ⟨mkName ov⟩) 1) := by
                cases hcond_i with | load _ _ hpf => cases hpf with | field _ _ _ hpl => rw [gc_placeInst_local hpl]; rfl
              subst hmmCond
              have hload_f1 : iprop(localPlace X86_64 fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
                  live_place_inbounds X86_64 (stackPlace id_ov ba_ov) gcSz16 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                    (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy) ⊢@{IProp GF}
                  LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                    st1.th (.Load (.Field (.Local ⟨mkName ov⟩) 1))
                    (fun vb tyb => iprop(⌜vb = .Bool false ∧ tyb = .Bool⌝ ∗
                      live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                        (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy)) := by
                refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st1.th _ _ _ ?_
                refine lplace_field ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st1.th (.Local ⟨mkName ov⟩) 1 _ _ ?_
                iintro ⟨#Hlp_ov_i, #Hinb_ov_i, Hp_ov⟩
                ihave Hpl_ov := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st1.th fr1 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 hcur1 $$ Hlp_ov_i
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_ov] Hpl_ov
                iintro %pov %tyov ⟨%hpov, %htyov⟩; subst hpov htyov
                icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy gcSz16 gcAl8
                  gc_tupleU64Bool_layout $$ [Hp_ov] with ⟨%dq_ov, Hpi16, Hclose_pi⟩; · iframe Hp_ov Hinb_ov_i
                icases ptr_inbounds_alive_shrink (stackPlace id_ov ba_ov).ptr.thin_pointer ({ raw := 8 } : Offset).bytes gcSz16.bytes dq_ov (by decide) (by decide) $$ Hpi16 with ⟨Hpi8, Hrestore16⟩
                have hba_ov_int : (0 : Int) < ba_ov := hba_ov
                have hinb_ba8 := specInt_inBounds_unsigned_le (x := ba_ov + 8) (by omega) (by omega) hinb_ov
                iexists [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)], { «end» := gcSz16, align := gcAl8, packed_align := none }, none,
                  { raw := 8 }, .Bool, (.Sized gcSz16 gcAl8), gcSz16, (.Sized gcSz1 gcAl1), dq_ov
                isplitr; { ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb_ba8⟩ }
                isplitl [Hpi8]; { iexact Hpi8 }
                iintro Hpi8'; ihave Hp_ov := Hclose_pi $$ (Hrestore16 $$ Hpi8')
                irevert Hp_ov; dsimp only [gcTupleU64BoolTy]; iintro Hp_ov
                icases live_place_pts_tuple_field_acc_read pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false] [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)]
                  { «end» := gcSz16, align := gcAl8, packed_align := none } 1 { raw := 8 } .Bool
                  (gc_tupleU64Bool_wf _) hal_ov_flds rfl $$ Hp_ov with ⟨%vf1, %hvf1, Hf1, Hclose1⟩
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hvf1; subst hvf1
                simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [show ({ ptr := ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 8 } : Offset).bytes, provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen none, aligned := (stackPlace id_ov ba_ov).aligned } : MrPlace) = placeOffset (stackPlace id_ov ba_ov) { raw := 8 } from rfl]
                iexists (.own 1), (.Bool false)
                isplitr; { ipureintro; exact ⟨gc_bool_wf _, gc_bool_noSafePtrs⟩ }; isplitl [Hf1]; { iexact Hf1 }
                iintro Hf1; ihave Hp_ov := Hclose1 $$ Hf1; isplitr; { ipureintro; simp }; iexact Hp_ov
              ihave Hlf1 := hload_f1 $$ [Hp_ov]; · iframe Hlp_ov_1 Hinb_ov Hp_ov
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_s1 Hp_s2 Hdst Hk] Hlf1
              iintro %vb %tyb ⟨⟨%hvb, %htyb⟩, Hp_ov⟩; subst hvb htyb
              iexists false; isplitr; { ipureintro; exact ⟨rfl, rfl, hadata_exp.symm⟩ }
              iintro %st2 %hsr2
              rcases gc_sameRuntime_frame hsr2 hst1_th with ⟨fr2, hst2_th, hfn2, hloc2⟩
              have hcur2 : st2.th.curFrame = .ret fr2 := by rw [hst2_th, Thread.curFrame_append_singleton]
              have Hlp_ov2 : localPlace X86_64 fr ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨(hfn2.trans hfn1) ▸ hf, (hloc2.trans hloc1) ▸ hg⟩ }; iexact Hi
              have Hlp_dst2 : localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 ⊢@{IProp GF}
                  localPlace X86_64 fr2 dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 := by
                unfold localPlace; iintro ⟨%⟨hf, hg⟩, Hi⟩; isplitr; { ipureintro; exact ⟨(hfn2.trans hfn1) ▸ hf, (hloc2.trans hloc1) ▸ hg⟩ }; iexact Hi
              ihave #Hlp_ov_2 := Hlp_ov2 $$ Hlp_ov; ihave #Hlp_dst_2 := Hlp_dst2 $$ Hlp_dst
              have hload_f0 : iprop(localPlace X86_64 fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 ∗
                  live_place_pts X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1)
                    (.Tuple [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false]) gcTupleU64BoolTy) ⊢@{IProp GF}
                  LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
                    st2.th (.Load (.Field (.Local ⟨mkName ov⟩) 0))
                    (fun v0_o ty0_o => iprop(⌜v0_o = .Int (Int.ofNat (x.toNat + y.toNat)) ∧ ty0_o = gcU64Ty⌝ ∗
                      live_place_pts_uninit X86_64 pc0.env (stackPlace id_ov ba_ov) (.own 1) gcTupleU64BoolTy)) := by
                refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th _ _ _ ?_
                refine lplace_field ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th (.Local ⟨mkName ov⟩) 0 _ _ ?_
                iintro ⟨#Hlp_ov_i, Hp_ov⟩
                ihave Hpl_ov := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th fr2 ov id_ov ba_ov gcTupleU64BoolTy gcSz16 gcAl8 hcur2 $$ Hlp_ov_i
                iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_ov] Hpl_ov
                iintro %pov %tyov ⟨%hpov, %htyov⟩; subst hpov htyov
                have hba_ov_int : (0 : Int) < ba_ov := hba_ov
                have hinb_ba0 := specInt_inBounds_unsigned_le (x := ba_ov + 0) (by omega) (by omega) hinb_ov
                iexists [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)], { «end» := gcSz16, align := gcAl8, packed_align := none }, none,
                  { raw := 0 }, gcU64Ty, (.Sized gcSz16 gcAl8), gcSz16, (.Sized gcSz8 gcAl8), .discard
                isplitr; { ipureintro; exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, Nat.zero_le _, rfl, by decide, hinb_ba0⟩ }
                isplitr; { unfold ptr_inbounds_alive; rw [ite_eq_left (show ({ raw := 0 } : Offset).bytes = 0 from rfl)]; itrivial }
                iintro _
                irevert Hp_ov; dsimp only [gcTupleU64BoolTy]; iintro Hp_ov
                icases live_place_pts_tuple_field_acc_read pc0.env (stackPlace id_ov ba_ov) (.own 1)
                  [.Int (Int.ofNat (x.toNat + y.toNat)), .Bool false] [({ raw := 0 }, gcU64Ty), ({ raw := 8 }, .Bool)]
                  { «end» := gcSz16, align := gcAl8, packed_align := none } 0 { raw := 0 } gcU64Ty
                  (gc_tupleU64Bool_wf _) hal_ov_flds rfl $$ Hp_ov with ⟨%vf0, %hvf0, Hf0, Hclose0⟩
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvf0; subst hvf0
                simp only [LayoutStrategy.isSized, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [show ({ ptr := ({ addr := (stackPlace id_ov ba_ov).ptr.thin_pointer.addr + ({ raw := 0 } : Offset).bytes, provenance := (stackPlace id_ov ba_ov).ptr.thin_pointer.provenance } : MrThinPtr).widen none, aligned := (stackPlace id_ov ba_ov).aligned } : MrPlace) = placeOffset (stackPlace id_ov ba_ov) { raw := 0 } from rfl]
                iexists (.own 1), (.Int (Int.ofNat (x.toNat + y.toNat)))
                isplitr; { ipureintro; exact ⟨gc_u64_wf _, gc_u64_noSafePtrs⟩ }; isplitl [Hf0]; { iexact Hf0 }
                iintro Hf0; ihave Hp_ov := Hclose0 $$ Hf0
                ihave Hun_ov' := live_place_pts_to_uninit pc0.env (stackPlace id_ov ba_ov) (.own 1) _ _ $$ Hp_ov
                isplitr; { ipureintro; simp }; iexact Hun_ov'
              iapply (last_assign_noSafePtrs_live' ⟨(fun _ h => by cases h), Or.inl (by rcases hintTy with rfl | rfl <;> rfl)⟩)
              iintro %mD3 %mR3 %mmD3 %mmR3 %⟨hpl3, hrl3, hpi3, hvi3⟩
              rw [hk, hp] at hpl3 hrl3
              have hmD3 := gc_placeLowers_local hpl3; subst hmD3; have hmmD3 := gc_placeInst_local hpi3; subst hmmD3
              have hmR3 := gcLoops_opLowers_moveLocalField (Or.inl rfl) hov_nn hov_nb hov_nd hrl3; subst hmR3
              have hmmR3 : mmR3 = .Load (.Field (.Local ⟨mkName ov⟩) 0) := by
                cases hvi3 with | load _ _ hpf => cases hpf with | field _ _ _ hpl => rw [gc_placeInst_local hpl]; rfl
              subst hmmR3
              ihave Hpl_dst := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st2.th fr2 dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur2 $$ Hlp_dst_2
              iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hp_ov Hp_s1 Hp_s2 Hk] Hpl_dst
              iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
              ihave Hlf0 := hload_f0 $$ [Hp_ov]; · iframe Hlp_ov_2 Hp_ov
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hdst Hp_s1 Hp_s2 Hk] Hlf0
              iintro %v0_o %ty0_o ⟨⟨%hv0_o, %hty0_o⟩, Hun_ov'⟩; subst hv0_o hty0_o; iexists v_old
              isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
              isplitl [Hdst]; { iexact Hdst }
              isplitr; { rw [val_valid.eq_def]; dsimp only [gcU64Ty]; ipureintro; exact gc_u64_canRepresent_of_lt hnoov }
              rcases hintTy with rfl | rfl <;> (
                rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate _)) = false from rfl]
                simp only [Bool.false_eq_true, ↓reduceIte]
                iintro Hp_dst %st3 %hsr3
                iapply Hk $$ Hp_dst Hun_ov' Hp_s1 Hp_s2 %st3 []; ipureintro; exact (hsr1.trans hsr2).trans hsr3)
            · dsimp only [PlacesProp]; iframe Hlp_dst Hlp_ov Hlp_s1 Hinb_ov Hp_s1 Hlp_s2 Hp_s2 Hdst Hk
          · dsimp only [PlacesProp]; iframe Hlp_dst Hlp_ov Hlp_s1 Hinb_ov Hp_s1 Hlp_s2 Hp_s2 Hdst Hk
  · dsimp only [CallArgsLowers, checkCallArgsLowers] at hcargs
    rw [Bool.and_false, Bool.and_false] at hcargs; cases hcargs

private theorem gcLoops_take_succ_sum :
    ∀ (vals : List UInt64) (i : Nat) (hi : i < vals.length),
      ((vals.take (i + 1)).map UInt64.toNat).sum = ((vals.take i).map UInt64.toNat).sum + (vals[i]'hi).toNat
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: vs, i + 1, hi => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]; rw [gcLoops_take_succ_sum vs i hi, Nat.add_assoc]

private theorem gcLoops_take_sum_le : ∀ (vals : List UInt64) (i : Nat), ((vals.take i).map UInt64.toNat).sum ≤ (vals.map UInt64.toNat).sum
  | [], _ | _ :: _, 0 => by simp
  | v :: vs, i + 1 => by simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; exact Nat.add_le_add_left (gcLoops_take_sum_le vs i) v.toNat

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem gcLoops_mkLp {mfn : Function} {fr : StackFrame (BasicMem X86_64)} {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hfn : fr.func = mfn) (hlocs : MainLocals fr.locals live) (k : Nat) (id : AllocId) (ba : Address) (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align)
    (hmfn : mfn.locals.get ⟨mkName k⟩ = some ty) (hmem : (⟨mkName k⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    alloc_info (T := X86_64) id .Stack ba sz al ⊢@{IProp GF} localPlace X86_64 fr k id ba ty sz al :=
  gc_localPlace_of_allocInfo fr k id ba ty sz al (hfn ▸ hmfn) (hlocs.get hmem)

private theorem gcLoops_frame_step {callers : SpecList (StackFrame (BasicMem X86_64))} {up : SpecList (ThinPointer (BasicProvenance Unit))}
    {mfn : Function} {live : List (LocalName × ThinPointer (BasicProvenance Unit))} {fr0 : StackFrame (BasicMem X86_64)} {th0 th1 : Thread (BasicMem X86_64)}
    (hsr : Thread.SameRuntime th0 th1) (hth0 : th0 = { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up })
    (hfn0 : fr0.func = mfn) (hlocs0 : MainLocals fr0.locals live) :
    ∃ fr1, th1 = { stack := callers ++ [fr1], state := .Enabled, unwind_payloads := up } ∧ fr1.func = mfn ∧ MainLocals fr1.locals live ∧ th1.curFrame = .ret fr1 := by
  rcases gc_sameRuntime_frame hsr hth0 with ⟨fr1, hth1, hfn1, hloc1⟩
  exact ⟨fr1, hth1, hfn1.trans hfn0, hloc1 ▸ hlocs0, by rw [hth1, Thread.curFrame_append_singleton]⟩

private theorem gcLoops_sd_uninit {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} (loc : Nat) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)} {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false) (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    stackSlotTok X86_64 id .Stack ba sz al -∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id ba) (.own 1) ty -∗
    ((∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (gcRemoveLocal ⟨mkName loc⟩ live) ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st) := by
  iintro Htok Hun Hk; iapply (gc_step_sd_uninit loc ty sz al fr hst hfn hlocs hns hmfn hlay hwf id ba hmem); iframe Htok Hun Hk

private theorem gcLoops_sd_live {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0}
    {ctx : AstFunCtx X86_64 GF pc0 sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} (loc : Nat)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF} {st : AstState X86_64 ctx ci (.StorageDead loc :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (ty : MiniRust.Ty) (sz : Specr.Size) (al : Specr.Align) (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live)
    (hns : Bool.or (loc == 0) (decide (loc ≤ ctx.sb.argCount)) = false) (hmfn : ctx.mfn.locals.get ⟨mkName loc⟩ = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al)) (hwf : ty.Wf X86_64 pc0.env.prog)
    (id : AllocId) (ba : Address) (v : MrValue) (hmem : (⟨mkName loc⟩, ⟨ba, some (id, ())⟩) ∈ live) :
    stackSlotTok X86_64 id .Stack ba sz al -∗ live_place_pts X86_64 pc0.env (stackPlace id ba) (.own 1) v ty -∗
    ((∀ fr' st', ⌜fr'.func = ctx.mfn ∧ MainLocals fr'.locals (gcRemoveLocal ⟨mkName loc⟩ live) ∧
        st'.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr'], state := .Enabled, unwind_payloads := ci.up }⌝ -∗
      LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask (.StorageDead loc :: rest) post st) := by
  iintro Htok Hp Hk; iapply (gc_step_sd_live loc ty sz al fr hst hfn hlocs hns hmfn hlay hwf id ba v hmem); iframe Htok Hp Hk
end LoopCombinators

/-! ## Section 3: Const-Generic `array_sum<const N: usize>(arr: &[u64; N]) -> u64` (`fun[0]`) -/
section ConstGenericArraySum
variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

def gcArrU64Ty (N : Nat) : MiniRust.Ty := .Array gcU64Ty (Int.ofNat N)
def gcArrU64Sz (N : Nat) : Specr.Size := { raw := 8 * N }
def gcArrU64Pointee (N : Nat) : PointeeInfo :=
  { layout := .Sized (gcArrU64Sz N) gcAl8, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
def gcRefShrArrU64Ty (N : Nat) : MiniRust.Ty := .Ptr (.Ref .Immutable (gcArrU64Pointee N))

theorem arraySum_lowered_progBundle : AstFunLowered containersCrate 8 containersProgBundle arraySumFd arraySumPf := by gc_prove_lowered

private theorem gcLoops_size8_mulM (n : Nat) : gcSz8.mulM (Int.ofNat n) = .ret ⟨n * gcSz8.raw⟩ := by
  unfold Size.mulM Size.fromBytes gcSz8 Size.bytes
  have hnn : ¬ (Int.ofNat 8 * Int.ofNat n < 0) := Int.not_lt.mpr (Int.natCast_nonneg (8 * n))
  simp only [hnn, ↓reduceIte, Option.unwrapM]; exact congrArg (fun k => ITree.ret (Size.mk k)) (Nat.mul_comm 8 n)

private theorem gcLoops_inBounds_signed_of_lt_2pow63 {n : Nat} (hn : n < 2 ^ 63) :
    SpecInt.inBounds (Int.ofNat n) .Signed (Target.ptrSize X86_64) = true := by
  unfold SpecInt.inBounds SpecInt.bringInBounds
  change (!(Size.mk 8).isZero && (Int.ofNat n == if Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) ≥ Int.ofNat (2 ^ 63)
      then Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) - Int.ofNat (2 ^ 64) else Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)))) = true
  have hrem : Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) = Int.ofNat n :=
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr (Nat.lt_trans hn (by decide)))
  have hlt : ¬ (Int.ofNat n ≥ Int.ofNat (2 ^ 63)) := Int.not_le.mpr (Int.ofNat_lt.mpr hn)
  rw [hrem]; simp only [Size.isZero, hlt, ↓reduceIte, beq_self_eq_true, Bool.and_true]; decide

private theorem gcLoops_lt_2pow63_of_inBounds_signed {n : Nat}
    (h : SpecInt.inBounds (Int.ofNat n) .Signed (Target.ptrSize X86_64) = true) : n < 2 ^ 63 := by
  unfold SpecInt.inBounds SpecInt.bringInBounds at h
  change (!(Size.mk 8).isZero && (Int.ofNat n == if Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) ≥ Int.ofNat (2 ^ 63)
      then Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) - Int.ofNat (2 ^ 64) else Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)))) = true at h
  obtain ⟨_, heq_b⟩ := (Bool.and_eq_true _ _).mp h
  have heq := beq_iff_eq.mp heq_b
  have hlt_m : Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) < Int.ofNat (2 ^ 64) := Int.emod_lt_of_pos _ (by decide)
  by_cases hge : Int.emod (Int.ofNat n) (Int.ofNat (2 ^ 64)) ≥ Int.ofNat (2 ^ 63)
  · simp only [hge, ↓reduceIte] at heq; have : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    simp only [Int.ofNat_eq_natCast] at *; omega
  · simp only [hge, ↓reduceIte] at heq; simp only [Int.ofNat_eq_natCast] at heq hge; omega

noncomputable def arraySumSb : MiniRust.LLBC.StructuredBody :=
  arraySumFd.body.getD { argCount := 0, locals := [], body := { statements := [] } }
theorem arraySum_noDrop : arraySumPf.blocks.all (fun p => !isPolyDropTerm p.2.terminator) = true := by gc_cbv
private theorem arraySum_noDrop_forall :
    ∀ bid pbb, (bid, pbb) ∈ arraySumPf.blocks → isPolyDropTerm pbb.terminator = false := fun bid pbb hm => by
  simpa [Bool.not_eq_true'] using List.all_eq_true.mp arraySum_noDrop (bid, pbb) hm

/-- Parametric specification for const-generic `array_sum<const N: usize>(arr: &[u64; N]) -> u64`
    over arbitrary `(N : Nat)` (`N < 2 ^ 64`) and `(vals : List UInt64)` (`vals.length = N`). -/
def arraySumConstGenericSpec (pc : ProgCtx X86_64) (N : Nat) (dq : DFrac) (pl : MrPlace)
    (vals : List UInt64) (_hlen : vals.length = N)
    (_hN : N < 2 ^ 64) (_hnoov : (vals.map UInt64.toNat).sum < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, gcRefShrArrU64Ty N)] ∧
      pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + (gcArrU64Sz N).bytes) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) ∗
    live_place_inbounds X86_64 pl (gcArrU64Sz N))
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat ((vals.map UInt64.toNat).sum))⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) ∗
    live_place_inbounds X86_64 pl (gcArrU64Sz N))

/-- Concrete `N = 3` specification for `arraySum3Mfn` (`array_sum::<3>`). -/
def arraySum3Spec (pc : ProgCtx X86_64) (dq : DFrac) (pl : MrPlace) (v0 v1 v2 : UInt64)
    (_hnoov : v0.toNat + v1.toNat + v2.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args => iprop(
    ⌜args = [(.Ptr pl.ptr, gcRefShrArr3U64Ty)] ∧ pl.aligned = true ∧ pl.ptr.metadata = none ∧
      0 < pl.ptr.thin_pointer.addr ∧ gcAl8.isAligned pl.ptr.thin_pointer.addr = true ∧
      SpecInt.inBounds (pl.ptr.thin_pointer.addr + 24) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)]) gcArr3U64Ty ∗
    live_place_inbounds X86_64 pl gcSz24)
  Post := fun _ rv => iprop(
    ⌜rv = .Int (Int.ofNat (v0.toNat + v1.toNat + v2.toNat))⌝ ∗
    live_place_pts X86_64 pc.env pl dq (.Tuple [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)]) gcArr3U64Ty ∗
    live_place_inbounds X86_64 pl gcSz24)

private theorem gcLoops_arrU64_layout (N : Nat) : (gcArrU64Ty N).layout? X86_64 = some (.Sized (gcArrU64Sz N) gcAl8) := by
  unfold gcArrU64Ty Ty.layout?; have hnn : ¬ (Int.ofNat N < 0) := Int.not_lt.mpr (Int.natCast_nonneg N)
  simp only [hnn, ↓reduceIte, gc_u64_layout]; unfold Size.fromBytes
  have hnn8 : ¬ ((gcSz8.bytes * Int.ofNat N) < 0) := Int.not_lt.mpr (Int.mul_nonneg (by decide) (Int.natCast_nonneg N))
  simp only [hnn8, ↓reduceIte]; rfl

private theorem gcLoops_refShrArrU64_layout (N : Nat) : (gcRefShrArrU64Ty N).layout? X86_64 = some (.Sized gcSz8 gcAl8) := rfl

private theorem gcLoops_arrU64_wf (prog : Program) (N : Nat) (hvsz : Target.validSize X86_64 (gcArrU64Sz N) = true) : (gcArrU64Ty N).Wf X86_64 prog := by
  unfold Ty.Wf gcArrU64Ty Ty.checkWf ensureWfPure
  rw [show decide (Int.ofNat N ≥ 0) = true from decide_eq_true (Int.natCast_nonneg N)]
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [show gcU64Ty.checkWf X86_64 prog = .ok () from rfl, gc_u64_layout]; dsimp only
  have hl := gcLoops_arrU64_layout N; unfold gcArrU64Ty at hl
  change ((do
    let some layout := (Ty.Array gcU64Ty (Int.ofNat N)).layout? X86_64 | throwWf "Type: invalid layout"
    layout.checkWf X86_64 prog; layout.checkAligned
    ensureWfPure (layout.metaKind == (Ty.Array gcU64Ty (Int.ofNat N)).metaKind) "Type::meta_kind() must match the Type::layout()'s kind" : WfM Unit).isOk = true)
  have hmod : (gcArrU64Sz N).bytes % gcAl8.bytes = 0 := by change Int.emod (8 * Int.ofNat N) 8 = 0; exact Int.mul_emod_right 8 (Int.ofNat N)
  rw [hl]; dsimp only [Bind.bind, Except.bind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned, LayoutStrategy.metaKind, Ty.metaKind, ensureWfPure]
  simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmod, beq_self_eq_true]; rfl

private theorem gcLoops_refShrArrU64_wf (prog : Program) (N : Nat) (hvsz : Target.validSize X86_64 (gcArrU64Sz N) = true) : (gcRefShrArrU64Ty N).Wf X86_64 prog := by
  unfold Ty.Wf gcRefShrArrU64Ty Ty.checkWf PtrType.checkWf gcArrU64Pointee PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf ensureWfPure
  simp [hvsz]; rfl

omit [LLBCBaseGS GF] in
private theorem gcLoops_iwp_checkValueDeref_ptr_arrU64 (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (N : Nat) (pl : MrPlace) (dq : DFrac) (v : MrValue) (hmeta : pl.ptr.metadata = none) :
    iprop(live_place_pts X86_64 env pl dq v (gcArrU64Ty N) ∗ live_place_inbounds X86_64 pl (gcArrU64Sz N)) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr pl.ptr) (gcRefShrArrU64Ty N)).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_place_pts X86_64 env pl dq v (gcArrU64Ty N) ∗ live_place_inbounds X86_64 pl (gcArrU64Sz N)) }} := by
  have hsz : env.computeSize (gcArrU64Pointee N).layout pl.ptr.metadata = .ret (gcArrU64Sz N) := by rw [hmeta]; rfl
  unfold gcRefShrArrU64Ty; iintro ⟨Hpts, #Hinb⟩
  ihave Hw := iwp_checkValueDerefLang_ptr_live (threadWP env TermPost) NoErrPost tid env pl dq v (gcArrU64Ty N)
    (.Ref .Immutable (gcArrU64Pointee N)) (gcArrU64Pointee N) (gcArrU64Sz N) gcAl8 rfl hsz (gcLoops_arrU64_layout N) $$ [Hpts Hinb]; · iframe Hpts Hinb
  iapply wpi_wand $$ Hw; iintro %_ Hpts'; iframe Hpts' Hinb

private theorem gcLoops_listForIn_id {α β : Type} : ∀ (xs : List α) (init : β), (forIn (m := Id) xs init (fun _ s => pure (ForInStep.yield s))).run = init
  | [], _ => rfl | _ :: xs, init => by simp only [List.forIn_cons, Bind.bind, Pure.pure]; exact gcLoops_listForIn_id xs init

private theorem gcLoops_arrayUnsafeCells_nil (sz : Size) (n : Nat) : arrayUnsafeCells sz n [] = [] := by
  unfold arrayUnsafeCells; simp only [Id.run, List.forIn_nil]; rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  change coalesceMonoCellIntervals ((forIn (m := Id) (List.range' 0 n) ([] : List (Offset × Size)) (fun _ s => pure (ForInStep.yield s))).run.foldr insertMonoCellInterval []) = []
  rw [gcLoops_listForIn_id]; cbv

noncomputable def arraySumLocalPt (k : Nat) : PolyTyId := ((arraySumPf.locals.find? (·.1 == k)).getD (0, 0)).2
@[reducible] def gcArrVar0U64LlbcTy : MiniRust.LLBC.Ty :=
  .Array (.Scalar (.Integer (.Unsigned .U64))) { kind := .Var { depth := 0, id := 0 }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

def gcLoops_isU64OrUsizeLlbc : MiniRust.LLBC.Ty → Bool | .Scalar (.Integer (.Unsigned .U64)) | .Scalar (.Integer (.Unsigned .Usize)) => true | _ => false
def gcLoops_isMeta2Tr (tr : MiniRust.LLBC.TraitRef) : Bool := Nat.beq tr.traitDeclId 2 && match tr.kind with | .BuiltinOrAuto false [] [] false => true | _ => false
def gcLoops_isSized1Tr (tr : MiniRust.LLBC.TraitRef) : Bool := Nat.beq tr.traitDeclId 1 && match tr.kind with | .BuiltinOrAuto false [p0] [] false => gcLoops_isMeta2Tr p0 | _ => false
def gcLoops_isNoop3Tr (tr : MiniRust.LLBC.TraitRef) : Bool := Nat.beq tr.traitDeclId 3 && match tr.kind with | .BuiltinOrAuto true [] [] false => true | _ => false
def gcLoops_copyImplId? (tr : MiniRust.LLBC.TraitRef) : Option Nat :=
  if Nat.beq tr.traitDeclId 4 then
    match tr.kind with
    | .TraitImpl { id := pid, generics := { types := [], constGenerics := [], traitRefs := [], .. } } => if Bool.or (Nat.beq pid 4) (Nat.beq pid 3) then some pid else none
    | _ => none
  else none

def gcLoops_isAddOvFp (fp : MiniRust.LLBC.FnPtr) : Bool :=
  match fp.kind, fp.generics.types, fp.generics.constGenerics, fp.generics.traitRefs with
  | .Fun fid, [ty0], [], [tr0, tr1, tr2] =>
    Nat.beq fid 8 && gcLoops_isU64OrUsizeLlbc ty0 && gcLoops_isSized1Tr tr0 && (gcLoops_copyImplId? tr1).isSome && gcLoops_isNoop3Tr tr2
  | _, _, _, _ => false

def gcLoops_isSliceLenFp (fp : MiniRust.LLBC.FnPtr) : Bool :=
  match fp.kind, fp.generics.types, fp.generics.constGenerics, fp.generics.traitRefs with
  | .Fun fid, [ty0], [], [tr0, tr1] =>
    Nat.beq fid 10 && gcLoops_isU64OrUsizeLlbc ty0 && gcLoops_isSized1Tr tr0 && gcLoops_isNoop3Tr tr1
  | _, _, _, _ => false

private theorem gcLoops_resolvePoly?_u64_fuel {b : PolyBundle} {env : MonoEnv} {pt : PolyTyId} {ap b1 b2 : Bool} (f : Nat) (hg : getPolyTy? b pt = .ok (.Int gcU64Int)) :
    MiniRust.Poly.resolvePoly? X86_64 b env pt ap (f + 1) b1 b2 = .ok { ty := gcU64Ty, pointee := gcU64Pointee, nominalKey := .int gcU64Int } := by
  unfold MiniRust.Poly.resolvePoly?; rw [hg]; rfl

private def gcBoolPointee : PointeeInfo := { layout := .Sized gcSz1 gcAl1, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
private theorem gcLoops_resolvePoly?_bool_fuel {b : PolyBundle} {env : MonoEnv} {pt : PolyTyId} {ap b1 b2 : Bool} (f : Nat) (hg : getPolyTy? b pt = .ok .Bool) :
    MiniRust.Poly.resolvePoly? X86_64 b env pt ap (f + 1) b1 b2 = .ok { ty := .Bool, pointee := gcBoolPointee, nominalKey := .bool } := by
  unfold MiniRust.Poly.resolvePoly?; rw [hg]; rfl

private theorem gcLoops_resolve_arraySumPt1_fuel {b : PolyBundle} (f : Nat) {N : Nat} {env : MonoEnv} {p1 arrPt u64Pt : PolyTyId} {rty1 : ResolvedTy}
    (hg1 : getPolyTy? b p1 = .ok (.Ref .Immutable arrPt)) (hgArr : getPolyTy? b arrPt = .ok (.Array u64Pt (.Var 0 0)))
    (hgU64 : getPolyTy? b u64Pt = .ok (.Int gcU64Int)) (hc0 : env.constArgs[0]? = some (Int.ofNat N))
    (hres1 : MiniRust.Poly.resolvePoly? X86_64 b env p1 false (f + 3) true true = .ok rty1) :
    rty1.ty = gcRefShrArrU64Ty N ∧ Target.validSize X86_64 (gcArrU64Sz N) = true := by
  have hnn : ¬ ((N : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg N)
  unfold MiniRust.Poly.resolvePoly? at hres1; rw [hg1] at hres1; dsimp only [Bind.bind, Except.bind] at hres1
  unfold MiniRust.Poly.resolvePoly? at hres1; rw [hgArr] at hres1
  simp only [MiniRust.Poly.resolveConstInt?, hc0, bne_self_eq_false, Bool.false_eq_true, Bind.bind, Except.bind, Pure.pure, Except.pure, Int.ofNat_eq_natCast, hnn, ↓reduceIte] at hres1
  rw [gcLoops_resolvePoly?_u64_fuel f hgU64] at hres1; dsimp only at hres1
  have hlay := gcLoops_arrU64_layout N; unfold gcArrU64Ty at hlay; simp only [Int.ofNat_eq_natCast] at hlay; rw [hlay] at hres1; dsimp only at hres1
  cases hvsz : Target.validSize X86_64 (gcArrU64Sz N)
  · simp only [hvsz, Bool.not_false, ↓reduceIte] at hres1; cases hres1
  · simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hres1
    dsimp only [gcU64Pointee] at hres1; simp only [Bool.true_or] at hres1
    rw [show arrayUnsafeCells gcSz8 (N : Int).toNat [] = [] from gcLoops_arrayUnsafeCells_nil gcSz8 N] at hres1
    injection hres1 with hres1'; rw [← hres1']; exact ⟨rfl, rfl⟩

private noncomputable def arraySumPt1 : PolyTyId := arraySumLocalPt 1
private noncomputable def arraySumPtArr : PolyTyId := match containersBundle.polyTypes.toList[arraySumPt1]? with | some (.Ref .Immutable pa) => pa | _ => 0
private noncomputable def arraySumPtU64 : PolyTyId := match containersBundle.polyTypes.toList[arraySumPtArr]? with | some (.Array pu _) => pu | _ => 0

private theorem gcLoops_resolve_arraySumPt1 {b : PolyBundle} (hb_pt : b.polyTypes = containersBundle.polyTypes)
    {N : Nat} {env : MonoEnv} {rty1 : ResolvedTy} (hc0 : env.constArgs[0]? = some (Int.ofNat N))
    (hres1 : MiniRust.Poly.resolvePoly? X86_64 b env (arraySumLocalPt 1) = .ok rty1) :
    rty1.ty = gcRefShrArrU64Ty N ∧ Target.validSize X86_64 (gcArrU64Sz N) = true :=
  gcLoops_resolve_arraySumPt1_fuel 61 (p1 := arraySumPt1) (arrPt := arraySumPtArr) (u64Pt := arraySumPtU64)
    (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) hc0 hres1

private theorem gcLoops_resolve_arraySumArrTy_fuel {b : PolyBundle} (f : Nat) {N : Nat} {env : MonoEnv} {pt elemPt : PolyTyId}
    (hgp : getPolyTy? b pt = .ok (.Array elemPt (.Var 0 0))) (hge : getPolyTy? b elemPt = .ok (.Int gcU64Int))
    (hc0 : env.constArgs[0]? = some (Int.ofNat N)) (hvsz : Target.validSize X86_64 (gcArrU64Sz N) = true) :
    (MiniRust.Poly.resolvePoly? X86_64 b env pt false (f + 2) true true).map (·.ty) = .ok (gcArrU64Ty N) := by
  have hnn : ¬ ((N : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg N)
  unfold MiniRust.Poly.resolvePoly?; rw [hgp]
  simp only [MiniRust.Poly.resolveConstInt?, hc0, bne_self_eq_false, Bool.false_eq_true, Bind.bind, Except.bind, Pure.pure, Except.pure, Int.ofNat_eq_natCast, hnn, ↓reduceIte]
  rw [gcLoops_resolvePoly?_u64_fuel f hge]; dsimp only
  have hlay := gcLoops_arrU64_layout N; unfold gcArrU64Ty at hlay; simp only [Int.ofNat_eq_natCast] at hlay; rw [hlay]; dsimp only
  simp only [hvsz, Bool.not_true, Bool.false_eq_true, ↓reduceIte, gcU64Pointee, gcLoops_arrayUnsafeCells_nil, Except.map]; rfl

private theorem gcLoops_resolve_arraySumArrTy {b : PolyBundle} {N : Nat} {env : MonoEnv} {pt : PolyTyId}
    (hc0 : env.constArgs[0]? = some (Int.ofNat N)) (hvsz : Target.validSize X86_64 (gcArrU64Sz N) = true)
    (hlow : TyLowers containersCrate 8 b gcArrVar0U64LlbcTy pt) : resolvePolyTy? X86_64 b env pt = .ok (gcArrU64Ty N) := by
  dsimp only [TyLowers, checkTyLowers, gcArrVar0U64LlbcTy] at hlow; rw [checkTyLowersAux.eq_def] at hlow
  cases hp : b.polyTypes[pt]? with
  | none => simp [hp] at hlow
  | some pd =>
    rw [hp] at hlow; cases pd <;> try (cases hlow; done)
    next elemPt cntConst =>
      dsimp only at hlow; obtain ⟨hlow_e, hlow_c⟩ := (Bool.and_eq_true _ _).mp hlow
      have hcnt : cntConst = .Var 0 0 := by
        rw [checkConstLowersAux.eq_def] at hlow_c; cases cntConst with
        | Var d i => dsimp only [llbcDbVarEq] at hlow_c; obtain ⟨hd, hi⟩ := (Bool.and_eq_true _ _).mp hlow_c; rw [← beq_iff_eq.mp hd, ← beq_iff_eq.mp hi]
        | _ => cases hlow_c
      subst hcnt
      have hgp : getPolyTy? b pt = .ok (.Array elemPt (.Var 0 0)) := by unfold getPolyTy?; obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hp; simp only [hlt, ↓reduceDIte, hget]; rfl
      have hge : getPolyTy? b elemPt = .ok (.Int gcU64Int) := by
        rw [checkTyLowersAux.eq_def] at hlow_e; cases hpe : b.polyTypes[elemPt]? with
        | none => simp [hpe] at hlow_e
        | some pde =>
          rw [hpe] at hlow_e; cases pde <;> try (cases hlow_e; done)
          next mit => dsimp only at hlow_e; rw [beq_iff_eq] at hlow_e; subst hlow_e; unfold getPolyTy?; obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hpe; simp only [hlt, ↓reduceDIte, hget]; rfl
      exact gcLoops_resolve_arraySumArrTy_fuel 62 hgp hge hc0 hvsz

/-- Step `_dst := Copy((*_arr)[Copy(_idx)])` on `&[u64; N]`, parametric over `(N : Nat)`. -/
private theorem gcLoops_step_copy_deref_array_index
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem} {ci : AstCallerInfo X86_64 ctx}
    {TermPost : TerminationInfo → IProp GF} {F : CoPset} (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8)
    {N : Nat} (hc0 : ctx.κ.monoEnv.constArgs[0]? = some (Int.ofNat N)) (hvsz : Target.validSize X86_64 (gcArrU64Sz N) = true)
    {dst arrLoc idxLoc : Nat} {refTy pointeeTy : MiniRust.LLBC.Ty} (hpt_ty : pointeeTy = gcArrVar0U64LlbcTy)
    (vals : List UInt64) (hlen : vals.length = N) (i : Nat) (hi : i < N) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
        (.Use (.Copy
          { kind := .Projection { kind := .Projection { kind := .Local arrLoc, ty := refTy } .Deref, ty := pointeeTy }
              (.Index (.Copy { kind := .Local idxLoc, ty := .Scalar (.Integer (.Unsigned .Usize)) }) false),
            ty := .Scalar (.Integer (.Unsigned .U64)) }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst id_arr id_idx : AllocId) (ba_dst ba_arr ba_idx : Address) (dq : DFrac) (pl : MrPlace)
    (_hpl_al : pl.aligned = true) (hpl_meta : pl.ptr.metadata = none)
    (hba_pl : 0 < pl.ptr.thin_pointer.addr) (hal_pl : gcAl8.isAligned pl.ptr.thin_pointer.addr = true)
    (hinb_pl : SpecInt.inBounds (pl.ptr.thin_pointer.addr + (gcArrU64Sz N).bytes) .Unsigned (Target.ptrSize X86_64) = true) :
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr arrLoc id_arr ba_arr (gcRefShrArrU64Ty N) gcSz8 gcAl8 -∗
    localPlace X86_64 fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_arr ba_arr) (.own 1) (.Ptr pl.ptr) (gcRefShrArrU64Ty N) -∗
    live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
    live_place_pts X86_64 pc0.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) -∗
    live_place_inbounds X86_64 pl (gcArrU64Sz N) -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (vals[i]'(hlen ▸ hi)).toNat)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_arr ba_arr) (.own 1) (.Ptr pl.ptr) (gcRefShrArrU64Ty N) -∗
      live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F _ post st) := by
  iintro #Hlp_d #Hlp_a #Hlp_i Hun_d Hp_a Hp_i Hpl #Hinb_pl Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp] at hplD hrlR
  have hmD := gc_placeLowers_local hplD; subst hmD; have hmmD := gc_placeInst_local hpiD; subst hmmD
  obtain ⟨pt_arr, rfl, htyl_arr⟩ := gcLoops_opLowers_copyDerefIndex hrlR
  rw [hpt_ty] at htyl_arr
  have hres_arr := gcLoops_resolve_arraySumArrTy hc0 hvsz htyl_arr
  have hmmR : mmR = .Load (.Index (.Deref (.Load (.Local ⟨mkName arrLoc⟩)) (gcArrU64Ty N)) (.Load (.Local ⟨mkName idxLoc⟩))) := by
    cases hviR with | load _ _ hpiIdx => cases hpiIdx with | index _ _ _ _ hpdr hvoff =>
      rw [gc_valueInst_loadLocal hvoff]
      cases hpdr with | deref _ _ _ mTy hvl hr_ty =>
        rw [hres_arr] at hr_ty; injection hr_ty with hmTy; subst hmTy; rw [gc_valueInst_loadLocal hvl]
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_a Hp_i Hpl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let vi : UInt64 := vals[i]'(hlen ▸ hi)
  have hload_wp :
      iprop(localPlace X86_64 fr arrLoc id_arr ba_arr (gcRefShrArrU64Ty N) gcSz8 gcAl8 ∗
        localPlace X86_64 fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 ∗
        live_place_inbounds X86_64 pl (gcArrU64Sz N) ∗
        live_place_pts X86_64 pc0.env (stackPlace id_arr ba_arr) (.own 1) (.Ptr pl.ptr) (gcRefShrArrU64Ty N) ∗
        live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
        live_place_pts X86_64 pc0.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N)) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ F F
          st.th (.Load (.Index (.Deref (.Load (.Local ⟨mkName arrLoc⟩)) (gcArrU64Ty N)) (.Load (.Local ⟨mkName idxLoc⟩))))
          (fun mv_out ty_out => iprop(⌜mv_out = .Int (Int.ofNat vi.toNat) ∧ ty_out = gcU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_arr ba_arr) (.own 1) (.Ptr pl.ptr) (gcRefShrArrU64Ty N) ∗
            live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
            live_place_pts X86_64 pc0.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N))) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    refine lplace_index_array ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₂ := F) st.th (.Deref (.Load (.Local ⟨mkName arrLoc⟩)) (gcArrU64Ty N)) (.Load (.Local ⟨mkName idxLoc⟩)) _ _ ?_
    refine lplace_deref_ref_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName arrLoc⟩)) (gcArrU64Ty N) _ _ ?_
    iintro ⟨#Hlp_a_i, #Hlp_i_i, #Hinb_pl_i, Hp_a, Hp_i, Hpl⟩
    let D_a : IProp GF := iprop(live_place_pts X86_64 pc0.env pl dq (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) ∗
      live_place_inbounds X86_64 pl (gcArrU64Sz N))
    ihave Hlv_a := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr arrLoc id_arr ba_arr (gcRefShrArrU64Ty N) gcSz8 gcAl8 (.own 1) (.Ptr pl.ptr) D_a
      hcur (gcLoops_refShrArrU64_wf _ N hvsz) (gcLoops_iwp_checkValueDeref_ptr_arrU64 TermPost ci.tid pc0.env N pl dq _ hpl_meta) $$
      Hlp_a_i Hp_a [Hpl]; · (dsimp only [D_a]; iframe Hpl Hinb_pl_i)
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_i] Hlv_a
    iintro %va %tya ⟨⟨%hva, %htya⟩, Hp_a, Hpl, _⟩; subst hva htya
    have harr_lay_ret := Ty.layout_eq_ret_of_layout? X86_64 (gcArrU64Ty N) _ (gcLoops_arrU64_layout N)
    iexists (.Ref .Immutable (gcArrU64Pointee N)), (gcArrU64Pointee N), pl, dq,
      (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))), (gcArrU64Ty N), (gcArrU64Sz N), gcAl8,
      (.Sized (gcArrU64Sz N) gcAl8), gcAl8
    isplitr; { ipureintro; refine ⟨rfl, rfl, rfl, ?_, ?_, gcLoops_arrU64_layout N, harr_lay_ret, ?_, hal_pl⟩ <;> (rw [hpl_meta]; rfl) }
    isplitl [Hpl]; { iexact Hpl }; isplitr; { iexact Hinb_pl_i }
    iintro Hpl
    ihave Hlv_i := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat i))
      hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_i_i Hp_i
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_a Hpl] Hlv_i
    iintro %vidx %tyidx ⟨⟨%hvidx, _⟩, Hp_i⟩; subst hvidx
    icases ptr_inbounds_alive_of_live_place_pts_sized pc0.env pl dq
      (.Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))) (gcArrU64Ty N) (gcArrU64Sz N) gcAl8
      (gcLoops_arrU64_layout N) $$ [Hpl] with ⟨%dq_al, HpiN, Hclose_pi⟩; · iframe Hpl Hinb_pl_i
    let off_i : Specr.Size := ⟨i * gcSz8.raw⟩
    have hoff_le : off_i.bytes ≤ (gcArrU64Sz N).bytes := by
      simp only [off_i, gcArrU64Sz, gcSz8, Size.bytes, Int.ofNat_eq_natCast]; omega
    icases ptr_inbounds_alive_shrink pl.ptr.thin_pointer off_i.bytes (gcArrU64Sz N).bytes dq_al
      (Int.natCast_nonneg _) hoff_le $$ HpiN with ⟨Hpi_i, HrestoreN⟩
    have hmul_i : gcSz8.mulM (Int.ofNat i) = .ret off_i := gcLoops_size8_mulM i
    have h8N_lt : 8 * N < 2 ^ 63 := gcLoops_lt_2pow63_of_inBounds_signed hvsz
    have hinb_off_s : SpecInt.inBounds off_i.bytes .Signed (Target.ptrSize X86_64) = true :=
      gcLoops_inBounds_signed_of_lt_2pow63 (show i * 8 < 2 ^ 63 by omega)
    have hinb_off_u := specInt_inBounds_unsigned_le (Int.add_nonneg (Int.le_of_lt hba_pl) (Int.natCast_nonneg _)) (Int.add_le_add_left hoff_le _) hinb_pl
    iexists gcU64Ty, (Int.ofNat N), (Int.ofNat i), (.Sized gcSz8 gcAl8), gcSz8, off_i,
      (.Sized (gcArrU64Sz N) gcAl8), (gcArrU64Sz N), dq_al
    isplitr
    · ipureintro; exact ⟨rfl, rfl, Int.natCast_nonneg i, Int.ofNat_lt.mpr hi, rfl, rfl, hmul_i,
        harr_lay_ret, by rw [hpl_meta]; rfl, show off_i.raw ≤ 8 * N by change i * 8 ≤ 8 * N; omega, hinb_off_s, hinb_off_u⟩
    isplitl [Hpi_i]; { iexact Hpi_i }
    iintro Hpi_i'; ihave Hpl := Hclose_pi $$ (HrestoreN $$ Hpi_i')
    have hget_vi : (vals.map fun v => (Value.Int (Int.ofNat v.toNat) : MrValue))[i]? = some (.Int (Int.ofNat vi.toNat)) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (hlen ▸ hi)]; rfl
    irevert Hpl; dsimp only [gcArrU64Ty]; iintro Hpl
    icases live_place_pts_array_elem_acc_read pc0.env pl dq (vals.map fun v => .Int (Int.ofNat v.toNat)) gcU64Ty (Int.ofNat N) gcSz8 gcAl8
      i (.Int (Int.ofNat vi.toNat)) (gcLoops_arrU64_wf _ N hvsz) gc_u64_layout hget_vi $$ Hpl with ⟨Helem, Hclose_elem⟩
    iexists dq, (.Int (Int.ofNat vi.toNat))
    isplitr; { ipureintro; exact ⟨gc_u64_wf _, gc_u64_noSafePtrs⟩ }; isplitl [Helem]; { iexact Helem }
    iintro Helem; ihave Hpl := Hclose_elem $$ Helem
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_a Hp_i Hpl
  ihave Hlw := hload_wp $$ [Hp_a Hp_i Hpl]; · iframe Hlp_a Hlp_i Hinb_pl Hp_a Hp_i Hpl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hlw
  iintro %mv_o %ty_o ⟨⟨%hmv_o, %hty_o⟩, Hp_a, Hp_i, Hpl⟩; subst hmv_o hty_o
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { iapply (gc_u64_val_valid pc0.env vi) }
  rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate (.Scalar (.Integer (.Unsigned .U64))))) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_a Hp_i Hpl %st' %hsr'

private theorem gcLoops_mapM_except_congr {ε α β : Type} {f g : α → Except ε β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      gcLoops_mapM_except_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private def gcLoops_isClosedScalarPty (bundle : PolyBundle) (t : PolyTyId) : Bool :=
  match bundle.polyTypes.toList[t]? with
  | some (.Int _) | some .Bool => true
  | _ => false

private def gcLoops_isClosedBuiltinTraitRef (bundle : PolyBundle) : Nat → TraitRefId → Bool
  | 0, _ => false
  | cf + 1, x =>
    match bundle.traitRefs.toList[x]? with
    | some (.BuiltinOrAuto _ true _ _ _ _) => true
    | some (.BuiltinOrAuto _ false parents [] self? _) =>
      (match self? with
       | none => true
       | some s => gcLoops_isClosedScalarPty bundle s) &&
      parents.all (gcLoops_isClosedBuiltinTraitRef bundle cf)
    | _ => false

private theorem gcLoops_indep_scalar {b : PolyBundle}
    (hb_pt : b.polyTypes = containersBundle.polyTypes)
    (pt : PolyTyId) (cArgs : List Int) {ap b1 b2 : Bool} (f : Nat)
    (h : gcLoops_isClosedScalarPty containersBundle pt = true) :
    MiniRust.Poly.resolvePoly? X86_64 b { tyArgs := [], constArgs := cArgs, traitArgs := [] } pt ap (f + 1) b1 b2 =
      MiniRust.Poly.resolvePoly? X86_64 b emptyMonoEnv pt ap (f + 1) b1 b2 := by
  unfold gcLoops_isClosedScalarPty at h; rw [← hb_pt, Array.getElem?_toList] at h
  cases hp : b.polyTypes[pt]? with
  | none => rw [hp] at h; cases h
  | some pd =>
    rw [hp] at h
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hp
    have hg : getPolyTy? b pt = .ok pd := by unfold getPolyTy?; simp only [hlt, ↓reduceDIte, hget]; rfl
    cases pd <;> try (cases h; done)
    · unfold MiniRust.Poly.resolvePoly?; rw [hg]; rfl
    · unfold MiniRust.Poly.resolvePoly?; rw [hg]; rfl

private theorem gcLoops_indep_prim_fuel {b : PolyBundle} (f : Nat) (pt : PolyTyId) (cArgs : List Int)
    (hg : getPolyTy? b pt = .ok (.Int gcU64Int) ∨ getPolyTy? b pt = .ok .Bool) :
    MiniRust.Poly.resolvePoly? X86_64 b { tyArgs := [], constArgs := cArgs, traitArgs := [] } pt false (f + 1) true true =
      MiniRust.Poly.resolvePoly? X86_64 b emptyMonoEnv pt false (f + 1) true true := by
  rcases hg with hgd | hgd <;> (unfold MiniRust.Poly.resolvePoly?; rw [hgd]; rfl)

private theorem gcLoops_indep_traitRef_fuel {b : PolyBundle}
    (hb_pt : b.polyTypes = containersBundle.polyTypes) (hb_tr : b.traitRefs = containersBundle.traitRefs) (cArgs : List Int) :
    ∀ (cf f : Nat) (x : TraitRefId), gcLoops_isClosedBuiltinTraitRef containersBundle cf x = true →
      resolveTraitRefWithParents? X86_64 b { tyArgs := [], constArgs := cArgs, traitArgs := [] } x (f + 3 * cf + 1) =
        resolveTraitRefWithParents? X86_64 b emptyMonoEnv x (f + 3 * cf + 1)
  | 0, _, _, h => by cases h
  | cf + 1, f, x, h => by
    let env₁ : MonoEnv := { tyArgs := [], constArgs := cArgs, traitArgs := [] }
    unfold gcLoops_isClosedBuiltinTraitRef at h; rw [← hb_tr, Array.getElem?_toList] at h
    rw [show f + 3 * (cf + 1) + 1 = ((f + 2) + 3 * cf + 1) + 1 by omega]
    cases hgx : b.traitRefs[x]? with
    | none => rw [hgx] at h; cases h
    | some td =>
      rw [hgx] at h; obtain ⟨hlt_x, hget_x⟩ := Array.getElem?_eq_some_iff.mp hgx
      have hgd_x : getTraitRefDef? b x = .ok td := by unfold getTraitRefDef?; simp only [hlt_x, ↓reduceDIte, hget_x]; rfl
      cases td <;> try (cases h; done)
      next tid isNoop parents assocs self? isCC =>
        cases isNoop
        · cases assocs <;> try (cases h; done)
          dsimp only at h; obtain ⟨hself, hpar⟩ := (Bool.and_eq_true _ _).mp h
          have hf_sub : (f + 2) + 3 * cf + 1 = (f + 3 * cf) + 3 := by omega
          have hpar_eq : parents.mapM (resolveTraitRefWithParents? X86_64 b env₁ · ((f + 2) + 3 * cf + 1)) =
              parents.mapM (resolveTraitRefWithParents? X86_64 b emptyMonoEnv · ((f + 2) + 3 * cf + 1)) :=
            gcLoops_mapM_except_congr fun p hp => gcLoops_indep_traitRef_fuel hb_pt hb_tr cArgs cf (f + 2) p (List.all_eq_true.mp hpar p hp)
          conv => lhs; unfold resolveTraitRefWithParents?
          conv => rhs; unfold resolveTraitRefWithParents?
          rw [hgd_x]; dsimp only [Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil]
          change _ = _; rw [hpar_eq]
          cases self? with
          | none => rfl
          | some s =>
            dsimp only at hself ⊢; have hs_sc : gcLoops_isClosedScalarPty containersBundle s = true := hself
            unfold gcLoops_isClosedScalarPty at hself; rw [← hb_pt, Array.getElem?_toList] at hself
            cases hs : b.polyTypes[s]? with
            | none => rw [hs] at hself; cases hself
            | some pds =>
              rw [hs] at hself; obtain ⟨hlt_s, hget_s⟩ := Array.getElem?_eq_some_iff.mp hs
              have hgs : getPolyTy? b s = .ok pds := by unfold getPolyTy?; simp only [hlt_s, ↓reduceDIte, hget_s]; rfl
              have hdisc : resolveDiscriminantIntTy? X86_64 b env₁ s ((f + 2) + 3 * cf + 1) =
                  resolveDiscriminantIntTy? X86_64 b emptyMonoEnv s ((f + 2) + 3 * cf + 1) := by
                rw [hf_sub]; unfold resolveDiscriminantIntTy? resolveDiscriminantIntTyAndKind?; dsimp only [env₁]
                rw [gcLoops_indep_scalar hb_pt s cArgs (f + 3 * cf) hs_sc]
              have hmk : resolveMetaKind? X86_64 b env₁ s ((f + 2) + 3 * cf + 1) = resolveMetaKind? X86_64 b emptyMonoEnv s ((f + 2) + 3 * cf + 1) := by
                cases pds <;> try (cases hself; done)
                · unfold resolveMetaKind?; rw [hgs]; rfl
                · unfold resolveMetaKind?; rw [hgs]; rfl
              have hnk : evalPolyNominalTyKey X86_64 b env₁ s ((f + 2) + 3 * cf + 1) = evalPolyNominalTyKey X86_64 b emptyMonoEnv s ((f + 2) + 3 * cf + 1) := by
                cases pds <;> try (cases hself; done)
                · unfold evalPolyNominalTyKey; rw [hs]
                · unfold evalPolyNominalTyKey; rw [hs]
              dsimp only [env₁] at hdisc hmk hnk; rw [hdisc, hmk, hnk]; rfl
        · conv => lhs; unfold resolveTraitRefWithParents?
          conv => rhs; unfold resolveTraitRefWithParents?
          rw [hgd_x]; rfl

private theorem gcLoops_indep_adt3_fuel {b : PolyBundle}
    (hb_pt : b.polyTypes = containersBundle.polyTypes) (hb_tr : b.traitRefs = containersBundle.traitRefs)
    (f : Nat) (pt p0 p1 : PolyTyId) (tr0 tr1 tr2 : TraitRefId) (cArgs : List Int)
    (hgd : getPolyTy? b pt = .ok (.Adt 3 [p0, p1] [] [tr0, tr1, tr2]))
    (hgp0 : getPolyTy? b p0 = .ok (.Int gcU64Int)) (hgp1 : getPolyTy? b p1 = .ok .Bool)
    (htr_bool : ([tr0, tr1, tr2].all (gcLoops_isClosedBuiltinTraitRef containersBundle 4)) = true) :
    MiniRust.Poly.resolvePoly? X86_64 b { tyArgs := [], constArgs := cArgs, traitArgs := [] } pt false (f + 14) true true =
      MiniRust.Poly.resolvePoly? X86_64 b emptyMonoEnv pt false (f + 14) true true := by
  let env₁ : MonoEnv := { tyArgs := [], constArgs := cArgs, traitArgs := [] }
  conv => lhs; unfold MiniRust.Poly.resolvePoly?
  conv => rhs; unfold MiniRust.Poly.resolvePoly?
  rw [hgd]; dsimp only [Bind.bind, Except.bind, List.zipIdx, Pure.pure, Except.pure]
  cases fa : findAdt? b 3 with
  | error _ => rfl
  | ok adt3 =>
    simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hf13 : f + 13 = (f + 12) + 1 := by omega
    have hf_tr : f + 13 = f + 3 * 4 + 1 := by omega
    have hr0_1 := gcLoops_resolvePoly?_u64_fuel (env := env₁) (ap := false || !adtUsesTypeVarByValue b adt3 0)
      (b1 := true && b.hasPointeeOnly && adtUsesTypeVarByValue b adt3 0 (includeZeroArray := true)) (b2 := true) (f + 12) hgp0
    have hr0_2 := gcLoops_resolvePoly?_u64_fuel (env := emptyMonoEnv) (ap := false || !adtUsesTypeVarByValue b adt3 0)
      (b1 := true && b.hasPointeeOnly && adtUsesTypeVarByValue b adt3 0 (includeZeroArray := true)) (b2 := true) (f + 12) hgp0
    have hr1_1 := gcLoops_resolvePoly?_bool_fuel (env := env₁) (ap := false || !adtUsesTypeVarByValue b adt3 1)
      (b1 := true && b.hasPointeeOnly && adtUsesTypeVarByValue b adt3 1 (includeZeroArray := true)) (b2 := true) (f + 12) hgp1
    have hr1_2 := gcLoops_resolvePoly?_bool_fuel (env := emptyMonoEnv) (ap := false || !adtUsesTypeVarByValue b adt3 1)
      (b1 := true && b.hasPointeeOnly && adtUsesTypeVarByValue b adt3 1 (includeZeroArray := true)) (b2 := true) (f + 12) hgp1
    have htr0 := gcLoops_indep_traitRef_fuel hb_pt hb_tr cArgs 4 f tr0 (List.all_eq_true.mp htr_bool tr0 (by simp))
    have htr1 := gcLoops_indep_traitRef_fuel hb_pt hb_tr cArgs 4 f tr1 (List.all_eq_true.mp htr_bool tr1 (by simp))
    have htr2 := gcLoops_indep_traitRef_fuel hb_pt hb_tr cArgs 4 f tr2 (List.all_eq_true.mp htr_bool tr2 (by simp))
    dsimp only [env₁] at hr0_1 hr1_1; rw [hf13] at *; rw [hr0_1, hr0_2, hr1_1, hr1_2]; dsimp only
    rw [← hf13, hf_tr] at *; rw [htr0, htr1, htr2]; rfl

private noncomputable def gcLoops_adt3Args (pt : PolyTyId) : PolyTyId × PolyTyId × TraitRefId × TraitRefId × TraitRefId :=
  match containersBundle.polyTypes.toList[pt]? with | some (.Adt 3 [a, p1] [] [t0, t1, t2]) => (a, p1, t0, t1, t2) | _ => (0, 0, 0, 0, 0)
private noncomputable def arraySumAdt10 := gcLoops_adt3Args (arraySumLocalPt 10)
private noncomputable def arraySumAdt12 := gcLoops_adt3Args (arraySumLocalPt 12)

private theorem gcLoops_resolve_arraySumNonParamLocal
    {b : PolyBundle} (hb_pt : b.polyTypes = containersBundle.polyTypes) (hb_tr : b.traitRefs = containersBundle.traitRefs)
    {env : MonoEnv} (k : Nat) (expected : MiniRust.Ty)
    (hchk : MiniRust.Poly.resolvePolyTy? X86_64 b emptyMonoEnv (arraySumLocalPt k) = .ok expected)
    {rty : ResolvedTy} (hres : MiniRust.Poly.resolvePoly? X86_64 b env (arraySumLocalPt k) = .ok rty)
    (henv_shape : env = { tyArgs := [], constArgs := env.constArgs, traitArgs := [] })
    (hk : k ∈ ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat)) : rty.ty = expected := by
  have hindep : MiniRust.Poly.resolvePoly? X86_64 b { tyArgs := [], constArgs := env.constArgs, traitArgs := [] }
      (arraySumLocalPt k) = MiniRust.Poly.resolvePoly? X86_64 b emptyMonoEnv (arraySumLocalPt k) := by
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inr (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inr (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_adt3_fuel hb_pt hb_tr 50 _ arraySumAdt10.1 arraySumAdt10.2.1 arraySumAdt10.2.2.1 arraySumAdt10.2.2.2.1 arraySumAdt10.2.2.2.2 _
        (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (by gc_kernel_cbv)
    · exact gcLoops_indep_prim_fuel 63 _ _ (Or.inl (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)))
    · exact gcLoops_indep_adt3_fuel hb_pt hb_tr 50 _ arraySumAdt12.1 arraySumAdt12.2.1 arraySumAdt12.2.2.1 arraySumAdt12.2.2.2.1 arraySumAdt12.2.2.2.2 _
        (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList hb_pt (by gc_kernel_cbv)) (by gc_kernel_cbv)
  rw [henv_shape, hindep] at hres; unfold MiniRust.Poly.resolvePolyTy? at hchk; rw [hres] at hchk; injection hchk

/-- Verified const-generic structured LLBC AST specification for `array_sum<const N: usize>(arr: &[u64; N]) -> u64` (`fun[0]`). -/
theorem arraySum_constGeneric_lfn_wp
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (N : Nat) (hN : N < 2 ^ 64)
    (κ : InstCtx X86_64 GF pc sem)
    (hκ_ty : κ.tyArgs = []) (hκ_const : κ.constArgs = [Int.ofNat N]) (hκ_tr : κ.traitArgs = [])
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl arraySumPf κ.monoEnv mfn)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hadd_ready : ∀ fp callee fnName calleeMfn,
      gcLoops_isAddOvFp fp = true → FnPtrLowers containersCrate 8 pc.bundle fp callee →
      CalleeInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv callee (some fnName) →
      pc.env.prog.functions.get fnName = some calleeMfn → AddOverflowCalleeReady pc TermPost calleeMfn)
    (dq : DFrac) (pl : MrPlace) (vals : List UInt64) (hlen : vals.length = N) (hnoov : (vals.map UInt64.toNat).sum < 2 ^ 64)
    (hb_pt : pc.bundle.polyTypes = containersBundle.polyTypes := by rfl)
    (hb_tr : pc.bundle.traitRefs = containersBundle.traitRefs := by rfl)
    (hlower : AstFunLowered containersCrate 8 pc.bundle arraySumFd arraySumPf := by gc_prove_lowered)
    (htup10 : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt 10) = .ok gcTupleU64BoolTy := by gc_cbv)
    (htup12 : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt 12) = .ok gcTupleU64BoolTy := by gc_cbv) :
    ⊢@{IProp GF} lfn_wp pc TermPost mfn (arraySumConstGenericSpec pc N dq pl vals hlen hN hnoov) := by
  let ctx : AstFunCtx X86_64 GF pc sem :=
    AstFunCtx.ofStandard κ tbl containersCrate 8 arraySumFd arraySumSb arraySumPf mfn
      containers_widePtrWf (gc_body_eq_some_getD _ (by gc_kernel_cbv)) hlower hstd arraySum_noDrop_forall
  have hmenv_c0 : κ.monoEnv.constArgs[0]? = some (Int.ofNat N) := by simp [InstCtx.monoEnv, hκ_const]
  have hmenv_shape : κ.monoEnv = { tyArgs := [], constArgs := κ.monoEnv.constArgs, traitArgs := [] } := by simp [InstCtx.monoEnv, hκ_ty, hκ_tr]
  have hsc_u64 : ∀ k, gcLoops_isSomePolyTy containersBundle.polyTypes.toList[arraySumLocalPt k]? (.Int gcU64Int) = true →
      MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt k) = .ok gcU64Ty := fun k hg => by
    unfold MiniRust.Poly.resolvePolyTy?; rw [gcLoops_resolvePoly?_u64_fuel 63 (gcLoops_getPolyTy?_of_toList hb_pt hg)]; rfl
  have hsc_bool : ∀ k, gcLoops_isSomePolyTy containersBundle.polyTypes.toList[arraySumLocalPt k]? .Bool = true →
      MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt k) = .ok .Bool := fun k hg => by
    unfold MiniRust.Poly.resolvePolyTy?; rw [gcLoops_resolvePoly?_bool_fuel 63 (gcLoops_getPolyTy?_of_toList hb_pt hg)]; rfl
  have hloc_ty : ∀ (k : Nat) (ty : MiniRust.Ty), k ∈ ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat) →
      (k, arraySumLocalPt k) ∈ arraySumPf.locals → MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt k) = .ok ty →
      ctx.mfn.locals.get ⟨mkName k⟩ = some ty := fun k ty hk hmem hchk => by
    rcases hstd.locals_ok k (arraySumLocalPt k) hmem with ⟨rty, hres, hmfn_lk⟩
    rwa [gcLoops_resolve_arraySumNonParamLocal hb_pt hb_tr k ty hchk hres hmenv_shape hk] at hmfn_lk
  have hmfn_l0 : ctx.mfn.locals.get ⟨mkName 0⟩ = some gcU64Ty := hloc_ty 0 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 0 (by gc_kernel_cbv))
  have hmfn_l2 : ctx.mfn.locals.get ⟨mkName 2⟩ = some gcU64Ty := hloc_ty 2 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 2 (by gc_kernel_cbv))
  have hmfn_l3 : ctx.mfn.locals.get ⟨mkName 3⟩ = some gcU64Ty := hloc_ty 3 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 3 (by gc_kernel_cbv))
  have hmfn_l4 : ctx.mfn.locals.get ⟨mkName 4⟩ = some .Bool := hloc_ty 4 .Bool (by simp) (by gc_cbv) (hsc_bool 4 (by gc_kernel_cbv))
  have hmfn_l5 : ctx.mfn.locals.get ⟨mkName 5⟩ = some gcU64Ty := hloc_ty 5 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 5 (by gc_kernel_cbv))
  have hmfn_l6 : ctx.mfn.locals.get ⟨mkName 6⟩ = some gcU64Ty := hloc_ty 6 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 6 (by gc_kernel_cbv))
  have hmfn_l7 : ctx.mfn.locals.get ⟨mkName 7⟩ = some gcU64Ty := hloc_ty 7 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 7 (by gc_kernel_cbv))
  have hmfn_l8 : ctx.mfn.locals.get ⟨mkName 8⟩ = some gcU64Ty := hloc_ty 8 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 8 (by gc_kernel_cbv))
  have hmfn_l9 : ctx.mfn.locals.get ⟨mkName 9⟩ = some .Bool := hloc_ty 9 .Bool (by simp) (by gc_cbv) (hsc_bool 9 (by gc_kernel_cbv))
  have hmfn_l10 : ctx.mfn.locals.get ⟨mkName 10⟩ = some gcTupleU64BoolTy := hloc_ty 10 gcTupleU64BoolTy (by simp) (by gc_cbv) htup10
  have hmfn_l11 : ctx.mfn.locals.get ⟨mkName 11⟩ = some gcU64Ty := hloc_ty 11 gcU64Ty (by simp) (by gc_cbv) (hsc_u64 11 (by gc_kernel_cbv))
  have hmfn_l12 : ctx.mfn.locals.get ⟨mkName 12⟩ = some gcTupleU64BoolTy := hloc_ty 12 gcTupleU64BoolTy (by simp) (by gc_cbv) htup12
  rcases hstd.locals_ok 1 (arraySumLocalPt 1) (by gc_cbv) with ⟨rty1, hres1, hmfn_l1⟩
  have ⟨hr1_eq, hvsz⟩ := gcLoops_resolve_arraySumPt1 hb_pt hmenv_c0 hres1
  rw [hr1_eq] at hmfn_l1
  change ctx.mfn.locals.get ⟨mkName 1⟩ = some (gcRefShrArrU64Ty N) at hmfn_l1
  have hmfn_args : ctx.mfn.args = [⟨mkName 1⟩] := hstd.args_eq
  have hmfn_ret : ctx.mfn.ret = ⟨mkName 0⟩ := hstd.ret_eq
  have hac : ctx.sb.argCount = 1 := show arraySumSb.argCount = 1 by gc_cbv
  have hns0 : Bool.or (0 == 0) (decide (0 ≤ ctx.sb.argCount)) = true := rfl
  have hns : ∀ (k : Nat), k ≥ 2 → Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false := fun k hk => by
    rw [hac]; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  let spec : LFnSpec GF := arraySumConstGenericSpec pc N dq pl vals hlen hN hnoov
  change ⊢@{IProp GF} lfn_wp pc TermPost ctx.mfn spec
  iapply (lfn_wp_of_AstFun_ctx ctx TermPost spec iprop(emp))
  · intro ci ret_ptr arg_ptrs args hap _
    dsimp only [spec, arraySumConstGenericSpec]; iintro _ Hpre
    icases Hpre with ⟨%⟨heq_args, hpl_al, hpl_meta, hba_pl, hal_pl, hinb_pl⟩, Hpl, #Hinb_pl⟩; subst heq_args
    let arrVal : MrValue := .Tuple (vals.map fun v => .Int (Int.ofNat v.toNat))
    let D : IProp GF := iprop(live_place_pts X86_64 pc.env pl dq arrVal (gcArrU64Ty N) ∗ live_place_inbounds X86_64 pl (gcArrU64Sz N))
    iexists D
    isplitr; · (ipureintro; rw [hmfn_args]; exact ⟨gcRefShrArrU64Ty N, hmfn_l1, gcLoops_refShrArrU64_wf _ N hvsz, rfl,
      .inr (gcLoops_iwp_checkValueDeref_ptr_arrU64 TermPost ci.tid pc.env N pl dq _ hpl_meta), trivial⟩)
    isplitl [Hpl]; · (dsimp only [D]; iframe Hpl Hinb_pl)
    iintro %fr0 %st0 %hp Hret Hargs HtokRet ⟨Hpl, _⟩
    have hap' : arg_ptrs.length = 1 := by rwa [hac] at hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    irevert Hargs; rw [hmfn_args]; unfold live_frame_args_pts
    dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
    have hret_ty_eq : ci.callee_ret_ty = gcU64Ty := Option.some.inj (Eq.symm ((hmfn_ret ▸ hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret
    icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, gc_u64_layout] at hlay0; cases hlay0
    iunfold live_frame_arg_pts at Ha1
    icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = gcRefShrArrU64Ty N := by
      dsimp only at hfty1; rw [hp.2.1] at hfty1; rw [hmfn_l1] at hfty1; exact (Option.some.inj hfty1).symm
    subst hfty1'; rw [gcLoops_refShrArrU64_layout N] at hlay1; cases hlay1
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
    icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz8 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
      MainLocals.of_perm_sorted hp.2.2.2.2.2.1 (by have hpm := hp.2.2.2.2.1; rwa [hmfn_ret, hmfn_args, hret_eq, hp1_eq] at hpm)
    have hst0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by
      simpa only [List.append_assoc] using hp.1
    ast_unfold_body
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) hns0); iintro %st1 %hst1
    iapply (gc_step_sl 9 .Bool gcSz1 gcAl1 fr0 (hst1.trans hst0_th) hp.2.1 hlocs0 (hns 9 (by decide)) hmfn_l9 gc_bool_layout (gc_bool_wf _) rfl)
    iintro %id9 %ba9 %fr_s9 %st_s9 %⟨_, _, _, hfn_s9, hlocs_s9, hst_s9⟩ Htok9 Hun9 #Hinfo9
    iapply (gc_step_sl 10 gcTupleU64BoolTy gcSz16 gcAl8 fr_s9 hst_s9 hfn_s9 hlocs_s9 (hns 10 (by decide)) hmfn_l10 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
    iintro %id10 %ba10 %fr_s10 %st_s10 %⟨hba10, hal10, hinb10, hfn_s10, hlocs_s10, hst_s10⟩ Htok10 Hun10 #Hinfo10
    ihave #Hinb10 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id10 .Stack ba10 gcSz16 gcAl8 $$ Hinfo10
    iapply (gc_step_sl 12 gcTupleU64BoolTy gcSz16 gcAl8 fr_s10 hst_s10 hfn_s10 hlocs_s10 (hns 12 (by decide)) hmfn_l12 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
    iintro %id12 %ba12 %fr_s12 %st_s12 %⟨hba12, hal12, hinb12, hfn_s12, hlocs_s12, hst_s12⟩ Htok12 Hun12 #Hinfo12
    ihave #Hinb12 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id12 .Stack ba12 gcSz16 gcAl8 $$ Hinfo12
    iapply (gc_step_sl 2 gcU64Ty gcSz8 gcAl8 fr_s12 hst_s12 hfn_s12 hlocs_s12 (hns 2 (by decide)) hmfn_l2 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id2 %ba2 %fr_s2 %st_s2 %⟨_, _, _, hfn_s2, hlocs_s2, hst_s2⟩ Htok2 Hun2 #Hinfo2
    ihave #Hlp2_init := gcLoops_mkLp hfn_s2 hlocs_s2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp) $$ Hinfo2
    iapply (gcLoops_step_assign_const_u64 rfl rfl (v_int := 0) (Or.inr rfl) rfl 0 (by decide) rfl fr_s2 (by rw [hst_s2, Thread.curFrame_append_singleton]) id2 ba2) $$ Hlp2_init Hun2
    iintro Hp2 %st_a2 %hsr_a2
    rcases gcLoops_frame_step hsr_a2 hst_s2 hfn_s2 hlocs_s2 with ⟨fr_a2, hst_a2, hfn_a2, hlocs_a2, _⟩
    iapply (gc_step_sl 3 gcU64Ty gcSz8 gcAl8 fr_a2 hst_a2 hfn_a2 hlocs_a2 (hns 3 (by decide)) hmfn_l3 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id3 %ba3 %fr_s3 %st_s3 %⟨_, _, _, hfn_s3, hlocs_s3, hst_s3⟩ Htok3 Hun3 #Hinfo3
    ihave #Hlp3_init := gcLoops_mkLp hfn_s3 hlocs_s3 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp) $$ Hinfo3
    iapply (gcLoops_step_assign_const_u64 rfl rfl (v_int := 0) (Or.inl rfl) rfl 0 (by decide) rfl fr_s3 (by rw [hst_s3, Thread.curFrame_append_singleton]) id3 ba3) $$ Hlp3_init Hun3
    iintro Hp3 %st_loop %hsr_loop
    let live_loop : List (LocalName × ThinPointer (BasicProvenance Unit)) :=
      [(⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩),
       (⟨mkName 12⟩, ⟨ba12, some (id12, ())⟩), (⟨mkName 10⟩, ⟨ba10, some (id10, ())⟩),
       (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩), (⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩),
       (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)]
    rcases gcLoops_frame_step hsr_loop hst_s3 hfn_s3 (show MainLocals fr_s3.locals live_loop from hlocs_s3) with
      ⟨fr_loop0, hst_loop0, hfn_loop0, hlocs_loop0, _⟩
    let LoopSlots (i_val acc_val : Nat) : IProp GF := iprop(
      live_place_pts X86_64 pc.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat i_val)) gcU64Ty ∗
      live_place_pts X86_64 pc.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat acc_val)) gcU64Ty ∗
      live_place_pts X86_64 pc.env (stackPlace id1 p1.addr) (.own 1) (.Ptr pl.ptr) (gcRefShrArrU64Ty N) ∗
      live_place_pts X86_64 pc.env pl dq arrVal (gcArrU64Ty N) ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id9 ba9) (.own 1) .Bool ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id10 ba10) (.own 1) gcTupleU64BoolTy ∗
      live_place_pts_uninit X86_64 pc.env (stackPlace id12 ba12) (.own 1) gcTupleU64BoolTy)
    let Inv (th : Thread (BasicMem X86_64)) : IProp GF := iprop(
      ∃ (i : Nat) (fr_cur : StackFrame (BasicMem X86_64)),
        ⌜i ≤ N ∧ th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur], state := .Enabled, unwind_payloads := ci.up } ∧
          fr_cur.func = ctx.mfn ∧ MainLocals fr_cur.locals live_loop⌝ ∗
        LoopSlots i ((vals.take i |>.map UInt64.toNat).sum))
    let Q_after (th_brk : Thread (BasicMem X86_64)) : IProp GF := iprop(
      ∃ (id4 : AllocId) (ba4 : Address) (id5 : AllocId) (ba5 : Address) (fr_brk : StackFrame (BasicMem X86_64)),
        ⌜th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_brk], state := .Enabled, unwind_payloads := ci.up } ∧
          fr_brk.func = ctx.mfn ∧
          MainLocals fr_brk.locals ((⟨mkName 5⟩, ⟨ba5, some (id5, ())⟩) :: (⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop)⌝ ∗
        stackSlotTok X86_64 id4 .Stack ba4 gcSz1 gcAl1 ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id4 ba4) (.own 1) .Bool ∗
        stackSlotTok X86_64 id5 .Stack ba5 gcSz8 gcAl8 ∗ live_place_pts_uninit X86_64 pc.env (stackPlace id5 ba5) (.own 1) gcU64Ty ∗
        LoopSlots N ((vals.map UInt64.toNat).sum))
    iapply (Iris.BI.later_intro.trans (last_loop_loeb (by gc_cbv) Inv Q_after _ (.refl _)))
    isplitl [Hp2 Hp3 Hp1 Hpl Hun9 Hun10 Hun12]
    · iintro %th0 %⟨hsr0, _⟩
      rcases gcLoops_frame_step hsr0 hst_loop0 hfn_loop0 hlocs_loop0 with ⟨fr0', hth0, hfn0', hlocs0', _⟩
      iexists 0, fr0'; isplitr; · (ipureintro; exact ⟨Nat.zero_le N, hth0, hfn0', hlocs0'⟩)
      dsimp only [LoopSlots]; simp only [List.take_zero, List.map_nil, List.sum_nil]; iframe Hp2 Hp3 Hp1 Hpl Hun9 Hun10 Hun12
    isplitl []
    · iintro !> %st_body %cont %_ Hinv Hback
      icases Hinv with ⟨%i, %fr_b, %⟨hi_le, hstb_th, hfn_b, hlocs_b⟩, Hp2, Hp3, Hp1, Hpl, Hun9, Hun10, Hun12⟩
      iapply (gc_step_sl 4 .Bool gcSz1 gcAl1 fr_b hstb_th hfn_b hlocs_b (hns 4 (by decide)) hmfn_l4 gc_bool_layout (gc_bool_wf _) rfl)
      iintro %id4 %ba4 %fr_b1 %st_b1 %⟨_, _, _, hfn_b1, hlocs_b1, hst_b1⟩ Htok4 Hun4 #Hinfo4
      iapply (gc_step_sl 5 gcU64Ty gcSz8 gcAl8 fr_b1 hst_b1 hfn_b1 hlocs_b1 (hns 5 (by decide)) hmfn_l5 gc_u64_layout (gc_u64_wf _) rfl)
      iintro %id5 %ba5 %fr_b2 %st_b2 %⟨_, _, _, hfn_b2, hlocs_b2, hst_b2⟩ Htok5 Hun5 #Hinfo5
      ihave #Hlp5_b2 := gcLoops_mkLp hfn_b2 hlocs_b2 5 id5 ba5 gcU64Ty gcSz8 gcAl8 hmfn_l5 (by simp) $$ Hinfo5
      ihave #Hlp2_b2 := gcLoops_mkLp hfn_b2 hlocs_b2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
      iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hN)
        fr_b2 (by rw [hst_b2, Thread.curFrame_append_singleton]) id5 id2 ba5 ba2) $$ Hlp5_b2 Hlp2_b2 Hun5 Hp2
      iintro Hp5 Hp2 %st_b3 %hsr_b3
      rcases gcLoops_frame_step hsr_b3 hst_b2 hfn_b2 hlocs_b2 with ⟨fr_b3, hst_b3, hfn_b3, hlocs_b3, hcur_b3⟩
      ihave #Hlp4_b3 := gcLoops_mkLp hfn_b3 hlocs_b3 4 id4 ba4 .Bool gcSz1 gcAl1 hmfn_l4 (by simp) $$ Hinfo4
      ihave #Hlp5_b3 := gcLoops_mkLp hfn_b3 hlocs_b3 5 id5 ba5 gcU64Ty gcSz8 gcAl8 hmfn_l5 (by simp) $$ Hinfo5
      iapply (gcLoops_step_lt_constVar rfl rfl hmenv_c0 (Or.inl rfl) i fr_b3 hcur_b3 id4 id5 ba4 ba5) $$ Hlp4_b3 Hlp5_b3 Hun4 Hp5
      iintro Hp4 Hp5 %st_b4 %hsr_b4
      ihave Hun5 := live_place_pts_to_uninit pc.env (stackPlace id5 ba5) (.own 1) _ gcU64Ty $$ Hp5
      rcases gcLoops_frame_step hsr_b4 hst_b3 hfn_b3 hlocs_b3 with ⟨fr_b4, hst_b4, hfn_b4, hlocs_b4, hcur_b4⟩
      ihave #Hlp4_b4 := gcLoops_mkLp hfn_b4 hlocs_b4 4 id4 ba4 .Bool gcSz1 gcAl1 hmfn_l4 (by simp) $$ Hinfo4
      let Q_sw (th_sw : Thread (BasicMem X86_64)) : IProp GF := iprop(
        ∃ fr_sw : StackFrame (BasicMem X86_64),
          ⌜i < N ∧ th_sw = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_sw], state := .Enabled, unwind_payloads := ci.up } ∧
            fr_sw.func = ctx.mfn ∧ MainLocals fr_sw.locals live_loop⌝ ∗
          LoopSlots (i + 1) ((vals.take (i + 1) |>.map UInt64.toNat).sum))
      iapply (last_switch_bool' rfl Q_sw); iintro %mSw %mmSw %⟨hop_sw, hvi_sw⟩
      rw [gc_opLowers_moveLocal hop_sw] at hvi_sw; rw [gc_valueInst_loadLocal hvi_sw]
      ihave Hlv_sw := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        st_b4.th fr_b4 4 id4 ba4 .Bool gcSz1 gcAl1 (.own 1) (.Bool (decide (i < N))) hcur_b4 (gc_bool_wf _) gc_bool_noSafePtrs $$ Hlp4_b4 Hp4
      iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid) $$
        [Htok4 Htok5 Hun5 Hp2 Hp3 Hp1 Hpl Hun9 Hun10 Hun12 Hback] Hlv_sw
      iintro %v_sw %ty_sw ⟨⟨%hv_sw, %hty_sw⟩, Hp4⟩; subst hv_sw hty_sw
      by_cases hi_lt : i < N
      · have hdec_t : decide (i < N) = true := decide_eq_true hi_lt
        rw [hdec_t]; iexists true, _; isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
        isplitr [Hback]
        · iintro %st_br %hsr_br
          rcases gcLoops_frame_step hsr_br hst_b4 hfn_b4 hlocs_b4 with ⟨fr_br, hst_br, hfn_br, hlocs_br, _⟩
          iapply (gcLoops_sd_uninit 5 gcU64Ty gcSz8 gcAl8 fr_br hst_br hfn_br hlocs_br (hns 5 (by decide)) hmfn_l5 gc_u64_layout (gc_u64_wf _) id5 ba5 (by simp)) $$ Htok5 Hun5
          iintro %fr_d5 %st_d5 %⟨hfn_d5, hlocs_d5, hst_d5⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs_d5
          rw [show gcRemoveLocal ⟨mkName 5⟩ live_loop = live_loop from rfl] at hlocs_d5
          iapply (gc_step_sl 6 gcU64Ty gcSz8 gcAl8 fr_d5 hst_d5 hfn_d5 hlocs_d5 (hns 6 (by decide)) hmfn_l6 gc_u64_layout (gc_u64_wf _) rfl)
          iintro %id6 %ba6 %fr_s6 %st_s6 %⟨_, _, _, hfn_s6, hlocs_s6, hst_s6⟩ Htok6 Hun6 #Hinfo6
          ihave #Hlp6_s6 := gcLoops_mkLp hfn_s6 hlocs_s6 6 id6 ba6 gcU64Ty gcSz8 gcAl8 hmfn_l6 (by simp) $$ Hinfo6
          ihave #Hlp3_s6 := gcLoops_mkLp hfn_s6 hlocs_s6 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
          have hacc_lt : ((vals.take i).map UInt64.toNat).sum < 2 ^ 64 := Nat.lt_of_le_of_lt (gcLoops_take_sum_le vals i) hnoov
          iapply (gcLoops_step_copy_u64 rfl rfl (Or.inl rfl) ((vals.take i).map UInt64.toNat).sum hacc_lt
            fr_s6 (by rw [hst_s6, Thread.curFrame_append_singleton]) id6 id3 ba6 ba3) $$ Hlp6_s6 Hlp3_s6 Hun6 Hp3
          iintro Hp6 Hp3 %st_a6 %hsr_a6
          rcases gcLoops_frame_step hsr_a6 hst_s6 hfn_s6 hlocs_s6 with ⟨fr_a6, hst_a6, hfn_a6, hlocs_a6, _⟩
          iapply (gc_step_sl 7 gcU64Ty gcSz8 gcAl8 fr_a6 hst_a6 hfn_a6 hlocs_a6 (hns 7 (by decide)) hmfn_l7 gc_u64_layout (gc_u64_wf _) rfl)
          iintro %id7 %ba7 %fr_s7 %st_s7 %⟨_, _, _, hfn_s7, hlocs_s7, hst_s7⟩ Htok7 Hun7 #Hinfo7
          iapply (gc_step_sl 8 gcU64Ty gcSz8 gcAl8 fr_s7 hst_s7 hfn_s7 hlocs_s7 (hns 8 (by decide)) hmfn_l8 gc_u64_layout (gc_u64_wf _) rfl)
          iintro %id8 %ba8 %fr_s8 %st_s8 %⟨_, _, _, hfn_s8, hlocs_s8, hst_s8⟩ Htok8 Hun8 #Hinfo8
          ihave #Hlp8_s8 := gcLoops_mkLp hfn_s8 hlocs_s8 8 id8 ba8 gcU64Ty gcSz8 gcAl8 hmfn_l8 (by simp) $$ Hinfo8
          ihave #Hlp2_s8 := gcLoops_mkLp hfn_s8 hlocs_s8 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
          iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hN)
            fr_s8 (by rw [hst_s8, Thread.curFrame_append_singleton]) id8 id2 ba8 ba2) $$ Hlp8_s8 Hlp2_s8 Hun8 Hp2
          iintro Hp8 Hp2 %st_a8 %hsr_a8
          rcases gcLoops_frame_step hsr_a8 hst_s8 hfn_s8 hlocs_s8 with ⟨fr_a8, hst_a8, hfn_a8, hlocs_a8, hcur_a8⟩
          ihave #Hlp9_a8 := gcLoops_mkLp hfn_a8 hlocs_a8 9 id9 ba9 .Bool gcSz1 gcAl1 hmfn_l9 (by simp [live_loop]) $$ Hinfo9
          ihave #Hlp8_a8 := gcLoops_mkLp hfn_a8 hlocs_a8 8 id8 ba8 gcU64Ty gcSz8 gcAl8 hmfn_l8 (by simp) $$ Hinfo8
          iapply (gcLoops_step_lt_constVar rfl rfl hmenv_c0 (Or.inr rfl) i fr_a8 hcur_a8 id9 id8 ba9 ba8) $$ Hlp9_a8 Hlp8_a8 Hun9 Hp8
          rw [hdec_t]; iintro Hp9 Hp8 %st_a9 %hsr_a9
          rcases gcLoops_frame_step hsr_a9 hst_a8 hfn_a8 hlocs_a8 with ⟨fr_a9, hst_a9, hfn_a9, hlocs_a9, hcur_a9⟩
          ihave #Hlp9_a9 := gcLoops_mkLp hfn_a9 hlocs_a9 9 id9 ba9 .Bool gcSz1 gcAl1 hmfn_l9 (by simp [live_loop]) $$ Hinfo9
          iapply (gcLoops_step_assert_bool_true rfl rfl rfl rfl fr_a9 hcur_a9 id9 ba9) $$ Hlp9_a9 Hp9
          iintro Hun9 %st_idx %hsr_idx
          rcases gcLoops_frame_step hsr_idx hst_a9 hfn_a9 hlocs_a9 with ⟨fr_idx, hst_idx, hfn_idx, hlocs_idx, hcur_idx⟩
          ihave #Hlp7_idx := gcLoops_mkLp hfn_idx hlocs_idx 7 id7 ba7 gcU64Ty gcSz8 gcAl8 hmfn_l7 (by simp) $$ Hinfo7
          ihave #Hlp1_idx := gcLoops_mkLp hfn_idx hlocs_idx 1 id1 p1.addr (gcRefShrArrU64Ty N) gcSz8 gcAl8 hmfn_l1 (by simp [live_loop]) $$ Hinfo1
          ihave #Hlp8_idx := gcLoops_mkLp hfn_idx hlocs_idx 8 id8 ba8 gcU64Ty gcSz8 gcAl8 hmfn_l8 (by simp) $$ Hinfo8
          iapply (gcLoops_step_copy_deref_array_index rfl rfl hmenv_c0 hvsz rfl vals hlen i hi_lt fr_idx hcur_idx
            id7 id1 id8 ba7 p1.addr ba8 dq pl hpl_al hpl_meta hba_pl hal_pl hinb_pl) $$
            Hlp7_idx Hlp1_idx Hlp8_idx Hun7 Hp1 Hp8 Hpl Hinb_pl
          iintro Hp7 Hp1 Hp8 Hpl %st_add1 %hsr_add1
          rcases gcLoops_frame_step hsr_add1 hst_idx hfn_idx hlocs_idx with ⟨fr_add1, hst_add1, hfn_add1, hlocs_add1, _⟩
          ihave #Hlp3_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
          ihave #Hlp10_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 10 id10 ba10 gcTupleU64BoolTy gcSz16 gcAl8 hmfn_l10 (by simp [live_loop]) $$ Hinfo10
          ihave #Hlp6_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 6 id6 ba6 gcU64Ty gcSz8 gcAl8 hmfn_l6 (by simp) $$ Hinfo6
          ihave #Hlp7_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 7 id7 ba7 gcU64Ty gcSz8 gcAl8 hmfn_l7 (by simp) $$ Hinfo7
          let acc_u64 : UInt64 := UInt64.ofNat ((vals.take i).map UInt64.toNat).sum
          have hacc_toNat : acc_u64.toNat = ((vals.take i).map UInt64.toNat).sum := Nat.mod_eq_of_lt hacc_lt
          have hsum_step := gcLoops_take_succ_sum vals i (hlen ▸ hi_lt)
          have hadd1_lt : acc_u64.toNat + (vals[i]'(hlen ▸ hi_lt)).toNat < 2 ^ 64 := by
            rw [hacc_toNat, ← hsum_step]; exact Nat.lt_of_le_of_lt (gcLoops_take_sum_le vals (i + 1)) hnoov
          irevert Hp6; rw [← hacc_toNat]; iintro Hp6
          iapply (gcLoops_step_checked_add false (st := st_add1) rfl rfl hfn_dom ⟨8, rfl⟩ (by gc_cbv)
            (fun callee fnName calleeMfn hfp hci hfn => hadd_ready _ callee fnName calleeMfn (by gc_cbv) hfp hci hfn)
            acc_u64 (vals[i]'(hlen ▸ hi_lt)) hadd1_lt (Or.inl rfl) (by gc_cbv) (by gc_cbv) (by gc_cbv) rfl rfl rfl
            fr_add1 hst_add1 hmfn_l10 id3 id10 id6 id7 ba3 ba10 ba6 ba7 (hlocs_add1.get (by simp [live_loop]))
            hba10 hal10 hinb10 _) $$
            Hlp3_add1 Hlp10_add1 Hlp6_add1 [Hlp7_add1] Hp3 Hun10 [Hinb10] Hp6 [Hp7]
          · dsimp only [cond]; iexact Hlp7_add1
          · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb10
          · dsimp only [cond]; iexact Hp7
          rw [hacc_toNat, ← hsum_step]; iintro Hp3 Hun10 Hp6 Hp7 %st_sd7 %hsr_sd7
          irevert Hp7; dsimp only [cond]; iintro Hp7
          rcases gcLoops_frame_step hsr_sd7 hst_add1 hfn_add1 hlocs_add1 with ⟨fr_sd7, hst_sd7, hfn_sd7, hlocs_sd7, _⟩
          iapply (gcLoops_sd_live 7 gcU64Ty gcSz8 gcAl8 fr_sd7 hst_sd7 hfn_sd7 hlocs_sd7 (hns 7 (by decide)) hmfn_l7 gc_u64_layout (gc_u64_wf _) id7 ba7 _ (by simp)) $$ Htok7 Hp7
          iintro %fr_sd6 %st_sd6 %⟨hfn_sd6, hlocs_sd6, hst_sd6⟩
          change MainLocals fr_sd6.locals ((⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: (⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop) at hlocs_sd6
          iapply (gcLoops_sd_live 6 gcU64Ty gcSz8 gcAl8 fr_sd6 hst_sd6 hfn_sd6 hlocs_sd6 (hns 6 (by decide)) hmfn_l6 gc_u64_layout (gc_u64_wf _) id6 ba6 _ (by simp)) $$ Htok6 Hp6
          iintro %fr_sd8 %st_sd8 %⟨hfn_sd8, hlocs_sd8, hst_sd8⟩
          change MainLocals fr_sd8.locals ((⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩) :: (⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop) at hlocs_sd8
          iapply (gcLoops_sd_live 8 gcU64Ty gcSz8 gcAl8 fr_sd8 hst_sd8 hfn_sd8 hlocs_sd8 (hns 8 (by decide)) hmfn_l8 gc_u64_layout (gc_u64_wf _) id8 ba8 _ (by simp)) $$ Htok8 Hp8
          iintro %fr_sl11 %st_sl11 %⟨hfn_sl11, hlocs_sl11, hst_sl11⟩
          change MainLocals fr_sl11.locals ((⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop) at hlocs_sl11
          iapply (gc_step_sl 11 gcU64Ty gcSz8 gcAl8 fr_sl11 hst_sl11 hfn_sl11 hlocs_sl11 (hns 11 (by decide)) hmfn_l11 gc_u64_layout (gc_u64_wf _) rfl)
          iintro %id11 %ba11 %fr_s11 %st_s11 %⟨_, _, _, hfn_s11, hlocs_s11, hst_s11⟩ Htok11 Hun11 #Hinfo11
          ihave #Hlp11_s11 := gcLoops_mkLp hfn_s11 hlocs_s11 11 id11 ba11 gcU64Ty gcSz8 gcAl8 hmfn_l11 (by simp) $$ Hinfo11
          ihave #Hlp2_s11 := gcLoops_mkLp hfn_s11 hlocs_s11 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
          iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hN)
            fr_s11 (by rw [hst_s11, Thread.curFrame_append_singleton]) id11 id2 ba11 ba2) $$ Hlp11_s11 Hlp2_s11 Hun11 Hp2
          iintro Hp11 Hp2 %st_add2 %hsr_add2
          rcases gcLoops_frame_step hsr_add2 hst_s11 hfn_s11 hlocs_s11 with ⟨fr_add2, hst_add2, hfn_add2, hlocs_add2, _⟩
          ihave #Hlp2_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
          ihave #Hlp12_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 12 id12 ba12 gcTupleU64BoolTy gcSz16 gcAl8 hmfn_l12 (by simp [live_loop]) $$ Hinfo12
          ihave #Hlp11_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 11 id11 ba11 gcU64Ty gcSz8 gcAl8 hmfn_l11 (by simp) $$ Hinfo11
          let i_u64 : UInt64 := UInt64.ofNat i
          have hi_toNat : i_u64.toNat = i := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le hN)
          have h1_toNat : (1 : UInt64).toNat = 1 := rfl
          have hadd2_lt : i_u64.toNat + (1 : UInt64).toNat < 2 ^ 64 := by rw [hi_toNat, h1_toNat]; exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) hN
          irevert Hp11; rw [← hi_toNat]; iintro Hp11
          iapply (gcLoops_step_checked_add true (st := st_add2) rfl rfl hfn_dom ⟨8, rfl⟩ (by gc_cbv)
            (fun callee fnName calleeMfn hfp hci hfn => hadd_ready _ callee fnName calleeMfn (by gc_cbv) hfp hci hfn)
            (src2 := 0) i_u64 1 hadd2_lt (Or.inr rfl) (by gc_cbv) (by gc_cbv) (by gc_cbv) ⟨.Unsigned .Usize, 1, rfl, rfl, rfl⟩ rfl rfl
            fr_add2 hst_add2 hmfn_l12 id2 id12 id11 id11 ba2 ba12 ba11 ba11 (hlocs_add2.get (by simp [live_loop]))
            hba12 hal12 hinb12 _) $$
            Hlp2_add2 Hlp12_add2 Hlp11_add2 [] Hp2 Hun12 [Hinb12] Hp11 []
          · dsimp only [cond]; itrivial
          · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb12
          · dsimp only [cond]; itrivial
          rw [hi_toNat, h1_toNat]; iintro Hp2 Hun12 Hp11 _ %st_sd11 %hsr_sd11
          rcases gcLoops_frame_step hsr_sd11 hst_add2 hfn_add2 hlocs_add2 with ⟨fr_sd11, hst_sd11, hfn_sd11, hlocs_sd11, _⟩
          iapply (gcLoops_sd_live 11 gcU64Ty gcSz8 gcAl8 fr_sd11 hst_sd11 hfn_sd11 hlocs_sd11 (hns 11 (by decide)) hmfn_l11 gc_u64_layout (gc_u64_wf _) id11 ba11 _ (by simp)) $$ Htok11 Hp11
          iintro %fr_sd4 %st_sd4 %⟨hfn_sd4, hlocs_sd4, hst_sd4⟩
          change MainLocals fr_sd4.locals ((⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop) at hlocs_sd4
          iapply (gcLoops_sd_live 4 .Bool gcSz1 gcAl1 fr_sd4 hst_sd4 hfn_sd4 hlocs_sd4 (hns 4 (by decide)) hmfn_l4 gc_bool_layout (gc_bool_wf _) id4 ba4 _ (by simp)) $$ Htok4 Hp4
          iintro %fr_sw %st_sw %⟨hfn_sw, hlocs_sw, hst_sw⟩; change MainLocals fr_sw.locals live_loop at hlocs_sw
          iapply last_nil; dsimp only [LAstPost.switchBranch, Q_sw, LoopSlots]
          iexists fr_sw; isplitr; { ipureintro; exact ⟨hi_lt, hst_sw, hfn_sw, hlocs_sw⟩ }; iframe Hp2 Hp3 Hp1 Hpl Hun9 Hun10 Hun12
        · iintro %th_sw %st_cont %hsr_sw Hq_sw
          icases Hq_sw with ⟨%fr_sw, %⟨hi_lt', hth_sw, hfn_sw, hlocs_sw⟩, Hslots⟩
          rcases gcLoops_frame_step hsr_sw hth_sw hfn_sw hlocs_sw with ⟨fr_c, hst_c, hfn_c, hlocs_c, _⟩
          iapply last_continue_loop_later'; inext; iintro %th_end %hsr_end
          iapply Hback $$ %th_end [Hslots]; iintro %th_next %⟨hsr_next, _⟩
          rcases gcLoops_frame_step (hsr_end.trans hsr_next) hst_c hfn_c hlocs_c with ⟨fr_next, hth_next, hfn_next, hlocs_next, _⟩
          iexists (i + 1), fr_next; isplitr; { ipureintro; exact ⟨Nat.succ_le_of_lt hi_lt', hth_next, hfn_next, hlocs_next⟩ }; iexact Hslots
      · have hdec_f : decide (i < N) = false := decide_eq_false hi_lt
        have hi_eq : i = N := Nat.le_antisymm hi_le (Nat.not_lt.mp hi_lt)
        subst i; rw [hdec_f]; iexists false, { statements := [.Break 0] }
        isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
        isplitr [Hback]
        · iintro %st_br %hsr_br
          rcases gcLoops_frame_step hsr_br hst_b4 hfn_b4 hlocs_b4 with ⟨fr_br, hst_br, hfn_br, hlocs_br, _⟩
          iapply last_break_switchBranch'; iintro %th_brk %hsr_brk
          rcases gcLoops_frame_step hsr_brk hst_br hfn_br hlocs_br with ⟨fr_brk, hth_brk, hfn_brk, hlocs_brk, _⟩
          ihave Hun4 := live_place_pts_to_uninit pc.env (stackPlace id4 ba4) (.own 1) (.Bool false) .Bool $$ Hp4
          irevert Hp3; rw [show vals.take N = vals from hlen ▸ List.take_length]; iintro Hp3
          iexists id4, ba4, id5, ba5, fr_brk; isplitr; · (ipureintro; exact ⟨hth_brk, hfn_brk, hlocs_brk⟩)
          dsimp only [LoopSlots]; iframe Htok4 Hun4 Htok5 Hun5 Hp2 Hp3 Hp1 Hpl Hun9 Hun10 Hun12
        · iintro %_ %_ %_ Hq_sw; icases Hq_sw with ⟨%_, %⟨hlt_abs, _⟩, _⟩; exact absurd hlt_abs (Nat.lt_irrefl _)
    · iintro %th_brk %st_after %hsr_after Hq_after
      icases Hq_after with ⟨%id4, %ba4, %id5, %ba5, %fr_brk, %⟨hth_brk, hfn_brk, hlocs_brk⟩,
        Htok4, Hun4, Htok5, Hun5, Hp2, Hp3, Hp1, Hpl, Hun9, Hun10, Hun12⟩
      rcases gcLoops_frame_step hsr_after hth_brk hfn_brk hlocs_brk with ⟨fr_p9, hst_p9, hfn_p9, hlocs_p9, _⟩
      iapply (gcLoops_sd_uninit 5 gcU64Ty gcSz8 gcAl8 fr_p9 hst_p9 hfn_p9 hlocs_p9 (hns 5 (by decide)) hmfn_l5 gc_u64_layout (gc_u64_wf _) id5 ba5 (by simp)) $$ Htok5 Hun5
      iintro %fr_p10 %st_p10 %⟨hfn_p10, hlocs_p10, hst_p10⟩
      change MainLocals fr_p10.locals ((⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩) :: live_loop) at hlocs_p10
      iapply (gcLoops_sd_uninit 4 .Bool gcSz1 gcAl1 fr_p10 hst_p10 hfn_p10 hlocs_p10 (hns 4 (by decide)) hmfn_l4 gc_bool_layout (gc_bool_wf _) id4 ba4 (by simp)) $$ Htok4 Hun4
      iintro %fr_p11 %st_p11 %⟨hfn_p11, hlocs_p11, hst_p11⟩; change MainLocals fr_p11.locals live_loop at hlocs_p11
      ihave #Hlp0_p11 := gcLoops_mkLp hfn_p11 hlocs_p11 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 hmfn_l0 (by simp [live_loop]) $$ Hinfo0
      ihave #Hlp3_p11 := gcLoops_mkLp hfn_p11 hlocs_p11 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
      iapply (gcLoops_step_copy_u64 rfl rfl (Or.inl rfl) ((vals.map UInt64.toNat).sum) hnoov
        fr_p11 (by rw [hst_p11, Thread.curFrame_append_singleton]) id0 id3 ret_ptr.addr ba3) $$ Hlp0_p11 Hlp3_p11 Hun0 Hp3
      iintro Hp0 Hp3 %st_p12 %hsr_p12
      rcases gcLoops_frame_step hsr_p12 hst_p11 hfn_p11 hlocs_p11 with ⟨fr_p12, hst_p12, hfn_p12, hlocs_p12, _⟩
      iapply (gcLoops_sd_live 3 gcU64Ty gcSz8 gcAl8 fr_p12 hst_p12 hfn_p12 hlocs_p12 (hns 3 (by decide)) hmfn_l3 gc_u64_layout (gc_u64_wf _) id3 ba3 _ (by simp [live_loop])) $$ Htok3 Hp3
      iintro %fr_p13 %st_p13 %⟨hfn_p13, hlocs_p13, hst_p13⟩; simp [live_loop, gcRemoveLocal, gcLocalEq_mkName] at hlocs_p13
      iapply (gcLoops_sd_live 2 gcU64Ty gcSz8 gcAl8 fr_p13 hst_p13 hfn_p13 hlocs_p13 (hns 2 (by decide)) hmfn_l2 gc_u64_layout (gc_u64_wf _) id2 ba2 _ (by simp)) $$ Htok2 Hp2
      iintro %fr_ret %st_ret %⟨_, hlocs_ret, hst_ret⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs_ret
      let ptr12 : ThinPointer (BasicProvenance Unit) := ⟨ba12, some (id12, ())⟩
      let ptr10 : ThinPointer (BasicProvenance Unit) := ⟨ba10, some (id10, ())⟩
      let ptr9 : ThinPointer (BasicProvenance Unit) := ⟨ba9, some (id9, ())⟩
      let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
      have hperm_ret : fr_ret.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) ::
          [(⟨mkName 12⟩, ptr12), (⟨mkName 10⟩, ptr10), (⟨mkName 9⟩, ptr9), (⟨mkName 1⟩, ptr1)]) := by
        rw [hmfn_ret, hret_eq]
        exact hlocs_ret.perm.trans (by
          change List.Perm (α := LocalName × ThinPointer (BasicProvenance Unit))
            [(⟨mkName 12⟩, ptr12), (⟨mkName 10⟩, ptr10), (⟨mkName 9⟩, ptr9),
              (⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ptr1)]
            ((⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩) ::
              [(⟨mkName 12⟩, ptr12), (⟨mkName 10⟩, ptr10), (⟨mkName 9⟩, ptr9), (⟨mkName 1⟩, ptr1)])
          exact (@List.perm_middle (LocalName × ThinPointer (BasicProvenance Unit))
            (⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩)
            [(⟨mkName 12⟩, ptr12), (⟨mkName 10⟩, ptr10), (⟨mkName 9⟩, ptr9)]
            [(⟨mkName 1⟩, ptr1)]))
      iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := spec.Post ci.γt)
        fr_ret (by rw [hst_ret]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat ((vals.map UInt64.toNat).sum))) id0 gcSz8 gcAl8
        [(⟨mkName 12⟩, ptr12), (⟨mkName 10⟩, ptr10), (⟨mkName 9⟩, ptr9), (⟨mkName 1⟩, ptr1)]
        hperm_ret hprov0 (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
      isplitl [Htok0]; · iexact Htok0
      isplitl [Hp0]; · (rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0)
      isplitl [Htok12 Hun12 Htok10 Hun10 Htok9 Hun9 Htok1 Hp1]
      · dsimp only [listSep]
        isplitl [Htok12 Hun12]
        · iapply (ast_local_slot_res_of_uninit pc.env ctx.mfn ⟨mkName 12⟩ ptr12 id12 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l12 gc_tupleU64Bool_layout rfl)
          isplitl [Htok12]; { iexact Htok12 }; dsimp only [ptr12]; rw [gc_stackPlace_widen_eq]; iexact Hun12
        isplitl [Htok10 Hun10]
        · iapply (ast_local_slot_res_of_uninit pc.env ctx.mfn ⟨mkName 10⟩ ptr10 id10 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l10 gc_tupleU64Bool_layout rfl)
          isplitl [Htok10]; { iexact Htok10 }; dsimp only [ptr10]; rw [gc_stackPlace_widen_eq]; iexact Hun10
        isplitl [Htok9 Hun9]
        · iapply (ast_local_slot_res_of_uninit pc.env ctx.mfn ⟨mkName 9⟩ ptr9 id9 gcSz1 gcAl1 .Bool hmfn_l9 gc_bool_layout rfl)
          isplitl [Htok9]; { iexact Htok9 }; dsimp only [ptr9]; rw [gc_stackPlace_widen_eq]; iexact Hun9
        isplitl [Htok1 Hp1]
        · iapply (ast_local_slot_res_of_pts pc.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcSz8 gcAl8 (.Ptr pl.ptr) (gcRefShrArrU64Ty N) hmfn_l1 (gcLoops_refShrArrU64_layout N) rfl)
          isplitl [Htok1]; { iexact Htok1 }; dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1
        · itrivial
      isplitl [HtokRet]; · (dsimp only [spec, arraySumConstGenericSpec]; iexact HtokRet)
      dsimp only [spec, arraySumConstGenericSpec]; isplitr; { ipureintro; rfl }; iframe Hpl Hinb_pl
  · itrivial

private def gcU64Resolved : ResolvedTy :=
  { ty := gcU64Ty, pointee := gcU64Pointee, nominalKey := .int gcU64Int }

private def gcSizedTrPair : ResolvedTraitRef × TraitParentWitness :=
  (.Builtin 1 [] false, .ofBuiltin [(.Builtin 2 [] false, .empty)])

private def gcSliceLenExactKey : MonoKey :=
  { funId := 10
    env := { tyArgs := [gcU64Resolved], constArgs := []
             traitArgs := [gcSizedTrPair.1, .NoopDestruct]
             traitArgParents := normTraitArgParents [gcSizedTrPair.2, .empty] } }

private def gcAddOvExactKey (pid : Nat) : MonoKey :=
  { funId := 8
    env := { tyArgs := [gcU64Resolved], constArgs := []
             traitArgs := [gcSizedTrPair.1, .Impl pid [] [] [], .NoopDestruct]
             traitArgParents := normTraitArgParents [gcSizedTrPair.2, .empty, .empty] } }

noncomputable def addOverflowUsizeRealName : FnName :=
  (arraySum3Mfn.blocks.entries.findSome? fun (_, bb) =>
    match bb.terminator with
    | .Call (.Constant (.FnPointer nm) _) _ _ (.Local loc) _ _ =>
      if loc == ⟨mkName 12⟩ then some nm else none
    | _ => none).getD addOverflowU64Name

noncomputable def addOverflowUsizeRealMfn : Function :=
  (containersMonoProg.functions.get addOverflowUsizeRealName).getD (makeStartFunction ⟨mkName 0⟩)

noncomputable def containersLoopsTbl : MonoTables :=
  { containersTbl with
    fnOfKey := fun k => if k == gcAddOvExactKey 3 then some addOverflowUsizeRealName else containersTbl.fnOfKey k }

private theorem gcLoops_resolvePoly?_of_isU64OrUsize {b : PolyBundle} {env : MonoEnv}
    {ty0 : MiniRust.LLBC.Ty} {pt : PolyTyId} {fuel : Nat}
    (hty : gcLoops_isU64OrUsizeLlbc ty0 = true)
    (hlow : checkTyLowersAux containersCrate 8 b ty0 pt (fuel + 1) = true) :
    MiniRust.Poly.resolvePoly? X86_64 b env pt true = .ok gcU64Resolved := by
  have hint : ty0 = .Scalar (.Integer (.Unsigned .U64)) ∨ ty0 = .Scalar (.Integer (.Unsigned .Usize)) := by
    cases ty0 <;> try (cases hty; done)
    next sc =>
      cases sc <;> try (cases hty; done)
      next it =>
        cases it with
        | Signed _ => cases hty
        | Unsigned ut => cases ut <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hty
  unfold checkTyLowersAux at hlow
  cases hp : b.polyTypes[pt]? with
  | none => simp [hp] at hlow
  | some pd =>
    rw [hp] at hlow; obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hp
    have hg : getPolyTy? b pt = .ok pd := by unfold getPolyTy?; simp only [hlt, ↓reduceDIte, hget]; rfl
    rcases hint with rfl | rfl <;> (
      cases pd <;> try (cases hlow; done)
      next mit => dsimp only at hlow; rw [beq_iff_eq] at hlow; subst hlow; exact gcLoops_resolvePoly?_u64_fuel 63 hg)

private theorem gcLoops_trLowers_noop3 {b : PolyBundle} {env : MonoEnv}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {fuel : Nat}
    (htr : gcLoops_isNoop3Tr tr = true)
    (hlow : checkTraitRefLowersAux containersCrate 8 b tr trId (fuel + 1) = true) :
    resolveTraitRefWithParents? X86_64 b env trId = .ok (.NoopDestruct, .empty) := by
  unfold gcLoops_isNoop3Tr at htr; obtain ⟨_, htk⟩ := (Bool.and_eq_true _ _).mp htr
  unfold checkTraitRefLowersAux at hlow
  cases hk : tr.kind <;> rw [hk] at htk hlow <;> try (cases htk; done)
  next isNoop parents assocs isCC =>
    cases isNoop <;> try (cases htk; done)
    cases hd : b.traitRefs[trId]? with
    | none => simp [hd] at hlow
    | some def_ =>
      rw [hd] at hlow; cases def_ <;> try (cases hlow; done)
      next ptid pisNoop pIds aIds self? pisCC =>
        dsimp only at hlow; simp only [Bool.and_eq_true, beq_iff_eq] at hlow
        rcases hlow with ⟨⟨⟨⟨⟨_, hnoop⟩, _⟩, _⟩, _⟩, _⟩; subst hnoop
        obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hd
        have hgd : getTraitRefDef? b trId = .ok (.BuiltinOrAuto ptid true pIds aIds self? pisCC) := by
          unfold getTraitRefDef?; simp only [hlt, ↓reduceDIte, hget]; rfl
        unfold resolveTraitRefWithParents?; rw [hgd]; rfl

private theorem gcLoops_trLowers_meta2 {b : PolyBundle} {env : MonoEnv}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {fuel rfuel : Nat}
    (htr : gcLoops_isMeta2Tr tr = true)
    (hlow : checkTraitRefLowersAux containersCrate 8 b tr trId (fuel + 1) = true) :
    resolveTraitRefWithParents? X86_64 b env trId (rfuel + 1) = .ok (.Builtin 2 [] false, .empty) := by
  have hnp2 : ((getTraitDecl? containersCrate 2).map fun td => td.itemMeta.langItem == some "PointeeTrait") = some false := by gc_cbv
  unfold gcLoops_isMeta2Tr at htr; obtain ⟨htid, htk⟩ := (Bool.and_eq_true _ _).mp htr
  have htid' := Nat.beq_eq.mp htid
  unfold checkTraitRefLowersAux at hlow; rw [htid'] at hlow
  cases hk : tr.kind <;> rw [hk] at htk hlow <;> try (cases htk; done)
  next isNoop parents assocs isCC =>
    cases isNoop <;> cases parents <;> cases assocs <;> cases isCC <;> try (cases htk; done)
    cases hd : b.traitRefs[trId]? with
    | none => simp [hd] at hlow
    | some def_ =>
      rw [hd] at hlow; cases def_ <;> try (cases hlow; done)
      next ptid pisNoop pIds aIds self? pisCC =>
        dsimp only at hlow; rw [hnp2] at hlow
        simp only [Option.some.injEq, Bool.false_eq_true, and_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlow
        rcases hlow with ⟨⟨⟨⟨⟨hpt, hpn⟩, hpcc⟩, hself⟩, hp_nil⟩, ha_nil⟩
        subst hpt hpn hpcc hself
        cases pIds <;> try (cases hp_nil; done)
        cases aIds <;> try (cases ha_nil; done)
        obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hd
        have hgd : getTraitRefDef? b trId = .ok (.BuiltinOrAuto 2 false [] [] none false) := by
          unfold getTraitRefDef?; simp only [hlt, ↓reduceDIte, hget]; rfl
        unfold resolveTraitRefWithParents?; rw [hgd]; rfl

private theorem gcLoops_trLowers_sized1 {b : PolyBundle} {env : MonoEnv}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {fuel : Nat}
    (htr : gcLoops_isSized1Tr tr = true)
    (hlow : checkTraitRefLowersAux containersCrate 8 b tr trId (fuel + 2) = true) :
    resolveTraitRefWithParents? X86_64 b env trId = .ok gcSizedTrPair := by
  have hnp1 : ((getTraitDecl? containersCrate 1).map fun td => td.itemMeta.langItem == some "PointeeTrait") = some false := by gc_cbv
  unfold gcLoops_isSized1Tr at htr; obtain ⟨htid, htk⟩ := (Bool.and_eq_true _ _).mp htr
  have htid' := Nat.beq_eq.mp htid
  unfold checkTraitRefLowersAux at hlow; rw [htid'] at hlow
  cases hk : tr.kind <;> rw [hk] at htk hlow <;> try (cases htk; done)
  next isNoop parents assocs isCC =>
    cases isNoop <;> try (cases htk; done)
    rcases parents with _ | ⟨p0, _ | _⟩ <;> try (cases htk; done)
    cases assocs <;> cases isCC <;> try (cases htk; done)
    cases hd : b.traitRefs[trId]? with
    | none => simp [hd] at hlow
    | some def_ =>
      rw [hd] at hlow; cases def_ <;> try (cases hlow; done)
      next ptid pisNoop pIds aIds self? pisCC =>
        dsimp only at hlow; rw [hnp1] at hlow
        simp only [Option.some.injEq, Bool.false_eq_true, and_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlow
        rcases hlow with ⟨⟨⟨⟨⟨hpt, hpn⟩, hpcc⟩, hself⟩, hp_one⟩, ha_nil⟩
        subst hpt hpn hpcc hself
        rcases pIds with _ | ⟨pId, _ | ⟨_, _⟩⟩
        · cases hp_one
        · cases aIds <;> try (cases ha_nil; done)
          obtain ⟨hp0_low, _⟩ := (Bool.and_eq_true _ _).mp hp_one
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hd
          have hgd : getTraitRefDef? b trId = .ok (.BuiltinOrAuto 1 false [pId] [] none false) := by
            unfold getTraitRefDef?; simp only [hlt, ↓reduceDIte, hget]; rfl
          change resolveTraitRefWithParents? X86_64 b env trId 64 = .ok gcSizedTrPair
          unfold resolveTraitRefWithParents?; rw [hgd]
          simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.mapM_cons, List.mapM_nil,
            Bind.bind, Except.bind, Pure.pure, Except.pure,
            gcLoops_trLowers_meta2 (env := env) (rfuel := 62) htk hp0_low]; rfl
        · change (_ && false) = true at hp_one; rw [Bool.and_false] at hp_one; cases hp_one

private theorem gcLoops_trLowers_copyImpl {b : PolyBundle} {env : MonoEnv}
    {tr : MiniRust.LLBC.TraitRef} {trId : TraitRefId} {pid fuel : Nat}
    (htr : gcLoops_copyImplId? tr = some pid)
    (hlow : checkTraitRefLowersAux containersCrate 8 b tr trId (fuel + 1) = true) :
    resolveTraitRefWithParents? X86_64 b env trId = .ok (.Impl pid [] [] [], .empty) := by
  unfold gcLoops_copyImplId? at htr
  cases htid : Nat.beq tr.traitDeclId 4 <;> rw [htid] at htr <;> try (cases htr; done)
  have htid' := Nat.beq_eq.mp htid
  unfold checkTraitRefLowersAux at hlow; rw [htid'] at hlow
  cases hk : tr.kind <;> rw [hk] at htr hlow <;> try (cases htr; done)
  next iref =>
    rcases iref with ⟨iid, ⟨tys, cgs, trs, regs⟩⟩
    cases tys <;> cases cgs <;> cases trs <;> try (cases htr; done)
    dsimp only at htr
    cases hpid_b : Bool.or (Nat.beq iid 4) (Nat.beq iid 3) <;> rw [hpid_b] at htr <;> try (cases htr; done)
    injection htr with hiid; subst hiid
    cases hd : b.traitRefs[trId]? with
    | none => simp [hd] at hlow
    | some def_ =>
      rw [hd] at hlow; cases def_ <;> try (cases hlow; done)
      next pid' ptid tArgs cArgs trArgs =>
        dsimp only at hlow; simp only [Bool.and_eq_true, beq_iff_eq] at hlow
        rcases hlow with ⟨⟨⟨⟨rfl, hpt⟩, htA⟩, hcA⟩, htrA⟩; subst hpt
        cases tArgs <;> try (cases htA; done)
        cases cArgs <;> try (cases hcA; done)
        cases trArgs <;> try (cases htrA; done)
        obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hd
        have hgd : getTraitRefDef? b trId = .ok (.TraitImpl iid 4 [] [] []) := by
          unfold getTraitRefDef?; simp only [hlt, ↓reduceDIte, hget]; rfl
        unfold resolveTraitRefWithParents?; rw [hgd]; rfl

private def gcLoops_checkAddOvFn (mfn : Function) : Bool :=
  mfn.calling_convention == .Rust && mfn.start == ⟨mkName 0⟩ && mfn.ret == ⟨mkName 0⟩ &&
  mfn.args == [⟨mkName 1⟩, ⟨mkName 2⟩] &&
  mfn.locals.get ⟨mkName 0⟩ == some gcTupleU64BoolTy &&
  mfn.locals.get ⟨mkName 1⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 2⟩ == some gcU64Ty &&
  gcLoops_optBbEq (mfn.blocks.get ⟨mkName 0⟩) {
    statements := [.Validate (.Local ⟨mkName 1⟩) true, .Validate (.Local ⟨mkName 2⟩) true,
      .Assign (.Local ⟨mkName 0⟩) (.BinOp (.IntWithOverflow .Add) (.Load (.Local ⟨mkName 1⟩)) (.Load (.Local ⟨mkName 2⟩)))],
    terminator := .Return, kind := .Regular }

private theorem gcLoops_ready_of_checkAddOv (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) {nm : FnName} {mfn : Function}
    (hget : containersMonoProg.functions.get nm = some mfn) (hchk : gcLoops_checkAddOvFn mfn = true) :
    AddOverflowCalleeReady pc TermPost mfn := by
  unfold gcLoops_checkAddOvFn at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hcc, hstart⟩, hret⟩, hargs⟩, hl0⟩, hl1⟩, hl2⟩, hbb0_b⟩
  have ⟨hwf0, hvsz⟩ := function_wf_of_initOk containersMonoProg_initOk hget
  have hbb0 := gcLoops_optBbEq_sound hbb0_b
  exact ⟨hprog ▸ hwf0, hvsz, hcc, hret, hargs, hl0, hl1, hl2, fun x y =>
    intWithOverflowMfn_lfn_spec pc hprog TermPost mfn .Add hstart hret hargs hl0 hl1 hl2 hbb0 x y⟩

private theorem gcLoops_addOverflowU64_ready (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) : AddOverflowCalleeReady pc TermPost addOverflowU64Mfn :=
  gcLoops_ready_of_checkAddOv pc hprog TermPost
    (gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)) (by gc_kernel_cbv)

private theorem gcLoops_addOverflowUsize_ready (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) : AddOverflowCalleeReady pc TermPost addOverflowUsizeRealMfn :=
  gcLoops_ready_of_checkAddOv pc hprog TermPost
    (gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)) (by gc_kernel_cbv)

private theorem gcLoops_calleeInst_eq_of_resolve {b : PolyBundle} {prog : Program} {tbl : MonoTables}
    {env : MonoEnv} {callee : PolyCallee} {key : MonoKey} {expected fnName : FnName}
    (hr : resolveCalleeFull? X86_64 b env callee = .ok (.mono key))
    (ht : tbl.fnOfKey key = some expected)
    (hci : CalleeInst X86_64 b prog tbl env callee (some fnName)) :
    fnName = expected := by
  cases hci <;> simp_all

private theorem gcLoops_calleeInst_addOv (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF) {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr}
    {callee : PolyCallee} {fnName : FnName} {calleeMfn : Function}
    (hshape : gcLoops_isAddOvFp fp = true)
    (hfp : FnPtrLowers containersCrate 8 containersProgBundle fp callee)
    (hci : CalleeInst X86_64 containersProgBundle containersMonoProg containersLoopsTbl env callee (some fnName))
    (hfn : containersMonoProg.functions.get fnName = some calleeMfn) :
    AddOverflowCalleeReady pc TermPost calleeMfn := by
  rcases fp with ⟨fk, ⟨tys, cgs, trs, regs⟩⟩
  unfold gcLoops_isAddOvFp at hshape; dsimp only at hshape
  cases fk <;> try (cases hshape; done)
  next fid =>
    rcases tys with _ | ⟨ty0, _ | _⟩ <;> rcases cgs with _ | _ <;>
      rcases trs with _ | ⟨tr0, _ | ⟨tr1, _ | ⟨tr2, _ | _⟩⟩⟩ <;> try (cases hshape; done)
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hshape
    rcases hshape with ⟨⟨⟨⟨hfid_b, hty0⟩, htr0⟩, ⟨pid, htr1⟩⟩, htr2⟩
    have hfid := Nat.beq_eq.mp hfid_b; subst hfid
    have hpid_cases : pid = 4 ∨ pid = 3 := by
      unfold gcLoops_copyImplId? at htr1
      split at htr1 <;> try (cases htr1; done)
      split at htr1 <;> try (cases htr1; done)
      split at htr1 <;> try (cases htr1; done)
      rename_i hbool; injection htr1 with heq; subst heq
      rcases (Bool.or_eq_true _ _).mp hbool with h4 | h3
      · exact Or.inl (Nat.beq_eq.mp h4)
      · exact Or.inr (Nat.beq_eq.mp h3)
    unfold FnPtrLowers checkFnPtrLowers at hfp
    cases callee <;> try (cases hfp; done)
    next fr =>
      rcases fr with ⟨ffid, tA, cA, trA⟩
      dsimp only [checkTyListLowersAux, checkConstListLowersAux, checkTraitRefListLowersAux] at hfp
      simp only [Bool.and_eq_true, beq_iff_eq] at hfp
      rcases hfp with ⟨⟨⟨hffid, htA⟩, hcA⟩, htrA⟩; subst hffid
      rcases tA with _ | ⟨pt0, _ | ⟨_, _⟩⟩
      · cases htA
      · rcases cA with _ | _ <;> try (cases hcA; done)
        rcases trA with _ | ⟨id0, _ | ⟨id1, _ | ⟨id2, _ | ⟨_, _⟩⟩⟩⟩
        · cases htrA
        · change (_ && false) = true at htrA; rw [Bool.and_false] at htrA; cases htrA
        · change (_ && (_ && false)) = true at htrA; simp only [Bool.and_false] at htrA; cases htrA
        · obtain ⟨hpt0, _⟩ := (Bool.and_eq_true _ _).mp htA
          obtain ⟨hid0, htrA1⟩ := (Bool.and_eq_true _ _).mp htrA
          obtain ⟨hid1, htrA2⟩ := (Bool.and_eq_true _ _).mp htrA1
          obtain ⟨hid2, _⟩ := (Bool.and_eq_true _ _).mp htrA2
          have hres_c : resolveCalleeFull? X86_64 containersProgBundle env
              (.Fun { funId := 8, typeArgs := [pt0], constArgs := [], traitRefs := [id0, id1, id2] }) =
              .ok (.mono (gcAddOvExactKey pid)) := by
            unfold resolveCalleeFull? resolveTraitRefsWithParents?
            simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
              gcLoops_resolvePoly?_of_isU64OrUsize hty0 hpt0,
              gcLoops_trLowers_sized1 htr0 hid0, gcLoops_trLowers_copyImpl htr1 hid1, gcLoops_trLowers_noop3 htr2 hid2]; rfl
          rcases hpid_cases with rfl | rfl
          · have hnm := gcLoops_calleeInst_eq_of_resolve (expected := addOverflowU64Name) hres_c (by gc_cbv) hci
            have hget4 : containersMonoProg.functions.get addOverflowU64Name = some addOverflowU64Mfn :=
              gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
            rw [hnm, hget4] at hfn; exact (Option.some.inj hfn) ▸ gcLoops_addOverflowU64_ready pc hprog TermPost
          · have htbl3 : containersLoopsTbl.fnOfKey (gcAddOvExactKey 3) = some addOverflowUsizeRealName := by
              unfold containersLoopsTbl; simp only [beq_self_eq_true, ↓reduceIte]
            have hnm := gcLoops_calleeInst_eq_of_resolve (expected := addOverflowUsizeRealName) hres_c htbl3 hci
            have hget3 : containersMonoProg.functions.get addOverflowUsizeRealName = some addOverflowUsizeRealMfn :=
              gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
            rw [hnm, hget3] at hfn; exact (Option.some.inj hfn) ▸ gcLoops_addOverflowUsize_ready pc hprog TermPost
        · change (_ && (_ && (_ && false))) = true at htrA; simp only [Bool.and_false] at htrA; cases htrA
      · change (_ && false) = true at htA; rw [Bool.and_false] at htA; cases htA

private theorem gcLoops_calleeInst_sliceLen {env : MonoEnv} {fp : MiniRust.LLBC.FnPtr}
    {callee : PolyCallee} {fnName : FnName}
    (hshape : gcLoops_isSliceLenFp fp = true)
    (hfp : FnPtrLowers containersCrate 8 containersProgBundle fp callee)
    (hci : CalleeInst X86_64 containersProgBundle containersMonoProg containersLoopsTbl env callee (some fnName)) :
    fnName = sliceLenName := by
  rcases fp with ⟨fk, ⟨tys, cgs, trs, regs⟩⟩
  unfold gcLoops_isSliceLenFp at hshape; dsimp only at hshape
  cases fk <;> try (cases hshape; done)
  next fid =>
    rcases tys with _ | ⟨ty0, _ | _⟩ <;> rcases cgs with _ | _ <;>
      rcases trs with _ | ⟨tr0, _ | ⟨tr1, _ | _⟩⟩ <;> try (cases hshape; done)
    simp only [Bool.and_eq_true] at hshape
    rcases hshape with ⟨⟨⟨hfid_b, hty0⟩, htr0⟩, htr1⟩
    have hfid := Nat.beq_eq.mp hfid_b; subst hfid
    unfold FnPtrLowers checkFnPtrLowers at hfp
    cases callee <;> try (cases hfp; done)
    next fr =>
      rcases fr with ⟨ffid, tA, cA, trA⟩
      dsimp only [checkTyListLowersAux, checkConstListLowersAux, checkTraitRefListLowersAux] at hfp
      simp only [Bool.and_eq_true, beq_iff_eq] at hfp
      rcases hfp with ⟨⟨⟨hffid, htA⟩, hcA⟩, htrA⟩; subst hffid
      rcases tA with _ | ⟨pt0, _ | ⟨_, _⟩⟩
      · cases htA
      · rcases cA with _ | _ <;> try (cases hcA; done)
        rcases trA with _ | ⟨id0, _ | ⟨id1, _ | ⟨_, _⟩⟩⟩
        · cases htrA
        · change (_ && false) = true at htrA; rw [Bool.and_false] at htrA; cases htrA
        · obtain ⟨hpt0, _⟩ := (Bool.and_eq_true _ _).mp htA
          obtain ⟨hid0, htrA1⟩ := (Bool.and_eq_true _ _).mp htrA
          obtain ⟨hid1, _⟩ := (Bool.and_eq_true _ _).mp htrA1
          have hres_c : resolveCalleeFull? X86_64 containersProgBundle env
              (.Fun { funId := 10, typeArgs := [pt0], constArgs := [], traitRefs := [id0, id1] }) =
              .ok (.mono gcSliceLenExactKey) := by
            unfold resolveCalleeFull? resolveTraitRefsWithParents?
            simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure,
              gcLoops_resolvePoly?_of_isU64OrUsize hty0 hpt0,
              gcLoops_trLowers_sized1 htr0 hid0, gcLoops_trLowers_noop3 htr1 hid1]; rfl
          exact gcLoops_calleeInst_eq_of_resolve hres_c (by gc_cbv) hci
        · change (_ && (_ && false)) = true at htrA; simp only [Bool.and_false] at htrA; cases htrA
      · change (_ && false) = true at htA; rw [Bool.and_false] at htA; cases htA

/-- `lfn_spec` wrapper for `arraySum_constGeneric_lfn_wp`. -/
theorem arraySum_constGeneric_lfn_spec
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (N : Nat) (hN : N < 2 ^ 64)
    (κ : InstCtx X86_64 GF pc sem)
    (hκ_ty : κ.tyArgs = []) (hκ_const : κ.constArgs = [Int.ofNat N]) (hκ_tr : κ.traitArgs = [])
    {tbl : MonoTables} {mfn : Function}
    (hstd : StandardFunInst X86_64 pc.bundle pc.env.prog tbl arraySumPf κ.monoEnv mfn)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (hadd_ready : ∀ fp callee fnName calleeMfn,
      gcLoops_isAddOvFp fp = true → FnPtrLowers containersCrate 8 pc.bundle fp callee →
      CalleeInst X86_64 pc.bundle pc.env.prog tbl κ.monoEnv callee (some fnName) →
      pc.env.prog.functions.get fnName = some calleeMfn → AddOverflowCalleeReady pc TermPost calleeMfn)
    (dq : DFrac) (pl : MrPlace) (vals : List UInt64)
    (hlen : vals.length = N) (hnoov : (vals.map UInt64.toNat).sum < 2 ^ 64)
    (hb_pt : pc.bundle.polyTypes = containersBundle.polyTypes := by rfl)
    (hb_tr : pc.bundle.traitRefs = containersBundle.traitRefs := by rfl)
    (hlower : AstFunLowered containersCrate 8 pc.bundle arraySumFd arraySumPf := by gc_prove_lowered)
    (htup10 : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt 10) = .ok gcTupleU64BoolTy)
    (htup12 : MiniRust.Poly.resolvePolyTy? X86_64 pc.bundle emptyMonoEnv (arraySumLocalPt 12) = .ok gcTupleU64BoolTy) :
    ⊢@{IProp GF} lfn_spec pc TermPost mfn (arraySumConstGenericSpec pc N dq pl vals hlen hN hnoov) := by
  unfold lfn_spec; imodintro
  exact arraySum_constGeneric_lfn_wp pc sem N hN κ hκ_ty hκ_const hκ_tr hstd
    TermPost hfn_dom hadd_ready dq pl vals hlen hnoov hb_pt hb_tr hlower htup10 htup12

/-- Concrete `N = 3` corollary of `arraySum_constGeneric_lfn_wp` for `arraySum3Mfn` (`array_sum::<3>`). -/
theorem arraySum3_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg)
    (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (pl : MrPlace) (v0 v1 v2 : UInt64) (hnoov : v0.toNat + v1.toNat + v2.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost arraySum3Mfn (arraySum3Spec pc dq pl v0 v1 v2 hnoov) := by
  have hstd3_closed : StandardFunInst X86_64 containersProgBundle containersMonoProg containersLoopsTbl
      arraySumPf { tyArgs := [], constArgs := [Int.ofNat 3], traitArgs := [] } arraySum3Mfn :=
    checkStandardFunInst_sound X86_64 (cert := {}) (by gc_kernel_cbv)
  have htup3 : (arraySum3Mfn.locals.get ⟨mkName 10⟩ == some gcTupleU64BoolTy &&
      arraySum3Mfn.locals.get ⟨mkName 12⟩ == some gcTupleU64BoolTy) = true := by gc_kernel_cbv
  obtain ⟨hl10_3, hl12_3⟩ := (Bool.and_eq_true _ _).mp htup3
  have htup_mk : ∀ k, (k = 10 ∨ k = 12) → (k, arraySumLocalPt k) ∈ arraySumPf.locals →
      arraySum3Mfn.locals.get ⟨mkName k⟩ = some gcTupleU64BoolTy →
      MiniRust.Poly.resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv (arraySumLocalPt k) = .ok gcTupleU64BoolTy := by
    intro k hk1012 hmem hloc3
    rcases hstd3_closed.locals_ok k (arraySumLocalPt k) hmem with ⟨rty, hres, hmfn_lk⟩
    rw [hloc3] at hmfn_lk; have hrty := Option.some.inj hmfn_lk
    have hind : MiniRust.Poly.resolvePoly? X86_64 containersProgBundle
        { tyArgs := [], constArgs := [Int.ofNat 3], traitArgs := [] } (arraySumLocalPt k) =
        MiniRust.Poly.resolvePoly? X86_64 containersProgBundle emptyMonoEnv (arraySumLocalPt k) := by
      rcases hk1012 with rfl | rfl
      · exact gcLoops_indep_adt3_fuel (b := containersProgBundle) rfl rfl 50 _
          arraySumAdt10.1 arraySumAdt10.2.1 arraySumAdt10.2.2.1 arraySumAdt10.2.2.2.1 arraySumAdt10.2.2.2.2 [Int.ofNat 3]
          (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv))
          (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv)) (by gc_kernel_cbv)
      · exact gcLoops_indep_adt3_fuel (b := containersProgBundle) rfl rfl 50 _
          arraySumAdt12.1 arraySumAdt12.2.1 arraySumAdt12.2.2.1 arraySumAdt12.2.2.2.1 arraySumAdt12.2.2.2.2 [Int.ofNat 3]
          (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv)) (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv))
          (gcLoops_getPolyTy?_of_toList rfl (by gc_kernel_cbv)) (by gc_kernel_cbv)
    unfold MiniRust.Poly.resolvePolyTy?; rw [← hind, hres]; exact congrArg Except.ok hrty.symm
  let pc0 := mkContainersProgCtx pc.env hprog
  rw [lfn_spec_env_eq (pc₁ := pc) (pc₂ := pc0) rfl]
  change ⊢@{IProp GF} lfn_spec pc0 TermPost arraySum3Mfn (arraySum3Spec pc0 dq pl v0 v1 v2 hnoov)
  let κ3 : InstCtx X86_64 GF pc0 SemCtx.empty := { tyArgs := [], constArgs := [3], traitArgs := [] }
  have hstd3 : StandardFunInst X86_64 pc0.bundle pc0.env.prog containersLoopsTbl arraySumPf κ3.monoEnv arraySum3Mfn := by
    dsimp only [pc0, mkContainersProgCtx, κ3, InstCtx.monoEnv]; rw [hprog]; exact hstd3_closed
  have hadd3 : ∀ fp callee fnName calleeMfn,
      gcLoops_isAddOvFp fp = true → FnPtrLowers containersCrate 8 pc0.bundle fp callee →
      CalleeInst X86_64 pc0.bundle pc0.env.prog containersLoopsTbl κ3.monoEnv callee (some fnName) →
      pc0.env.prog.functions.get fnName = some calleeMfn → AddOverflowCalleeReady pc0 TermPost calleeMfn := by
    intro fp callee fnName calleeMfn hshape hfp_l hci hfn_prog
    change CalleeInst X86_64 containersProgBundle pc.env.prog containersLoopsTbl _ callee (some fnName) at hci
    change pc.env.prog.functions.get fnName = some calleeMfn at hfn_prog
    rw [hprog] at hci hfn_prog
    exact gcLoops_calleeInst_addOv pc0 hprog TermPost hshape hfp_l hci hfn_prog
  have hsum3 : (([v0, v1, v2] : List UInt64).map UInt64.toNat).sum = v0.toNat + v1.toNat + v2.toNat := by simp [Nat.add_assoc]
  have hnoov3 : (([v0, v1, v2] : List UInt64).map UInt64.toNat).sum < 2 ^ 64 := hsum3 ▸ hnoov
  have hspec_eq : arraySumConstGenericSpec (GF := GF) pc0 3 dq pl [v0, v1, v2] rfl (by decide) hnoov3 =
      arraySum3Spec pc0 dq pl v0 v1 v2 hnoov := by unfold arraySumConstGenericSpec arraySum3Spec; rw [hsum3]; rfl
  rw [← hspec_eq]
  exact arraySum_constGeneric_lfn_spec pc0 SemCtx.empty 3 (by decide) κ3 rfl rfl rfl hstd3
    TermPost hfn_dom hadd3 dq pl [v0, v1, v2] rfl hnoov3 rfl rfl arraySum_lowered_progBundle
    (htup_mk 10 (Or.inl rfl) (by gc_cbv) (beq_iff_eq.mp hl10_3))
    (htup_mk 12 (Or.inr rfl) (by gc_cbv) (beq_iff_eq.mp hl12_3))

end ConstGenericArraySum

/-! ## Section 4: Arbitrary-Length `slice_sum(xs: &[u64]) -> u64` (`fun[2]`) & Length-3 Corollary -/

section UnsizedSliceSum
variable {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF]

/-- Parametric specification for `slice_sum(xs: &[u64]) -> u64` (`sliceSumMfn`) over `(vals : List UInt64)`. -/
def sliceSumSpec (pc : ProgCtx X86_64) (dq : DFrac) (thinPtr : MrThinPtr) (vals : List UInt64)
    (_hvsz : 8 * vals.length < 2 ^ 63) (_hnoov : (vals.map UInt64.toNat).sum < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args =>
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜args = [(.Ptr widePtr, gcRefShrSliceU64Ty)] ∧ 0 < thinPtr.addr ∧ gcAl8.isAligned thinPtr.addr = true ∧
        SpecInt.inBounds (thinPtr.addr + Int.ofNat (8 * vals.length)) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      live_typed_slice_pts X86_64 pc.env pl dq (vals.map fun v => .Int (Int.ofNat v.toNat)) gcU64Ty ∗
      live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)
  Post := fun _ rv =>
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜rv = .Int (Int.ofNat ((vals.map UInt64.toNat).sum))⌝ ∗
      live_typed_slice_pts X86_64 pc.env pl dq (vals.map fun v => .Int (Int.ofNat v.toNat)) gcU64Ty ∗
      live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)

/-- Concrete length-3 specification for `sliceSumMfn` (`slice_sum`). -/
def sliceSum3Spec (pc : ProgCtx X86_64) (dq : DFrac) (thinPtr : MrThinPtr) (v0 v1 v2 : UInt64)
    (_hnoov : v0.toNat + v1.toNat + v2.toNat < 2 ^ 64) : LFnSpec GF where
  Pre := fun _ args =>
    let widePtr := thinPtr.widen (some (.ElementCount 3)); let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜args = [(.Ptr widePtr, gcRefShrSliceU64Ty)] ∧ 0 < thinPtr.addr ∧ gcAl8.isAligned thinPtr.addr = true ∧
        SpecInt.inBounds (thinPtr.addr + 24) .Unsigned (Target.ptrSize X86_64) = true⌝ ∗
      live_typed_slice_pts X86_64 pc.env pl dq [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)] gcU64Ty ∗
      live_place_inbounds X86_64 pl gcSz24)
  Post := fun _ rv =>
    let widePtr := thinPtr.widen (some (.ElementCount 3)); let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(⌜rv = .Int (Int.ofNat (v0.toNat + v1.toNat + v2.toNat))⌝ ∗
      live_typed_slice_pts X86_64 pc.env pl dq [.Int (Int.ofNat v0.toNat), .Int (Int.ofNat v1.toNat), .Int (Int.ofNat v2.toNat)] gcU64Ty ∗
      live_place_inbounds X86_64 pl gcSz24)

private theorem gcLoops_refShrSliceU64_wf (prog : Program) : gcRefShrSliceU64Ty.Wf X86_64 prog := by
  unfold Ty.Wf gcRefShrSliceU64Ty Ty.checkWf PtrType.checkWf gcSliceU64Pointee
    PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

private theorem gcLoops_computeSize_sliceU64 (env : GlobalEnv (BasicMem X86_64)) (n : Nat) :
    env.computeSize gcSliceU64Pointee.layout (some (.ElementCount (Int.ofNat n))) = .ret ⟨n * gcSz8.raw⟩ := by
  unfold GlobalEnv.computeSize gcSliceU64Pointee LayoutStrategy.computeSizeAndAlign; dsimp only
  rw [gcLoops_size8_mulM n]; rfl

omit [LLBCBaseGS GF] in
private theorem gcLoops_iwp_checkValueDeref_ptr_sliceU64
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (env : GlobalEnv (BasicMem X86_64)) (thinPtr : MrThinPtr) (dq : DFrac) (vals : List MrValue) :
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    iprop(live_typed_slice_pts X86_64 env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩) ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang (.Ptr widePtr) gcRefShrSliceU64Ty).run) @>
        langH X86_64 (threadWP env TermPost) NoErrPost; ⊤
        {{ fun () => iprop(live_typed_slice_pts X86_64 env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩) }} := by
  intro widePtr pl; unfold gcRefShrSliceU64Ty
  apply (iwp_checkValueDerefLang_ptr (threadWP env TermPost) NoErrPost tid env widePtr (.Ref .Immutable gcSliceU64Pointee))
  iintro ⟨Hsl0, #Hinb0⟩
  ihave Hchk := iwp_checkPtrDerefLang_slice_live (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    env pl dq vals gcU64Ty gcSz8 gcAl8 (.Ref .Immutable gcSliceU64Pointee) gcSliceU64Pointee
    rfl (gcLoops_computeSize_sliceU64 env vals.length) gc_u64_layout $$ [Hsl0]; · iframe Hsl0 Hinb0
  iapply wpi_wand $$ Hchk; iintro %_ Hsl1; iframe Hsl1 Hinb0

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem gcLoops_ptr_valid_sliceU64
    (env : GlobalEnv (BasicMem X86_64)) (thinPtr : MrThinPtr) (n : Nat)
    (hba : 0 < thinPtr.addr) (hal : gcAl8.isAligned thinPtr.addr = true)
    (hinb : SpecInt.inBounds (thinPtr.addr + Int.ofNat (8 * n)) .Unsigned (Target.ptrSize X86_64) = true)
    (hvsz : 8 * n < 2 ^ 63) :
    ⊢@{IProp GF} ptr_valid X86_64 env (thinPtr.widen (some (.ElementCount (Int.ofNat n)))) (.Ref .Immutable gcSliceU64Pointee) := by
  have hinb_tp := specInt_inBounds_unsigned_le (Int.le_of_lt hba)
    (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hinb
  have hcnt : (IntType.usizeTy X86_64).canRepresent (Int.ofNat n) = true := gc_u64_canRepresent_of_lt (by omega)
  have hvsz_s : SpecInt.inBounds (⟨n * gcSz8.raw⟩ : Size).bytes .Signed (Target.ptrSize X86_64) = true := by
    rw [show (⟨n * gcSz8.raw⟩ : Size).bytes = Int.ofNat (8 * n) by unfold gcSz8 Size.bytes; rw [Nat.mul_comm]]
    exact gcLoops_inBounds_signed_of_lt_2pow63 hvsz
  unfold ptr_valid PtrType.metaKind PtrType.safePointee
  dsimp only [gcSliceU64Pointee, LayoutStrategy.metaKind, ThinPointer.widen]
  isplitr; { ipureintro; exact hinb_tp }; isplitr; { ipureintro; exact hcnt }; iexists ⟨n * gcSz8.raw⟩, gcAl8
  ipureintro; exact ⟨gcLoops_computeSize_sliceU64 env n, rfl, hvsz_s, Int.ne_of_gt hba, hal, rfl⟩

/-- Step `_dst := Copy(_src.PtrMetadata)` on `&[u64]` into an `uninit` `usize` local slot. -/
private theorem gcLoops_step_copy_slice_metadata
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) {dst src : Nat} {refTy : MiniRust.LLBC.Ty}
    (hry : ∃ inner r, refTy = .Ref inner .Shared r) {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .Usize)) }
      (.Use (.Copy { kind := .Projection { kind := .Local src, ty := refTy } .PtrMetadata, ty := .Scalar (.Integer (.Unsigned .Usize)) }) false) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr) (id_dst id_src : AllocId) (ba_dst ba_src : Address)
    (dq : DFrac) (thinPtr : MrThinPtr) (vals : List MrValue) (hcnt : gcU64Int.canRepresent (Int.ofNat vals.length) = true) :
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗ localPlace X86_64 fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
    live_typed_slice_pts X86_64 pc0.env pl dq vals gcU64Ty -∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩ -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat vals.length)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_typed_slice_pts X86_64 pc0.env pl dq vals gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F _ post st) := by
  intro widePtr pl; iintro #Hlp_d #Hlp_s Hun_d Hp_s Hsl #Hinb Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩; rw [hk, hp] at hplD hrlR
  have hmD := gc_placeLowers_local hplD; subst hmD; have hmmD := gc_placeInst_local hpiD; subst hmmD
  rcases hry with ⟨inner, reg, rfl⟩
  have hmR_inv : ∃ destPty, mR = .UnOp (.GetUserMetadata destPty) (.Load (.Local src)) ∧
      TyLowers containersCrate 8 pc0.bundle (.Scalar (.Integer (.Unsigned .Usize))) destPty := by
    dsimp only [RvalueLowers, checkRvalueLowers, OperandLowers, checkOperandLowers] at hrlR; unfold checkOperandLowersAux at hrlR
    have hpk : packedSubsliceInfoAny? containersCrate
        { kind := .Projection { kind := .Local src, ty := .Ref inner .Shared reg } .PtrMetadata, ty := .Scalar (.Integer (.Unsigned .Usize)) } = none := rfl
    dsimp only at hrlR; rw [hpk] at hrlR; dsimp only at hrlR
    cases mR with
    | UnOp u ptrVal =>
      cases u with
      | GetUserMetadata destPty =>
        dsimp only at hrlR; simp only [Bool.and_eq_true] at hrlR
        cases ptrVal with
        | Load mBase => dsimp only at hrlR; simp only [Bool.and_eq_true] at hrlR; rw [gc_placeLowersAux_local hrlR.2.1]; exact ⟨destPty, rfl, hrlR.1⟩
        | UnOp u2 e2 =>
          cases u2 with
          | Cast c2 => cases c2 with
            | Transmute _ => cases e2 with
              | Load _ => dsimp only [checkCoerceMetadataPtr, polyExprEq, polyExprEqFuel] at hrlR; rw [Bool.and_false] at hrlR; cases hrlR.2
              | _ => cases hrlR.2
            | _ => cases hrlR.2
          | _ => cases hrlR.2
        | _ => cases hrlR.2
      | _ => cases hrlR
    | Load _ => unfold checkPlaceLowersAux at hrlR; dsimp only at hrlR; simp only [Bool.false_eq_true, ↓reduceIte] at hrlR
    | _ => cases hrlR
  rcases hmR_inv with ⟨destPty, rfl, htyl_dest⟩
  have hres_dest := gcLoops_resolveUsizeOrU64 (env := ctx.κ.monoEnv) (Or.inr rfl) htyl_dest
  have hmmR : mmR = .UnOp .GetMetadata (.Load (.Local ⟨mkName src⟩)) := by
    cases hviR with | unOp _ _ _ _ hvl hlow =>
      rw [gc_valueInst_loadLocal hvl] at hlow; unfold lowerUnOpExpr? at hlow; dsimp only at hlow; rw [hres_dest] at hlow
      have hne : (gcU64Ty == MiniRust.Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) = false := by gc_kernel_cbv
      simp only [Bind.bind, Except.bind, hne, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      exact hlow.symm
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hsl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let D_s : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env pl dq vals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)
  have hgm_wp :
      iprop(localPlace X86_64 fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 ∗
        live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D_s) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ F F
          st.th (.UnOp .GetMetadata (.Load (.Local ⟨mkName src⟩)))
          (fun mv_o ty_o => iprop(⌜mv_o = .Int (Int.ofNat vals.length) ∧ ty_o = gcU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D_s)) := by
    refine lval_getMetadata ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th (.Load (.Local ⟨mkName src⟩)) _ _ ?_
    iintro ⟨#Hlp_s_i, Hp_s, HD⟩
    ihave Hlv_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D_s
      hcur (gcLoops_refShrSliceU64_wf _) (gcLoops_iwp_checkValueDeref_ptr_sliceU64 TermPost ci.tid pc0.env thinPtr dq vals) $$ Hlp_s_i Hp_s HD
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s
    iintro %vs %tys ⟨⟨%hvs, %htys⟩, Hp_s, HD⟩; subst hvs htys
    iexists widePtr, (.Ref .Immutable gcSliceU64Pointee), (Int.ofNat vals.length)
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, hcnt⟩ }; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_s HD
  ihave Hgm := hgm_wp $$ [Hp_s Hsl]; · (dsimp only [D_s]; iframe Hlp_s Hp_s Hsl Hinb)
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hgm
  iintro %mv_o %ty_o ⟨⟨%hmv_o, %hty_o⟩, Hp_s, Hsl, _⟩; subst hmv_o hty_o
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { rw [val_valid.eq_def]; dsimp only [gcU64Ty]; ipureintro; exact hcnt }
  rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate (.Scalar (.Integer (.Unsigned .Usize))))) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hsl %st' %hsr'

private theorem gcLoops_resolveSliceU64_fuel {b : PolyBundle} {env : MonoEnv} {pt : PolyTyId}
    {ap b1 b2 : Bool} (f : Nat)
    (hlow : checkTyLowers containersCrate 8 b (.Slice (.Scalar (.Integer (.Unsigned .U64)))) pt = true) :
    MiniRust.Poly.resolvePoly? X86_64 b env pt ap (f + 2) b1 b2 =
      .ok { ty := .Slice gcU64Ty, pointee := gcSliceU64Pointee,
            poTree := if !b1 then .plain else PointeeOnlyTree.mkArray .plain,
            nominalKey := .slice (.int gcU64Int) } := by
  dsimp only [checkTyLowers] at hlow; unfold checkTyLowersAux at hlow
  cases hp : b.polyTypes[pt]? with
  | none => simp [hp] at hlow
  | some pd =>
    rw [hp] at hlow; cases pd <;> try (cases hlow; done)
    next elemPt =>
      dsimp only at hlow; unfold checkTyLowersAux at hlow
      cases hpe : b.polyTypes[elemPt]? with
      | none => simp [hpe] at hlow
      | some pde =>
        rw [hpe] at hlow; cases pde <;> try (cases hlow; done)
        next mit =>
          dsimp only at hlow; rw [beq_iff_eq] at hlow; subst hlow
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hp
          have hgp : getPolyTy? b pt = .ok (.Slice elemPt) := by unfold getPolyTy?; simp only [hlt, ↓reduceDIte, hget]; rfl
          obtain ⟨hlte, hgete⟩ := Array.getElem?_eq_some_iff.mp hpe
          have hge : getPolyTy? b elemPt = .ok (.Int gcU64Int) := by unfold getPolyTy?; simp only [hlte, ↓reduceDIte, hgete]; rfl
          unfold MiniRust.Poly.resolvePoly?; rw [hgp]; dsimp only [Bind.bind, Except.bind]
          rw [gcLoops_resolvePoly?_u64_fuel f hge]; dsimp only [Ty.layout?]; rw [gc_u64_layout]; rfl

/-- Step `_dst := Copy((*_xs)[Copy(_idx)])` on `&[u64]`, parametric over `(vals : List UInt64)`. -/
private theorem gcLoops_step_copy_deref_slice_index
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF} {F : CoPset}
    (hbundle : pc0.bundle = containersProgBundle) (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) (hmenv : ctx.κ.monoEnv = emptyMonoEnv)
    {dst xsLoc idxLoc : Nat} {refTy : MiniRust.LLBC.Ty}
    (vals : List UInt64) (i : Nat) (hi : i < vals.length) (hvsz : 8 * vals.length < 2 ^ 63)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := .Scalar (.Integer (.Unsigned .U64)) }
        (.Use (.Copy
          { kind := .Projection { kind := .Projection { kind := .Local xsLoc, ty := refTy } .Deref, ty := .Slice (.Scalar (.Integer (.Unsigned .U64))) }
              (.Index (.Copy { kind := .Local idxLoc, ty := .Scalar (.Integer (.Unsigned .Usize)) }) false),
            ty := .Scalar (.Integer (.Unsigned .U64)) }) true) :: rest)}
    (fr : StackFrame (BasicMem X86_64)) (hcur : st.th.curFrame = .ret fr)
    (id_dst id_xs id_idx : AllocId) (ba_dst ba_xs ba_idx : Address) (dq : DFrac) (thinPtr : MrThinPtr)
    (hba_tp : 0 < thinPtr.addr) (hal_tp : gcAl8.isAligned thinPtr.addr = true)
    (hinb_tp : SpecInt.inBounds (thinPtr.addr + Int.ofNat (8 * vals.length)) .Unsigned (Target.ptrSize X86_64) = true) :
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    localPlace X86_64 fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 -∗
    localPlace X86_64 fr xsLoc id_xs ba_xs gcRefShrSliceU64Ty gcSz16 gcAl8 -∗
    localPlace X86_64 fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_xs ba_xs) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
    live_typed_slice_pts X86_64 pc0.env pl dq (vals.map fun v => .Int (Int.ofNat v.toNat)) gcU64Ty -∗
    live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩ -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Int (Int.ofNat (vals[i]'hi).toNat)) gcU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_xs ba_xs) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty -∗
      live_typed_slice_pts X86_64 pc0.env pl dq (vals.map fun v => .Int (Int.ofNat v.toNat)) gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost F rest post st') -∗
      LAstWP ctx ci TermPost F _ post st) := by
  intro widePtr pl; iintro #Hlp_d #Hlp_x #Hlp_i Hun_d Hp_x Hp_i Hsl #Hinb Hk
  iapply (last_assign_noSafePtrs_uninit' ⟨(fun _ h => by cases h), Or.inl rfl⟩)
  iintro %mD %mR %mmD %mmR %⟨hplD, hrlR, hpiD, hviR⟩
  rw [hk, hp, hbundle] at hplD hrlR; rw [hbundle, hmenv] at hpiD hviR
  have hmD := gc_placeLowers_local hplD; subst hmD; have hmmD := gc_placeInst_local hpiD; subst hmmD
  obtain ⟨pt_sl, rfl, htyl_sl⟩ := gcLoops_opLowers_copyDerefIndex hrlR
  have hres_sl_ty : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv pt_sl = .ok (.Slice gcU64Ty) := by
    unfold resolvePolyTy?; rw [gcLoops_resolveSliceU64_fuel 62 htyl_sl]; rfl
  have hmmR : mmR = .Load (.Index (.Deref (.Load (.Local ⟨mkName xsLoc⟩)) (.Slice gcU64Ty)) (.Load (.Local ⟨mkName idxLoc⟩))) := by
    cases hviR with | load _ _ hpiIdx => cases hpiIdx with | index _ _ _ _ hpdr hvoff =>
      rw [gc_valueInst_loadLocal hvoff]
      cases hpdr with | deref _ _ _ mTy hvl hr_ty =>
        have hmTy := gcLoops_ok_inj (hres_sl_ty.symm.trans hr_ty); subst hmTy; rw [gc_valueInst_loadLocal hvl]
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcU64Ty gcSz8 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_x Hp_i Hsl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  let vi : UInt64 := vals[i]'hi
  let mvals : List MrValue := vals.map fun v => .Int (Int.ofNat v.toNat)
  have hmvals_len : mvals.length = vals.length := List.length_map _
  have hload_wp :
      iprop(localPlace X86_64 fr xsLoc id_xs ba_xs gcRefShrSliceU64Ty gcSz16 gcAl8 ∗
        localPlace X86_64 fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 ∗
        live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩ ∗
        live_place_pts X86_64 pc0.env (stackPlace id_xs ba_xs) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗
        live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
        live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ F F
          st.th (.Load (.Index (.Deref (.Load (.Local ⟨mkName xsLoc⟩)) (.Slice gcU64Ty)) (.Load (.Local ⟨mkName idxLoc⟩))))
          (fun mv_out ty_out => iprop(⌜mv_out = .Int (Int.ofNat vi.toNat) ∧ ty_out = gcU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_xs ba_xs) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗
            live_place_pts X86_64 pc0.env (stackPlace id_idx ba_idx) (.own 1) (.Int (Int.ofNat i)) gcU64Ty ∗
            live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty)) := by
    refine lval_load_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ _ _ ?_
    refine lplace_index_slice ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F₂ := F) st.th (.Deref (.Load (.Local ⟨mkName xsLoc⟩)) (.Slice gcU64Ty)) (.Load (.Local ⟨mkName idxLoc⟩)) _ _ ?_
    refine lplace_deref_slice_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th (.Load (.Local ⟨mkName xsLoc⟩)) (.Slice gcU64Ty) _ _ ?_
    iintro ⟨#Hlp_x_i, #Hlp_i_i, #Hinb_i, Hp_x, Hp_i, Hsl⟩
    let D_x : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)
    have hDeref_x : D_x ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr widePtr) gcRefShrSliceU64Ty).run) @>
        langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D_x }} := by
      simpa only [D_x, pl, widePtr, hmvals_len] using gcLoops_iwp_checkValueDeref_ptr_sliceU64 (GF := GF) TermPost ci.tid pc0.env thinPtr dq mvals
    ihave Hlv_x := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr xsLoc id_xs ba_xs gcRefShrSliceU64Ty gcSz16 gcAl8 (.own 1)
      (.Ptr widePtr) D_x hcur (gcLoops_refShrSliceU64_wf _) hDeref_x $$ Hlp_x_i Hp_x [Hsl]
    · dsimp only [D_x]; iframe Hsl Hinb_i
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_i] Hlv_x
    iintro %vx %tyx ⟨⟨%hvx, %htyx⟩, Hp_x, Hsl, _⟩; subst hvx htyx
    iexists (.Ref .Immutable gcSliceU64Pointee), gcSliceU64Pointee, pl, dq, mvals, gcU64Ty, gcSz8, gcAl8, (.Slice gcSz8 gcAl8), gcAl8
    isplitr
    · ipureintro; refine ⟨rfl, rfl, rfl, rfl, ?_, gc_u64_layout, rfl, rfl, hal_tp⟩
      dsimp only [pl, widePtr]; rw [← hmvals_len]; exact gcLoops_computeSize_sliceU64 pc0.env mvals.length
    isplitl [Hsl]; { iexact Hsl }; isplitr; { rw [hmvals_len]; iexact Hinb_i }
    iintro Hsl
    ihave Hlv_i := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      (F := F) st.th fr idxLoc id_idx ba_idx gcU64Ty gcSz8 gcAl8 (.own 1) (.Int (Int.ofNat i)) hcur (gc_u64_wf _) gc_u64_noSafePtrs $$ Hlp_i_i Hp_i
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_x Hsl] Hlv_i
    iintro %vidx %tyidx ⟨⟨%hvidx, _⟩, Hp_i⟩; subst hvidx
    icases live_typed_slice_pts_to_ptr_inbounds_acc pc0.env pl dq mvals gcU64Ty gcSz8 gcAl8 gc_u64_layout $$ [Hsl] with
      ⟨%dq_al, Hraw_sl, Hpi_full, Hclose_sl⟩; · (rw [hmvals_len]; iframe Hsl Hinb_i)
    have hoff_le : gcSz8.bytes * Int.ofNat i ≤ (⟨mvals.length * gcSz8.raw⟩ : Size).bytes := by
      rw [hmvals_len]; change (8 : Int) * Int.ofNat i ≤ Int.ofNat (vals.length * 8); simp only [Int.ofNat_eq_natCast]; omega
    icases ptr_inbounds_alive_shrink pl.ptr.thin_pointer (gcSz8.bytes * Int.ofNat i) (⟨mvals.length * gcSz8.raw⟩ : Size).bytes dq_al
      (Int.mul_nonneg (by decide) (Int.natCast_nonneg i)) hoff_le $$ Hpi_full with ⟨Hpi_i, Hrestore_full⟩
    have hinb_off_s : SpecInt.inBounds (gcSz8.bytes * Int.ofNat i) .Signed (Target.ptrSize X86_64) = true := by
      rw [show gcSz8.bytes * Int.ofNat i = Int.ofNat (8 * i) by unfold gcSz8 Size.bytes; simp only [Int.ofNat_eq_natCast]; omega]
      exact gcLoops_inBounds_signed_of_lt_2pow63 (by omega)
    have hinb_off_u : SpecInt.inBounds (pl.ptr.thin_pointer.addr + gcSz8.bytes * Int.ofNat i) .Unsigned (Target.ptrSize X86_64) = true := by
      have hpl_addr : pl.ptr.thin_pointer.addr = thinPtr.addr := rfl
      have hmul_le : gcSz8.bytes * Int.ofNat i ≤ Int.ofNat (8 * vals.length) :=
        show Int.ofNat (8 * i) ≤ Int.ofNat (8 * vals.length) from Int.ofNat_le.mpr (Nat.mul_le_mul_left 8 (Nat.le_of_lt hi))
      exact specInt_inBounds_unsigned_le
        (Int.add_nonneg (hpl_addr ▸ Int.le_of_lt hba_tp) (Int.mul_nonneg (by decide) (Int.natCast_nonneg i)))
        (hpl_addr ▸ Int.add_le_add_left hmul_le thinPtr.addr) hinb_tp
    iexists gcU64Ty, (Int.ofNat vals.length), (Int.ofNat i), gcSz8, gcAl8, dq_al
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, Int.natCast_nonneg i, Int.ofNat_lt.mpr hi, rfl, hinb_off_s, hinb_off_u⟩ }
    isplitl [Hpi_i]; { iexact Hpi_i }
    iintro Hpi_i'; ihave Hsl := Hclose_sl $$ Hraw_sl (Hrestore_full $$ Hpi_i')
    have hget_vi : mvals[i]? = some (.Int (Int.ofNat vi.toNat)) := by dsimp only [mvals]; rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
    icases live_typed_slice_pts_elem_acc pc0.env pl dq mvals gcU64Ty gcSz8 gcAl8 i (.Int (Int.ofNat vi.toNat)) (gc_u64_wf _) gc_u64_layout hget_vi $$ Hsl with ⟨Helem, Hclose_elem⟩
    have hpl_off_eq :
        ({ ptr := ThinPointer.widen
             { addr := pl.ptr.thin_pointer.addr + gcSz8.bytes * Int.ofNat i,
               provenance := pl.ptr.thin_pointer.provenance } none,
           aligned := pl.aligned } : MrPlace) =
          placeOffset pl ⟨i * gcSz8.raw⟩ :=
      congrArg (fun a => ({ ptr := ThinPointer.widen { addr := a, provenance := pl.ptr.thin_pointer.provenance } none,
                            aligned := pl.aligned } : MrPlace))
        (by change _ + Int.ofNat (8 * i) = _ + Int.ofNat (i * 8); rw [Nat.mul_comm])
    dsimp only; rw [hpl_off_eq]; iexists dq, (.Int (Int.ofNat vi.toNat))
    isplitr; { ipureintro; exact ⟨gc_u64_wf _, gc_u64_noSafePtrs⟩ }; isplitl [Helem]; { iexact Helem }
    iintro Helem; ihave Hsl := Hclose_elem $$ Helem; isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; iframe Hp_x Hp_i Hsl
  ihave Hlw := hload_wp $$ [Hp_x Hp_i Hsl]; · iframe Hlp_x Hlp_i Hinb Hp_x Hp_i Hsl
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hlw
  iintro %mv_o %ty_o ⟨⟨%hmv_o, %hty_o⟩, Hp_x, Hp_i, Hsl⟩; subst hmv_o hty_o
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gc_u64_wf _, gc_u64_noSafePtrs⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { iapply (gc_u64_val_valid pc0.env vi) }
  rw [hk, show (Bool.and _ (!tyDefinitelyNoRetag containersCrate (.Scalar (.Integer (.Unsigned .U64))))) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hp_d %st' %hsr'; iapply Hk $$ Hp_d Hp_x Hp_i Hsl %st' %hsr'

/-- Step `_dst := Ref(*_src, .Shared)` on `&[u64]` into an `uninit` local slot. -/
private theorem gcLoops_step_reborrow_slice_shr
    {pc0 : ProgCtx X86_64} {sem : SemCtx X86_64 GF pc0} {ctx : AstFunCtx X86_64 GF pc0 sem}
    {ci : AstCallerInfo X86_64 ctx} {TermPost : TerminationInfo → IProp GF}
    (hbundle : pc0.bundle = containersProgBundle) (hmenv : ctx.κ.monoEnv = emptyMonoEnv)
    (hk : ctx.krate = containersCrate) (hp : ctx.ptrSize = 8) {dst src : Nat} {dstRefTy srcRefTy : MiniRust.LLBC.Ty}
    (hmfn_dst : ctx.mfn.locals.get ⟨mkName dst⟩ = some gcRefShrSliceU64Ty)
    {rest : List MiniRust.LLBC.Statement} {post : LAstPost X86_64 GF}
    {st : AstState X86_64 ctx ci
      (.Assign { kind := .Local dst, ty := dstRefTy }
        (.Ref { kind := .Projection { kind := .Local src, ty := srcRefTy } .Deref, ty := .Slice (.Scalar (.Integer (.Unsigned .U64))) } .Shared) :: rest)}
    {live : List (LocalName × ThinPointer (BasicProvenance Unit))} (fr : StackFrame (BasicMem X86_64))
    (hst : st.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    (hfn : fr.func = ctx.mfn) (hlocs : MainLocals fr.locals live) (id_dst id_src : AllocId) (ba_dst ba_src : Address)
    (hmem_dst : (⟨mkName dst⟩, ⟨ba_dst, some (id_dst, ())⟩) ∈ live) (dq : DFrac) (thinPtr : MrThinPtr) (mvals : List MrValue)
    (hba_tp : 0 < thinPtr.addr) (hal_tp : gcAl8.isAligned thinPtr.addr = true)
    (hinb_tp : SpecInt.inBounds (thinPtr.addr + Int.ofNat (8 * mvals.length)) .Unsigned (Target.ptrSize X86_64) = true) (hvsz : 8 * mvals.length < 2 ^ 63) :
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat mvals.length)))
    let pl : MrPlace := { ptr := widePtr, aligned := true }
    alloc_info (T := X86_64) id_dst .Stack ba_dst gcSz16 gcAl8 -∗ localPlace X86_64 fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 -∗
    live_place_pts_uninit X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) gcRefShrSliceU64Ty -∗
    live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
    live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty -∗ live_place_inbounds X86_64 pl ⟨mvals.length * gcSz8.raw⟩ -∗
    ((live_place_pts X86_64 pc0.env (stackPlace id_dst ba_dst) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty -∗
      live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty -∗
      ∀ st', ⌜Thread.SameRuntime st.th st'.th⌝ -∗ LAstWP ctx ci TermPost ci.entryMask rest post st') -∗
      LAstWP ctx ci TermPost ci.entryMask _ post st) := by
  intro widePtr pl; iintro #Hinfo_d #Hlp_s Hun_d Hp_s Hsl #Hinb Hk
  have hcur : st.th.curFrame = .ret fr := by rw [hst, Thread.curFrame_append_singleton]
  ihave #Hlp_d := gcLoops_mkLp hfn hlocs dst id_dst ba_dst gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_dst hmem_dst $$ Hinfo_d
  ihave #Hpv_sl := gcLoops_ptr_valid_sliceU64 (GF := GF) pc0.env thinPtr mvals.length hba_tp hal_tp hinb_tp hvsz
  let D : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨mvals.length * gcSz8.raw⟩)
  have hDeref_sl := gcLoops_iwp_checkValueDeref_ptr_sliceU64 (GF := GF) TermPost ci.tid pc0.env thinPtr dq mvals
  iapply (last_assign_uninit' ⟨(fun _ h => by cases h), Or.inr (fun _ _ _ h => by cases h)⟩)
  iintro %mD %mR %mmD %mmR %⟨hpl, hrl, hpi, hvi⟩
  rw [hk, hp, hbundle] at hpl hrl; rw [hbundle, hmenv] at hpi hvi
  have hmD := gc_placeLowers_local hpl; subst hmD; have hmmD := gc_placeInst_local hpi; subst hmmD
  have hmmR : mmR = .AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) (.Slice gcU64Ty)) (.Ref .Immutable gcSliceU64Pointee) := by
    dsimp only [RvalueLowers, checkRvalueLowers] at hrl
    cases mR with
    | AddrOf mTgt ptrTy =>
      dsimp only at hrl; simp only [Bool.and_eq_true] at hrl; rcases hrl with ⟨hpl_t, href_pt⟩
      dsimp only [PlaceLowers, checkPlaceLowers] at hpl_t; unfold checkPlaceLowersAux at hpl_t
      cases mTgt with
      | Deref mBase pt_d => cases mBase with
        | Load mLoc =>
          dsimp only at hpl_t; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpl_t
          rw [gc_placeLowersAux_local hpl_t.1] at hvi
          have hres_d : ∀ ap, (MiniRust.Poly.resolvePoly? X86_64 containersProgBundle emptyMonoEnv pt_d ap).map (·.ty) =
              .ok (.Slice gcU64Ty) := fun ap => by
            rw [gcLoops_resolveSliceU64_fuel (ap := ap) 62 hpl_t.2]; rfl
          have hres_ptr : resolvePolyTy? X86_64 containersProgBundle emptyMonoEnv ptrTy =
              .ok (.Ptr (.Ref .Immutable gcSliceU64Pointee)) := by
            cases hgp : containersProgBundle.polyTypes[ptrTy]? with
            | none => rw [hgp] at href_pt; cases href_pt
            | some pd =>
              rw [hgp] at href_pt; cases pd <;> try (cases href_pt; done)
              next m p_in =>
                simp only [Bool.and_eq_true, beq_iff_eq] at href_pt; rcases href_pt with ⟨rfl, htyl_in⟩
                unfold resolvePolyTy? MiniRust.Poly.resolvePoly?
                obtain ⟨hlt_p, hget_p⟩ := Array.getElem?_eq_some_iff.mp hgp
                have hg_ptr : getPolyTy? containersProgBundle ptrTy = .ok (.Ref .Immutable p_in) := by
                  unfold getPolyTy?; simp only [hlt_p, ↓reduceDIte, hget_p]; rfl
                rw [hg_ptr]; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
                rw [gcLoops_resolveSliceU64_fuel 61 htyl_in]; rfl
          cases hvi with | addrOf _ _ _ mPtrTy hpi_t hres_p =>
            have hmp' := gcLoops_ok_ptr_inj (hres_ptr.symm.trans hres_p); subst hmp'
            cases hpi_t with | deref _ _ _ mTy hvl hr_d =>
              simp only [↓reduceIte] at hr_d
              have hm := gcLoops_ok_inj ((hres_d true).symm.trans hr_d); subst hm; rw [gc_valueInst_loadLocal hvl]
        | _ => dsimp only at hpl_t; simp at hpl_t
      | _ => dsimp only at hpl_t; simp at hpl_t
    | _ => cases hrl
  subst hmmR
  ihave Hpl_d := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th fr dst id_dst ba_dst gcRefShrSliceU64Ty gcSz16 gcAl8 hcur $$ Hlp_d
  iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hp_s Hsl Hk] Hpl_d
  iintro %pd %tyd ⟨%hpd, %htyd⟩; subst hpd htyd
  have hreb_wp :
      iprop(localPlace X86_64 fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 ∗
        live_place_inbounds X86_64 pl ⟨mvals.length * gcSz8.raw⟩ ∗
        ptr_valid X86_64 pc0.env widePtr (.Ref .Immutable gcSliceU64Pointee) ∗
        live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid ⊤ ci.entryMask ci.entryMask
          st.th (.AddrOf (.Deref (.Load (.Local ⟨mkName src⟩)) (.Slice gcU64Ty)) (.Ref .Immutable gcSliceU64Pointee))
          (fun mv_o ty_o => iprop(⌜mv_o = .Ptr widePtr ∧ ty_o = gcRefShrSliceU64Ty⌝ ∗
            live_place_pts X86_64 pc0.env (stackPlace id_src ba_src) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D)) := by
    refine lval_addrOf_safe_valid ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th _ (.Ref .Immutable gcSliceU64Pointee) gcSliceU64Pointee rfl _ _ ?_
    refine lplace_deref_slice_live_pts ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st.th (.Load (.Local ⟨mkName src⟩)) (.Slice gcU64Ty) _ _ ?_
    iintro ⟨#Hlp_s_i, #Hinb_i, #Hpv_sl_i, Hp_s, HD⟩
    ihave Hlv_s := lval_load_local_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
      st.th fr src id_src ba_src gcRefShrSliceU64Ty gcSz16 gcAl8 (.own 1) (.Ptr widePtr) D
      hcur (gcLoops_refShrSliceU64_wf _) hDeref_sl $$ Hlp_s_i Hp_s HD
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [] Hlv_s
    iintro %v1 %ty1 ⟨⟨%hv1, %hty1⟩, Hp_s, Hsl, _⟩; subst hv1 hty1
    iexists (.Ref .Immutable gcSliceU64Pointee), gcSliceU64Pointee, pl, dq, mvals, gcU64Ty, gcSz8, gcAl8, (.Slice gcSz8 gcAl8), gcAl8
    isplitr; { ipureintro; exact ⟨rfl, rfl, rfl, rfl, gcLoops_computeSize_sliceU64 pc0.env mvals.length, gc_u64_layout, rfl, rfl, hal_tp⟩ }
    isplitl [Hsl]; { iexact Hsl }; isplitr; { iexact Hinb_i }
    iintro Hsl
    icases live_typed_slice_pts_to_ptr_inbounds_acc pc0.env pl dq mvals gcU64Ty gcSz8 gcAl8 gc_u64_layout $$ [Hsl] with
      ⟨%dq_al, Hraw_sl, Hpi_full, Hclose_sl⟩; · iframe Hsl Hinb_i
    iexists ⟨mvals.length * gcSz8.raw⟩, dq_al
    isplitr; { ipureintro; exact ⟨by rw [hst]; simp, gcLoops_computeSize_sliceU64 pc0.env mvals.length⟩ }
    isplitr; { iexact Hpv_sl_i }; isplitl [Hpi_full]; { iexact Hpi_full }
    iintro Hpi_full'; ihave Hsl := Hclose_sl $$ Hraw_sl Hpi_full'
    isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; dsimp only [D]; iframe Hp_s Hsl Hinb_i
  ihave Hrb := hreb_wp $$ [Hp_s Hsl]
  · dsimp only [D]; isplitr; { iexact Hlp_s }; isplitr; { iexact Hinb }; isplitr; { iexact Hpv_sl }
    isplitl [Hp_s]; { iexact Hp_s }; isplitl [Hsl]; { iexact Hsl }; iexact Hinb
  iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hun_d Hk] Hrb
  iintro %mv5 %ty5 ⟨⟨%hmv5, %hty5⟩, Hp_s, HD⟩; subst hmv5 hty5
  isplitr; { ipureintro; exact ⟨rfl, containers_widePtrWf, gcLoops_refShrSliceU64_wf _⟩ }
  isplitl [Hun_d]; { iexact Hun_d }; isplitr; { rw [val_valid.eq_def]; dsimp only [gcRefShrSliceU64Ty]; iexact Hpv_sl }
  split
  · iexists D; isplitr; { ipureintro; exact hDeref_sl }; isplitl [HD]; { iexact HD }
    iintro Hp_d HD; isplit
    · iintro %thV %mmDV ⟨%hsrV, %hpiDV⟩; rw [gc_placeInst_local hpiDV]
      rcases gcLoops_frame_step hsrV hst hfn hlocs with ⟨frV, _, hfnV, hlocsV, hcurV⟩
      ihave #Hlp_dV := gcLoops_mkLp hfnV hlocsV dst id_dst ba_dst gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_dst hmem_dst $$ Hinfo_d
      ihave Hpl_dV := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid thV frV dst id_dst ba_dst gcRefShrSliceU64Ty gcSz16 gcAl8 hcurV $$ Hlp_dV
      iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp_d Hp_s HD Hk] Hpl_dV
      iintro %pV %tyV ⟨%hpV, %htyV⟩; subst hpV htyV
      isplitr; { ipureintro; exact ⟨rfl, rfl⟩ }; isplitl [Hp_d]; { iexact Hp_d }; isplitl [HD]; { iexact HD }
      iintro Hp_d ⟨Hsl, _⟩ %st' %hsr'; iapply Hk $$ Hp_d Hp_s Hsl %st' %hsr'
    · iintro %_ %_ %_ %st' %hsr'; icases HD with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl %st' %hsr'
  · iintro Hp_d %st' %hsr'; icases HD with ⟨Hsl, _⟩; iapply Hk $$ Hp_d Hp_s Hsl %st' %hsr'

private noncomputable def sliceSumSb : MiniRust.LLBC.StructuredBody :=
  sliceSumFd.body.getD { argCount := 0, locals := [], body := { statements := [] } }
private theorem sliceSum_lowered :
    AstFunLowered containersCrate 8 containersProgBundle sliceSumFd sliceSumPf := by gc_prove_lowered
private theorem sliceSum_inst :
    AstFunInst X86_64 containersProgBundle containersMonoProg containersLoopsTbl sliceSumPf emptyMonoEnv sliceSumMfn := by gc_prove_inst

private def gcLoops_checkSliceSumFn (mfn : Function) : Bool :=
  mfn.args == [⟨mkName 1⟩] && mfn.ret == ⟨mkName 0⟩ &&
  mfn.locals.get ⟨mkName 0⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 1⟩ == some gcRefShrSliceU64Ty &&
  mfn.locals.get ⟨mkName 2⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 3⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 4⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 5⟩ == some gcRefShrSliceU64Ty &&
  mfn.locals.get ⟨mkName 6⟩ == some .Bool && mfn.locals.get ⟨mkName 7⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 8⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 9⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 10⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 11⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 12⟩ == some gcU64Ty && mfn.locals.get ⟨mkName 13⟩ == some .Bool &&
  mfn.locals.get ⟨mkName 14⟩ == some gcTupleU64BoolTy && mfn.locals.get ⟨mkName 15⟩ == some gcU64Ty &&
  mfn.locals.get ⟨mkName 16⟩ == some gcTupleU64BoolTy

private theorem gcLoops_sliceSumMfn_ok : gcLoops_checkSliceSumFn sliceSumMfn = true := by gc_kernel_cbv

private def gcLoops_checkSliceLenAbi (mfn : Function) : Bool :=
  .Rust == mfn.calling_convention && mfn.locals.get mfn.ret == some gcU64Ty &&
  mfn.args == [⟨mkName 1⟩] && mfn.locals.get ⟨mkName 1⟩ == some gcRefShrSliceU64Ty

private theorem gcLoops_sliceLenAbi_ok : gcLoops_checkSliceLenAbi sliceLenMfn = true := by gc_kernel_cbv

/-- Verified parametric structured LLBC AST specification for `slice_sum(xs: &[u64]) -> u64` (`fun[2]`, `sliceSumMfn`). -/
theorem sliceSum_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (thinPtr : MrThinPtr) (vals : List UInt64) (hvsz : 8 * vals.length < 2 ^ 63)
    (hnoov : (vals.map UInt64.toNat).sum < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost sliceSumMfn (sliceSumSpec pc dq thinPtr vals hvsz hnoov) := by
  obtain ⟨pc0, henv0, hbundle0⟩ : ∃ pc0 : ProgCtx X86_64, pc0.env = pc.env ∧ pc0.bundle = containersProgBundle :=
    ⟨mkContainersProgCtx pc.env hprog, rfl, rfl⟩
  have hprog0 : pc0.env.prog = containersMonoProg := henv0 ▸ hprog
  have hfn_dom0 : ∀ fnName func, pc0.env.prog.functions.get fnName = some func →
      ∃ fnPtr : MrThinPtr, FnPtrDomValid pc0.env fnName fnPtr := henv0 ▸ hfn_dom
  let spec : LFnSpec GF := sliceSumSpec pc0 dq thinPtr vals hvsz hnoov
  have hspec0 : sliceSumSpec (GF := GF) pc dq thinPtr vals hvsz hnoov = spec := by
    dsimp only [spec, sliceSumSpec]; rw [henv0]
  rw [hspec0, lfn_spec_env_eq (pc₁ := pc) (pc₂ := pc0) henv0.symm]
  let κ : InstCtx X86_64 GF pc0 SemCtx.empty := InstCtx.empty
  let ctx : AstFunCtx X86_64 GF pc0 SemCtx.empty :=
    AstFunCtx.mk κ containersLoopsTbl containersCrate 8 sliceSumFd sliceSumSb sliceSumPf sliceSumMfn
      containers_widePtrWf (gc_body_eq_some_getD _ (by gc_kernel_cbv))
      (hbundle0.symm ▸ sliceSum_lowered) (hbundle0.symm ▸ hprog0.symm ▸ sliceSum_inst)
  have hac : ctx.sb.argCount = 1 := by dsimp only [ctx]; exact (by gc_cbv : sliceSumSb.argCount = 1)
  have hns : ∀ (k : Nat), k ≥ 2 → Bool.or (k == 0) (decide (k ≤ ctx.sb.argCount)) = false := fun k hk => by
    rw [hac]; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have hmfn_ctx : sliceSumMfn = ctx.mfn := by dsimp only [ctx]
  have hss : gcLoops_checkSliceSumFn ctx.mfn = true := hmfn_ctx ▸ gcLoops_sliceSumMfn_ok
  unfold gcLoops_checkSliceSumFn at hss; simp only [Bool.and_eq_true, beq_iff_eq] at hss
  rcases hss with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmfn_args, hmfn_ret⟩, hmfn_l0⟩, hmfn_l1⟩, hmfn_l2⟩, hmfn_l3⟩,
    hmfn_l4⟩, hmfn_l5⟩, hmfn_l6⟩, hmfn_l7⟩, hmfn_l8⟩, hmfn_l9⟩, hmfn_l10⟩, hmfn_l11⟩, hmfn_l12⟩, hmfn_l13⟩, hmfn_l14⟩, hmfn_l15⟩, hmfn_l16⟩
  have hsl_abi := gcLoops_sliceLenAbi_ok; unfold gcLoops_checkSliceLenAbi at hsl_abi; simp only [Bool.and_eq_true, beq_iff_eq] at hsl_abi
  rcases hsl_abi with ⟨⟨⟨hsl_cc, hsl_ret_ty⟩, hargs_sl⟩, hsl_l1⟩
  rw [hmfn_ctx]; apply lfn_spec_of_AstFun ctx TermPost spec
  iapply (lfn_wp_of_AstFun_ctx ctx TermPost spec iprop(emp))
  · intro ci ret_ptr arg_ptrs args hap _
    iintro _ Hpre; irevert Hpre; dsimp only [spec]; iintro Hpre; iunfold sliceSumSpec at Hpre
    let mvals : List MrValue := vals.map fun v => .Int (Int.ofNat v.toNat)
    have hmvals_len : mvals.length = vals.length := List.length_map _
    let widePtr := thinPtr.widen (some (.ElementCount (Int.ofNat vals.length))); let pl : MrPlace := { ptr := widePtr, aligned := true }
    icases Hpre with ⟨%⟨heq_args, hba_tp, hal_tp, hinb_tp⟩, Hsl, #Hinb⟩; subst heq_args
    have hinb_tp0 := specInt_inBounds_unsigned_le (Int.le_of_lt hba_tp) (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)) hinb_tp
    have hlen_lt : vals.length < 2 ^ 64 := by omega
    have hcnt_rep : gcU64Int.canRepresent (Int.ofNat vals.length) = true := gc_u64_canRepresent_of_lt hlen_lt
    let D : IProp GF := iprop(live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩)
    have hDeref_sl : D ⊢@{IProp GF} WPi (embedLangStep ci.tid (pc0.env.checkValueDerefLang (.Ptr widePtr) gcRefShrSliceU64Ty).run) @>
        langH X86_64 (threadWP pc0.env TermPost) NoErrPost; ⊤ {{ fun () => D }} := by
      simpa only [D, pl, widePtr, hmvals_len] using gcLoops_iwp_checkValueDeref_ptr_sliceU64 (GF := GF) TermPost ci.tid pc0.env thinPtr dq mvals
    iexists D; isplitr; · (ipureintro; rw [hmfn_args]; exact ⟨gcRefShrSliceU64Ty, hmfn_l1, gcLoops_refShrSliceU64_wf _, rfl, .inr hDeref_sl, trivial⟩)
    isplitl [Hsl]; · (dsimp only [D]; iframe Hsl Hinb)
    iintro %fr0 %st0 %hp Hret Hargs HtokRet ⟨Hsl, _⟩
    have hap' : arg_ptrs.length = 1 := by rwa [hac] at hap
    rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hap'
    irevert Hargs; rw [show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args]; unfold live_frame_args_pts
    dsimp only [List.zip, List.zipWith, listSep]; iintro ⟨Ha1, _⟩
    have hret_ty_eq : ci.callee_ret_ty = gcU64Ty :=
      Option.some.inj (Eq.symm ((show ctx.mfn.locals.get ctx.mfn.ret = some gcU64Ty from hmfn_ret ▸ hmfn_l0).symm.trans ci.hret_ty))
    iunfold live_frame_ret_pts at Hret; icases Hret with ⟨%id0, %sz0', %al0', %⟨hget0, hprov0, _, _, hlay0, _⟩, Htok0, Hun0⟩
    rw [hret_ty_eq, gc_u64_layout] at hlay0; cases hlay0
    iunfold live_frame_arg_pts at Ha1; icases Ha1 with ⟨%id1, %sz1', %al1', %ty1', %⟨hget1, hfty1, _, hprov1, _, _, hlay1, _⟩, Htok1, Hp1⟩
    have hfty1' : ty1' = gcRefShrSliceU64Ty := (Option.some.inj ((hp.2.1 ▸ hmfn_l1).symm.trans hfty1)).symm
    subst hfty1'; rw [gc_refShrSliceU64_layout] at hlay1; cases hlay1
    have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id0, ()) } := by cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov0
    have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by cases p1; exact congrArg (ThinPointer.mk _) hprov1
    irevert Hun0; rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iintro Hun0
    irevert Hp1; dsimp only; rw [hp1_eq, gc_stackPlace_widen_eq]; iintro Hp1
    icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz16 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
    have hlocs0 : MainLocals fr0.locals [(⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)] :=
      MainLocals.of_perm_sorted hp.2.2.2.2.2.1 (by have hpm := hp.2.2.2.2.1; rwa [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, show ctx.mfn.args = [⟨mkName 1⟩] from hmfn_args, hret_eq, hp1_eq] at hpm)
    have hst0_th : st0.th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr0], state := .Enabled, unwind_payloads := ci.up } := by simpa only [List.append_assoc] using hp.1
    ast_unfold_body
    iapply (last_storageLive_skip (ctx := ctx) (st := st0) (loc := 0) rfl); iintro %st1 %hst1
    iapply (gc_step_sl 12 gcU64Ty gcSz8 gcAl8 fr0 (hst1.trans hst0_th) hp.2.1 hlocs0 (hns 12 (by decide)) hmfn_l12 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id12 %ba12 %fr_s12 %st_s12 %⟨_, _, _, hfn_s12, hlocs_s12, hst_s12⟩ Htok12 Hun12 _
    iapply (gc_step_sl 13 .Bool gcSz1 gcAl1 fr_s12 hst_s12 hfn_s12 hlocs_s12 (hns 13 (by decide)) hmfn_l13 gc_bool_layout (gc_bool_wf _) rfl)
    iintro %id13 %ba13 %fr_s13 %st_s13 %⟨_, _, _, hfn_s13, hlocs_s13, hst_s13⟩ Htok13 Hun13 _
    iapply (gc_step_sl 14 gcTupleU64BoolTy gcSz16 gcAl8 fr_s13 hst_s13 hfn_s13 hlocs_s13 (hns 14 (by decide)) hmfn_l14 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
    iintro %id14 %ba14 %fr_s14 %st_s14 %⟨hba14, hal14, hinb14, hfn_s14, hlocs_s14, hst_s14⟩ Htok14 Hun14 _
    iapply (gc_step_sl 16 gcTupleU64BoolTy gcSz16 gcAl8 fr_s14 hst_s14 hfn_s14 hlocs_s14 (hns 16 (by decide)) hmfn_l16 gc_tupleU64Bool_layout (gc_tupleU64Bool_wf _) rfl)
    iintro %id16 %ba16 %fr_s16 %st_s16 %⟨hba16, hal16, hinb16, hfn_s16, hlocs_s16, hst_s16⟩ Htok16 Hun16 _
    iapply (gc_step_sl 2 gcU64Ty gcSz8 gcAl8 fr_s16 hst_s16 hfn_s16 hlocs_s16 (hns 2 (by decide)) hmfn_l2 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id2 %ba2 %fr_s2 %st_s2 %⟨_, _, _, hfn_s2, hlocs_s2, hst_s2⟩ Htok2 Hun2 #Hinfo2
    ihave #Hlp2_init := gcLoops_mkLp hfn_s2 hlocs_s2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp) $$ Hinfo2
    iapply (gcLoops_step_assign_const_u64 rfl rfl (v_int := 0) (Or.inr rfl) rfl 0 (by decide) rfl fr_s2 (by rw [hst_s2, Thread.curFrame_append_singleton]) id2 ba2) $$ Hlp2_init Hun2
    iintro Hp2 %st_a2 %hsr_a2; rcases gcLoops_frame_step hsr_a2 hst_s2 hfn_s2 hlocs_s2 with ⟨fr_a2, hst_a2, hfn_a2, hlocs_a2, _⟩
    iapply (gc_step_sl 3 gcU64Ty gcSz8 gcAl8 fr_a2 hst_a2 hfn_a2 hlocs_a2 (hns 3 (by decide)) hmfn_l3 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id3 %ba3 %fr_s3 %st_s3 %⟨_, _, _, hfn_s3, hlocs_s3, hst_s3⟩ Htok3 Hun3 #Hinfo3
    ihave #Hlp3_init := gcLoops_mkLp hfn_s3 hlocs_s3 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp) $$ Hinfo3
    iapply (gcLoops_step_assign_const_u64 rfl rfl (v_int := 0) (Or.inl rfl) rfl 0 (by decide) rfl fr_s3 (by rw [hst_s3, Thread.curFrame_append_singleton]) id3 ba3) $$ Hlp3_init Hun3
    iintro Hp3 %st_a3 %hsr_a3; rcases gcLoops_frame_step hsr_a3 hst_s3 hfn_s3 hlocs_s3 with ⟨fr_a3, hst_a3, hfn_a3, hlocs_a3, _⟩
    iapply (gc_step_sl 4 gcU64Ty gcSz8 gcAl8 fr_a3 hst_a3 hfn_a3 hlocs_a3 (hns 4 (by decide)) hmfn_l4 gc_u64_layout (gc_u64_wf _) rfl)
    iintro %id4 %ba4 %fr_s4 %st_s4 %⟨_, _, _, hfn_s4, hlocs_s4, hst_s4⟩ Htok4 Hun4 #Hinfo4
    iapply (gc_step_sl 5 gcRefShrSliceU64Ty gcSz16 gcAl8 fr_s4 hst_s4 hfn_s4 hlocs_s4 (hns 5 (by decide)) hmfn_l5 gc_refShrSliceU64_layout (gcLoops_refShrSliceU64_wf _) rfl)
    iintro %id5 %ba5 %fr_s5 %st_s5 %⟨_, _, _, hfn_s5, hlocs_s5, hst_s5⟩ Htok5 Hun5 #Hinfo5
    ihave #Hlp1_s5 := gcLoops_mkLp hfn_s5 hlocs_s5 1 id1 p1.addr gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_l1 (by simp) $$ Hinfo1
    iapply (gcLoops_step_reborrow_slice_shr hbundle0 rfl rfl rfl hmfn_l5 fr_s5 hst_s5 hfn_s5 hlocs_s5
      id5 id1 ba5 p1.addr (by simp) dq thinPtr mvals hba_tp hal_tp (hmvals_len ▸ hinb_tp) (hmvals_len ▸ hvsz)) $$ Hinfo5 Hlp1_s5 Hun5 [Hp1] [Hsl] [Hinb]
    · rw [hmvals_len]; iexact Hp1
    · rw [hmvals_len]; iexact Hsl
    · rw [hmvals_len]; iexact Hinb
    rw [hmvals_len]; iintro Hp5 Hp1 Hsl %st_c12 %hsr_c12
    rcases gcLoops_frame_step hsr_c12 hst_s5 hfn_s5 hlocs_s5 with ⟨fr_c12, hst_c12, hfn_c12, hlocs_c12, hcur_c12⟩
    have hlast_c12 : ∃ fr' : StackFrame (BasicMem X86_64), st_c12.th.stack.getLast? = some fr' ∧ fr'.locals.get ⟨mkName 4⟩ = some ⟨ba4, some (id4, ())⟩ :=
      ⟨fr_c12, by rw [hst_c12]; exact List.getLast?_concat, hlocs_c12.get (by simp)⟩
    have hget_slen : containersMonoProg.functions.get sliceLenName = some sliceLenMfn := gcLoops_opt_getD (d := makeStartFunction ⟨mkName 0⟩) (by gc_kernel_cbv)
    have hdom_slen : ∀ (fp : MiniRust.LLBC.FnPtr) callee fnName, FnPtrLowers ctx.krate ctx.ptrSize pc0.bundle fp callee →
        CalleeInst X86_64 pc0.bundle pc0.env.prog ctx.tbl ctx.κ.monoEnv callee (some fnName) → ∃ fnPtr, FnPtrDomValid pc0.env fnName fnPtr :=
      fun _ _ fnName _ hci => let ⟨callee_fn, hfn_p⟩ := calleeInst_some_fn hci; hfn_dom0 fnName callee_fn hfn_p
    ihave #Hlp5_c12 := gcLoops_mkLp hfn_c12 hlocs_c12 5 id5 ba5 gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_l5 (by simp) $$ Hinfo5
    iapply (Iris.BI.later_intro.trans (last_call_lfn_local_uninit (lid := 4) rfl rfl gcU64Ty ⟨ba4, some (id4, ())⟩ hmfn_l4 (gc_u64_wf _) gc_u64_noSafePtrs hlast_c12
      _ rfl (regularDirectCall_of_funId ctx) (hdom_slen _) (sliceLenSpec pc0 dq thinPtr mvals) _ (.refl _)))
    iintro %callee %cc %cargs %fnName %callee_fn %mArgs %⟨hfp_l, habi, hcargs, hci, hfn_prog, hargs_inst⟩
    have hfn_eq := gcLoops_calleeInst_sliceLen (by gc_cbv) (hbundle0 ▸ hfp_l) (hbundle0 ▸ hprog0 ▸ hci)
    rw [hprog0, hfn_eq, hget_slen] at hfn_prog; have hcfn := Option.some.inj hfn_prog; subst hcfn
    have hcc_rust : cc = .Rust := by
      cases cc
      · rfl
      · exfalso; apply Bool.false_ne_true
        have hhk : ctx.krate = containersCrate := by dsimp only [ctx]
        rw [hhk] at habi; rw [← habi]; symm; gc_cbv
    isplitr; { iapply (sliceLenMfn_lfn_spec pc0 hprog0 TermPost hfn_dom0 dq thinPtr mvals hinb_tp0 (hmvals_len ▸ hcnt_rep)) }
    isplitl [Hun4]; { rw [gc_stackPlace_widen_eq]; iexact Hun4 }
    rcases cargs with _ | ⟨ca1, _ | ⟨_, _⟩⟩
    · cases hcargs
    · have hca1 : ca1 = .InPlace (.Local 5) := by
        dsimp only [CallArgsLowers, checkCallArgsLowers, checkCallArgLowers] at hcargs
        cases ca1 with
        | InPlace mp => obtain ⟨h1, _⟩ := (Bool.and_eq_true _ _).mp hcargs; obtain ⟨_, hpl5⟩ := (Bool.and_eq_true _ _).mp h1; exact congrArg PolyArgumentExpr.InPlace (gc_placeLowers_local hpl5)
        | ByValue _ => dsimp only [packedSubsliceInfoAny?] at hcargs; cases hcargs
      subst hca1; cases hargs_inst with
      | cons ha1 hnil =>
        cases hnil; cases ha1 with
        | inPlace _ mmP5 hpi_a1 =>
          rw [gc_placeInst_local hpi_a1]
          let Rest12 : IProp GF := iprop(
            stackSlotTok X86_64 id0 .Stack ret_ptr.addr gcSz8 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id0 ret_ptr.addr) (.own 1) gcU64Ty ∗
            stackSlotTok X86_64 id1 .Stack p1.addr gcSz16 gcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗
            stackSlotTok X86_64 id2 .Stack ba2 gcSz8 gcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int 0) gcU64Ty ∗
            stackSlotTok X86_64 id3 .Stack ba3 gcSz8 gcAl8 ∗ live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int 0) gcU64Ty ∗
            stackSlotTok X86_64 id4 .Stack ba4 gcSz8 gcAl8 ∗ stackSlotTok X86_64 id5 .Stack ba5 gcSz16 gcAl8 ∗
            stackSlotTok X86_64 id12 .Stack ba12 gcSz8 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id12 ba12) (.own 1) gcU64Ty ∗
            stackSlotTok X86_64 id13 .Stack ba13 gcSz1 gcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id13 ba13) (.own 1) .Bool ∗
            stackSlotTok X86_64 id14 .Stack ba14 gcSz16 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id14 ba14) (.own 1) gcTupleU64BoolTy ∗
            stackSlotTok X86_64 id16 .Stack ba16 gcSz16 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id16 ba16) (.own 1) gcTupleU64BoolTy ∗
            AstRetToken ctx ci TermPost (spec.Post ci.γt))
          let P_arg : IProp GF := iprop(localPlace X86_64 fr_c12 5 id5 ba5 gcRefShrSliceU64Ty gcSz16 gcAl8 ∗ live_place_inbounds X86_64 pl ⟨vals.length * gcSz8.raw⟩ ∗
            live_place_pts X86_64 pc0.env (stackPlace id5 ba5) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗ D ∗ Rest12)
          iapply (LArgListWP_cons ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F₂ := ci.entryMask) st_c12.th (.InPlace (.Local ⟨mkName 5⟩)) [] _ P_arg)
          · refine larg_inPlace_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st_c12.th (.Local ⟨mkName 5⟩) _ P_arg ?_
            iintro ⟨#Hlp5_i, #Hinb, Hp5, HD, Hrest⟩
            ihave Hpl5' := lplace_local ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid st_c12.th fr_c12 5 id5 ba5 gcRefShrSliceU64Ty gcSz16 gcAl8 hcur_c12 $$ Hlp5_i
            iapply (LPlaceWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$ [Hp5 HD Hrest] Hpl5'
            iintro %p5' %ty5' ⟨%hp5', %hty5'⟩; subst hp5' hty5'; iexists (.Ptr widePtr), D
            isplitr; { ipureintro; exact ⟨gcLoops_refShrSliceU64_wf _, hDeref_sl⟩ }; isplitl [Hp5]; { iexact Hp5 }; isplitl [HD]; { iexact HD }
            iintro ⟨Hun5', #Hv5, HD⟩
            ihave Hnil := LArgListWP_nil ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid (F := ci.entryMask) st_c12.th $$ []; { itrivial }
            iapply (LArgListWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) ci.tid) $$ [Hun5' HD Hrest] Hnil
            iintro %restA %hrestA; subst hrestA; have ⟨hsl_wf, hsl_vsz⟩ := function_wf_of_initOk containersMonoProg_initOk hget_slen
            isplitr
            · ipureintro; refine ⟨hprog0 ▸ hsl_wf, hsl_vsz, hcc_rust.trans hsl_cc, hsl_ret_ty, gcLoops_abi_u64, by rw [hargs_sl]; rfl, ?_⟩
              intro loc cval cty hmem; rw [hargs_sl] at hmem; simp at hmem; rcases hmem with ⟨rfl, _, rfl⟩
              exact ⟨gcRefShrSliceU64Ty, hsl_l1, gcLoops_abi_refSlice, gcLoops_refShrSliceU64_wf _⟩
            isplitr; { dsimp only [listSep]; isplitr; { iexact Hv5 }; itrivial }
            isplitl [HD]; · (iunfold sliceLenSpec; icases HD with ⟨Hsl, _⟩; rw [hmvals_len]; isplitr; { ipureintro; rfl }; iframe Hsl Hinb)
            iintro %rv Hpost_len Hp4 %st_p13 %hsr_p13; iunfold sliceLenSpec at Hpost_len; icases Hpost_len with ⟨%hrv, Hsl, _⟩; rw [hmvals_len] at hrv; subst hrv
            irevert Hsl; rw [hmvals_len]; iintro Hsl; irevert Hp4; rw [gc_stackPlace_widen_eq]; iintro Hp4
            icases Hrest with ⟨Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Htok3, Hp3, Htok4, Htok5, Htok12, Hun12, Htok13, Hun13, Htok14, Hun14, Htok16, Hun16, HtokRet⟩
            icases stackSlotTok_extract_info id0 .Stack ret_ptr.addr gcSz8 gcAl8 $$ Htok0 with ⟨Htok0, #Hinfo0⟩
            icases stackSlotTok_extract_info id1 .Stack p1.addr gcSz16 gcAl8 $$ Htok1 with ⟨Htok1, #Hinfo1⟩
            icases stackSlotTok_extract_info id2 .Stack ba2 gcSz8 gcAl8 $$ Htok2 with ⟨Htok2, #Hinfo2⟩
            icases stackSlotTok_extract_info id3 .Stack ba3 gcSz8 gcAl8 $$ Htok3 with ⟨Htok3, #Hinfo3⟩
            icases stackSlotTok_extract_info id4 .Stack ba4 gcSz8 gcAl8 $$ Htok4 with ⟨Htok4, #Hinfo4⟩
            icases stackSlotTok_extract_info id12 .Stack ba12 gcSz8 gcAl8 $$ Htok12 with ⟨Htok12, #Hinfo12⟩
            icases stackSlotTok_extract_info id13 .Stack ba13 gcSz1 gcAl1 $$ Htok13 with ⟨Htok13, #Hinfo13⟩
            icases stackSlotTok_extract_info id14 .Stack ba14 gcSz16 gcAl8 $$ Htok14 with ⟨Htok14, #Hinfo14⟩
            icases stackSlotTok_extract_info id16 .Stack ba16 gcSz16 gcAl8 $$ Htok16 with ⟨Htok16, #Hinfo16⟩
            ihave #Hinb14 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id14 .Stack ba14 gcSz16 gcAl8 $$ Hinfo14
            ihave #Hinb16 := live_place_inbounds_of_whole_alloc (T := X86_64) (GF := GF) id16 .Stack ba16 gcSz16 gcAl8 $$ Hinfo16
            rcases gcLoops_frame_step hsr_p13 hst_c12 hfn_c12 hlocs_c12 with ⟨fr_p13, hst_p13, hfn_p13, hlocs_p13, _⟩
            iapply (gcLoops_sd_uninit 5 gcRefShrSliceU64Ty gcSz16 gcAl8 fr_p13 hst_p13 hfn_p13 hlocs_p13 (hns 5 (by decide)) hmfn_l5 gc_refShrSliceU64_layout (gcLoops_refShrSliceU64_wf _) id5 ba5 (by simp)) $$ Htok5 Hun5'
            iintro %fr_loop0 %st_loop0 %⟨hfn_loop0, hlocs_loop0, hst_loop0⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs_loop0
            let live_loop : List (LocalName × ThinPointer (BasicProvenance Unit)) :=
              [(⟨mkName 4⟩, ⟨ba4, some (id4, ())⟩), (⟨mkName 3⟩, ⟨ba3, some (id3, ())⟩), (⟨mkName 2⟩, ⟨ba2, some (id2, ())⟩),
               (⟨mkName 16⟩, ⟨ba16, some (id16, ())⟩), (⟨mkName 14⟩, ⟨ba14, some (id14, ())⟩), (⟨mkName 13⟩, ⟨ba13, some (id13, ())⟩),
               (⟨mkName 12⟩, ⟨ba12, some (id12, ())⟩), (⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩), (⟨mkName 1⟩, ⟨p1.addr, some (id1, ())⟩)]
            let LoopSlots (i_val acc_val : Nat) : IProp GF := iprop(
              live_place_pts X86_64 pc0.env (stackPlace id2 ba2) (.own 1) (.Int (Int.ofNat i_val)) gcU64Ty ∗
              live_place_pts X86_64 pc0.env (stackPlace id3 ba3) (.own 1) (.Int (Int.ofNat acc_val)) gcU64Ty ∗
              live_place_pts X86_64 pc0.env (stackPlace id4 ba4) (.own 1) (.Int (Int.ofNat vals.length)) gcU64Ty ∗
              live_place_pts X86_64 pc0.env (stackPlace id1 p1.addr) (.own 1) (.Ptr widePtr) gcRefShrSliceU64Ty ∗
              live_typed_slice_pts X86_64 pc0.env pl dq mvals gcU64Ty ∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id12 ba12) (.own 1) gcU64Ty ∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id13 ba13) (.own 1) .Bool ∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id14 ba14) (.own 1) gcTupleU64BoolTy ∗
              live_place_pts_uninit X86_64 pc0.env (stackPlace id16 ba16) (.own 1) gcTupleU64BoolTy)
            let Inv (th : Thread (BasicMem X86_64)) : IProp GF := iprop(
              ∃ (i : Nat) (fr_cur : StackFrame (BasicMem X86_64)),
                ⌜i ≤ vals.length ∧ th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_cur], state := .Enabled, unwind_payloads := ci.up } ∧
                  fr_cur.func = ctx.mfn ∧ MainLocals fr_cur.locals live_loop⌝ ∗ LoopSlots i ((vals.take i |>.map UInt64.toNat).sum))
            let Q_after (th_brk : Thread (BasicMem X86_64)) : IProp GF := iprop(
              ∃ (id6 : AllocId) (ba6 : Address) (id7 : AllocId) (ba7 : Address) (id8 : AllocId) (ba8 : Address) (fr_brk : StackFrame (BasicMem X86_64)),
                ⌜th_brk = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_brk], state := .Enabled, unwind_payloads := ci.up } ∧ fr_brk.func = ctx.mfn ∧
                  MainLocals fr_brk.locals ((⟨mkName 8⟩, ⟨ba8, some (id8, ())⟩) :: (⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop)⌝ ∗
                stackSlotTok X86_64 id6 .Stack ba6 gcSz1 gcAl1 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id6 ba6) (.own 1) .Bool ∗
                stackSlotTok X86_64 id7 .Stack ba7 gcSz8 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id7 ba7) (.own 1) gcU64Ty ∗
                stackSlotTok X86_64 id8 .Stack ba8 gcSz8 gcAl8 ∗ live_place_pts_uninit X86_64 pc0.env (stackPlace id8 ba8) (.own 1) gcU64Ty ∗
                LoopSlots vals.length ((vals.map UInt64.toNat).sum))
            iapply (Iris.BI.later_intro.trans (last_loop_loeb (by gc_cbv) Inv Q_after _ (.refl _)))
            isplitl [Hp2 Hp3 Hp4 Hp1 Hsl Hun12 Hun13 Hun14 Hun16]
            · iintro %th0 %⟨hsr0, _⟩; rcases gcLoops_frame_step hsr0 hst_loop0 hfn_loop0 hlocs_loop0 with ⟨fr0', hth0, hfn0', hlocs0', _⟩
              iexists 0, fr0'; isplitr; { ipureintro; exact ⟨Nat.zero_le _, hth0, hfn0', hlocs0'⟩ }
              dsimp only [LoopSlots]; simp only [List.take_zero, List.map_nil, List.sum_nil]; iframe Hp2 Hp3 Hp4 Hp1 Hsl Hun12 Hun13 Hun14 Hun16
            isplitl []
            · iintro !> %st_body %cont %_ Hinv Hback
              icases Hinv with ⟨%i, %fr_b, %⟨hi_le, hstb_th, hfn_b, hlocs_b⟩, Hp2, Hp3, Hp4, Hp1, Hsl, Hun12, Hun13, Hun14, Hun16⟩
              iapply (gc_step_sl 6 .Bool gcSz1 gcAl1 fr_b hstb_th hfn_b hlocs_b (hns 6 (by decide)) hmfn_l6 gc_bool_layout (gc_bool_wf _) rfl)
              iintro %id6 %ba6 %fr_b1 %st_b1 %⟨_, _, _, hfn_b1, hlocs_b1, hst_b1⟩ Htok6 Hun6 #Hinfo6
              iapply (gc_step_sl 7 gcU64Ty gcSz8 gcAl8 fr_b1 hst_b1 hfn_b1 hlocs_b1 (hns 7 (by decide)) hmfn_l7 gc_u64_layout (gc_u64_wf _) rfl)
              iintro %id7 %ba7 %fr_b2 %st_b2 %⟨_, _, _, hfn_b2, hlocs_b2, hst_b2⟩ Htok7 Hun7 #Hinfo7
              ihave #Hlp7_b2 := gcLoops_mkLp hfn_b2 hlocs_b2 7 id7 ba7 gcU64Ty gcSz8 gcAl8 hmfn_l7 (by simp) $$ Hinfo7
              ihave #Hlp2_b2 := gcLoops_mkLp hfn_b2 hlocs_b2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
              iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hlen_lt) fr_b2 (by rw [hst_b2, Thread.curFrame_append_singleton]) id7 id2 ba7 ba2) $$ Hlp7_b2 Hlp2_b2 Hun7 Hp2
              iintro Hp7 Hp2 %st_b3 %hsr_b3; rcases gcLoops_frame_step hsr_b3 hst_b2 hfn_b2 hlocs_b2 with ⟨fr_b3, hst_b3, hfn_b3, hlocs_b3, _⟩
              iapply (gc_step_sl 8 gcU64Ty gcSz8 gcAl8 fr_b3 hst_b3 hfn_b3 hlocs_b3 (hns 8 (by decide)) hmfn_l8 gc_u64_layout (gc_u64_wf _) rfl)
              iintro %id8 %ba8 %fr_b4 %st_b4 %⟨_, _, _, hfn_b4, hlocs_b4, hst_b4⟩ Htok8 Hun8 #Hinfo8
              ihave #Hlp8_b4 := gcLoops_mkLp hfn_b4 hlocs_b4 8 id8 ba8 gcU64Ty gcSz8 gcAl8 hmfn_l8 (by simp) $$ Hinfo8
              ihave #Hlp4_b4 := gcLoops_mkLp hfn_b4 hlocs_b4 4 id4 ba4 gcU64Ty gcSz8 gcAl8 hmfn_l4 (by simp [live_loop]) $$ Hinfo4
              iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) vals.length hlen_lt fr_b4 (by rw [hst_b4, Thread.curFrame_append_singleton]) id8 id4 ba8 ba4) $$ Hlp8_b4 Hlp4_b4 Hun8 Hp4
              iintro Hp8 Hp4 %st_b5 %hsr_b5; rcases gcLoops_frame_step hsr_b5 hst_b4 hfn_b4 hlocs_b4 with ⟨fr_b5, hst_b5, hfn_b5, hlocs_b5, hcur_b5⟩
              ihave #Hlp6_b5 := gcLoops_mkLp hfn_b5 hlocs_b5 6 id6 ba6 .Bool gcSz1 gcAl1 hmfn_l6 (by simp) $$ Hinfo6
              ihave #Hlp7_b5 := gcLoops_mkLp hfn_b5 hlocs_b5 7 id7 ba7 gcU64Ty gcSz8 gcAl8 hmfn_l7 (by simp) $$ Hinfo7
              ihave #Hlp8_b5 := gcLoops_mkLp hfn_b5 hlocs_b5 8 id8 ba8 gcU64Ty gcSz8 gcAl8 hmfn_l8 (by simp) $$ Hinfo8
              iapply (gcLoops_step_lt_locals rfl rfl (Or.inl rfl) (Or.inl rfl) i vals.length fr_b5 hcur_b5 id6 id7 id8 ba6 ba7 ba8) $$ Hlp6_b5 Hlp7_b5 Hlp8_b5 Hun6 Hp7 Hp8
              iintro Hp6 Hp7 Hp8 %st_b6 %hsr_b6
              ihave Hun7 := live_place_pts_to_uninit pc0.env (stackPlace id7 ba7) (.own 1) _ gcU64Ty $$ Hp7
              ihave Hun8 := live_place_pts_to_uninit pc0.env (stackPlace id8 ba8) (.own 1) _ gcU64Ty $$ Hp8
              rcases gcLoops_frame_step hsr_b6 hst_b5 hfn_b5 hlocs_b5 with ⟨fr_b6, hst_b6, hfn_b6, hlocs_b6, hcur_b6⟩
              ihave #Hlp6_b6 := gcLoops_mkLp hfn_b6 hlocs_b6 6 id6 ba6 .Bool gcSz1 gcAl1 hmfn_l6 (by simp) $$ Hinfo6
              -- [b.6] Switch(Move(_6))
              let Q_sw (th_sw : Thread (BasicMem X86_64)) : IProp GF := iprop(
                ∃ fr_sw : StackFrame (BasicMem X86_64),
                  ⌜i < vals.length ∧
                    th_sw = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr_sw], state := .Enabled, unwind_payloads := ci.up } ∧
                    fr_sw.func = ctx.mfn ∧ MainLocals fr_sw.locals live_loop⌝ ∗
                  LoopSlots (i + 1) ((vals.take (i + 1) |>.map UInt64.toNat).sum))
              iapply (last_switch_bool' rfl Q_sw)
              iintro %mSw %mmSw %⟨hop_sw, hvi_sw⟩
              rw [gc_opLowers_moveLocal hop_sw] at hvi_sw; rw [gc_valueInst_loadLocal hvi_sw]
              ihave Hlv_sw := lval_load_local_noSafePtrs_live ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid
                st_b6.th fr_b6 6 id6 ba6 .Bool gcSz1 gcAl1 (.own 1) (.Bool (decide (i < vals.length)))
                hcur_b6 (gc_bool_wf _) gc_bool_noSafePtrs $$ Hlp6_b6 Hp6
              iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc0.env TermPost) NoErrPost ci.tid) $$
                [Htok6 Htok7 Hun7 Htok8 Hun8 Hp2 Hp3 Hp4 Hp1 Hsl Hun12 Hun13 Hun14 Hun16 Hback] Hlv_sw
              iintro %v_sw %ty_sw ⟨⟨%hv_sw, %hty_sw⟩, Hp6⟩; subst hv_sw hty_sw
              by_cases hi_lt : i < vals.length
              · have hdec_t : decide (i < vals.length) = true := decide_eq_true hi_lt
                rw [hdec_t]; iexists true, _; isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
                isplitr [Hback]
                · iintro %st_br %hsr_br
                  rcases gcLoops_frame_step hsr_br hst_b6 hfn_b6 hlocs_b6 with ⟨fr_br, hst_br, hfn_br, hlocs_br, _⟩
                  iapply (gcLoops_sd_uninit 8 gcU64Ty gcSz8 gcAl8 fr_br hst_br hfn_br hlocs_br (hns 8 (by decide)) hmfn_l8 gc_u64_layout (gc_u64_wf _) id8 ba8 (by simp)) $$ Htok8 Hun8
                  iintro %fr_d8 %st_d8 %⟨hfn_d8, hlocs_d8, hst_d8⟩
                  change MainLocals fr_d8.locals ((⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_d8
                  iapply (gcLoops_sd_uninit 7 gcU64Ty gcSz8 gcAl8 fr_d8 hst_d8 hfn_d8 hlocs_d8 (hns 7 (by decide)) hmfn_l7 gc_u64_layout (gc_u64_wf _) id7 ba7 (by simp)) $$ Htok7 Hun7
                  iintro %fr_d7 %st_d7 %⟨hfn_d7, hlocs_d7, hst_d7⟩
                  change MainLocals fr_d7.locals ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_d7
                  iapply (gc_step_sl 9 gcU64Ty gcSz8 gcAl8 fr_d7 hst_d7 hfn_d7 hlocs_d7 (hns 9 (by decide)) hmfn_l9 gc_u64_layout (gc_u64_wf _) rfl)
                  iintro %id9 %ba9 %fr_s9 %st_s9 %⟨_, _, _, hfn_s9, hlocs_s9, hst_s9⟩ Htok9 Hun9 #Hinfo9
                  ihave #Hlp9_s9 := gcLoops_mkLp hfn_s9 hlocs_s9 9 id9 ba9 gcU64Ty gcSz8 gcAl8 hmfn_l9 (by simp) $$ Hinfo9
                  ihave #Hlp3_s9 := gcLoops_mkLp hfn_s9 hlocs_s9 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
                  have hacc_lt : ((vals.take i).map UInt64.toNat).sum < 2 ^ 64 := Nat.lt_of_le_of_lt (gcLoops_take_sum_le vals i) hnoov
                  iapply (gcLoops_step_copy_u64 rfl rfl (Or.inl rfl) ((vals.take i).map UInt64.toNat).sum hacc_lt
                    fr_s9 (by rw [hst_s9, Thread.curFrame_append_singleton]) id9 id3 ba9 ba3) $$ Hlp9_s9 Hlp3_s9 Hun9 Hp3
                  iintro Hp9 Hp3 %st_a9 %hsr_a9
                  rcases gcLoops_frame_step hsr_a9 hst_s9 hfn_s9 hlocs_s9 with ⟨fr_a9, hst_a9, hfn_a9, hlocs_a9, _⟩
                  iapply (gc_step_sl 10 gcU64Ty gcSz8 gcAl8 fr_a9 hst_a9 hfn_a9 hlocs_a9 (hns 10 (by decide)) hmfn_l10 gc_u64_layout (gc_u64_wf _) rfl)
                  iintro %id10 %ba10 %fr_s10 %st_s10 %⟨_, _, _, hfn_s10, hlocs_s10, hst_s10⟩ Htok10 Hun10 #Hinfo10
                  iapply (gc_step_sl 11 gcU64Ty gcSz8 gcAl8 fr_s10 hst_s10 hfn_s10 hlocs_s10 (hns 11 (by decide)) hmfn_l11 gc_u64_layout (gc_u64_wf _) rfl)
                  iintro %id11 %ba11 %fr_s11 %st_s11 %⟨_, _, _, hfn_s11, hlocs_s11, hst_s11⟩ Htok11 Hun11 #Hinfo11
                  ihave #Hlp11_s11 := gcLoops_mkLp hfn_s11 hlocs_s11 11 id11 ba11 gcU64Ty gcSz8 gcAl8 hmfn_l11 (by simp) $$ Hinfo11
                  ihave #Hlp2_s11 := gcLoops_mkLp hfn_s11 hlocs_s11 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
                  iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hlen_lt)
                    fr_s11 (by rw [hst_s11, Thread.curFrame_append_singleton]) id11 id2 ba11 ba2) $$ Hlp11_s11 Hlp2_s11 Hun11 Hp2
                  iintro Hp11 Hp2 %st_a11 %hsr_a11
                  rcases gcLoops_frame_step hsr_a11 hst_s11 hfn_s11 hlocs_s11 with ⟨fr_a11, hst_a11, hfn_a11, hlocs_a11, hcur_a11⟩
                  ihave #Hlp12_a11 := gcLoops_mkLp hfn_a11 hlocs_a11 12 id12 ba12 gcU64Ty gcSz8 gcAl8 hmfn_l12 (by simp [live_loop]) $$ Hinfo12
                  ihave #Hlp1_a11 := gcLoops_mkLp hfn_a11 hlocs_a11 1 id1 p1.addr gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_l1 (by simp [live_loop]) $$ Hinfo1
                  iapply (gcLoops_step_copy_slice_metadata rfl rfl ⟨_, _, rfl⟩ fr_a11 hcur_a11 id12 id1 ba12 p1.addr
                    dq thinPtr mvals (hmvals_len ▸ hcnt_rep)) $$ Hlp12_a11 Hlp1_a11 Hun12 [Hp1] [Hsl] [Hinb]
                  · dsimp only [widePtr]; rw [hmvals_len]; iexact Hp1
                  · dsimp only [pl, widePtr]; rw [hmvals_len]; iexact Hsl
                  · dsimp only [pl, widePtr]; rw [hmvals_len]; iexact Hinb
                  rw [hmvals_len]; iintro Hp12 Hp1 Hsl %st_a12 %hsr_a12
                  rcases gcLoops_frame_step hsr_a12 hst_a11 hfn_a11 hlocs_a11 with ⟨fr_a12, hst_a12, hfn_a12, hlocs_a12, hcur_a12⟩
                  ihave #Hlp13_a12 := gcLoops_mkLp hfn_a12 hlocs_a12 13 id13 ba13 .Bool gcSz1 gcAl1 hmfn_l13 (by simp [live_loop]) $$ Hinfo13
                  ihave #Hlp11_a12 := gcLoops_mkLp hfn_a12 hlocs_a12 11 id11 ba11 gcU64Ty gcSz8 gcAl8 hmfn_l11 (by simp) $$ Hinfo11
                  ihave #Hlp12_a12 := gcLoops_mkLp hfn_a12 hlocs_a12 12 id12 ba12 gcU64Ty gcSz8 gcAl8 hmfn_l12 (by simp [live_loop]) $$ Hinfo12
                  iapply (gcLoops_step_lt_locals rfl rfl (Or.inr rfl) (Or.inr rfl) i vals.length fr_a12 hcur_a12 id13 id11 id12 ba13 ba11 ba12) $$ Hlp13_a12 Hlp11_a12 Hlp12_a12 Hun13 Hp11 Hp12
                  rw [hdec_t]; iintro Hp13 Hp11 Hp12 %st_a13 %hsr_a13
                  ihave Hun12 := live_place_pts_to_uninit pc0.env (stackPlace id12 ba12) (.own 1) _ gcU64Ty $$ Hp12
                  rcases gcLoops_frame_step hsr_a13 hst_a12 hfn_a12 hlocs_a12 with ⟨fr_a13, hst_a13, hfn_a13, hlocs_a13, hcur_a13⟩
                  ihave #Hlp13_a13 := gcLoops_mkLp hfn_a13 hlocs_a13 13 id13 ba13 .Bool gcSz1 gcAl1 hmfn_l13 (by simp [live_loop]) $$ Hinfo13
                  iapply (gcLoops_step_assert_bool_true rfl rfl rfl rfl fr_a13 hcur_a13 id13 ba13) $$ Hlp13_a13 Hp13
                  iintro Hun13 %st_idx %hsr_idx; rcases gcLoops_frame_step hsr_idx hst_a13 hfn_a13 hlocs_a13 with ⟨fr_idx, hst_idx, hfn_idx, hlocs_idx, hcur_idx⟩
                  ihave #Hlp10_idx := gcLoops_mkLp hfn_idx hlocs_idx 10 id10 ba10 gcU64Ty gcSz8 gcAl8 hmfn_l10 (by simp) $$ Hinfo10
                  ihave #Hlp1_idx := gcLoops_mkLp hfn_idx hlocs_idx 1 id1 p1.addr gcRefShrSliceU64Ty gcSz16 gcAl8 hmfn_l1 (by simp [live_loop]) $$ Hinfo1
                  ihave #Hlp11_idx := gcLoops_mkLp hfn_idx hlocs_idx 11 id11 ba11 gcU64Ty gcSz8 gcAl8 hmfn_l11 (by simp) $$ Hinfo11
                  iapply (gcLoops_step_copy_deref_slice_index hbundle0 rfl rfl rfl vals i hi_lt hvsz fr_idx hcur_idx id10 id1 id11 ba10 p1.addr ba11 dq thinPtr hba_tp hal_tp hinb_tp) $$
                    Hlp10_idx Hlp1_idx Hlp11_idx Hun10 Hp1 Hp11 Hsl Hinb
                  iintro Hp10 Hp1 Hp11 Hsl %st_add1 %hsr_add1; rcases gcLoops_frame_step hsr_add1 hst_idx hfn_idx hlocs_idx with ⟨fr_add1, hst_add1, hfn_add1, hlocs_add1, _⟩
                  ihave #Hlp3_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
                  ihave #Hlp14_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 14 id14 ba14 gcTupleU64BoolTy gcSz16 gcAl8 hmfn_l14 (by simp [live_loop]) $$ Hinfo14
                  ihave #Hlp9_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 9 id9 ba9 gcU64Ty gcSz8 gcAl8 hmfn_l9 (by simp) $$ Hinfo9
                  ihave #Hlp10_add1 := gcLoops_mkLp hfn_add1 hlocs_add1 10 id10 ba10 gcU64Ty gcSz8 gcAl8 hmfn_l10 (by simp) $$ Hinfo10
                  let acc_u64 : UInt64 := UInt64.ofNat ((vals.take i).map UInt64.toNat).sum
                  have hacc_toNat : acc_u64.toNat = ((vals.take i).map UInt64.toNat).sum := Nat.mod_eq_of_lt hacc_lt
                  have hsum_step := gcLoops_take_succ_sum vals i hi_lt
                  have hadd1_lt : acc_u64.toNat + (vals[i]'hi_lt).toNat < 2 ^ 64 := by rw [hacc_toNat, ← hsum_step]; exact Nat.lt_of_le_of_lt (gcLoops_take_sum_le vals (i + 1)) hnoov
                  irevert Hp9; rw [← hacc_toNat]; iintro Hp9
                  iapply (gcLoops_step_checked_add false (st := st_add1) rfl rfl hfn_dom0 ⟨8, rfl⟩ (by gc_cbv)
                    (fun callee fnName calleeMfn hfp hci hfn => gcLoops_calleeInst_addOv pc0 hprog0 TermPost (by gc_cbv) (hbundle0 ▸ hfp) (hbundle0 ▸ hprog0 ▸ hci) (hprog0 ▸ hfn))
                    acc_u64 (vals[i]'hi_lt) hadd1_lt (Or.inl rfl) (by gc_cbv) (by gc_cbv) (by gc_cbv) rfl rfl rfl
                    fr_add1 hst_add1 hmfn_l14 id3 id14 id9 id10 ba3 ba14 ba9 ba10 (hlocs_add1.get (by simp [live_loop])) hba14 hal14 hinb14 _) $$
                    Hlp3_add1 Hlp14_add1 Hlp9_add1 [Hlp10_add1] Hp3 Hun14 [Hinb14] Hp9 [Hp10]
                  · dsimp only [cond]; iexact Hlp10_add1
                  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb14
                  · dsimp only [cond]; iexact Hp10
                  rw [hacc_toNat, ← hsum_step]; iintro Hp3 Hun14 Hp9 Hp10 %st_sd10 %hsr_sd10; irevert Hp10; dsimp only [cond]; iintro Hp10
                  rcases gcLoops_frame_step hsr_sd10 hst_add1 hfn_add1 hlocs_add1 with ⟨fr_sd10, hst_sd10, hfn_sd10, hlocs_sd10, _⟩
                  iapply (gcLoops_sd_live 10 gcU64Ty gcSz8 gcAl8 fr_sd10 hst_sd10 hfn_sd10 hlocs_sd10 (hns 10 (by decide)) hmfn_l10 gc_u64_layout (gc_u64_wf _) id10 ba10 _ (by simp)) $$ Htok10 Hp10
                  iintro %fr_sd9 %st_sd9 %⟨hfn_sd9, hlocs_sd9, hst_sd9⟩
                  change MainLocals fr_sd9.locals ((⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 9⟩, ⟨ba9, some (id9, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_sd9
                  iapply (gcLoops_sd_live 9 gcU64Ty gcSz8 gcAl8 fr_sd9 hst_sd9 hfn_sd9 hlocs_sd9 (hns 9 (by decide)) hmfn_l9 gc_u64_layout (gc_u64_wf _) id9 ba9 _ (by simp)) $$ Htok9 Hp9
                  iintro %fr_sd11 %st_sd11 %⟨hfn_sd11, hlocs_sd11, hst_sd11⟩
                  change MainLocals fr_sd11.locals ((⟨mkName 11⟩, ⟨ba11, some (id11, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_sd11
                  iapply (gcLoops_sd_live 11 gcU64Ty gcSz8 gcAl8 fr_sd11 hst_sd11 hfn_sd11 hlocs_sd11 (hns 11 (by decide)) hmfn_l11 gc_u64_layout (gc_u64_wf _) id11 ba11 _ (by simp)) $$ Htok11 Hp11
                  iintro %fr_sl15 %st_sl15 %⟨hfn_sl15, hlocs_sl15, hst_sl15⟩; change MainLocals fr_sl15.locals ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_sl15
                  iapply (gc_step_sl 15 gcU64Ty gcSz8 gcAl8 fr_sl15 hst_sl15 hfn_sl15 hlocs_sl15 (hns 15 (by decide)) hmfn_l15 gc_u64_layout (gc_u64_wf _) rfl)
                  iintro %id15 %ba15 %fr_s15 %st_s15 %⟨_, _, _, hfn_s15, hlocs_s15, hst_s15⟩ Htok15 Hun15 #Hinfo15
                  ihave #Hlp15_s15 := gcLoops_mkLp hfn_s15 hlocs_s15 15 id15 ba15 gcU64Ty gcSz8 gcAl8 hmfn_l15 (by simp) $$ Hinfo15
                  ihave #Hlp2_s15 := gcLoops_mkLp hfn_s15 hlocs_s15 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
                  iapply (gcLoops_step_copy_u64 rfl rfl (Or.inr rfl) i (Nat.lt_of_le_of_lt hi_le hlen_lt) fr_s15 (by rw [hst_s15, Thread.curFrame_append_singleton]) id15 id2 ba15 ba2) $$ Hlp15_s15 Hlp2_s15 Hun15 Hp2
                  iintro Hp15 Hp2 %st_add2 %hsr_add2; rcases gcLoops_frame_step hsr_add2 hst_s15 hfn_s15 hlocs_s15 with ⟨fr_add2, hst_add2, hfn_add2, hlocs_add2, _⟩
                  ihave #Hlp2_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 2 id2 ba2 gcU64Ty gcSz8 gcAl8 hmfn_l2 (by simp [live_loop]) $$ Hinfo2
                  ihave #Hlp16_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 16 id16 ba16 gcTupleU64BoolTy gcSz16 gcAl8 hmfn_l16 (by simp [live_loop]) $$ Hinfo16
                  ihave #Hlp15_add2 := gcLoops_mkLp hfn_add2 hlocs_add2 15 id15 ba15 gcU64Ty gcSz8 gcAl8 hmfn_l15 (by simp) $$ Hinfo15
                  let i_u64 : UInt64 := UInt64.ofNat i
                  have hi_toNat : i_u64.toNat = i := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi_le hlen_lt)
                  have h1_toNat : (1 : UInt64).toNat = 1 := rfl
                  have hadd2_lt : i_u64.toNat + (1 : UInt64).toNat < 2 ^ 64 := by rw [hi_toNat, h1_toNat]; exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi_lt) hlen_lt
                  irevert Hp15; rw [← hi_toNat]; iintro Hp15
                  iapply (gcLoops_step_checked_add true (st := st_add2) rfl rfl hfn_dom0 ⟨8, rfl⟩ (by gc_cbv)
                    (fun callee fnName calleeMfn hfp hci hfn => gcLoops_calleeInst_addOv pc0 hprog0 TermPost (by gc_cbv) (hbundle0 ▸ hfp) (hbundle0 ▸ hprog0 ▸ hci) (hprog0 ▸ hfn))
                    (src2 := 0) i_u64 1 hadd2_lt (Or.inr rfl) (by gc_cbv) (by gc_cbv) (by gc_cbv) ⟨.Unsigned .Usize, 1, rfl, rfl, rfl⟩ rfl rfl
                    fr_add2 hst_add2 hmfn_l16 id2 id16 id15 id15 ba2 ba16 ba15 ba15 (hlocs_add2.get (by simp [live_loop])) hba16 hal16 hinb16 _) $$
                    Hlp2_add2 Hlp16_add2 Hlp15_add2 [] Hp2 Hun16 [Hinb16] Hp15 []
                  · dsimp only [cond]; itrivial
                  · dsimp only [stackPlace, ThinPointer.widen]; iexact Hinb16
                  · dsimp only [cond]; itrivial
                  rw [hi_toNat, h1_toNat]; iintro Hp2 Hun16 Hp15 _ %st_sd15 %hsr_sd15
                  rcases gcLoops_frame_step hsr_sd15 hst_add2 hfn_add2 hlocs_add2 with ⟨fr_sd15, hst_sd15, hfn_sd15, hlocs_sd15, _⟩
                  iapply (gcLoops_sd_live 15 gcU64Ty gcSz8 gcAl8 fr_sd15 hst_sd15 hfn_sd15 hlocs_sd15 (hns 15 (by decide)) hmfn_l15 gc_u64_layout (gc_u64_wf _) id15 ba15 _ (by simp)) $$ Htok15 Hp15
                  iintro %fr_sd6 %st_sd6 %⟨hfn_sd6, hlocs_sd6, hst_sd6⟩; change MainLocals fr_sd6.locals ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_sd6
                  iapply (gcLoops_sd_live 6 .Bool gcSz1 gcAl1 fr_sd6 hst_sd6 hfn_sd6 hlocs_sd6 (hns 6 (by decide)) hmfn_l6 gc_bool_layout (gc_bool_wf _) id6 ba6 _ (by simp)) $$ Htok6 Hp6
                  iintro %fr_sw %st_sw %⟨hfn_sw, hlocs_sw, hst_sw⟩; change MainLocals fr_sw.locals live_loop at hlocs_sw
                  iapply last_nil; dsimp only [LAstPost.switchBranch, Q_sw, LoopSlots]
                  iexists fr_sw; isplitr; { ipureintro; exact ⟨hi_lt, hst_sw, hfn_sw, hlocs_sw⟩ }; iframe Hp2 Hp3 Hp4 Hp1 Hsl Hun12 Hun13 Hun14 Hun16
                · iintro %th_sw %st_cont %hsr_sw Hq_sw; icases Hq_sw with ⟨%fr_sw, %⟨hi_lt', hth_sw, hfn_sw, hlocs_sw⟩, Hslots⟩
                  rcases gcLoops_frame_step hsr_sw hth_sw hfn_sw hlocs_sw with ⟨fr_c, hst_c, hfn_c, hlocs_c, _⟩
                  iapply last_continue_loop_later'; inext; iintro %th_end %hsr_end
                  iapply Hback $$ %th_end [Hslots]; iintro %th_next %⟨hsr_next, _⟩
                  rcases gcLoops_frame_step (hsr_end.trans hsr_next) hst_c hfn_c hlocs_c with ⟨fr_next, hth_next, hfn_next, hlocs_next, _⟩
                  iexists (i + 1), fr_next; isplitr; { ipureintro; exact ⟨Nat.succ_le_of_lt hi_lt', hth_next, hfn_next, hlocs_next⟩ }; iexact Hslots
              · have hdec_f : decide (i < vals.length) = false := decide_eq_false hi_lt
                have hi_eq : i = vals.length := Nat.le_antisymm hi_le (Nat.not_lt.mp hi_lt)
                subst i; rw [hdec_f]; iexists false, { statements := [.Break 0] }
                isplitr; { ipureintro; exact ⟨rfl, rfl, rfl⟩ }; isplitr [Hback]
                · iintro %st_br %hsr_br; rcases gcLoops_frame_step hsr_br hst_b6 hfn_b6 hlocs_b6 with ⟨fr_br, hst_br, hfn_br, hlocs_br, _⟩
                  iapply last_break_switchBranch'; iintro %th_brk %hsr_brk
                  rcases gcLoops_frame_step hsr_brk hst_br hfn_br hlocs_br with ⟨fr_brk, hth_brk, hfn_brk, hlocs_brk, _⟩
                  ihave Hun6 := live_place_pts_to_uninit pc0.env (stackPlace id6 ba6) (.own 1) (.Bool false) .Bool $$ Hp6
                  irevert Hp3; rw [List.take_length]; iintro Hp3; iexists id6, ba6, id7, ba7, id8, ba8, fr_brk
                  isplitr; { ipureintro; exact ⟨hth_brk, hfn_brk, hlocs_brk⟩ }
                  dsimp only [LoopSlots]; iframe Htok6 Hun6 Htok7 Hun7 Htok8 Hun8 Hp2 Hp3 Hp4 Hp1 Hsl Hun12 Hun13 Hun14 Hun16
                · iintro %_ %_ %_ Hq_sw; icases Hq_sw with ⟨%_, %⟨hlt_abs, _⟩, _⟩; exact absurd hlt_abs (Nat.lt_irrefl _)
            · iintro %th_brk %st_after %hsr_after Hq_after
              icases Hq_after with ⟨%id6, %ba6, %id7, %ba7, %id8, %ba8, %fr_brk, %⟨hth_brk, hfn_brk, hlocs_brk⟩, Htok6, Hun6, Htok7, Hun7, Htok8, Hun8,
                Hp2, Hp3, Hp4, Hp1, Hsl, Hun12, Hun13, Hun14, Hun16⟩
              rcases gcLoops_frame_step hsr_after hth_brk hfn_brk hlocs_brk with ⟨fr_p15, hst_p15, hfn_p15, hlocs_p15, _⟩
              iapply (gcLoops_sd_uninit 8 gcU64Ty gcSz8 gcAl8 fr_p15 hst_p15 hfn_p15 hlocs_p15 (hns 8 (by decide)) hmfn_l8 gc_u64_layout (gc_u64_wf _) id8 ba8 (by simp)) $$ Htok8 Hun8
              iintro %fr_p16 %st_p16 %⟨hfn_p16, hlocs_p16, hst_p16⟩; change MainLocals fr_p16.locals ((⟨mkName 7⟩, ⟨ba7, some (id7, ())⟩) :: (⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_p16
              iapply (gcLoops_sd_uninit 7 gcU64Ty gcSz8 gcAl8 fr_p16 hst_p16 hfn_p16 hlocs_p16 (hns 7 (by decide)) hmfn_l7 gc_u64_layout (gc_u64_wf _) id7 ba7 (by simp)) $$ Htok7 Hun7
              iintro %fr_p17 %st_p17 %⟨hfn_p17, hlocs_p17, hst_p17⟩; change MainLocals fr_p17.locals ((⟨mkName 6⟩, ⟨ba6, some (id6, ())⟩) :: live_loop) at hlocs_p17
              iapply (gcLoops_sd_uninit 6 .Bool gcSz1 gcAl1 fr_p17 hst_p17 hfn_p17 hlocs_p17 (hns 6 (by decide)) hmfn_l6 gc_bool_layout (gc_bool_wf _) id6 ba6 (by simp)) $$ Htok6 Hun6
              iintro %fr_p18 %st_p18 %⟨hfn_p18, hlocs_p18, hst_p18⟩; change MainLocals fr_p18.locals live_loop at hlocs_p18
              ihave #Hlp0_p18 := gcLoops_mkLp hfn_p18 hlocs_p18 0 id0 ret_ptr.addr gcU64Ty gcSz8 gcAl8 hmfn_l0 (by simp [live_loop]) $$ Hinfo0
              ihave #Hlp3_p18 := gcLoops_mkLp hfn_p18 hlocs_p18 3 id3 ba3 gcU64Ty gcSz8 gcAl8 hmfn_l3 (by simp [live_loop]) $$ Hinfo3
              iapply (gcLoops_step_copy_u64 rfl rfl (Or.inl rfl) ((vals.map UInt64.toNat).sum) hnoov
                fr_p18 (by rw [hst_p18, Thread.curFrame_append_singleton]) id0 id3 ret_ptr.addr ba3) $$ Hlp0_p18 Hlp3_p18 Hun0 Hp3
              iintro Hp0 Hp3 %st_p19 %hsr_p19
              rcases gcLoops_frame_step hsr_p19 hst_p18 hfn_p18 hlocs_p18 with ⟨fr_p19, hst_p19, hfn_p19, hlocs_p19, _⟩
              iapply (gcLoops_sd_live 4 gcU64Ty gcSz8 gcAl8 fr_p19 hst_p19 hfn_p19 hlocs_p19 (hns 4 (by decide)) hmfn_l4 gc_u64_layout (gc_u64_wf _) id4 ba4 _ (by simp [live_loop])) $$ Htok4 Hp4
              iintro %fr_p20 %st_p20 %⟨hfn_p20, hlocs_p20, hst_p20⟩; simp [live_loop, gcRemoveLocal, gcLocalEq_mkName] at hlocs_p20
              iapply (gcLoops_sd_live 3 gcU64Ty gcSz8 gcAl8 fr_p20 hst_p20 hfn_p20 hlocs_p20 (hns 3 (by decide)) hmfn_l3 gc_u64_layout (gc_u64_wf _) id3 ba3 _ (by simp)) $$ Htok3 Hp3
              iintro %fr_p21 %st_p21 %⟨hfn_p21, hlocs_p21, hst_p21⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs_p21
              iapply (gcLoops_sd_live 2 gcU64Ty gcSz8 gcAl8 fr_p21 hst_p21 hfn_p21 hlocs_p21 (hns 2 (by decide)) hmfn_l2 gc_u64_layout (gc_u64_wf _) id2 ba2 _ (by simp)) $$ Htok2 Hp2
              iintro %fr_ret %st_ret %⟨_, hlocs_ret, hst_ret⟩; simp [gcRemoveLocal, gcLocalEq_mkName] at hlocs_ret
              let ptr16 : ThinPointer (BasicProvenance Unit) := ⟨ba16, some (id16, ())⟩
              let ptr14 : ThinPointer (BasicProvenance Unit) := ⟨ba14, some (id14, ())⟩
              let ptr13 : ThinPointer (BasicProvenance Unit) := ⟨ba13, some (id13, ())⟩
              let ptr12 : ThinPointer (BasicProvenance Unit) := ⟨ba12, some (id12, ())⟩
              let ptr1 : ThinPointer (BasicProvenance Unit) := ⟨p1.addr, some (id1, ())⟩
              have hperm_ret : fr_ret.locals.entries.Perm ((ctx.mfn.ret, ret_ptr) ::
                  [(⟨mkName 16⟩, ptr16), (⟨mkName 14⟩, ptr14), (⟨mkName 13⟩, ptr13), (⟨mkName 12⟩, ptr12), (⟨mkName 1⟩, ptr1)]) := by
                rw [show ctx.mfn.ret = ⟨mkName 0⟩ from hmfn_ret, hret_eq]
                exact hlocs_ret.perm.trans (@List.perm_middle (LocalName × ThinPointer (BasicProvenance Unit))
                  (⟨mkName 0⟩, ⟨ret_ptr.addr, some (id0, ())⟩)
                  [(⟨mkName 16⟩, ptr16), (⟨mkName 14⟩, ptr14), (⟨mkName 13⟩, ptr13), (⟨mkName 12⟩, ptr12)] [(⟨mkName 1⟩, ptr1)])
              iapply (last_return_entry (ctx := ctx) (ci := ci) (Post := spec.Post ci.γt)
                fr_ret (by rw [hst_ret]; exact List.getLast?_concat) ret_ptr (.Int (Int.ofNat ((vals.map UInt64.toNat).sum))) id0 gcSz8 gcAl8
                [(⟨mkName 16⟩, ptr16), (⟨mkName 14⟩, ptr14), (⟨mkName 13⟩, ptr13), (⟨mkName 12⟩, ptr12), (⟨mkName 1⟩, ptr1)]
                hperm_ret hprov0 (hret_ty_eq ▸ gc_u64_layout) (hret_ty_eq ▸ gc_u64_wf _) (hret_ty_eq ▸ gc_u64_noSafePtrs))
              isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { rw [hret_ty_eq, hret_eq, gc_stackPlace_widen_eq]; iexact Hp0 }
              isplitl [Htok16 Hun16 Htok14 Hun14 Htok13 Hun13 Htok12 Hun12 Htok1 Hp1]
              · dsimp only [listSep]
                isplitl [Htok16 Hun16]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 16⟩ ptr16 id16 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l16 gc_tupleU64Bool_layout rfl); isplitl [Htok16]; { iexact Htok16 }; dsimp only [ptr16]; rw [gc_stackPlace_widen_eq]; iexact Hun16 }
                isplitl [Htok14 Hun14]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 14⟩ ptr14 id14 gcSz16 gcAl8 gcTupleU64BoolTy hmfn_l14 gc_tupleU64Bool_layout rfl); isplitl [Htok14]; { iexact Htok14 }; dsimp only [ptr14]; rw [gc_stackPlace_widen_eq]; iexact Hun14 }
                isplitl [Htok13 Hun13]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 13⟩ ptr13 id13 gcSz1 gcAl1 .Bool hmfn_l13 gc_bool_layout rfl); isplitl [Htok13]; { iexact Htok13 }; dsimp only [ptr13]; rw [gc_stackPlace_widen_eq]; iexact Hun13 }
                isplitl [Htok12 Hun12]; { iapply (ast_local_slot_res_of_uninit pc0.env ctx.mfn ⟨mkName 12⟩ ptr12 id12 gcSz8 gcAl8 gcU64Ty hmfn_l12 gc_u64_layout rfl); isplitl [Htok12]; { iexact Htok12 }; dsimp only [ptr12]; rw [gc_stackPlace_widen_eq]; iexact Hun12 }
                isplitl [Htok1 Hp1]; { iapply (ast_local_slot_res_of_pts pc0.env ctx.mfn ⟨mkName 1⟩ ptr1 id1 gcSz16 gcAl8 (.Ptr widePtr) gcRefShrSliceU64Ty hmfn_l1 gc_refShrSliceU64_layout rfl); isplitl [Htok1]; { iexact Htok1 }; dsimp only [ptr1]; rw [gc_stackPlace_widen_eq]; iexact Hp1 }
                itrivial
              isplitl [HtokRet]; { iexact HtokRet }
              dsimp only [spec, sliceSumSpec]; isplitr; { ipureintro; rfl }; iframe Hsl Hinb
          · dsimp only [P_arg, D, Rest12]; isplitr; { iexact Hlp5_c12 }; isplitr; { iexact Hinb }; isplitl [Hp5]; { iexact Hp5 }
            isplitl [Hsl]; { isplitl [Hsl]; { iexact Hsl }; iexact Hinb }
            iframe Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Htok3 Hp3 Htok4 Htok5 Htok12 Hun12 Htok13 Hun13 Htok14 Hun14 Htok16 Hun16 HtokRet
    · cases ((Bool.and_eq_true _ _).mp hcargs).2
  · itrivial

/-- Length-3 corollary of `sliceSum_lfn_spec` for `sliceSumMfn`. -/
theorem sliceSum3_lfn_spec
    (pc : ProgCtx X86_64) (hprog : pc.env.prog = containersMonoProg) (TermPost : TerminationInfo → IProp GF)
    (hfn_dom : ∀ fnName func, pc.env.prog.functions.get fnName = some func → ∃ fnPtr : MrThinPtr, FnPtrDomValid pc.env fnName fnPtr)
    (dq : DFrac) (thinPtr : MrThinPtr) (v0 v1 v2 : UInt64) (hnoov : v0.toNat + v1.toNat + v2.toNat < 2 ^ 64) :
    ⊢@{IProp GF} lfn_spec pc TermPost sliceSumMfn (sliceSum3Spec pc dq thinPtr v0 v1 v2 hnoov) := by
  have hsum3 : (([v0, v1, v2] : List UInt64).map UInt64.toNat).sum = v0.toNat + v1.toNat + v2.toNat := by simp [Nat.add_assoc]
  have hnoov3 : (([v0, v1, v2] : List UInt64).map UInt64.toNat).sum < 2 ^ 64 := hsum3 ▸ hnoov
  have hvsz3 : 8 * ([v0, v1, v2] : List UInt64).length < 2 ^ 63 := show 8 * 3 < 2 ^ 63 by decide
  have hspec_eq : sliceSumSpec (GF := GF) pc dq thinPtr [v0, v1, v2] hvsz3 hnoov3 = sliceSum3Spec pc dq thinPtr v0 v1 v2 hnoov := by
    unfold sliceSumSpec sliceSum3Spec; rw [hsum3]; rfl
  rw [← hspec_eq]; exact sliceSum_lfn_spec pc hprog TermPost hfn_dom dq thinPtr [v0, v1, v2] hvsz3 hnoov3
end UnsizedSliceSum
end LLBC.Showcases.GenericsAndContainers
