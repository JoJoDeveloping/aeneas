/-
  Wave-6A Shared AoC Standard Library Specifications: Layer-2 `VecDeque<T, Global> ↔ List H_T.HiTy`
  Resourceful Ring-Buffer Refinement (`Aeneas.Stdlib.VecDequeHiRel`, `M85b`, Part 1).

  Models `alloc::collections::vec_deque::VecDeque<T, Global>` (`TD[9]` in `Aoc2024Day18`,
  `TD[7]` in `Aoc2018Day09`, `Struct { head: WrappedIndex(usize), len: usize, buf: RawVec<T, A> }`)
  logically as `xs : List H_T.HiTy` over untouched Layer-3 `SemCtx.empty`:
  - **Section 1**: Ring-index arithmetic (`ringIdx`, `ringDec`, `ringInc`, bijectivity & wrap-around
      two-segment decomposition), `uninitRingSlots` (`Timeless` + `Fractional` + front/back slot
      pop/push + contiguous wrap-around `liveSlicePtsUninit` & `live_place_pts_uninit` equivalences),
      and `extractVecDequeFields?` supporting Charon `0.1.341` `VecDeque` values and flat 4-tuples.
  - **Section 2**: `VecDequeHeaderPure`, `vecDequeOwnRel` (logical element `i < len` at physical ring
      slot `elemPlace ptr elemSz ((head + i) % cap)`, remaining `cap - len` slots uninitialized),
      `ShrWit`-indexed `vecDequeShrRel`, and zero-ghost-map `Fractional` proof.
  - **Section 3**: `VecDequeSemBridge`, canonical 32-byte `vecDequeSemTyInterp_x86_64`, and
      `vecDequeHiTyRelWithSem` / `vecDequeHiTyRel` (`shareSteps = 0`, `unshareSteps = 0`, `isSized = true`).
  - **Section 4**: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, `PlaceInboundsFor`,
      `isVecDequeTypeDecl`, `evalHiCarrier_vecDeque_adt`, `VecDequeBridgeRel`, and `SymEraseCompat`
      (enabling `core::mem::swap::<VecDeque<usize, Global>>`, `&VecDeque`, and `&mut VecDeque`).
  - **Section 5**: Resourceful separation-logic ring-buffer heap transition theorems (`new`,
      `with_capacity`, `is_empty`, in-place `push_back`, in-place `push_front`, `pop_front`,
      `pop_back`, and full-buffer deallocation reassembly for growth & `DropGlue`).
-/
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.SliceAndIterOpsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: Ring-Index Arithmetic, `uninitRingSlots` Wrap-Around Algebra, & `extractVecDequeFields?` -/

section RingIndexAlgebra

/-- Physical ring-buffer index `(head + i) % cap` for logical element/offset `i`. -/
def ringIdx (cap head i : Nat) : Nat :=
  (head + i) % cap

/-- Decremented ring `head` `(head + cap - 1) % cap` used by `VecDeque::push_front`. -/
def ringDec (cap head : Nat) : Nat :=
  (head + cap - 1) % cap

/-- Incremented ring `head` `(head + 1) % cap` used by `VecDeque::pop_front`. -/
def ringInc (cap head : Nat) : Nat :=
  (head + 1) % cap

theorem ringIdx_lt {cap : Nat} (hcap : 0 < cap) (head i : Nat) :
    ringIdx cap head i < cap :=
  Nat.mod_lt _ hcap

theorem ringDec_lt {cap : Nat} (hcap : 0 < cap) (head : Nat) :
    ringDec cap head < cap :=
  Nat.mod_lt _ hcap

theorem ringInc_lt {cap : Nat} (hcap : 0 < cap) (head : Nat) :
    ringInc cap head < cap :=
  Nat.mod_lt _ hcap

@[simp] theorem ringIdx_zero_offset {cap head : Nat} (hhead : head < cap) :
    ringIdx cap head 0 = head := by
  simp [ringIdx, Nat.mod_eq_of_lt hhead]

@[simp] theorem ringIdx_zero_head {cap i : Nat} (hi : i < cap) :
    ringIdx cap 0 i = i := by
  simp [ringIdx, Nat.mod_eq_of_lt hi]

theorem ringIdx_noWrap {cap head i : Nat} (hlt : head + i < cap) :
    ringIdx cap head i = head + i :=
  Nat.mod_eq_of_lt hlt

theorem ringIdx_wrap {cap head i : Nat} (hhead : head < cap) (hi : i < cap)
    (hge : cap ≤ head + i) :
    ringIdx cap head i = head + i - cap := by
  have hlt : head + i - cap < cap := by omega
  have heq : head + i = (head + i - cap) + cap := by omega
  conv => lhs; unfold ringIdx; rw [heq]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem ringIdx_inj_of_lt {cap head : Nat} (hhead : head < cap)
    {i j : Nat} (hi : i < cap) (hj : j < cap)
    (heq : ringIdx cap head i = ringIdx cap head j) : i = j := by
  by_cases hwi : head + i < cap <;> by_cases hwj : head + j < cap
  · rw [ringIdx_noWrap hwi, ringIdx_noWrap hwj] at heq; omega
  · rw [ringIdx_noWrap hwi, ringIdx_wrap hhead hj (by omega)] at heq; omega
  · rw [ringIdx_wrap hhead hi (by omega), ringIdx_noWrap hwj] at heq; omega
  · rw [ringIdx_wrap hhead hi (by omega), ringIdx_wrap hhead hj (by omega)] at heq; omega

theorem ringDec_eq_ite {cap head : Nat} (_hcap : 0 < cap) (hhead : head < cap) :
    ringDec cap head = if head = 0 then cap - 1 else head - 1 := by
  unfold ringDec
  split
  · rename_i h0; subst h0; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rename_i hne
    have heq : head + cap - 1 = (head - 1) + cap := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ringInc_eq_ite {cap head : Nat} (hhead : head < cap) :
    ringInc cap head = if head + 1 = cap then 0 else head + 1 := by
  unfold ringInc
  split
  · rename_i heq; rw [heq, Nat.mod_self]
  · rename_i hne; exact Nat.mod_eq_of_lt (by omega)

theorem ringIdx_last_eq_ringDec {cap head : Nat} (hcap : 0 < cap) :
    ringIdx cap head (cap - 1) = ringDec cap head := by
  unfold ringIdx ringDec
  have heq : head + (cap - 1) = head + cap - 1 := by omega
  rw [heq]

theorem ringIdx_ringDec_zero {cap head : Nat} (hcap : 0 < cap) :
    ringIdx cap (ringDec cap head) 0 = ringDec cap head := by
  unfold ringIdx; simp only [Nat.add_zero]
  exact Nat.mod_eq_of_lt (ringDec_lt hcap head)

theorem ringIdx_ringDec_succ {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) (i : Nat) :
    ringIdx cap (ringDec cap head) (i + 1) = ringIdx cap head i := by
  rw [ringDec_eq_ite hcap hhead]
  split
  · rename_i h0; subst h0
    unfold ringIdx
    have heq : cap - 1 + (i + 1) = i + cap := by omega
    rw [heq, Nat.add_mod_right, Nat.zero_add]
  · rename_i hne
    unfold ringIdx
    have heq : head - 1 + (i + 1) = head + i := by omega
    rw [heq]

theorem ringIdx_ringInc_offset {cap head : Nat} (i : Nat) :
    ringIdx cap (ringInc cap head) i = ringIdx cap head (i + 1) := by
  unfold ringIdx ringInc
  have h1 : ((head + 1) % cap + i) % cap = (head + 1 + i) % cap := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, show head + 1 + i = head + (i + 1) by omega]

theorem ringIdx_ringInc_last {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) :
    ringIdx cap (ringInc cap head) (cap - 1) = head := by
  rw [ringIdx_ringInc_offset, show cap - 1 + 1 = cap by omega]
  unfold ringIdx
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hhead]

theorem map_ringIdx_ringDec_range' {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) :
    ∀ (start n : Nat),
      (List.range' (start + 1) n).map (ringIdx cap (ringDec cap head)) =
        (List.range' start n).map (ringIdx cap head)
  | _, 0 => rfl
  | start, n + 1 => by
    simp only [List.range'_succ, List.map_cons]
    rw [ringIdx_ringDec_succ hcap hhead start, map_ringIdx_ringDec_range' hcap hhead (start + 1) n]

theorem map_ringIdx_ringInc_range' (cap head : Nat) :
    ∀ (start n : Nat),
      (List.range' start n).map (ringIdx cap (ringInc cap head)) =
        (List.range' (start + 1) n).map (ringIdx cap head)
  | _, 0 => rfl
  | start, n + 1 => by
    simp only [List.range'_succ, List.map_cons]
    rw [ringIdx_ringInc_offset start, map_ringIdx_ringInc_range' cap head (start + 1) n]

/-- Two-segment wrap-around decomposition of a full capacity cycle:
    mapping `ringIdx cap head` across `0 .. cap - 1` produces `[head .. cap - 1] ++ [0 .. head - 1]`. -/
theorem map_ringIdx_range'_noWrap {cap head : Nat} :
    ∀ (s n : Nat), head + s + n ≤ cap →
      (List.range' s n).map (ringIdx cap head) = List.range' (head + s) n
  | _, 0, _ => rfl
  | s, n + 1, hle => by
    simp only [List.range'_succ, List.map_cons]
    rw [ringIdx_noWrap (by omega), map_ringIdx_range'_noWrap (s + 1) n (by omega),
      show head + (s + 1) = head + s + 1 by omega]

theorem map_ringIdx_range'_wrap {cap head : Nat} (hhead : head < cap) :
    ∀ (s n : Nat), cap ≤ head + s → s + n ≤ cap →
      (List.range' s n).map (ringIdx cap head) = List.range' (head + s - cap) n
  | _, 0, _, _ => rfl
  | s, n + 1, hge, hle => by
    simp only [List.range'_succ, List.map_cons]
    rw [ringIdx_wrap hhead (by omega) hge,
      map_ringIdx_range'_wrap hhead (s + 1) n (by omega) (by omega),
      show head + (s + 1) - cap = (head + s - cap) + 1 by omega]

private theorem list_range_eq_range' (n : Nat) : List.range n = List.range' 0 n := by
  rw [List.range_eq_range']

private theorem list_range'_append_split (s n1 n2 : Nat) :
    List.range' s (n1 + n2) = List.range' s n1 ++ List.range' (s + n1) n2 := by
  have h := (List.range'_append (s := s) (m := n1) (n := n2) (step := 1)).symm
  simp only [Nat.one_mul] at h
  exact h

theorem map_ringIdx_full_split {cap head : Nat} (hhead : head < cap) :
    (List.range cap).map (ringIdx cap head) =
      List.range' head (cap - head) ++ List.range' 0 head := by
  have hsplit : List.range cap = List.range' 0 (cap - head) ++ List.range' (cap - head) head := by
    rw [list_range_eq_range']
    have hc : cap = (cap - head) + head := by omega
    conv => lhs; rw [hc]
    simpa using list_range'_append_split 0 (cap - head) head
  rw [hsplit, List.map_append,
    map_ringIdx_range'_noWrap 0 (cap - head) (by omega),
    map_ringIdx_range'_wrap hhead (cap - head) head (by omega) (by omega)]
  simp [show head + (cap - head) - cap = 0 by omega]

end RingIndexAlgebra

section UninitRingSlotsAlgebra

variable {T : Type} {GF : BundledGFunctors} [BasicMemGS T GF]

/-- Ownership of `n` uninitialized ring-buffer element slots starting at logical ring offset `start`,
    each of byte length `elemSz` at physical offset `ringIdx cap head (start + k) * elemSz`. -/
def uninitRingSlots (T : Type) {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (dq : DFrac) (elemSz cap head start n : Nat) : IProp GF :=
  [∗list] j ∈ (List.range' start n).map (ringIdx cap head),
    liveSlicePtsUninit T id ⟨j * elemSz⟩ dq elemSz

private theorem bigSepL_timeless {α : Type _} (f : Nat → α → IProp GF)
    (htim : ∀ i x, Timeless (PROP := IProp GF) (f i x)) :
    ∀ xs : List α, Timeless (PROP := IProp GF) ([∗list] i ↦ x ∈ xs, f i x)
  | [] => by rw [BigSepL.bigSepL_nil.to_eq]; infer_instance
  | x :: xs => by
    rw [BigSepL.bigSepL_cons.to_eq]
    haveI := htim 0 x
    haveI := bigSepL_timeless (fun i y => f (i + 1) y) (fun i y => htim (i + 1) y) xs
    infer_instance

private theorem bigSepL_persistent {α : Type _} (f : Nat → α → IProp GF)
    (hper : ∀ i x, Persistent (PROP := IProp GF) (f i x)) :
    ∀ xs : List α, Persistent (PROP := IProp GF) ([∗list] i ↦ x ∈ xs, f i x)
  | [] => by rw [BigSepL.bigSepL_nil.to_eq]; infer_instance
  | x :: xs => by
    rw [BigSepL.bigSepL_cons.to_eq]
    haveI := hper 0 x
    haveI := bigSepL_persistent (fun i y => f (i + 1) y) (fun i y => hper (i + 1) y) xs
    infer_instance

instance instTimelessUninitRingSlots (id : AllocId) (dq : DFrac) (elemSz cap head start n : Nat) :
    Timeless (PROP := IProp GF) (uninitRingSlots T id dq elemSz cap head start n) := by
  unfold uninitRingSlots
  exact bigSepL_timeless _ (fun _ _ => inferInstance) _

instance instPersistentUninitRingSlots (id : AllocId) (elemSz cap head start n : Nat) :
    Persistent (PROP := IProp GF) (uninitRingSlots T id .discard elemSz cap head start n) := by
  unfold uninitRingSlots
  exact bigSepL_persistent _ (fun _ _ => inferInstance) _

theorem uninitRingSlots_zero (id : AllocId) (dq : DFrac) (elemSz cap head start : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap head start 0 ⊣⊢@{IProp GF} emp := by
  unfold uninitRingSlots; exact BigSepL.bigSepL_nil (PROP := IProp GF)

theorem uninitRingSlots_split_at (id : AllocId) (dq : DFrac) (elemSz cap head start n1 n2 : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap head start (n1 + n2) ⊣⊢@{IProp GF}
      uninitRingSlots T id dq elemSz cap head start n1 ∗
      uninitRingSlots T id dq elemSz cap head (start + n1) n2 := by
  unfold uninitRingSlots
  rw [list_range'_append_split start n1 n2, List.map_append]
  exact BigSepL.bigSepL_append (PROP := IProp GF)

theorem uninitRingSlots_pop_first (id : AllocId) (dq : DFrac) (elemSz cap head start n : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap head start (n + 1) ⊣⊢@{IProp GF}
      liveSlicePtsUninit T id ⟨ringIdx cap head start * elemSz⟩ dq elemSz ∗
      uninitRingSlots T id dq elemSz cap head (start + 1) n := by
  unfold uninitRingSlots
  simp only [List.range'_succ, List.map_cons]
  exact BigSepL.bigSepL_cons (PROP := IProp GF)

theorem uninitRingSlots_pop_last (id : AllocId) (dq : DFrac) (elemSz cap head start n : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap head start (n + 1) ⊣⊢@{IProp GF}
      uninitRingSlots T id dq elemSz cap head start n ∗
      liveSlicePtsUninit T id ⟨ringIdx cap head (start + n) * elemSz⟩ dq elemSz := by
  refine (uninitRingSlots_split_at id dq elemSz cap head start n 1).trans ?_
  refine BI.sep_congr .rfl ?_
  unfold uninitRingSlots
  simp only [List.range'_one, List.map_cons, List.map_nil]
  exact BigSepL.bigSepL_singleton (PROP := IProp GF)

theorem uninitRingSlots_split_dfrac (id : AllocId) (dq1 dq2 : DFrac)
    (elemSz cap head start n : Nat) :
    uninitRingSlots T (GF := GF) id (dq1 • dq2) elemSz cap head start n ⊣⊢@{IProp GF}
      uninitRingSlots T id dq1 elemSz cap head start n ∗
      uninitRingSlots T id dq2 elemSz cap head start n := by
  induction n generalizing start with
  | zero =>
    isplit
    · iintro _; isplitl [] <;> (iapply (uninitRingSlots_zero _ _ _ _ _ _).mpr; itrivial)
    · iintro _; iapply (uninitRingSlots_zero _ _ _ _ _ _).mpr; itrivial
  | succ n ih =>
    isplit
    · iintro H
      icases (uninitRingSlots_pop_first id (dq1 • dq2) elemSz cap head start n).mp $$ H with ⟨H0, Htl⟩
      icases (liveSlicePtsUninit_split_dfrac id _ dq1 dq2 elemSz).mp $$ H0 with ⟨H0a, H0b⟩
      icases (ih (start + 1)).mp $$ Htl with ⟨Htla, Htlb⟩
      isplitl [H0a Htla]
      · iapply (uninitRingSlots_pop_first id dq1 elemSz cap head start n).mpr; iframe H0a Htla
      · iapply (uninitRingSlots_pop_first id dq2 elemSz cap head start n).mpr; iframe H0b Htlb
    · iintro ⟨Ha, Hb⟩
      icases (uninitRingSlots_pop_first id dq1 elemSz cap head start n).mp $$ Ha with ⟨H0a, Htla⟩
      icases (uninitRingSlots_pop_first id dq2 elemSz cap head start n).mp $$ Hb with ⟨H0b, Htlb⟩
      iapply (uninitRingSlots_pop_first id (dq1 • dq2) elemSz cap head start n).mpr
      isplitl [H0a H0b]
      · iapply (liveSlicePtsUninit_split_dfrac id _ dq1 dq2 elemSz).mpr; iframe H0a H0b
      · iapply (ih (start + 1)).mpr; iframe Htla Htlb

theorem uninitRingSlots_split_qp (id : AllocId) (q1 q2 : Qp)
    (elemSz cap head start n : Nat) :
    uninitRingSlots T (GF := GF) id (.own (q1 + q2)) elemSz cap head start n ⊣⊢@{IProp GF}
      uninitRingSlots T id (.own q1) elemSz cap head start n ∗
      uninitRingSlots T id (.own q2) elemSz cap head start n :=
  uninitRingSlots_split_dfrac id (.own q1) (.own q2) elemSz cap head start n

instance instFractionalUninitRingSlots (id : AllocId) (elemSz cap head start n : Nat) :
    Fractional (PROP := IProp GF) (fun q => uninitRingSlots T id (.own q) elemSz cap head start n) where
  fractional q1 q2 := uninitRingSlots_split_qp id q1 q2 elemSz cap head start n

theorem uninitRingSlots_ringDec_shift (id : AllocId) (dq : DFrac) (elemSz : Nat)
    {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap) (start n : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap (ringDec cap head) (start + 1) n =
      uninitRingSlots T (GF := GF) id dq elemSz cap head start n := by
  unfold uninitRingSlots
  rw [map_ringIdx_ringDec_range' hcap hhead start n]

theorem uninitRingSlots_ringInc_shift (id : AllocId) (dq : DFrac) (elemSz cap head start n : Nat) :
    uninitRingSlots T (GF := GF) id dq elemSz cap (ringInc cap head) start n =
      uninitRingSlots T (GF := GF) id dq elemSz cap head (start + 1) n := by
  unfold uninitRingSlots
  rw [map_ringIdx_ringInc_range' cap head start n]

/-- Equivalence between a contiguous byte slice `liveSlicePtsUninit T id ⟨s * elemSz⟩ dq (n * elemSz)`
    and `n` adjacent element slots `List.range' s n`. -/
theorem liveSlicePtsUninit_range'_iff (id : AllocId) (dq : DFrac) (elemSz s n : Nat) :
    liveSlicePtsUninit T (GF := GF) id ⟨s * elemSz⟩ dq (n * elemSz) ⊣⊢@{IProp GF}
      [∗list] j ∈ List.range' s n, liveSlicePtsUninit T id ⟨j * elemSz⟩ dq elemSz := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, List.range'_zero]
    exact (liveSlicePtsUninit_zero id _ dq).trans (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | succ n ih =>
    rw [show (n + 1) * elemSz = elemSz + n * elemSz by rw [Nat.succ_mul, Nat.add_comm],
      List.range'_succ]
    have hcons :
        (liveSlicePtsUninit T (GF := GF) id ⟨s * elemSz⟩ dq elemSz ∗
          [∗list] j ∈ List.range' (s + 1) n, liveSlicePtsUninit T id ⟨j * elemSz⟩ dq elemSz) ⊣⊢@{IProp GF}
        ([∗list] j ∈ s :: List.range' (s + 1) n, liveSlicePtsUninit T id ⟨j * elemSz⟩ dq elemSz) := by
      rw [BigSepL.bigSepL_cons.to_eq]; exact .rfl
    refine (liveSlicePtsUninit_split_at id ⟨s * elemSz⟩ dq elemSz (n * elemSz)).trans ?_
    refine (BI.sep_congr .rfl ?_).trans hcons
    have hoff : (⟨(⟨s * elemSz⟩ : Offset).bytesNat + elemSz⟩ : Offset) = ⟨(s + 1) * elemSz⟩ := by
      dsimp only [Size.bytesNat]; congr 1; rw [Nat.succ_mul]
    rw [hoff]
    exact ih (s + 1)

/-- Full heap allocation `liveSlicePtsUninit T id ⟨0⟩ dq (cap * elemSz)` is equivalent to all `cap`
    ring slots `uninitRingSlots T id dq elemSz cap head 0 cap` for ANY `head < cap`! -/
theorem liveSlicePtsUninit_full_iff_uninitRingSlots (id : AllocId) (dq : DFrac) (elemSz : Nat)
    {cap head : Nat} (hhead : head < cap) :
    liveSlicePtsUninit T (GF := GF) id Size.ZERO dq (cap * elemSz) ⊣⊢@{IProp GF}
      uninitRingSlots T id dq elemSz cap head 0 cap := by
  unfold uninitRingSlots
  rw [← list_range_eq_range' cap, map_ringIdx_full_split hhead]
  refine .trans ?_ (BI.sep_comm.trans (BigSepL.bigSepL_append (PROP := IProp GF)).symm)
  rw [show Size.ZERO = (⟨0 * elemSz⟩ : Offset) by simp [Size.ZERO]]
  refine (liveSlicePtsUninit_range'_iff id dq elemSz 0 cap).trans ?_
  have hsplit : List.range' 0 cap = List.range' 0 head ++ List.range' head (cap - head) := by
    have hc : cap = head + (cap - head) := by omega
    conv => lhs; rw [hc]
    simpa using list_range'_append_split 0 head (cap - head)
  rw [hsplit]
  exact BigSepL.bigSepL_append (PROP := IProp GF)

/-- Exact wrap-around contiguous slice characterization of the `cap - len` uninitialized ring slots:
    - When `head + len ≤ cap`, the uninit slots split into suffix `[head + len .. cap)` and prefix `[0 .. head)`.
    - When `cap < head + len`, the uninit slots form a single contiguous middle block `[head + len - cap .. head)`. -/
theorem uninitRingSlots_iff_contiguousWrapSlices (id : AllocId) (dq : DFrac) (elemSz : Nat)
    {cap head len : Nat} (hhead : head < cap) (hlen : len ≤ cap) :
    uninitRingSlots T (GF := GF) id dq elemSz cap head len (cap - len) ⊣⊢@{IProp GF}
      if head + len ≤ cap then
        iprop(liveSlicePtsUninit T id ⟨(head + len) * elemSz⟩ dq ((cap - (head + len)) * elemSz) ∗
          liveSlicePtsUninit T id Size.ZERO dq (head * elemSz))
      else
        liveSlicePtsUninit T id ⟨(head + len - cap) * elemSz⟩ dq ((cap - len) * elemSz) := by
  unfold uninitRingSlots
  by_cases hle : head + len ≤ cap
  · simp only [hle, ↓reduceIte]
    have hsplit : List.range' len (cap - len) =
        List.range' len (cap - (head + len)) ++ List.range' (len + (cap - (head + len))) head := by
      have hc : cap - len = (cap - (head + len)) + head := by omega
      conv => lhs; rw [hc]
      exact list_range'_append_split len (cap - (head + len)) head
    rw [hsplit, List.map_append,
      map_ringIdx_range'_noWrap len (cap - (head + len)) (by omega),
      map_ringIdx_range'_wrap hhead (len + (cap - (head + len))) head (by omega) (by omega),
      show head + (len + (cap - (head + len))) - cap = 0 by omega]
    refine (BigSepL.bigSepL_append (PROP := IProp GF)).trans ?_
    refine BI.sep_congr (liveSlicePtsUninit_range'_iff id dq elemSz (head + len) (cap - (head + len))).symm ?_
    rw [show Size.ZERO = (⟨0 * elemSz⟩ : Offset) by simp [Size.ZERO]]
    exact (liveSlicePtsUninit_range'_iff id dq elemSz 0 head).symm
  · simp only [hle, ↓reduceIte]
    rw [map_ringIdx_range'_wrap hhead len (cap - len) (by omega) (by omega)]
    exact (liveSlicePtsUninit_range'_iff id dq elemSz (head + len - cap) (cap - len)).symm

/-- Convert a single uninitialized ring slot `j < cap` into `live_place_pts_uninit` at
    `elemPlace ptr elemSz j`. -/
theorem ringSlot_to_place_pts_uninit {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (id : AllocId) (ptr : MrPtr) (allocSz : Size) (elemAl : Align)
    (elemTy : _root_.MiniRust.Ty) (elemSz : Size) (j : Nat)
    (hprov : ptr.thin_pointer.provenance = some (id, ()))
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl))
    (hal_p : elemAl.isAligned (ptr.thin_pointer.addr + Int.ofNat (j * elemSz.bytesNat)) = true) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      liveSlicePtsUninit T id ⟨j * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat ⊢@{IProp GF}
      live_place_pts_uninit T env (elemPlace ptr elemSz j) (.own 1) elemTy := by
  have heq : elemPlace ptr elemSz j =
      { ptr := ({ addr := ptr.thin_pointer.addr + Int.ofNat (j * elemSz.bytesNat),
                  provenance := ptr.thin_pointer.provenance } : MrThinPtr).widen none
        aligned := true } := by
    simp only [elemPlace, Size.bytes, Size.bytesNat, Int.ofNat_eq_natCast, Int.natCast_mul]
  rw [heq]
  exact liveSlicePtsUninit_to_place_pts_uninit env id ptr allocSz elemAl
    (j * elemSz.bytesNat) elemTy elemSz hprov hlay hal_p

end UninitRingSlotsAlgebra

section ExtractVecDequeFields

private abbrev LLBCValWfDq (v : LLBCVal) : Prop :=
  v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
    v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true

private theorem dq_tuple_wf_of_fields {fs : List LLBCVal} (h : ∀ f ∈ fs, LLBCValWfDq f) :
    LLBCValWfDq (.tuple fs) := by
  simp only [LLBCValWfDq, LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple,
    LLBCVal.isDeepFreezeVal_tuple, List.all_eq_true]
  refine ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2.1, fun f hf => (h f hf).2.2.1, ?_, ?_,
    fun f hf => (h f hf).2.2.2.2.2⟩
  · unfold LLBCVal.hasNoOuterAdt; rw [List.all_eq_true]; rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.1
  · unfold LLBCVal.hasNoOuterUnsafeCell; rw [List.all_eq_true]
    rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.2.1

private theorem dq_unitTuple_wf : LLBCValWfDq (.tuple []) :=
  dq_tuple_wf_of_fields (fun _ hmem => nomatch hmem)

private theorem dq_extractVecPtr?_wf (v : LLBCVal) : ∀ {ptr : MrPtr},
    extractVecPtr? v = some ptr → LLBCValWfDq v := by
  induction v using LLBCVal.ind with
  | rawPtr _ =>
    intro _ h; cases h; simp [LLBCValWfDq, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  | tuple fs ih =>
    intro ptr h
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | _⟩⟩ <;> try (simp [extractVecPtr?] at h)
    · have hf0 := ih f0 (by simp) h
      exact dq_tuple_wf_of_fields fun f hf => by simp at hf; subst hf; exact hf0
    · cases f1 with
      | tuple fs1' =>
        rcases fs1' with _ | _
        · have hf0 := ih f0 (by simp) h
          exact dq_tuple_wf_of_fields fun f hf => by
            simp at hf; rcases hf with rfl | rfl; exact hf0; exact dq_unitTuple_wf
        · simp [extractVecPtr?] at h
      | _ => simp [extractVecPtr?] at h
  | _ => intro _ h; cases h

private theorem dq_extractVecInt?_wf (v : LLBCVal) : ∀ {n : Int},
    extractVecInt? v = some n → LLBCValWfDq v := by
  induction v using LLBCVal.ind with
  | int _ =>
    intro _ h; cases h; simp [LLBCValWfDq, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  | tuple fs ih =>
    intro n h
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil =>
        have hf0 := ih f0 (by simp) h
        exact dq_tuple_wf_of_fields fun f hf => by simp at hf; subst hf; exact hf0
      | cons _ _ => cases h
  | _ => intro _ h; cases h

private theorem dq_extractRawVecPair_wf (f0 f1 : LLBCVal) {res : MrPtr × Int}
    (h : (match extractVecPtr? f0, extractVecInt? f1 with
      | some ptr, some cap => some (ptr, cap)
      | _, _ => none) = some res) : LLBCValWfDq (.tuple [f0, f1]) := by
  cases hp : extractVecPtr? f0 with
  | none => rw [hp] at h; cases h
  | some _ =>
    cases hc : extractVecInt? f1 with
    | none => rw [hp, hc] at h; cases h
    | some _ =>
      have h1 := dq_extractVecPtr?_wf f0 hp
      have h2 := dq_extractVecInt?_wf f1 hc
      exact dq_tuple_wf_of_fields fun f hf => by simp at hf; rcases hf with rfl | rfl; exact h1; exact h2

private theorem dq_extractRawVec_wf (v : LLBCVal) : ∀ {res : MrPtr × Int},
    extractRawVecFields? v = some res → LLBCValWfDq v := by
  induction v using LLBCVal.ind with
  | tuple fs ih =>
    intro res h
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩ <;> try (simp [extractRawVecFields?] at h)
    · cases f1 with
      | tuple fs1' =>
        cases fs1' with
        | nil =>
          have hf0 := ih f0 (by simp) h
          exact dq_tuple_wf_of_fields fun f hf => by
            simp at hf; rcases hf with rfl | rfl; exact hf0; exact dq_unitTuple_wf
        | cons _ _ => exact dq_extractRawVecPair_wf f0 _ h
      | _ => exact dq_extractRawVecPair_wf f0 _ h
    · cases f2 with
      | tuple fs2' =>
        cases fs2' with
        | nil =>
          dsimp only [extractRawVecFields?] at h
          cases hp : extractVecPtr? f0 with
          | none => rw [hp] at h; cases h
          | some _ =>
            cases hc : extractVecInt? f1 with
            | none => rw [hp, hc] at h; cases h
            | some _ =>
              have h1 := dq_extractVecPtr?_wf f0 hp
              have h2 := dq_extractVecInt?_wf f1 hc
              exact dq_tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl | rfl; exact h1; exact h2; exact dq_unitTuple_wf
        | cons _ _ => simp [extractRawVecFields?] at h
      | _ => simp [extractRawVecFields?] at h
  | _ => intro _ h; cases h

/-- Extract `(ptr, cap, head, len)` from either:
    1. Charon `0.1.341`'s 3-field `alloc::collections::vec_deque::VecDeque<T, Global>`
       `Struct { head: WrappedIndex(usize), len: usize, buf: RawVec<T, Global> }`
       (`.tuple [headVal, lenVal, rawVecVal]`), or
    2. A flat 4-field `.tuple [headVal, lenVal, ptrVal, capVal]`. -/
def extractVecDequeFields? : LLBCVal → Option (MrPtr × Int × Int × Int)
  | .tuple [headVal, lenVal, rawVecVal] =>
    match extractVecInt? headVal, extractVecInt? lenVal, extractRawVecFields? rawVecVal with
    | some head, some len, some (ptr, cap) => some (ptr, cap, head, len)
    | _, _, _ => none
  | .tuple [headVal, lenVal, ptrVal, capVal] =>
    match extractVecInt? headVal, extractVecInt? lenVal, extractVecPtr? ptrVal, extractVecInt? capVal with
    | some head, some len, some ptr, some cap => some (ptr, cap, head, len)
    | _, _, _, _ => none
  | _ => none

@[simp] theorem extractVecDequeFields?_flat (ptr : MrPtr) (cap head len : Int) :
    extractVecDequeFields? (.tuple [.int head, .int len, .rawPtr ptr, .int cap]) =
      some (ptr, cap, head, len) := rfl

@[simp] theorem extractVecDequeFields?_charon01341 (ptr : MrPtr) (cap head len : Int) :
    extractVecDequeFields?
      (.tuple [
        .tuple [.int head],
        .int len,
        .tuple [.tuple [.tuple [.rawPtr ptr, .tuple []], .tuple [.int cap], .tuple []], .tuple []]]) =
      some (ptr, cap, head, len) := rfl

@[simp] theorem extractVecDequeFields?_charonPlainCap (ptr : MrPtr) (cap head len : Int) :
    extractVecDequeFields?
      (.tuple [
        .tuple [.int head],
        .int len,
        .tuple [.tuple [.tuple [.rawPtr ptr, .tuple []], .int cap, .tuple []], .tuple []]]) =
      some (ptr, cap, head, len) := rfl

theorem extractVecDequeFields?_wf {v : LLBCVal} {res : MrPtr × Int × Int × Int}
    (h : extractVecDequeFields? v = some res) : LLBCValWfDq v := by
  cases v with
  | tuple fs =>
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | _⟩⟩⟩⟩ <;> try cases h
    · dsimp only [extractVecDequeFields?] at h
      cases hh : extractVecInt? f0 with
      | none => rw [hh] at h; cases h
      | some _ =>
        cases hl : extractVecInt? f1 with
        | none => rw [hh, hl] at h; cases h
        | some _ =>
          cases hr : extractRawVecFields? f2 with
          | none => rw [hh, hl, hr] at h; cases h
          | some pc_pair =>
            rcases pc_pair with ⟨ptr, cap⟩
            have h0 := dq_extractVecInt?_wf f0 hh
            have h1 := dq_extractVecInt?_wf f1 hl
            have h2 := dq_extractRawVec_wf f2 hr
            exact dq_tuple_wf_of_fields fun f hf => by
              simp at hf; rcases hf with rfl | rfl | rfl; exact h0; exact h1; exact h2
    · dsimp only [extractVecDequeFields?] at h
      cases hh : extractVecInt? f0 with
      | none => rw [hh] at h; cases h
      | some _ =>
        cases hl : extractVecInt? f1 with
        | none => rw [hh, hl] at h; cases h
        | some _ =>
          cases hp : extractVecPtr? f2 with
          | none => rw [hh, hl, hp] at h; cases h
          | some _ =>
            cases hc : extractVecInt? f3 with
            | none => rw [hh, hl, hp, hc] at h; cases h
            | some _ =>
              have h0 := dq_extractVecInt?_wf f0 hh
              have h1 := dq_extractVecInt?_wf f1 hl
              have h2 := dq_extractVecPtr?_wf f2 hp
              have h3 := dq_extractVecInt?_wf f3 hc
              exact dq_tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl | rfl | rfl
                · exact h0
                · exact h1
                · exact h2
                · exact h3
  | _ => cases h

theorem extractVecDequeFields?_shareRel_left {v u : LLBCVal} {res : MrPtr × Int × Int × Int}
    (hex : extractVecDequeFields? v = some res) (hsh : ShareRel v u) : u = v :=
  ShareRel.eq_of_isDeepFreezeVal_left hsh (extractVecDequeFields?_wf hex).2.2.2.2.2

theorem extractVecDequeFields?_shareRel_right {v' u : LLBCVal} {res : MrPtr × Int × Int × Int}
    (hex : extractVecDequeFields? u = some res) (hsh : ShareRel v' u) : v' = u :=
  ShareRel.eq_of_isDeepFreezeVal_right hsh (extractVecDequeFields?_wf hex).2.2.2.2.2

end ExtractVecDequeFields

/-! ## Section 2: `VecDequeHeaderPure`, `vecDequeOwnRel`, `vecDequeShrRel`, & Fractionality -/

section VecDequeOwnAndShrRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Pure pointer/capacity/head/length side conditions shared by `vecDequeOwnRel` and `vecDequeShrRel`. -/
def VecDequeHeaderPure (T : Type) [Target T] (elemSz : Size) (elemAl : Align)
    (ptr : MrPtr) (cap head len : Int) (xsLen : Nat) : Prop :=
  len = Int.ofNat xsLen ∧ 0 ≤ cap ∧ 0 ≤ head ∧
  (IntType.usizeTy T).canRepresent head = true ∧
  (IntType.usizeTy T).canRepresent len = true ∧
  (IntType.usizeTy T).canRepresent cap = true ∧
  (if elemSz.bytesNat == 0 then
    cap = 0
  else if cap == 0 then
    head = 0 ∧ len = 0
  else
    head < cap ∧ len ≤ cap) ∧
  0 < ptr.thin_pointer.addr ∧ ptr.metadata = none ∧
  IsValidVecAlign elemAl.bytes ∧
  elemAl.isAligned ptr.thin_pointer.addr = true

/-- Layer-2 owned ring-buffer refinement `vecDequeOwnRel`:
    - ZST elements (`elemSz.bytesNat == 0`): `cap = 0`, owning `xs.length` place-free `ownRel`s;
    - Non-ZST elements (`elemSz.bytesNat != 0`): when `cap == 0`, `head = 0 ∧ xs = []`; when `cap > 0`,
      `0 ≤ head < cap`, `xs.length ≤ cap`, owning `alloc_info`, `uninitRingSlots` for the `cap - len`
      uninitialized ring slots `len .. cap - 1`, and `H_T.ownHiPlace` at physical ring index
      `elemPlace ptr elemSz (ringIdx cap.toNat head.toNat i)` for each logical element `i < xs.length`. -/
def vecDequeOwnRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) : IProp GF :=
  match extractVecDequeFields? v with
  | some (ptr, cap, head, len) =>
    iprop(⌜VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length⌝ ∗
      if elemSz.bytesNat == 0 then
        [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗
          H_T.semInterp.ownNoAddr γt v_i ∗
          H_T.ownRel γt x_i v_i)
      else if cap == 0 then
        iprop(⌜xs = []⌝)
      else
        iprop(∃ (id : AllocId) (allocSz : Size),
          ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
          alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          uninitRingSlots T id (.own 1) elemSz.bytesNat cap.toNat head.toNat
            xs.length (cap.toNat - xs.length) ∗
          [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat i)) x_i v_i)))
  | none => iprop(⌜False⌝)

/-- Layer-2 `ShrWit`-indexed shared ring-buffer refinement `vecDequeShrRel`. -/
def vecDequeShrRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : IProp GF :=
  match extractVecDequeFields? u with
  | some (ptr, cap, head, len) =>
    iprop(⌜VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧ ws.length = xs.length⌝ ∗
      if elemSz.bytesNat == 0 then
        [∗list] pair ∈ xs.zip ws,
          iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
            H_T.shrRel γt q pair.1 pair.2.2 pair.2.1)
      else if cap == 0 then
        iprop(⌜xs = [] ∧ ws = []⌝)
      else
        iprop(∃ (id : AllocId) (allocSz : Size),
          ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
          alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          uninitRingSlots T id (.own q) elemSz.bytesNat cap.toNat head.toNat
            xs.length (cap.toNat - xs.length) ∗
          [∗list] i ↦ pair ∈ xs.zip ws,
            H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat i))
              pair.1 pair.2.2 pair.2.1))
  | none => iprop(⌜False⌝)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_ringPlace_shift_zero {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (ringIdx cap head i)) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (ringIdx cap head (0 + i))) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_ringPlace_shift_succ {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (cap head k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (ringIdx cap head (k + (i + 1)))) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (ringIdx cap head (k + 1 + i))) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dq_false_entails {P : IProp GF} :
    iprop(⌜False⌝) ⊢@{IProp GF} P := by
  iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dq_fractional_false :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

private theorem dqZstShrList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] pair ∈ pairs,
          iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
            H_T.shrRel γt q pair.1 pair.2.2 pair.2.1))
  | [] => by
    constructor; intro _ _; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | (x, (u_i, w_i)) :: rest => by
    have hf_hd := H_T.shrRel_fractional γt x w_i u_i
    have hf_tl := dqZstShrList_fractional H_T γt rest
    haveI : Persistent (PROP := IProp GF) (∃ mv_i, H_T.semInterp.concretizes u_i mv_i) :=
      @Iris.BI.exists_persistent _ _ _ _ (fun mv_i => H_T.semInterp.concretizes_persistent u_i mv_i)
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨⟨#Hc, Hhd⟩, Htl⟩
      icases (hf_hd.fractional q₁ q₂).mp $$ Hhd with ⟨Hh1, Hh2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Htl with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · isplitl [Hh1]
        · isplitr
          · iexact Hc
          · iexact Hh1
        · iexact Ht1
      · isplitl [Hh2]
        · isplitr
          · iexact Hc
          · iexact Hh2
        · iexact Ht2
    · iintro ⟨⟨⟨#Hc, Hh1⟩, Ht1⟩, ⟨⟨_, Hh2⟩, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · isplitr
        · iexact Hc
        · iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem dqNonZstShrList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] i ↦ pair ∈ pairs,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1)
  | _, [] => by
    constructor; intro _ _; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, (x, (u_i, w_i)) :: rest => by
    have hf_hd := H_T.shrHiPlace_fractional γt (elemPlace ptr elemSz (ringIdx cap head (k + 0))) x w_i u_i
    have hf_tl := dqNonZstShrList_fractional H_T γt ptr elemSz cap head (k + 1) rest
    have hcomm : ∀ q, ([∗list] i ↦ pair ∈ rest,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head (k + (i + 1)))) pair.1 pair.2.2 pair.2.1 : IProp GF) =
        ([∗list] i ↦ pair ∈ rest,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head (k + 1 + i))) pair.1 pair.2.2 pair.2.1) :=
      fun q => bigSepL_ringPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k rest
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      hcomm (q₁ + q₂), hcomm q₁, hcomm q₂]
    isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf_hd.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem dqNonZstShrList_zero_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat)
    (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    Fractional (PROP := IProp GF) (fun q =>
      [∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head i)) pair.1 pair.2.2 pair.2.1) := by
  have hfun : (fun q => ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head i)) pair.1 pair.2.2 pair.2.1 : IProp GF)) =
      (fun q => [∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head (0 + i))) pair.1 pair.2.2 pair.2.1) :=
    funext fun q => bigSepL_ringPlace_shift_zero
      (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head pairs
  rw [hfun]
  exact dqNonZstShrList_fractional H_T γt ptr elemSz cap head 0 pairs

theorem vecDequeShrRel_fractional (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => vecDequeShrRel H_T elemSz elemAl γt q xs ws u) := by
  unfold vecDequeShrRel
  cases hex : extractVecDequeFields? u with
  | none => exact dq_fractional_false
  | some fields =>
    rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      have hf := dqZstShrList_fractional H_T γt (xs.zip ws)
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%hp, Hlist⟩
        icases (hf.fractional q₁ q₂).mp $$ Hlist with ⟨H1, H2⟩
        isplitl [H1]
        · isplitr; · { ipureintro; exact hp }; iexact H1
        · isplitr; · { ipureintro; exact hp }; iexact H2
      · iintro ⟨⟨%hp1, H1⟩, ⟨_, H2⟩⟩
        isplitr; · { ipureintro; exact hp1 }
        iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : cap == 0
      · simp only [hcap, ↓reduceIte]
        constructor; intro _ _; isplit
        · iintro ⟨%hp, %hem⟩
          isplitl [] <;> (isplitr; · { ipureintro; exact hp }; ipureintro; exact hem)
        · iintro ⟨⟨%hp1, %hem1⟩, _⟩
          isplitr; · { ipureintro; exact hp1 }; ipureintro; exact hem1
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        have hf := dqNonZstShrList_zero_fractional H_T γt ptr elemSz cap.toNat head.toNat (xs.zip ws)
        constructor; intro q₁ q₂; isplit
        · iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          icases (uninitRingSlots_split_qp id q₁ q₂ elemSz.bytesNat cap.toNat head.toNat
            xs.length (cap.toNat - xs.length)).mp $$ Hun with ⟨Hu1, Hu2⟩
          icases (hf.fractional q₁ q₂).mp $$ Hlist with ⟨H1, H2⟩
          isplitl [Hu1 H1]
          · isplitr; · { ipureintro; exact hp }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hu1 H1
          · isplitr; · { ipureintro; exact hp }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hu2 H2
        · iintro ⟨⟨%hp1, %id1, %allocSz1, %hal1, #Hi1, Hu1, H1⟩,
              ⟨_, %id2, %allocSz2, %hal2, _, Hu2, H2⟩⟩
          have hid : id1 = id2 := by have a := hal1.1; have b := hal2.1; rw [a] at b; cases b; rfl
          subst hid
          have hasz : allocSz1 = allocSz2 := by
            cases allocSz1 with | mk r1 => cases allocSz2 with | mk r2 =>
            have a : r1 = cap.toNat * elemSz.bytesNat := hal1.2.1
            have b : r2 = cap.toNat * elemSz.bytesNat := hal2.2.1
            subst a b; rfl
          subst hasz
          isplitr; · { ipureintro; exact hp1 }
          iexists id1, allocSz1; isplitr; · { ipureintro; exact hal1 }; isplitr; · iexact Hi1
          isplitl [Hu1 Hu2]
          · iapply (uninitRingSlots_split_qp id1 q₁ q₂ elemSz.bytesNat cap.toNat head.toNat
              xs.length (cap.toNat - xs.length)).mpr
            iframe Hu1 Hu2
          · iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2

end VecDequeOwnAndShrRel

/-! ## Section 3: `VecDequeSemBridge`, `vecDequeSemTyInterp_x86_64`, & `vecDequeHiTyRelWithSem` -/

section VecDequeBridgeSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T}

/-- Bridge interface packaging any Layer-3 `deqSem : SemTyInterp T GF pc` (canonical 32-byte
    `vecDequeSemTyInterp_x86_64` or Charon `alloc::collections::vec_deque::VecDeque<T, Global>`
    via `evalPolyTySem`). -/
abbrev VecDequeSemBridge (pc : ProgCtx T) (deqSem : SemTyInterp T GF pc) : Prop :=
  VecSemBridge pc deqSem

/-- Build a `VecDequeSemBridge` from `Timeless` `deqSem.shrPlace`, `IsSemSend`, and `IsSemSync`. -/
theorem vecDequeSemBridge_of_timeless (pc : ProgCtx T) (deqSem : SemTyInterp T GF pc)
    (hz : ∀ v, deqSem.shareSteps v = 0 ∧ deqSem.unshareSteps v = 0)
    (hnsp : deqSem.resolvedTy.ty.hasNoSafePtrs = true)
    (hsend : IsSemSend deqSem) (hsync : IsSemSync deqSem)
    (htim : ∀ γt q p u, Timeless (PROP := IProp GF) (deqSem.shrPlace γt q p u)) :
    VecDequeSemBridge pc deqSem :=
  vecSemBridge_of_timeless pc deqSem hz hnsp hsend hsync htim

/-- Canonical `MiniRust.Ty` for `VecDeque<T, Global>` (`[head : usize, len : usize, ptr : *const u8, cap : usize]`,
    size `4 * ptrSize` = 32 bytes on 64-bit targets, alignment `ptrAlign` = 8 bytes). -/
def vecDequeCanonTy (T : Type) [Target T] : _root_.MiniRust.Ty :=
  .Tuple
    [ (Size.ZERO, .Int (IntType.usizeTy T)),
      (Target.ptrSize T, .Int (IntType.usizeTy T)),
      ((Target.ptrSize T).mulNat 2, .Ptr (.Raw .None)),
      ((Target.ptrSize T).mulNat 3, .Int (IntType.usizeTy T)) ]
    { «end» := (Target.ptrSize T).mulNat 4, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `ResolvedTy` for `VecDeque<T, Global>` on `T`. -/
def vecDequeResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := vecDequeCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 4) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

end VecDequeBridgeSection

section VecDequeCanonX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem vecDequeResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (vecDequeResolvedTy X86_64) := by
  have hwf : (vecDequeCanonTy X86_64).checkWf X86_64 pc.env.prog = .ok () := by
    unfold vecDequeCanonTy _root_.MiniRust.Ty.checkWf; rfl
  refine ⟨by rw [vecDequeResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold vecDequeResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

omit [LLBCBaseGS GF] in
private theorem vecDequeSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : ∃ ptr cap head len,
      extractVecDequeFields? v = some (ptr, cap, head, len) ∧
      mv = .Tuple [.Int head, .Int len, .Ptr ptr, .Int cap] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent head = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true ∧
      (IntType.usizeTy X86_64).canRepresent cap = true) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (vecDequeResolvedTy X86_64).ty := by
  rcases hp with ⟨ptr, cap, head, len, _, rfl, hinb, hmeta, hhead, hlen, hcap⟩
  simp only [vecDequeResolvedTy, vecDequeCanonTy, val_valid, tuple_fields_valid, SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact hhead
  isplitr; · ipureintro; exact hlen
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]
    rw [hmeta]; ipureintro; exact ⟨hinb, trivial, trivial⟩
  isplitr; · ipureintro; exact hcap
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem vecDequeSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : ∃ ptr cap head len,
      extractVecDequeFields? v = some (ptr, cap, head, len) ∧
      mv = .Tuple [.Int head, .Int len, .Ptr ptr, .Int cap] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent head = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true ∧
      (IntType.usizeTy X86_64).canRepresent cap = true) :
    ShareRel v v := by
  rcases hp with ⟨ptr, cap, head, len, hex, rfl, _⟩
  have hwf := extractVecDequeFields?_wf hex
  exact ShareRel.refl_of_isDeepFreezeVal hwf.2.1 hwf.2.2.1 hwf.2.2.2.2.2

/-- Canonical Layer-3 `SemTyInterp` for `VecDeque<T, Global>` on `X86_64` (32 bytes, 8-byte aligned). -/
def vecDequeSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (vecDequeResolvedTy X86_64) (vecDequeResolvedTy_wf_x86_64 pc) rfl _
    (vecDequeSem_hValid_x86_64 pc) vecDequeSem_hShare_x86_64

theorem vecDequeSemBridge_x86_64 (pc : ProgCtx X86_64) :
    VecDequeSemBridge pc (vecDequeSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps := mkPrimSemTyInterp_zeroShareSteps pc _ _ _ _ (vecDequeSem_hValid_x86_64 pc) vecDequeSem_hShare_x86_64
  noSafePtrs := by simp [vecDequeSemTyInterp_x86_64, mkPrimSemTyInterp, vecDequeResolvedTy,
    vecDequeCanonTy, _root_.MiniRust.Ty.hasNoSafePtrs, _root_.MiniRust.Ty.hasNoSafePtrsFields,
    PtrType.safePointee]
  semSend := mkPrimSemTyInterp_send pc _ _ _ _ (vecDequeSem_hValid_x86_64 pc) vecDequeSem_hShare_x86_64
  semSync := mkPrimSemTyInterp_sync pc _ _ _ _ (vecDequeSem_hValid_x86_64 pc) vecDequeSem_hShare_x86_64
  shrPlace_split_timeless := mkPrimSemTyInterp_shrPlace_split_timeless pc _ _ _ _ (vecDequeSem_hValid_x86_64 pc) vecDequeSem_hShare_x86_64

end VecDequeCanonX86_64

section VecDequeCombinatorSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dq_copset_union_sub_left {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dq_copset_union_sub_right {A B C : CoPset} (h : A ∪ B ⊆ C) : B ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))

private theorem dq_zst_share_list (H_T : HiTyRel T GF Eff pc)
    (hz : VecZstShareSpec H_T) (γt : LLBCThreadId) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (xs : List H_T.HiTy) (F : CoPset),
      ([∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
        H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ ws : List (LLBCVal × H_T.ShrWit),
        ⌜ws.length = xs.length⌝ ∗
        ([∗list] pair ∈ xs.zip ws,
          iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
            H_T.shrRel γt 1 pair.1 pair.2.2 pair.2.1)) ∗
        NaPool γt F
  | [], F => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; rfl
    isplitr
    · rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; itrivial
    · iexact Hpool
  | x :: xs, F => by
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨⟨%v0, %mv0, Hc0, Hna0, Hown0⟩, Hrest⟩, Hpool⟩
    imod (hz.zst_share γt x v0 mv0 E F hsub) $$ [Hc0 Hna0 Hown0 Hpool] with
      ⟨%w0, %u0, %mv0', Hc0', Hshr0, Hpool1⟩
    · iframe Hc0 Hna0 Hown0 Hpool
    imod (dq_zst_share_list H_T hz γt E hsub xs F) $$ [Hrest Hpool1] with
      ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · ipureintro; simp [hlen']
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hshr0]
      · isplitr [Hshr0]
        · iexists mv0'; iexact Hc0'
        · iexact Hshr0
      · iexact Hshr_rest
    · iexact Hpool2

private theorem dq_zst_unshare_list (H_T : HiTyRel T GF Eff pc)
    (hz : VecZstShareSpec H_T) (γt : LLBCThreadId) (E : CoPset) :
    ∀ (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (F : CoPset),
      ws.length = xs.length → vecElemUnshareMask H_T xs ws ⊆ E →
      ([∗list] pair ∈ xs.zip ws,
        iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
          H_T.shrRel γt 1 pair.1 pair.2.2 pair.2.1)) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=>
        ([∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
          H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) ∗
        NaPool γt F
  | [], [], F, _, _ => by
    rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro
    isplitr
    · rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    · iexact Hpool
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen
  | x :: xs, (u0, w0) :: ws, F, hlen, hmask => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold vecElemUnshareMask at hmask
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨⟨⟨%mv0, Hc0⟩, Hshr0⟩, Hrest⟩, Hpool⟩
    imod (hz.zst_unshare γt x w0 u0 mv0 E F (dq_copset_union_sub_left hmask)) $$
      [Hc0 Hshr0 Hpool] with ⟨%v0', %mv0', Hc0', Hna0', Hown0', Hpool1⟩
    · iframe Hc0 Hshr0 Hpool
    imod (dq_zst_unshare_list H_T hz γt E xs ws F hlen (dq_copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hc0' Hna0' Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hna0' Hown0']
      · iexists v0', mv0'; iframe Hc0' Hna0' Hown0'
      · iexact Hown_rest
    · iexact Hpool2

private theorem dq_nonZst_share_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (F : CoPset),
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap head (k + i))) x_i v_i)) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ ws : List (LLBCVal × H_T.ShrWit),
        ⌜ws.length = xs.length⌝ ∗
        ([∗list] i ↦ pair ∈ xs.zip ws,
          H_T.shrHiPlace γt 1 (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1) ∗
        NaPool γt F
  | _, [], F => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · ipureintro; rfl
    isplitr
    · rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; itrivial
    · iexact Hpool
  | k, x :: xs, F => by
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_ringPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
        ptr elemSz cap head k xs]
    iintro ⟨⟨⟨%v0, Hown0⟩, Hrest⟩, Hpool⟩
    imod (H_T.hi_share_hiPlace γt (elemPlace ptr elemSz (ringIdx cap head (k + 0))) x v0 E F hsub) $$
      [Hown0 Hpool] with ⟨%w0, %u0, _, Hshr0, Hpool1⟩
    · iframe Hown0 Hpool
    imod (dq_nonZst_share_list H_T γt ptr elemSz cap head E hsub (k + 1) xs F) $$
      [Hrest Hpool1] with ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · ipureintro; simp [hlen']
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
        bigSepL_ringPlace_shift_succ
          (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
            H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k (xs.zip ws')]
      iframe Hshr0 Hshr_rest
    · iexact Hpool2

private theorem dq_nonZst_unshare_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (E : CoPset) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (F : CoPset),
      ws.length = xs.length → vecElemUnshareMask H_T xs ws ⊆ E →
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt 1 (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=>
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap head (k + i))) x_i v_i)) ∗
        NaPool γt F
  | _, [], [], F, _, _ => by
    rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro
    isplitr
    · rw [BigSepL.bigSepL_nil.to_eq]; itrivial
    · iexact Hpool
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | k, x :: xs, (u0, w0) :: ws, F, hlen, hmask => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold vecElemUnshareMask at hmask
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
      bigSepL_ringPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k (xs.zip ws)]
    iintro ⟨⟨Hshr0, Hrest⟩, Hpool⟩
    imod (H_T.hi_unshare_hiPlace γt (elemPlace ptr elemSz (ringIdx cap head (k + 0))) x w0 u0 E F
        (dq_copset_union_sub_left hmask)) $$
      [Hshr0 Hpool] with ⟨%v0', _, Hown0', Hpool1⟩
    · iframe Hshr0 Hpool
    imod (dq_nonZst_unshare_list H_T γt ptr elemSz cap head E (k + 1) xs ws F hlen
        (dq_copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq,
        bigSepL_ringPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
          ptr elemSz cap head k xs]
      isplitl [Hown0']
      · iexists v0'; iexact Hown0'
      · iexact Hown_rest
    · iexact Hpool2

/-- Generic Layer-2 `VecDeque<T, Global> ↔ List H_T.HiTy` `HiTyRel` combinator built on
    `mkNoSafePtrHiTyRel` over any `VecDequeSemBridge`. -/
def vecDequeHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) : HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel
    (List H_T.HiTy)
    (List (LLBCVal × H_T.ShrWit))
    deqSem
    br.zeroShareSteps
    br.noSafePtrs
    (vecDequeOwnRel H_T elemSz elemAl)
    (vecDequeShrRel H_T elemSz elemAl)
    (fun _γt _xs v => by
      unfold vecDequeOwnRel
      cases hex : extractVecDequeFields? v with
      | none => exact dq_false_entails
      | some _ =>
        iintro _; have hwf := extractVecDequeFields?_wf hex
        ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩)
    (fun _γt _q _xs _ws u => by
      unfold vecDequeShrRel
      cases hex : extractVecDequeFields? u with
      | none => exact dq_false_entails
      | some _ =>
        iintro _; have hwf := extractVecDequeFields?_wf hex
        ipureintro; exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩)
    (vecDequeShrRel_fractional H_T elemSz elemAl)
    (vecHiUnshareMask H_T deqSem)
    (vecHiUnshareMask_sub H_T deqSem)
    (fun _xs _ws u => fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx))
    (fun γt xs v u E F hsub hsh => by
      unfold vecDequeOwnRel vecDequeShrRel
      cases hex : extractVecDequeFields? v with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨ptr, cap, head, len⟩
        have heq := extractVecDequeFields?_shareRel_left hex hsh
        subst heq; simp only [hex]
        by_cases hz : elemSz.bytesNat = 0
        · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
          iintro ⟨⟨%hp, Helems⟩, Hpool⟩
          imod (dq_zst_share_list H_T (hZst hz) γt E hsub xs F) $$ [Helems Hpool] with
            ⟨%ws, %hlen, Hshrs, Hpool'⟩
          · iframe Helems Hpool
          imodintro; iexists ws; isplitr [Hpool']
          · isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }; iexact Hshrs
          · iexact Hpool'
        · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cap == 0
          · simp only [hcap, ↓reduceIte]
            iintro ⟨⟨%hp, %hxs⟩, Hpool⟩; subst hxs
            imodintro; iexists []; isplitr [Hpool]
            · isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }; ipureintro; exact ⟨rfl, rfl⟩
            · iexact Hpool
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩, Hpool⟩
            have hstep := dq_nonZst_share_list H_T γt ptr elemSz cap.toNat head.toNat E hsub 0 xs F
            rw [← bigSepL_ringPlace_shift_zero
              (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))] at hstep
            imod hstep $$ [Helems Hpool] with ⟨%ws, %hlen, Hshrs, Hpool'⟩
            · iframe Helems Hpool
            imodintro; iexists ws; isplitr [Hpool']
            · isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }
              iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
              isplitl [Hun]; · iexact Hun
              rw [bigSepL_ringPlace_shift_zero
                (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                  H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)]
              iexact Hshrs
            · iexact Hpool')
    (fun γt xs ws u v' E F hmask hsh => by
      unfold vecDequeShrRel vecDequeOwnRel
      cases hex : extractVecDequeFields? u with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨ptr, cap, head, len⟩
        have heq := extractVecDequeFields?_shareRel_right hex hsh
        subst heq; simp only [hex]
        have hmask_el : vecElemUnshareMask H_T xs ws ⊆ E :=
          CoPset.subseteq_trans (fun _ hx => (LawfulSet.mem_union).mpr (Or.inr hx)) hmask
        by_cases hz : elemSz.bytesNat = 0
        · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
          iintro ⟨⟨⟨%hp, %hlen⟩, Hshrs⟩, Hpool⟩
          imod (dq_zst_unshare_list H_T (hZst hz) γt E xs ws F hlen hmask_el) $$
            [Hshrs Hpool] with ⟨Howns, Hpool'⟩
          · iframe Hshrs Hpool
          imodintro; isplitr [Hpool']
          · isplitr; · { ipureintro; exact hp }; iexact Howns
          · iexact Hpool'
        · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cap == 0
          · simp only [hcap, ↓reduceIte]
            iintro ⟨⟨⟨%hp, _⟩, %hxs, _⟩, Hpool⟩
            imodintro; isplitr [Hpool]
            · isplitr; · { ipureintro; exact hp }; ipureintro; exact hxs
            · iexact Hpool
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨⟨%hp, %hlen⟩, %id, %allocSz, %hal, #Hi, Hun, Hshrs⟩, Hpool⟩
            have hstep := dq_nonZst_unshare_list H_T γt ptr elemSz cap.toNat head.toNat E 0 xs ws F hlen hmask_el
            rw [← bigSepL_ringPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)] at hstep
            imod hstep $$ [Hshrs Hpool] with ⟨Howns, Hpool'⟩
            · iframe Hshrs Hpool
            imodintro; isplitr [Hpool']
            · isplitr; · { ipureintro; exact hp }
              iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
              isplitl [Hun]; · iexact Hun
              rw [bigSepL_ringPlace_shift_zero
                (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
              iexact Howns
            · iexact Hpool')
    (vecDropItree H_T)

/-- Non-ZST specialization of `vecDequeHiTyRelWithSem`. -/
def vecDequeHiTyRelNonZst (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hnz : elemSz.bytesNat ≠ 0) : HiTyRel T GF Eff pc :=
  vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br (fun h => absurd h hnz)

@[simp] theorem vecDequeHiTyRelWithSem_shareSteps (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (v : LLBCVal) :
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).semInterp.shareSteps v = 0 ∧
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).semInterp.unshareSteps v = 0 :=
  br.zeroShareSteps v

theorem vecDequeHiTyRelWithSem_isSized (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hsized : deqSem.resolvedTy.pointee.layout.isSized = true) :
    (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst).semInterp.resolvedTy.pointee.layout.isSized = true :=
  hsized

end VecDequeCombinatorSection

section VecDequeX86_64Alias

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Canonical `X86_64` `vecDequeHiTyRel` over `vecDequeSemTyInterp_x86_64`. -/
def vecDequeHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    HiTyRel X86_64 GF Eff pc :=
  vecDequeHiTyRelWithSem H_T elemSz elemAl (vecDequeSemTyInterp_x86_64 pc) (vecDequeSemBridge_x86_64 pc) hZst

@[simp] theorem vecDequeHiTyRel_isSized {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    (vecDequeHiTyRel H_T elemSz elemAl hZst).semInterp.resolvedTy.pointee.layout.isSized = true :=
  rfl

@[simp] theorem vecDequeHiTyRel_shareSteps {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (v : LLBCVal) :
    (vecDequeHiTyRel H_T elemSz elemAl hZst).semInterp.shareSteps v = 0 ∧
    (vecDequeHiTyRel H_T elemSz elemAl hZst).semInterp.unshareSteps v = 0 :=
  (vecDequeSemBridge_x86_64 pc).zeroShareSteps v

end VecDequeX86_64Alias

/-! ## Section 4: Marker Instances (`HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`), `PlaceInboundsFor`, & `SymEraseCompat` -/

section VecDequeMarkers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dq_split_timeless_false
    (P : LLBCThreadId → Qp → IProp GF) (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
    fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H; isplitl [H]; · { iapply (hP γt q); iexact H }; itrivial
  · iintro ⟨%hf, _⟩; cases hf

theorem vecDequeHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hd : HiPureDrop H_T] :
    HiPureDrop (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) := by
  constructor; intro xs; induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (do H_T.dropItree a; vecDropItree H_T xs) = pure ()
    rw [hd.dropItree_eq a, pure_bind]; exact ih

private theorem dqZstOwnList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (γt₁ γt₂ : LLBCThreadId) (xs : List H_T.HiTy) :
    ([∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
        H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt₁ v_i ∗ H_T.ownRel γt₁ x_i v_i)) ⊢@{IProp GF}
      ([∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
        H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt₂ v_i ∗ H_T.ownRel γt₂ x_i v_i)) :=
  BigSepL.bigSepL_mono fun {_ x_i} _ => by
    iintro ⟨%v_i, %mv_i, #Hc, Hna, Hown⟩; iexists v_i, mv_i
    isplitr; · iexact Hc
    isplitl [Hna]
    · iapply hs.sem_send.2 γt₁ γt₂ v_i $$ Hna
    · iapply hs.ownRel_send γt₁ γt₂ x_i v_i $$ Hown

private theorem dqNonZstOwnList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (γt₁ γt₂ : LLBCThreadId) (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt₁ (elemPlace ptr elemSz (ringIdx cap head i)) x_i v_i)) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt₂ (elemPlace ptr elemSz (ringIdx cap head i)) x_i v_i)) :=
  BigSepL.bigSepL_mono fun {i x_i} _ => by
    iintro ⟨%v_i, Hhi⟩; iexists v_i
    iapply hs.ownHiPlace γt₁ γt₂ (elemPlace ptr elemSz (ringIdx cap head i)) x_i v_i $$ Hhi

theorem vecDequeHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hs : HiSend H_T] :
    HiSend (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) := by
  refine mkNoSafePtrHiTyRel_hiSend _ _ deqSem br.zeroShareSteps br.noSafePtrs
    (vecDequeOwnRel H_T elemSz elemAl) (vecDequeShrRel H_T elemSz elemAl) _ _ _ _ _ _ _ _
    (vecDropItree H_T) _ br.semSend (fun γt₁ γt₂ xs v => ?_)
  unfold vecDequeOwnRel
  cases extractVecDequeFields? v with
  | none => exact .rfl
  | some fields =>
    rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      iintro ⟨%hp, Helems⟩; isplitr; · { ipureintro; exact hp }
      iapply dqZstOwnList_send H_T γt₁ γt₂ xs $$ Helems
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : cap == 0
      · simp only [hcap, ↓reduceIte]; exact .rfl
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
        isplitr; · { ipureintro; exact hp }
        iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
        isplitl [Hun]; · iexact Hun
        iapply dqNonZstOwnList_send H_T ptr elemSz cap.toNat head.toNat γt₁ γt₂ xs $$ Helems

private theorem dqZstShrList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    ([∗list] pair ∈ pairs, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
        H_T.shrRel γt₁ q pair.1 pair.2.2 pair.2.1)) ⊢@{IProp GF}
      ([∗list] pair ∈ pairs, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
        H_T.shrRel γt₂ q pair.1 pair.2.2 pair.2.1)) :=
  BigSepL.bigSepL_mono fun {_ pair} _ => by
    iintro ⟨Hc, Hshr⟩; isplitl [Hc]; · iexact Hc
    iapply hs.shrRel_sync γt₁ γt₂ q pair.1 pair.2.2 pair.2.1 $$ Hshr

private theorem dqNonZstShrList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (γt₁ γt₂ : LLBCThreadId) (q : Qp)
    (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt₁ q (elemPlace ptr elemSz (ringIdx cap head i)) pair.1 pair.2.2 pair.2.1) ⊢@{IProp GF}
      ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt₂ q (elemPlace ptr elemSz (ringIdx cap head i)) pair.1 pair.2.2 pair.2.1) := by
  iintro H; iapply BigSepL.bigSepL_mono
  · intro i pair _; exact hs.shrHiPlace γt₁ γt₂ q (elemPlace ptr elemSz (ringIdx cap head i)) pair.1 pair.2.2 pair.2.1
  · iexact H

private theorem dqZstShrList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T] :
    ∀ pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit)),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, ([∗list] pair ∈ pairs,
          iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
            H_T.shrRel γt q pair.1 pair.2.2 pair.2.1)) ⊣⊢@{IProp GF} Spine ∗ Core q)
  | [] => ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact BI.emp_sep.symm⟩
  | (x, (u_i, w_i)) :: rest => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hs.shrRel_split_timeless x w_i u_i
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := dqZstShrList_split_timeless H_T rest
    haveI : Persistent (PROP := IProp GF) (∃ mv_i, H_T.semInterp.concretizes u_i mv_i) :=
      @Iris.BI.exists_persistent _ _ _ _ (fun mv_i => H_T.semInterp.concretizes_persistent u_i mv_i)
    refine ⟨iprop((∃ mv_i, H_T.semInterp.concretizes u_i mv_i) ∗ S1 ∗ S2),
      fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq]; dsimp only; isplit
    · iintro ⟨⟨#Hc, H1⟩, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · { iframe Hc HS1 HS2 }; iframe HC1 HC2
    · iintro ⟨⟨#Hc, HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]
      · isplitr
        · iexact Hc
        · iapply (hEq1 γt q).mpr; iframe HS1 HC1
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

private theorem dqNonZstShrList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, ([∗list] i ↦ pair ∈ pairs,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1) ⊣⊢@{IProp GF}
            Spine ∗ Core q)
  | _, [] => ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact BI.emp_sep.symm⟩
  | k, (x, (u_i, w_i)) :: rest => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ :=
      hs.shrHiPlace_split_timeless (elemPlace ptr elemSz (ringIdx cap head (k + 0))) x w_i u_i
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ :=
      dqNonZstShrList_split_timeless H_T ptr elemSz cap head (k + 1) rest
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_ringPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k rest]
    dsimp only; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []; · { iframe HS1 HS2 }; iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem vecDequeHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hs : HiSync H_T] :
    HiSync (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) where
  sem_sync := br.semSync
  shrRel_sync γt₁ γt₂ q xs ws u := by
    dsimp only [vecDequeHiTyRelWithSem, mkNoSafePtrHiTyRel, vecDequeShrRel]
    cases extractVecDequeFields? u with
    | none => exact .rfl
    | some fields =>
      rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        iintro ⟨%hp, Hlist⟩; isplitr; · { ipureintro; exact hp }
        iapply dqZstShrList_sync H_T γt₁ γt₂ q (xs.zip ws) $$ Hlist
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; exact .rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          isplitr; · { ipureintro; exact hp }
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
          isplitl [Hun]; · iexact Hun
          iapply dqNonZstShrList_sync H_T ptr elemSz cap.toNat head.toNat γt₁ γt₂ q (xs.zip ws) $$ Hlist
  shrRel_split_timeless xs ws u := by
    dsimp only [vecDequeHiTyRelWithSem, mkNoSafePtrHiTyRel, vecDequeShrRel]
    cases extractVecDequeFields? u with
    | none => exact dq_split_timeless_false _ fun _ _ => .rfl
    | some fields =>
      rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        obtain ⟨S, C, hP, hF, hT, hEq⟩ := dqZstShrList_split_timeless H_T (xs.zip ws)
        refine ⟨iprop(⌜VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧ ws.length = xs.length⌝ ∗ S),
          C, inferInstance, hF, hT, fun γt q => ?_⟩
        isplit
        · iintro ⟨%hp, Hlist⟩
          icases (hEq γt q).mp $$ Hlist with ⟨#HS, HC⟩
          isplitl []; · { isplitr; · { ipureintro; exact hp }; iexact HS }; iexact HC
        · iintro ⟨⟨%hp, #HS⟩, HC⟩
          isplitr; · { ipureintro; exact hp }
          iapply (hEq γt q).mpr; iframe HS HC
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          let cond := (VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧ ws.length = xs.length) ∧
            xs = [] ∧ ws = []
          refine ⟨iprop(⌜cond⌝), fun _ => iprop(emp), inferInstance, inferInstance,
            fun _ => inferInstance, fun _ _ => ?_⟩
          isplit
          · iintro ⟨%hp, %hem⟩; isplitr; · { ipureintro; exact ⟨hp, hem⟩ }; itrivial
          · iintro ⟨%hc, _⟩; isplitr; · { ipureintro; exact hc.1 }; ipureintro; exact hc.2
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          cases hprov : ptr.thin_pointer.provenance with
          | none =>
            refine dq_split_timeless_false _ fun _ _ => ?_
            iintro ⟨_, %id, %allocSz, %hal, _⟩
            have h1 := hal.1; rw [hprov] at h1; cases h1
          | some prov =>
            rcases prov with ⟨id, ⟨⟩⟩
            let allocSz : Size := ⟨cap.toNat * elemSz.bytesNat⟩
            obtain ⟨S_el, C_el, hP_el, hF_el, hT_el, hEq_el⟩ :=
              dqNonZstShrList_split_timeless H_T ptr elemSz cap.toNat head.toNat 0 (xs.zip ws)
            let cond : Prop :=
              (VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧ ws.length = xs.length) ∧
              allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) ∧
              SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true
            refine ⟨iprop(⌜cond⌝ ∗ alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗ S_el),
              fun q => iprop(uninitRingSlots T id (.own q) elemSz.bytesNat cap.toNat head.toNat
                xs.length (cap.toNat - xs.length) ∗ C_el q),
              inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
            rw [bigSepL_ringPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1)]
            isplit
            · iintro ⟨%hp, %id', %allocSz', %hal, #Hi, Hun, Hlist⟩
              have hid : id = id' := by have h := hal.1; rw [hprov] at h; cases h; rfl
              subst hid
              have hasz : allocSz = allocSz' := by
                cases allocSz' with | mk r => have h : r = cap.toNat * elemSz.bytesNat := hal.2.1; subst h; rfl
              subst hasz
              icases (hEq_el γt q).mp $$ Hlist with ⟨#HS, HC⟩
              isplitl [Hi]
              · isplitr; · { ipureintro; exact ⟨hp, hal.2.2.1, hal.2.2.2⟩ }; iframe Hi HS
              · dsimp only
                isplitl [Hun]
                · iexact Hun
                · iexact HC
            · iintro ⟨⟨%hc, #Hi, #HS⟩, Hun, HC⟩
              isplitr; · { ipureintro; exact hc.1 }
              iexists id, allocSz; isplitr; · { ipureintro; exact ⟨hprov, rfl, hc.2.1, hc.2.2⟩ }
              isplitr; · iexact Hi
              isplitl [Hun]; · iexact Hun
              iapply (hEq_el γt q).mpr; iframe HS HC
  shrPlace_split_timeless := br.shrPlace_split_timeless

omit [LLBCBaseGS GF] in
private theorem dq_live_place_pts_own_one_excl
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v₁ v₂ : MrValue) (ty : _root_.MiniRust.Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0) :
    live_place_pts T env p (.own 1) v₁ ty -∗
    live_place_pts T env p (.own 1) v₂ ty -∗ (⌜False⌝ : IProp GF) := by
  iintro H1 H2
  icases live_place_pts_decode env p (.own 1) v₁ ty $$ H1 with ⟨%bs1, _, Hraw1, _⟩
  icases live_place_pts_decode env p (.own 1) v₂ ty $$ H2 with ⟨%bs2, _, Hraw2, _⟩
  unfold live_place_pts_raw
  icases Hraw1 with ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hsl1⟩
  icases Hraw2 with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hsl2⟩
  have hid : id1 = id2 := by have a := hp1.2.1; have b := hp2.2.1; rw [a] at b; cases b; rfl
  subst hid
  ihave %heq := alloc_info_agree id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hoff : off1 = off2 := by
    have a : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have b : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at a
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at b
    congr; omega
  subst hoff
  have hbs1 : bs1.length = sz.bytesNat := by
    have h := hp1.2.2.2.1; rw [hlay] at h; cases h; exact hp1.2.2.2.2.2.2
  have hbs2 : bs2.length = sz.bytesNat := by
    have h := hp2.2.2.2.1; rw [hlay] at h; cases h; exact hp2.2.2.2.2.2.2
  cases bs1 with
  | nil => simp at hbs1; omega
  | cons b1 bs1' =>
    cases bs2 with
    | nil => simp at hbs2; omega
    | cons b2 bs2' =>
      icases (live_slice_pts_cons id1 off1 (.own 1) b1 bs1').mp $$ Hsl1 with ⟨Hb1, _⟩
      icases (live_slice_pts_cons id1 off1 (.own 1) b2 bs2').mp $$ Hsl2 with ⟨Hb2, _⟩
      unfold live_byte_pts
      icases Hb1 with ⟨%dk1, %dba1, %dsz1, %dal1, _, _, Hbyte1, _⟩
      icases Hb2 with ⟨%dk2, %dba2, %dsz2, %dal2, _, _, Hbyte2, _⟩
      icombine Hbyte1 Hbyte2 gives ⟨%hv, _⟩
      exact absurd (DFrac.valid_own_op hv) (by decide)

private theorem dqZstOwnList_agree (H_T : HiTyRel T GF Eff pc)
    (hz_ag : ∀ γt a₁ a₂ v₁ v₂, H_T.ownRel γt a₁ v₁ -∗ H_T.ownRel γt a₂ v₂ -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (γt : LLBCThreadId) :
    ∀ (xs₁ xs₂ : List H_T.HiTy), xs₁.length = xs₂.length →
      ([∗list] x_i ∈ xs₁, iprop(∃ v_i mv_i, H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) -∗
      ([∗list] x_i ∈ xs₂, iprop(∃ v_i mv_i, H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x_i v_i)) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | [], [], _ => by iintro _ _; ipureintro; rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | x₁ :: xs₁, x₂ :: xs₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨%v₁, %mv₁, _, _, Ho1⟩, Ht1⟩ ⟨⟨%v₂, %mv₂, _, _, Ho2⟩, Ht2⟩
    ihave %hx := hz_ag γt x₁ x₂ v₁ v₂ $$ Ho1 Ho2
    ihave %htl := dqZstOwnList_agree H_T hz_ag γt xs₁ xs₂ hlen $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

private theorem dqZstShrList_agree (H_T : HiTyRel T GF Eff pc)
    (hz_ag : ∀ γt q₁ q₂ a₁ a₂ w₁ w₂ u₁ u₂,
      H_T.shrRel γt q₁ a₁ w₁ u₁ -∗ H_T.shrRel γt q₂ a₂ w₂ u₂ -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (γt : LLBCThreadId) (q₁ q₂ : Qp) :
    ∀ (xs₁ xs₂ : List H_T.HiTy) (ws₁ ws₂ : List (LLBCVal × H_T.ShrWit)),
      xs₁.length = xs₂.length → ws₁.length = xs₁.length → ws₂.length = xs₂.length →
      ([∗list] pair ∈ xs₁.zip ws₁, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗ H_T.shrRel γt q₁ pair.1 pair.2.2 pair.2.1)) -∗
      ([∗list] pair ∈ xs₂.zip ws₂, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗ H_T.shrRel γt q₂ pair.1 pair.2.2 pair.2.1)) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | [], [], _, _, _, _, _ => by iintro _ _; ipureintro; rfl
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _, [], _, _, hw1, _ => by simp at hw1
  | _, _ :: _, _, [], _, _, hw2 => by simp at hw2
  | x₁ :: xs₁, x₂ :: xs₂, (u₁, w₁) :: ws₁, (u₂, w₂) :: ws₂, hlen, hw1, hw2 => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen hw1 hw2
    rw [List.zip_cons_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨_, Hs1⟩, Ht1⟩ ⟨⟨_, Hs2⟩, Ht2⟩
    ihave %hx := hz_ag γt q₁ q₂ x₁ x₂ w₁ w₂ u₁ u₂ $$ Hs1 Hs2
    ihave %htl := dqZstShrList_agree H_T hz_ag γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ hlen hw1 hw2 $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

private theorem dqNonZstShrList_agree (H_T : HiTyRel T GF Eff pc) (ptr : MrPtr) (elemSz : Size)
    (cap head : Nat)
    (hag : ∀ γt q₁ q₂ p a₁ a₂ w₁ w₂ u₁ u₂,
      H_T.shrHiPlace γt q₁ p a₁ w₁ u₁ -∗ H_T.shrHiPlace γt q₂ p a₂ w₂ u₂ -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (γt : LLBCThreadId) (q₁ q₂ : Qp) :
    ∀ (k : Nat) (xs₁ xs₂ : List H_T.HiTy) (ws₁ ws₂ : List (LLBCVal × H_T.ShrWit)),
      xs₁.length = xs₂.length → ws₁.length = xs₁.length → ws₂.length = xs₂.length →
      ([∗list] i ↦ pair ∈ xs₁.zip ws₁,
        H_T.shrHiPlace γt q₁ (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1) -∗
      ([∗list] i ↦ pair ∈ xs₂.zip ws₂,
        H_T.shrHiPlace γt q₂ (elemPlace ptr elemSz (ringIdx cap head (k + i))) pair.1 pair.2.2 pair.2.1) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | _, [], [], _, _, _, _, _ => by iintro _ _; ipureintro; rfl
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, hw1, _ => by simp at hw1
  | _, _, _ :: _, _, [], _, _, hw2 => by simp at hw2
  | k, x₁ :: xs₁, x₂ :: xs₂, (u₁, w₁) :: ws₁, (u₂, w₂) :: ws₂, hlen, hw1, hw2 => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen hw1 hw2
    rw [List.zip_cons_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_ringPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q₁ p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k (xs₁.zip ws₁),
      bigSepL_ringPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q₂ p' pair.1 pair.2.2 pair.2.1) ptr elemSz cap head k (xs₂.zip ws₂)]
    iintro ⟨Hs1, Ht1⟩ ⟨Hs2, Ht2⟩
    ihave %hx := hag γt q₁ q₂ (elemPlace ptr elemSz (ringIdx cap head (k + 0))) x₁ x₂ w₁ w₂ u₁ u₂ $$ Hs1 Hs2
    ihave %htl := dqNonZstShrList_agree H_T ptr elemSz cap head hag γt q₁ q₂ (k + 1) xs₁ xs₂ ws₁ ws₂
      hlen hw1 hw2 $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

theorem vecDequeHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hag : VecElemAgree H_T elemSz) :
    HiAgree (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) := by
  refine mkNoSafePtrHiTyRel_hiAgree _ _ deqSem br.zeroShareSteps br.noSafePtrs
    (vecDequeOwnRel H_T elemSz elemAl) (vecDequeShrRel H_T elemSz elemAl) _ _ _ _ _ _ _ _
    (vecDropItree H_T) _ ?_ ?_
  · intro γt xs₁ xs₂ v
    unfold vecDequeOwnRel
    cases extractVecDequeFields? v with
    | none => iintro %hf _; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        have hz0 : elemSz.bytesNat = 0 := beq_iff_eq.mp hz
        iintro ⟨%hp1, He1⟩ ⟨%hp2, He2⟩
        have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
        iapply dqZstOwnList_agree H_T (hag.zst_own_agree hz0) γt xs₁ xs₂ hlen $$ He1 He2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hnz : elemSz.bytesNat ≠ 0 := by simpa using hz
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; iintro ⟨_, %h1⟩ ⟨_, %h2⟩; ipureintro; subst h1 h2; rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp1, %id1, %allocSz1, _, _, _, He1⟩ ⟨%hp2, %id2, %allocSz2, _, _, _, He2⟩
          have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
          cases xs₁ with
          | nil =>
            cases xs₂ with
            | nil => ipureintro; rfl
            | cons _ _ => simp at hlen
          | cons x₁ xs₁' =>
            cases xs₂ with
            | nil => simp at hlen
            | cons x₂ xs₂' =>
              rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
              icases He1 with ⟨⟨%v₁, H1⟩, _⟩; icases He2 with ⟨⟨%v₂, H2⟩, _⟩
              let p0 := elemPlace ptr elemSz (ringIdx cap.toNat head.toNat 0)
              icases H_T.hi_load_val_hiPlace γt p0 x₁ v₁ hsized $$ H1 with ⟨%mv₁, Hpt1, _, _⟩
              icases H_T.hi_load_val_hiPlace γt p0 x₂ v₂ hsized $$ H2 with ⟨%mv₂, Hpt2, _, _⟩
              ihave %hf := dq_live_place_pts_own_one_excl pc.env p0 mv₁ mv₂
                H_T.semInterp.resolvedTy.ty elemSz elemAl hlay (Nat.pos_of_ne_zero hnz) $$ Hpt1 Hpt2
              cases hf
  · intro γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ u
    unfold vecDequeShrRel
    cases extractVecDequeFields? u with
    | none => iintro %hf _; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        have hz0 : elemSz.bytesNat = 0 := beq_iff_eq.mp hz
        iintro ⟨⟨%hp1, %hw1⟩, He1⟩ ⟨⟨%hp2, %hw2⟩, He2⟩
        have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
        iapply dqZstShrList_agree H_T (hag.zst_shr_agree hz0) γt q₁ q₂ xs₁ xs₂ ws₁ ws₂
          hlen hw1 hw2 $$ He1 He2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hnz : elemSz.bytesNat ≠ 0 := by simpa using hz
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; iintro ⟨_, %h1, _⟩ ⟨_, %h2, _⟩; ipureintro; subst h1 h2; rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%hp1, %hw1⟩, %id1, %allocSz1, _, _, _, He1⟩
            ⟨⟨%hp2, %hw2⟩, %id2, %allocSz2, _, _, _, He2⟩
          have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
          rw [bigSepL_ringPlace_shift_zero
            (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
              H_T.shrHiPlace γt q₁ p' pair.1 pair.2.2 pair.2.1),
            bigSepL_ringPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt q₂ p' pair.1 pair.2.2 pair.2.1)]
          iapply dqNonZstShrList_agree H_T ptr elemSz cap.toNat head.toNat
            (hag.nonZst_shrHiPlace_agree hnz) γt q₁ q₂ 0 xs₁ xs₂ ws₁ ws₂ hlen hw1 hw2 $$ He1 He2

/-- Extract `PlaceInboundsFor (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) p_d`. -/
theorem placeInboundsFor_vecDequeHiTyRelWithSem
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSz : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSz deqAl))
    (p_d : MrPlace) :
    PlaceInboundsFor (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) p_d =
      iprop(⌜SizedPlaceAddrBounds T p_d deqSz deqAl⌝ ∗
        live_place_inbounds T p_d deqSz) :=
  PlaceInboundsFor_sized (H := vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) hlay_deq

theorem placeInboundsFor_vecDequeHiTyRelWithSem_live
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (deqSem : SemTyInterp T GF pc) (br : VecDequeSemBridge pc deqSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (deqSz : Size) (deqAl : Align)
    (hlay_deq : deqSem.resolvedTy.ty.layout? T = some (.Sized deqSz deqAl))
    (p_d : MrPlace) :
    PlaceInboundsFor (vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) p_d ⊢@{IProp GF}
      live_place_inbounds T p_d deqSz :=
  PlaceInboundsFor_sized_live (H := vecDequeHiTyRelWithSem H_T elemSz elemAl deqSem br hZst) hlay_deq

end VecDequeMarkers

section VecDequeX86_64InstancesAndCarrier

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

instance instHiPureDropVecDequeHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiPureDrop H_T] :
    HiPureDrop (vecDequeHiTyRel H_T elemSz elemAl hZst) :=
  vecDequeHiTyRelWithSem_hiPureDrop H_T elemSz elemAl _ (vecDequeSemBridge_x86_64 pc) hZst

instance instHiSendVecDequeHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiSend H_T] :
    HiSend (vecDequeHiTyRel H_T elemSz elemAl hZst) :=
  vecDequeHiTyRelWithSem_hiSend H_T elemSz elemAl _ (vecDequeSemBridge_x86_64 pc) hZst

instance instHiSyncVecDequeHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiSync H_T] :
    HiSync (vecDequeHiTyRel H_T elemSz elemAl hZst) :=
  vecDequeHiTyRelWithSem_hiSync H_T elemSz elemAl _ (vecDequeSemBridge_x86_64 pc) hZst

theorem vecDequeHiTyRel_hiAgree {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hag : VecElemAgree H_T elemSz) :
    HiAgree (vecDequeHiTyRel H_T elemSz elemAl hZst) :=
  vecDequeHiTyRelWithSem_hiAgree H_T elemSz elemAl _ (vecDequeSemBridge_x86_64 pc) hZst hlay hsized hag

theorem placeInboundsFor_vecDequeHiTyRel {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (p_d : MrPlace) :
    PlaceInboundsFor (vecDequeHiTyRel H_T elemSz elemAl hZst) p_d =
      iprop(⌜SizedPlaceAddrBounds X86_64 p_d ((Target.ptrSize X86_64).mulNat 4) (Target.ptrAlign X86_64)⌝ ∗
        live_place_inbounds X86_64 p_d ((Target.ptrSize X86_64).mulNat 4)) :=
  placeInboundsFor_vecDequeHiTyRelWithSem H_T elemSz elemAl
    (vecDequeSemTyInterp_x86_64 pc) (vecDequeSemBridge_x86_64 pc) hZst
    ((Target.ptrSize X86_64).mulNat 4) (Target.ptrAlign X86_64)
    (vecDequeResolvedTy_wf_x86_64 pc).layout_eq p_d

/-- Recognizer for `alloc::collections::vec_deque::VecDeque` `TypeDecl`s in Charon LLBC crates. -/
def isVecDequeTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.diagnosticItem? == some "VecDeque")
    (Bool.or (Bool.and (isRealAllocItem krate td.itemMeta) (td.itemMeta.shortName == "VecDeque"))
      (td.itemMeta.name == "alloc::collections::vec_deque::VecDeque"))

/-- Extend an `AdtCarrierMap` so every `VecDeque<T, A>` `TypeDeclId` maps to `List T`. -/
def withVecDequeAdtMap (krate : Crate)
    (base : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  fun id argCarriers cs =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      if isVecDequeTypeDecl krate td then some (List (argCarriers.headD Unit))
      else base id argCarriers cs
    | none => base id argCarriers cs

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
/-- Evaluate `evalHiCarrier` on any `VecDeque<T, ...>` ADT symbolic type whose first generic argument
    is `.typeVar 0` and whose `adtMap` maps `deqId` to `List`. -/
theorem evalHiCarrier_vecDeque_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap)
    {deqId : TypeDeclId} {rs : List RegionVar} {ts_rest : List SymTy} {cs : List Int}
    {trs : List SymTraitRef}
    (hnt : 0 < fd.generics.numTypes)
    (hadtDeq : ∀ argCarriers, adtMap deqId argCarriers cs = some (List (argCarriers.headD Unit))) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt deqId rs (.typeVar 0 :: ts_rest) cs trs) adtMap 64 =
      List (tyCarriers ⟨0, hnt⟩) := by
  simp only [evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only
  rw [hadtDeq]
  rw [List.attach_cons, List.map_cons]
  dsimp only [List.headD]
  congr 1
  rw [evalHiCarrierCore.eq_def]
  simp [hnt]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem evalHiCarrier_withVecDequeAdtMap {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (base : AdtCarrierMap)
    {deqId : TypeDeclId} {td : TypeDecl} {rs : List RegionVar} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    (hnt : 0 < fd.generics.numTypes)
    (htd : (krate.typeDecls[deqId]?).join = some td)
    (hisDeq : isVecDequeTypeDecl krate td = true) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt deqId rs (.typeVar 0 :: ts_rest) cs trs) (withVecDequeAdtMap krate base) 64 =
      List (tyCarriers ⟨0, hnt⟩) :=
  evalHiCarrier_vecDeque_adt dicts (withVecDequeAdtMap krate base) hnt fun _ => by
    simp [withVecDequeAdtMap, htd, hisDeq]

end VecDequeX86_64InstancesAndCarrier

section VecDequeGenericBridge

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Element-wise `HiCarrierBridge` compatibility for `VecDeque<T, ...>` (`List.Forall₂`). -/
abbrev VecDequeBridgeRel
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (deqTy elemTy : SymTy) (H_T H_deq : HiTyRel T GF Eff pc)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_deq : env.resolve? deqTy = some H_deq)
    (hcar_deq : ctx.carrier deqTy = List (ctx.carrier elemTy))
    (hHi_deq : H_deq.HiTy = List H_T.HiTy) : Prop :=
  VecBridgeRel env ctx bridge deqTy elemTy H_T H_deq hres_T hres_deq hcar_deq hHi_deq

/-- `SymEraseCompat` for Charon `0.1.341` clause-carrying `VecDeque<T0, Global>` (`Cl = 5`),
    enabling `&VecDeque`, `&mut VecDeque`, and `core::mem::swap::<VecDeque<...>>`. -/
theorem symEraseCompat_vecDeque
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (deqTy : SymTy) (H_deq : HiTyRel T GF Eff pc)
    (hres : env.resolve? deqTy = some H_deq)
    (huniq : ∀ τ' : SymTy, τ'.hasBorrows = false → τ'.eraseSlotTy = deqTy.eraseSlotTy → τ' = deqTy) :
    SymEraseCompat env ctx bridge deqTy H_deq :=
  symEraseCompat_of_unique env ctx bridge deqTy H_deq hres fun τ' her hb => huniq τ' hb her

end VecDequeGenericBridge

/-! ## Section 5: Resourceful Ring-Buffer Heap Transition Theorems (`new`, `with_capacity`, `is_empty`, `push_back`, `push_front`, `pop_front`, `pop_back`, & Dealloc Reassembly) -/

section RingBufferHeapTransitions

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Extract `VecDequeHeaderPure` and `(len == 0) = xs.isEmpty` from `vecDequeOwnRel` while keeping ownership. -/
theorem vecDequeOwnRel_extract_header (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    vecDequeOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap head len : Int),
        ⌜extractVecDequeFields? v = some (ptr, cap, head, len) ∧
          VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧
          decide (len = 0) = xs.isEmpty⌝ ∗
        vecDequeOwnRel H_T elemSz elemAl γt xs v := by
  unfold vecDequeOwnRel
  cases hex : extractVecDequeFields? v with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
    iintro ⟨%hp, Hbody⟩
    have hemp : decide (len = 0) = xs.isEmpty := by
      rw [hp.1]
      cases xs with
      | nil => rfl
      | cons _ tl =>
        simp only [List.length_cons, List.isEmpty_cons, Int.ofNat_eq_natCast]
        exact decide_eq_false (by omega)
    iexists ptr, cap, head, len
    isplitr
    · ipureintro; exact ⟨rfl, hp, hemp⟩
    · isplitr; · { ipureintro; exact hp }; iexact Hbody

/-- Extract `VecDequeHeaderPure` and `decide (len = 0) = xs.isEmpty` from `vecDequeShrRel` (`VecDeque::is_empty(&self)`). -/
theorem vecDequeShrRel_extract_isEmpty (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u : LLBCVal) :
    vecDequeShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap head len : Int),
        ⌜extractVecDequeFields? u = some (ptr, cap, head, len) ∧
          VecDequeHeaderPure T elemSz elemAl ptr cap head len xs.length ∧
          decide (len = 0) = xs.isEmpty⌝ ∗
        vecDequeShrRel H_T elemSz elemAl γt q xs ws u := by
  unfold vecDequeShrRel
  cases hex : extractVecDequeFields? u with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, head, len⟩; dsimp only
    iintro ⟨%hp, Hbody⟩
    have hemp : decide (len = 0) = xs.isEmpty := by
      rw [hp.1.1]
      cases xs with
      | nil => rfl
      | cons _ tl =>
        simp only [List.length_cons, List.isEmpty_cons, Int.ofNat_eq_natCast]
        exact decide_eq_false (by omega)
    iexists ptr, cap, head, len
    isplitr
    · ipureintro; exact ⟨rfl, hp.1, hemp⟩
    · isplitr; · { ipureintro; exact hp }; iexact Hbody

/-- Construct `vecDequeOwnRel ... [] v` (`VecDeque::new()`) from any dangling aligned pointer
    with `cap = 0, head = 0, len = 0` and zero heap allocation. -/
theorem vecDequeOwnRel_new_empty (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (v : LLBCVal) (ptr : MrPtr)
    (hex : extractVecDequeFields? v = some (ptr, 0, 0, 0))
    (hrep0 : (IntType.usizeTy T).canRepresent 0 = true)
    (haddr : 0 < ptr.thin_pointer.addr) (hmeta : ptr.metadata = none)
    (hvalAl : IsValidVecAlign elemAl.bytes)
    (hal : elemAl.isAligned ptr.thin_pointer.addr = true) :
    ⊢@{IProp GF} vecDequeOwnRel H_T elemSz elemAl γt [] v := by
  unfold vecDequeOwnRel; rw [hex]; dsimp only
  have hp : VecDequeHeaderPure T elemSz elemAl ptr 0 0 0 0 := by
    refine ⟨rfl, by omega, by omega, hrep0, hrep0, hrep0, ?_, haddr, hmeta, hvalAl, hal⟩
    by_cases hz : elemSz.bytesNat == 0 <;> simp [hz]
  isplitr; · ipureintro; exact hp
  by_cases hz : elemSz.bytesNat == 0
  · simp only [hz, ↓reduceIte, BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [hz, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial

/-- Construct `vecDequeOwnRel ... [] v` (`VecDeque::with_capacity(cap)` for non-ZST `cap > 0`)
    from a freshly allocated heap buffer `alloc_info ∗ liveSlicePtsUninit`. -/
theorem vecDequeOwnRel_with_capacity_alloc (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (v : LLBCVal)
    (ptr : MrPtr) (cap : Int) (id : AllocId) (allocSz : Size)
    (hex : extractVecDequeFields? v = some (ptr, cap, 0, 0))
    (hcap_pos : 0 < cap)
    (hrep0 : (IntType.usizeTy T).canRepresent 0 = true)
    (hrepCap : (IntType.usizeTy T).canRepresent cap = true)
    (haddr : 0 < ptr.thin_pointer.addr) (hmeta : ptr.metadata = none)
    (hvalAl : IsValidVecAlign elemAl.bytes)
    (hal : elemAl.isAligned ptr.thin_pointer.addr = true)
    (halloc : VecAllocPure T elemSz elemAl ptr cap id allocSz) :
    alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      liveSlicePtsUninit T id Size.ZERO (.own 1) (cap.toNat * elemSz.bytesNat) ⊢@{IProp GF}
      vecDequeOwnRel H_T elemSz elemAl γt [] v := by
  unfold vecDequeOwnRel; rw [hex]; dsimp only
  have hcap_ne : (cap == 0) = false := beq_false_of_ne (by omega)
  simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte]
  have hp : VecDequeHeaderPure T elemSz elemAl ptr cap 0 0 0 := by
    refine ⟨rfl, by omega, by omega, hrep0, hrep0, hrepCap, ?_, haddr, hmeta, hvalAl, hal⟩
    simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcap_pos, by omega⟩
  iintro ⟨#Hi, Hsl⟩
  isplitr; · ipureintro; exact hp
  iexists id, allocSz
  isplitr; · ipureintro; exact halloc
  isplitr; · iexact Hi
  isplitl [Hsl]
  · dsimp only [List.length_nil, Nat.sub_zero]
    have hhead_lt : (0 : Int).toNat < cap.toNat := by omega
    iapply (liveSlicePtsUninit_full_iff_uninitRingSlots id (.own 1) elemSz.bytesNat hhead_lt).mp
    iexact Hsl
  · rw [BigSepL.bigSepL_nil.to_eq]; itrivial

/-- In-place `VecDeque::push_back` transition (`xs.length < cap.toNat`, non-ZST):
    claims the uninitialized ring slot at `ringIdx cap.toNat head.toNat xs.length` and yields
    a magic wand reassembling `vecDequeOwnRel ... (xs ++ [x]) v'` once `x` is written there. -/
theorem vecDequeOwnRel_push_back_inPlace (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (v v' : LLBCVal) (ptr : MrPtr) (cap head len : Int)
    (hex : extractVecDequeFields? v = some (ptr, cap, head, len))
    (hex' : extractVecDequeFields? v' = some (ptr, cap, head, Int.ofNat (xs.length + 1)))
    (hlt_cap : xs.length < cap.toNat)
    (hrepNext : (IntType.usizeTy T).canRepresent (Int.ofNat (xs.length + 1)) = true) :
    vecDequeOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ (id : AllocId) (allocSz : Size),
        ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
        alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        liveSlicePtsUninit T id ⟨ringIdx cap.toNat head.toNat xs.length * elemSz.bytesNat⟩
          (.own 1) elemSz.bytesNat ∗
        ((∃ v_x : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat xs.length)) x v_x) -∗
          vecDequeOwnRel H_T elemSz elemAl γt (xs ++ [x]) v') := by
  unfold vecDequeOwnRel; rw [hex, hex']; dsimp only
  have hcap_pos : 0 < cap := by omega
  have hcap_ne : (cap == 0) = false := beq_false_of_ne (by omega)
  simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
  have hrem_eq : cap.toNat - xs.length = (cap.toNat - (xs.length + 1)) + 1 := by omega
  rw [hrem_eq]
  icases (uninitRingSlots_pop_first id (.own 1) elemSz.bytesNat cap.toNat head.toNat
    xs.length (cap.toNat - (xs.length + 1))).mp $$ Hun with ⟨Hslot, Hun_rest⟩
  iexists id, allocSz
  isplitr; · ipureintro; exact hal
  isplitr; · iexact Hi
  isplitl [Hslot]; · iexact Hslot
  iintro Hx
  have hp' : VecDequeHeaderPure T elemSz elemAl ptr cap head (Int.ofNat (xs.length + 1)) (xs ++ [x]).length := by
    have hhead_lt : head < cap := by
      have hsub := hp.2.2.2.2.2.2.1
      simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte] at hsub
      exact hsub.1
    refine ⟨by simp, hp.2.1, hp.2.2.1, hp.2.2.2.1, hrepNext, hp.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2⟩
    simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    exact ⟨hhead_lt, by omega⟩
  isplitr; · ipureintro; exact hp'
  iexists id, allocSz
  isplitr; · ipureintro; exact hal
  isplitr; · iexact Hi
  isplitl [Hun_rest]
  · rw [List.length_append, List.length_singleton]; iexact Hun_rest
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Helems]; · iexact Helems
    rw [BigSepL.bigSepL_singleton.to_eq, Nat.zero_add]
    iexact Hx

private theorem dq_ownList_ringDec_shift (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) {cap head : Nat} (hcap : 0 < cap) (hhead : head < cap)
    (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap head i)) x_i v_i)) =
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap (ringDec cap head) (i + 1))) x_i v_i)) := by
  apply BigSepL.bigSepL_eq; intro i x_i _
  rw [ringIdx_ringDec_succ hcap hhead i]

/-- In-place `VecDeque::push_front` transition (`xs.length < cap.toNat`, non-ZST):
    claims the last uninitialized ring slot at `ringDec cap.toNat head.toNat = (head + cap - 1) % cap`
    and yields a magic wand reassembling `vecDequeOwnRel ... (x :: xs) v'` at
    `head' = Int.ofNat (ringDec cap.toNat head.toNat)`. -/
theorem vecDequeOwnRel_push_front_inPlace (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (xs : List H_T.HiTy) (x : H_T.HiTy)
    (v v' : LLBCVal) (ptr : MrPtr) (cap head len : Int)
    (hex : extractVecDequeFields? v = some (ptr, cap, head, len))
    (hex' : extractVecDequeFields? v' =
      some (ptr, cap, Int.ofNat (ringDec cap.toNat head.toNat), Int.ofNat (xs.length + 1)))
    (hlt_cap : xs.length < cap.toNat)
    (hrepHead' : (IntType.usizeTy T).canRepresent (Int.ofNat (ringDec cap.toNat head.toNat)) = true)
    (hrepNext : (IntType.usizeTy T).canRepresent (Int.ofNat (xs.length + 1)) = true) :
    vecDequeOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ (id : AllocId) (allocSz : Size),
        ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
        alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        liveSlicePtsUninit T id ⟨ringDec cap.toNat head.toNat * elemSz.bytesNat⟩
          (.own 1) elemSz.bytesNat ∗
        ((∃ v_x : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (ringDec cap.toNat head.toNat)) x v_x) -∗
          vecDequeOwnRel H_T elemSz elemAl γt (x :: xs) v') := by
  unfold vecDequeOwnRel; rw [hex, hex']; dsimp only
  have hcap_nat : 0 < cap.toNat := by omega
  have hcap_ne : (cap == 0) = false := beq_false_of_ne (by omega)
  simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
  have hhead_lt : head < cap := by
    have hsub := hp.2.2.2.2.2.2.1
    simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte] at hsub
    exact hsub.1
  have hhead_nat : head.toNat < cap.toNat := by
    have hge0 := hp.2.2.1; omega
  have hrem_eq : cap.toNat - xs.length = (cap.toNat - (xs.length + 1)) + 1 := by omega
  rw [hrem_eq]
  icases (uninitRingSlots_pop_last id (.own 1) elemSz.bytesNat cap.toNat head.toNat
    xs.length (cap.toNat - (xs.length + 1))).mp $$ Hun with ⟨Hun_rest, Hslot⟩
  have hlast_idx : ringIdx cap.toNat head.toNat (xs.length + (cap.toNat - (xs.length + 1))) =
      ringDec cap.toNat head.toNat := by
    rw [show xs.length + (cap.toNat - (xs.length + 1)) = cap.toNat - 1 by omega]
    exact ringIdx_last_eq_ringDec hcap_nat
  rw [hlast_idx]
  iexists id, allocSz
  isplitr; · ipureintro; exact hal
  isplitr; · iexact Hi
  isplitl [Hslot]; · iexact Hslot
  iintro Hx
  let head'_nat := ringDec cap.toNat head.toNat
  have hhead'_lt_nat : head'_nat < cap.toNat := ringDec_lt hcap_nat head.toNat
  have hp' : VecDequeHeaderPure T elemSz elemAl ptr cap (Int.ofNat head'_nat)
      (Int.ofNat (xs.length + 1)) (x :: xs).length := by
    refine ⟨rfl, hp.2.1, Int.natCast_nonneg _, hrepHead', hrepNext, hp.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2⟩
    simp only [beq_false_of_ne hnz, hcap_ne, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    exact ⟨by omega, by omega⟩
  isplitr; · ipureintro; exact hp'
  iexists id, allocSz
  isplitr; · ipureintro; exact hal
  isplitr; · iexact Hi
  have htoNat_eq : (Int.ofNat head'_nat).toNat = head'_nat := by
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
  rw [htoNat_eq]
  isplitl [Hun_rest]
  · dsimp only [List.length_cons]
    rw [uninitRingSlots_ringDec_shift id (.own 1) elemSz.bytesNat hcap_nat hhead_nat
      xs.length (cap.toNat - (xs.length + 1))]
    iexact Hun_rest
  · rw [BigSepL.bigSepL_cons.to_eq, ringIdx_ringDec_zero hcap_nat,
      ← dq_ownList_ringDec_shift H_T γt ptr elemSz hcap_nat hhead_nat xs]
    iframe Hx Helems

private theorem dq_ownList_ringInc_shift (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (cap head : Nat) (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap head (i + 1))) x_i v_i)) =
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap (ringInc cap head) i)) x_i v_i)) := by
  apply BigSepL.bigSepL_eq; intro i x_i _
  rw [ringIdx_ringInc_offset i]

/-- `VecDeque::pop_front` transition (`xs = x :: rest`, non-ZST):
    extracts `H_T.ownHiPlace` at `elemPlace ptr elemSz head.toNat` and yields a magic wand
    turning the vacated uninit slot `liveSlicePtsUninit` at `head.toNat` into
    `vecDequeOwnRel ... rest v'` with `head' = Int.ofNat (ringInc cap.toNat head.toNat)`. -/
theorem vecDequeOwnRel_pop_front_step (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (x : H_T.HiTy) (rest : List H_T.HiTy)
    (v v' : LLBCVal) (ptr : MrPtr) (cap head len : Int)
    (hex : extractVecDequeFields? v = some (ptr, cap, head, len))
    (hex' : extractVecDequeFields? v' =
      some (ptr, cap, Int.ofNat (ringInc cap.toNat head.toNat), Int.ofNat rest.length))
    (hrepHead' : (IntType.usizeTy T).canRepresent (Int.ofNat (ringInc cap.toNat head.toNat)) = true)
    (hrepRest : (IntType.usizeTy T).canRepresent (Int.ofNat rest.length) = true) :
    vecDequeOwnRel H_T elemSz elemAl γt (x :: rest) v ⊢@{IProp GF}
      ∃ (id : AllocId) (allocSz : Size) (v_x : LLBCVal),
        ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz ∧ 0 < cap ∧ head.toNat < cap.toNat⌝ ∗
        alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        H_T.ownHiPlace γt (elemPlace ptr elemSz head.toNat) x v_x ∗
        (liveSlicePtsUninit T id ⟨head.toNat * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat -∗
          vecDequeOwnRel H_T elemSz elemAl γt rest v') := by
  unfold vecDequeOwnRel; rw [hex, hex']; dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  by_cases hcap0 : cap == 0
  · simp only [hcap0, ↓reduceIte]; iintro ⟨_, %hbad⟩; cases hbad
  · simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
    have hsub := hp.2.2.2.2.2.2.1
    simp only [beq_false_of_ne hnz, hcap0, Bool.false_eq_true, ↓reduceIte] at hsub
    have hcap_pos : 0 < cap := by
      have hge := hp.2.1
      have hne : cap ≠ 0 := by simpa using hcap0
      omega
    have hcap_nat : 0 < cap.toNat := by omega
    have hhead_nat : head.toNat < cap.toNat := by have hge := hp.2.2.1; have hlt := hsub.1; omega
    have hlen_le : rest.length + 1 ≤ cap.toNat := by
      have h1 := hp.1; have h2 := hsub.2; simp only [List.length_cons, Int.ofNat_eq_natCast] at h1; omega
    rw [BigSepL.bigSepL_cons.to_eq, ringIdx_zero_offset hhead_nat,
      dq_ownList_ringInc_shift H_T γt ptr elemSz cap.toNat head.toNat rest]
    icases Helems with ⟨⟨%v_x, Hx⟩, Hrest⟩
    iexists id, allocSz, v_x
    isplitr; · ipureintro; exact ⟨hal, hcap_pos, hhead_nat⟩
    isplitr; · iexact Hi
    isplitl [Hx]; · iexact Hx
    iintro Hvac
    let head'_nat := ringInc cap.toNat head.toNat
    have hhead'_lt : head'_nat < cap.toNat := ringInc_lt hcap_nat head.toNat
    have hp' : VecDequeHeaderPure T elemSz elemAl ptr cap (Int.ofNat head'_nat)
        (Int.ofNat rest.length) rest.length := by
      refine ⟨rfl, hp.2.1, Int.natCast_nonneg _, hrepHead', hrepRest, hp.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2⟩
      simp only [beq_false_of_ne hnz, hcap0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      exact ⟨by omega, by omega⟩
    isplitr; · ipureintro; exact hp'
    iexists id, allocSz
    isplitr; · ipureintro; exact hal
    isplitr; · iexact Hi
    have htoNat_eq : (Int.ofNat head'_nat).toNat = head'_nat := by
      simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    rw [htoNat_eq]
    isplitl [Hun Hvac]
    · have hrem_eq : cap.toNat - rest.length = (cap.toNat - (rest.length + 1)) + 1 := by omega
      rw [hrem_eq]
      iapply (uninitRingSlots_pop_last id (.own 1) elemSz.bytesNat cap.toNat head'_nat
        rest.length (cap.toNat - (rest.length + 1))).mpr
      isplitl [Hun]
      · rw [uninitRingSlots_ringInc_shift id (.own 1) elemSz.bytesNat cap.toNat head.toNat
          rest.length (cap.toNat - (rest.length + 1))]
        iexact Hun
      · have hlast : ringIdx cap.toNat head'_nat (rest.length + (cap.toNat - (rest.length + 1))) =
            head.toNat := by
          rw [show rest.length + (cap.toNat - (rest.length + 1)) = cap.toNat - 1 by omega]
          exact ringIdx_ringInc_last hcap_nat hhead_nat
        rw [hlast]; iexact Hvac
    · iexact Hrest

/-- `VecDeque::pop_back` transition (`xs = init ++ [x]`, non-ZST):
    extracts `H_T.ownHiPlace` at `elemPlace ptr elemSz (ringIdx cap.toNat head.toNat init.length)`
    and yields a magic wand turning the vacated uninit slot into `vecDequeOwnRel ... init v'`. -/
theorem vecDequeOwnRel_pop_back_step (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (init : List H_T.HiTy) (x : H_T.HiTy)
    (v v' : LLBCVal) (ptr : MrPtr) (cap head len : Int)
    (hex : extractVecDequeFields? v = some (ptr, cap, head, len))
    (hex' : extractVecDequeFields? v' = some (ptr, cap, head, Int.ofNat init.length))
    (hrepInit : (IntType.usizeTy T).canRepresent (Int.ofNat init.length) = true) :
    vecDequeOwnRel H_T elemSz elemAl γt (init ++ [x]) v ⊢@{IProp GF}
      ∃ (id : AllocId) (allocSz : Size) (v_x : LLBCVal),
        ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz ∧ 0 < cap⌝ ∗
        alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat init.length)) x v_x ∗
        (liveSlicePtsUninit T id ⟨ringIdx cap.toNat head.toNat init.length * elemSz.bytesNat⟩
            (.own 1) elemSz.bytesNat -∗
          vecDequeOwnRel H_T elemSz elemAl γt init v') := by
  unfold vecDequeOwnRel; rw [hex, hex']; dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
  by_cases hcap0 : cap == 0
  · simp only [hcap0, ↓reduceIte]; iintro ⟨_, %hbad⟩
    have : (init ++ [x]).length = 0 := by rw [hbad]; rfl
    simp at this
  · simp only [hcap0, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
    have hsub := hp.2.2.2.2.2.2.1
    simp only [beq_false_of_ne hnz, hcap0, Bool.false_eq_true, ↓reduceIte] at hsub
    have hcap_pos : 0 < cap := by
      have hge := hp.2.1
      have hne : cap ≠ 0 := by simpa using hcap0
      omega
    have hlen_le : init.length + 1 ≤ cap.toNat := by
      have h1 := hp.1; have h2 := hsub.2
      simp only [List.length_append, List.length_singleton, Int.ofNat_eq_natCast] at h1
      omega
    icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Helems with ⟨Hinit, Hlast⟩
    have hlast_ent :
        ([∗list] k ↦ y ∈ [x], iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat (k + init.length))) y v_i)) ⊢@{IProp GF}
        ∃ v_x : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (ringIdx cap.toNat head.toNat init.length)) x v_x := by
      rw [BigSepL.bigSepL_singleton.to_eq, Nat.zero_add]
    icases hlast_ent $$ Hlast with ⟨%v_x, Hx⟩
    iexists id, allocSz, v_x
    isplitr; · ipureintro; exact ⟨hal, hcap_pos⟩
    isplitr; · iexact Hi
    isplitl [Hx]; · iexact Hx
    iintro Hvac
    have hp' : VecDequeHeaderPure T elemSz elemAl ptr cap head (Int.ofNat init.length) init.length := by
      refine ⟨rfl, hp.2.1, hp.2.2.1, hp.2.2.2.1, hrepInit, hp.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2⟩
      simp only [beq_false_of_ne hnz, hcap0, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
      exact ⟨hsub.1, by omega⟩
    isplitr; · ipureintro; exact hp'
    iexists id, allocSz
    isplitr; · ipureintro; exact hal
    isplitr; · iexact Hi
    isplitl [Hun Hvac]
    · have hrem_eq : cap.toNat - init.length = (cap.toNat - (init.length + 1)) + 1 := by omega
      rw [hrem_eq]
      iapply (uninitRingSlots_pop_first id (.own 1) elemSz.bytesNat cap.toNat head.toNat
        init.length (cap.toNat - (init.length + 1))).mpr
      isplitl [Hvac]; · iexact Hvac
      have hun_eq :
          uninitRingSlots T (GF := GF) id (.own 1) elemSz.bytesNat cap.toNat head.toNat (init ++ [x]).length
            (cap.toNat - (init ++ [x]).length) =
          uninitRingSlots T (GF := GF) id (.own 1) elemSz.bytesNat cap.toNat head.toNat (init.length + 1)
            (cap.toNat - (init.length + 1)) := by
        simp
      rw [← hun_eq]; iexact Hun
    · iexact Hinit

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Reassemble all `cap` uninitialized ring slots (`0 .. len - 1` vacated from dropped/moved elements
    plus `len .. cap - 1` trailing uninit slots) back into a single contiguous
    `liveSlicePtsUninit T id Size.ZERO (.own 1) (cap * elemSz.bytesNat)` ready for `deallocate`
    (used by both buffer growth/reallocation and `<VecDeque<T, A> as Destruct>::DropGlue`). -/
theorem vecDeque_reassemble_full_uninit (id : AllocId) (elemSz : Size)
    {cap head len : Nat} (hhead : head < cap) (hlen : len ≤ cap) :
    uninitRingSlots T id (.own 1) elemSz.bytesNat cap head 0 len ∗
      uninitRingSlots T id (.own 1) elemSz.bytesNat cap head len (cap - len) ⊢@{IProp GF}
      liveSlicePtsUninit T id Size.ZERO (.own 1) (cap * elemSz.bytesNat) := by
  iintro ⟨H1, H2⟩
  iapply (liveSlicePtsUninit_full_iff_uninitRingSlots id (.own 1) elemSz.bytesNat hhead).mpr
  have hsp := (uninitRingSlots_split_at (T := T) (GF := GF) id (.own 1) elemSz.bytesNat
    cap head 0 len (cap - len)).mpr
  rw [Nat.zero_add, show len + (cap - len) = cap by omega] at hsp
  iapply hsp; iframe H1 H2

end RingBufferHeapTransitions

/-! ## Section 6: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section VecDequeHiRelCanaries

private example : ringIdx 8 6 5 = 3 ∧ ringDec 8 0 = 7 ∧ ringInc 8 7 = 0 := by decide

private example {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) [HiPureDrop H_T] [HiSend H_T] [HiSync H_T]
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    let H_deq := vecDequeHiTyRel H_T elemSz elemAl hZst
    H_deq.semInterp.resolvedTy.pointee.layout.isSized = true ∧
    HiPureDrop H_deq ∧ HiSend H_deq ∧ HiSync H_deq :=
  ⟨rfl, inferInstance, inferInstance, inferInstance⟩

end VecDequeHiRelCanaries

end Aeneas.Stdlib
