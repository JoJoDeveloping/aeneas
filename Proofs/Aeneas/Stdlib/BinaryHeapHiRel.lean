/-
  Wave-6A Shared AoC Standard Library Specifications: Layer-2 `BinaryHeap<T, Global> ↔ List H_T.HiTy`
  Max-Heap / Canonical Max-Sorted Refinement (`Aeneas.Stdlib.BinaryHeapHiRel`, `M85c`, Part 1).

  Models `alloc::collections::binary_heap::BinaryHeap<T, Global>` (`TD[10]` in `Aoc2024Day09`,
  `Struct { data: Vec<T, A> }`) logically as a canonical max-sorted `xs : List H_T.HiTy`
  (where `xs.head?` is the maximum element under `cmp`, i.e., minimum `usize` when
  `T = Reverse<usize>`) backed in memory by `data : Vec<T, Global>` holding `rawItems : List H_T.HiTy`
  satisfying `IsMaxHeap cmp rawItems ∧ rawItems.Perm xs ∧ IsMaxSorted cmp xs`:
  - **Section 1**: Total-order max-sorted list algebra (`IsMaxSorted`, `listInsertMaxBy`,
      `listInsertMaxByM`, permutation uniqueness `isMaxSorted_eq_of_perm`, and `Reverse<usize>`
      `Aoc2024Day09.HeapMinSorted` / `insertAsc` specializations) + binary array max-heap invariant
      (`IsMaxHeap`, `isMaxHeap_root_ge_all`, `isMaxHeap_head?_eq_of_perm_isMaxSorted`,
      fuel-structural `heapSiftUp` / `heapPushRaw` and `isMaxHeap_of_isMaxSorted`).
  - **Section 2**: `extractBinaryHeapVec?` (supporting Charon `0.1.341` 1-field `.tuple [v_vec]`
      `BinaryHeap { data }` values as well as unwrapped `Vec` tuples), `binaryHeapOwnRel` &
      `binaryHeapShrRel`, fractionality, and `BinaryHeap { data: Vec::new() }` const/aggregate
      empty-model bridge (`vecOwnRel_nil_to_binaryHeapOwnRel_tuple1` / `_flat`).
  - **Section 3**: `BinaryHeapSemBridge` (including `binaryHeapSemBridge_of_tupleSemBridge` for
      Charon `0.1.341` `κ.ShareStepsZero` 1-field struct `SemTyInterp`s and canonical 24-byte
      `binaryHeapSemTyInterp_x86_64`), `binaryHeapHiTyRelWithSem` / `binaryHeapHiTyRelNonZst` /
      `binaryHeapHiTyRel` (`shareSteps = 0`, `unshareSteps = 0`, `isSized = true`).
  - **Section 4**: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, `PlaceInboundsFor`,
      `isBinaryHeapTypeDecl`, `adtMapWithBinaryHeap`, `evalHiCarrier_binaryHeap_adt`,
      `BinaryHeapBridgeRel`, and `SymEraseCompat` (supporting Charon `0.1.341` `BinaryHeap<T0, T1>`
      with `Cl = 5` trait clauses).
  - **Section 5**: Resourceful separation-logic heap transition bridges (`peek` element-0 shared
      borrow accessor + restoration wand, `pop`, `push`, and `Vec` unwrap for `DropGlue`).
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

/-! ## Section 1: Max-Sorted List Algebra, `Reverse<usize>` Bridge, & Binary Array `IsMaxHeap` -/

section MaxSortedAndHeapAlgebra

/-- Under `LawfulTotalOrd cmp`, `cmp a b ≠ .lt` is reflexive (`cmp a a = .eq ≠ .lt`). -/
theorem LawfulTotalOrd.not_lt_refl {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) (a : A) : cmp a a ≠ .lt := by
  rw [h.refl a]; decide

/-- Under `LawfulTotalOrd cmp`, `cmp a b ≠ .lt` and `cmp b a ≠ .lt` imply `a = b`. -/
theorem LawfulTotalOrd.antisymm_not_lt {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {a b : A}
    (hab : cmp a b ≠ .lt) (hba : cmp b a ≠ .lt) : a = b := by
  rw [h.flip_eq a b] at hba
  cases hcab : cmp a b with
  | lt => exact absurd hcab hab
  | eq => exact (h.eq_iff a b).mp hcab
  | gt => rw [hcab] at hba; exact absurd rfl hba

/-- Under `LawfulTotalOrd cmp`, `cmp a b = .lt` implies `cmp b a ≠ .lt` (`cmp b a = .gt`). -/
theorem LawfulTotalOrd.not_lt_of_lt {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {a b : A} (hab : cmp a b = .lt) : cmp b a ≠ .lt := by
  rw [h.flip_eq a b, hab]; decide

/-- Under `LawfulTotalOrd cmp`, `cmp · · ≠ .lt` (`≥`) is transitive. -/
theorem LawfulTotalOrd.not_lt_trans {A : Type} {cmp : A → A → Ordering}
    (h : LawfulTotalOrd cmp) {a b c : A}
    (hab : cmp a b ≠ .lt) (hbc : cmp b c ≠ .lt) : cmp a c ≠ .lt := by
  intro hac
  cases hcab : cmp a b with
  | lt => exact hab hcab
  | eq =>
    have heq : a = b := (h.eq_iff a b).mp hcab
    subst heq; exact hbc hac
  | gt =>
    have hba : cmp b a = .lt := by rw [h.flip_eq a b, hcab]; rfl
    exact hbc (h.trans_lt b a c hba hac)

/-- Canonical descending (max-first) sortedness predicate for `BinaryHeap<T, Global>`'s logical
    list model: every element is `≥` (`cmp a b ≠ .lt`) all subsequent elements. -/
def IsMaxSorted {A : Type} (cmp : A → A → Ordering) (xs : List A) : Prop :=
  List.Pairwise (fun a b => cmp a b ≠ .lt) xs

@[simp] theorem isMaxSorted_nil {A : Type} (cmp : A → A → Ordering) :
    IsMaxSorted cmp [] :=
  List.Pairwise.nil

theorem isMaxSorted_singleton {A : Type} (cmp : A → A → Ordering) (x : A) :
    IsMaxSorted cmp [x] :=
  List.pairwise_singleton _ x

theorem isMaxSorted_cons_iff {A : Type} {cmp : A → A → Ordering} {x : A} {xs : List A} :
    IsMaxSorted cmp (x :: xs) ↔ (∀ y ∈ xs, cmp x y ≠ .lt) ∧ IsMaxSorted cmp xs :=
  List.pairwise_cons

/-- The head `hd` of a non-empty `IsMaxSorted` list is `≥` every element in `hd :: rest`,
    and the tail `rest` remains `IsMaxSorted`. -/
theorem isMaxSorted_head_max {A : Type} {cmp : A → A → Ordering} (hlaw : LawfulTotalOrd cmp)
    {hd : A} {rest : List A} (hs : IsMaxSorted cmp (hd :: rest)) :
    (∀ y ∈ hd :: rest, cmp hd y ≠ .lt) ∧ IsMaxSorted cmp rest := by
  rw [isMaxSorted_cons_iff] at hs
  refine ⟨fun y hy => ?_, hs.2⟩
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact hlaw.not_lt_refl y
  · exact hs.1 y hmem

/-- Canonical uniqueness: under `LawfulTotalOrd cmp`, any two `IsMaxSorted` lists that are
    permutations of each other are equal (`xs₁ = xs₂`). -/
theorem isMaxSorted_eq_of_perm {A : Type} {cmp : A → A → Ordering} (hlaw : LawfulTotalOrd cmp) :
    ∀ {xs₁ xs₂ : List A}, IsMaxSorted cmp xs₁ → IsMaxSorted cmp xs₂ → xs₁.Perm xs₂ → xs₁ = xs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => nomatch hp.nil_eq
  | _ :: _, [], _, _, hp => nomatch hp.eq_nil
  | x :: xs₁, y :: xs₂, hs₁, hs₂, hp => by
    have ⟨hmax₁, htail₁⟩ := isMaxSorted_head_max hlaw hs₁
    have ⟨hmax₂, htail₂⟩ := isMaxSorted_head_max hlaw hs₂
    have hy_in₁ : y ∈ x :: xs₁ := hp.symm.subset (.head _)
    have hx_in₂ : x ∈ y :: xs₂ := hp.subset (.head _)
    have hxy : x = y := hlaw.antisymm_not_lt (hmax₁ y hy_in₁) (hmax₂ x hx_in₂)
    subst hxy
    exact congrArg (x :: ·) (isMaxSorted_eq_of_perm hlaw htail₁ htail₂ hp.cons_inv)

/-- Pure descending insertion into a max-sorted list (matching `AocStd.insertDescM` 1-to-1). -/
def listInsertMaxBy {A : Type} (cmp : A → A → Ordering) (x : A) : List A → List A
  | [] => [x]
  | y :: ys =>
    match cmp x y with
    | .lt => y :: listInsertMaxBy cmp x ys
    | _   => x :: y :: ys

/-- Effectful `ITree` descending insertion using `ord : CoreOrdMethods Eff A`
    (matching `AocStd.insertDescM` 1-to-1). -/
def listInsertMaxByM {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (ord : CoreOrdMethods Eff A) (x : A) :
    List A → _root_.ITree.ITree (termE ⊕ₑ Eff) (List A)
  | [] => Pure.pure [x]
  | y :: ys =>
    ord.cmpItree x y >>= fun o =>
      match o with
      | .lt => listInsertMaxByM ord x ys >>= fun ys' => Pure.pure (y :: ys')
      | _   => Pure.pure (x :: y :: ys)

@[simp] theorem listInsertMaxByM_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {A : Type}
    (cmp : A → A → Ordering) (x : A) :
    ∀ xs : List A,
      listInsertMaxByM (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmp) x xs =
        Pure.pure (listInsertMaxBy cmp x xs)
  | [] => rfl
  | y :: ys => by
    rw [listInsertMaxByM, listInsertMaxBy]
    change (Pure.pure (cmp x y) >>= _) = _
    rw [pure_bind]
    cases cmp x y with
    | lt =>
      dsimp only
      rw [listInsertMaxByM_ofTotalCmp cmp x ys, pure_bind]
    | eq | gt => rfl

theorem listInsertMaxBy_perm {A : Type} (cmp : A → A → Ordering) (x : A) :
    ∀ xs : List A, (listInsertMaxBy cmp x xs).Perm (x :: xs)
  | [] => List.Perm.refl [x]
  | y :: ys => by
    unfold listInsertMaxBy
    cases cmp x y with
    | lt => exact ((listInsertMaxBy_perm cmp x ys).cons y).trans (List.Perm.swap x y ys)
    | eq | gt => exact List.Perm.refl (x :: y :: ys)

@[simp] theorem listInsertMaxBy_length {A : Type} (cmp : A → A → Ordering) (x : A) (xs : List A) :
    (listInsertMaxBy cmp x xs).length = xs.length + 1 := by
  simpa using (listInsertMaxBy_perm cmp x xs).length_eq

theorem mem_listInsertMaxBy_iff {A : Type} (cmp : A → A → Ordering) (x z : A) (xs : List A) :
    z ∈ listInsertMaxBy cmp x xs ↔ z = x ∨ z ∈ xs := by
  rw [(listInsertMaxBy_perm cmp x xs).mem_iff, List.mem_cons]

theorem listInsertMaxBy_isMaxSorted {A : Type} {cmp : A → A → Ordering}
    (hlaw : LawfulTotalOrd cmp) (x : A) :
    ∀ {xs : List A}, IsMaxSorted cmp xs → IsMaxSorted cmp (listInsertMaxBy cmp x xs)
  | [], _ => isMaxSorted_singleton cmp x
  | y :: ys, hs => by
    rw [isMaxSorted_cons_iff] at hs
    unfold listInsertMaxBy
    cases hxy : cmp x y with
    | lt =>
      rw [isMaxSorted_cons_iff]
      refine ⟨fun z hz => ?_, listInsertMaxBy_isMaxSorted hlaw x hs.2⟩
      rcases (mem_listInsertMaxBy_iff cmp x z ys).mp hz with rfl | hmem
      · exact hlaw.not_lt_of_lt hxy
      · exact hs.1 z hmem
    | eq =>
      have hnot : cmp x y ≠ .lt := by rw [hxy]; decide
      rw [isMaxSorted_cons_iff]
      refine ⟨fun z hz => ?_, isMaxSorted_cons_iff.mpr hs⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hnot
      · exact hlaw.not_lt_trans hnot (hs.1 z hmem)
    | gt =>
      have hnot : cmp x y ≠ .lt := by rw [hxy]; decide
      rw [isMaxSorted_cons_iff]
      refine ⟨fun z hz => ?_, isMaxSorted_cons_iff.mpr hs⟩
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hnot
      · exact hlaw.not_lt_trans hnot (hs.1 z hmem)

/-! ### `Reverse<usize>` Specialization Matching `Aoc2024Day09` (`HeapMinSorted` & `insertAsc`) -/

/-- Ascending insertion on `List Usize` matching `Aoc2024Day09.insertAsc` (`Spec.lean:786`). -/
def usizeInsertAsc (x : Usize) : List Usize → List Usize
  | [] => [x]
  | y :: ys => if y.val < x.val then y :: usizeInsertAsc x ys else x :: y :: ys

theorem reverseUsizeCmp_eq_lt_iff (a b : Usize) :
    reverseTotalCmp (uScalarTotalCmp .Usize) a b = .lt ↔ b.val < a.val := by
  unfold reverseTotalCmp uScalarTotalCmp intTotalCmp
  by_cases hlt : b.val < a.val
  · simp [hlt]
  · by_cases heq : b.val = a.val
    · simp [heq]
    · have hne : (b.val == a.val) = false := beq_false_of_ne heq
      simp [hlt, hne]

theorem reverseUsizeCmp_ne_lt_iff (a b : Usize) :
    reverseTotalCmp (uScalarTotalCmp .Usize) a b ≠ .lt ↔ a.val ≤ b.val := by
  rw [ne_eq, reverseUsizeCmp_eq_lt_iff]; omega

/-- `IsMaxSorted` at `reverseTotalCmp (uScalarTotalCmp .Usize)` is equivalent to ascending
    `List.Pairwise (fun a b => a.val ≤ b.val)` (`Aoc2024Day09.HeapMinSorted`). -/
theorem isMaxSorted_reverse_usize_iff (xs : List Usize) :
    IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) xs ↔
      List.Pairwise (fun a b : Usize => a.val ≤ b.val) xs := by
  induction xs with
  | nil => simp [IsMaxSorted]
  | cons x xs ih =>
    simp only [IsMaxSorted, List.pairwise_cons] at ih ⊢
    rw [ih]
    exact and_congr_left' ⟨fun h y hy => (reverseUsizeCmp_ne_lt_iff x y).mp (h y hy),
      fun h y hy => (reverseUsizeCmp_ne_lt_iff x y).mpr (h y hy)⟩

/-- `listInsertMaxBy` at `reverseTotalCmp (uScalarTotalCmp .Usize)` equals `usizeInsertAsc`. -/
theorem listInsertMaxBy_reverse_usize_eq (x : Usize) :
    ∀ xs : List Usize,
      listInsertMaxBy (reverseTotalCmp (uScalarTotalCmp .Usize)) x xs = usizeInsertAsc x xs
  | [] => rfl
  | y :: ys => by
    rw [listInsertMaxBy, usizeInsertAsc]
    by_cases hlt : y.val < x.val
    · have hc : reverseTotalCmp (uScalarTotalCmp .Usize) x y = .lt :=
        (reverseUsizeCmp_eq_lt_iff x y).mpr hlt
      simp [hc, hlt, listInsertMaxBy_reverse_usize_eq x ys]
    · have hnc : reverseTotalCmp (uScalarTotalCmp .Usize) x y ≠ .lt := by
        intro hc; exact hlt ((reverseUsizeCmp_eq_lt_iff x y).mp hc)
      cases hco : reverseTotalCmp (uScalarTotalCmp .Usize) x y with
      | lt => exact absurd hco hnc
      | eq | gt => simp [hlt]

/-- The head of a non-empty `Reverse<usize>` max-sorted heap is the minimum `usize`, and the tail
    remains ascending-sorted (matching `Aoc2024Day09.heapMinSorted_head_min`, `Spec.lean:864`). -/
theorem isMaxSorted_reverse_usize_head_min {x : Usize} {xs : List Usize}
    (hs : IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) (x :: xs)) :
    (∀ y ∈ x :: xs, x.val ≤ y.val) ∧
      IsMaxSorted (reverseTotalCmp (uScalarTotalCmp .Usize)) xs := by
  have ⟨hmax, htail⟩ :=
    isMaxSorted_head_max (reverseTotalCmp_lawful (uScalarTotalCmp_lawful .Usize)) hs
  exact ⟨fun y hy => (reverseUsizeCmp_ne_lt_iff x y).mp (hmax y hy), htail⟩

/-! ### Array-Backed Binary Max-Heap Invariant (`IsMaxHeap`) -/

/-- Standard 0-indexed binary array max-heap invariant on `data : Vec<T, Global>`:
    for every child index `0 < i < raw.length`, its parent `(i - 1) / 2` is `≥` child `i`
    (`cmp raw[(i - 1) / 2] raw[i] ≠ .lt`). -/
def IsMaxHeap {A : Type} (cmp : A → A → Ordering) (raw : List A) : Prop :=
  ∀ (i : Nat) (hi : i < raw.length), 0 < i →
    cmp (raw[(i - 1) / 2]'(Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))) (raw[i]'hi) ≠ .lt

@[simp] theorem isMaxHeap_nil {A : Type} (cmp : A → A → Ordering) :
    IsMaxHeap cmp ([] : List A) := by
  intro i hi; simp at hi

theorem isMaxHeap_singleton {A : Type} (cmp : A → A → Ordering) (x : A) :
    IsMaxHeap cmp [x] := by
  intro i hi hpos; simp at hi; omega

private theorem pairwise_getElem_lt {A : Type} {R : A → A → Prop} :
    ∀ (xs : List A) (_hp : List.Pairwise R xs) (j i : Nat) (hj : j < xs.length) (hi : i < xs.length),
      j < i → R (xs[j]'hj) (xs[i]'hi)
  | [], _, _, _, hj, _, _ => nomatch hj
  | _ :: xs, hp, 0, i + 1, _, hi, _ =>
    (List.pairwise_cons.mp hp).1 (xs[i]'(Nat.lt_of_succ_lt_succ hi)) (List.getElem_mem _)
  | _ :: xs, hp, j + 1, i + 1, hj, hi, hlt =>
    pairwise_getElem_lt xs (List.pairwise_cons.mp hp).2 j i
      (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hlt)

/-- Every max-sorted list `xs` automatically satisfies the binary array max-heap invariant
    `IsMaxHeap cmp xs` because `(i - 1) / 2 < i` for all `0 < i`. -/
theorem isMaxHeap_of_isMaxSorted {A : Type} {cmp : A → A → Ordering}
    {xs : List A} (hs : IsMaxSorted cmp xs) : IsMaxHeap cmp xs := by
  intro i hi hpos
  have hlt : (i - 1) / 2 < i := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact pairwise_getElem_lt xs hs ((i - 1) / 2) i (Nat.lt_trans hlt hi) hi hlt

/-- Every element `raw[i]` of a binary max-heap `IsMaxHeap cmp raw` is `≤` the root `raw[0]`. -/
theorem isMaxHeap_root_ge_all {A : Type} {cmp : A → A → Ordering} (hlaw : LawfulTotalOrd cmp)
    {raw : List A} (hheap : IsMaxHeap cmp raw) :
    ∀ (i : Nat) (hi : i < raw.length), cmp (raw[0]'(by omega)) (raw[i]'hi) ≠ .lt := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0; exact hlaw.not_lt_refl _
    · have hpos : 0 < i := Nat.pos_of_ne_zero h0
      have hplt : (i - 1) / 2 < i := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hroot_p := ih ((i - 1) / 2) hplt (Nat.lt_trans hplt hi)
      exact hlaw.not_lt_trans hroot_p (hheap i hi hpos)

/-- Whenever `raw` is a binary max-heap (`IsMaxHeap cmp raw`) that is a permutation of a canonical
    max-sorted list `xs` (`IsMaxSorted cmp xs`), the physical root `raw.head?` equals `xs.head?`! -/
theorem isMaxHeap_head?_eq_of_perm_isMaxSorted {A : Type} {cmp : A → A → Ordering}
    (hlaw : LawfulTotalOrd cmp) {raw xs : List A}
    (hheap : IsMaxHeap cmp raw) (hperm : raw.Perm xs) (hsort : IsMaxSorted cmp xs) :
    raw.head? = xs.head? := by
  cases xs with
  | nil =>
    have hr := hperm.eq_nil; subst hr; rfl
  | cons hd rest =>
    cases raw with
    | nil => nomatch hperm.nil_eq
    | cons r₀ rtail =>
      dsimp only [List.head?]
      apply congrArg some
      have ⟨hmax_hd, _⟩ := isMaxSorted_head_max hlaw hsort
      have hr₀_mem : r₀ ∈ hd :: rest := hperm.subset (.head _)
      have hhd_mem : hd ∈ r₀ :: rtail := hperm.symm.subset (.head _)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hhd_mem
      have hr₀_ge : cmp r₀ hd ≠ .lt := by
        have h := isMaxHeap_root_ge_all hlaw hheap idx hidx
        simpa [hget] using h
      exact hlaw.antisymm_not_lt hr₀_ge (hmax_hd r₀ hr₀_mem)

/-- Non-empty decomposition for `IsMaxHeap` + `Perm (hd :: rest)` + `IsMaxSorted`:
    `raw = hd :: rtail` with `rtail.Perm rest`. -/
theorem isMaxHeap_cons_of_perm_isMaxSorted {A : Type} {cmp : A → A → Ordering}
    (hlaw : LawfulTotalOrd cmp) {raw : List A} {hd : A} {rest : List A}
    (hheap : IsMaxHeap cmp raw) (hperm : raw.Perm (hd :: rest))
    (hsort : IsMaxSorted cmp (hd :: rest)) :
    ∃ rtail : List A, raw = hd :: rtail ∧ rtail.Perm rest := by
  have hhd := isMaxHeap_head?_eq_of_perm_isMaxSorted hlaw hheap hperm hsort
  cases raw with
  | nil => nomatch hperm.nil_eq
  | cons r₀ rtail =>
    dsimp only [List.head?] at hhd
    injection hhd with heq
    subst heq
    exact ⟨rtail, rfl, hperm.cons_inv⟩

/-! ### Fuel-Structural `heapSiftUp` / `heapPushRaw` Permutation & Max-Heap Preservation -/

/-- Swap two indices `i, j` in a list `xs`. -/
def listSwapAt {A : Type} (xs : List A) (i j : Nat) : List A :=
  match xs[i]?, xs[j]? with
  | some xi, some xj => (xs.set i xj).set j xi
  | _, _ => xs

@[simp] theorem listSwapAt_length {A : Type} (xs : List A) (i j : Nat) :
    (listSwapAt xs i j).length = xs.length := by
  unfold listSwapAt
  cases xs[i]? <;> cases xs[j]? <;> simp

private theorem set_zero_set_succ_perm {A : Type} :
    ∀ (tl : List A) (y₀ : A) (k : Nat) (hk : k < tl.length),
      (tl[k]'hk :: tl.set k y₀).Perm (y₀ :: tl)
  | [], _, _, hk => nomatch hk
  | z :: zs, y₀, 0, _ => List.Perm.swap y₀ z zs
  | z :: zs, y₀, k + 1, hk => by
    have hk' : k < zs.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.set, List.getElem_cons_succ]
    have ih := set_zero_set_succ_perm zs y₀ k hk'
    exact (List.Perm.swap z (zs[k]'hk') (zs.set k y₀)).trans
      ((ih.cons z).trans (List.Perm.swap y₀ z zs))

theorem listSwapAt_perm {A : Type} (xs : List A) (i j : Nat) :
    (listSwapAt xs i j).Perm xs := by
  have aux : ∀ (ys : List A) (a b : Nat) (ha : a < ys.length) (hb : b < ys.length),
      a ≤ b → ((ys.set a (ys[b]'hb)).set b (ys[a]'ha)).Perm ys := by
    intro ys a b ha hb hab
    induction ys generalizing a b with
    | nil => nomatch hb
    | cons y₀ tl ih =>
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ k =>
          dsimp only [List.set, List.getElem_cons_zero, List.getElem_cons_succ]
          exact set_zero_set_succ_perm tl y₀ k (Nat.lt_of_succ_lt_succ hb)
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' =>
          dsimp only [List.set, List.getElem_cons_succ]
          exact (ih a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (by omega)).cons y₀
  unfold listSwapAt
  cases hi : xs[i]? with
  | none => exact List.Perm.refl xs
  | some xi =>
    cases hj : xs[j]? with
    | none => exact List.Perm.refl xs
    | some xj =>
      dsimp only
      obtain ⟨hilt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨hjlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      by_cases hle : i ≤ j
      · exact aux xs i j hilt hjlt hle
      · have hji : j ≤ i := by omega
        rw [List.set_comm _ _ (by omega)]
        exact aux xs j i hjlt hilt hji

/-- Fuel-structural binary-heap `sift_up` (reducible by `rfl`/`decide` with zero `WellFounded.fix`). -/
def heapSiftUpAux {A : Type} (cmp : A → A → Ordering) : Nat → List A → Nat → List A
  | 0, raw, _ => raw
  | _ + 1, raw, 0 => raw
  | fuel + 1, raw, idx + 1 =>
    let p := idx / 2
    match raw[p]?, raw[idx + 1]? with
    | some vp, some vc =>
      match cmp vp vc with
      | .lt => heapSiftUpAux cmp fuel (listSwapAt raw p (idx + 1)) p
      | _   => raw
    | _, _ => raw

def heapSiftUp {A : Type} (cmp : A → A → Ordering) (raw : List A) (idx : Nat) : List A :=
  heapSiftUpAux cmp idx raw idx

theorem heapSiftUpAux_perm {A : Type} (cmp : A → A → Ordering) :
    ∀ (fuel : Nat) (raw : List A) (idx : Nat), (heapSiftUpAux cmp fuel raw idx).Perm raw
  | 0, raw, _ => List.Perm.refl raw
  | _ + 1, raw, 0 => List.Perm.refl raw
  | fuel + 1, raw, idx + 1 => by
    rw [heapSiftUpAux]
    cases raw[idx / 2]? with
    | none => exact List.Perm.refl raw
    | some vp =>
      cases raw[idx + 1]? with
      | none => exact List.Perm.refl raw
      | some vc =>
        dsimp only
        cases cmp vp vc with
        | lt =>
          exact (heapSiftUpAux_perm cmp fuel (listSwapAt raw (idx / 2) (idx + 1)) (idx / 2)).trans
            (listSwapAt_perm raw (idx / 2) (idx + 1))
        | eq | gt => exact List.Perm.refl raw

theorem heapSiftUp_perm {A : Type} (cmp : A → A → Ordering) (raw : List A) (idx : Nat) :
    (heapSiftUp cmp raw idx).Perm raw :=
  heapSiftUpAux_perm cmp idx raw idx

/-- Push `x` at the end of `raw` and sift up (`BinaryHeap::push` physical operation). -/
def heapPushRaw {A : Type} (cmp : A → A → Ordering) (raw : List A) (x : A) : List A :=
  heapSiftUp cmp (raw ++ [x]) raw.length

theorem heapPushRaw_perm {A : Type} (cmp : A → A → Ordering) (raw : List A) (x : A) :
    (heapPushRaw cmp raw x).Perm (x :: raw) := by
  unfold heapPushRaw
  exact (heapSiftUp_perm cmp (raw ++ [x]) raw.length).trans
    (List.perm_append_singleton x raw)

private theorem listSwapAt_getElem_first {A : Type} (xs : List A) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) :
    (listSwapAt xs i j)[i]'(by rw [listSwapAt_length]; exact hi) = xs[j]'hj := by
  unfold listSwapAt
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]

private theorem listSwapAt_getElem_second {A : Type} (xs : List A) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (listSwapAt xs i j)[j]'(by rw [listSwapAt_length]; exact hj) = xs[i]'hi := by
  unfold listSwapAt
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem_set_self]

private theorem listSwapAt_getElem_other {A : Type} (xs : List A) {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (listSwapAt xs i j)[k]'(by rw [listSwapAt_length]; exact hk) = xs[k]'hk := by
  unfold listSwapAt
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    List.getElem_set_ne (Ne.symm hkj), List.getElem_set_ne (Ne.symm hki)]

/-- Standard loop invariant of `heapSiftUpAux`: every non-root index `i ≠ hole` satisfies the
    max-heap parent condition, and every child `c` of `hole` is `≤` `hole`'s parent. -/
private def AlmostMaxHeap {A : Type} (cmp : A → A → Ordering) (raw : List A) (hole : Nat) : Prop :=
  (∀ (i : Nat) (hi : i < raw.length), 0 < i → i ≠ hole →
    cmp (raw[(i - 1) / 2]'(Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))) (raw[i]'hi) ≠ .lt) ∧
  (∀ (_hhole : hole < raw.length), 0 < hole →
    ∀ (c : Nat) (hc : c < raw.length), 0 < c → (c - 1) / 2 = hole →
      cmp (raw[(hole - 1) / 2]'(Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))) (raw[c]'hc) ≠ .lt)

private theorem heapSiftUpAux_isMaxHeap_of_almost {A : Type} {cmp : A → A → Ordering}
    (hlaw : LawfulTotalOrd cmp) :
    ∀ (fuel idx : Nat) (raw : List A), idx ≤ fuel → idx < raw.length →
      AlmostMaxHeap cmp raw idx → IsMaxHeap cmp (heapSiftUpAux cmp fuel raw idx)
  | 0, idx, raw, hle, _, halm => by
    have h0 : idx = 0 := Nat.eq_zero_of_le_zero hle
    subst h0; rw [heapSiftUpAux]
    intro i hi hpos
    exact halm.1 i hi hpos (Nat.ne_of_gt hpos)
  | _ + 1, 0, raw, _, _, halm => by
    rw [heapSiftUpAux]
    intro i hi hpos
    exact halm.1 i hi hpos (Nat.ne_of_gt hpos)
  | fuel + 1, k + 1, raw, hle, hidx, halm => by
    rw [heapSiftUpAux]
    have hp_lt : k / 2 < raw.length := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [List.getElem?_eq_getElem hp_lt, List.getElem?_eq_getElem hidx]
    dsimp only
    have hp_ne : k / 2 ≠ k + 1 := by omega
    cases hcmp : cmp (raw[k / 2]'hp_lt) (raw[k + 1]'hidx) with
    | eq | gt =>
      dsimp only
      intro i hi hpos
      by_cases hik : i = k + 1
      · subst hik
        change cmp (raw[k / 2]'hp_lt) (raw[k + 1]'hidx) ≠ .lt
        rw [hcmp]; decide
      · exact halm.1 i hi hpos hik
    | lt =>
      let raw' := listSwapAt raw (k / 2) (k + 1)
      have hlen' : raw'.length = raw.length := listSwapAt_length raw (k / 2) (k + 1)
      apply heapSiftUpAux_isMaxHeap_of_almost hlaw fuel (k / 2) raw'
        (Nat.le_trans (Nat.div_le_self k 2) (Nat.le_of_succ_le_succ hle))
        (by rw [hlen']; exact hp_lt)
      have hvc_gt_vp : cmp (raw[k + 1]'hidx) (raw[k / 2]'hp_lt) ≠ .lt :=
        hlaw.not_lt_of_lt hcmp
      refine ⟨?_, ?_⟩
      · intro i hi' hpos hne_p
        have hi : i < raw.length := hlen' ▸ hi'
        have hpar_lt : (i - 1) / 2 < raw.length := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        by_cases hik : i = k + 1
        · subst hik
          have h1 : raw'[(k + 1 - 1) / 2]'(by rw [hlen']; exact hp_lt) = raw[k + 1]'hidx :=
            listSwapAt_getElem_first raw hp_lt hidx hp_ne
          have h2 : raw'[k + 1]'hi' = raw[k / 2]'hp_lt :=
            listSwapAt_getElem_second raw hp_lt hidx
          rw [h1, h2]; exact hvc_gt_vp
        · by_cases hpar_p : (i - 1) / 2 = k / 2
          · have h1 : raw'[(i - 1) / 2]'(by rw [hlen']; exact hpar_lt) = raw[k + 1]'hidx := by
              simpa [hpar_p] using listSwapAt_getElem_first raw hp_lt hidx hp_ne
            have h2 : raw'[i]'hi' = raw[i]'hi :=
              listSwapAt_getElem_other raw hp_lt hidx hi hne_p hik
            have hvp_ge_i : cmp (raw[k / 2]'hp_lt) (raw[i]'hi) ≠ .lt := by
              have h := halm.1 i hi hpos hik
              simpa [hpar_p] using h
            rw [h1, h2]
            exact hlaw.not_lt_trans hvc_gt_vp hvp_ge_i
          · by_cases hpar_k : (i - 1) / 2 = k + 1
            · have h1 : raw'[(i - 1) / 2]'(by rw [hlen']; exact hpar_lt) = raw[k / 2]'hp_lt := by
                simpa [hpar_k] using listSwapAt_getElem_second raw hp_lt hidx
              have h2 : raw'[i]'hi' = raw[i]'hi :=
                listSwapAt_getElem_other raw hp_lt hidx hi hne_p hik
              rw [h1, h2]
              exact halm.2 hidx (Nat.succ_pos k) i hi hpos hpar_k
            · have h1 : raw'[(i - 1) / 2]'(by rw [hlen']; exact hpar_lt) = raw[(i - 1) / 2]'hpar_lt :=
                listSwapAt_getElem_other raw hp_lt hidx hpar_lt hpar_p hpar_k
              have h2 : raw'[i]'hi' = raw[i]'hi :=
                listSwapAt_getElem_other raw hp_lt hidx hi hne_p hik
              rw [h1, h2]
              exact halm.1 i hi hpos hik
      · intro _ hp_pos c hc' hc_pos hc_par
        have hc : c < raw.length := hlen' ▸ hc'
        have hgp_lt : ((k / 2) - 1) / 2 < raw.length :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        have hgp_ne_p : ((k / 2) - 1) / 2 ≠ k / 2 := by omega
        have hgp_ne_k : ((k / 2) - 1) / 2 ≠ k + 1 := by omega
        have h1 : raw'[((k / 2) - 1) / 2]'(by rw [hlen']; exact hgp_lt) =
            raw[((k / 2) - 1) / 2]'hgp_lt :=
          listSwapAt_getElem_other raw hp_lt hidx hgp_lt hgp_ne_p hgp_ne_k
        have hgp_ge_vp : cmp (raw[((k / 2) - 1) / 2]'hgp_lt) (raw[k / 2]'hp_lt) ≠ .lt :=
          halm.1 (k / 2) hp_lt hp_pos hp_ne
        by_cases hck : c = k + 1
        · subst hck
          have h2 : raw'[k + 1]'hc' = raw[k / 2]'hp_lt :=
            listSwapAt_getElem_second raw hp_lt hidx
          rw [h1, h2]; exact hgp_ge_vp
        · have hc_ne_p : c ≠ k / 2 := by omega
          have h2 : raw'[c]'hc' = raw[c]'hc :=
            listSwapAt_getElem_other raw hp_lt hidx hc hc_ne_p hck
          have hvp_ge_c : cmp (raw[k / 2]'hp_lt) (raw[c]'hc) ≠ .lt := by
            have h := halm.1 c hc hc_pos hck
            simpa [hc_par] using h
          rw [h1, h2]
          exact hlaw.not_lt_trans hgp_ge_vp hvp_ge_c

/-- `heapPushRaw` preserves `IsMaxHeap` under `LawfulTotalOrd cmp`. -/
theorem heapPushRaw_isMaxHeap {A : Type} {cmp : A → A → Ordering} (hlaw : LawfulTotalOrd cmp)
    {raw : List A} (hheap : IsMaxHeap cmp raw) (x : A) :
    IsMaxHeap cmp (heapPushRaw cmp raw x) := by
  unfold heapPushRaw heapSiftUp
  apply heapSiftUpAux_isMaxHeap_of_almost hlaw raw.length raw.length (raw ++ [x])
    (Nat.le_refl _) (by simp)
  refine ⟨?_, ?_⟩
  · intro i hi hpos hne
    simp only [List.length_append, List.length_singleton] at hi
    have hi_lt : i < raw.length := by omega
    have hp_lt : (i - 1) / 2 < raw.length := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [List.getElem_append_left hp_lt, List.getElem_append_left hi_lt]
    exact hheap i hi_lt hpos
  · intro _ _ c hc _ hc_par
    simp only [List.length_append, List.length_singleton] at hc
    omega

end MaxSortedAndHeapAlgebra

/-! ## Section 2: `extractBinaryHeapVec?`, `binaryHeapOwnRel`, `binaryHeapShrRel`, & Fractionality -/

section ExtractBinaryHeapVec

/-- Extract the underlying `Vec<T, Global>` `LLBCVal` from either:
    1. Charon `0.1.341`'s 1-field `alloc::collections::binary_heap::BinaryHeap<T, Global>`
       `Struct { data: Vec<T, Global> }` (`.tuple [v_vec]`), or
    2. A direct unwrapped `Vec<T, Global>` value `v_vec` (`(extractVecFields? v_vec).isSome`). -/
def extractBinaryHeapVec? : LLBCVal → Option LLBCVal
  | .tuple [v_vec] =>
    if (extractVecFields? v_vec).isSome then some v_vec else none
  | v =>
    if (extractVecFields? v).isSome then some v else none

private theorem extractVecFields?_not_singleton (v₀ : LLBCVal) :
    extractVecFields? (.tuple [v₀]) = none := rfl

@[simp] theorem extractBinaryHeapVec?_tuple1 {v_vec : LLBCVal} {res : MrPtr × Int × Int}
    (hex : extractVecFields? v_vec = some res) :
    extractBinaryHeapVec? (.tuple [v_vec]) = some v_vec := by
  simp [extractBinaryHeapVec?, hex]

theorem extractBinaryHeapVec?_unwrap_vec {v_vec : LLBCVal} {res : MrPtr × Int × Int}
    (hex : extractVecFields? v_vec = some res) :
    extractBinaryHeapVec? v_vec = some v_vec := by
  cases v_vec with
  | tuple fs =>
    rcases fs with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | _⟩⟩⟩
    · cases hex
    · rw [extractVecFields?_not_singleton] at hex; cases hex
    · simp [extractBinaryHeapVec?, hex]
    · simp [extractBinaryHeapVec?, hex]
    · cases hex
  | _ => cases hex

theorem extractBinaryHeapVec?_isSome_vec {v v_vec : LLBCVal}
    (h : extractBinaryHeapVec? v = some v_vec) :
    ∃ res : MrPtr × Int × Int, extractVecFields? v_vec = some res := by
  unfold extractBinaryHeapVec? at h
  split at h <;> split at h <;> simp_all [Option.isSome_iff_exists]

theorem extractBinaryHeapVec?_wf {v v_vec : LLBCVal}
    (h : extractBinaryHeapVec? v = some v_vec) :
    v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
      v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true := by
  obtain ⟨res, hex⟩ := extractBinaryHeapVec?_isSome_vec h
  have hwf := extractVecFields?_wf hex
  unfold extractBinaryHeapVec? at h
  split at h
  · split at h
    · cases h
      simp only [LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple,
        LLBCVal.isDeepFreezeVal_tuple, List.all_cons, List.all_nil, Bool.and_true]
      refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, ?_, ?_, hwf.2.2.2.2.2⟩
      · unfold LLBCVal.hasNoOuterAdt; rw [List.all_eq_true]
        rintro ⟨f, hf⟩ _; cases List.mem_singleton.mp hf; exact hwf.2.2.2.1
      · unfold LLBCVal.hasNoOuterUnsafeCell; rw [List.all_eq_true]
        rintro ⟨f, hf⟩ _; cases List.mem_singleton.mp hf; exact hwf.2.2.2.2.1
    · cases h
  · split at h
    · cases h; exact hwf
    · cases h

theorem extractBinaryHeapVec?_shareRel_left {v u v_vec : LLBCVal}
    (hex : extractBinaryHeapVec? v = some v_vec) (hsh : ShareRel v u) : u = v :=
  ShareRel.eq_of_isDeepFreezeVal_left hsh (extractBinaryHeapVec?_wf hex).2.2.2.2.2

theorem extractBinaryHeapVec?_shareRel_right {v' u u_vec : LLBCVal}
    (hex : extractBinaryHeapVec? u = some u_vec) (hsh : ShareRel v' u) : v' = u :=
  ShareRel.eq_of_isDeepFreezeVal_right hsh (extractBinaryHeapVec?_wf hex).2.2.2.2.2

end ExtractBinaryHeapVec

section BinaryHeapOwnAndShrRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_false_entails {P : IProp GF} : iprop(⌜False⌝) ⊢@{IProp GF} P := by
  iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_fractional_false :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

/-- Pure heap-model invariant linking physical backing list `rawItems` to canonical max-sorted
    logical list `xs` under comparator `cmp`. -/
def BinaryHeapModelInv {A : Type} (cmp : A → A → Ordering) (rawItems xs : List A) : Prop :=
  IsMaxHeap cmp rawItems ∧ rawItems.Perm xs ∧ IsMaxSorted cmp xs

theorem binaryHeapModelInv_nil {A : Type} (cmp : A → A → Ordering) :
    BinaryHeapModelInv cmp ([] : List A) [] :=
  ⟨isMaxHeap_nil cmp, List.Perm.nil, isMaxSorted_nil cmp⟩

/-- Layer-2 owned `BinaryHeap<T, Global>` refinement `binaryHeapOwnRel`:
    wraps `vecOwnRel H_T elemSz elemAl γt rawItems v_vec` where `rawItems` is a binary max-heap
    (`IsMaxHeap cmp rawItems`) that is a permutation of the canonical max-sorted list `xs`. -/
def binaryHeapOwnRel (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    IProp GF :=
  match extractBinaryHeapVec? v with
  | some v_vec =>
    iprop(∃ rawItems : List H_T.HiTy,
      ⌜BinaryHeapModelInv cmp rawItems xs⌝ ∗
      vecOwnRel H_T elemSz elemAl γt rawItems v_vec)
  | none => iprop(⌜False⌝)

/-- Layer-2 `ShrWit`-indexed shared `BinaryHeap<T, Global>` refinement `binaryHeapShrRel`,
    with `ShrWit := List H_T.HiTy × List (LLBCVal × H_T.ShrWit)` (`(rawItems, ws)`). -/
def binaryHeapShrRel (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : IProp GF :=
  match extractBinaryHeapVec? u with
  | some u_vec =>
    iprop(⌜BinaryHeapModelInv cmp w.1 xs⌝ ∗
      vecShrRel H_T elemSz elemAl γt q w.1 w.2 u_vec)
  | none => iprop(⌜False⌝)

theorem binaryHeapShrRel_fractional (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => binaryHeapShrRel H_T cmp elemSz elemAl γt q xs w u) := by
  unfold binaryHeapShrRel
  cases extractBinaryHeapVec? u with
  | none => exact bh_fractional_false
  | some u_vec =>
    have hf := vecShrRel_fractional H_T elemSz elemAl γt w.1 w.2 u_vec
    constructor; intro q₁ q₂; isplit
    · iintro ⟨%hinv, Hvec⟩
      icases (hf.fractional q₁ q₂).mp $$ Hvec with ⟨H1, H2⟩
      isplitl [H1]
      · isplitr; · { ipureintro; exact hinv }; iexact H1
      · isplitr; · { ipureintro; exact hinv }; iexact H2
    · iintro ⟨⟨%hinv, H1⟩, ⟨_, H2⟩⟩
      isplitr; · { ipureintro; exact hinv }
      iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2

/-- Const / aggregate initialization bridge (`[BinaryHeap::new(); 10]` in `Aoc2024Day09`):
    wrapping an empty `Vec::new()` value `v_vec` in `.tuple [v_vec]` (`BinaryHeap { data: Vec::new() }`)
    directly establishes `binaryHeapOwnRel` at the empty logical model `[]`! -/
theorem vecOwnRel_nil_to_binaryHeapOwnRel_tuple1
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (v_vec : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt [] v_vec ⊢@{IProp GF}
      binaryHeapOwnRel H_T cmp elemSz elemAl γt [] (.tuple [v_vec]) := by
  unfold vecOwnRel
  cases hex : extractVecFields? v_vec with
  | none => exact bh_false_entails
  | some _ =>
    iintro Hbody
    unfold binaryHeapOwnRel
    rw [extractBinaryHeapVec?_tuple1 hex]
    iexists []
    isplitr; · ipureintro; exact binaryHeapModelInv_nil cmp
    unfold vecOwnRel; rw [hex]; iexact Hbody

/-- Unwrapped variant of `vecOwnRel_nil_to_binaryHeapOwnRel_tuple1` when `BinaryHeap` uses the
    flat 3-word `Vec` value representation directly. -/
theorem vecOwnRel_nil_to_binaryHeapOwnRel_flat
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (v_vec : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt [] v_vec ⊢@{IProp GF}
      binaryHeapOwnRel H_T cmp elemSz elemAl γt [] v_vec := by
  unfold vecOwnRel
  cases hex : extractVecFields? v_vec with
  | none => exact bh_false_entails
  | some _ =>
    iintro Hbody
    unfold binaryHeapOwnRel
    rw [extractBinaryHeapVec?_unwrap_vec hex]
    iexists []
    isplitr; · ipureintro; exact binaryHeapModelInv_nil cmp
    unfold vecOwnRel; rw [hex]; iexact Hbody

end BinaryHeapOwnAndShrRel

/-! ## Section 3: `BinaryHeapSemBridge`, Canonical `X86_64` `SemTyInterp`, & `binaryHeapHiTyRel` -/

section BinaryHeapSemAndCombinator

/-- Semantic bridge for `BinaryHeap<T, Global>` (`Struct { data: Vec<T, Global> }`):
    an `abbrev` for `VecSemBridge` so both 1-field `Struct { data: Vec }` `SemTyInterp`s
    (built via `vecSemBridge_of_timeless`) and `vecSemTyInterp_x86_64` compose with zero glue. -/
abbrev BinaryHeapSemBridge {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (heapSem : SemTyInterp T GF pc) : Prop :=
  VecSemBridge pc heapSem

/-- Canonical 1-field `Struct { data: Vec<T, Global> }` `Ty` on `T` (`24` bytes, align `8` on 64-bit). -/
def binaryHeapCanonTy (T : Type) [Target T] : _root_.MiniRust.Ty :=
  .Tuple
    [ (Size.ZERO, vecCanonTy T) ]
    { «end» := (Target.ptrSize T).mulNat 3, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `ResolvedTy` for `BinaryHeap<T, Global>` on `T`. -/
def binaryHeapResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := binaryHeapCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 3) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

section CanonX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem binaryHeapResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (binaryHeapResolvedTy X86_64) := by
  have hwf : (binaryHeapCanonTy X86_64).checkWf X86_64 pc.env.prog = Except.ok () := by
    unfold binaryHeapCanonTy vecCanonTy _root_.MiniRust.Ty.checkWf; rfl
  refine ⟨by rw [binaryHeapResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold binaryHeapResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

omit [LLBCBaseGS GF] in
private theorem binaryHeapSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : ∃ v_vec ptr cap len,
      extractBinaryHeapVec? v = some v_vec ∧
      extractVecFields? v_vec = some (ptr, cap, len) ∧
      mv = .Tuple [.Tuple [.Ptr ptr, .Int cap, .Int len]] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (binaryHeapResolvedTy X86_64).ty := by
  rcases hp with ⟨_, ptr, cap, len, _, _, rfl, hinb, hmeta, hcap, hlen⟩
  simp only [binaryHeapResolvedTy, binaryHeapCanonTy, vecCanonTy, val_valid, tuple_fields_valid,
    SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr
  · isplitr; · ipureintro; rfl
    isplitr
    · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]
      rw [hmeta]; ipureintro; exact ⟨hinb, trivial, trivial⟩
    isplitr; · ipureintro; exact hcap
    isplitr; · ipureintro; exact hlen
    itrivial
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem binaryHeapSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : ∃ v_vec ptr cap len,
      extractBinaryHeapVec? v = some v_vec ∧
      extractVecFields? v_vec = some (ptr, cap, len) ∧
      mv = .Tuple [.Tuple [.Ptr ptr, .Int cap, .Int len]] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ShareRel v v := by
  rcases hp with ⟨_, _, _, _, hex, _⟩
  have hwf := extractBinaryHeapVec?_wf hex
  exact ShareRel.refl_of_isDeepFreezeVal hwf.2.1 hwf.2.2.1 hwf.2.2.2.2.2

/-- Canonical Layer-3 `SemTyInterp` for 1-field `BinaryHeap<T, Global>` (`Struct { data: Vec }`)
    on `X86_64`. -/
def binaryHeapSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (binaryHeapResolvedTy X86_64) (binaryHeapResolvedTy_wf_x86_64 pc) rfl _
    (binaryHeapSem_hValid_x86_64 pc) binaryHeapSem_hShare_x86_64

theorem binaryHeapSemBridge_x86_64 (pc : ProgCtx X86_64) :
    BinaryHeapSemBridge pc (binaryHeapSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps :=
    mkPrimSemTyInterp_zeroShareSteps (GF := GF) pc _ _ _ _
      (binaryHeapSem_hValid_x86_64 pc) binaryHeapSem_hShare_x86_64
  noSafePtrs := by
    simp [binaryHeapSemTyInterp_x86_64, mkPrimSemTyInterp, binaryHeapResolvedTy,
      binaryHeapCanonTy, vecCanonTy, _root_.MiniRust.Ty.hasNoSafePtrs,
      _root_.MiniRust.Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend :=
    mkPrimSemTyInterp_send (GF := GF) pc _ _ _ _
      (binaryHeapSem_hValid_x86_64 pc) binaryHeapSem_hShare_x86_64
  semSync :=
    mkPrimSemTyInterp_sync (GF := GF) pc _ _ _ _
      (binaryHeapSem_hValid_x86_64 pc) binaryHeapSem_hShare_x86_64
  shrPlace_split_timeless :=
    mkPrimSemTyInterp_shrPlace_split_timeless (GF := GF) pc _ _ _ _
      (binaryHeapSem_hValid_x86_64 pc) binaryHeapSem_hShare_x86_64

end CanonX86_64

section Combinator

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_copset_union_sub_left {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_copset_union_sub_right {A B C : CoPset} (h : A ∪ B ⊆ C) : B ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  rcases (LawfulSet.mem_union).mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_bigSepL_elemPlace_shift_zero {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz i) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (0 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bh_bigSepL_elemPlace_shift_succ {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + (i + 1))) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + 1 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

private theorem bh_zst_share_list (H_T : HiTyRel T GF Eff pc)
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
    isplitr; · { ipureintro; rfl }
    isplitr; · { rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; itrivial }
    iexact Hpool
  | x :: xs, F => by
    rw [BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨⟨%v0, %mv0, Hc0, Hna0, Hown0⟩, Hrest⟩, Hpool⟩
    imod (hz.zst_share γt x v0 mv0 E F hsub) $$ [Hc0 Hna0 Hown0 Hpool] with
      ⟨%w0, %u0, %mv0', Hc0', Hshr0, Hpool1⟩
    · iframe Hc0 Hna0 Hown0 Hpool
    imod (bh_zst_share_list H_T hz γt E hsub xs F) $$ [Hrest Hpool1] with
      ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · { ipureintro; simp [hlen'] }
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hshr0]
      · isplitr [Hshr0]; · { iexists mv0'; iexact Hc0' }; iexact Hshr0
      · iexact Hshr_rest
    · iexact Hpool2

private theorem bh_zst_unshare_list (H_T : HiTyRel T GF Eff pc)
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
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; iexact Hpool
  | [], _ :: _, _, hlen, _ | _ :: _, [], _, hlen, _ => by simp at hlen
  | x :: xs, (u0, w0) :: ws, F, hlen, hmask => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold vecElemUnshareMask at hmask
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
    iintro ⟨⟨⟨⟨%mv0, Hc0⟩, Hshr0⟩, Hrest⟩, Hpool⟩
    imod (hz.zst_unshare γt x w0 u0 mv0 E F (bh_copset_union_sub_left hmask)) $$
      [Hc0 Hshr0 Hpool] with ⟨%v0', %mv0', Hc0', Hna0', Hown0', Hpool1⟩
    · iframe Hc0 Hshr0 Hpool
    imod (bh_zst_unshare_list H_T hz γt E xs ws F hlen (bh_copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hc0' Hna0' Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hna0' Hown0']; · { iexists v0', mv0'; iframe Hc0' Hna0' Hown0' }
      iexact Hown_rest
    · iexact Hpool2

private theorem bh_nonZst_share_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (F : CoPset),
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ ws : List (LLBCVal × H_T.ShrWit),
        ⌜ws.length = xs.length⌝ ∗
        ([∗list] i ↦ pair ∈ xs.zip ws,
          H_T.shrHiPlace γt 1 (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) ∗
        NaPool γt F
  | _, [], F => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · { ipureintro; rfl }
    isplitr; · { rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; itrivial }; iexact Hpool
  | k, x :: xs, F => by
    rw [BigSepL.bigSepL_cons.to_eq,
      bh_bigSepL_elemPlace_shift_succ
        (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i)) ptr elemSz k xs]
    iintro ⟨⟨⟨%v0, Hown0⟩, Hrest⟩, Hpool⟩
    imod (H_T.hi_share_hiPlace γt (elemPlace ptr elemSz (k + 0)) x v0 E F hsub) $$
      [Hown0 Hpool] with ⟨%w0, %u0, _, Hshr0, Hpool1⟩
    · iframe Hown0 Hpool
    imod (bh_nonZst_share_list H_T γt ptr elemSz E hsub (k + 1) xs F) $$
      [Hrest Hpool1] with ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · { ipureintro; simp [hlen'] }
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
        bh_bigSepL_elemPlace_shift_succ
          (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
            H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs.zip ws')]
      iframe Hshr0 Hshr_rest
    · iexact Hpool2

private theorem bh_nonZst_unshare_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (E : CoPset) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (F : CoPset),
      ws.length = xs.length → vecElemUnshareMask H_T xs ws ⊆ E →
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt 1 (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) ∗
      NaPool γt F ⊢@{IProp GF}
      |={E}=>
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ∗
        NaPool γt F
  | _, [], [], F, _, _ => by
    rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; iexact Hpool
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | k, x :: xs, (u0, w0) :: ws, F, hlen, hmask => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold vecElemUnshareMask at hmask
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
      bh_bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs.zip ws)]
    iintro ⟨⟨Hshr0, Hrest⟩, Hpool⟩
    imod (H_T.hi_unshare_hiPlace γt (elemPlace ptr elemSz (k + 0)) x w0 u0 E F
        (bh_copset_union_sub_left hmask)) $$
      [Hshr0 Hpool] with ⟨%v0', _, Hown0', Hpool1⟩
    · iframe Hshr0 Hpool
    imod (bh_nonZst_unshare_list H_T γt ptr elemSz E (k + 1) xs ws F hlen
        (bh_copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq,
        bh_bigSepL_elemPlace_shift_succ
          (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i)) ptr elemSz k xs]
      isplitl [Hown0']; · { iexists v0'; iexact Hown0' }
      iexact Hown_rest
    · iexact Hpool2

/-- CoPset unshare mask for `binaryHeapHiTyRelWithSem`: delegates to `vecHiUnshareMask` on `w.1, w.2`. -/
def binaryHeapHiUnshareMask (H_T : HiTyRel T GF Eff pc) (heapSem : SemTyInterp T GF pc)
    (_xs : List H_T.HiTy) (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    CoPset :=
  match extractBinaryHeapVec? u with
  | some u_vec => heapSem.unshareMask u ∪ vecHiUnshareMask H_T heapSem w.1 w.2 u_vec
  | none => heapSem.unshareMask u

theorem binaryHeapHiUnshareMask_sub (H_T : HiTyRel T GF Eff pc) (heapSem : SemTyInterp T GF pc)
    (xs : List H_T.HiTy) (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    binaryHeapHiUnshareMask H_T heapSem xs w u ⊆ ↑syncN := by
  unfold binaryHeapHiUnshareMask
  cases extractBinaryHeapVec? u with
  | none => exact heapSem.unshareMask_sub u
  | some u_vec =>
    exact bh_copset_subset_union (heapSem.unshareMask_sub u)
      (vecHiUnshareMask_sub H_T heapSem w.1 w.2 u_vec)

private theorem binaryHeapOwnRel_wf_lemma (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    binaryHeapOwnRel H_T cmp elemSz elemAl γt xs v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝ := by
  unfold binaryHeapOwnRel
  cases hex : extractBinaryHeapVec? v with
  | none => exact bh_false_entails
  | some _ =>
    iintro _; have hwf := extractBinaryHeapVec?_wf hex
    ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩

private theorem binaryHeapShrRel_wf_lemma (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    binaryHeapShrRel H_T cmp elemSz elemAl γt q xs w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝ := by
  unfold binaryHeapShrRel
  cases hex : extractBinaryHeapVec? u with
  | none => exact bh_false_entails
  | some _ =>
    iintro _; have hwf := extractBinaryHeapVec?_wf hex
    ipureintro; exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩

private theorem binaryHeap_semUnshareMask_le (H_T : HiTyRel T GF Eff pc)
    (heapSem : SemTyInterp T GF pc)
    (xs : List H_T.HiTy) (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    heapSem.unshareMask u ⊆ binaryHeapHiUnshareMask H_T heapSem xs w u := by
  unfold binaryHeapHiUnshareMask
  cases extractBinaryHeapVec? u with
  | none => exact fun _ hx => hx
  | some _ => exact fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx)

private theorem binaryHeap_shareRel_step (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v u : LLBCVal) (E F : CoPset)
    (hsub : ↑syncN ⊆ E) (hsh : ShareRel v u) :
    binaryHeapOwnRel H_T cmp elemSz elemAl γt xs v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit),
        binaryHeapShrRel H_T cmp elemSz elemAl γt 1 xs w u ∗ NaPool γt F := by
  unfold binaryHeapOwnRel binaryHeapShrRel vecOwnRel vecShrRel
  cases hex : extractBinaryHeapVec? v with
  | none => iintro ⟨%hf, _⟩; cases hf
  | some v_vec =>
    have heq := extractBinaryHeapVec?_shareRel_left hex hsh
    subst heq; simp only [hex]
    cases hex_v : extractVecFields? v_vec with
    | none => iintro ⟨⟨%_, %_, %hf⟩, _⟩; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩
      dsimp only
      by_cases hz : elemSz.bytesNat = 0
      · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
        iintro ⟨⟨%rawItems, %hinv, %hp, %hcap, Helems⟩, Hpool⟩
        imod (bh_zst_share_list H_T (hZst hz) γt E hsub rawItems F) $$ [Helems Hpool] with
          ⟨%ws, %hlen, Hshrs, Hpool'⟩
        · iframe Helems Hpool
        imodintro; iexists (rawItems, ws); isplitr [Hpool']
        · isplitr; · { ipureintro; exact hinv }
          isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }; isplitr; · { ipureintro; exact hcap }; iexact Hshrs
        · iexact Hpool'
      · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          iintro ⟨⟨%rawItems, %hinv, %hp, %hle, %hraw⟩, Hpool⟩; subst hraw
          imodintro; iexists ([], []); isplitr [Hpool]
          · isplitr; · { ipureintro; exact hinv }
            isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }; isplitr; · { ipureintro; exact hle }
            ipureintro; exact ⟨rfl, rfl⟩
          · iexact Hpool
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%rawItems, %hinv, %hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Helems⟩, Hpool⟩
          have hstep := bh_nonZst_share_list H_T γt ptr elemSz E hsub 0 rawItems F
          rw [← bh_bigSepL_elemPlace_shift_zero
            (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))] at hstep
          imod hstep $$ [Helems Hpool] with ⟨%ws, %hlen, Hshrs, Hpool'⟩
          · iframe Helems Hpool
          imodintro; iexists (rawItems, ws); isplitr [Hpool']
          · isplitr; · { ipureintro; exact hinv }
            isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }; isplitr; · { ipureintro; exact hle }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            isplitl [Hun]; · iexact Hun
            rw [bh_bigSepL_elemPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)]
            iexact Hshrs
          · iexact Hpool'

private theorem binaryHeap_unshareRel_step (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (xs : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u v' : LLBCVal) (E F : CoPset)
    (hmask : binaryHeapHiUnshareMask H_T heapSem xs w u ⊆ E) (hsh : ShareRel v' u) :
    binaryHeapShrRel H_T cmp elemSz elemAl γt 1 xs w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> binaryHeapOwnRel H_T cmp elemSz elemAl γt xs v' ∗ NaPool γt F := by
  unfold binaryHeapShrRel binaryHeapOwnRel vecShrRel vecOwnRel
  cases hex : extractBinaryHeapVec? u with
  | none => iintro ⟨%hf, _⟩; cases hf
  | some u_vec =>
    have heq := extractBinaryHeapVec?_shareRel_right hex hsh
    subst heq; simp only [hex]
    have hmask_el : vecElemUnshareMask H_T w.1 w.2 ⊆ E := by
      unfold binaryHeapHiUnshareMask vecHiUnshareMask at hmask
      rw [hex] at hmask
      exact bh_copset_union_sub_right (bh_copset_union_sub_right hmask)
    cases hex_v : extractVecFields? u_vec with
    | none => iintro ⟨⟨%_, %hf⟩, _⟩; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩
      dsimp only
      by_cases hz : elemSz.bytesNat = 0
      · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
        iintro ⟨⟨%hinv, ⟨%hp, %hlen⟩, %hcap, Hshrs⟩, Hpool⟩
        imod (bh_zst_unshare_list H_T (hZst hz) γt E w.1 w.2 F hlen hmask_el) $$
          [Hshrs Hpool] with ⟨Howns, Hpool'⟩
        · iframe Hshrs Hpool
        imodintro; isplitr [Hpool']
        · iexists w.1; isplitr; · { ipureintro; exact hinv }
          isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hcap }; iexact Howns
        · iexact Hpool'
      · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          iintro ⟨⟨%hinv, ⟨%hp, _⟩, %hle, %hraw, _⟩, Hpool⟩
          imodintro; isplitr [Hpool]
          · iexists w.1; isplitr; · { ipureintro; exact hinv }
            isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }; ipureintro; exact hraw
          · iexact Hpool
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%hinv, ⟨%hp, %hlen⟩, %hle, %id, %allocSz, %hal, #Hi, Hun, Hshrs⟩, Hpool⟩
          have hstep := bh_nonZst_unshare_list H_T γt ptr elemSz E 0 w.1 w.2 F hlen hmask_el
          rw [← bh_bigSepL_elemPlace_shift_zero
            (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
              H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)] at hstep
          imod hstep $$ [Hshrs Hpool] with ⟨Howns, Hpool'⟩
          · iframe Hshrs Hpool
          imodintro; isplitr [Hpool']
          · iexists w.1; isplitr; · { ipureintro; exact hinv }
            isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            isplitl [Hun]; · iexact Hun
            rw [bh_bigSepL_elemPlace_shift_zero
              (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
            iexact Howns
          · iexact Hpool'

/-- Generic Layer-2 `BinaryHeap<T, Global> ↔ List H_T.HiTy` `HiTyRel` combinator over any
    `BinaryHeapSemBridge` and comparator `cmp : H_T.HiTy → H_T.HiTy → Ordering`. -/
def binaryHeapHiTyRelWithSem (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) : HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel (T := T) (GF := GF) (Eff := Eff) (pc := pc)
    (List H_T.HiTy)
    (List H_T.HiTy × List (LLBCVal × H_T.ShrWit))
    heapSem
    br.zeroShareSteps
    br.noSafePtrs
    (binaryHeapOwnRel H_T cmp elemSz elemAl)
    (binaryHeapShrRel H_T cmp elemSz elemAl)
    (binaryHeapOwnRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_fractional H_T cmp elemSz elemAl)
    (binaryHeapHiUnshareMask H_T heapSem)
    (binaryHeapHiUnshareMask_sub H_T heapSem)
    (binaryHeap_semUnshareMask_le H_T heapSem)
    (binaryHeap_shareRel_step H_T cmp elemSz elemAl hZst)
    (binaryHeap_unshareRel_step H_T cmp elemSz elemAl heapSem hZst)
    (vecDropItree H_T)

/-- Non-ZST specialization of `binaryHeapHiTyRelWithSem`, auto-discharging `VecZstShareSpec`. -/
def binaryHeapHiTyRelNonZst (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hnz : elemSz.bytesNat ≠ 0) : HiTyRel T GF Eff pc :=
  binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br (fun h => absurd h hnz)

@[simp] theorem binaryHeapHiTyRelWithSem_HiTy (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).HiTy = List H_T.HiTy := rfl

theorem binaryHeapHiTyRelWithSem_shareSteps_zero (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) (v : LLBCVal) :
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).semInterp.shareSteps v = 0 ∧
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).semInterp.unshareSteps v = 0 :=
  br.zeroShareSteps v

theorem binaryHeapHiTyRelWithSem_isSized (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hsz : heapSem.resolvedTy.pointee.layout.isSized = true) :
    (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst).semInterp.resolvedTy.pointee.layout.isSized = true :=
  hsz

end Combinator

section X86_64Alias

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Canonical `X86_64` `binaryHeapHiTyRel` over `binaryHeapSemTyInterp_x86_64`. -/
def binaryHeapHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    HiTyRel X86_64 GF Eff pc :=
  binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl
    (binaryHeapSemTyInterp_x86_64 pc) (binaryHeapSemBridge_x86_64 pc) hZst

@[simp] theorem binaryHeapHiTyRel_isSized {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    (binaryHeapHiTyRel H_T cmp elemSz elemAl hZst).semInterp.resolvedTy.pointee.layout.isSized = true := by
  simp [binaryHeapHiTyRel, binaryHeapHiTyRelWithSem, mkNoSafePtrHiTyRel,
    binaryHeapSemTyInterp_x86_64, mkPrimSemTyInterp, binaryHeapResolvedTy, LayoutStrategy.isSized]

end X86_64Alias

end BinaryHeapSemAndCombinator

/-! ## Section 4: Marker Typeclasses (`HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`),
    `PlaceInboundsFor`, `isBinaryHeapTypeDecl`, `evalHiCarrier`, & `SymEraseCompat` -/

section BinaryHeapMarkersAndCarrier

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem binaryHeapHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiPureDrop H_T] :
    HiPureDrop (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) :=
  ⟨fun xs => (vecHiTyRelWithSem_hiPureDrop H_T elemSz elemAl heapSem br hZst).dropItree_eq xs⟩

instance instHiPureDropBinaryHeapWithSem (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiPureDrop H_T] :
    HiPureDrop (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) :=
  binaryHeapHiTyRelWithSem_hiPureDrop H_T cmp elemSz elemAl heapSem br hZst

theorem binaryHeapHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiSend H_T] :
    HiSend (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) := by
  have hsend_vec := vecHiTyRelWithSem_hiSend H_T elemSz elemAl heapSem br hZst
  refine mkNoSafePtrHiTyRel_hiSend (List H_T.HiTy) (List H_T.HiTy × List (LLBCVal × H_T.ShrWit))
    heapSem br.zeroShareSteps br.noSafePtrs
    (binaryHeapOwnRel H_T cmp elemSz elemAl) (binaryHeapShrRel H_T cmp elemSz elemAl)
    (binaryHeapOwnRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_fractional H_T cmp elemSz elemAl)
    (binaryHeapHiUnshareMask H_T heapSem)
    (binaryHeapHiUnshareMask_sub H_T heapSem)
    (binaryHeap_semUnshareMask_le H_T heapSem)
    (binaryHeap_shareRel_step H_T cmp elemSz elemAl hZst)
    (binaryHeap_unshareRel_step H_T cmp elemSz elemAl heapSem hZst)
    (vecDropItree H_T) _ br.semSend (fun γt₁ γt₂ xs v => ?_)
  unfold binaryHeapOwnRel
  cases extractBinaryHeapVec? v with
  | none => exact .rfl
  | some v_vec =>
    iintro ⟨%rawItems, %hinv, Hvec⟩
    iexists rawItems
    isplitr; · ipureintro; exact hinv
    have hown : vecOwnRel H_T elemSz elemAl γt₁ rawItems v_vec ⊢@{IProp GF}
        vecOwnRel H_T elemSz elemAl γt₂ rawItems v_vec :=
      hsend_vec.ownRel_send γt₁ γt₂ rawItems v_vec
    iapply hown; iexact Hvec

instance instHiSendBinaryHeapWithSem (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiSend H_T] :
    HiSend (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) :=
  binaryHeapHiTyRelWithSem_hiSend H_T cmp elemSz elemAl heapSem br hZst

theorem binaryHeapHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiSync H_T] :
    HiSync (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) where
  sem_sync := br.semSync
  shrPlace_split_timeless := br.shrPlace_split_timeless
  shrRel_sync γt₁ γt₂ q xs w u := by
    have hsync_vec := vecHiTyRelWithSem_hiSync H_T elemSz elemAl heapSem br hZst
    change binaryHeapShrRel H_T cmp elemSz elemAl γt₁ q xs w u ⊢@{IProp GF}
      binaryHeapShrRel H_T cmp elemSz elemAl γt₂ q xs w u
    unfold binaryHeapShrRel
    cases extractBinaryHeapVec? u with
    | none => exact .rfl
    | some u_vec =>
      iintro ⟨%hinv, Hvec⟩
      isplitr; · ipureintro; exact hinv
      have hshr : vecShrRel H_T elemSz elemAl γt₁ q w.1 w.2 u_vec ⊢@{IProp GF}
          vecShrRel H_T elemSz elemAl γt₂ q w.1 w.2 u_vec :=
        hsync_vec.shrRel_sync γt₁ γt₂ q w.1 w.2 u_vec
      iapply hshr; iexact Hvec
  shrRel_split_timeless xs w u := by
    have hsync_vec := vecHiTyRelWithSem_hiSync H_T elemSz elemAl heapSem br hZst
    change ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, binaryHeapShrRel H_T cmp elemSz elemAl γt q xs w u ⊣⊢@{IProp GF} Spine ∗ Core q)
    unfold binaryHeapShrRel
    cases extractBinaryHeapVec? u with
    | none =>
      refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
        fun _ => inferInstance, fun _ _ => ?_⟩
      isplit
      · iintro %hf; cases hf
      · iintro ⟨%hf, _⟩; cases hf
    | some u_vec =>
      obtain ⟨Spine_v, Core_v, hper_v, hfrac_v, htim_v, heqv⟩ :=
        hsync_vec.shrRel_split_timeless w.1 w.2 u_vec
      have heqv' : ∀ γt q, vecShrRel H_T elemSz elemAl γt q w.1 w.2 u_vec ⊣⊢@{IProp GF}
          Spine_v ∗ Core_v q := heqv
      refine ⟨iprop(⌜BinaryHeapModelInv cmp w.1 xs⌝ ∗ Spine_v), Core_v,
        inferInstance, hfrac_v, htim_v, fun γt q => ?_⟩
      isplit
      · iintro ⟨%hinv, Hvec⟩
        icases (heqv' γt q).mp $$ Hvec with ⟨#Hsp, Hcore⟩
        isplitr [Hcore]
        · isplitr; · { ipureintro; exact hinv }; iexact Hsp
        · iexact Hcore
      · iintro ⟨⟨%hinv, #Hsp⟩, Hcore⟩
        isplitr; · { ipureintro; exact hinv }
        iapply (heqv' γt q).mpr; iframe Hsp Hcore

instance instHiSyncBinaryHeapWithSem (H_T : HiTyRel T GF Eff pc)
    (cmp : H_T.HiTy → H_T.HiTy → Ordering) (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [HiSync H_T] :
    HiSync (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) :=
  binaryHeapHiTyRelWithSem_hiSync H_T cmp elemSz elemAl heapSem br hZst

/-- Under `LawfulTotalOrd cmp` and `VecElemAgree H_T elemSz`, `binaryHeapHiTyRelWithSem` satisfies
    `HiAgree`: `Vec`'s `HiAgree` equates `rawItems₁ = rawItems₂`, and `isMaxSorted_eq_of_perm`
    uniquely pins `xs₁ = xs₂`! -/
theorem binaryHeapHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc)
    {cmp : H_T.HiTy → H_T.HiTy → Ordering} (hlaw : LawfulTotalOrd cmp)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgree : VecElemAgree H_T elemSz) :
    HiAgree (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) := by
  have hagree_vec := vecHiTyRelWithSem_hiAgree H_T elemSz elemAl heapSem br hZst hlay hsized hAgree
  refine mkNoSafePtrHiTyRel_hiAgree (List H_T.HiTy) (List H_T.HiTy × List (LLBCVal × H_T.ShrWit))
    heapSem br.zeroShareSteps br.noSafePtrs
    (binaryHeapOwnRel H_T cmp elemSz elemAl) (binaryHeapShrRel H_T cmp elemSz elemAl)
    (binaryHeapOwnRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_wf_lemma H_T cmp elemSz elemAl)
    (binaryHeapShrRel_fractional H_T cmp elemSz elemAl)
    (binaryHeapHiUnshareMask H_T heapSem)
    (binaryHeapHiUnshareMask_sub H_T heapSem)
    (binaryHeap_semUnshareMask_le H_T heapSem)
    (binaryHeap_shareRel_step H_T cmp elemSz elemAl hZst)
    (binaryHeap_unshareRel_step H_T cmp elemSz elemAl heapSem hZst)
    (vecDropItree H_T) _ ?_ ?_
  · intro γt xs₁ xs₂ v
    unfold binaryHeapOwnRel
    cases extractBinaryHeapVec? v with
    | none => iintro %hf _; cases hf
    | some v_vec =>
      iintro ⟨%raw₁, %hinv₁, Hvec₁⟩ ⟨%raw₂, %hinv₂, Hvec₂⟩
      have hown_ag : vecOwnRel H_T elemSz elemAl γt raw₁ v_vec -∗
          vecOwnRel H_T elemSz elemAl γt raw₂ v_vec -∗ (⌜raw₁ = raw₂⌝ : IProp GF) :=
        hagree_vec.ownRel_agree γt raw₁ raw₂ v_vec
      icases hown_ag $$ Hvec₁ Hvec₂ with %hraw_eq
      ipureintro
      exact isMaxSorted_eq_of_perm hlaw hinv₁.2.2 hinv₂.2.2
        (hinv₁.2.1.symm.trans (hraw_eq ▸ hinv₂.2.1))
  · intro γt q₁ q₂ xs₁ xs₂ w₁ w₂ u
    unfold binaryHeapShrRel
    cases extractBinaryHeapVec? u with
    | none => iintro %hf _; cases hf
    | some u_vec =>
      iintro ⟨%hinv₁, Hvec₁⟩ ⟨%hinv₂, Hvec₂⟩
      have hshr_ag : vecShrRel H_T elemSz elemAl γt q₁ w₁.1 w₁.2 u_vec -∗
          vecShrRel H_T elemSz elemAl γt q₂ w₂.1 w₂.2 u_vec -∗ (⌜w₁.1 = w₂.1⌝ : IProp GF) :=
        hagree_vec.shrRel_agree γt q₁ q₂ w₁.1 w₂.1 w₁.2 w₂.2 u_vec
      icases hshr_ag $$ Hvec₁ Hvec₂ with %hraw_eq
      ipureintro
      exact isMaxSorted_eq_of_perm hlaw hinv₁.2.2 hinv₂.2.2
        (hinv₁.2.1.symm.trans (hraw_eq ▸ hinv₂.2.1))

theorem placeInboundsFor_binaryHeapHiTyRelWithSem
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (heapAl : Align)
    (hlay_heap : heapSem.resolvedTy.ty.layout? T =
      some (.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (p_h : MrPlace) :
    PlaceInboundsFor (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) p_h =
      iprop(⌜SizedPlaceAddrBounds T p_h ((Target.ptrSize T).mulNat 3) heapAl⌝ ∗
        live_place_inbounds T p_h ((Target.ptrSize T).mulNat 3)) :=
  placeInboundsFor_vecHiTyRelWithSem H_T elemSz elemAl heapSem br hZst heapAl hlay_heap p_h

theorem placeInboundsFor_binaryHeapHiTyRelWithSem_live
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align)
    (heapSem : SemTyInterp T GF pc) (br : BinaryHeapSemBridge pc heapSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (heapAl : Align)
    (hlay_heap : heapSem.resolvedTy.ty.layout? T =
      some (.Sized ((Target.ptrSize T).mulNat 3) heapAl))
    (p_h : MrPlace) :
    PlaceInboundsFor (binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst) p_h ⊢@{IProp GF}
      live_place_inbounds T p_h ((Target.ptrSize T).mulNat 3) := by
  rw [placeInboundsFor_binaryHeapHiTyRelWithSem H_T cmp elemSz elemAl heapSem br hZst heapAl hlay_heap]
  iintro ⟨_, #H⟩; iexact H

/-- Recognize Charon `0.1.341` `alloc::collections::binary_heap::BinaryHeap<T, A>` `TypeDecl`s. -/
def isBinaryHeapTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.diagnosticItem? == some "BinaryHeap")
    (Bool.or (Bool.and (isRealAllocItem krate td.itemMeta) (td.itemMeta.shortName == "BinaryHeap"))
      (td.itemMeta.name == "alloc::collections::binary_heap::BinaryHeap"))

/-- Layer `BinaryHeap<T, A> ↦ List T` onto any base `AdtCarrierMap`. -/
def adtMapWithBinaryHeap (krate : Crate)
    (base : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  fun id argCarriers cs =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      if isBinaryHeapTypeDecl krate td then some (List (argCarriers.headD Unit))
      else base id argCarriers cs
    | none => base id argCarriers cs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Evaluate `evalHiCarrier` on any `BinaryHeap<elemTy, ...>` ADT symbolic type (with arbitrary
    Charon `0.1.341` trait clauses `trs`) whenever `adtMap` maps `heapId` to `List (argCarriers.headD Unit)`. -/
theorem evalHiCarrier_binaryHeap_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap}
    {heapId : TypeDeclId} {rs : List RegionVar} {elemTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {fuel : Nat}
    (hadt_heap : ∀ argCarriers, adtMap heapId argCarriers cs = some (List (argCarriers.headD Unit))) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt heapId rs (elemTy :: ts_rest) cs trs) adtMap fuel =
      List (evalHiCarrier krate fd tyCarriers constVals dicts elemTy adtMap fuel) := by
  simp only [evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only
  rw [hadt_heap]
  rw [List.attach_cons, List.map_cons]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem carrier_binaryHeap_adt {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    {heapId : TypeDeclId} {rs : List RegionVar} {elemTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    (hadt_heap : ∀ argCarriers, ctx.adtMap heapId argCarriers cs = some (List (argCarriers.headD Unit))) :
    ctx.carrier (.adt heapId rs (elemTy :: ts_rest) cs trs) = List (ctx.carrier elemTy) :=
  evalHiCarrier_binaryHeap_adt hadt_heap

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalHiCarrier_binaryHeap_typeVar0 {krate : Crate} {fd : FunDecl}
    {adtMap : AdtCarrierMap}
    {heapId : TypeDeclId} {rs : List RegionVar} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    (hnt : 0 < fd.generics.numTypes)
    (hadt_heap : ∀ argCarriers, adtMap heapId argCarriers cs = some (List (argCarriers.headD Unit)))
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt heapId rs (.typeVar 0 :: ts_rest) cs trs) adtMap 64 =
      List (tyCarriers ⟨0, hnt⟩) := by
  rw [evalHiCarrier_binaryHeap_adt hadt_heap]
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [hnt]

/-- `HiCarrierBridge` element-wise compatibility for `BinaryHeap<elemTy, ...>`:
    relates `xs_l1 : List (ctx.carrier elemTy)` with `xs_hi : List H_T.HiTy` via
    `List.Forall₂ (bridge.rel elemTy H_T hres_T)` (an `abbrev` for `VecBridgeRel`). -/
abbrev BinaryHeapBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (heapTy elemTy : SymTy) (H_T H_heap : HiTyRel T GF Eff pc)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_heap : env.resolve? heapTy = some H_heap)
    (hcar_heap : ctx.carrier heapTy = List (ctx.carrier elemTy))
    (hHi_heap : H_heap.HiTy = List H_T.HiTy) : Prop :=
  VecBridgeRel env ctx bridge heapTy elemTy H_T H_heap hres_T hres_heap hcar_heap hHi_heap

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_forall2_heq_left {α₁ α₂ β : Type} (hα : α₁ = α₂)
    (R₁ : α₁ → β → Prop) (R₂ : α₂ → β → Prop)
    (hR : ∀ (x₁ : α₁) (x₂ : α₂) (y : β), HEq x₁ x₂ → (R₁ x₁ y ↔ R₂ x₂ y))
    (xs₁ : List α₁) (xs₂ : List α₂) (ys : List β) (hxs : HEq xs₁ xs₂) :
    List.Forall₂ R₁ xs₁ ys ↔ List.Forall₂ R₂ xs₂ ys := by
  subst hα; cases hxs
  exact ⟨fun h => h.imp (fun {a b} hab => (hR a a b HEq.rfl).mp hab),
    fun h => h.imp (fun {a b} hab => (hR a a b HEq.rfl).mpr hab)⟩

/-- Construct `SymEraseCompat env ctx bridge heapTy H_heap` for Charon `0.1.341`
    `BinaryHeap<elemTy, allocTy>` (`Cl = 5` non-empty trait clauses!) whenever `env.resolve?`
    and `BinaryHeapBridgeRel` depend only on `(heapId, elemTy.eraseSlotTy)` across borrow-free
    `.adt heapId rs' ts' cs' trs'` types sharing `heapTy.eraseSlotTy`. -/
theorem symEraseCompat_binaryHeap_adt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    {heapId : TypeDeclId} {rs : List RegionVar} {elemTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    {H_T H_heap : HiTyRel T GF Eff pc}
    (_hnb_el : elemTy.hasBorrows = false)
    (hres_T : env.resolve? elemTy = some H_T)
    (hres_heap : env.resolve? (.adt heapId rs (elemTy :: ts_rest) cs trs) = some H_heap)
    (hHi : H_heap.HiTy = List H_T.HiTy)
    (hadt_heap : ∀ argCarriers, ctx.adtMap heapId argCarriers cs = some (List (argCarriers.headD Unit)))
    (hbr_self : BinaryHeapBridgeRel env ctx bridge
      (.adt heapId rs (elemTy :: ts_rest) cs trs) elemTy H_T H_heap hres_T hres_heap
      (carrier_binaryHeap_adt ctx hadt_heap) hHi)
    (her_elem : SymEraseCompat env ctx bridge elemTy H_T)
    (hres_other : ∀ (rs' : List RegionVar) (el' : SymTy) (ts_r' : List SymTy) (trs' : List SymTraitRef)
      (_hnb' : el'.hasBorrows = false) (_her_el : el'.eraseSlotTy = elemTy.eraseSlotTy)
      (hres_el' : env.resolve? el' = some H_T),
      ∃ hres_h' : env.resolve? (.adt heapId rs' (el' :: ts_r') cs trs') = some H_heap,
        BinaryHeapBridgeRel env ctx bridge
          (.adt heapId rs' (el' :: ts_r') cs trs') el' H_T H_heap hres_el' hres_h'
          (carrier_binaryHeap_adt ctx hadt_heap) hHi) :
    SymEraseCompat env ctx bridge (.adt heapId rs (elemTy :: ts_rest) cs trs) H_heap := by
  intro τ' hnb' her'
  cases τ' with
  | scalar _ | tuple _ | array _ _ | slice _ | box _ | rawPtr _ _
  | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    simp [SymTy.eraseSlotTy] at her'
  | ref _ _ _ =>
    simp [SymTy.hasBorrows] at hnb'
  | pattern _ _ =>
    simp [SymTy.eraseSlotTy] at her'
  | adt id' rs' ts' cs' trs' =>
    have hhead : id' = heapId ∧ cs' = cs ∧
        ts'.attach.map (fun ⟨x, _⟩ => x.eraseSlotTy) =
          (elemTy :: ts_rest).attach.map (fun ⟨x, _⟩ => x.eraseSlotTy) := by
      simp only [SymTy.eraseSlotTy, SymTy.adt.injEq] at her'
      exact ⟨her'.1, her'.2.2.2.1, her'.2.2.1⟩
    rcases hhead with ⟨rfl, rfl, hts_map⟩
    cases ts' with
    | nil => simp [List.attach_cons] at hts_map
    | cons el' ts_r' =>
      simp only [List.attach_cons, List.map_cons, List.cons.injEq] at hts_map
      have hnb_el' : el'.hasBorrows = false := by
        simp only [SymTy.hasBorrows, List.attach_cons, List.any_cons, Bool.or_eq_false_iff] at hnb'
        exact hnb'.1.2.1
      obtain ⟨hres_el', hrel_el'⟩ := her_elem el' hnb_el' hts_map.1
      obtain ⟨hres_h', hbr_h'⟩ := hres_other rs' el' ts_r' trs' hnb_el' hts_map.1 hres_el'
      refine ⟨hres_h', ?_⟩
      intro a b ⟨hres_v, hrel_ab⟩
      have hrv_eq : hres_v = hres_heap := Subsingleton.elim _ _
      subst hrv_eq
      have hf2 := (hbr_self a b).mp hrel_ab
      apply (hbr_h' _ b).mpr
      have hcar_el_eq : ctx.carrier elemTy = ctx.carrier el' :=
        ctx.carrier_eq_of_eraseSlotTy_eq hts_map.1.symm
      let hcar1 := carrier_binaryHeap_adt ctx (elemTy := elemTy) (ts_rest := ts_rest)
        (rs := rs) (trs := trs) hadt_heap
      let hcar2 := carrier_binaryHeap_adt ctx (elemTy := el') (ts_rest := ts_r')
        (rs := rs') (trs := trs') hadt_heap
      have hheq : HEq (cast hcar1 a)
          (cast hcar2 (cast (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a)) :=
        (cast_heq hcar1 a).trans ((cast_heq (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a).symm.trans
          (cast_heq hcar2 _).symm)
      have hf2' : List.Forall₂
          (fun x' y => bridge.rel elemTy H_T hres_T (cast hcar_el_eq.symm x') y)
          (cast hcar2 (cast (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a))
          (cast hHi b) := by
        refine (list_forall2_heq_left hcar_el_eq
          (bridge.rel elemTy H_T hres_T)
          (fun x' y => bridge.rel elemTy H_T hres_T (cast hcar_el_eq.symm x') y)
          (fun x₁ x₂ _ hx => ?_) _ _ _ hheq).mp hf2
        have hcx : x₁ = cast hcar_el_eq.symm x₂ :=
          eq_of_heq (hx.trans (cast_heq hcar_el_eq.symm x₂).symm)
        rw [hcx]
      exact hf2'.imp fun {x' y} hxy => by
        have hr := hrel_el' (cast hcar_el_eq.symm x') y ⟨hres_T, hxy⟩
        simpa [cast_cast, cast_eq] using hr

end BinaryHeapMarkersAndCarrier

/-! ## Section 5: Resourceful Separation-Logic `BinaryHeap` Accessor & Update Bridges -/

section BinaryHeapOperationsBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Extract the pure `IsMaxSorted cmp xs` invariant from `binaryHeapOwnRel`. -/
theorem binaryHeapOwnRel_extract_isMaxSorted
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    binaryHeapOwnRel H_T cmp elemSz elemAl γt xs v ⊢@{IProp GF}
      ⌜IsMaxSorted cmp xs⌝ ∗ binaryHeapOwnRel H_T cmp elemSz elemAl γt xs v := by
  unfold binaryHeapOwnRel
  cases extractBinaryHeapVec? v with
  | none => exact bh_false_entails
  | some _ =>
    iintro ⟨%rawItems, %hinv, Hvec⟩
    isplitr; · ipureintro; exact hinv.2.2
    iexists rawItems; isplitr; · { ipureintro; exact hinv }; iexact Hvec

/-- Extract the pure `IsMaxSorted cmp xs` invariant from `binaryHeapShrRel`. -/
theorem binaryHeapShrRel_extract_isMaxSorted
    (H_T : HiTyRel T GF Eff pc) (cmp : H_T.HiTy → H_T.HiTy → Ordering)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    binaryHeapShrRel H_T cmp elemSz elemAl γt q xs w u ⊢@{IProp GF}
      ⌜IsMaxSorted cmp xs⌝ ∗ binaryHeapShrRel H_T cmp elemSz elemAl γt q xs w u := by
  unfold binaryHeapShrRel
  cases extractBinaryHeapVec? u with
  | none => exact bh_false_entails
  | some _ =>
    iintro ⟨%hinv, Hvec⟩
    isplitr; · ipureintro; exact hinv.2.2
    isplitr; · { ipureintro; exact hinv }; iexact Hvec

/-- Resourceful shared-borrow root accessor for `BinaryHeap::peek(&'a self) -> Option<&'a T>`
    on non-ZST elements (`elemSz.bytesNat ≠ 0`):
    when `xs = hd :: rest`, `LawfulTotalOrd cmp` guarantees `w.1[0] = hd` at physical address
    `elemPlace ptr elemSz 0`, yielding `H_T.shrHiPlace γt q (elemPlace ptr elemSz 0) hd w₀ u₀`
    together with a magic wand restoring `binaryHeapShrRel`! -/
theorem binaryHeapShrRel_peek_some_acc
    (H_T : HiTyRel T GF Eff pc) {cmp : H_T.HiTy → H_T.HiTy → Ordering}
    (hlaw : LawfulTotalOrd cmp) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp)
    (hd : H_T.HiTy) (rest : List H_T.HiTy)
    (w : List H_T.HiTy × List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    binaryHeapShrRel H_T cmp elemSz elemAl γt q (hd :: rest) w u ⊢@{IProp GF}
      ∃ (u_vec : LLBCVal) (ptr : MrPtr) (cap len : Int)
        (w₀ : H_T.ShrWit) (u₀ : LLBCVal),
        ⌜extractBinaryHeapVec? u = some u_vec ∧
          extractVecFields? u_vec = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len (rest.length + 1) ∧
          len ≤ cap⌝ ∗
        H_T.shrHiPlace γt q (elemPlace ptr elemSz 0) hd w₀ u₀ ∗
        (H_T.shrHiPlace γt q (elemPlace ptr elemSz 0) hd w₀ u₀ -∗
          binaryHeapShrRel H_T cmp elemSz elemAl γt q (hd :: rest) w u) := by
  unfold binaryHeapShrRel
  cases hex : extractBinaryHeapVec? u with
  | none => exact bh_false_entails
  | some u_vec =>
    dsimp only
    iintro ⟨%hinv, Hvec⟩
    obtain ⟨rtail, hraw_eq, _⟩ :=
      isMaxHeap_cons_of_perm_isMaxSorted hlaw hinv.1 hinv.2.1 hinv.2.2
    have h0 : 0 < w.1.length := by rw [hraw_eq]; simp
    have hlen_eq : w.1.length = rest.length + 1 := by simpa using hinv.2.1.length_eq
    have hget0 : w.1[0]'h0 = hd := by simp [hraw_eq]
    have hacc := vecShrRel_index_acc H_T elemSz elemAl hnz γt q w.1 w.2 u_vec h0
    rw [hget0, hlen_eq] at hacc
    icases hacc $$ Hvec with
      ⟨%ptr, %cap, %len, %hiw, %⟨hex_v, hhdr, _, hle⟩, Hshr0, Hclose⟩
    iexists u_vec, ptr, cap, len, (w.2[0]'hiw).2, (w.2[0]'hiw).1
    isplitr; · ipureintro; exact ⟨rfl, hex_v, hhdr, hle⟩
    isplitl [Hshr0]; · iexact Hshr0
    iintro Hshr0'
    isplitr; · ipureintro; exact hinv
    iapply Hclose; iexact Hshr0'

/-- Reassemble `binaryHeapOwnRel` after `BinaryHeap::push`: given `vecOwnRel` on `rawItems'`
    (e.g. `heapPushRaw cmp rawItems item` after `Vec::push` + `sift_up`), produces
    `binaryHeapOwnRel` at `listInsertMaxBy cmp item xs`. -/
theorem binaryHeapOwnRel_of_push_raw
    (H_T : HiTyRel T GF Eff pc) {cmp : H_T.HiTy → H_T.HiTy → Ordering}
    (hlaw : LawfulTotalOrd cmp) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs rawItems rawItems' : List H_T.HiTy) (item : H_T.HiTy)
    (v' v_vec' : LLBCVal)
    (hex' : extractBinaryHeapVec? v' = some v_vec')
    (hsort_xs : IsMaxSorted cmp xs)
    (hperm_old : rawItems.Perm xs)
    (hheap_new : IsMaxHeap cmp rawItems')
    (hperm_new : rawItems'.Perm (item :: rawItems)) :
    vecOwnRel H_T elemSz elemAl γt rawItems' v_vec' ⊢@{IProp GF}
      binaryHeapOwnRel H_T cmp elemSz elemAl γt (listInsertMaxBy cmp item xs) v' := by
  unfold binaryHeapOwnRel; rw [hex']
  iintro Hvec
  iexists rawItems'
  isplitr
  · ipureintro
    exact ⟨hheap_new,
      (hperm_new.trans (hperm_old.cons item)).trans (listInsertMaxBy_perm cmp item xs).symm,
      listInsertMaxBy_isMaxSorted hlaw item hsort_xs⟩
  · iexact Hvec

/-- Reassemble `binaryHeapOwnRel` after `BinaryHeap::pop` on non-empty `hd :: rest`:
    given `vecOwnRel` on `rawItems'` (`IsMaxHeap cmp rawItems' ∧ rawItems'.Perm rest`),
    produces `binaryHeapOwnRel` at `rest`. -/
theorem binaryHeapOwnRel_of_pop_raw
    (H_T : HiTyRel T GF Eff pc) {cmp : H_T.HiTy → H_T.HiTy → Ordering}
    (hlaw : LawfulTotalOrd cmp) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (hd : H_T.HiTy) (rest rawItems' : List H_T.HiTy)
    (v' v_vec' : LLBCVal)
    (hex' : extractBinaryHeapVec? v' = some v_vec')
    (hsort : IsMaxSorted cmp (hd :: rest))
    (hheap_new : IsMaxHeap cmp rawItems')
    (hperm_new : rawItems'.Perm rest) :
    vecOwnRel H_T elemSz elemAl γt rawItems' v_vec' ⊢@{IProp GF}
      binaryHeapOwnRel H_T cmp elemSz elemAl γt rest v' := by
  unfold binaryHeapOwnRel; rw [hex']
  iintro Hvec
  iexists rawItems'
  isplitr
  · ipureintro
    exact ⟨hheap_new, hperm_new, (isMaxSorted_head_max hlaw hsort).2⟩
  · iexact Hvec

end BinaryHeapOperationsBridges

/-! ## Section 6: Silent Kernel Sanity Canaries -/

section BinaryHeapHiRelCanaries

private example :
    let cmpRev := reverseTotalCmp intTotalCmp
    let xs := listInsertMaxBy cmpRev 2 (listInsertMaxBy cmpRev 5 (listInsertMaxBy cmpRev 1 []))
    xs = [1, 2, 5] ∧
    IsMaxSorted cmpRev xs ∧
    IsMaxHeap cmpRev (heapPushRaw cmpRev (heapPushRaw cmpRev (heapPushRaw cmpRev [] 5) 1) 2) ∧
    (heapPushRaw cmpRev (heapPushRaw cmpRev (heapPushRaw cmpRev [] 5) 1) 2).head? = some 1 := by
  have hlaw := reverseTotalCmp_lawful intTotalCmp_lawful
  have hs0 : IsMaxSorted (reverseTotalCmp intTotalCmp) [] := isMaxSorted_nil _
  have hs1 := listInsertMaxBy_isMaxSorted hlaw 1 hs0
  have hs2 := listInsertMaxBy_isMaxSorted hlaw 5 hs1
  have hs3 := listInsertMaxBy_isMaxSorted hlaw 2 hs2
  have hh0 : IsMaxHeap (reverseTotalCmp intTotalCmp) [] := isMaxHeap_nil _
  have hh1 := heapPushRaw_isMaxHeap hlaw hh0 5
  have hh2 := heapPushRaw_isMaxHeap hlaw hh1 1
  have hh3 := heapPushRaw_isMaxHeap hlaw hh2 2
  exact ⟨rfl, hs3, hh3, rfl⟩

end BinaryHeapHiRelCanaries

end Aeneas.Stdlib
