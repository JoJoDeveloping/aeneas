/-
  Wave-6B AoC 2024 Day 18 (`M88`): Pure 71×71 Grid BFS Shortest-Path & Binary-Search Mathematics
  (`Proofs.Aeneas.Aoc.Aoc2024Day18Math`).

  Ports and extends the pure mathematical specification and invariant theory from
  `aoc-verify/proofs/Aoc2024Day18/{Spec,Proof}.lean` into Lean 4.36 over `Aeneas.Std`
  (`I32`, `Usize`, `List Bool`, `List (I32 × I32)`, `List (I32 × I32 × Usize)`):
  1. 71×71 grid bounds (`InBounds`, `ValidBytes`), obstacle prefixes (`blocked`, `blocked_zero`,
     `blocked_succ`, `blocked_mono`, `blocked_false_mono`), and 4-neighbor paths (`Adj`,
     `ReachableIn`, `IsShortestDist`, `Unreachable`, `IsShortestDist.lt_grid_size`).
  2. BFS frontier invariants (`BfsInv`, `BfsInnerInv`, `bfsMeasure`, `reachable_crossing`) with
     initial invariant (`bfsInv_init`), pop/finish transitions (`bfsInnerInv_of_bfsInv`,
     `bfsInv_of_bfsInnerInv`), neighbor push/skip transitions (`shortest_dist_push_neighbor`,
     `bfsInnerInv_push_dir`, `bfsInnerInv_skip_dir`, `bfsMeasure_push_le`), optimal target
     pop (`isShortestDist_of_bfsInv_head`), and empty-queue unreachability
     (`unreachable_of_bfsInv_nil`).
  3. Binary-search (`part2` / `first_blocking`) monotonicity, invariant preservation
     (`FirstBlockingInv`, `firstBlockingInv_init`, `firstBlockingInv_step_some`,
     `firstBlockingInv_step_none`), and least-blocking-cutoff optimality
     (`firstBlocking_done`, `firstBlocking_is_least_cutoff`).
-/
import Batteries
import Proofs.Aeneas.Std.ScalarOps

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Aoc.Aoc2024Day18

open Aeneas.Std
open MiniRust.LLBC

/-! ## Section 1: 71×71 Grid Coordinates, Scalar Constants, and Obstacle Prefixes -/

/-- Queue entry `(x, y, steps)` stored in the BFS `VecDeque`. -/
abbrev BfsNode : Type := I32 × I32 × Usize

/-- Grid side length (`71`). -/
abbrev gridDim : Nat := 71

/-- Grid cell count (`71 * 71 = 5041`). -/
abbrev gridArea : Nat := 71 * 71

/-- Canonical `I32` constants used in 4-direction grid steps and target `(70, 70)`. -/
def i32Zero : I32 := ⟨BitVec.ofInt 32 0⟩
def i32One : I32 := ⟨BitVec.ofInt 32 1⟩
def i32NegOne : I32 := ⟨BitVec.ofInt 32 (-1)⟩
def i32Seventy : I32 := ⟨BitVec.ofInt 32 70⟩
def usizeZero : Usize := ⟨BitVec.ofNat 64 0⟩

@[simp] theorem i32Zero_val : i32Zero.val = 0 := by decide
@[simp] theorem i32One_val : i32One.val = 1 := by decide
@[simp] theorem i32NegOne_val : i32NegOne.val = -1 := by decide
@[simp] theorem i32Seventy_val : i32Seventy.val = 70 := by decide
@[simp] theorem usizeZero_toNat : usizeZero.toNat = 0 := by decide
@[simp] theorem usizeZero_val : usizeZero.val = 0 := by decide

/-- Coordinates `(x, y)` lie inside the 71×71 grid `[0, 71) × [0, 71)`. -/
def InBounds (x y : Nat) : Prop := x < 71 ∧ y < 71

/-- Linear row-major index `y * 71 + x` lies strictly below `71 * 71` whenever `InBounds x y`. -/
theorem linearIdx_lt_of_inBounds {x y : Nat} (h : InBounds x y) :
    y * 71 + x < 71 * 71 := by
  rcases h with ⟨hx, hy⟩
  omega

/-- Row-major encoding `y * 71 + x` is injective on `InBounds` coordinates. -/
theorem inBounds_linearIdx_inj {x₁ y₁ x₂ y₂ : Nat}
    (h₁ : InBounds x₁ y₁) (h₂ : InBounds x₂ y₂)
    (heq : y₁ * 71 + x₁ = y₂ * 71 + x₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases h₁ with ⟨hx₁, hy₁⟩
  rcases h₂ with ⟨hx₂, hy₂⟩
  omega

/-- All byte coordinates in `bytes` lie inside `[0, 71) × [0, 71)`. -/
def ValidBytes (bytes : List (I32 × I32)) : Prop :=
  ∀ p ∈ bytes, 0 ≤ p.1.val ∧ p.1.val < 71 ∧ 0 ≤ p.2.val ∧ p.2.val < 71

/-- Whether cell `(x, y)` is blocked by any of the first `k` fallen bytes. -/
def blocked (bytes : List (I32 × I32)) (k : Nat) (x y : Nat) : Bool :=
  (bytes.take k).any fun p => p.1.val == (x : Int) && p.2.val == (y : Int)

/-- Zero fallen bytes leave every cell unblocked. -/
@[simp]
theorem blocked_zero (bytes : List (I32 × I32)) (x y : Nat) :
    blocked bytes 0 x y = false := by
  simp [blocked]

/-- Adding byte `k` blocks cell `(x, y)` iff it was already blocked or byte `k` lands at `(x, y)`. -/
theorem blocked_succ (bytes : List (I32 × I32)) {k : Nat} (hk : k < bytes.length)
    (x y : Nat) :
    blocked bytes (k + 1) x y =
      (blocked bytes k x y ||
        (bytes[k].1.val == (x : Int) && bytes[k].2.val == (y : Int))) := by
  induction k generalizing bytes with
  | zero =>
    cases bytes with
    | nil => simp at hk
    | cons hd tl => simp [blocked]
  | succ k ih =>
    cases bytes with
    | nil => simp at hk
    | cons hd tl =>
      have hk' : k < tl.length := by simp at hk; omega
      have ih' := ih tl hk'
      simp only [blocked, List.take_succ_cons, List.any_cons, List.getElem_cons_succ] at ih' ⊢
      rw [ih', Bool.or_assoc]

/-- Blocking is monotone in the byte prefix length `k`. -/
theorem blocked_mono {bytes : List (I32 × I32)} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {x y : Nat} (h : blocked bytes k₁ x y = true) :
    blocked bytes k₂ x y = true := by
  simp only [blocked, List.any_eq_true] at h ⊢
  rcases h with ⟨p, hp, hpred⟩
  exact ⟨p, (List.take_sublist_take_left hk).mem hp, hpred⟩

/-- Unblocked cells remain unblocked for smaller byte prefixes. -/
theorem blocked_false_mono {bytes : List (I32 × I32)} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂)
    {x y : Nat} (h : blocked bytes k₂ x y = false) :
    blocked bytes k₁ x y = false := by
  cases hb : blocked bytes k₁ x y with
  | false => rfl
  | true =>
    have h₂ := blocked_mono hk hb
    rw [h₂] at h
    cases h

theorem getElem!_list_set_self {α : Type} [Inhabited α] (l : List α) (i : Nat) (v : α)
    (hi : i < l.length) : (l.set i v)[i]! = v := by
  rw [getElem!_pos _ i (by simpa using hi), List.getElem_set_self (by simpa using hi)]

theorem getElem!_list_set_ne {α : Type} [Inhabited α] (l : List α) (i j : Nat) (v : α)
    (hj : j < l.length) (hne : i ≠ j) : (l.set i v)[j]! = l[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), List.getElem_set_ne (by omega), ← getElem!_pos l j hj]

/-- Fresh `false`-filled 71×71 grid matches `blocked bytes 0`. -/
theorem grid_replicate_false_matches_blocked_zero (bytes : List (I32 × I32)) :
    ∀ x y, InBounds x y →
      (List.replicate (71 * 71) false)[y * 71 + x]! = blocked bytes 0 x y := by
  intro x y hxy
  have hlt := linearIdx_lt_of_inBounds hxy
  have hlen : y * 71 + x < (List.replicate (71 * 71) false).length := by
    rw [List.length_replicate]; exact hlt
  rw [getElem!_pos (List.replicate (71 * 71) false) (y * 71 + x) hlen, List.getElem_replicate,
      blocked_zero]

/-- Marking byte `k` (`bytes[k] = (bx, by_)`) at `by_.val.toNat * 71 + bx.val.toNat` advances the
    grid obstacle-representation invariant from `k` to `k + 1`. -/
theorem grid_mark_byte_step
    {bytes : List (I32 × I32)} {grid : List Bool} {k : Nat}
    (hgrid : grid.length = 71 * 71)
    (hk : k < bytes.length)
    (hvalid : ValidBytes bytes)
    (hinv : ∀ x y, InBounds x y → grid[y * 71 + x]! = blocked bytes k x y) :
    let p := bytes[k]
    let idx := p.2.val.toNat * 71 + p.1.val.toNat
    (grid.set idx true).length = 71 * 71 ∧
    ∀ x y, InBounds x y →
      (grid.set idx true)[y * 71 + x]! = blocked bytes (k + 1) x y := by
  dsimp only
  refine ⟨by simp [hgrid], ?_⟩
  intro x y hxy
  have hp := hvalid bytes[k] (List.getElem_mem hk)
  rcases hp with ⟨hpx0, hpx71, hpy0, hpy71⟩
  have hpib : InBounds bytes[k].1.val.toNat bytes[k].2.val.toNat := ⟨by omega, by omega⟩
  have hidx_lt : bytes[k].2.val.toNat * 71 + bytes[k].1.val.toNat < grid.length := by
    rw [hgrid]; exact linearIdx_lt_of_inBounds hpib
  have hyx_lt : y * 71 + x < grid.length := by
    rw [hgrid]; exact linearIdx_lt_of_inBounds hxy
  rw [blocked_succ bytes hk x y]
  by_cases heq : y * 71 + x = bytes[k].2.val.toNat * 71 + bytes[k].1.val.toNat
  · have hcoords := inBounds_linearIdx_inj hxy hpib heq
    rw [heq, getElem!_list_set_self _ _ _ hidx_lt, hcoords.1, hcoords.2]
    have hx_eq : (bytes[k].1.val == (bytes[k].1.val.toNat : Int)) = true := by
      rw [beq_iff_eq]; omega
    have hy_eq : (bytes[k].2.val == (bytes[k].2.val.toNat : Int)) = true := by
      rw [beq_iff_eq]; omega
    rw [hx_eq, hy_eq, Bool.true_and, Bool.or_true]
  · rw [getElem!_list_set_ne _ _ _ _ hyx_lt (Ne.symm heq), hinv x y hxy]
    have hne_b : (bytes[k].1.val == (x : Int) && bytes[k].2.val == (y : Int)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : bytes[k].1.val = (x : Int)
      · right
        intro h2
        apply heq
        omega
      · left; exact h1
    rw [hne_b, Bool.or_false]

/-! ## Section 2: 4-Neighbor Adjacency, Reachability, and Shortest-Path Bounds -/

/-- 4-neighbor grid adjacency on `Nat` coordinates. -/
def Adj (x1 y1 x2 y2 : Nat) : Prop :=
  (x2 = x1 + 1 ∧ y2 = y1) ∨
  (x2 = x1 ∧ y2 = y1 + 1) ∨
  (x1 = x2 + 1 ∧ y2 = y1) ∨
  (x2 = x1 ∧ y1 = y2 + 1)

/-- `(x, y)` is reachable from `(0, 0)` in `d` steps avoiding obstacles `obs`. -/
inductive ReachableIn (obs : Nat → Nat → Bool) : Nat → Nat → Nat → Prop where
  | zero : !obs 0 0 → ReachableIn obs 0 0 0
  | step {x y nx ny d : Nat} :
      ReachableIn obs x y d →
      Adj x y nx ny →
      InBounds nx ny →
      !obs nx ny →
      ReachableIn obs nx ny (d + 1)

/-- Every reachable cell lies within `[0, 71) × [0, 71)`. -/
theorem ReachableIn.inBounds {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn obs x y d) : InBounds x y := by
  cases h with
  | zero _ => exact ⟨by decide, by decide⟩
  | step _ _ hib _ => exact hib

/-- Every reachable cell is obstacle-free (`obs x y = false`). -/
theorem ReachableIn.not_obs {obs : Nat → Nat → Bool} {x y d : Nat}
    (h : ReachableIn obs x y d) : obs x y = false := by
  cases h with
  | zero h0 => simpa using h0
  | step _ _ _ hobs => simpa using hobs

/-- Monotonicity of reachability under weakening obstacles (`obs₁ ⊆ obs₂`). -/
theorem ReachableIn.mono {obs₁ obs₂ : Nat → Nat → Bool}
    (h : ∀ x y, obs₁ x y = true → obs₂ x y = true)
    {x y d : Nat} (hr : ReachableIn obs₂ x y d) :
    ReachableIn obs₁ x y d := by
  induction hr with
  | zero h0 =>
    apply ReachableIn.zero
    cases hb : obs₁ 0 0 with
    | false => rfl
    | true =>
      have h2 := h 0 0 hb
      simp [h2] at h0
  | step _ hadj hib hobs ih =>
    apply ReachableIn.step ih hadj hib
    cases hb : obs₁ _ _ with
    | false => rfl
    | true =>
      have h2 := h _ _ hb
      simp [h2] at hobs

/-- Monotonicity of reachability with respect to the number of fallen bytes `k`. -/
theorem ReachableIn.mono_blocked {bytes : List (I32 × I32)} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {x y d : Nat}
    (hr : ReachableIn (blocked bytes k₂) x y d) :
    ReachableIn (blocked bytes k₁) x y d :=
  hr.mono (fun _ _ h => blocked_mono hk h)

/-- `d` is the shortest-path distance from `(0, 0)` to `(x, y)` avoiding `obs`. -/
def IsShortestDist (obs : Nat → Nat → Bool) (x y d : Nat) : Prop :=
  ReachableIn obs x y d ∧ ∀ d' < d, ¬ ReachableIn obs x y d'

/-- `(x, y)` is unreachable from `(0, 0)` avoiding `obs`. -/
def Unreachable (obs : Nat → Nat → Bool) (x y : Nat) : Prop :=
  ∀ d, ¬ ReachableIn obs x y d

/-- Unreachability is preserved when adding more blocking bytes (`k₁ ≤ k₂`). -/
theorem Unreachable.mono_blocked {bytes : List (I32 × I32)} {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {x y : Nat}
    (hu : Unreachable (blocked bytes k₁) x y) :
    Unreachable (blocked bytes k₂) x y :=
  fun d hr => hu d (hr.mono_blocked hk)

/-- Shortest-path distance to `(x, y)` is unique. -/
theorem IsShortestDist.unique {obs : Nat → Nat → Bool} {x y d₁ d₂ : Nat}
    (h₁ : IsShortestDist obs x y d₁) (h₂ : IsShortestDist obs x y d₂) : d₁ = d₂ := by
  by_cases hlt : d₁ < d₂
  · exact False.elim (h₂.2 d₁ hlt h₁.1)
  · by_cases hgt : d₂ < d₁
    · exact False.elim (h₁.2 d₂ hgt h₂.1)
    · omega

/-- Any path length to `(x, y)` is at least the shortest distance `d`. -/
theorem IsShortestDist.le_of_reachable {obs : Nat → Nat → Bool} {x y d d' : Nat}
    (hs : IsShortestDist obs x y d) (hr : ReachableIn obs x y d') : d ≤ d' := by
  by_cases hlt : d' < d
  · exact False.elim (hs.2 d' hlt hr)
  · omega

/-- Every cell with a shortest path lies within grid bounds. -/
theorem IsShortestDist.inBounds {obs : Nat → Nat → Bool} {x y d : Nat}
    (hs : IsShortestDist obs x y d) : InBounds x y :=
  hs.1.inBounds

/-- A cell at shortest distance `d + 1` has an adjacent predecessor at shortest distance `d`. -/
theorem IsShortestDist.pred {obs : Nat → Nat → Bool} {x y d : Nat}
    (hs : IsShortestDist obs x y (d + 1)) :
    ∃ px py, ReachableIn obs px py d ∧ Adj px py x y ∧ IsShortestDist obs px py d := by
  match hs.1 with
  | .step hr hadj _ _ =>
    refine ⟨_, _, hr, hadj, hr, ?_⟩
    intro d' hd' hr'
    apply hs.2 (d' + 1) (by omega)
    exact ReachableIn.step hr' hadj hs.inBounds (by simp [hs.1.not_obs])

private theorem shortest_path_cells (obs : Nat → Nat → Bool) :
    ∀ d x y, IsShortestDist obs x y d →
      ∃ l : List Nat,
        l.length = d + 1 ∧
        l.Nodup ∧
        (∀ c ∈ l, c < 71 * 71) ∧
        (∀ c ∈ l, ∃ px py i, InBounds px py ∧ c = py * 71 + px ∧ i ≤ d ∧ IsShortestDist obs px py i)
  | 0, x, y, hs => by
    cases hs.1
    refine ⟨[0], by simp, by simp, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      omega
    · intro c hc
      simp only [List.mem_singleton] at hc
      exact ⟨0, 0, 0, ⟨by decide, by decide⟩, by omega, by omega, hs⟩
  | d + 1, x, y, hs => by
    rcases hs.pred with ⟨px, py, _, _, hpred⟩
    rcases shortest_path_cells obs d px py hpred with ⟨l, hlen, hnodup, hlt, hmem⟩
    have hib := hs.inBounds
    let c' := y * 71 + x
    have hc'_lt : c' < 71 * 71 := linearIdx_lt_of_inBounds hib
    have hc'_not_mem : c' ∉ l := by
      intro hc
      rcases hmem c' hc with ⟨cx, cy, i, hcib, hceq, hi, hci⟩
      have hxy := inBounds_linearIdx_inj hib hcib hceq
      rw [← hxy.1, ← hxy.2] at hci
      have heq := hs.unique hci
      omega
    refine ⟨c' :: l, by simp [hlen], List.nodup_cons.mpr ⟨hc'_not_mem, hnodup⟩, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hc'_lt
      · exact hlt c hc
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ⟨x, y, d + 1, hib, rfl, by omega, hs⟩
      · rcases hmem c hc with ⟨cx, cy, i, hcib, hceq, hi, hci⟩
        exact ⟨cx, cy, i, hcib, hceq, by omega, hci⟩

/-- Pigeonhole shortest-path bound: every shortest-path distance on the 71×71 grid satisfies
    `d < 71 * 71` (so `steps + 1` never overflows `usize`). -/
theorem IsShortestDist.lt_grid_size {obs : Nat → Nat → Bool} {x y d : Nat}
    (hs : IsShortestDist obs x y d) : d < 71 * 71 := by
  rcases shortest_path_cells obs d x y hs with ⟨l, hlen, hnodup, hlt, _⟩
  have hsub : l ⊆ List.range (71 * 71) := fun c hc => List.mem_range.mpr (hlt c hc)
  have hle := hnodup.length_le_of_subset hsub
  simp only [List.length_range] at hle
  omega

/-! ## Section 3: 4-Direction Encoding, BFS Frontier Invariants, and Step Lemmas -/

/-- Canonical 4-direction displacement list `[(1, 0), (0, 1), (-1, 0), (0, -1)]`. -/
def bfsDirsList : List (I32 × I32) :=
  [(i32One, i32Zero), (i32Zero, i32One), (i32NegOne, i32Zero), (i32Zero, i32NegOne)]

@[simp] theorem bfsDirsList_length : bfsDirsList.length = 4 := rfl

theorem bfsDirsList_getElem (d : Nat) (hd : d < 4) :
    (d = 0 ∧ bfsDirsList[d]! = (i32One, i32Zero)) ∨
    (d = 1 ∧ bfsDirsList[d]! = (i32Zero, i32One)) ∨
    (d = 2 ∧ bfsDirsList[d]! = (i32NegOne, i32Zero)) ∨
    (d = 3 ∧ bfsDirsList[d]! = (i32Zero, i32NegOne)) := by
  rcases d with _ | _ | _ | _ | k
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, rfl⟩
  · omega

theorem bfsDirsList_bounds (d : Nat) (hd : d < 4) :
    -1 ≤ bfsDirsList[d]!.1.val ∧ bfsDirsList[d]!.1.val ≤ 1 ∧
    -1 ≤ bfsDirsList[d]!.2.val ∧ bfsDirsList[d]!.2.val ≤ 1 := by
  rcases bfsDirsList_getElem d hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (rw [h]; decide)

/-- Whether direction index `d < 4` steps `(x, y)` to `(nx, ny)`. -/
def DirMatches (d : Nat) (x y nx ny : Nat) : Prop :=
  match d with
  | 0 => nx = x + 1 ∧ ny = y
  | 1 => nx = x ∧ ny = y + 1
  | 2 => x = nx + 1 ∧ ny = y
  | 3 => nx = x ∧ y = ny + 1
  | _ => False

/-- Adjacency is equivalent to matching one of the 4 BFS directions `d < 4`. -/
theorem adj_iff_exists_dir {x y nx ny : Nat} :
    Adj x y nx ny ↔ ∃ d < 4, DirMatches d x y nx ny := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
  · rintro ⟨d, _, h⟩
    rcases d with _ | _ | _ | _ | d
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · simp [DirMatches] at h

theorem dirMatches_inj {d x y nx₁ ny₁ nx₂ ny₂ : Nat} (hd : d < 4)
    (h₁ : DirMatches d x y nx₁ ny₁) (h₂ : DirMatches d x y nx₂ ny₂) :
    nx₁ = nx₂ ∧ ny₁ = ny₂ := by
  rcases d with _ | _ | _ | _ | k
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · simp only [DirMatches] at h₁ h₂; omega
  · omega

theorem dirMatches_of_step {d : Nat} {x y dx dy nx ny : I32}
    (hdir : (d = 0 ∧ (dx, dy) = (i32One, i32Zero)) ∨
            (d = 1 ∧ (dx, dy) = (i32Zero, i32One)) ∨
            (d = 2 ∧ (dx, dy) = (i32NegOne, i32Zero)) ∨
            (d = 3 ∧ (dx, dy) = (i32Zero, i32NegOne)))
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hnx_nonneg : 0 ≤ nx.val) (hny_nonneg : 0 ≤ ny.val)
    (hnx : nx.val = x.val + dx.val) (hny : ny.val = y.val + dy.val) :
    DirMatches d x.val.toNat y.val.toNat nx.val.toNat ny.val.toNat := by
  rcases hdir with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  · cases h
    simp only [DirMatches, i32One_val, i32Zero_val, i32NegOne_val] at hnx hny ⊢
    omega

theorem dirMatches_oob_false {x y dx dy : I32} {idx : Nat}
    (hx : 0 ≤ x.val) (hy : 0 ≤ y.val)
    (hdx : (idx = 0 ∧ (dx, dy) = (i32One, i32Zero)) ∨
           (idx = 1 ∧ (dx, dy) = (i32Zero, i32One)) ∨
           (idx = 2 ∧ (dx, dy) = (i32NegOne, i32Zero)) ∨
           (idx = 3 ∧ (dx, dy) = (i32Zero, i32NegOne)))
    (hoob : x.val + dx.val < 0 ∨ y.val + dy.val < 0 ∨ 71 ≤ x.val + dx.val ∨ 71 ≤ y.val + dy.val)
    {nx' ny' : Nat} (hib : InBounds nx' ny')
    (hdm : DirMatches idx x.val.toNat y.val.toNat nx' ny') : False := by
  rcases hib with ⟨hnx', hny'⟩
  rcases hdx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
  · cases h
    simp only [DirMatches, i32One_val, i32Zero_val, i32NegOne_val] at hdm hoob
    omega

/-- Whether cell `(cx, cy)` currently sits in `queue`. -/
def InQueue (cx cy : Nat) (queue : List BfsNode) : Prop :=
  ∃ qx qy qs, (qx, qy, qs) ∈ queue ∧ qx.val = (cx : Int) ∧ qy.val = (cy : Int)

/-- Termination measure for the outer BFS loop: `2 * grid.count false + queue.length`. -/
def bfsMeasure (grid : List Bool) (queue : List BfsNode) : Nat :=
  2 * grid.count false + queue.length

/-- Outer BFS loop invariant (queue distance monotonicity, visited-set completeness,
    and shortest-path optimality of every queued node). -/
structure BfsInv (obs : Nat → Nat → Bool) (grid : List Bool) (queue : List BfsNode) : Prop where
  grid_len : grid.length = 71 * 71
  obs_marked : ∀ x y, InBounds x y → obs x y = true → grid[y * 71 + x]! = true
  origin_marked : grid[0]! = true
  queue_valid : ∀ qx qy qs, (qx, qy, qs) ∈ queue →
    0 ≤ qx.val ∧ qx.val < 71 ∧
    0 ≤ qy.val ∧ qy.val < 71 ∧
    qs.toNat < 71 * 71 ∧
    grid[qy.val.toNat * 71 + qx.val.toNat]! = true ∧
    IsShortestDist obs qx.val.toNat qy.val.toNat qs.toNat
  queue_sorted : queue.Pairwise (fun a b => a.2.2.toNat ≤ b.2.2.toNat)
  queue_bounded : ∀ h ∈ queue.head?, ∀ e ∈ queue, e.2.2.toNat ≤ h.2.2.toNat + 1
  settled : ∀ cx cy, InBounds cx cy → obs cx cy = false →
    grid[cy * 71 + cx]! = true → ¬ InQueue cx cy queue →
    (cx, cy) ≠ (70, 70) ∧
    ∀ nx ny, InBounds nx ny → Adj cx cy nx ny → obs nx ny = false →
      grid[ny * 71 + nx]! = true

/-- Inner 4-direction neighbor-exploration loop invariant after popping `(x, y, steps)`. -/
structure BfsInnerInv (obs : Nat → Nat → Bool) (x y : I32) (steps : Usize)
    (idx : Nat) (grid : List Bool) (queue : List BfsNode) : Prop where
  idx_le : idx ≤ 4
  grid_len : grid.length = 71 * 71
  x_bounds : 0 ≤ x.val ∧ x.val < 71
  y_bounds : 0 ≤ y.val ∧ y.val < 71
  not_target : (x.val.toNat, y.val.toNat) ≠ (70, 70)
  curr_marked : grid[y.val.toNat * 71 + x.val.toNat]! = true
  curr_shortest : IsShortestDist obs x.val.toNat y.val.toNat steps.toNat
  steps_lt : steps.toNat < 71 * 71
  obs_marked : ∀ cx cy, InBounds cx cy → obs cx cy = true → grid[cy * 71 + cx]! = true
  origin_marked : grid[0]! = true
  queue_valid : ∀ qx qy qs, (qx, qy, qs) ∈ queue →
    0 ≤ qx.val ∧ qx.val < 71 ∧
    0 ≤ qy.val ∧ qy.val < 71 ∧
    qs.toNat < 71 * 71 ∧
    grid[qy.val.toNat * 71 + qx.val.toNat]! = true ∧
    IsShortestDist obs qx.val.toNat qy.val.toNat qs.toNat
  queue_sorted : queue.Pairwise (fun a b => a.2.2.toNat ≤ b.2.2.toNat)
  queue_range : ∀ e ∈ queue, steps.toNat ≤ e.2.2.toNat ∧ e.2.2.toNat ≤ steps.toNat + 1
  curr_dirs : ∀ d < idx, ∀ nx ny, InBounds nx ny →
    DirMatches d x.val.toNat y.val.toNat nx ny → obs nx ny = false →
    grid[ny * 71 + nx]! = true
  other_settled : ∀ cx cy, InBounds cx cy → obs cx cy = false →
    grid[cy * 71 + cx]! = true → ¬ InQueue cx cy queue →
    (cx, cy) ≠ (x.val.toNat, y.val.toNat) →
    (cx, cy) ≠ (70, 70) ∧
    ∀ nx ny, InBounds nx ny → Adj cx cy nx ny → obs nx ny = false →
      grid[ny * 71 + nx]! = true

/-- Path-crossing lemma: any obstacle-free path from marked `(0, 0)` to an unmarked cell `(a, b)`
    must traverse an edge `(pu, pv) → (u, v)` from a marked cell to an unmarked cell. -/
theorem reachable_crossing {obs : Nat → Nat → Bool} {grid : List Bool}
    (horig : grid[0]! = true)
    {a b k : Nat} (hr : ReachableIn obs a b k) (hunmarked : grid[b * 71 + a]! = false) :
    ∃ pu pv u v j,
      j < k ∧
      ReachableIn obs pu pv j ∧
      InBounds pu pv ∧ obs pu pv = false ∧ grid[pv * 71 + pu]! = true ∧
      Adj pu pv u v ∧ InBounds u v ∧ obs u v = false ∧ grid[v * 71 + u]! = false := by
  induction hr with
  | zero =>
    simp [horig] at hunmarked
  | @step pa pb a b j hrp hadj hib hobs_ab ih =>
    cases hp : grid[pb * 71 + pa]! with
    | false =>
      rcases ih hp with ⟨pu, pv, u, v, j', hj', hr', hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩
      exact ⟨pu, pv, u, v, j', by omega, hr', hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩
    | true =>
      refine ⟨pa, pb, a, b, j, by omega, hrp, hrp.inBounds, hrp.not_obs, hp, hadj, hib, ?_, hunmarked⟩
      simpa using hobs_ab

/-- Initial `BfsInv` after marking obstacles `obs` in `grid`, marking `(0, 0)` visited, and pushing
    `[(x₀, y₀, s₀)]` with `(0, 0, 0)` when `obs 0 0 = false`. -/
theorem bfsInv_init {obs : Nat → Nat → Bool} {grid : List Bool}
    {x₀ y₀ : I32} {s₀ : Usize}
    (hgrid : grid.length = 71 * 71)
    (hobs_grid : ∀ x y, InBounds x y → grid[y * 71 + x]! = obs x y)
    (h00 : obs 0 0 = false)
    (hx₀ : x₀.val = 0) (hy₀ : y₀.val = 0) (hs₀ : s₀.toNat = 0) :
    BfsInv obs (grid.set 0 true) [(x₀, y₀, s₀)] := by
  have h0_lt : 0 < grid.length := by omega
  refine
    { grid_len := by simp [hgrid]
      obs_marked := fun x y hxy hblk => by
        by_cases h0 : y * 71 + x = 0
        · rw [h0, getElem!_list_set_self _ _ _ h0_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hgrid]; exact linearIdx_lt_of_inBounds hxy) (Ne.symm h0),
              hobs_grid x y hxy, hblk]
      origin_marked := getElem!_list_set_self _ _ _ h0_lt
      queue_valid := fun qx qy qs hmem => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩
        have hidx0 : qy.val.toNat * 71 + qx.val.toNat = 0 := by omega
        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
        · rw [hidx0, getElem!_list_set_self _ _ _ h0_lt]
        · have hx0n : qx.val.toNat = 0 := by omega
          have hy0n : qy.val.toNat = 0 := by omega
          rw [hx0n, hy0n, hs₀]
          exact ⟨ReachableIn.zero (by simp [h00]), fun d' hd' => by omega⟩
      queue_sorted := List.pairwise_singleton _ _
      queue_bounded := fun h hh e he => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
        simp only [List.mem_singleton] at he
        subst hh he
        omega
      settled := fun cx cy hcib hcobs hcm hnin => by
        exfalso
        by_cases h0 : cy * 71 + cx = 0
        · have hcx0 : cx = 0 := by omega
          have hcy0 : cy = 0 := by omega
          apply hnin
          exact ⟨x₀, y₀, s₀, List.mem_singleton.mpr rfl, by omega, by omega⟩
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hgrid]; exact linearIdx_lt_of_inBounds hcib) (Ne.symm h0),
              hobs_grid cx cy hcib] at hcm
          rw [hcm] at hcobs
          cases hcobs }

/-- Popping the head `(x, y, steps)` when `(x, y) ≠ (70, 70)` establishes `BfsInnerInv` at `idx = 0`. -/
theorem bfsInnerInv_of_bfsInv {obs : Nat → Nat → Bool} {grid : List Bool}
    {x y : I32} {steps : Usize} {rest : List BfsNode}
    (hinv : BfsInv obs grid ((x, y, steps) :: rest))
    (hnt : (x.val.toNat, y.val.toNat) ≠ (70, 70)) :
    BfsInnerInv obs x y steps 0 grid rest := by
  have hhead := hinv.queue_valid x y steps (by simp)
  have hsorted : rest.Pairwise (fun a b => a.2.2.toNat ≤ b.2.2.toNat) :=
    (List.pairwise_cons.mp hinv.queue_sorted).2
  have hpair_head := (List.pairwise_cons.mp hinv.queue_sorted).1
  refine
    { idx_le := by omega
      grid_len := hinv.grid_len
      x_bounds := ⟨hhead.1, hhead.2.1⟩
      y_bounds := ⟨hhead.2.2.1, hhead.2.2.2.1⟩
      not_target := hnt
      curr_marked := hhead.2.2.2.2.2.1
      curr_shortest := hhead.2.2.2.2.2.2
      steps_lt := hhead.2.2.2.2.1
      obs_marked := hinv.obs_marked
      origin_marked := hinv.origin_marked
      queue_valid := fun qx qy qs hmem => hinv.queue_valid qx qy qs (by simp [hmem])
      queue_sorted := hsorted
      queue_range := fun e he =>
        ⟨hpair_head e he, hinv.queue_bounded (x, y, steps) (by simp) e (by simp [he])⟩
      curr_dirs := fun d hd => by omega
      other_settled := fun cx cy hcib hcobs hcm hnin hne => by
        apply hinv.settled cx cy hcib hcobs hcm
        rintro ⟨qx, qy, qs, hmem, hqx, hqy⟩
        simp only [List.mem_cons] at hmem
        rcases hmem with heq | hmem
        · cases heq
          apply hne
          ext <;> dsimp <;> omega
        · exact hnin ⟨qx, qy, qs, hmem, hqx, hqy⟩ }

/-- Finishing all 4 directions (`idx = 4`) re-establishes `BfsInv`. -/
theorem bfsInv_of_bfsInnerInv {obs : Nat → Nat → Bool} {x y : I32} {steps : Usize}
    {grid : List Bool} {queue : List BfsNode}
    (hinner : BfsInnerInv obs x y steps 4 grid queue) :
    BfsInv obs grid queue := by
  refine
    { grid_len := hinner.grid_len
      obs_marked := hinner.obs_marked
      origin_marked := hinner.origin_marked
      queue_valid := hinner.queue_valid
      queue_sorted := hinner.queue_sorted
      queue_bounded := fun h hh e he => by
        have hr1 := hinner.queue_range h (List.mem_of_head? hh)
        have hr2 := hinner.queue_range e he
        omega
      settled := fun cx cy hcib hcobs hcm hnin => by
        by_cases heq : (cx, cy) = (x.val.toNat, y.val.toNat)
        · refine ⟨?_, ?_⟩
          · rw [heq]; exact hinner.not_target
          · intro nx ny hnib hadj hnobs
            rcases adj_iff_exists_dir.mp hadj with ⟨d, hd, hdm⟩
            have hcx := (Prod.mk.inj heq).1
            have hcy := (Prod.mk.inj heq).2
            rw [hcx, hcy] at hdm
            exact hinner.curr_dirs d hd nx ny hnib hdm hnobs
        · exact hinner.other_settled cx cy hcib hcobs hcm hnin heq }

private theorem pairwise_append_singleton {α : Type} {R : α → α → Prop} {l : List α} {x : α}
    (hp : l.Pairwise R) (hall : ∀ y ∈ l, R y x) : (l ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    exact hall y hy⟩

theorem count_false_set_true {l : List Bool} {i : Nat}
    (hi : i < l.length) (hfalse : l[i]! = false) :
    (l.set i true).count false = l.count false - 1 ∧ 1 ≤ l.count false := by
  have hget : l[i] = false := by simpa [getElem!_pos l i hi] using hfalse
  have hmem : false ∈ l := hget ▸ List.getElem_mem hi
  have hpos : 1 ≤ l.count false := List.count_pos_iff.mpr hmem
  have hcnt := List.count_set hi (a := true) (b := false)
  simp [hget] at hcnt
  exact ⟨hcnt, hpos⟩

/-- Marking an unvisited cell `true` and pushing `1` node strictly decreases `bfsMeasure` by `1`. -/
theorem bfsMeasure_push_le {g : List Bool} {q : List BfsNode} {si : Nat} {node : BfsNode}
    (hsi : si < g.length) (hfalse : g[si]! = false) :
    bfsMeasure (g.set si true) (q ++ [node]) ≤ bfsMeasure g q := by
  obtain ⟨hcnt, hpos⟩ := count_false_set_true hsi hfalse
  unfold bfsMeasure
  rw [hcnt, List.length_append, List.length_singleton]
  omega

/-- Any newly discovered unvisited neighbor `(nx, ny)` of `(x, y)` has shortest distance
    `steps.toNat + 1`. -/
theorem shortest_dist_push_neighbor
    {obs : Nat → Nat → Bool} {x y : I32} {steps : Usize}
    {idx : Nat} {g : List Bool} {q : List BfsNode}
    (hinv : BfsInnerInv obs x y steps idx g q)
    (hlt : idx < 4)
    {nx ny : I32}
    (_hnx_lo : 0 ≤ nx.val) (hnx_hi : nx.val < 71)
    (_hny_lo : 0 ≤ ny.val) (hny_hi : ny.val < 71)
    (hdm : DirMatches idx x.val.toNat y.val.toNat nx.val.toNat ny.val.toNat)
    (hcell : g[ny.val.toNat * 71 + nx.val.toNat]! = false) :
    IsShortestDist obs nx.val.toNat ny.val.toNat (steps.toNat + 1) := by
  have hib : InBounds nx.val.toNat ny.val.toNat := ⟨by omega, by omega⟩
  have hobs_false : obs nx.val.toNat ny.val.toNat = false := by
    cases h : obs nx.val.toNat ny.val.toNat with
    | false => rfl
    | true =>
      have hm := hinv.obs_marked nx.val.toNat ny.val.toNat hib h
      rw [hm] at hcell
      cases hcell
  have hadj : Adj x.val.toNat y.val.toNat nx.val.toNat ny.val.toNat :=
    adj_iff_exists_dir.mpr ⟨idx, hlt, hdm⟩
  have hr : ReachableIn obs nx.val.toNat ny.val.toNat (steps.toNat + 1) :=
    ReachableIn.step hinv.curr_shortest.1 hadj hib (by simp [hobs_false])
  refine ⟨hr, ?_⟩
  intro k hk hrk
  rcases reachable_crossing hinv.origin_marked hrk hcell with
    ⟨pu, pv, u, v, j, hj, hrp, hpuib, hpuobs, hpum, hadj', huib, huobs, hum⟩
  by_cases hpu_in : InQueue pu pv q
  · rcases hpu_in with ⟨qx, qy, qs, hmem, hqx, hqy⟩
    have hqv := hinv.queue_valid qx qy qs hmem
    have hqr := hinv.queue_range (qx, qy, qs) hmem
    dsimp only at hqr
    have hqx_nat : qx.val.toNat = pu := by omega
    have hqy_nat : qy.val.toNat = pv := by omega
    have hsd : IsShortestDist obs pu pv qs.toNat := by
      rw [← hqx_nat, ← hqy_nat]; exact hqv.2.2.2.2.2.2
    have hle := hsd.le_of_reachable hrp
    omega
  · by_cases hpu_eq : (pu, pv) = (x.val.toNat, y.val.toNat)
    · have hpx : pu = x.val.toNat := (Prod.mk.inj hpu_eq).1
      have hpy : pv = y.val.toNat := (Prod.mk.inj hpu_eq).2
      rw [hpx, hpy] at hrp
      exact hinv.curr_shortest.2 j (by omega) hrp
    · have hmark := (hinv.other_settled pu pv hpuib hpuobs hpum hpu_in hpu_eq).2
        u v huib hadj' huobs
      rw [hmark] at hum
      cases hum

/-- Pushing an unvisited valid neighbor `(nx, ny, nextSteps)` and marking `g.set si true`
    advances `BfsInnerInv` from `idx` to `idx + 1`. -/
theorem bfsInnerInv_push_dir
    {obs : Nat → Nat → Bool} {x y : I32} {steps : Usize}
    {idx : Nat} {g g' : List Bool} {q q' : List BfsNode}
    (hinner : BfsInnerInv obs x y steps idx g q)
    (hlt : idx < 4)
    {nx ny : I32} {si : Nat}
    (hsi_eq : si = ny.val.toNat * 71 + nx.val.toNat)
    (hnx_lo : 0 ≤ nx.val) (hnx_hi : nx.val < 71)
    (hny_lo : 0 ≤ ny.val) (hny_hi : ny.val < 71)
    (hdm : DirMatches idx x.val.toNat y.val.toNat nx.val.toNat ny.val.toNat)
    (hsd : IsShortestDist obs nx.val.toNat ny.val.toNat (steps.toNat + 1))
    (nextSteps : Usize) (hnext : nextSteps.toNat = steps.toNat + 1)
    (hg'_val : g' = g.set si true)
    (hq'_val : q' = q ++ [(nx, ny, nextSteps)]) :
    BfsInnerInv obs x y steps (idx + 1) g' q' := by
  have hg_len : g.length = 71 * 71 := hinner.grid_len
  have hnb : InBounds nx.val.toNat ny.val.toNat := ⟨by omega, by omega⟩
  have hsi_lt : si < g.length := by
    rw [hsi_eq, hg_len]; exact linearIdx_lt_of_inBounds hnb
  have hsteps1_lt : steps.toNat + 1 < 71 * 71 := hsd.lt_grid_size
  refine
    { idx_le := by omega
      grid_len := by rw [hg'_val, List.length_set, hg_len]
      x_bounds := hinner.x_bounds
      y_bounds := hinner.y_bounds
      not_target := hinner.not_target
      curr_marked := by
        have hcib : InBounds x.val.toNat y.val.toNat :=
          ⟨by have := hinner.x_bounds; omega, by have := hinner.y_bounds; omega⟩
        rw [hg'_val]
        by_cases hcur : y.val.toNat * 71 + x.val.toNat = si
        · rw [hcur, getElem!_list_set_self _ _ _ hsi_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hcib) (Ne.symm hcur)]
          exact hinner.curr_marked
      curr_shortest := hinner.curr_shortest
      steps_lt := hinner.steps_lt
      obs_marked := fun cx cy hcib hcobs => by
        rw [hg'_val]
        by_cases hce : cy * 71 + cx = si
        · rw [hce, getElem!_list_set_self _ _ _ hsi_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hcib) (Ne.symm hce)]
          exact hinner.obs_marked cx cy hcib hcobs
      origin_marked := by
        rw [hg'_val]
        by_cases h0 : 0 = si
        · rw [h0, getElem!_list_set_self _ _ _ hsi_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by omega) (Ne.symm h0)]
          exact hinner.origin_marked
      queue_valid := fun qx qy qs hmem => by
        rw [hq'_val, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | heq
        · have hqv := hinner.queue_valid qx qy qs hmem
          have hqib : InBounds qx.val.toNat qy.val.toNat :=
            ⟨by have := hqv.2.1; omega, by have := hqv.2.2.2.1; omega⟩
          refine ⟨hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2.1, hqv.2.2.2.2.1, ?_, hqv.2.2.2.2.2.2⟩
          rw [hg'_val]
          by_cases hce : qy.val.toNat * 71 + qx.val.toNat = si
          · rw [hce, getElem!_list_set_self _ _ _ hsi_lt]
          · rw [getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hqib) (Ne.symm hce)]
            exact hqv.2.2.2.2.2.1
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          refine ⟨hnx_lo, hnx_hi, hny_lo, hny_hi, by omega, ?_, ?_⟩
          · rw [hg'_val, ← hsi_eq, getElem!_list_set_self _ _ _ hsi_lt]
          · rw [hnext]; exact hsd
      queue_sorted := by
        rw [hq'_val]
        apply pairwise_append_singleton hinner.queue_sorted
        intro e he
        have hr := (hinner.queue_range e he).2
        dsimp only
        omega
      queue_range := fun e he => by
        rw [hq'_val, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hinner.queue_range e he
        · dsimp; omega
      curr_dirs := fun d hd nx' ny' hnib' hdm' hnobs' => by
        rw [hg'_val]
        by_cases hce : ny' * 71 + nx' = si
        · rw [hce, getElem!_list_set_self _ _ _ hsi_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hnib') (Ne.symm hce)]
          by_cases hdeq : d = idx
          · subst hdeq
            exfalso
            apply hce
            rw [hsi_eq]
            have hxy' := dirMatches_inj hlt hdm hdm'
            rw [hxy'.1, hxy'.2]
          · exact hinner.curr_dirs d (by omega) nx' ny' hnib' hdm' hnobs'
      other_settled := fun cx cy hcib hcobs hcm hnin hne => by
        have hne_nx : (cx, cy) ≠ (nx.val.toNat, ny.val.toNat) := by
          intro heq
          apply hnin
          rw [hq'_val]
          refine ⟨nx, ny, nextSteps, by simp, ?_, ?_⟩
          · have h1 := (Prod.mk.inj heq).1; omega
          · have h2 := (Prod.mk.inj heq).2; omega
        have hce_ne : cy * 71 + cx ≠ si := by
          intro hce
          apply hne_nx
          rw [hsi_eq] at hce
          have hxy := inBounds_linearIdx_inj hcib hnb hce
          ext <;> dsimp <;> [exact hxy.1; exact hxy.2]
        have hcm_g : g[cy * 71 + cx]! = true := by
          rw [hg'_val, getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hcib) (Ne.symm hce_ne)] at hcm
          exact hcm
        have hnin_q : ¬ InQueue cx cy q := by
          rintro ⟨qx, qy, qs, hmem, hqx, hqy⟩
          exact hnin ⟨qx, qy, qs, by rw [hq'_val]; simp [hmem], hqx, hqy⟩
        have hs_old := hinner.other_settled cx cy hcib hcobs hcm_g hnin_q hne
        refine ⟨hs_old.1, ?_⟩
        intro nx' ny' hnib' hadj' hnobs'
        rw [hg'_val]
        by_cases hce' : ny' * 71 + nx' = si
        · rw [hce', getElem!_list_set_self _ _ _ hsi_lt]
        · rw [getElem!_list_set_ne _ _ _ _ (by rw [hg_len]; exact linearIdx_lt_of_inBounds hnib') (Ne.symm hce')]
          exact hs_old.2 nx' ny' hnib' hadj' hnobs' }

/-- Skipping a direction `idx < 4` (either out-of-bounds or already marked `true`) advances
    `BfsInnerInv` from `idx` to `idx + 1`. -/
theorem bfsInnerInv_skip_dir
    {obs : Nat → Nat → Bool} {x y : I32} {steps : Usize}
    {idx : Nat} {g : List Bool} {q : List BfsNode}
    (hinv : BfsInnerInv obs x y steps idx g q)
    (hlt : idx < 4)
    (hno : ∀ nx' ny', InBounds nx' ny' →
      DirMatches idx x.val.toNat y.val.toNat nx' ny' →
      obs nx' ny' = false →
      g[ny' * 71 + nx']! = true) :
    BfsInnerInv obs x y steps (idx + 1) g q :=
  { idx_le := by omega
    grid_len := hinv.grid_len
    x_bounds := hinner_xb
    y_bounds := hinv.y_bounds
    not_target := hinv.not_target
    curr_marked := hinv.curr_marked
    curr_shortest := hinv.curr_shortest
    steps_lt := hinv.steps_lt
    obs_marked := hinv.obs_marked
    origin_marked := hinv.origin_marked
    queue_valid := hinv.queue_valid
    queue_sorted := hinv.queue_sorted
    queue_range := hinv.queue_range
    curr_dirs := fun d hd nx' ny' hnib hdm hnobs => by
      by_cases hdeq : d = idx
      · subst hdeq; exact hno nx' ny' hnib hdm hnobs
      · exact hinv.curr_dirs d (by omega) nx' ny' hnib hdm hnobs
    other_settled := hinv.other_settled }
where
  hinner_xb := hinv.x_bounds

/-- If the BFS queue becomes empty while maintaining `BfsInv`, destination `(70, 70)` is
    `Unreachable`. -/
theorem unreachable_of_bfsInv_nil {obs : Nat → Nat → Bool} {grid : List Bool}
    (hinv : BfsInv obs grid []) : Unreachable obs 70 70 := by
  intro d hr
  have hunmarked : grid[70 * 71 + 70]! = false := by
    cases hm : grid[70 * 71 + 70]! with
    | false => rfl
    | true =>
      have hnin : ¬ InQueue 70 70 [] := by
        rintro ⟨_, _, _, hmem, _⟩; cases hmem
      have hs := hinv.settled 70 70 ⟨by decide, by decide⟩ hr.not_obs hm hnin
      exact False.elim (hs.1 rfl)
  rcases reachable_crossing hinv.origin_marked hr hunmarked with
    ⟨pu, pv, u, v, _, _, _, hpuib, hpuobs, hpum, hadj, huib, huobs, hum⟩
  have hnin : ¬ InQueue pu pv [] := by
    rintro ⟨_, _, _, hmem, _⟩; cases hmem
  have hmark := (hinv.settled pu pv hpuib hpuobs hpum hnin).2 u v huib hadj huobs
  rw [hmark] at hum
  cases hum

/-- If `(x, y, s)` with `x.val = 70` and `y.val = 70` sits at the head of the BFS queue,
    `s.toNat` is the exact shortest-path distance to `(70, 70)`. -/
theorem isShortestDist_of_bfsInv_head {obs : Nat → Nat → Bool} {grid : List Bool}
    {x y : I32} {s : Usize} {rest : List BfsNode}
    (hinv : BfsInv obs grid ((x, y, s) :: rest))
    (hx : x.val = 70) (hy : y.val = 70) :
    IsShortestDist obs 70 70 s.toNat := by
  have h := (hinv.queue_valid x y s (by simp)).2.2.2.2.2.2
  have hx70 : x.val.toNat = 70 := by omega
  have hy70 : y.val.toNat = 70 := by omega
  rwa [hx70, hy70] at h

/-! ## Section 4: Part 2 (`first_blocking`) Binary-Search Invariant & First-Cutoff Optimality -/

/-- Binary-search invariant for `first_blocking(bytes, min_init)`:
    `[mn, mx]` brackets the first blocking byte count inside `[min_init, bytes.length]`,
    with `(70, 70)` reachable under `mn - 1` bytes (when `mn > 0`) and unreachable under `mx` bytes. -/
structure FirstBlockingInv (bytes : List (I32 × I32)) (min_init : Usize)
    (grid : List Bool) (mn mx : Usize) : Prop where
  grid_len : grid.length = 71 * 71
  min_le_mn : min_init.toNat ≤ mn.toNat
  mn_le_mx : mn.toNat ≤ mx.toNat
  mx_le_len : mx.toNat ≤ bytes.length
  mn_reachable : mn.toNat = 0 ∨ ∃ d, ReachableIn (blocked bytes (mn.toNat - 1)) 70 70 d
  mx_unreachable : Unreachable (blocked bytes mx.toNat) 70 70

theorem firstBlockingInv_init
    {bytes : List (I32 × I32)} {min_init max_init : Usize} {grid : List Bool}
    (hgrid : grid.length = 71 * 71)
    (hmax : max_init.toNat = bytes.length)
    (hmin : min_init.toNat ≤ bytes.length)
    (hreach : min_init.toNat = 0 ∨ ∃ d, ReachableIn (blocked bytes (min_init.toNat - 1)) 70 70 d)
    (hunreach : Unreachable (blocked bytes bytes.length) 70 70) :
    FirstBlockingInv bytes min_init grid min_init max_init where
  grid_len := hgrid
  min_le_mn := Nat.le_refl _
  mn_le_mx := by omega
  mx_le_len := by omega
  mn_reachable := hreach
  mx_unreachable := by rwa [hmax]

/-- When `mn < mx` and `bfs` at `mid = (mn + mx) / 2` succeeds (`IsShortestDist ... d`),
    advancing `mn' = mid + 1` preserves `FirstBlockingInv` and strictly shrinks `mx - mn`. -/
theorem firstBlockingInv_step_some
    {bytes : List (I32 × I32)} {min_init mn mx mid mn' : Usize}
    {grid grid' : List Bool} {d : Nat}
    (hinv : FirstBlockingInv bytes min_init grid mn mx)
    (hlt : mn.toNat < mx.toNat)
    (hmid : mid.toNat = (mn.toNat + mx.toNat) / 2)
    (hmn' : mn'.toNat = mid.toNat + 1)
    (hgrid' : grid'.length = 71 * 71)
    (hsd : IsShortestDist (blocked bytes mid.toNat) 70 70 d) :
    FirstBlockingInv bytes min_init grid' mn' mx ∧
      mx.toNat - mn'.toNat < mx.toNat - mn.toNat := by
  refine ⟨?_, by omega⟩
  refine
    { grid_len := hgrid'
      min_le_mn := by have := hinv.min_le_mn; omega
      mn_le_mx := by omega
      mx_le_len := hinv.mx_le_len
      mn_reachable := Or.inr ⟨d, by
        have hsub : mn'.toNat - 1 = mid.toNat := by omega
        rw [hsub]; exact hsd.1⟩
      mx_unreachable := hinv.mx_unreachable }

/-- When `mn < mx` and `bfs` at `mid = (mn + mx) / 2` returns `none` (`Unreachable`),
    setting `mx' = mid` preserves `FirstBlockingInv` and strictly shrinks `mx - mn`. -/
theorem firstBlockingInv_step_none
    {bytes : List (I32 × I32)} {min_init mn mx mid : Usize}
    {grid grid' : List Bool}
    (hinv : FirstBlockingInv bytes min_init grid mn mx)
    (hlt : mn.toNat < mx.toNat)
    (hmid : mid.toNat = (mn.toNat + mx.toNat) / 2)
    (hgrid' : grid'.length = 71 * 71)
    (hunr : Unreachable (blocked bytes mid.toNat) 70 70) :
    FirstBlockingInv bytes min_init grid' mn mid ∧
      mid.toNat - mn.toNat < mx.toNat - mn.toNat := by
  have hmx_len := hinv.mx_le_len
  refine ⟨?_, by omega⟩
  refine
    { grid_len := hgrid'
      min_le_mn := hinv.min_le_mn
      mn_le_mx := by omega
      mx_le_len := by omega
      mn_reachable := hinv.mn_reachable
      mx_unreachable := hunr }

/-- When the binary-search loop exits at `mn = mx`, `mn` is a valid blocking cutoff in
    `[min_init, bytes.length]` whose predecessor `mn - 1` (if `mn > 0`) still leaves `(70, 70)`
    reachable. -/
theorem firstBlocking_done
    {bytes : List (I32 × I32)} {min_init mn mx : Usize} {grid : List Bool}
    (hinv : FirstBlockingInv bytes min_init grid mn mx)
    (heq : mn = mx) :
    min_init.toNat ≤ mn.toNat ∧
    mn.toNat ≤ bytes.length ∧
    Unreachable (blocked bytes mn.toNat) 70 70 ∧
    (0 < mn.toNat → ∃ d, ReachableIn (blocked bytes (mn.toNat - 1)) 70 70 d) := by
  subst heq
  refine ⟨hinv.min_le_mn, hinv.mx_le_len, hinv.mx_unreachable, ?_⟩
  intro hpos
  rcases hinv.mn_reachable with h0 | hr
  · omega
  · exact hr

/-- **Least-Cutoff Optimality**: any `k` satisfying `firstBlocking_done` is the exact minimum
    number of fallen bytes blocking all paths from `(0, 0)` to `(70, 70)`:
    - for every `k' < k`, `(70, 70)` is still reachable after `k'` bytes;
    - for every `k' ≥ k`, `(70, 70)` is unreachable after `k'` bytes. -/
theorem firstBlocking_is_least_cutoff
    {bytes : List (I32 × I32)} {k : Nat}
    (hunreach : Unreachable (blocked bytes k) 70 70)
    (hprev : 0 < k → ∃ d, ReachableIn (blocked bytes (k - 1)) 70 70 d) :
    (∀ k' < k, ∃ d, ReachableIn (blocked bytes k') 70 70 d) ∧
    (∀ k', k ≤ k' → Unreachable (blocked bytes k') 70 70) := by
  refine ⟨?_, ?_⟩
  · intro k' hk'
    obtain ⟨d, hd⟩ := hprev (by omega)
    exact ⟨d, hd.mono_blocked (by omega)⟩
  · intro k' hk'
    exact hunreach.mono_blocked hk'

end Aeneas.Aoc.Aoc2024Day18
