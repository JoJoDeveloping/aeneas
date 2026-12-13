/-
  Wave-4A Core Memory & Slice Stdlib Specifications (`Aeneas.Stdlib.MemAndSliceOpsWPCore`).

  Provides `M68a` over frozen Wave-0/1/2/3A imports (`SemCtx.empty` + `NaPool γt (↑unsyncN)`):
  - **Section 1**: `Usize64` alias, scalar-representation bridges, Layer-1 `ITree` models
      (`mem_replace_itree`, `mem_swap_itree`, `mem_take_itree`, `slice_len_itree`,
      `slice_index_shr_itree`, `slice_index_mut_itree`, `slice_from_raw_parts_itree`,
      `slice_split_at_itree`, `slice_split_at_mut_itree`), and algebraic `wpWith`/`wp` laws.
  - **Section 2**: Layer-2 `H_T : HiTyRel` inbounds/deref bridges (`OwnHiDeref`, `SliceShrInboundsAcc`,
      `sliceOwnHiPlace_ptr_inbounds_acc`), contiguous `from_raw_parts` / `from_raw_parts_mut`
      element-array ↔ `sliceHiTyRel` bridges, `split_at` / `split_at_mut` Layer-2 splitting,
      and `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` definitions.
  - **Section 3**: Reusable `LCfgWP` frame, validation, load/store, and return combinators.
  - **Section 4**: `core::mem::replace<T>` & `core::mem::swap<T>` `lfn_wp` proofs over arbitrary
      sized `H_T : HiTyRel` (plus `mem::take` and Mode-2 `mutRefHandle` composition).
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).
  (Companion module `Proofs.Aeneas.Stdlib.SliceOpsWPCore` provides `<[T]>::len`, `<[T]>::index`,
  `<[T]>::index_mut`, and `from_raw_parts{,_mut}` `lfn_wp` proofs.)
-/
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.Std.ScalarOps
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Showcases.StdCoreShimsWP
import Proofs.LLBC.Showcases.BorrowsAndLoopsSwap

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt
open _root_.Aeneas.Std _root_.Aeneas.ITree _root_.Aeneas.HiRel _root_.Aeneas.IrisWP

/-! ## Section 1: `Usize64` Bridges, Layer-1 `ITree` Models, & Algebraic Specs -/

section Layer1ITreeModels

/-- Canonical 64-bit `usize` alias (`UScalar 64 .Usize`) matching `Aeneas.Std.Usize`. -/
abbrev Usize64 := Aeneas.Std.Usize

theorem usize64_val_eq_toNat (u : Usize64) : u.val = Int.ofNat u.toNat :=
  UScalar.val_eq_toNat u

theorem usize64_toNat_lt (u : Usize64) : u.toNat < 2 ^ 64 := by
  simpa [UScalar.toNat, UIntTy.numBits] using u.bv.isLt

theorem usize64_ofNat?_eq_some_iff (n : Nat) (u : Usize64) :
    UScalar.ofNat? 64 .Usize n = some u ↔ n < 2 ^ 64 ∧ u.toNat = n := by
  simpa [UIntTy.numBits] using
    UScalar.ofNat?_eq_some_iff (ptrBits := 64) (ty := MiniRust.LLBC.UIntTy.Usize) n u

theorem usize64_ofNat?_some_of_lt {n : Nat} (hn : n < 2 ^ 64) :
    ∃ u : Usize64, UScalar.ofNat? 64 .Usize n = some u ∧ u.toNat = n ∧ u.val = Int.ofNat n := by
  have hlt : n < 2 ^ UIntTy.numBits 64 MiniRust.LLBC.UIntTy.Usize := by
    change n < 2 ^ 64; exact hn
  refine ⟨UScalar.ofNatCore (ptrBits := 64) (ty := MiniRust.LLBC.UIntTy.Usize) n hlt, ?_, ?_, ?_⟩
  · exact (UScalar.ofNat?_eq_some_iff (ptrBits := 64) (ty := MiniRust.LLBC.UIntTy.Usize) n _).mpr
      ⟨hlt, rfl⟩
  · rfl
  · exact UScalar.val_eq_toNat _

theorem usize64_ofNat?_none_of_ge {n : Nat} (hn : 2 ^ 64 ≤ n) :
    UScalar.ofNat? 64 .Usize n = none := by
  cases h : UScalar.ofNat? 64 .Usize n with
  | none => rfl
  | some u =>
    obtain ⟨hlt, _⟩ := (usize64_ofNat?_eq_some_iff n u).mp h
    omega

theorem usizeTy_canRepresent_iff_lt {T : Type} [Target T] (hptr8 : Target.ptrSize T = ⟨8⟩)
    (n : Nat) :
    (IntType.usizeTy T).canRepresent (Int.ofNat n) = true ↔ n < 2 ^ 64 := by
  have heq : IntType.usizeTy T = UIntTy.toMiniTy 8 .Usize := by
    unfold IntType.usizeTy UIntTy.toMiniTy MiniRust.LLBC.IntegerTy.byteSize
    rw [hptr8]
  rw [heq, ← UIntTy.canRepresent_eq_toMiniTy (ptrSize := 8) (by decide) .Usize (Int.ofNat n),
    UScalar.canRepresent_iff_lt]
  constructor
  · intro ⟨_, hhi⟩
    exact Int.ofNat_lt.mp (by simpa [UIntTy.numBits] using hhi)
  · intro hlt
    exact ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr (by simpa [UIntTy.numBits] using hlt)⟩

theorem usize64_ofNat?_some_of_canRepresent {T : Type} [Target T] (hptr8 : Target.ptrSize T = ⟨8⟩)
    {n : Nat} (hrep : (IntType.usizeTy T).canRepresent (Int.ofNat n) = true) :
    ∃ u : Usize64, UScalar.ofNat? 64 .Usize n = some u ∧ u.toNat = n ∧ u.val = Int.ofNat n :=
  usize64_ofNat?_some_of_lt ((usizeTy_canRepresent_iff_lt hptr8 n).mp hrep)

/-- Layer-1 ITree model for `core::mem::replace<T>(&mut dest, src) -> T`:
    returns `(old_dest, src)` so backward callers receive `(ret_old, new_dest)`. -/
def mem_replace_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dest src : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) (α × α) :=
  pure (dest, src)

/-- Layer-1 ITree model for `core::mem::swap<T>(&mut x, &mut y)`:
    returns `((), y, x)` pairing `()` return with updated `(x', y')`. -/
def mem_swap_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x y : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × α × α) :=
  pure ((), y, x)

/-- Layer-1 ITree model for `core::mem::take<T>(&mut dest) -> T`:
    replaces `dest` with `dflt` and returns `(x, dflt)`. -/
def mem_take_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dflt x : α) : _root_.ITree.ITree (termE ⊕ₑ Eff) (α × α) :=
  mem_replace_itree x dflt

/-- Layer-1 ITree model for `<[T]>::len(&[T]) -> usize`:
    returns `xs.length` as `Usize64` when representable (guaranteed by `sliceOwnRel` /
    `sliceShrRel`), and aborts otherwise. -/
def slice_len_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (_lay_T : RustLayout) (xs : List α) : _root_.ITree.ITree (termE ⊕ₑ Eff) Usize64 :=
  match UScalar.ofNat? 64 .Usize xs.length with
  | some n => pure n
  | none => TermE.term .Abort

/-- Layer-1 ITree model for `<[T]>::index(&[T], usize) -> &T`:
    emits `TermE.term .Abort` when `idx.val ≥ xs.length`, and `pure xs[idx.toNat]` in-bounds. -/
def slice_index_shr_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (idx : Usize64) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  if h : idx.toNat < xs.length then
    pure (xs[idx.toNat]'h)
  else
    TermE.term .Abort

/-- Layer-1 ITree model for `<[T]>::index_mut(&mut [T], usize) -> &mut T`:
    emits `TermE.term .Abort` out-of-bounds, and `(xs[idx.toNat], fun v' => pure (xs.set idx.toNat v'))`
    in-bounds. -/
def slice_index_mut_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (idx : Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) :=
  if h : idx.toNat < xs.length then
    pure (xs[idx.toNat]'h, fun v' => pure (xs.set idx.toNat v'))
  else
    TermE.term .Abort

/-- Layer-1 ITree model for `core::slice::from_raw_parts{,_mut}` over a contiguous sequence `xs`. -/
def slice_from_raw_parts_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (len : Usize64) : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  if len.toNat ≤ xs.length then
    pure (xs.take len.toNat)
  else
    TermE.term .Abort

/-- Layer-1 ITree model for `<[T]>::split_at(&[T], usize) -> (&[T], &[T])`. -/
def slice_split_at_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (mid : Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List α × List α) :=
  if mid.toNat ≤ xs.length then
    pure (xs.take mid.toNat, xs.drop mid.toNat)
  else
    TermE.term .Abort

/-- Layer-1 ITree model for `<[T]>::split_at_mut(&mut [T], usize) -> (&mut [T], &mut [T])`. -/
def slice_split_at_mut_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (mid : Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      ((List α × List α) × (List α → List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) :=
  if mid.toNat ≤ xs.length then
    pure ((xs.take mid.toNat, xs.drop mid.toNat), fun l' r' =>
      if l'.length = mid.toNat ∧ r'.length = xs.length - mid.toNat then
        pure (l' ++ r')
      else
        TermE.term .Abort)
  else
    TermE.term .Abort

section AlgebraicITreeSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

@[simp] theorem mem_take_itree_eq {α : Type} (dflt x : α) :
    (mem_take_itree dflt x : _root_.ITree.ITree (termE ⊕ₑ Eff) (α × α)) = pure (x, dflt) := rfl

theorem slice_len_itree_eq_pure {α : Type} (lay_T : RustLayout) (xs : List α)
    (hn : xs.length < 2 ^ 64) :
    ∃ n : Usize64,
      n.toNat = xs.length ∧ n.val = Int.ofNat xs.length ∧
      (slice_len_itree lay_T xs : _root_.ITree.ITree (termE ⊕ₑ Eff) Usize64) = pure n := by
  obtain ⟨n, hof, hto, hval⟩ := usize64_ofNat?_some_of_lt hn
  refine ⟨n, hto, hval, ?_⟩
  simp [slice_len_itree, hof]

theorem slice_len_itree_eq_abort {α : Type} (lay_T : RustLayout) (xs : List α)
    (hn : 2 ^ 64 ≤ xs.length) :
    (slice_len_itree lay_T xs : _root_.ITree.ITree (termE ⊕ₑ Eff) Usize64) = TermE.term .Abort := by
  simp [slice_len_itree, usize64_ofNat?_none_of_ge hn]

theorem slice_index_shr_itree_eq_pure {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length) :
    (slice_index_shr_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) α) =
      pure (xs[idx.toNat]'h) := by
  simp [slice_index_shr_itree, h]

theorem slice_index_shr_itree_eq_abort {α : Type} (xs : List α) (idx : Usize64)
    (h : xs.length ≤ idx.toNat) :
    (slice_index_shr_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) α) = TermE.term .Abort := by
  have hnot : ¬ idx.toNat < xs.length := Nat.not_lt.mpr h
  simp [slice_index_shr_itree, hnot]

theorem slice_index_shr_itree_eq_abort_of_val_ge {α : Type} (xs : List α) (idx : Usize64)
    (h : Int.ofNat xs.length ≤ idx.val) :
    (slice_index_shr_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) α) = TermE.term .Abort := by
  apply slice_index_shr_itree_eq_abort
  rw [usize64_val_eq_toNat] at h
  exact Int.ofNat_le.mp h

theorem slice_index_mut_itree_eq_pure {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length) :
    (slice_index_mut_itree xs idx :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α)))) =
      pure (xs[idx.toNat]'h, fun v' => pure (xs.set idx.toNat v')) := by
  simp [slice_index_mut_itree, h]

theorem slice_index_mut_itree_eq_abort {α : Type} (xs : List α) (idx : Usize64)
    (h : xs.length ≤ idx.toNat) :
    (slice_index_mut_itree xs idx :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α)))) = TermE.term .Abort := by
  have hnot : ¬ idx.toNat < xs.length := Nat.not_lt.mpr h
  simp [slice_index_mut_itree, hnot]

theorem wpWith_mem_replace_itree {α : Type} (dest src : α) (Φ : α × α → IProp GF) :
    (|={M}=> Φ (dest, src)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (mem_replace_itree dest src) Φ := by
  unfold mem_replace_itree; rw [wpWith_pure]

theorem wp_mem_replace_itree {α : Type} (dest src : α) (Φ : α × α → IProp GF) :
    (|={M}=> Φ (dest, src)) ⊢@{IProp GF}
      wp MSpecs M (mem_replace_itree dest src) Φ :=
  wpWith_mem_replace_itree dest src Φ

theorem wpWith_mem_swap_itree {α : Type} (x y : α) (Φ : Unit × α × α → IProp GF) :
    (|={M}=> Φ ((), y, x)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (mem_swap_itree x y) Φ := by
  unfold mem_swap_itree; rw [wpWith_pure]

theorem wp_mem_swap_itree {α : Type} (x y : α) (Φ : Unit × α × α → IProp GF) :
    (|={M}=> Φ ((), y, x)) ⊢@{IProp GF}
      wp MSpecs M (mem_swap_itree x y) Φ :=
  wpWith_mem_swap_itree x y Φ

theorem wpWith_mem_take_itree {α : Type} (dflt x : α) (Φ : α × α → IProp GF) :
    (|={M}=> Φ (x, dflt)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (mem_take_itree dflt x) Φ := by
  rw [mem_take_itree_eq, wpWith_pure]

theorem wpWith_slice_len_itree {α : Type} (lay_T : RustLayout) (xs : List α)
    (hn : xs.length < 2 ^ 64) (Φ : Usize64 → IProp GF) :
    (∀ n : Usize64, ⌜n.toNat = xs.length ∧ n.val = Int.ofNat xs.length⌝ -∗ |={M}=> Φ n) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_len_itree lay_T xs) Φ := by
  obtain ⟨n, hto, hval, heq⟩ := slice_len_itree_eq_pure (Eff := Eff) lay_T xs hn
  rw [heq, wpWith_pure]
  iintro H
  iapply H $$ %n %⟨hto, hval⟩

theorem wp_slice_len_itree {α : Type} (lay_T : RustLayout) (xs : List α)
    (hn : xs.length < 2 ^ 64) (Φ : Usize64 → IProp GF) :
    (∀ n : Usize64, ⌜n.toNat = xs.length ∧ n.val = Int.ofNat xs.length⌝ -∗ |={M}=> Φ n) ⊢@{IProp GF}
      wp MSpecs M (slice_len_itree lay_T xs) Φ :=
  wpWith_slice_len_itree lay_T xs hn Φ

theorem wpWith_slice_index_shr_itree_inBounds {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'h)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_index_shr_itree xs idx) Φ := by
  rw [slice_index_shr_itree_eq_pure xs idx h, wpWith_pure]

theorem wp_slice_index_shr_itree_inBounds {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length) (Φ : α → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'h)) ⊢@{IProp GF}
      wp MSpecs M (slice_index_shr_itree xs idx) Φ :=
  wpWith_slice_index_shr_itree_inBounds xs idx h Φ

theorem wpWith_slice_index_shr_itree_oob {α : Type} (xs : List α) (idx : Usize64)
    (h : xs.length ≤ idx.toNat) (Φ : α → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_index_shr_itree xs idx) Φ := by
  rw [slice_index_shr_itree_eq_abort xs idx h, wpWith_term_eq]

theorem wpWith_slice_index_mut_itree_inBounds {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'h, fun v' => pure (xs.set idx.toNat v'))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_index_mut_itree xs idx) Φ := by
  rw [slice_index_mut_itree_eq_pure xs idx h, wpWith_pure]

theorem wp_slice_index_mut_itree_inBounds {α : Type} (xs : List α) (idx : Usize64)
    (h : idx.toNat < xs.length)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'h, fun v' => pure (xs.set idx.toNat v'))) ⊢@{IProp GF}
      wp MSpecs M (slice_index_mut_itree xs idx) Φ :=
  wpWith_slice_index_mut_itree_inBounds xs idx h Φ

theorem wpWith_slice_index_mut_itree_oob {α : Type} (xs : List α) (idx : Usize64)
    (h : xs.length ≤ idx.toNat)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_index_mut_itree xs idx) Φ := by
  rw [slice_index_mut_itree_eq_abort xs idx h, wpWith_term_eq]

theorem slice_from_raw_parts_itree_eq_pure {α : Type} (xs : List α) (len : Usize64)
    (h : len.toNat ≤ xs.length) :
    (slice_from_raw_parts_itree xs len : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α)) =
      pure (xs.take len.toNat) := by
  simp [slice_from_raw_parts_itree, h]

theorem slice_split_at_itree_eq_pure {α : Type} (xs : List α) (mid : Usize64)
    (h : mid.toNat ≤ xs.length) :
    (slice_split_at_itree xs mid : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α × List α)) =
      pure (xs.take mid.toNat, xs.drop mid.toNat) := by
  simp [slice_split_at_itree, h]

theorem slice_split_at_itree_eq_abort {α : Type} (xs : List α) (mid : Usize64)
    (h : xs.length < mid.toNat) :
    (slice_split_at_itree xs mid : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α × List α)) =
      TermE.term .Abort := by
  have hnot : ¬ mid.toNat ≤ xs.length := Nat.not_le.mpr h
  simp [slice_split_at_itree, hnot]

theorem slice_split_at_mut_itree_eq_pure {α : Type} (xs : List α) (mid : Usize64)
    (h : mid.toNat ≤ xs.length) :
    (slice_split_at_mut_itree xs mid :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        ((List α × List α) × (List α → List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α)))) =
      _root_.Pure.pure ((xs.take mid.toNat, xs.drop mid.toNat), fun l' r' =>
        if l'.length = mid.toNat ∧ r'.length = xs.length - mid.toNat then
          _root_.Pure.pure (l' ++ r')
        else
          TermE.term .Abort) := by
  simp [slice_split_at_mut_itree, h]

theorem slice_split_at_mut_itree_eq_abort {α : Type} (xs : List α) (mid : Usize64)
    (h : xs.length < mid.toNat) :
    (slice_split_at_mut_itree xs mid :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        ((List α × List α) × (List α → List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α)))) =
      TermE.term .Abort := by
  have hnot : ¬ mid.toNat ≤ xs.length := Nat.not_le.mpr h
  simp [slice_split_at_mut_itree, hnot]

theorem wpWith_slice_from_raw_parts_itree {α : Type} (xs : List α) (len : Usize64)
    (h : len.toNat ≤ xs.length) (Φ : List α → IProp GF) :
    (|={M}=> Φ (xs.take len.toNat)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_from_raw_parts_itree xs len) Φ := by
  rw [slice_from_raw_parts_itree_eq_pure xs len h, wpWith_pure]

theorem wpWith_slice_from_raw_parts_itree_full {α : Type} (xs : List α) (len : Usize64)
    (h : len.toNat = xs.length) (Φ : List α → IProp GF) :
    (|={M}=> Φ xs) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_from_raw_parts_itree xs len) Φ := by
  have hle : len.toNat ≤ xs.length := by omega
  have htake : xs.take len.toNat = xs := by rw [h]; exact List.take_length
  rw [slice_from_raw_parts_itree_eq_pure xs len hle, htake, wpWith_pure]

theorem wpWith_slice_split_at_itree_inBounds {α : Type} (xs : List α) (mid : Usize64)
    (h : mid.toNat ≤ xs.length) (Φ : List α × List α → IProp GF) :
    (|={M}=> Φ (xs.take mid.toNat, xs.drop mid.toNat)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_split_at_itree xs mid) Φ := by
  rw [slice_split_at_itree_eq_pure xs mid h, wpWith_pure]

theorem wpWith_slice_split_at_itree_oob {α : Type} (xs : List α) (mid : Usize64)
    (h : xs.length < mid.toNat) (Φ : List α × List α → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_split_at_itree xs mid) Φ := by
  rw [slice_split_at_itree_eq_abort xs mid h, wpWith_term_eq]

theorem wpWith_slice_split_at_mut_itree_inBounds {α : Type} (xs : List α) (mid : Usize64)
    (h : mid.toNat ≤ xs.length)
    (Φ : ((List α × List α) × (List α → List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> Φ ((xs.take mid.toNat, xs.drop mid.toNat), fun l' r' =>
      if l'.length = mid.toNat ∧ r'.length = xs.length - mid.toNat then
        _root_.Pure.pure (l' ++ r')
      else
        TermE.term .Abort)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_split_at_mut_itree xs mid) Φ := by
  rw [slice_split_at_mut_itree_eq_pure xs mid h, wpWith_pure]

theorem wpWith_slice_split_at_mut_itree_oob {α : Type} (xs : List α) (mid : Usize64)
    (h : xs.length < mid.toNat)
    (Φ : ((List α × List α) × (List α → List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (slice_split_at_mut_itree xs mid) Φ := by
  rw [slice_split_at_mut_itree_eq_abort xs mid h, wpWith_term_eq]

end AlgebraicITreeSpecs

end Layer1ITreeModels

/-! ## Section 2: Layer-2 Inbounds/Deref, `from_raw_parts`, `split_at`, & `LFnSpec` Bridges -/

section Layer2BridgesAndSpecs

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Empty `InstCtx` over `SemCtx.empty` for parametric `LFnSpec` / `lfn_wp` proofs. -/
@[reducible] def emptyHiInstCtx : InstCtx T GF pc SemCtx.empty where
  tyArgs := []
  constArgs := []
  traitArgs := []

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract `(sz, al)` layout witness for a sized `H : HiTyRel`. -/
theorem hiTyRel_sized_layout (H : HiTyRel T GF Eff pc)
    (hsized : H.semInterp.resolvedTy.pointee.layout.isSized = true) :
    ∃ (sz : Size) (al : Align),
      H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) ∧
      H.semInterp.resolvedTy.pointee.layout = .Sized sz al ∧
      Target.validSize T sz = true := by
  cases hpl : H.semInterp.resolvedTy.pointee.layout with
  | Sized sz al =>
    have hlay : H.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al) := by
      rw [H.semInterp.tyWf.layout_eq, hpl]
    exact ⟨sz, al, hlay, rfl,
      ty_wf_layout_sized_validSize T pc.env.prog H.semInterp.resolvedTy.ty sz al H.semInterp.tyWf.ty_wf hlay⟩
  | _ =>
    simp [LayoutStrategy.isSized, hpl] at hsized

/-- Direct `SliceSemBridge` underlying `sliceHiTyRel H_T hsized`. -/
noncomputable abbrev sliceDirectBridge (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    SliceSemBridge pc H_T.semInterp (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps) :=
  sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps

/-- The canonical element size of `sliceHiTyRel H_T hsized`. -/
noncomputable abbrev sliceElemSz (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : Size :=
  (sliceDirectBridge H_T hsized).elem_sz

/-- The canonical element alignment of `sliceHiTyRel H_T hsized`. -/
noncomputable abbrev sliceElemAl (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : Align :=
  (sliceDirectBridge H_T hsized).elem_al

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sliceElem_layout (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    H_T.semInterp.resolvedTy.ty.layout? T =
      some (.Sized (sliceElemSz H_T hsized) (sliceElemAl H_T hsized)) :=
  (sliceDirectBridge H_T hsized).elem_layout

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sliceHiTyRel_pointee_layout (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee.layout =
      .Slice (sliceElemSz H_T hsized) (sliceElemAl H_T hsized) := rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem sliceHiTyRel_ty_eq (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) :
    (sliceHiTyRel H_T hsized).semInterp.resolvedTy.ty =
      .Slice H_T.semInterp.resolvedTy.ty := rfl

/-- Target-parametric 64-bit `RustLayout` for a sized `H_T`. -/
noncomputable def rustLayoutOfHi (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) : RustLayout :=
  { size := (sliceElemSz H_T hsized).bytesNat
    align := (sliceElemAl H_T hsized).bytesNat }

/-- Pure slice pointer & total-byte-size bounds needed by MiniRust `SliceIndex`,
    `computeSize (.Slice ...)`, and `AddrOf (&(*s)[i])`. -/
def SliceAddrBounds (T : Type) [Target T] (p : MrPlace) (elemSz : Size) (len : Nat) : Prop :=
  0 < p.ptr.thin_pointer.addr ∧
  SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
  SpecInt.inBounds (elemSz.bytes * Int.ofNat len) .Signed (Target.ptrSize T) = true ∧
  SpecInt.inBounds (p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat len)
    .Unsigned (Target.ptrSize T) = true

private theorem specInt_inBounds_signed_nonneg_mono {x y : Int} {sz : Size}
    (hx : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Signed sz = true) :
    SpecInt.inBounds x .Signed sz = true := by
  have hpos : 0 < sz.raw := specInt_inBounds_pos_raw hy
  have hnz : sz.isZero = false := by simp [Size.isZero, Nat.ne_of_gt hpos]
  have hM_pos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hy_eq : SpecInt.bringInBounds y .Signed sz = y := specInt_bringInBounds_eq_of_inBounds hy
  unfold SpecInt.bringInBounds at hy_eq
  simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hy_eq
  have hmod_y_lt : y.emod (Int.ofNat (2 ^ (sz.raw * 8))) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.emod_lt_of_pos y hM_pos
  have hy_lt_H : y < Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
    by_cases hge : y.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1))
    · simp only [hge, ↓reduceIte] at hy_eq
      exfalso; exact absurd hy_eq (by omega)
    · simp only [hge, ↓reduceIte] at hy_eq
      omega
  have hH_le_M : Int.ofNat (2 ^ (sz.raw * 8 - 1)) ≤ Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
  have hx_lt_M : x < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
  have hx_emod : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x := Int.emod_eq_of_lt hx hx_lt_M
  have hx_not_ge : ¬ x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
    rw [hx_emod]; omega
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.true_and, beq_iff_eq]
  rw [hx_emod]
  have hx_ite : (if x ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) then
        x - Int.ofNat (2 ^ (sz.raw * 8))
      else x) = x := by
    have hnot : ¬ x ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by omega
    simp only [hnot, ↓reduceIte]
  exact hx_ite.symm

theorem SliceAddrBounds.mono_le {T : Type} [Target T] {p : MrPlace} {elemSz : Size} {m n : Nat}
    (hb : SliceAddrBounds T p elemSz n) (hle : m ≤ n) :
    SliceAddrBounds T p elemSz m := by
  rcases hb with ⟨hpos, haddr, hsz, hend⟩
  have hptr_pos : 0 < (Target.ptrSize T).raw := specInt_inBounds_pos_raw haddr
  have haddr_nn : 0 ≤ p.ptr.thin_pointer.addr :=
    ((specInt_inBounds_unsigned_iff hptr_pos).mp haddr).1
  have hm_nn : 0 ≤ elemSz.bytes * Int.ofNat m :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul_le : elemSz.bytes * Int.ofNat m ≤ elemSz.bytes * Int.ofNat n :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) (Int.natCast_nonneg _)
  exact ⟨hpos, haddr, specInt_inBounds_signed_nonneg_mono hm_nn hmul_le hsz,
    specInt_inBounds_unsigned_le (Int.add_nonneg haddr_nn hm_nn) (Int.add_le_add_left hmul_le _) hend⟩

theorem SliceAddrBounds.elem_at {T : Type} [Target T] {p : MrPlace} {elemSz : Size} {len i : Nat}
    (hb : SliceAddrBounds T p elemSz len) (hi : i < len) :
    0 < (sliceElemPlace p elemSz i).ptr.thin_pointer.addr ∧
    SpecInt.inBounds (elemSz.bytes * Int.ofNat i) .Signed (Target.ptrSize T) = true ∧
    SpecInt.inBounds elemSz.bytes .Signed (Target.ptrSize T) = true ∧
    SpecInt.inBounds (p.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat i)
      .Unsigned (Target.ptrSize T) = true := by
  have hle_i : SliceAddrBounds T p elemSz i := hb.mono_le (Nat.le_of_lt hi)
  have hle_1 : SliceAddrBounds T p elemSz 1 := hb.mono_le (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hi))
  have hpos_i : 0 < (sliceElemPlace p elemSz i).ptr.thin_pointer.addr := by
    rw [sliceElemPlace_addr]
    exact Int.lt_of_lt_of_le hb.1 (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  have heq1 : elemSz.bytes * Int.ofNat 1 = elemSz.bytes := by simp
  exact ⟨hpos_i, hle_i.2.2.1, heq1 ▸ hle_1.2.2.1, hle_i.2.2.2⟩

/-- Reversible `ptr_inbounds_alive` accessor for shared slices `(sliceHiTyRel H_T hsized).shrHiPlace`
    across an arbitrary mask `E ⊆ ⊤` (e.g., `⊤` for `IsShrCopyInterp`, or `⊤ \ ↑N` for
    `Cell`/`SpinMutex`). -/
def SliceShrInboundsAcc (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true) (E : CoPset) : Prop :=
  ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal),
    let elemSz := sliceElemSz H_T hsized
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us) ∗
      live_place_inbounds T p ⟨xs.length * elemSz.raw⟩ ⊢@{IProp GF}
      |={⊤, E}=> ∃ dq_al : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ={E, ⊤}=∗
          (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us))

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Automatic `SliceShrInboundsAcc ... ⊤` for any `UnsafeCell`-free `H_T` satisfying
    `IsShrCopyInterp pc H_T.semInterp` (all scalars, `bool`, `char`, `()`, `Box`, `Vec`, `[U]`,
    `Arc`, and tuples/enums thereof). -/
theorem sliceShrInboundsAcc_of_shrCopy (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hShrCopy : ∀ (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (u : LLBCVal),
      H_T.semInterp.shrPlace γt q p u ⊢@{IProp GF}
        ∃ mv : MrValue,
          live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty ∗
          (live_place_pts T pc.env p (.own q) mv H_T.semInterp.resolvedTy.ty -∗
            H_T.semInterp.shrPlace γt q p u)) :
    SliceShrInboundsAcc H_T hsized ⊤ := by
  intro γt q p xs ws us
  dsimp only
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  have helay := sliceElem_layout H_T hsized
  by_cases hzero : xs.length * elemSz.bytesNat = 0
  · iintro ⟨Hsl, _⟩
    have hmul0 : elemSz.bytes * Int.ofNat xs.length = 0 := by
      have h0 : elemSz.bytesNat * xs.length = 0 := by rw [Nat.mul_comm]; exact hzero
      have : (elemSz.raw : Int) * (xs.length : Int) = 0 := by exact_mod_cast h0
      simp only [Size.bytes, Int.ofNat_eq_natCast]; exact this
    imodintro
    iexists .discard
    isplitr [Hsl]
    · unfold ptr_inbounds_alive; rw [hmul0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexact Hsl
  · have hx_pos : 0 < xs.length := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    iintro ⟨Hsl, #Hinb⟩
    unfold HiTyRel.shrHiPlace
    dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
    icases Hsl with ⟨⟨%hwlen, HshrRel⟩, Hspl⟩
    icases (sliceDirectBridge H_T hsized).shrPlace_slice_iff γt q p us |>.mp $$ Hspl with Hspl'
    iunfold sliceShrPlace at Hspl'
    icases Hspl' with ⟨%hp_pure, Helems⟩
    ihave %hz_len := BigSepL2.bigSepL2_length $$ HshrRel
    have hus_len : us.length = xs.length := by
      have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip
      omega
    cases us with
    | nil =>
      simp only [List.length_nil] at hus_len
      omega
    | cons u0 us_tl =>
      rw [BigSepL.bigSepL_cons.to_eq]
      icases Helems with ⟨Hu0, Hu_tl⟩
      icases (hShrCopy γt q (sliceElemPlace p elemSz 0) u0) $$ Hu0 with ⟨%mv0, Hpts0, Hclose_u0⟩
      icases live_place_pts_extract_layout pc.env (sliceElemPlace p elemSz 0) (.own q) mv0
          H_T.semInterp.resolvedTy.ty $$ Hpts0 with
        ⟨%sz0, %al0, ⟨%hlay0, _, _, _⟩, Hpts0⟩
      rw [helay] at hlay0
      injection hlay0 with hlay0'; injection hlay0' with hsz_eq hal_eq
      subst hsz_eq hal_eq
      icases live_place_pts_with_alive_acc pc.env (sliceElemPlace p elemSz 0) (.own q) mv0
          H_T.semInterp.resolvedTy.ty elemSz elemAl helay hsz_pos $$ Hpts0 with
        ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
      have hinb_pos : (⟨xs.length * elemSz.raw⟩ : Size).bytesNat ≠ 0 := by
        change xs.length * elemSz.bytesNat ≠ 0; exact hzero
      have hinb_unfold : live_place_inbounds (T := T) (GF := GF) p ⟨xs.length * elemSz.raw⟩ =
          iprop(∃ id kind ba asz aal,
            ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p.ptr.thin_pointer.addr - ba ∧
              (p.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
            alloc_info (T := T) id kind ba asz aal) := by
        unfold live_place_inbounds; simp only [hinb_pos, ↓reduceIte]
      have hinb' : live_place_inbounds (T := T) (GF := GF) p ⟨xs.length * elemSz.raw⟩ ⊢
          iprop(∃ id kind ba asz aal,
            ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p.ptr.thin_pointer.addr - ba ∧
              (p.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
            alloc_info (T := T) id kind ba asz aal) := by rw [hinb_unfold]
      icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
      have hprov0' : p.ptr.thin_pointer.provenance = some (id0, ()) := by
        simpa [sliceElemPlace_provenance] using hprov0
      have hid_eq : id0 = id1 := by rw [hprov0'] at hprov1; cases hprov1; rfl
      subst hid_eq
      ihave %heq_info := alloc_info_agree (T := T) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$
        Hinfo0 Hinfo1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
      have htot_gt : 0 < elemSz.bytes * Int.ofNat xs.length := by
        have h : (0 : Int) < (elemSz.raw : Int) * (xs.length : Int) := by
          exact_mod_cast Nat.mul_pos hsz_pos hx_pos
        simp only [Size.bytes, Int.ofNat_eq_natCast]; exact h
      have htot_ne : elemSz.bytes * Int.ofNat xs.length ≠ 0 := Int.ne_of_gt htot_gt
      have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
            p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq' : IProp GF) =
          iprop(∃ id kind ba asz aal,
            ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
              0 ≤ p.ptr.thin_pointer.addr - ba ∧
              (p.ptr.thin_pointer.addr - ba) + ((elemSz.bytes * Int.ofNat xs.length).natAbs : Int) ≤ asz.bytes⌝ ∗
            alloc_info (T := T) id kind ba asz aal ∗
            alloc_alive (T := T) id kind asz dq') := by
        intro dq'; unfold ptr_inbounds_alive; simp only [htot_ne, htot_gt, ↓reduceIte]
      let dq_al := scaleDFrac (.own q) (qpMulNat elemSz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
      imodintro
      iexists dq_al
      isplitl [Hal0]
      · rw [hpi_eq dq_al]
        have hnatabs : ((elemSz.bytes * Int.ofNat xs.length).natAbs : Int) =
            (⟨xs.length * elemSz.raw⟩ : Size).bytes := by
          rw [Int.natAbs_of_nonneg (Int.le_of_lt htot_gt)]
          simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
        iexists id0, kind0, ba0, asz0, aal0
        isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
        iframe Hinfo1 Hal0
      · rw [hpi_eq dq_al]
        iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
        have hid' : id0 = id' := by rw [hprov0'] at hprov'; cases hprov'; rfl
        subst hid'
        ihave %heq' := alloc_info_agree (T := T) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
        ihave Hpts0' := Hclose_pts0 $$ Hraw0 Hal'
        ihave Hu0' := Hclose_u0 $$ Hpts0'
        imodintro
        isplitl [HshrRel]
        · isplitr; · ipureintro; exact hwlen
          iexact HshrRel
        · iapply (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps).shrPlace_slice_iff
            γt q p (u0 :: us_tl) |>.mpr
          dsimp only [sliceShrPlace]
          isplitr; · ipureintro; exact hp_pure
          rw [BigSepL.bigSepL_cons.to_eq]
          iframe Hu0' Hu_tl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Unconditional `ptr_inbounds_alive` accessor for ANY owned slice
    `(sliceHiTyRel H_T hsized).ownHiPlace` (including interior-mutable `Cell<T>` and `SpinMutex<T>`!),
    using `H_T.hi_load_val_hiPlace` and `H_T.hi_store_val_hiPlace_top` on element `0`. -/
theorem sliceOwnHiPlace_ptr_inbounds_acc (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal) :
    let elemSz := sliceElemSz H_T hsized
    (sliceHiTyRel H_T hsized).ownHiPlace γt p xs (.slice vs) ∗
      live_place_inbounds T p ⟨xs.length * elemSz.raw⟩ ⊢@{IProp GF}
      ∃ dq_al : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq_al ={⊤}=∗
          ∃ vs' : List LLBCVal,
            ⌜vs'.length = xs.length⌝ ∗
            (sliceHiTyRel H_T hsized).ownHiPlace γt p xs (.slice vs')) := by
  dsimp only
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  have helay := sliceElem_layout H_T hsized
  by_cases hzero : xs.length * elemSz.bytesNat = 0
  · iintro ⟨Hsl, _⟩
    irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
    icases slice_ownHiPlace_meta_withSem H_T _ (sliceDirectBridge H_T hsized) γt p xs vs $$ Hsl with
      ⟨⟨%hlen, _⟩, Hsl⟩
    have hmul0 : elemSz.bytes * Int.ofNat xs.length = 0 := by
      have h0 : elemSz.bytesNat * xs.length = 0 := by rw [Nat.mul_comm]; exact hzero
      have : (elemSz.raw : Int) * (xs.length : Int) = 0 := by exact_mod_cast h0
      simp only [Size.bytes, Int.ofNat_eq_natCast]; exact this
    iexists .discard
    isplitr [Hsl]
    · unfold ptr_inbounds_alive; rw [hmul0]; simp only [↓reduceIte]; itrivial
    · iintro _; imodintro; iexists vs
      isplitr; · ipureintro; exact hlen
      · iexact Hsl
  · have hx_pos : 0 < xs.length := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < elemSz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    iintro ⟨Hsl, #Hinb⟩
    irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
    icases slice_ownHiPlace_meta_withSem H_T _ (sliceDirectBridge H_T hsized) γt p xs vs $$ Hsl with
      ⟨⟨%hlen, _⟩, Hsl⟩
    have hvs_pos : 0 < vs.length := hlen ▸ hx_pos
    icases slice_ownHiPlace_index_acc_withSem H_T _ (sliceDirectBridge H_T hsized) γt p xs vs (i := 0) hvs_pos $$ Hsl with
      ⟨%hix0, H0, Hrestore0⟩
    icases H_T.hi_load_val_hiPlace γt (sliceElemPlace p elemSz 0) (xs[0]'hix0) (vs[0]'hvs_pos) hsized $$
        H0 with ⟨%mv0, Hpts0, _, Hmv0⟩
    icases live_place_pts_with_alive_acc pc.env (sliceElemPlace p elemSz 0) (.own 1) mv0
        H_T.semInterp.resolvedTy.ty elemSz elemAl helay hsz_pos $$ Hpts0 with
      ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, _⟩, #Hinfo0, Hraw0, Hal0, Hclose_pts0⟩
    have hinb_pos : (⟨xs.length * elemSz.raw⟩ : Size).bytesNat ≠ 0 := by
      change xs.length * elemSz.bytesNat ≠ 0; exact hzero
    have hinb_unfold : live_place_inbounds (T := T) (GF := GF) p ⟨xs.length * elemSz.raw⟩ =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by
      unfold live_place_inbounds; simp only [hinb_pos, ↓reduceIte]
    have hinb' : live_place_inbounds (T := T) (GF := GF) p ⟨xs.length * elemSz.raw⟩ ⊢
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + (⟨xs.length * elemSz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal) := by rw [hinb_unfold]
    icases hinb' $$ Hinb with ⟨%id1, %kind1, %ba1, %asz1, %aal1, ⟨%hprov1, %hge1, %hle1⟩, #Hinfo1⟩
    have hprov0' : p.ptr.thin_pointer.provenance = some (id0, ()) := by
      simpa [sliceElemPlace_provenance] using hprov0
    have hid_eq : id0 = id1 := by rw [hprov0'] at hprov1; cases hprov1; rfl
    subst hid_eq
    ihave %heq_info := alloc_info_agree (T := T) id0 kind0 kind1 ba0 ba1 asz0 asz1 aal0 aal1 $$
      Hinfo0 Hinfo1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq_info
    have htot_gt : 0 < elemSz.bytes * Int.ofNat xs.length := by
      have h : (0 : Int) < (elemSz.raw : Int) * (xs.length : Int) := by
        exact_mod_cast Nat.mul_pos hsz_pos hx_pos
      simp only [Size.bytes, Int.ofNat_eq_natCast]; exact h
    have htot_ne : elemSz.bytes * Int.ofNat xs.length ≠ 0 := Int.ne_of_gt htot_gt
    have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
          p.ptr.thin_pointer (elemSz.bytes * Int.ofNat xs.length) dq' : IProp GF) =
        iprop(∃ id kind ba asz aal,
          ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
            0 ≤ p.ptr.thin_pointer.addr - ba ∧
            (p.ptr.thin_pointer.addr - ba) + ((elemSz.bytes * Int.ofNat xs.length).natAbs : Int) ≤ asz.bytes⌝ ∗
          alloc_info (T := T) id kind ba asz aal ∗
          alloc_alive (T := T) id kind asz dq') := by
      intro dq'; unfold ptr_inbounds_alive; simp only [htot_ne, htot_gt, ↓reduceIte]
    let dq_al := scaleDFrac (.own 1) (qpMulNat elemSz.bytesNat hsz_pos (qp_nat_inv_default asz0.bytesNat))
    iexists dq_al
    isplitl [Hal0]
    · rw [hpi_eq dq_al]
      have hnatabs : ((elemSz.bytes * Int.ofNat xs.length).natAbs : Int) =
          (⟨xs.length * elemSz.raw⟩ : Size).bytes := by
        rw [Int.natAbs_of_nonneg (Int.le_of_lt htot_gt)]
        simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
      iexists id0, kind0, ba0, asz0, aal0
      isplitr; · ipureintro; exact ⟨hprov1, hge1, hnatabs ▸ hle1⟩
      iframe Hinfo1 Hal0
    · rw [hpi_eq dq_al]
      iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
      have hid' : id0 = id' := by rw [hprov0'] at hprov'; cases hprov'; rfl
      subst hid'
      ihave %heq' := alloc_info_agree (T := T) id0 kind0 k' ba0 ba' asz0 asz' aal0 aal' $$ Hinfo1 Hi'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      ihave Hpts0' := Hclose_pts0 $$ Hraw0 Hal'
      imod (hi_store_val_hiPlace_top H_T γt (sliceElemPlace p elemSz 0) (xs[0]'hix0) mv0 hsized) $$
        [Hpts0' Hmv0] with ⟨%v0', H0'⟩
      · iframe Hpts0' Hmv0
      imodintro
      iexists (vs.set 0 v0')
      isplitr; · ipureintro; simp [List.length_set, hlen]
      have hsetx : xs.set 0 (xs[0]'hix0) = xs := List.set_getElem_self hix0
      have hbi : (sliceHiTyRelWithSem H_T
          (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps)
          (sliceDirectBridge H_T hsized)).ownHiPlace γt p (xs.set 0 (xs[0]'hix0)) (.slice (vs.set 0 v0')) ⊢@{IProp GF}
          (sliceHiTyRelWithSem H_T
            (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps)
            (sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps)).ownHiPlace
            γt p xs (.slice (vs.set 0 v0')) := by
        rw [hsetx]
      ihave Hsl' := Hrestore0 $$ %(xs[0]'hix0) %v0' H0'
      iapply hbi $$ Hsl'

/-! ### 2.1 `core::slice::from_raw_parts` & `from_raw_parts_mut` Contiguous-Array Bridges -/

section FromRawPartsAndSplitAtBridges

/-- Contiguous element place matching `VecHiRel.elemPlace ptr elemSz i` without importing `VecHiRel`. -/
abbrev sliceRawElemPlace (ptr : MrPtr) (elemSz : Size) (i : Nat) : MrPlace :=
  sliceElemPlace { ptr := ptr.thin_pointer.widen none, aligned := true } elemSz i

/-- Pure header well-formedness matching `SlicePlacePure` for `ptr.thin_pointer.widen (some (.ElementCount len))`. -/
def SliceRawHeaderPure (T : Type) [Target T] (elemAl : Align) (ptr : MrPtr) (len : Nat) : Prop :=
  ptr.thin_pointer.addr ≠ 0 ∧
  elemAl.isAligned ptr.thin_pointer.addr = true ∧
  (IntType.usizeTy T).canRepresent (Int.ofNat len) = true

private theorem sliceRawElemPlace_eq (ptr : MrPtr) (meta? : Option (PointerMeta (BasicProvenance Unit)))
    (elemSz : Size) (i : Nat) :
    sliceRawElemPlace ptr elemSz i =
      sliceElemPlace { ptr := ptr.thin_pointer.widen meta?, aligned := true } elemSz i := by
  simp [sliceRawElemPlace, sliceElemPlace, placeOffset, ThinPointer.widen]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bigSepL_sliceRaw_shift_zero {α : Type} {f : MrPlace → α → IProp GF}
    (p : MrPlace) (sz : Size) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (sliceElemPlace p sz i) x) =
      ([∗list] i ↦ x ∈ xs, f (sliceElemPlace p sz (0 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem bigSepL_sliceRaw_shift_succ {α : Type} {f : MrPlace → α → IProp GF}
    (p : MrPlace) (sz : Size) (k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (sliceElemPlace p sz (k + (i + 1))) x) =
      ([∗list] i ↦ x ∈ xs, f (sliceElemPlace p sz (k + 1 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_extract_own_elems (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy),
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (sliceElemPlace p elemSz (k + i)) x_i v_i)) ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜vs.length = xs.length⌝ ∗
        ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
        ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (k + i)) v_i)
  | _, [] => by
    rw [BigSepL.bigSepL_nil.to_eq]; iintro _; iexists []
    isplitr; · ipureintro; rfl
    isplitr; · rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | k, x :: xs => by
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ (f := fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
    iintro ⟨⟨%v0, H0⟩, Hrest⟩
    icases (by unfold HiTyRel.ownHiPlace; exact .rfl :
      H_T.ownHiPlace γt (sliceElemPlace p elemSz (k + 0)) x v0 ⊢@{IProp GF}
        H_T.ownRel γt x v0 ∗ H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (k + 0)) v0) $$ H0 with
      ⟨Hown0, Hpl0⟩
    icases slice_extract_own_elems H_T γt p elemSz (k + 1) xs $$ Hrest with ⟨%vs, %hlen, Howns, Hpls⟩
    iexists (v0 :: vs); isplitr; · ipureintro; simp [hlen]
    isplitl [Hown0 Howns]; · rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hown0 Howns
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ (f := fun p' v_i => H_T.semInterp.ownPlace γt p' v_i)]
    iframe Hpl0 Hpls

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_recombine_own_elems (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (vs : List LLBCVal),
      ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
      ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (k + i)) v_i) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (sliceElemPlace p elemSz (k + i)) x_i v_i))
  | _, [], [] => by
    rw [BigSepL2.bigSepL2_nil.to_eq, BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
    iintro _; itrivial
  | _, [], _ :: _ | _, _ :: _, [] => by
    iintro ⟨H, _⟩; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | k, x :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ (f := fun p' v_i => H_T.semInterp.ownPlace γt p' v_i),
      BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ (f := fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
    iintro ⟨⟨Ho0, Hos⟩, ⟨Hp0, Hps⟩⟩
    isplitl [Ho0 Hp0]
    · iexists v; unfold HiTyRel.ownHiPlace; iframe Ho0 Hp0
    · iapply slice_recombine_own_elems H_T γt p elemSz (k + 1) xs vs; iframe Hos Hps

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem slice_split_shr_elems (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)),
      ws.length = xs.length →
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt q (sliceElemPlace p elemSz (k + i)) pair.1 pair.2.2 pair.2.1) ⊣⊢@{IProp GF}
      ([∗list] aw; u_i ∈ xs.zip (ws.map Prod.snd); ws.map Prod.fst,
        H_T.shrRel γt q aw.1 aw.2 u_i) ∗
      ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
        H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz (k + i)) u_i)
  | _, [], [], _ => by
    simp only [List.zip_nil_left, List.map_nil, BigSepL.bigSepL_nil.to_eq, BigSepL2.bigSepL2_nil.to_eq]
    exact BI.emp_sep.symm
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h
  | k, x :: xs, (u0, w0) :: ws, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := slice_split_shr_elems H_T γt q p elemSz (k + 1) xs ws hlen
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.zip_cons_cons,
      BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ
        (f := fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1),
      BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_sliceRaw_shift_succ (f := fun p' u_i => H_T.semInterp.shrPlace γt q p' u_i)]
    dsimp only; isplit
    · iintro ⟨H0, Hrest⟩
      icases (by unfold HiTyRel.shrHiPlace; exact .rfl :
        H_T.shrHiPlace γt q (sliceElemPlace p elemSz (k + 0)) x w0 u0 ⊢@{IProp GF}
          H_T.shrRel γt q x w0 u0 ∗ H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz (k + 0)) u0) $$
        H0 with ⟨Hshr0, Hpl0⟩
      icases ih.mp $$ Hrest with ⟨Hshrs, Hpls⟩
      isplitl [Hshr0 Hshrs]; · iframe Hshr0 Hshrs
      · iframe Hpl0 Hpls
    · iintro ⟨⟨Hshr0, Hshrs⟩, ⟨Hpl0, Hpls⟩⟩
      isplitl [Hshr0 Hpl0]; · unfold HiTyRel.shrHiPlace; iframe Hshr0 Hpl0
      · iapply ih.mpr; iframe Hshrs Hpls

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `core::slice::from_raw_parts_mut` separation-logic bridge:
    converts a contiguous array of `H_T.ownHiPlace` elements at `sliceRawElemPlace ptr elemSz i`
    into `(sliceHiTyRel H_T hsized).ownHiPlace` at wide pointer `ptr.thin_pointer.widen (some (.ElementCount xs.length))`
    together with a length-preserving restoration wand back to the raw element array (directly
    composable with `VecHiRel` `as_mut_slice`). -/
theorem sliceRawArrayOwn_to_sliceOwnHiPlace (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (ptr : MrPtr) (xs : List H_T.HiTy)
    (hhdr : SliceRawHeaderPure T (sliceElemAl H_T hsized) ptr xs.length) :
    let elemSz := sliceElemSz H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
      H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i)) ⊢@{IProp GF}
      ∃ vs : List LLBCVal,
        ⌜vs.length = xs.length⌝ ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
        (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
          (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs' (.slice vs') -∗
          ⌜xs'.length = xs.length⌝ ∗
          ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i))) := by
  intro elemSz p_slice
  let br := sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps
  have hpeq : ∀ i, sliceRawElemPlace ptr elemSz i = sliceElemPlace p_slice elemSz i :=
    fun i => sliceRawElemPlace_eq ptr (some (.ElementCount (Int.ofNat xs.length))) elemSz i
  have hsp : SlicePlacePure T p_slice (sliceElemAl H_T hsized) xs.length :=
    ⟨rfl, rfl, hhdr.2.1, hhdr.1, hhdr.2.2⟩
  iintro Helems
  have heq_in : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i) : IProp GF) =
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (sliceElemPlace p_slice elemSz (0 + i)) x_i v_i)) :=
    BigSepL.bigSepL_eq fun {i _} _ => by rw [Nat.zero_add, hpeq i]
  rw [heq_in]
  icases slice_extract_own_elems H_T γt p_slice elemSz 0 xs $$ Helems with
    ⟨%vs, %hlen, Howns, Hpls⟩
  iexists vs
  isplitr; · ipureintro; exact hlen
  isplitl [Howns Hpls]
  · unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]
    isplitl [Howns]; · iexact Howns
    iapply (br.ownPlace_slice_iff γt p_slice vs).mpr; dsimp only [sliceOwnPlace]
    isplitr; · ipureintro; rw [hlen]; exact hsp
    rw [bigSepL_sliceRaw_shift_zero (f := fun p' v_i => H_T.semInterp.ownPlace γt p' v_i)]
    iexact Hpls
  · iintro %xs' %vs' Hsl'
    irevert Hsl'; dsimp only [sliceHiTyRel]; iintro Hsl'
    icases slice_ownHiPlace_meta_withSem H_T _ br γt p_slice xs' vs' $$ Hsl' with ⟨⟨%hlv, %hsp'⟩, Hsl'⟩
    have hlen_eq : xs'.length = xs.length := by
      have hm1 : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat vs'.length)) := hsp'.1
      have hm2 : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) := rfl
      rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2
      rw [← hlv]; exact Int.ofNat.inj h2.symm
    isplitr; · ipureintro; exact hlen_eq
    icases (by unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; exact .rfl :
      (sliceHiTyRelWithSem H_T (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps) br).ownHiPlace
          γt p_slice xs' (.slice vs') ⊢@{IProp GF}
        ([∗list] x_i; v_i ∈ xs'; vs', H_T.ownRel γt x_i v_i) ∗
        (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps).ownPlace
          γt p_slice (.slice vs')) $$ Hsl' with
      ⟨Howns', Hpls'⟩
    icases (br.ownPlace_slice_iff γt p_slice vs').mp $$ Hpls' with Hpls''
    iunfold sliceOwnPlace at Hpls''; icases Hpls'' with ⟨_, Hpls'''⟩
    irevert Hpls'''
    rw [bigSepL_sliceRaw_shift_zero (f := fun p' v_i => H_T.semInterp.ownPlace γt p' v_i)]
    iintro Hpls'''
    ihave Hrec := slice_recombine_own_elems H_T γt p_slice elemSz 0 xs' vs' $$ [Howns' Hpls''']
    · iframe Howns' Hpls'''
    have heq_out : ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (sliceElemPlace p_slice elemSz (0 + i)) x_i v_i) : IProp GF) =
        ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i)) :=
      BigSepL.bigSepL_eq fun {i _} _ => by rw [Nat.zero_add, ← hpeq i]
    irevert Hrec; rw [heq_out]; iintro Hrec; iexact Hrec

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `core::slice::from_raw_parts` separation-logic bridge:
    converts a contiguous array of fractional `H_T.shrHiPlace` elements at `sliceRawElemPlace ptr elemSz i`
    into `(sliceHiTyRel H_T hsized).shrHiPlace` at wide pointer `ptr.thin_pointer.widen (some (.ElementCount xs.length))`
    together with a restoration wand back to the raw shared array at fraction `q`. -/
theorem sliceRawArrayShr_to_sliceShrHiPlace (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (hwlen : ws.length = xs.length)
    (hhdr : SliceRawHeaderPure T (sliceElemAl H_T hsized) ptr xs.length) :
    let elemSz := sliceElemSz H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    let ws_sl := ws.map Prod.snd
    let us_sl := ws.map Prod.fst
    ([∗list] i ↦ pair ∈ xs.zip ws,
      H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) ⊢@{IProp GF}
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) ∗
      ((sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) -∗
        ([∗list] i ↦ pair ∈ xs.zip ws,
          H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1)) := by
  intro elemSz p_slice ws_sl us_sl
  let br := sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps
  have hpeq : ∀ i, sliceRawElemPlace ptr elemSz i = sliceElemPlace p_slice elemSz i :=
    fun i => sliceRawElemPlace_eq ptr (some (.ElementCount (Int.ofNat xs.length))) elemSz i
  have hsp : SlicePlacePure T p_slice (sliceElemAl H_T hsized) us_sl.length := by
    have hus_len : us_sl.length = xs.length := by simp [us_sl, hwlen]
    rw [hus_len]; exact ⟨rfl, rfl, hhdr.2.1, hhdr.1, hhdr.2.2⟩
  iintro Helems
  have heq_in : ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1 : IProp GF) =
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt q (sliceElemPlace p_slice elemSz (0 + i)) pair.1 pair.2.2 pair.2.1) :=
    BigSepL.bigSepL_eq fun {i _} _ => by rw [Nat.zero_add, hpeq i]
  rw [heq_in]
  icases (slice_split_shr_elems H_T γt q p_slice elemSz 0 xs ws hwlen).mp $$ Helems with ⟨Hshrs, Hpls⟩
  isplitl [Hshrs Hpls]
  · unfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
    isplitl [Hshrs]
    · isplitr; · ipureintro; simp [ws_sl, hwlen]
      iexact Hshrs
    · iapply (br.shrPlace_slice_iff γt q p_slice us_sl).mpr; dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hsp
      rw [bigSepL_sliceRaw_shift_zero (f := fun p' u_i => H_T.semInterp.shrPlace γt q p' u_i)]
      iexact Hpls
  · iintro Hsl'
    irevert Hsl'; dsimp only [sliceHiTyRel]; iintro Hsl'
    icases (by unfold HiTyRel.shrHiPlace; exact .rfl :
      (sliceHiTyRelWithSem H_T (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps) br).shrHiPlace
          γt q p_slice xs ws_sl (.slice us_sl) ⊢@{IProp GF}
        sliceShrRel H_T γt q xs ws_sl (.slice us_sl) ∗
        (sliceSemTyInterp pc H_T.semInterp hsized H_T.zeroShareSteps).shrPlace
          γt q p_slice (.slice us_sl)) $$ Hsl' with
      ⟨Hshrs'', Hpls'⟩
    icases (by dsimp only [sliceShrRel]; exact .rfl :
      sliceShrRel H_T γt q xs ws_sl (.slice us_sl) ⊢@{IProp GF}
        ⌜ws_sl.length = xs.length⌝ ∗ [∗list] aw; u_i ∈ xs.zip ws_sl; us_sl, H_T.shrRel γt q aw.1 aw.2 u_i) $$
      Hshrs'' with ⟨_, Hshrs'⟩
    icases (br.shrPlace_slice_iff γt q p_slice us_sl).mp $$ Hpls' with Hpls''
    iunfold sliceShrPlace at Hpls''; icases Hpls'' with ⟨_, Hpls'''⟩
    irevert Hpls'''
    rw [bigSepL_sliceRaw_shift_zero (f := fun p' u_i => H_T.semInterp.shrPlace γt q p' u_i)]
    iintro Hpls'''
    iapply (slice_split_shr_elems H_T γt q p_slice elemSz 0 xs ws hwlen).mpr
    iframe Hshrs' Hpls'''

/-- Split `p` into prefix `[0..mid)` and suffix `[mid..len)` wide slice places for
    `split_at` / `split_at_mut`. -/
def sliceSplitPlaces (p : MrPlace) (elemSz : Size) (mid len : Nat) : MrPlace × MrPlace :=
  ({ ptr := p.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat mid))), aligned := p.aligned },
   { ptr := (sliceElemPlace p elemSz mid).ptr.thin_pointer.widen
       (some (.ElementCount (Int.ofNat (len - mid)))),
     aligned := p.aligned })

private theorem sliceElemPlace_split_suf (p : MrPlace) (elemSz : Size) (mid len j : Nat) :
    sliceElemPlace (sliceSplitPlaces p elemSz mid len).2 elemSz j = sliceElemPlace p elemSz (mid + j) := by
  simp only [sliceSplitPlaces, sliceElemPlace, placeOffset, ThinPointer.widen,
    Size.bytes, Int.ofNat_eq_natCast]
  congr 3
  change (p.ptr.thin_pointer.addr + ↑(mid * elemSz.raw)) + ↑(j * elemSz.raw) =
    p.ptr.thin_pointer.addr + ↑((mid + j) * elemSz.raw)
  rw [Nat.add_mul, Int.natCast_add, Int.add_assoc]

private theorem sliceElemPlace_split_pre (p : MrPlace) (elemSz : Size) (mid len j : Nat) :
    sliceElemPlace (sliceSplitPlaces p elemSz mid len).1 elemSz j = sliceElemPlace p elemSz j := by
  simp only [sliceSplitPlaces, sliceElemPlace, placeOffset, ThinPointer.widen]

private theorem usizeTy_canRepresent_mono_nat {T : Type} [Target T]
    (hptr8 : Target.ptrSize T = ⟨8⟩) {m n : Nat} (hle : m ≤ n)
    (hn : (IntType.usizeTy T).canRepresent (Int.ofNat n) = true) :
    (IntType.usizeTy T).canRepresent (Int.ofNat m) = true := by
  rw [usizeTy_canRepresent_iff_lt hptr8] at hn ⊢; omega

private theorem list_take_zip {α β : Type} : ∀ (n : Nat) (xs : List α) (ys : List β),
    (xs.zip ys).take n = (xs.take n).zip (ys.take n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.take_succ_cons, list_take_zip n xs ys]

private theorem list_drop_zip {α β : Type} : ∀ (n : Nat) (xs : List α) (ys : List β),
    (xs.zip ys).drop n = (xs.drop n).zip (ys.drop n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: xs, _ :: ys => by
    simp only [List.zip_cons_cons, List.drop_succ_cons, list_drop_zip n xs ys]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `<[T]>::split_at_mut` splitting & recombination bridge matching `slice_split_at_mut_itree`. -/
theorem slice_ownHiPlace_split_at (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    (γt : LLBCThreadId) (p : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal)
    (mid : Nat) (hmid : mid ≤ xs.length) (hpos : 0 < p.ptr.thin_pointer.addr) :
    let elemSz := sliceElemSz H_T hsized
    let (pL, pR) := sliceSplitPlaces p elemSz mid xs.length
    (sliceHiTyRel H_T hsized).ownHiPlace γt p xs (.slice vs) ⊢@{IProp GF}
      ∃ vsL vsR : List LLBCVal,
        ⌜vsL.length = mid ∧ vsR.length = xs.length - mid⌝ ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt pL (xs.take mid) (.slice vsL) ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt pR (xs.drop mid) (.slice vsR) ∗
        (∀ (xsL' xsR' : List H_T.HiTy) (vsL' vsR' : List LLBCVal),
          ⌜xsL'.length = mid ∧ xsR'.length = xs.length - mid⌝ -∗
          (sliceHiTyRel H_T hsized).ownHiPlace γt pL xsL' (.slice vsL') -∗
          (sliceHiTyRel H_T hsized).ownHiPlace γt pR xsR' (.slice vsR') -∗
          ∃ vs' : List LLBCVal,
            (sliceHiTyRel H_T hsized).ownHiPlace γt p (xsL' ++ xsR') (.slice vs')) := by
  intro elemSz
  let elemAl := sliceElemAl H_T hsized
  let br := sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps
  have helay := sliceElem_layout H_T hsized
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty elemSz elemAl
      H_T.semInterp.tyWf.ty_wf helay
  iintro Hsl
  irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
  icases slice_ownHiPlace_meta_withSem H_T _ br γt p xs vs $$ Hsl with ⟨⟨%hlen_vs, %hp_pure⟩, Hsl⟩
  iunfold HiTyRel.ownHiPlace at Hsl
  irevert Hsl
  dsimp only [sliceHiTyRelWithSem, sliceOwnRel]
  iintro ⟨Howns, Hpls⟩
  icases (br.ownPlace_slice_iff γt p vs).mp $$ Hpls with Hpls'
  iunfold sliceOwnPlace at Hpls'
  icases Hpls' with ⟨%_, Helems⟩
  have hmid_vs : mid ≤ vs.length := hlen_vs ▸ hmid
  have htake_xs : (xs.take mid).length = mid := List.length_take_of_le hmid
  have htake_vs : (vs.take mid).length = mid := List.length_take_of_le hmid_vs
  have hdrop_xs : (xs.drop mid).length = xs.length - mid := List.length_drop
  have hdrop_vs : (vs.drop mid).length = vs.length - mid := List.length_drop
  have howns_app : ([∗list] a_i; v_i ∈ xs; vs, H_T.ownRel γt a_i v_i) ⊣⊢@{IProp GF}
      ([∗list] a_i; v_i ∈ xs.take mid; vs.take mid, H_T.ownRel γt a_i v_i) ∗
      ([∗list] a_i; v_i ∈ xs.drop mid; vs.drop mid, H_T.ownRel γt a_i v_i) := by
    conv => lhs; rw [← List.take_append_drop mid xs, ← List.take_append_drop mid vs]
    exact BigSepL2.bigSepL2_append (PROP := IProp GF) (Or.inl (htake_xs.trans htake_vs.symm))
  have hpls_app : ([∗list] i ↦ v ∈ vs, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz i) v) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vs.take mid, H_T.semInterp.ownPlace γt (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).1 elemSz i) v) ∗
      ([∗list] j ↦ v ∈ vs.drop mid, H_T.semInterp.ownPlace γt (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).2 elemSz j) v) := by
    have heq_take : ([∗list] i ↦ v ∈ vs.take mid,
          H_T.semInterp.ownPlace γt (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).1 elemSz i) v : IProp GF) =
        ([∗list] i ↦ v ∈ vs.take mid, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz i) v) :=
      BigSepL.bigSepL_eq fun {i _} _ => by rw [sliceElemPlace_split_pre]
    have heq_drop : ([∗list] j ↦ v ∈ vs.drop mid,
          H_T.semInterp.ownPlace γt (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).2 elemSz j) v : IProp GF) =
        ([∗list] j ↦ v ∈ vs.drop mid, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (mid + j)) v) :=
      BigSepL.bigSepL_eq fun {j _} _ => by rw [sliceElemPlace_split_suf]
    rw [heq_take, heq_drop]
    have hsplit : vs = vs.take mid ++ vs.drop mid := (List.take_append_drop mid vs).symm
    conv => lhs; rw [hsplit, (BigSepL.bigSepL_append (PROP := IProp GF)).to_eq]
    have heq_idx : ([∗list] j ↦ v ∈ vs.drop mid,
          H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (j + (vs.take mid).length)) v : IProp GF) =
        ([∗list] j ↦ v ∈ vs.drop mid, H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (mid + j)) v) :=
      BigSepL.bigSepL_eq fun {j _} _ => by rw [htake_vs, Nat.add_comm]
    rw [heq_idx]; exact .rfl
  icases howns_app.mp $$ Howns with ⟨HownL, HownR⟩
  icases hpls_app.mp $$ Helems with ⟨HplL, HplR⟩
  have hspL : SlicePlacePure T (sliceSplitPlaces p elemSz mid xs.length).1 elemAl (vs.take mid).length := by
    dsimp only [sliceSplitPlaces]
    refine ⟨by simp [ThinPointer.widen, htake_vs], hp_pure.2.1, hp_pure.2.2.1, hp_pure.2.2.2.1, ?_⟩
    exact usizeTy_canRepresent_mono_nat hptr8 (by omega) hp_pure.2.2.2.2
  have hspR : SlicePlacePure T (sliceSplitPlaces p elemSz mid xs.length).2 elemAl (vs.drop mid).length := by
    dsimp only [sliceSplitPlaces]
    refine ⟨by simp [ThinPointer.widen, hdrop_vs, hlen_vs], hp_pure.2.1, ?_, ?_, ?_⟩
    · simp only [ThinPointer.widen, sliceElemPlace_addr]; exact array_elem_aligned_step hp_pure.2.2.1 hdvd mid
    · dsimp only [ThinPointer.widen]
      rw [sliceElemPlace_addr]
      exact Int.ne_of_gt (Int.lt_of_lt_of_le hpos (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)))
    · exact usizeTy_canRepresent_mono_nat hptr8 (by omega) hp_pure.2.2.2.2
  iexists (vs.take mid), (vs.drop mid)
  isplitr; · ipureintro; exact ⟨htake_vs, by rw [hdrop_vs, hlen_vs]⟩
  isplitl [HownL HplL]
  · iunfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]
    isplitl [HownL]; · iexact HownL
    iapply (br.ownPlace_slice_iff γt _ (vs.take mid)).mpr; dsimp only [sliceOwnPlace]
    isplitr; · ipureintro; exact hspL
    iexact HplL
  isplitl [HownR HplR]
  · iunfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]
    isplitl [HownR]; · iexact HownR
    iapply (br.ownPlace_slice_iff γt _ (vs.drop mid)).mpr; dsimp only [sliceOwnPlace]
    isplitr; · ipureintro; exact hspR
    iexact HplR
  · iintro %xsL' %xsR' %vsL' %vsR' %⟨hxL, hxR⟩ HL' HR'
    irevert HL'; iunfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]; iintro ⟨HownL', HplL'⟩
    irevert HR'; iunfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceOwnRel]; iintro ⟨HownR', HplR'⟩
    icases (br.ownPlace_slice_iff γt _ vsL').mp $$ HplL' with HplL''
    icases (br.ownPlace_slice_iff γt _ vsR').mp $$ HplR' with HplR''
    iunfold sliceOwnPlace at HplL'' HplR''
    icases HplL'' with ⟨%hspL', HelemsL'⟩
    icases HplR'' with ⟨%hspR', HelemsR'⟩
    ihave %hlL := BigSepL2.bigSepL2_length $$ HownL'
    ihave %hlR := BigSepL2.bigSepL2_length $$ HownR'
    have hlvL : vsL'.length = mid := hlL.symm.trans hxL
    have hlvR : vsR'.length = xs.length - mid := hlR.symm.trans hxR
    have hlen_app : (vsL' ++ vsR').length = vs.length := by
      simp [List.length_append, hlvL, hlvR, hlen_vs]; omega
    iexists (vsL' ++ vsR')
    isplitl [HownL' HownR']
    · iapply (BigSepL2.bigSepL2_append (PROP := IProp GF) (Or.inl hlL)).mpr
      iframe HownL' HownR'
    · iapply (br.ownPlace_slice_iff γt p (vsL' ++ vsR')).mpr; dsimp only [sliceOwnPlace]
      isplitr; · ipureintro; rw [hlen_app]; exact hp_pure
      rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq]
      isplitl [HelemsL']
      · have heqL : ([∗list] i ↦ v ∈ vsL', H_T.semInterp.ownPlace γt
              (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).1 elemSz i) v : IProp GF) =
            ([∗list] i ↦ v ∈ vsL', H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz i) v) :=
          BigSepL.bigSepL_eq fun {i _} _ => by rw [sliceElemPlace_split_pre]
        rw [← heqL]; iexact HelemsL'
      · have heqR : ([∗list] j ↦ v ∈ vsR', H_T.semInterp.ownPlace γt
              (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).2 elemSz j) v : IProp GF) =
            ([∗list] j ↦ v ∈ vsR', H_T.semInterp.ownPlace γt (sliceElemPlace p elemSz (j + vsL'.length)) v) :=
          BigSepL.bigSepL_eq fun {j _} _ => by
            rw [sliceElemPlace_split_suf, hlvL, Nat.add_comm]
        rw [← heqR]; iexact HelemsR'

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `<[T]>::split_at` shared splitting bridge matching `slice_split_at_itree`. -/
theorem slice_shrHiPlace_split_at (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hptr8 : Target.ptrSize T = ⟨8⟩)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (mid : Nat) (hmid : mid ≤ xs.length) (hpos : 0 < p.ptr.thin_pointer.addr) :
    let elemSz := sliceElemSz H_T hsized
    let (pL, pR) := sliceSplitPlaces p elemSz mid xs.length
    (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us) ⊢@{IProp GF}
      (sliceHiTyRel H_T hsized).shrHiPlace γt q pL (xs.take mid) (ws.take mid) (.slice (us.take mid)) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q pR (xs.drop mid) (ws.drop mid) (.slice (us.drop mid)) ∗
      ((sliceHiTyRel H_T hsized).shrHiPlace γt q pL (xs.take mid) (ws.take mid) (.slice (us.take mid)) -∗
       (sliceHiTyRel H_T hsized).shrHiPlace γt q pR (xs.drop mid) (ws.drop mid) (.slice (us.drop mid)) -∗
       (sliceHiTyRel H_T hsized).shrHiPlace γt q p xs ws (.slice us)) := by
  intro elemSz
  let elemAl := sliceElemAl H_T hsized
  let br := sliceSemBridge_direct pc H_T.semInterp hsized H_T.zeroShareSteps
  have helay := sliceElem_layout H_T hsized
  have hdvd : elemSz.bytes % elemAl.bytes = 0 :=
    Ty.wf_layout_sized_aligned T pc.env.prog H_T.semInterp.resolvedTy.ty elemSz elemAl
      H_T.semInterp.tyWf.ty_wf helay
  iintro Hsl
  irevert Hsl; dsimp only [sliceHiTyRel]; iintro Hsl
  iunfold HiTyRel.shrHiPlace at Hsl
  irevert Hsl
  dsimp only [sliceHiTyRelWithSem, sliceShrRel]
  iintro ⟨⟨%hwlen, HshrRel⟩, Hspl⟩
  icases (br.shrPlace_slice_iff γt q p us).mp $$ Hspl with Hspl'
  iunfold sliceShrPlace at Hspl'
  icases Hspl' with ⟨%hp_pure, Helems⟩
  ihave %hz_len := BigSepL2.bigSepL2_length $$ HshrRel
  have hus_len : us.length = xs.length := by
    have hz : (xs.zip ws).length = min xs.length ws.length := List.length_zip; omega
  have hmid_w : mid ≤ ws.length := hwlen ▸ hmid
  have hmid_u : mid ≤ us.length := hus_len ▸ hmid
  have htake_x : (xs.take mid).length = mid := List.length_take_of_le hmid
  have htake_w : (ws.take mid).length = mid := List.length_take_of_le hmid_w
  have htake_u : (us.take mid).length = mid := List.length_take_of_le hmid_u
  have hdrop_x : (xs.drop mid).length = xs.length - mid := List.length_drop
  have hdrop_w : (ws.drop mid).length = ws.length - mid := List.length_drop
  have hdrop_u : (us.drop mid).length = us.length - mid := List.length_drop
  have hzip_take : (xs.zip ws).take mid = (xs.take mid).zip (ws.take mid) := list_take_zip mid xs ws
  have hzip_drop : (xs.zip ws).drop mid = (xs.drop mid).zip (ws.drop mid) := list_drop_zip mid xs ws
  have hshrs_app : ([∗list] aw; u_i ∈ xs.zip ws; us, H_T.shrRel γt q aw.1 aw.2 u_i) ⊣⊢@{IProp GF}
      ([∗list] aw; u_i ∈ (xs.take mid).zip (ws.take mid); us.take mid, H_T.shrRel γt q aw.1 aw.2 u_i) ∗
      ([∗list] aw; u_i ∈ (xs.drop mid).zip (ws.drop mid); us.drop mid, H_T.shrRel γt q aw.1 aw.2 u_i) := by
    have htake_zw : ((xs.zip ws).take mid).length = (us.take mid).length := by
      rw [hzip_take, List.length_zip, htake_x, htake_w, htake_u]; exact Nat.min_self mid
    conv => lhs; rw [← List.take_append_drop mid (xs.zip ws), ← List.take_append_drop mid us]
    rw [hzip_take, hzip_drop]
    exact BigSepL2.bigSepL2_append (PROP := IProp GF) (Or.inl (hzip_take ▸ htake_zw))
  have hpls_app : ([∗list] i ↦ u ∈ us, H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz i) u) ⊣⊢@{IProp GF}
      ([∗list] i ↦ u ∈ us.take mid, H_T.semInterp.shrPlace γt q (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).1 elemSz i) u) ∗
      ([∗list] j ↦ u ∈ us.drop mid, H_T.semInterp.shrPlace γt q (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).2 elemSz j) u) := by
    have heq_take : ([∗list] i ↦ u ∈ us.take mid,
          H_T.semInterp.shrPlace γt q (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).1 elemSz i) u : IProp GF) =
        ([∗list] i ↦ u ∈ us.take mid, H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz i) u) :=
      BigSepL.bigSepL_eq fun {i _} _ => by rw [sliceElemPlace_split_pre]
    have heq_drop : ([∗list] j ↦ u ∈ us.drop mid,
          H_T.semInterp.shrPlace γt q (sliceElemPlace (sliceSplitPlaces p elemSz mid xs.length).2 elemSz j) u : IProp GF) =
        ([∗list] j ↦ u ∈ us.drop mid, H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz (mid + j)) u) :=
      BigSepL.bigSepL_eq fun {j _} _ => by rw [sliceElemPlace_split_suf]
    rw [heq_take, heq_drop]
    have hsplit : us = us.take mid ++ us.drop mid := (List.take_append_drop mid us).symm
    conv => lhs; rw [hsplit, (BigSepL.bigSepL_append (PROP := IProp GF)).to_eq]
    have heq_idx : ([∗list] j ↦ u ∈ us.drop mid,
          H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz (j + (us.take mid).length)) u : IProp GF) =
        ([∗list] j ↦ u ∈ us.drop mid, H_T.semInterp.shrPlace γt q (sliceElemPlace p elemSz (mid + j)) u) :=
      BigSepL.bigSepL_eq fun {j _} _ => by rw [htake_u, Nat.add_comm]
    rw [heq_idx]; exact .rfl
  icases hshrs_app.mp $$ HshrRel with ⟨HshrL, HshrR⟩
  icases hpls_app.mp $$ Helems with ⟨HplL, HplR⟩
  have hspL : SlicePlacePure T (sliceSplitPlaces p elemSz mid xs.length).1 elemAl (us.take mid).length := by
    dsimp only [sliceSplitPlaces]
    refine ⟨by simp [ThinPointer.widen, htake_u], hp_pure.2.1, hp_pure.2.2.1, hp_pure.2.2.2.1, ?_⟩
    exact usizeTy_canRepresent_mono_nat hptr8 (by omega) hp_pure.2.2.2.2
  have hspR : SlicePlacePure T (sliceSplitPlaces p elemSz mid xs.length).2 elemAl (us.drop mid).length := by
    dsimp only [sliceSplitPlaces]
    refine ⟨by simp [ThinPointer.widen, hdrop_u, hus_len], hp_pure.2.1, ?_, ?_, ?_⟩
    · simp only [ThinPointer.widen, sliceElemPlace_addr]; exact array_elem_aligned_step hp_pure.2.2.1 hdvd mid
    · dsimp only [ThinPointer.widen]
      rw [sliceElemPlace_addr]
      exact Int.ne_of_gt (Int.lt_of_lt_of_le hpos (Int.le_add_of_nonneg_right (Int.natCast_nonneg _)))
    · exact usizeTy_canRepresent_mono_nat hptr8 (by omega) hp_pure.2.2.2.2
  isplitl [HshrL HplL]
  · iunfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
    isplitl [HshrL]
    · isplitr; · ipureintro; omega
      iexact HshrL
    · iapply (br.shrPlace_slice_iff γt q _ (us.take mid)).mpr; dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hspL
      iexact HplL
  isplitl [HshrR HplR]
  · iunfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]
    isplitl [HshrR]
    · isplitr; · ipureintro; omega
      iexact HshrR
    · iapply (br.shrPlace_slice_iff γt q _ (us.drop mid)).mpr; dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hspR
      iexact HplR
  · iintro HL' HR'
    irevert HL'; iunfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]; iintro ⟨⟨_, HshrL'⟩, HplL'⟩
    irevert HR'; iunfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceShrRel]; iintro ⟨⟨_, HshrR'⟩, HplR'⟩
    icases (br.shrPlace_slice_iff γt q _ (us.take mid)).mp $$ HplL' with HplL''
    icases (br.shrPlace_slice_iff γt q _ (us.drop mid)).mp $$ HplR' with HplR''
    iunfold sliceShrPlace at HplL'' HplR''
    icases HplL'' with ⟨_, HelemsL'⟩
    icases HplR'' with ⟨_, HelemsR'⟩
    isplitl [HshrL' HshrR']
    · isplitr; · ipureintro; exact hwlen
      iapply hshrs_app.mpr; iframe HshrL' HshrR'
    · iapply (br.shrPlace_slice_iff γt q p us).mpr; dsimp only [sliceShrPlace]
      isplitr; · ipureintro; exact hp_pure
      iapply hpls_app.mpr; iframe HelemsL' HelemsR'

end FromRawPartsAndSplitAtBridges

/-! ### 2.2 `NaPool γt (↑unsyncN)`-Absorbing `LFnSpec` Definitions -/

section LFnSpecDefinitions

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::mem::replace<T>(&mut dest, src) -> T`
    coupled to `wpWith (MSpecs γt) ⊤ TermPost (mem_replace_itree a_dest a_src) Ψ`. -/
noncomputable def memReplaceLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_dest : MrPlace) (a_dest a_src : H_T.HiTy) (v_dest : LLBCVal) (mv_src : MrValue)
    (Ψ : H_T.HiTy × H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let tTy := H_T.semInterp.resolvedTy.ty
    let refMutTy := Ty.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_dest.ptr, refMutTy), (mv_src, tTy)] ∧
        p_dest.ptr.metadata = none ∧ p_dest.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_T.ownHiPlace γt p_dest a_dest v_dest ∗
      live_place_inbounds T p_dest elemSz ∗
      H_T.hiOwnVal γt a_src mv_src ∗
      wpWith (MSpecs γt) ⊤ TermPost (mem_replace_itree a_dest a_src) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    iprop(
      NaPool γt (↑unsyncN) ∗
      (∃ v_new : LLBCVal, H_T.ownHiPlace γt p_dest a_src v_new) ∗
      live_place_inbounds T p_dest elemSz ∗
      H_T.hiOwnVal γt a_dest rv ∗
      Ψ (a_dest, a_src))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::mem::swap<T>(&mut x, &mut y)`
    coupled to `wpWith (MSpecs γt) ⊤ TermPost (mem_swap_itree a_x a_y) Ψ`. -/
noncomputable def memSwapLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
    (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refMutTy := Ty.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_x.ptr, refMutTy), (.Ptr p_y.ptr, refMutTy)] ∧
        p_x.ptr.metadata = none ∧ p_x.aligned = true ∧
        p_y.ptr.metadata = none ∧ p_y.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_T.ownHiPlace γt p_x a_x v_x ∗
      live_place_inbounds T p_x elemSz ∗
      H_T.ownHiPlace γt p_y a_y v_y ∗
      live_place_inbounds T p_y elemSz ∗
      wpWith (MSpecs γt) ⊤ TermPost (mem_swap_itree a_x a_y) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    iprop(
      ⌜rv = .Tuple []⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (∃ v_x' v_y' : LLBCVal,
        H_T.ownHiPlace γt p_x a_y v_x' ∗ H_T.ownHiPlace γt p_y a_x v_y') ∗
      live_place_inbounds T p_x elemSz ∗
      live_place_inbounds T p_y elemSz ∗
      Ψ ((), a_y, a_x))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T]>::len(&[T]) -> usize`
    over `(sliceHiTyRel H_T hsized).shrHiPlace` at fraction `q : Qp`. -/
noncomputable def sliceLenLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (Ψ : Usize64 → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refShrSliceTy := Ty.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_slice.ptr, refShrSliceTy)] ∧
        p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
        p_slice.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_len_itree (rustLayoutOfHi H_T hsized) xs) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    iprop(
      ∃ n : Usize64,
        ⌜rv = .Int (Int.ofNat xs.length) ∧ n.toNat = xs.length ∧ n.val = Int.ofNat xs.length⌝ ∗
        NaPool γt (↑unsyncN) ∗
        (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
        live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        Ψ n)

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T]>::index(&[T], usize) -> &T`,
    covering both in-bounds element focus (with fractional `q` slice restoration wand)
    and out-of-bounds panic (`TermE.term .Abort` → `TermPost .Abort`). -/
noncomputable def sliceIndexShrLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (q : Qp) (p_slice : MrPlace)
    (xs : List H_T.HiTy) (ws : List H_T.ShrWit) (us : List LLBCVal)
    (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refShrSliceTy := Ty.Ptr (.Ref .Immutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_slice.ptr, refShrSliceTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
        SliceAddrBounds T p_slice elemSz xs.length ∧
        p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
        p_slice.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_index_shr_itree xs idx) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let p_elem := sliceElemPlace p_slice elemSz idx.toNat
    iprop(
      ∃ (hix : idx.toNat < xs.length) (hiw : idx.toNat < ws.length) (hiu : idx.toNat < us.length),
        ⌜rv = .Ptr p_elem.ptr⌝ ∗
        NaPool γt (↑unsyncN) ∗
        H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hix) (ws[idx.toNat]'hiw) (us[idx.toNat]'hiu) ∗
        live_place_inbounds T p_elem elemSz ∗
        (H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hix) (ws[idx.toNat]'hiw) (us[idx.toNat]'hiu) -∗
          (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws (.slice us)) ∗
        Ψ (xs[idx.toNat]'hix))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<[T]>::index_mut(&mut [T], usize) -> &mut T`,
    covering both in-bounds element focus (`H_T.ownHiPlace` + `xs.set` slice restoration wand)
    and out-of-bounds panic (`TermE.term .Abort` → `TermPost .Abort`). -/
noncomputable def sliceIndexMutLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_slice : MrPlace) (xs : List H_T.HiTy) (vs : List LLBCVal)
    (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let refMutSliceTy := Ty.Ptr (.Ref .Mutable (sliceHiTyRel H_T hsized).semInterp.resolvedTy.pointee)
    iprop(
      ⌜args = [(.Ptr p_slice.ptr, refMutSliceTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
        SliceAddrBounds T p_slice elemSz xs.length ∧
        p_slice.ptr.metadata = some (.ElementCount (Int.ofNat xs.length)) ∧
        p_slice.aligned = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_index_mut_itree xs idx) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let p_elem := sliceElemPlace p_slice elemSz idx.toNat
    iprop(
      ∃ (hix : idx.toNat < xs.length) (v_i : LLBCVal),
        ⌜rv = .Ptr p_elem.ptr⌝ ∗
        NaPool γt (↑unsyncN) ∗
        H_T.ownHiPlace γt p_elem (xs[idx.toNat]'hix) v_i ∗
        live_place_inbounds T p_elem elemSz ∗
        (∀ (a' : H_T.HiTy) (v' : LLBCVal),
          H_T.ownHiPlace γt p_elem a' v' -∗
          ∃ vs' : List LLBCVal,
            (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice (xs.set idx.toNat a') (.slice vs')) ∗
        Ψ (xs[idx.toNat]'hix, fun a' => pure (xs.set idx.toNat a')))

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::slice::from_raw_parts` wrapping a
    contiguous raw shared element array (`sliceRawElemPlace`) into `(sliceHiTyRel H_T).shrHiPlace`. -/
noncomputable def sliceFromRawPartsLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (in_ptr_ty : PtrType) (q : Qp) (ptr : MrPtr)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (len : Usize64) (Ψ : List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let elemAl := sliceElemAl H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    iprop(
      ⌜args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int len.val, .Int (IntType.usizeTy T))] ∧
        len.toNat = xs.length ∧ ws.length = xs.length ∧
        SliceRawHeaderPure T elemAl ptr xs.length ∧
        SliceAddrBounds T p_slice elemSz xs.length⌝ ∗
      NaPool γt (↑unsyncN) ∗
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_from_raw_parts_itree xs len) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    let ws_sl := ws.map Prod.snd
    let us_sl := ws.map Prod.fst
    iprop(
      ⌜rv = .Ptr p_slice.ptr⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      ((sliceHiTyRel H_T hsized).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) -∗
        ([∗list] i ↦ pair ∈ xs.zip ws,
          H_T.shrHiPlace γt q (sliceRawElemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1)) ∗
      Ψ xs)

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `core::slice::from_raw_parts_mut` wrapping a
    contiguous raw owned element array (`sliceRawElemPlace`) into `(sliceHiTyRel H_T).ownHiPlace`. -/
noncomputable def sliceFromRawPartsMutLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (in_ptr_ty : PtrType) (ptr : MrPtr)
    (xs : List H_T.HiTy) (len : Usize64)
    (Ψ : List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    let elemSz := sliceElemSz H_T hsized
    let elemAl := sliceElemAl H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    iprop(
      ⌜args = [(.Ptr (ptr.thin_pointer.widen none), .Ptr in_ptr_ty), (.Int len.val, .Int (IntType.usizeTy T))] ∧
        len.toNat = xs.length ∧
        SliceRawHeaderPure T elemAl ptr xs.length ∧
        SliceAddrBounds T p_slice elemSz xs.length⌝ ∗
      NaPool γt (↑unsyncN) ∗
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i)) ∗
      live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (slice_from_raw_parts_itree xs len) Ψ)
  Post γt rv :=
    let elemSz := sliceElemSz H_T hsized
    let p_slice : MrPlace :=
      { ptr := ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat xs.length))), aligned := true }
    iprop(
      ∃ vs : List LLBCVal,
        ⌜rv = .Ptr p_slice.ptr ∧ vs.length = xs.length⌝ ∗
        NaPool γt (↑unsyncN) ∗
        (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs (.slice vs) ∗
        live_place_inbounds T p_slice ⟨xs.length * elemSz.raw⟩ ∗
        (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
          (sliceHiTyRel H_T hsized).ownHiPlace γt p_slice xs' (.slice vs') -∗
          ⌜xs'.length = xs.length⌝ ∗
          ([∗list] i ↦ x_i ∈ xs', iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (sliceRawElemPlace ptr elemSz i) x_i v_i))) ∗
        Ψ xs)

end LFnSpecDefinitions

end Layer2BridgesAndSpecs

/-! ## Section 3: Reusable `LCfgWP` Frame, Validation, Load/Store, & Return Combinators -/

section LCfgWPMemAndSliceHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private abbrev mrNoErr {GF : BundledGFunctors} : TerminationInfo → IProp GF :=
  MiniRust.Iris.NoErrPost

private theorem thread_jumpToBlock_append_singleton {M : Type} [Memory M]
    (callers : SpecList (StackFrame M)) (fr : StackFrame M)
    (st : ThreadState) (up : SpecList (ThinPointer (Memory.Provenance M)))
    (nb : BbName) :
    ({ stack := callers ++ [fr], state := st, unwind_payloads := up } :
      Thread M).jumpToBlock nb =
      .ret { stack := callers ++ [fr.jumpToBlock nb], state := st, unwind_payloads := up } := by
  unfold Thread.jumpToBlock Thread.mutateCurFrame
  have hne : ((callers ++ [fr]).isEmpty) = false := by cases callers <;> rfl
  have hge : decide ((callers ++ [fr]).len - 1 ≥ 0) = true := by
    apply decide_eq_true
    change ((callers ++ [fr]).length : Int) - 1 ≥ 0
    simp
  have htoNat : ((callers ++ [fr]).len - 1).toNat = callers.length := by
    change (((callers ++ [fr]).length : Int) - 1).toNat = callers.length
    simp
  have hget : (callers ++ [fr])[callers.length]? = some fr := by simp
  have hset : (callers ++ [fr]).set callers.length (fr.jumpToBlock nb) = callers ++ [fr.jumpToBlock nb] := by
    induction callers with
    | nil => rfl
    | cons _ _ _ => simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte, SpecList.mutateAtM, SpecList.indexAtM,
    assertM, hge, htoNat, hget, Option.unwrapM, Bind.bind, Pure.pure,
    liftM, MonadLiftT.monadLift, Specr.ITree.bind, Specr.ITree.pure, hset]

private theorem lstmt_validate_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (place : PlaceExpr) (fn_entry : Bool)
    (Φ : Thread (BasicMem T) → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self place
        (fun p ty =>
          iprop(∃ (v : MrValue) (D : IProp GF),
            ⌜ty.Wf T pc.env.prog ∧ Target.WidePtrWf T ∧
              (∃ init frame, self.stack = init ++ [frame]) ∧
              (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
                langH T SpawnOblig mrNoErr; ⊤ {{ fun () => D }})⌝ ∗
            live_place_pts T pc.env p (.own 1) v ty ∗ D ∗
            (live_place_pts T pc.env p (.own 1) v ty ∗ D -∗ Φ self))) ⊢@{IProp GF}
      LStmtWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Validate place fn_entry) Φ :=
  lstmt_validate_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self place fn_entry Φ _ .rfl

private theorem lstmt_assign_uninit_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self dst
        (fun p ty_dst =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self src
            (fun v ty_src =>
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts_uninit T pc.env p (.own 1) ty_dst ∗
                val_valid T pc.env v ty_dst ∗
                (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self)))) ⊢@{IProp GF}
      LStmtWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.Assign dst src) Φ :=
  lstmt_assign_uninit_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self dst src Φ _ .rfl

private theorem lstmt_assign_live_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ F₃ : CoPset}
    (self : Thread (BasicMem T)) (dst : PlaceExpr) (src : ValueExpr)
    (Φ : Thread (BasicMem T) → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self dst
        (fun p ty_dst =>
          LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₂ F₃ self src
            (fun v ty_src => ∃ v_old,
              iprop(⌜ty_dst = ty_src ∧ Target.WidePtrWf T ∧ ty_dst.Wf T pc.env.prog⌝ ∗
                live_place_pts T pc.env p (.own 1) v_old ty_dst ∗
                val_valid T pc.env v ty_dst ∗
                (live_place_pts T pc.env p (.own 1) v ty_dst -∗ Φ self)))) ⊢@{IProp GF}
      LStmtWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₃ self
        (.Assign dst src) Φ :=
  lstmt_assign_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self dst src Φ _ .rfl

private theorem lval_load_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (source : PlaceExpr)
    (Φ : MrValue → Ty → IProp GF) :
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self source
        (fun p ty => iprop(∃ dq v D,
          ⌜ty.Wf T pc.env.prog ∧
            (D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
              langH T SpawnOblig mrNoErr; ⊤ {{ fun () => D }})⌝ ∗
          live_place_pts T pc.env p dq v ty ∗ D ∗
          (live_place_pts T pc.env p dq v ty ∗ D -∗ Φ v ty))) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Load source) Φ :=
  lval_load_live emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self source Φ _ .rfl

private theorem lplace_deref_ref_wp (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (tid : ThreadId) {F₁ F₂ : CoPset}
    (self : Thread (BasicMem T)) (operand : ValueExpr) (ty : Ty)
    (Φ : MrPlace → Ty → IProp GF) :
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self operand
        (fun val opTy => iprop(∃ ptr_type pointee p' dq mv innerTy sz al tyLay tyAlign,
          ⌜val = .Ptr p'.ptr ∧ opTy = .Ptr ptr_type ∧ ptr_type.safePointee = some pointee ∧
            pc.env.computeAlign pointee.layout p'.ptr.metadata = .ret al ∧
            pc.env.computeSize pointee.layout p'.ptr.metadata = .ret sz ∧
            innerTy.layout? T = some (.Sized sz al) ∧
            ty.layout T = .ret tyLay ∧ pc.env.computeAlign tyLay p'.ptr.metadata = .ret tyAlign ∧
            tyAlign.isAligned p'.ptr.thin_pointer.addr = true⌝ ∗
          live_place_pts T pc.env p' dq mv innerTy ∗
          live_place_inbounds T p' sz ∗
          (live_place_pts T pc.env p' dq mv innerTy -∗ Φ p' ty))) ⊢@{IProp GF}
      LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf SpawnOblig mrNoErr tid ⊤ F₁ F₂ self
        (.Deref operand ty) Φ :=
  lplace_deref_ref_live_pts emptyHiInstCtx γt γf SpawnOblig mrNoErr tid self operand ty Φ _ .rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem localPlace_of_perm {fr : StackFrame (BasicMem T)}
    {x : Nat} {id : AllocId} {ba : Address} {ty : Ty} {sz : Size} {al : Align}
    {px : ThinPointer (BasicProvenance Unit)}
    {entries : List (LocalName × ThinPointer (BasicProvenance Unit))}
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hsort : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries entries)
    (hmem : (⟨mkName x⟩, px) ∈ entries)
    (hpx : px = { addr := ba, provenance := some (id, ()) }) :
    alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T fr x id ba ty sz al := by
  have hget : fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) } := by
    rw [← hpx]
    exact LLBC.IrisExt.specMap_get_of_perm_sorted hsort hperm hmem
  unfold localPlace
  iintro Hinfo
  isplitr; · ipureintro; exact ⟨hfty, hget⟩
  iexact Hinfo

private theorem lcfg_mem_validate_local_ptr
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (fnEntry : Bool) (ty : Ty)
    (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Validate (.Local ⟨mkName x⟩) fnEntry))
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    ▷ (localPlace T fr x id ba ty sz al ∗
        live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗ D ∗
        (live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty -∗ D -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.Validate (.Local ⟨mkName x⟩) fnEntry) hblk hne hstmt)
  inext
  icases Hpre with ⟨#Hlp, Hpts, HD, Hk⟩
  iapply (lstmt_validate_wp γt γf (threadWP pc.env TermPost) tid
    (F₁ := F) (F₂ := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    (.Local ⟨mkName x⟩) fnEntry)
  ihave Hpl := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } fr x id ba ty sz al hcur $$ Hlp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hpts HD Hk] Hpl
  iintro %p %ty' ⟨%hp, %hty⟩; subst hp hty
  iexists v, D
  isplitr
  · ipureintro; exact ⟨hwf, hwide, ⟨callers, fr, rfl⟩, hd⟩
  isplitl [Hpts]; · iexact Hpts
  isplitl [HD]; · iexact HD
  iintro ⟨Hpts', HD'⟩
  iexists callers, fr
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hpts' HD'

private theorem lcfg_mem_opt_validate_local_ptr
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : List Statement) (term : Terminator) (kind : BbKind)
    (x : Nat) (ty : Ty) (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (v : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block =
      some ⟨pre ++ (if retag then [.Validate (.Local ⟨mkName x⟩) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = Int.ofNat pre.length)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang v ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    localPlace T fr x id ba ty sz al ∗
      live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗ D ∗
      (live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty -∗ D -∗
        LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
          { stack := callers ++ [{ fr with next_stmt := Int.ofNat pre.length + (if retag then 1 else 0) }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases retag with
  | false =>
    iintro ⟨_, Hpts, HD, Hk⟩
    have heq_fr : ({ fr with next_stmt := Int.ofNat pre.length + (if false then 1 else 0) } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨fn, locs, spa, nb, ns, ex⟩
      dsimp only at hn; simp [hn]
    irevert Hk; rw [heq_fr]; iintro Hk
    iapply Hk $$ Hpts HD
  | true =>
    iintro ⟨#Hlp, Hpts, HD, Hk⟩
    simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [.Validate (.Local ⟨mkName x⟩) false] ++ post)) = false := by
      rw [hn]; simp [SpecList.len]; omega
    have hstmt : SpecList.indexAtM (pre ++ [.Validate (.Local ⟨mkName x⟩) false] ++ post) fr.next_stmt =
        .ret (.Validate (.Local ⟨mkName x⟩) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid exits callers fr up _ x false ty
      id ba sz al v D hblk hne hstmt hcur hwf hd)
    inext; iframe Hlp Hpts HD
    iintro Hpts' HD'
    rw [← hn]; iapply Hk $$ Hpts' HD'

private theorem lcfg_mem_storageLive_fresh
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (sz : Size) (al : Align)
    (entries : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries entries)
    (hfresh : ∀ p, (⟨mkName x⟩, p) ∈ entries → False)
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T pc.env.prog) :
    ▷ (∀ (id : AllocId) (ba : Address) (locs' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))),
        ⌜LLBC.IrisExt.specMapSorted locs' ∧
          List.Perm locs'.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: entries) ∧
          fr.locals.get ⟨mkName x⟩ = none ∧
          locs' = fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }⌝ -∗
        let fr' : StackFrame (BasicMem T) := { fr with locals := locs', next_stmt := fr.next_stmt + 1 }
        iprop(stackSlotTok T id .Stack ba sz al -∗
          alloc_info (T := T) id .Stack ba sz al -∗
          localPlace T fr' x id ba ty sz al -∗
          live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) ty -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [fr'], state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hnone : fr.locals.get ⟨mkName x⟩ = none :=
    LLBC.IrisExt.specMap_get_none_of_perm_not_mem hsorted hperm hfresh
  iintro Hk
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.StorageLive ⟨mkName x⟩) hblk hne hstmt)
  inext
  ihave Hsl := lstmt_storageLive_raw_fresh_sorted emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
    (E := ⊤) (F := F) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr ⟨mkName x⟩ ty sz al rfl hsorted hfty hlay hwf hnone $$ []
  · itrivial
  iapply (LStmtWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hk] Hsl
  iintro %th1 ⟨%id, %ba, %⟨_, _, _, hsorted', hget', _, hth1⟩, Htok, Hun⟩
  subst hth1
  let locs' := fr.locals.insertOnly ⟨mkName x⟩ { addr := ba, provenance := some (id, ()) }
  iexists callers, ({ fr with locals := locs' } : StackFrame (BasicMem T))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  dsimp only
  icases stackSlotTok_extract_info id .Stack ba sz al $$ Htok with ⟨Htok, #Hinfo⟩
  have hperm' : List.Perm locs'.entries
      ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: entries) :=
    (LLBC.IrisExt.specMap_perm_insertOnly_of_get_none fr.locals ⟨mkName x⟩ _ hnone).trans
      (List.Perm.cons _ hperm)
  let fr' : StackFrame (BasicMem T) := { fr with locals := locs', next_stmt := fr.next_stmt + 1 }
  have hlp : alloc_info (T := T) id .Stack ba sz al ⊢@{IProp GF} localPlace T fr' x id ba ty sz al := by
    unfold localPlace; iintro H; isplitr
    · ipureintro; exact ⟨hfty, hget'⟩
    · iexact H
  ihave #Hlp := hlp $$ Hinfo
  have hun_eq : ({ ptr := ThinPointer.widen { addr := ba, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
      stackPlace id ba := rfl
  rw [hun_eq]
  iapply Hk $$ %id %ba %locs' %⟨hsorted', hperm', hnone, rfl⟩ Htok Hinfo Hlp Hun

private theorem lcfg_mem_storageDead_uninit
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: rest))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    ▷ (stackSlotTok T id .Stack ba sz al ∗
        live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) ty ∗
        (∀ locs',
          ⌜LLBC.IrisExt.specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hget : fr.locals.get ⟨mkName x⟩ = some { addr := ba, provenance := some (id, ()) } :=
    LLBC.IrisExt.specMap_get_of_perm_sorted hsorted hperm (by simp)
  iintro Hpre
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.StorageDead ⟨mkName x⟩) hblk hne hstmt)
  inext
  icases Hpre with ⟨Htok, Hun, Hk⟩
  have hun_eq : ({ ptr := ThinPointer.widen { addr := ba, provenance := some (id, ()) } none, aligned := true } : MrPlace) =
      stackPlace id ba := rfl
  rw [← hun_eq]
  ihave Hsd := lstmt_storageDead_raw_uninit_sorted emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
    (E := ⊤) (F := F) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    callers fr ⟨mkName x⟩ ty sz al { addr := ba, provenance := some (id, ()) } id rfl
    hsorted hfty hlay hget rfl $$ [Htok Hun]
  · iframe Htok Hun
  iapply (LStmtWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hk] Hsd
  iintro %th1 ⟨%locs', %hrem, %hsorted', _, _, %hth1⟩
  subst hth1
  have hlocs'_eq : (fr.locals.remove ⟨mkName x⟩).2 = locs' := by rw [hrem]
  have hperm_rem := LLBC.IrisExt.specMap_perm_remove_of_sorted_get_some fr.locals ⟨mkName x⟩ _ hsorted hget
  rw [hlocs'_eq] at hperm_rem
  have hperm' : List.Perm locs'.entries rest := (hperm_rem.symm.trans hperm).cons_inv
  iexists callers, ({ fr with locals := locs' } : StackFrame (BasicMem T))
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ %locs' %⟨hsorted', hperm'⟩

private theorem lcfg_mem_storageDead_live
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (ty : Ty) (v : MrValue)
    (id : AllocId) (ba : Address) (sz : Size) (al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead ⟨mkName x⟩))
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((⟨mkName x⟩, { addr := ba, provenance := some (id, ()) }) :: rest))
    (hfty : fr.func.locals.get ⟨mkName x⟩ = some ty)
    (hlay : ty.layout? T = some (.Sized sz al)) :
    ▷ (stackSlotTok T id .Stack ba sz al ∗
        live_place_pts T pc.env (stackPlace id ba) (.own 1) v ty ∗
        (∀ locs',
          ⌜LLBC.IrisExt.specMapSorted locs' ∧ List.Perm locs'.entries rest⌝ -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with locals := locs', next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Htok, Hpts, Hk⟩
  iapply (lcfg_mem_storageDead_uninit γt γf TermPost tid exits callers fr up blk x ty id ba sz al rest
    hblk hne hstmt hsorted hperm hfty hlay)
  inext
  iframe Htok Hk
  iapply (live_place_pts_to_uninit pc.env (stackPlace id ba) (.own 1) v ty) $$ Hpts

private theorem lcfg_mem_return_live_perm
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (caller_fr fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_local_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : MrValue)
    (ret_id : AllocId) (ret_sz : Size) (ret_al : Align)
    (rest : List (LocalName × ThinPointer (BasicProvenance Unit))) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return)
    (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty)
    (hsorted : LLBC.IrisExt.specMapSorted fr.locals)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_local_ptr) :: rest))
    (hprov : ret_local_ptr.provenance = some (ret_id, ()))
    (hlay : callee_ty.layout? T = some (.Sized ret_sz ret_al))
    (hwf : callee_ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang ret_val callee_ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    D ∗
      stackSlotTok T ret_id .Stack ret_local_ptr.addr ret_sz ret_al ∗
      live_place_pts T pc.env { ptr := ret_local_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      listSep (live_local_slot_res T pc.env fr.func) rest ∗
      live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ∗
      (D -∗ NaPool γt F -∗
        live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty -∗
        threadWP pc.env TermPost tid
          { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  have hloc : fr.locals.get fr.func.ret = some ret_local_ptr :=
    LLBC.IrisExt.specMap_get_of_perm_sorted hsorted hperm (by simp)
  have hmem : (fr.func.ret, ret_local_ptr) ∈ fr.locals.entries :=
    hperm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨pref, suff, hentries⟩ := List.append_of_mem hmem
  have hperm_rest : List.Perm rest (pref ++ suff) := by
    have h1 : List.Perm ((fr.func.ret, ret_local_ptr) :: rest) (pref ++ (fr.func.ret, ret_local_ptr) :: suff) :=
      hperm.symm.trans (by rw [hentries])
    exact (h1.trans List.perm_middle).cons_inv
  iintro ⟨HD, Htok, Hpts, Hrest, Hdst, Hcont⟩
  iapply (lcfg_return_live hwide emptyHiInstCtx γt γf TermPost tid exits caller_fr fr callers up
    blk nb ub caller_ret_ptr ret_local_ptr callee_ty ret_val pref suff D
    hblk heq hterm hpop hret hloc hentries hwf hd)
  isplitl [HD]; · iexact HD
  isplitl [Htok]
  · iexists ret_id, ret_sz, ret_al
    isplitr
    · ipureintro; exact ⟨hprov, hlay⟩
    · iexact Htok
  isplitl [Hpts]; · iexact Hpts
  isplitl [Hrest]; · iapply (listSep_perm (live_local_slot_res T pc.env fr.func) hperm_rest).mp; iexact Hrest
  isplitl [Hdst]; · iexact Hdst
  iexact Hcont

/-- Generic `LPlaceWP` rule for `.Deref (.Load (.Local r)) ty` over `&mut T` backed by
    `localPlace`, `live_place_pts`, and `live_place_inbounds`. -/
private theorem lplace_mem_deref_refMut_hi
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (r : Nat) (id_r : AllocId) (ba_r : Address) (sz_r : Size) (al_r : Align)
    (pointee : PointeeInfo) (ty : Ty) (sz : Size) (al : Align)
    (p_tgt : MrPlace) (mv_tgt : MrValue)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hmeta : p_tgt.ptr.metadata = none)
    (hpt_lay : pointee.layout = .Sized sz al)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf_ref : (Ty.Ptr (.Ref .Mutable pointee)).Wf T pc.env.prog) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    localPlace T fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) sz_r al_r -∗
    live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) -∗
    live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty -∗
    live_place_inbounds T p_tgt sz -∗
    LPlaceWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
      (threadWP pc.env TermPost) mrNoErr tid ⊤ F F th
      (.Deref (.Load (.Local ⟨mkName r⟩)) ty)
      (fun p' ty' => iprop(⌜p' = p_tgt ∧ ty' = ty⌝ ∗
        live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗
        live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)))) := by
  intro th
  iintro #Hlp_r Hp_r Hp_t #Hinb
  iapply (lplace_deref_ref_wp γt γf (threadWP pc.env TermPost) tid
    (F₁ := F) (F₂ := F) th (.Load (.Local ⟨mkName r⟩)) ty)
  have hlv : iprop(localPlace T fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) sz_r al_r ∗
      live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
      live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗
      live_place_inbounds T p_tgt sz) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
      (threadWP pc.env TermPost) mrNoErr tid ⊤ F F th
      (.Load (.Local ⟨mkName r⟩))
      (fun val opTy => iprop(⌜val = .Ptr p_tgt.ptr ∧ opTy = .Ptr (.Ref .Mutable pointee)⌝ ∗
        live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
        live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty)) := by
    iintro ⟨#Hlp_r', Hp_r', Hp_t', #Hinb'⟩
    have hd_ref : iprop(live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗ live_place_inbounds T p_tgt sz) ⊢
        WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee))).run) @>
          langH T (threadWP pc.env TermPost) mrNoErr; ⊤
          {{ fun () => iprop(live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗ live_place_inbounds T p_tgt sz) }} := by
      iintro ⟨Hp', #Hinb''⟩
      iapply (live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) mrNoErr tid pc.env
        p_tgt (.own 1) mv_tgt ty (.Ref .Mutable pointee) pointee sz al rfl
        (by rw [hmeta, hpt_lay]; rfl) hlay)
      iframe Hp' Hinb''
    ihave Hld := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid
      (F := F)
      th fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) sz_r al_r (.own 1) (.Ptr p_tgt.ptr)
      iprop(live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗ live_place_inbounds T p_tgt sz)
      hcur hwf_ref hd_ref $$ Hlp_r' Hp_r' [Hp_t']
    · iframe Hp_t' Hinb'
    · iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [] Hld
      iintro %val %opTy ⟨%hp, Hp_r'', Hp_t'', _⟩
      isplitr; · ipureintro; exact hp
      iframe Hp_r'' Hp_t''
  ihave Hlv := hlv $$ [Hp_r Hp_t]
  · iframe Hlp_r Hp_r Hp_t Hinb
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [] Hlv
  iintro %val %opTy ⟨⟨%hval, %hop⟩, Hp_r', Hp_t'⟩; subst hval hop
  icases live_place_pts_extract_layout pc.env p_tgt (.own 1) mv_tgt ty $$ Hp_t' with
    ⟨%sz', %al', ⟨%hlay', %hty_lay, %hal_ok', _⟩, Hp_t'⟩
  rw [hlay] at hlay'; injection hlay' with h1; injection h1 with h2 h3; subst sz' al'
  iexists (.Ref .Mutable pointee), pointee, p_tgt, (.own 1), mv_tgt, ty, sz, al, (.Sized sz al), al
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, by rw [hmeta, hpt_lay]; rfl, by rw [hmeta, hpt_lay]; rfl,
      hlay, hty_lay, by rw [hmeta]; rfl, hal_ok'⟩
  iframe Hp_t' Hinb
  iintro Hp_t'
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hp_t' Hp_r'

/-- Generic `LValWP` rule for `.Load (.Deref (.Load (.Local r)) ty)` backed by `localPlace` on `r`
    and `live_place_pts` + `live_place_inbounds` + `D`-guarded deref check on the target `p_tgt`. -/
private theorem lval_mem_load_deref_local
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (fr : StackFrame (BasicMem T))
    (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (r : Nat) (id_r : AllocId) (ba_r : Address) (sz_r : Size) (al_r : Align)
    (pointee : PointeeInfo) (ty : Ty) (sz : Size) (al : Align)
    (p_tgt : MrPlace) (mv_tgt : MrValue) (D : IProp GF)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hmeta : p_tgt.ptr.metadata = none)
    (hpt_lay : pointee.layout = .Sized sz al)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf_ref : (Ty.Ptr (.Ref .Mutable pointee)).Wf T pc.env.prog)
    (hwf_ty : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_tgt ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    localPlace T fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) sz_r al_r -∗
    live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) -∗
    live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty -∗
    live_place_inbounds T p_tgt sz -∗
    D -∗
    LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
      (threadWP pc.env TermPost) mrNoErr tid ⊤ F F th
      (.Load (.Deref (.Load (.Local ⟨mkName r⟩)) ty))
      (fun v t => iprop(⌜v = mv_tgt ∧ t = ty⌝ ∗
        live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
        live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗ D)) := by
  intro th
  iintro #Hlp_r Hp_r Hp_t #Hinb HD
  iapply (lval_load_wp γt γf (threadWP pc.env TermPost) tid
    (F₁ := F) (F₂ := F) th (.Deref (.Load (.Local ⟨mkName r⟩)) ty))
  ihave Hpl := lplace_mem_deref_refMut_hi γt γf TermPost tid (F := F) fr callers up r id_r ba_r sz_r al_r
    pointee ty sz al p_tgt mv_tgt hcur hmeta hpt_lay hlay hwf_ref $$ Hlp_r Hp_r Hp_t Hinb
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [HD] Hpl
  iintro %p' %ty' ⟨⟨%hp', %hty'⟩, Hp_t', Hp_r'⟩; subst hp' hty'
  iexists (.own 1), mv_tgt, D
  isplitr; · ipureintro; exact ⟨hwf_ty, hd⟩
  iframe Hp_t' HD
  iintro ⟨Hp_t'', HD'⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iframe Hp_r' Hp_t'' HD'

private theorem lcfg_mem_opt_validate_deref_refMut_hi
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (retag : Bool) (pre post : List Statement) (term : Terminator) (kind : BbKind)
    (r : Nat) (id_r : AllocId) (ba_r : Address)
    (pointee : PointeeInfo) (ty : Ty) (sz : Size) (al : Align)
    (p_tgt : MrPlace) (mv_tgt : MrValue) (D : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block =
      some ⟨pre ++ (if retag then [.Validate (.Deref (.Load (.Local ⟨mkName r⟩)) ty) false] else []) ++ post, term, kind⟩)
    (hn : fr.next_stmt = Int.ofNat pre.length)
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hmeta : p_tgt.ptr.metadata = none)
    (hpt_lay : pointee.layout = .Sized sz al)
    (hlay : ty.layout? T = some (.Sized sz al))
    (hwf_ref : (Ty.Ptr (.Ref .Mutable pointee)).Wf T pc.env.prog)
    (hwf_ty : ty.Wf T pc.env.prog)
    (hd : D ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang mv_tgt ty).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => D }}) :
    localPlace T fr r id_r ba_r (.Ptr (.Ref .Mutable pointee)) (Target.ptrSize T) (Target.ptrAlign T) ∗
      live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) ∗
      live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty ∗
      live_place_inbounds T p_tgt sz ∗
      D ∗
      (live_place_pts T pc.env (stackPlace id_r ba_r) (.own 1) (.Ptr p_tgt.ptr) (.Ptr (.Ref .Mutable pointee)) -∗
        live_place_pts T pc.env p_tgt (.own 1) mv_tgt ty -∗
        D -∗
        LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
          { stack := callers ++ [{ fr with next_stmt := Int.ofNat pre.length + (if retag then 1 else 0) }],
            state := .Enabled, unwind_payloads := up }) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  cases retag with
  | false =>
    iintro ⟨_, Hp_r, Hp_t, _, HD, Hk⟩
    have heq_fr : ({ fr with next_stmt := Int.ofNat pre.length + (if false then 1 else 0) } :
        StackFrame (BasicMem T)) = fr := by
      rcases fr with ⟨fn, locs, spa, nb, ns, ex⟩
      dsimp only at hn; simp [hn]
    irevert Hk; rw [heq_fr]; iintro Hk
    iapply Hk $$ Hp_r Hp_t HD
  | true =>
    iintro ⟨#Hlp_r, Hp_r, Hp_t, #Hinb, HD, Hk⟩
    simp only [ite_true] at hblk ⊢
    have hne : (fr.next_stmt == SpecList.len (pre ++ [.Validate (.Deref (.Load (.Local ⟨mkName r⟩)) ty) false] ++ post)) = false := by
      rw [hn]; simp [SpecList.len]; omega
    have hstmt : SpecList.indexAtM (pre ++ [.Validate (.Deref (.Load (.Local ⟨mkName r⟩)) ty) false] ++ post) fr.next_stmt =
        .ret (.Validate (.Deref (.Load (.Local ⟨mkName r⟩)) ty) false) := by
      rw [hn, List.append_assoc]; simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl
    iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up _
      (.Validate (.Deref (.Load (.Local ⟨mkName r⟩)) ty) false) hblk hne hstmt)
    inext
    iapply (lstmt_validate_wp γt γf (threadWP pc.env TermPost) tid
      (F₁ := F) (F₂ := F))
    ihave Hpl := lplace_mem_deref_refMut_hi γt γf TermPost tid (F := F) fr callers up r id_r ba_r
      (Target.ptrSize T) (Target.ptrAlign T) pointee ty sz al p_tgt mv_tgt hcur hmeta hpt_lay hlay hwf_ref $$
      Hlp_r Hp_r Hp_t Hinb
    iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [HD Hk] Hpl
    iintro %p' %ty' ⟨⟨%hp', %hty'⟩, Hp_t', Hp_r'⟩; subst hp' hty'
    iexists mv_tgt, D
    isplitr; · ipureintro; exact ⟨hwf_ty, hwide, ⟨callers, fr, rfl⟩, hd⟩
    isplitl [Hp_t']; · iexact Hp_t'
    isplitl [HD]; · iexact HD
    iintro ⟨Hp_t'', HD'⟩
    iexists callers, fr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    rw [← hn]
    iapply Hk $$ Hp_r' Hp_t'' HD'

private theorem lcfg_mem_assign_unit_uninit
    (hwide : Target.WidePtrWf T)
    (γt : LLBCThreadId) (γf : GName) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) {F : CoPset}
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (x : Nat) (id : AllocId) (ba : Address)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local ⟨mkName x⟩) (.Tuple [] MiniRust.unitTy)))
    (hcur : ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } :
      Thread (BasicMem T)).curFrame = .ret fr)
    (hwf_u : MiniRust.unitTy.Wf T pc.env.prog) :
    ▷ (localPlace T fr x id ba MiniRust.unitTy Size.ZERO Align.ONE ∗
        live_place_pts_uninit T pc.env (stackPlace id ba) (.own 1) MiniRust.unitTy ∗
        (live_place_pts T pc.env (stackPlace id ba) (.own 1) (.Tuple []) MiniRust.unitTy -∗
          LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
            { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }],
              state := .Enabled, unwind_payloads := up })) ⊢@{IProp GF}
      LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hpre
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid exits callers fr up blk
    (.Assign (.Local ⟨mkName x⟩) (.Tuple [] MiniRust.unitTy)) hblk hne hstmt)
  inext
  icases Hpre with ⟨#Hlp, Hun, Hk⟩
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid
    (F₁ := F) (F₂ := F) (F₃ := F))
  ihave Hpl := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    fr x id ba MiniRust.unitTy Size.ZERO Align.ONE hcur $$ Hlp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hun Hk] Hpl
  iintro %p' %ty' ⟨%hp', %hty'⟩; subst hp' hty'
  have hvt : (emp : IProp GF) ⊢@{IProp GF}
      LValWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
        (threadWP pc.env TermPost) mrNoErr tid ⊤ F F
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        (.Tuple [] MiniRust.unitTy) (fun vr tyr => iprop(⌜vr = .Tuple [] ∧ tyr = MiniRust.unitTy⌝)) := by
    iintro _
    let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    have hnil_wp : (emp : IProp GF) ⊢@{IProp GF}
        LValListWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf
          (threadWP pc.env TermPost) mrNoErr tid ⊤ F F th0 []
          (fun vals => iprop(⌜vals = []⌝)) :=
      LValListWP_nil emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F) th0
    iapply (lval_tuple emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F₁ := F) (F₂ := F)
      th0 [] MiniRust.unitTy (fun vr tyr => iprop(⌜vr = .Tuple [] ∧ tyr = MiniRust.unitTy⌝)) iprop(emp))
    · iintro _
      ihave Hnil := hnil_wp $$ []
      · itrivial
      iapply (LValListWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [] Hnil
      iintro %vals %hvals; subst hvals; ipureintro; exact ⟨rfl, rfl⟩
    · itrivial
  ihave Hvt := hvt $$ []
  · itrivial
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$ [Hun Hk] Hvt
  iintro %vr %tyr ⟨%hvr, %htyr⟩; subst hvr htyr
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_u⟩
  isplitl [Hun]; · iexact Hun
  isplitr
  · unfold val_valid MiniRust.unitTy tuple_fields_valid; isplitr; · ipureintro; rfl
    dsimp only; itrivial
  iintro Hpts
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hpts

end LCfgWPMemAndSliceHelpers

/-! ## Section 4: `core::mem::replace<T>` & `core::mem::swap<T>` `lfn_wp` Proofs -/

section MemReplaceAndSwapWP

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem memReplace_epilogue_lcfg
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr p0 p1 : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (ret a0 a1 tmp : LocalName) (b0 : BbName)
    (xret xa0 xa1 xtmp : Nat) (retagRet : Bool)
    (tTy : Ty) (refMutTy : Ty) (elemSz : Size) (elemAl : Align)
    (id_ret id0 id1 id_tmp : AllocId) (ba_tmp : Address)
    (locs1 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (p_dest : MrPlace) (a_dest a_src : H_T.HiTy) (v_dest : LLBCVal) (mv_dest mv_src : MrValue)
    (Ψ : H_T.HiTy × H_T.HiTy → IProp GF)
    (htTy_eq : tTy = H_T.semInterp.resolvedTy.ty)
    (helemSz_eq : elemSz = sliceElemSz H_T hsized)
    (helay : tTy.layout? T = some (.Sized elemSz elemAl))
    (hlay_ref : refMutTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf_t : tTy.Wf T pc.env.prog)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (ha1_nm : a1 = ⟨mkName xa1⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hret : func.ret = ret) (hfret : func.locals.get ret = some tTy)
    (hfa0 : func.locals.get a0 = some refMutTy) (hfa1 : func.locals.get a1 = some tTy)
    (hftmp : func.locals.get tmp = some tTy)
    (hfn : callee_fr.func = func)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy)),
       .Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Local a1)),
       .Assign (.Local ret) (.Load (.Local tmp))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.StorageDead tmp], .Return, .Regular⟩)
    (hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) })
    (hprov_ret : ret_ptr.provenance = some (id_ret, ()))
    (hprov0 : p0.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hsort1 : LLBC.IrisExt.specMapSorted locs1)
    (hperm1 : List.Perm locs1.entries
      [(⟨mkName xtmp⟩, { addr := ba_tmp, provenance := some (id_tmp, ()) }),
       (⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]) :
    let fr5 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 6 }
    localPlace T fr5 xret id_ret ret_ptr.addr tTy elemSz elemAl -∗
    live_place_pts T pc.env (stackPlace id_ret ret_ptr.addr) (.own 1) mv_dest tTy -∗
    H_T.hiOwnVal γt a_dest mv_dest -∗
    stackSlotTok T id_tmp .Stack ba_tmp elemSz elemAl -∗
    live_place_pts T pc.env (stackPlace id_tmp ba_tmp) (.own 1) mv_dest tTy -∗
    live_place_pts T pc.env p_dest (.own 1) mv_src tTy -∗
    H_T.hiOwnVal γt a_src mv_src -∗
    wpWith (MSpecs γt) ⊤ TermPost (mem_replace_itree a_dest a_src) Ψ -∗
    stackSlotTok T id_ret .Stack ret_ptr.addr elemSz elemAl -∗
    stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_dest.ptr) refMutTy -∗
    stackSlotTok T id1 .Stack p1.addr elemSz elemAl -∗
    live_place_pts_uninit T pc.env { ptr := p1.widen none, aligned := true } (.own 1) tTy -∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) tTy -∗
    NaPool γt (↑unsyncN) -∗
    live_place_inbounds T p_dest elemSz -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (memReplaceLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_src v_dest mv_src Ψ).Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val
        H_T.semInterp.resolvedTy.ty -∗
      threadWP pc.env TermPost tid caller_th') -∗
    LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [fr5], state := .Enabled, unwind_payloads := up } := by
  intro fr5
  iintro #Hlp_ret Hpret Hmv_dest Htok_tmp Hp_tmp Hpts_dest_new Hmv_src Hwp_it
    Htok_ret Htok0 Hp0 Htok1 Hun1 HdstU Hpool_unsync #Hinb_dest Hcont
  -- Step 7: optional Validate (.Local ret) false
  let pre5_rep : List Statement :=
    [.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive tmp,
     .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy)),
     .Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Local a1)),
     .Assign (.Local ret) (.Load (.Local tmp))]
  iapply (lcfg_mem_opt_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr5 up retagRet
    pre5_rep [.StorageDead tmp] .Return .Regular xret tTy id_ret ret_ptr.addr elemSz elemAl mv_dest
    (H_T.hiOwnVal γt a_dest mv_dest)
    (by simpa [pre5_rep, List.append_assoc, hret_nm] using hbb0_fn) rfl
    (Thread.curFrame_append_singleton _ fr5 .Enabled up) hwf_t
    (htTy_eq ▸ H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_dest mv_dest))
  isplitr; · iexact Hlp_ret
  isplitl [Hpret]; · iexact Hpret
  isplitl [Hmv_dest]; · iexact Hmv_dest
  iintro Hpret Hmv_dest
  -- Step 8: StorageDead tmp
  let fr6 : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs1, next_block := b0, next_stmt := Int.ofNat 6 + (if retagRet then 1 else 0) }
  rw [show ({ fr5 with next_stmt := Int.ofNat pre5_rep.length + (if retagRet then 1 else 0) } :
      StackFrame (BasicMem T)) = fr6 from by simp [fr5, fr6, pre5_rep]]
  iapply (lcfg_mem_storageDead_live γt γf TermPost tid _ (callers ++ [caller_fr]) fr6 up _ xtmp tTy mv_dest
    id_tmp ba_tmp elemSz elemAl [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    hbb0_fn (by cases retagRet <;> rfl)
    (by cases retagRet <;> simp [fr6, htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM] <;> rfl)
    hsort1 hperm1 (by rw [hfn, ← htmp_nm]; exact hftmp) helay)
  inext; isplitl [Htok_tmp]; · iexact Htok_tmp
  isplitl [Hp_tmp]; · iexact Hp_tmp
  iintro %locs2 %⟨hsort2, hperm2⟩
  -- Step 9: hi_store_val_hiPlace_top + wpWith_mem_replace_itree + Return
  iapply LCfgWP_fupd
  imod (hi_store_val_hiPlace_top H_T γt p_dest a_src mv_src hsized) $$ [Hpts_dest_new Hmv_src] with
    ⟨%v_new, Hown_dest_new⟩
  · subst htTy_eq; iframe Hpts_dest_new Hmv_src
  irevert Hwp_it; rw [mem_replace_itree, wpWith_pure]; iintro Hwp_it
  imod Hwp_it with HΨ
  imodintro
  have hperm2' : List.Perm locs2.entries
      ((⟨mkName xret⟩, ret_ptr) :: [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]) := hperm2
  let fr7 : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs2, next_block := b0, next_stmt := Int.ofNat 6 + (if retagRet then 1 else 0) + 1 }
  rw [show (callers ++ [caller_fr]) ++ [{ fr6 with locals := locs2, next_stmt := fr6.next_stmt + 1 }] =
      callers ++ [caller_fr, fr7] by simp [fr6, fr7, List.append_assoc]]
  iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr7 callers up _ nb ub
    caller_ret_ptr ret_ptr tTy mv_dest id_ret elemSz elemAl [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    (H_T.hiOwnVal γt a_dest mv_dest) hbb0_fn (by cases retagRet <;> rfl) rfl hpop
    (by rw [hfn, hret]; exact hfret) hsort2 (by rw [hfn, hret, hret_nm]; exact hperm2')
    hprov_ret helay hwf_t
    (htTy_eq ▸ H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_dest mv_dest))
  isplitl [Hmv_dest]; · iexact Hmv_dest
  isplitl [Htok_ret]; · iexact Htok_ret
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Htok0 Hp0 Htok1 Hun1]
  · simp only [listSep]
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 (Target.ptrSize T) (Target.ptrAlign T)
        (.Ptr p_dest.ptr) refMutTy (by rw [hfn, ← ha0_nm]; exact hfa0) hlay_ref hprov0)
      iframe Htok0 Hp0
    isplitl [Htok1 Hun1]
    · iapply (live_local_slot_res_of_uninit pc.env _ ⟨mkName xa1⟩ p1 id1 elemSz elemAl tTy
        (by rw [hfn, ← ha1_nm]; exact hfa1) helay hprov1)
      iframe Htok1 Hun1
    itrivial
  isplitl [HdstU]; · subst htTy_eq; iexact HdstU
  iintro Hmv_dest' HpoolF Hcaller_pts
  irevert Hcaller_pts; rw [← htTy_eq]; iintro Hcaller_pts
  iapply Hcont $$ %mv_dest %_ [] [Hpool_unsync Hown_dest_new Hmv_dest' HΨ] HpoolF Hcaller_pts
  · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [memReplaceLFnSpec]
    rw [← helemSz_eq]
    iframe Hpool_unsync Hinb_dest Hmv_dest' HΨ
    iexists v_new; iexact Hown_dest_new

/-- Parametric `lfn_wp` specification proof for `core::mem::replace<T>(&mut dest, src) -> T`
    over ANY sized `H_T : HiTyRel T GF Eff pc` (including non-`Copy` heap-owning containers and
    borrow-bearing types), coupled to `mem_replace_itree a_dest a_src`. -/
theorem memReplace_lfn_wp
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (func : Function) (ret a0 a1 tmp : LocalName) (b0 : BbName)
    (xret xa0 xa1 xtmp : Nat) (retagRet : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (ha1_nm : a1 = ⟨mkName xa1⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hdist : tmp ≠ ret ∧ tmp ≠ a0 ∧ tmp ≠ a1)
    (hwf : func.Wf T pc.env.prog)
    (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some H_T.semInterp.resolvedTy.ty)
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some H_T.semInterp.resolvedTy.ty)
    (hftmp : func.locals.get tmp = some H_T.semInterp.resolvedTy.ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)),
       .Assign (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)),
       .Assign (.Local ret) (.Load (.Local tmp))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.StorageDead tmp], .Return, .Regular⟩)
    (p_dest : MrPlace) (a_dest a_src : H_T.HiTy) (v_dest : LLBCVal) (mv_src : MrValue)
    (Ψ : H_T.HiTy × H_T.HiTy → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (memReplaceLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_src v_dest mv_src Ψ) := by
  let tTy := H_T.semInterp.resolvedTy.ty
  let pointee := H_T.semInterp.resolvedTy.pointee
  let refMutTy := Ty.Ptr (.Ref .Mutable pointee)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  have helay : tTy.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq_lay := H_T.semInterp.tyWf.layout_eq
    change tTy.layout? T = some pointee.layout at heq_lay
    rw [helay] at heq_lay
    injection heq_lay with h; exact h.symm
  have hwf_t : tTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_ref : refMutTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hlay_ref : refMutTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp only [refMutTy, Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen2, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst
  rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [memReplaceLFnSpec]
  icases Hpre with ⟨%⟨hargs_eq, hmeta_d, hal_d⟩, Hpool_unsync, Hown_dest, #Hinb_dest, Hmv_src, Hwp_it⟩
  subst hargs_eq
  obtain ⟨p0, p1, hp_eq⟩ : ∃ p0 p1, arg_ptrs = [p0, p1] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, rest_p⟩⟩⟩
    · simp at hlen2
    · simp at hlen2
    · exact ⟨p0, p1, rfl⟩
    · simp at hlen2
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr tTy elemSz elemAl helay $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [a1] hargs p0 [p1]
      (.Ptr p_dest.ptr, refMutTy) [(mv_src, tTy)] $$ Hargs_fr with ⟨Harg0, Hrest_args⟩
  icases live_frame_args_pts_cons pc.env callee_fr [a1] a1 [] rfl p1 [] (mv_src, tTy) [] $$
      Hrest_args with ⟨Harg1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_dest.ptr) refMutTy refMutTy
      (Target.ptrSize T) (Target.ptrAlign T) (by rw [hfn]; exact hfa0) hlay_ref $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a1 p1 mv_src tTy tTy elemSz elemAl
      (by rw [hfn]; exact hfa1) helay $$ Harg1 with ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm0 : List.Perm callee_fr.locals.entries
      [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)] := by
    simpa [hret, hargs, hret_nm, ha0_nm, ha1_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩
    dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  icases H_T.hi_load_val_hiPlace γt p_dest a_dest v_dest hsized $$ Hown_dest with
    ⟨%mv_dest, Hpts_dest, _, Hmv_dest⟩
  have hbb0_fn : callee_fr.func.blocks.get b0 =
      some ⟨[.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)),
       .Assign (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty) (.Load (.Local a1)),
       .Assign (.Local ret) (.Load (.Local tmp))] ++
      (if retagRet then [.Validate (.Local ret) false] else []) ++
      [.StorageDead tmp], .Return, .Regular⟩ := by
    rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr elemSz elemAl $$ Htok_ret with
    ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok0 with
    ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr elemSz elemAl $$ Htok1 with
    ⟨Htok1, #Hinfo1⟩
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 2 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1 := localPlace_of_perm (fr := fr1)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr])
    fr0 up _ xa0 true refMutTy id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_dest.ptr)
    iprop(live_place_pts T pc.env p_dest (.own 1) mv_dest tTy ∗ live_place_inbounds T p_dest elemSz)
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
      (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_ref ?_)
  · iintro ⟨Hp', #Hinb'⟩
    iapply (live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) mrNoErr tid pc.env
      p_dest (.own 1) mv_dest tTy (.Ref .Mutable pointee) pointee elemSz elemAl rfl
      (by rw [hmeta_d, hpt_lay]; rfl) helay)
    iframe Hp' Hinb'
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hpts_dest]; · iframe Hpts_dest Hinb_dest
  iintro Hp0 ⟨Hpts_dest, _⟩
  -- Step 2: Validate a1 true
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _
    xa1 true tTy id1 p1.addr elemSz elemAl mv_src (H_T.hiOwnVal γt a_src mv_src)
    hbb0_fn rfl (by simp [ha1_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
      (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_src mv_src))
  inext; isplitr; · iexact Hlp1
  isplitl [Hp1]; · unfold stackPlace; rw [← hp1_eq]; iexact Hp1
  isplitl [Hmv_src]; · iexact Hmv_src
  iintro Hp1 Hmv_src
  -- Step 3: StorageLive tmp
  rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
  iapply (lcfg_mem_storageLive_fresh γt γf TermPost tid _ (callers ++ [caller_fr]) fr2 up _ xtmp tTy elemSz elemAl
    [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    hbb0_fn rfl (by simp [htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl) hsorted hperm0
    (by intro p hm; rw [← htmp_nm, ← hret_nm, ← ha0_nm, ← ha1_nm] at hm; simp [hdist.1, hdist.2.1, hdist.2.2] at hm)
    (by rw [hfn, ← htmp_nm]; exact hftmp) helay hwf_t)
  inext; iintro %id_tmp %ba_tmp %locs1 %⟨hsort1, hperm1, _, hlocs1⟩ Htok_tmp #Hinfo_tmp #Hlp_tmp Hun_tmp
  -- Step 4: tmp := Load (*a0)
  let fr3 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 3 }
  let th3 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr2 with locals := locs1, next_stmt := fr2.next_stmt + 1 } : StackFrame (BasicMem T)) = fr3 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr3 up _
    (.Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [htmp_nm]
  ihave Hpl_tmp := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th3 fr3 xtmp id_tmp ba_tmp tTy elemSz elemAl
    (Thread.curFrame_append_singleton _ fr3 .Enabled up) $$ Hlp_tmp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp0 Hpts_dest Hmv_dest Hp1 Hmv_src Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_tmp
  iintro %p_tmp_out %ty_tmp_out ⟨%hp_t, %hty_t⟩; subst p_tmp_out ty_tmp_out
  rw [ha0_nm]
  ihave #Hlp0_1 := localPlace_of_perm (fr := fr3)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv_deref := lval_mem_load_deref_local γt γf TermPost tid (F := F) fr3 (callers ++ [caller_fr]) up
    xa0 id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_dest mv_dest (H_T.hiOwnVal γt a_dest mv_dest)
    (Thread.curFrame_append_singleton _ fr3 .Enabled up) hmeta_d hpt_lay helay hwf_ref hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_dest mv_dest) $$
    Hlp0_1 Hp0 Hpts_dest Hinb_dest Hmv_dest
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp1 Hmv_src Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_deref
  iintro %mv_d %ty_d ⟨⟨%hmv_d, %hty_d⟩, Hp0, Hpts_dest, Hmv_dest⟩; subst mv_d ty_d
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hun_tmp]; · iexact Hun_tmp
  icases live_place_pts_extract_val_valid pc.env p_dest (.own 1) mv_dest tTy $$ Hpts_dest with
    ⟨Hpts_dest, #Hvv_dest⟩
  isplitr; · iexact Hvv_dest
  iintro Hp_tmp
  iexists (callers ++ [caller_fr]), fr3; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 5: (*a0) := Load a1
  let fr4 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 4 }
  let th4 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr3 with next_stmt := fr3.next_stmt + 1 } : StackFrame (BasicMem T)) = fr4 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up _
    (.Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Local a1))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_live_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [ha0_nm, ha1_nm]
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr4)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hpl_dest := lplace_mem_deref_refMut_hi γt γf TermPost tid (F := F) fr4 (callers ++ [caller_fr]) up
    xa0 id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_dest mv_dest (Thread.curFrame_append_singleton _ fr4 .Enabled up) hmeta_d hpt_lay helay hwf_ref $$ Hlp0_2 Hp0 Hpts_dest Hinb_dest
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hp1 Hmv_src Hp_tmp Hmv_dest Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_dest
  iintro %p_d_out %ty_d_out ⟨⟨%hp_d, %hty_d⟩, Hpts_dest, Hp0⟩; subst p_d_out ty_d_out
  ihave #Hlp1_1 := localPlace_of_perm (fr := fr4)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsort1 hperm1 (by simp) hp1_eq $$ Hinfo1
  ihave Hlv_src := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th4 fr4 xa1 id1 p1.addr tTy elemSz elemAl (.own 1) mv_src (H_T.hiOwnVal γt a_src mv_src)
    (Thread.curFrame_append_singleton _ fr4 .Enabled up) hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_src mv_src) $$ Hlp1_1 Hp1 Hmv_src
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hpts_dest Hp0 Hp_tmp Hmv_dest Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_src
  iintro %mv_s %ty_s ⟨⟨%hmv_s, %hty_s⟩, Hp1, Hmv_src⟩; subst mv_s ty_s
  iexists mv_dest
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hpts_dest]; · iexact Hpts_dest
  icases live_place_pts_extract_val_valid pc.env (stackPlace id1 p1.addr) (.own 1) mv_src tTy $$ Hp1 with
    ⟨Hp1, #Hvv_src⟩
  isplitr; · iexact Hvv_src
  iintro Hpts_dest_new
  ihave Hun1 := live_place_pts_to_uninit pc.env (stackPlace id1 p1.addr) (.own 1) mv_src tTy $$ Hp1
  iexists (callers ++ [caller_fr]), fr4; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 6: ret := Load tmp
  let fr5 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 5 }
  let th5 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr5], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr4 with next_stmt := fr4.next_stmt + 1 } : StackFrame (BasicMem T)) = fr5 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr5 up _
    (.Assign (.Local ret) (.Load (.Local tmp))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [hret_nm, htmp_nm]
  ihave #Hlp_ret := localPlace_of_perm (fr := fr5)
    (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
  ihave Hpl_ret := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th5 fr5 xret id_ret ret_ptr.addr tTy elemSz elemAl
    (Thread.curFrame_append_singleton _ fr5 .Enabled up) $$ Hlp_ret
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hp_tmp Hmv_dest Hpts_dest_new Hmv_src Hp0 Htok_ret Htok0 Htok1 Hun1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_ret
  iintro %p_r_out %ty_r_out ⟨%hp_r, %hty_r⟩; subst p_r_out ty_r_out
  ihave #Hlp_tmp5 := localPlace_of_perm (fr := fr5)
    (by rw [hfn, ← htmp_nm]; exact hftmp) hsort1 hperm1 (by simp) rfl $$ Hinfo_tmp
  ihave Hlv_tmp := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th5 fr5 xtmp id_tmp ba_tmp tTy elemSz elemAl (.own 1) mv_dest (H_T.hiOwnVal γt a_dest mv_dest)
    (Thread.curFrame_append_singleton _ fr5 .Enabled up) hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_dest mv_dest) $$ Hlp_tmp5 Hp_tmp Hmv_dest
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_ret Hpts_dest_new Hmv_src Hp0 Htok_ret Htok0 Htok1 Hun1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_tmp
  iintro %mv_d2 %ty_d2 ⟨⟨%hmv_d2, %hty_d2⟩, Hp_tmp, Hmv_dest⟩; subst mv_d2 ty_d2
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
  isplitr; · iexact Hvv_dest
  iintro Hpret
  iexists (callers ++ [caller_fr]), fr5; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Steps 7–9 via `memReplace_epilogue_lcfg`
  let fr6_ep : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 6 }
  rw [show ({ fr5 with next_stmt := fr5.next_stmt + 1 } : StackFrame (BasicMem T)) = fr6_ep from rfl]
  ihave #Hlp_ret6 := localPlace_of_perm (fr := fr6_ep)
    (by rw [hfn, ← hret_nm]; exact hfret) hsort1 hperm1 (by simp) hret_eq $$ Hinfo_ret
  iapply (memReplace_epilogue_lcfg hwide MSpecs TermPost H_T hsized γt γf F tid callers caller_fr callee_fr
    nb ub caller_ret_ptr ret_ptr p0 p1 up func ret a0 a1 tmp b0 xret xa0 xa1 xtmp retagRet
    tTy refMutTy elemSz elemAl id_ret id0 id1 id_tmp ba_tmp locs1
    p_dest a_dest a_src v_dest mv_dest mv_src Ψ rfl rfl helay hlay_ref hwf_t
    hret_nm ha0_nm ha1_nm htmp_nm hret hfret hfa0 hfa1 hftmp hfn hpop hbb0_fn
    hret_eq hprov_ret hprov0 hprov1 hsort1 hperm1) $$
    Hlp_ret6 Hpret Hmv_dest Htok_tmp Hp_tmp Hpts_dest_new Hmv_src Hwp_it
    Htok_ret Htok0 [Hp0] Htok1 [Hun1] HdstU Hpool_unsync Hinb_dest [Hcont]
  · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  · unfold stackPlace; rw [← hp1_eq]; iexact Hun1
  · dsimp only [memReplaceLFnSpec]; iexact Hcont

private theorem memSwap_epilogue_lcfg
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (γf : GName) (F : CoPset) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr p0 p1 : ThinPointer (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (func : Function) (ret a0 a1 tmp : LocalName) (b0 : BbName)
    (xret xa0 xa1 xtmp : Nat) (retag1 retag2 : Bool)
    (tTy : Ty) (pointee : PointeeInfo) (refMutTy : Ty) (elemSz : Size) (elemAl : Align)
    (id_ret id0 id1 id_tmp : AllocId) (ba_tmp : Address)
    (locs1 : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal) (mv_x mv_y : MrValue)
    (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF)
    (htTy_eq : tTy = H_T.semInterp.resolvedTy.ty)
    (href_eq : refMutTy = .Ptr (.Ref .Mutable pointee))
    (helemSz_eq : elemSz = sliceElemSz H_T hsized)
    (helay : tTy.layout? T = some (.Sized elemSz elemAl))
    (hpt_lay : pointee.layout = .Sized elemSz elemAl)
    (hlay_ref : refMutTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hlay_unit : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hwf_u : MiniRust.unitTy.Wf T pc.env.prog)
    (hwf_ref : refMutTy.Wf T pc.env.prog) (hwf_t : tTy.Wf T pc.env.prog)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (ha1_nm : a1 = ⟨mkName xa1⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hret : func.ret = ret) (hfret : func.locals.get ret = some MiniRust.unitTy)
    (hfa0 : func.locals.get a0 = some refMutTy) (hfa1 : func.locals.get a1 = some refMutTy)
    (hftmp : func.locals.get tmp = some tTy)
    (hfn : callee_fr.func = func)
    (hpop : callee_fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hbb0_fn : callee_fr.func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy)),
       .Assign (.Deref (.Load (.Local a0)) tTy)
         (.Load (.Deref (.Load (.Local a1)) tTy))] ++
      (if retag1 then [.Validate (.Deref (.Load (.Local a0)) tTy) false] else []) ++
      [.Assign (.Deref (.Load (.Local a1)) tTy) (.Load (.Local tmp))] ++
      (if retag2 then [.Validate (.Deref (.Load (.Local a1)) tTy) false] else []) ++
      [.StorageDead tmp, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (hmeta_y : p_y.ptr.metadata = none)
    (hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) })
    (hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) })
    (hprov_ret : ret_ptr.provenance = some (id_ret, ()))
    (hprov0 : p0.provenance = some (id0, ()))
    (hprov1 : p1.provenance = some (id1, ()))
    (hsort1 : LLBC.IrisExt.specMapSorted locs1)
    (hperm1 : List.Perm locs1.entries
      [(⟨mkName xtmp⟩, { addr := ba_tmp, provenance := some (id_tmp, ()) }),
       (⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]) :
    let pre5 : List Statement :=
      [.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy)),
       .Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Deref (.Load (.Local a1)) tTy))]
    let fr7 : StackFrame (BasicMem T) :=
      { callee_fr with locals := locs1, next_block := b0, next_stmt := ↑pre5.length + (if retag1 then 1 else 0) + 1 }
    localPlace T fr7 xa1 id1 p1.addr refMutTy (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts T pc.env (stackPlace id1 p1.addr) (.own 1) (.Ptr p_y.ptr) refMutTy -∗
    live_place_pts T pc.env p_y (.own 1) mv_x tTy -∗
    live_place_inbounds T p_y elemSz -∗
    H_T.hiOwnVal γt a_x mv_x -∗
    stackSlotTok T id_tmp .Stack ba_tmp elemSz elemAl -∗
    live_place_pts T pc.env (stackPlace id_tmp ba_tmp) (.own 1) mv_x tTy -∗
    live_place_pts T pc.env p_x (.own 1) mv_y tTy -∗
    H_T.hiOwnVal γt a_y mv_y -∗
    wpWith (MSpecs γt) ⊤ TermPost (mem_swap_itree a_x a_y) Ψ -∗
    stackSlotTok T id_ret .Stack ret_ptr.addr Size.ZERO Align.ONE -∗
    live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
    stackSlotTok T id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts T pc.env { ptr := p0.widen none, aligned := true } (.own 1) (.Ptr p_x.ptr) refMutTy -∗
    stackSlotTok T id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) -∗
    live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) MiniRust.unitTy -∗
    NaPool γt (↑unsyncN) -∗
    live_place_inbounds T p_x elemSz -∗
    (∀ ret_val caller_th',
      ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
        Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
      (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ).Post γt ret_val -∗
      NaPool γt F -∗
      live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val
        MiniRust.unitTy -∗
      threadWP pc.env TermPost tid caller_th') -∗
    LCfgWP (emptyHiInstCtx (T := T) (GF := GF) (pc := pc)) γt γf TermPost tid F (fun _ _ => iprop(False))
      { stack := (callers ++ [caller_fr]) ++ [fr7], state := .Enabled, unwind_payloads := up } := by
  intro pre5 fr7
  iintro #Hlp1_1 Hp1 Hpts_y_new #Hinb_y Hmv_x Htok_tmp Hp_tmp Hpts_x_new Hmv_y Hwp_it
    Htok_ret Hun_ret Htok0 Hp0 Htok1 HdstU Hpool_unsync #Hinb_x Hcont
  -- Step 8: optional Validate (*a1) false
  let pre6 : List Statement :=
    pre5 ++ (if retag1 then [.Validate (.Deref (.Load (.Local a0)) tTy) false] else []) ++
    [.Assign (.Deref (.Load (.Local a1)) tTy) (.Load (.Local tmp))]
  let post6 : List Statement := [.StorageDead tmp, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)]
  have hblk6 : fr7.func.blocks.get fr7.next_block =
      some ⟨pre6 ++ (if retag2 then [.Validate (.Deref (.Load (.Local ⟨mkName xa1⟩)) tTy) false] else []) ++ post6,
        .Return, .Regular⟩ := by
    simpa [fr7, pre6, post6, pre5, ha1_nm, List.append_assoc] using hbb0_fn
  have hn6 : fr7.next_stmt = Int.ofNat pre6.length := by
    cases retag1 <;> simp [fr7, pre6, pre5]
  iapply (lcfg_mem_opt_validate_deref_refMut_hi hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr7 up retag2
    pre6 post6 .Return .Regular xa1 id1 p1.addr pointee tTy elemSz elemAl p_y mv_x
    (H_T.hiOwnVal γt a_x mv_x) hblk6 hn6 (Thread.curFrame_append_singleton _ fr7 .Enabled up)
    hmeta_y hpt_lay helay (href_eq ▸ hwf_ref) hwf_t
    (htTy_eq ▸ H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_x mv_x))
  isplitr; · rw [← href_eq]; iexact Hlp1_1
  isplitl [Hp1]; · rw [← href_eq]; iexact Hp1
  isplitl [Hpts_y_new]; · iexact Hpts_y_new
  isplitr; · iexact Hinb_y
  isplitl [Hmv_x]; · iexact Hmv_x
  iintro Hp1 Hpts_y_new Hmv_x
  -- Step 9: StorageDead tmp
  let fr7' : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs1, next_block := b0, next_stmt := ↑pre6.length + (if retag2 then 1 else 0) }
  rw [show ({ fr7 with next_stmt := Int.ofNat pre6.length + (if retag2 then 1 else 0) } : StackFrame (BasicMem T)) = fr7' from rfl]
  iapply (lcfg_mem_storageDead_live γt γf TermPost tid _ (callers ++ [caller_fr]) fr7' up _ xtmp tTy mv_x
    id_tmp ba_tmp elemSz elemAl [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    hbb0_fn (by cases retag1 <;> cases retag2 <;> rfl)
    (by cases retag1 <;> cases retag2 <;> simp [fr7', pre6, pre5, htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM] <;> rfl)
    hsort1 hperm1 (by rw [hfn, ← htmp_nm]; exact hftmp) helay)
  inext; isplitl [Htok_tmp]; · iexact Htok_tmp
  isplitl [Hp_tmp]; · iexact Hp_tmp
  iintro %locs2 %⟨hsort2, hperm2⟩
  -- Step 10: ret := Tuple [] MiniRust.unitTy
  let fr8 : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs2, next_block := b0, next_stmt := ↑pre6.length + (if retag2 = true then 1 else 0) + 1 }
  rw [show ({ fr7' with locals := locs2, next_stmt := fr7'.next_stmt + 1 } : StackFrame (BasicMem T)) = fr8 from rfl]
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Htok_ret with
    ⟨Htok_ret, #Hinfo_ret⟩
  ihave #Hlp_ret := localPlace_of_perm (fr := fr8)
    (by rw [hfn, ← hret_nm]; exact hfret) hsort2 hperm2 (by simp) hret_eq $$ Hinfo_ret
  iapply (lcfg_mem_assign_unit_uninit hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr8 up _
    xret id_ret ret_ptr.addr hbb0_fn (by cases retag1 <;> cases retag2 <;> rfl)
    (by cases retag1 <;> cases retag2 <;> simp [fr8, pre6, pre5, hret_nm, SpecList.indexAtM, assertM, Option.unwrapM] <;> rfl)
    (Thread.curFrame_append_singleton _ fr8 .Enabled up) hwf_u)
  inext; isplitr; · iexact Hlp_ret
  isplitl [Hun_ret]; · unfold stackPlace; rw [← hret_eq]; iexact Hun_ret
  iintro Hpret
  -- Step 11: hi_store_val_hiPlace_top on both p_x and p_y + wp_mem_swap_itree + Return
  iapply LCfgWP_fupd
  imod (hi_store_val_hiPlace_top H_T γt p_x a_y mv_y hsized) $$ [Hpts_x_new Hmv_y] with ⟨%v_x', Hown_x'⟩
  · subst htTy_eq; iframe Hpts_x_new Hmv_y
  imod (hi_store_val_hiPlace_top H_T γt p_y a_x mv_x hsized) $$ [Hpts_y_new Hmv_x] with ⟨%v_y', Hown_y'⟩
  · subst htTy_eq; iframe Hpts_y_new Hmv_x
  irevert Hwp_it; rw [mem_swap_itree, wpWith_pure]; iintro Hwp_it
  imod Hwp_it with HΨ
  imodintro
  have hperm2' : List.Perm locs2.entries
      ((⟨mkName xret⟩, ret_ptr) :: [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]) := hperm2
  have hd_u : (emp : IProp GF) ⊢ WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Tuple []) MiniRust.unitTy).run) @>
      langH T (threadWP pc.env TermPost) mrNoErr; ⊤ {{ fun () => emp }} := by
    iintro _
    iapply (iwp_checkValueDerefLang_of_noSafePtrs (threadWP pc.env TermPost) mrNoErr tid (Ms := ⊤)
      pc.env (.Tuple []) MiniRust.unitTy (by simp [MiniRust.unitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]))
    unfold val_valid MiniRust.unitTy tuple_fields_valid; isplitr; · ipureintro; rfl
    dsimp only; itrivial
  let fr9 : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs2, next_block := b0, next_stmt := ↑pre6.length + (if retag2 = true then 1 else 0) + 1 + 1 }
  rw [show (callers ++ [caller_fr]) ++ [{ fr8 with next_stmt := fr8.next_stmt + 1 }] =
      callers ++ [caller_fr, fr9] by simp [fr8, fr9, List.append_assoc]]
  iapply (lcfg_mem_return_live_perm hwide γt γf TermPost tid _ caller_fr fr9 callers up _ nb ub
    caller_ret_ptr ret_ptr MiniRust.unitTy (.Tuple []) id_ret Size.ZERO Align.ONE
    [(⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)] emp hbb0_fn
    (by cases retag1 <;> cases retag2 <;> rfl) rfl hpop
    (by rw [hfn, hret]; exact hfret) hsort2 (by rw [hfn, hret, hret_nm]; exact hperm2')
    hprov_ret hlay_unit hwf_u hd_u)
  isplitr; · itrivial
  isplitl [Htok_ret]; · iexact Htok_ret
  isplitl [Hpret]; · unfold stackPlace; rw [← hret_eq]; iexact Hpret
  isplitl [Htok0 Hp0 Htok1 Hp1]
  · simp only [listSep]
    isplitl [Htok0 Hp0]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa0⟩ p0 id0 (Target.ptrSize T) (Target.ptrAlign T)
        (.Ptr p_x.ptr) refMutTy (by rw [hfn, ← ha0_nm]; exact hfa0) hlay_ref hprov0)
      iframe Htok0 Hp0
    isplitl [Htok1 Hp1]
    · iapply (live_local_slot_res_of_pts pc.env _ ⟨mkName xa1⟩ p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
        (.Ptr p_y.ptr) refMutTy (by rw [hfn, ← ha1_nm]; exact hfa1) hlay_ref hprov1)
      iframe Htok1
      unfold stackPlace; rw [← hp1_eq, ← href_eq]; iexact Hp1
    itrivial
  isplitl [HdstU]; · iexact HdstU
  iintro _ HpoolF Hcaller_pts
  iapply Hcont $$ %(.Tuple []) %_ [] [Hpool_unsync Hown_x' Hown_y' HΨ] HpoolF Hcaller_pts
  · ipureintro; exact thread_jumpToBlock_append_singleton callers caller_fr .Enabled up nb
  · dsimp only [memSwapLFnSpec]
    rw [← helemSz_eq]
    isplitr; · ipureintro; rfl
    iframe Hpool_unsync Hinb_x Hinb_y HΨ
    iexists v_x', v_y'; iframe Hown_x' Hown_y'

/-- Parametric `lfn_wp` specification proof for `core::mem::swap<T>(&mut x, &mut y)`
    over ANY sized `H_T : HiTyRel T GF Eff pc` (ready for both Mode-1 `ExternFunCharon` and Mode-2
    borrow-generalized `&'a mut U` / `&'a U`), coupled to `mem_swap_itree a_x a_y`. -/
theorem memSwap_lfn_wp
    (hwide : Target.WidePtrWf T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (func : Function) (ret a0 a1 tmp : LocalName) (b0 : BbName)
    (xret xa0 xa1 xtmp : Nat) (retag1 retag2 : Bool)
    (hret_nm : ret = ⟨mkName xret⟩) (ha0_nm : a0 = ⟨mkName xa0⟩)
    (ha1_nm : a1 = ⟨mkName xa1⟩) (htmp_nm : tmp = ⟨mkName xtmp⟩)
    (hdist : tmp ≠ ret ∧ tmp ≠ a0 ∧ tmp ≠ a1)
    (hwf : func.Wf T pc.env.prog)
    (hargs : func.args = [a0, a1]) (hret : func.ret = ret) (hstart : func.start = b0)
    (hfret : func.locals.get ret = some MiniRust.unitTy)
    (hfa0 : func.locals.get a0 = some (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)))
    (hfa1 : func.locals.get a1 = some (.Ptr (.Ref .Mutable H_T.semInterp.resolvedTy.pointee)))
    (hftmp : func.locals.get tmp = some H_T.semInterp.resolvedTy.ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)),
       .Assign (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)
         (.Load (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty))] ++
      (if retag1 then [.Validate (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty) false] else []) ++
      [.Assign (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty) (.Load (.Local tmp))] ++
      (if retag2 then [.Validate (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty) false] else []) ++
      [.StorageDead tmp, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩)
    (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy) (v_x v_y : LLBCVal)
    (Ψ : Unit × H_T.HiTy × H_T.HiTy → IProp GF) :
    ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (memSwapLFnSpec MSpecs TermPost H_T hsized p_x p_y a_x a_y v_x v_y Ψ) := by
  let tTy := H_T.semInterp.resolvedTy.ty
  let pointee := H_T.semInterp.resolvedTy.pointee
  let refMutTy := Ty.Ptr (.Ref .Mutable pointee)
  let elemSz := sliceElemSz H_T hsized
  let elemAl := sliceElemAl H_T hsized
  have helay : tTy.layout? T = some (.Sized elemSz elemAl) := sliceElem_layout H_T hsized
  have hpt_lay : pointee.layout = .Sized elemSz elemAl := by
    have heq_lay := H_T.semInterp.tyWf.layout_eq
    change tTy.layout? T = some pointee.layout at heq_lay
    rw [helay] at heq_lay
    injection heq_lay with h; exact h.symm
  have hwf_u : MiniRust.unitTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfret).1
  have hwf_ref : refMutTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hfa0).1
  have hwf_t : tTy.Wf T pc.env.prog := (Function.wf_locals_get hwf hftmp).1
  have hlay_ref : refMutTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    simp only [refMutTy, Ty.layout?, PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind]; rfl
  have hlay_unit : MiniRust.unitTy.layout? T = some (.Sized Size.ZERO Align.ONE) := rfl
  iapply lfn_wp_of_LCfgWP emptyHiInstCtx TermPost func
  intro γt γf F tid callers caller_fr callee_fr nb ub caller_ret_ptr ret_ptr arg_ptrs args
    callee_ret_ty st up
  iintro %⟨hst, hret_ty, hfn, hpop, hnb, hns, hex, hperm, _, hlen2, hsorted⟩
    Hpre Hret_fr Hargs_fr HdstU Hcont
  subst hst; rw [hret, hfret] at hret_ty; cases hret_ty
  dsimp only [memSwapLFnSpec]
  icases Hpre with ⟨%⟨hargs_eq, hmeta_x, hal_x, hmeta_y, hal_y⟩,
    Hpool_unsync, Hown_x, #Hinb_x, Hown_y, #Hinb_y, Hwp_it⟩
  subst hargs_eq
  obtain ⟨p0, p1, hp_eq⟩ : ∃ p0 p1, arg_ptrs = [p0, p1] := by
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, rest_p⟩⟩⟩
    · simp at hlen2
    · simp at hlen2
    · exact ⟨p0, p1, rfl⟩
    · simp at hlen2
  subst hp_eq
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr MiniRust.unitTy Size.ZERO Align.ONE hlay_unit $$
      Hret_fr with ⟨%id_ret, %⟨_, hprov_ret, _, _⟩, Htok_ret, Hun_ret⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args a0 [a1] hargs p0 [p1]
      (.Ptr p_x.ptr, refMutTy) [(.Ptr p_y.ptr, refMutTy)] $$ Hargs_fr with ⟨Harg0, Hrest_args⟩
  icases live_frame_args_pts_cons pc.env callee_fr [a1] a1 [] rfl p1 [] (.Ptr p_y.ptr, refMutTy) [] $$
      Hrest_args with ⟨Harg1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a0 p0 (.Ptr p_x.ptr) refMutTy refMutTy
      (Target.ptrSize T) (Target.ptrAlign T) (by rw [hfn]; exact hfa0) hlay_ref $$ Harg0 with
    ⟨%id0, %⟨_, _, hprov0, _, _, _⟩, Htok0, Hp0⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr a1 p1 (.Ptr p_y.ptr) refMutTy refMutTy
      (Target.ptrSize T) (Target.ptrAlign T) (by rw [hfn]; exact hfa1) hlay_ref $$ Harg1 with
    ⟨%id1, %⟨_, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm0 : List.Perm callee_fr.locals.entries
      [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)] := by
    simpa [hret, hargs, hret_nm, ha0_nm, ha1_nm] using hperm
  have hnb' : callee_fr.next_block = b0 := hnb.trans hstart
  have hfr_eq : callee_fr = { callee_fr with next_block := b0, next_stmt := 0 } := by
    rcases callee_fr with ⟨f, l, s, nb0, ns0, ex⟩
    dsimp only at hnb' hns; subst hnb' hns; rfl
  rw [hfr_eq]
  icases H_T.hi_load_val_hiPlace γt p_x a_x v_x hsized $$ Hown_x with ⟨%mv_x, Hpts_x, _, Hmv_x⟩
  icases H_T.hi_load_val_hiPlace γt p_y a_y v_y hsized $$ Hown_y with ⟨%mv_y, Hpts_y, _, Hmv_y⟩
  have hbb0_fn : callee_fr.func.blocks.get b0 =
      some ⟨[.Validate (.Local a0) true,
       .Validate (.Local a1) true,
       .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)),
       .Assign (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty)
         (.Load (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty))] ++
      (if retag1 then [.Validate (.Deref (.Load (.Local a0)) H_T.semInterp.resolvedTy.ty) false] else []) ++
      [.Assign (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty) (.Load (.Local tmp))] ++
      (if retag2 then [.Validate (.Deref (.Load (.Local a1)) H_T.semInterp.resolvedTy.ty) false] else []) ++
      [.StorageDead tmp, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)], .Return, .Regular⟩ := by
    rw [hfn]; exact hbb0
  have hret_eq : ret_ptr = { addr := ret_ptr.addr, provenance := some (id_ret, ()) } := by
    cases ret_ptr; exact congrArg (ThinPointer.mk _) hprov_ret
  have hp0_eq : p0 = { addr := p0.addr, provenance := some (id0, ()) } := by
    cases p0; exact congrArg (ThinPointer.mk _) hprov0
  have hp1_eq : p1 = { addr := p1.addr, provenance := some (id1, ()) } := by
    cases p1; exact congrArg (ThinPointer.mk _) hprov1
  icases stackSlotTok_extract_info id_ret .Stack ret_ptr.addr Size.ZERO Align.ONE $$ Htok_ret with
    ⟨Htok_ret, #Hinfo_ret⟩
  icases stackSlotTok_extract_info id0 .Stack p0.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok0 with
    ⟨Htok0, #Hinfo0⟩
  icases stackSlotTok_extract_info id1 .Stack p1.addr (Target.ptrSize T) (Target.ptrAlign T) $$ Htok1 with
    ⟨Htok1, #Hinfo1⟩
  let fr0 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 0 }
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 1 }
  let fr2 : StackFrame (BasicMem T) := { callee_fr with next_block := b0, next_stmt := 2 }
  ihave #Hlp0 := localPlace_of_perm (fr := fr0)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsorted hperm0 (by simp) hp0_eq $$ Hinfo0
  ihave #Hlp1 := localPlace_of_perm (fr := fr1)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsorted hperm0 (by simp) hp1_eq $$ Hinfo1
  rw [show callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] by simp [List.append_assoc]]
  -- Step 1: Validate a0 true
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr0 up _
    xa0 true refMutTy id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_x.ptr)
    iprop(live_place_pts T pc.env p_x (.own 1) mv_x tTy ∗ live_place_inbounds T p_x elemSz)
    hbb0_fn rfl (by simp [ha0_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
      (Thread.curFrame_append_singleton _ fr0 .Enabled up) hwf_ref ?_)
  · iintro ⟨Hp', #Hinb'⟩
    iapply (live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) mrNoErr tid pc.env
      p_x (.own 1) mv_x tTy (.Ref .Mutable pointee) pointee elemSz elemAl rfl
      (by rw [hmeta_x, hpt_lay]; rfl) helay)
    iframe Hp' Hinb'
  inext; isplitr; · iexact Hlp0
  isplitl [Hp0]; · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  isplitl [Hpts_x]; · iframe Hpts_x Hinb_x
  iintro Hp0 ⟨Hpts_x, _⟩
  -- Step 2: Validate a1 true
  rw [show ({ fr0 with next_stmt := fr0.next_stmt + 1 } : StackFrame (BasicMem T)) = fr1 from rfl]
  iapply (lcfg_mem_validate_local_ptr hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr1 up _
    xa1 true refMutTy id1 p1.addr (Target.ptrSize T) (Target.ptrAlign T) (.Ptr p_y.ptr)
    iprop(live_place_pts T pc.env p_y (.own 1) mv_y tTy ∗ live_place_inbounds T p_y elemSz)
    hbb0_fn rfl (by simp [ha1_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl)
      (Thread.curFrame_append_singleton _ fr1 .Enabled up) hwf_ref ?_)
  · iintro ⟨Hp', #Hinb'⟩
    iapply (live_checkValueDeref_ptr_sized (threadWP pc.env TermPost) mrNoErr tid pc.env
      p_y (.own 1) mv_y tTy (.Ref .Mutable pointee) pointee elemSz elemAl rfl
      (by rw [hmeta_y, hpt_lay]; rfl) helay)
    iframe Hp' Hinb'
  inext; isplitr; · iexact Hlp1
  isplitl [Hp1]; · unfold stackPlace; rw [← hp1_eq]; iexact Hp1
  isplitl [Hpts_y]; · iframe Hpts_y Hinb_y
  iintro Hp1 ⟨Hpts_y, _⟩
  -- Step 3: StorageLive tmp
  rw [show ({ fr1 with next_stmt := fr1.next_stmt + 1 } : StackFrame (BasicMem T)) = fr2 from rfl]
  iapply (lcfg_mem_storageLive_fresh γt γf TermPost tid _ (callers ++ [caller_fr]) fr2 up _ xtmp tTy elemSz elemAl
    [(⟨mkName xret⟩, ret_ptr), (⟨mkName xa0⟩, p0), (⟨mkName xa1⟩, p1)]
    hbb0_fn rfl (by simp [htmp_nm, SpecList.indexAtM, assertM, Option.unwrapM]; rfl) hsorted hperm0
    (by intro p hm; rw [← htmp_nm, ← hret_nm, ← ha0_nm, ← ha1_nm] at hm; simp [hdist.1, hdist.2.1, hdist.2.2] at hm)
    (by rw [hfn, ← htmp_nm]; exact hftmp) helay hwf_t)
  inext; iintro %id_tmp %ba_tmp %locs1 %⟨hsort1, hperm1, _, hlocs1⟩ Htok_tmp #Hinfo_tmp #Hlp_tmp Hun_tmp
  -- Step 4: tmp := Load (*a0)
  let fr3 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 3 }
  let th3 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr2 with locals := locs1, next_stmt := fr2.next_stmt + 1 } : StackFrame (BasicMem T)) = fr3 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr3 up _
    (.Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_uninit_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [htmp_nm]
  ihave Hpl_tmp := lplace_local emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (E := ⊤) (F := F)
    th3 fr3 xtmp id_tmp ba_tmp tTy elemSz elemAl
    (Thread.curFrame_append_singleton _ fr3 .Enabled up) $$ Hlp_tmp
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp0 Hpts_x Hmv_x Hp1 Hpts_y Hmv_y Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_tmp
  iintro %p_tmp_out %ty_tmp_out ⟨%hp_t, %hty_t⟩; subst p_tmp_out ty_tmp_out
  rw [ha0_nm]
  ihave #Hlp0_1 := localPlace_of_perm (fr := fr3)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hlv_dx := lval_mem_load_deref_local γt γf TermPost tid (F := F) fr3 (callers ++ [caller_fr]) up
    xa0 id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_x mv_x (H_T.hiOwnVal γt a_x mv_x) (Thread.curFrame_append_singleton _ fr3 .Enabled up)
    hmeta_x hpt_lay helay hwf_ref hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_x mv_x) $$
    Hlp0_1 Hp0 Hpts_x Hinb_x Hmv_x
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hun_tmp Hp1 Hpts_y Hmv_y Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_dx
  iintro %mv_x' %ty_x' ⟨⟨%hmv_x, %hty_x⟩, Hp0, Hpts_x, Hmv_x⟩; subst mv_x' ty_x'
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hun_tmp]; · iexact Hun_tmp
  icases live_place_pts_extract_val_valid pc.env p_x (.own 1) mv_x tTy $$ Hpts_x with ⟨Hpts_x, #Hvv_x⟩
  isplitr; · iexact Hvv_x
  iintro Hp_tmp
  iexists (callers ++ [caller_fr]), fr3; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 5: (*a0) := Load (*a1)
  let fr4 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 4 }
  rw [show ({ fr3 with next_stmt := fr3.next_stmt + 1 } : StackFrame (BasicMem T)) = fr4 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr4 up _
    (.Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Deref (.Load (.Local a1)) tTy))) hbb0_fn rfl
    (by simp [SpecList.indexAtM, assertM, Option.unwrapM]; rfl))
  inext
  iapply (lstmt_assign_live_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [ha0_nm, ha1_nm]
  ihave #Hlp0_2 := localPlace_of_perm (fr := fr4)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  ihave Hpl_x := lplace_mem_deref_refMut_hi γt γf TermPost tid (F := F) fr4 (callers ++ [caller_fr]) up
    xa0 id0 p0.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_x mv_x (Thread.curFrame_append_singleton _ fr4 .Enabled up) hmeta_x hpt_lay helay hwf_ref $$ Hlp0_2 Hp0 Hpts_x Hinb_x
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hp1 Hpts_y Hmv_y Hp_tmp Hmv_x Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_x
  iintro %p_x_out %ty_x_out ⟨⟨%hp_x, %hty_x⟩, Hpts_x, Hp0⟩; subst p_x_out ty_x_out
  ihave #Hlp1_1 := localPlace_of_perm (fr := fr4)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsort1 hperm1 (by simp) hp1_eq $$ Hinfo1
  ihave Hlv_dy := lval_mem_load_deref_local γt γf TermPost tid (F := F) fr4 (callers ++ [caller_fr]) up
    xa1 id1 p1.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_y mv_y (H_T.hiOwnVal γt a_y mv_y) (Thread.curFrame_append_singleton _ fr4 .Enabled up)
    hmeta_y hpt_lay helay hwf_ref hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_y mv_y) $$
    Hlp1_1 Hp1 Hpts_y Hinb_y Hmv_y
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hpts_x Hp0 Hp_tmp Hmv_x Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_dy
  iintro %mv_y' %ty_y' ⟨⟨%hmv_y, %hty_y⟩, Hp1, Hpts_y, Hmv_y⟩; subst mv_y' ty_y'
  iexists mv_x
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hpts_x]; · iexact Hpts_x
  icases live_place_pts_extract_val_valid pc.env p_y (.own 1) mv_y tTy $$ Hpts_y with ⟨Hpts_y, #Hvv_y⟩
  isplitr; · iexact Hvv_y
  iintro Hpts_x_new
  iexists (callers ++ [caller_fr]), fr4; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Step 6: optional Validate (*a0) false
  let pre5 : List Statement :=
    [.Validate (.Local a0) true, .Validate (.Local a1) true, .StorageLive tmp,
     .Assign (.Local tmp) (.Load (.Deref (.Load (.Local a0)) tTy)),
     .Assign (.Deref (.Load (.Local a0)) tTy) (.Load (.Deref (.Load (.Local a1)) tTy))]
  let post5 : List Statement :=
    [.Assign (.Deref (.Load (.Local a1)) tTy) (.Load (.Local tmp))] ++
    (if retag2 then [.Validate (.Deref (.Load (.Local a1)) tTy) false] else []) ++
    [.StorageDead tmp, .Assign (.Local ret) (.Tuple [] MiniRust.unitTy)]
  let fr5 : StackFrame (BasicMem T) := { callee_fr with locals := locs1, next_block := b0, next_stmt := 5 }
  rw [show ({ fr4 with next_stmt := fr4.next_stmt + 1 } : StackFrame (BasicMem T)) = fr5 from rfl]
  have hblk5 : fr5.func.blocks.get fr5.next_block =
      some ⟨pre5 ++ (if retag1 then [.Validate (.Deref (.Load (.Local ⟨mkName xa0⟩)) tTy) false] else []) ++ post5,
        .Return, .Regular⟩ := by
    rw [hfn]; simpa [fr5, pre5, post5, ha0_nm, List.append_assoc] using hbb0
  iapply (lcfg_mem_opt_validate_deref_refMut_hi hwide γt γf TermPost tid _ (callers ++ [caller_fr]) fr5 up retag1
    pre5 post5 .Return .Regular xa0 id0 p0.addr pointee tTy elemSz elemAl p_x mv_y
    (H_T.hiOwnVal γt a_y mv_y) hblk5 rfl (Thread.curFrame_append_singleton _ fr5 .Enabled up)
    hmeta_x hpt_lay helay hwf_ref hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_y mv_y))
  ihave #Hlp0_5 := localPlace_of_perm (fr := fr5)
    (by rw [hfn, ← ha0_nm]; exact hfa0) hsort1 hperm1 (by simp) hp0_eq $$ Hinfo0
  isplitr; · iexact Hlp0_5
  isplitl [Hp0]; · iexact Hp0
  isplitl [Hpts_x_new]; · iexact Hpts_x_new
  isplitr; · iexact Hinb_x
  isplitl [Hmv_y]; · iexact Hmv_y
  iintro Hp0 Hpts_x_new Hmv_y
  -- Step 7: (*a1) := Load tmp
  let fr6 : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs1, next_block := b0, next_stmt := Int.ofNat pre5.length + (if retag1 then 1 else 0) }
  let th6 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr6], state := .Enabled, unwind_payloads := up }
  rw [show ({ fr5 with next_stmt := Int.ofNat pre5.length + (if retag1 then 1 else 0) } : StackFrame (BasicMem T)) = fr6 from rfl]
  iapply (LCfgWP_stmt emptyHiInstCtx γt γf TermPost tid _ (callers ++ [caller_fr]) fr6 up _
    (.Assign (.Deref (.Load (.Local a1)) tTy) (.Load (.Local tmp))) hbb0_fn
    (by cases retag1 <;> rfl)
    (by cases retag1 <;> simp [fr6, pre5, ha1_nm, SpecList.indexAtM, assertM, Option.unwrapM] <;> rfl))
  inext
  iapply (lstmt_assign_live_wp γt γf (threadWP pc.env TermPost) tid (F₁ := F) (F₂ := F) (F₃ := F))
  rw [ha1_nm, htmp_nm]
  ihave #Hlp1_6 := localPlace_of_perm (fr := fr6)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsort1 hperm1 (by simp) hp1_eq $$ Hinfo1
  ihave Hpl_y := lplace_mem_deref_refMut_hi γt γf TermPost tid (F := F) fr6 (callers ++ [caller_fr]) up
    xa1 id1 p1.addr (Target.ptrSize T) (Target.ptrAlign T) pointee tTy elemSz elemAl
    p_y mv_y (Thread.curFrame_append_singleton _ fr6 .Enabled up) hmeta_y hpt_lay helay hwf_ref $$ Hlp1_6 Hp1 Hpts_y Hinb_y
  iapply (LPlaceWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hp_tmp Hmv_x Hpts_x_new Hmv_y Hp0 Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hpl_y
  iintro %p_y_out %ty_y_out ⟨⟨%hp_y, %hty_y⟩, Hpts_y, Hp1⟩; subst p_y_out ty_y_out
  ihave #Hlp_tmp6 := localPlace_of_perm (fr := fr6)
    (by rw [hfn, ← htmp_nm]; exact hftmp) hsort1 hperm1 (by simp) rfl $$ Hinfo_tmp
  ihave Hlv_tmp := lval_load_local_live emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid (F := F)
    th6 fr6 xtmp id_tmp ba_tmp tTy elemSz elemAl (.own 1) mv_x (H_T.hiOwnVal γt a_x mv_x)
    (Thread.curFrame_append_singleton _ fr6 .Enabled up) hwf_t
    (H_T.hiOwnVal_check_deref (threadWP pc.env TermPost) ⊤ tid γt a_x mv_x) $$ Hlp_tmp6 Hp_tmp Hmv_x
  iapply (LValWP_wand emptyHiInstCtx γt γf (threadWP pc.env TermPost) mrNoErr tid) $$
    [Hpts_y Hp1 Hpts_x_new Hmv_y Hp0 Htok_ret Hun_ret Htok0 Htok1 Htok_tmp HdstU Hpool_unsync Hwp_it Hcont] Hlv_tmp
  iintro %mv_x2 %ty_x2 ⟨⟨%hmv_x2, %hty_x2⟩, Hp_tmp, Hmv_x⟩; subst mv_x2 ty_x2
  iexists mv_y
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_t⟩
  isplitl [Hpts_y]; · iexact Hpts_y
  isplitr; · iexact Hvv_x
  iintro Hpts_y_new
  iexists (callers ++ [caller_fr]), fr6; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  -- Steps 8–11 via `memSwap_epilogue_lcfg`
  let fr7_ep : StackFrame (BasicMem T) :=
    { callee_fr with locals := locs1, next_block := b0, next_stmt := ↑pre5.length + (if retag1 then 1 else 0) + 1 }
  rw [show ({ fr6 with next_stmt := fr6.next_stmt + 1 } : StackFrame (BasicMem T)) = fr7_ep from rfl]
  ihave #Hlp1_7 := localPlace_of_perm (fr := fr7_ep)
    (by rw [hfn, ← ha1_nm]; exact hfa1) hsort1 hperm1 (by simp) hp1_eq $$ Hinfo1
  iapply (memSwap_epilogue_lcfg hwide MSpecs TermPost H_T hsized γt γf F tid callers caller_fr callee_fr
    nb ub caller_ret_ptr ret_ptr p0 p1 up func ret a0 a1 tmp b0 xret xa0 xa1 xtmp retag1 retag2
    tTy pointee refMutTy elemSz elemAl id_ret id0 id1 id_tmp ba_tmp locs1
    p_x p_y a_x a_y v_x v_y mv_x mv_y Ψ rfl rfl rfl helay hpt_lay hlay_ref hlay_unit hwf_u hwf_ref hwf_t
    hret_nm ha0_nm ha1_nm htmp_nm hret hfret hfa0 hfa1 hftmp hfn hpop hbb0_fn hmeta_y
    hret_eq hp1_eq hprov_ret hprov0 hprov1 hsort1 hperm1) $$
    Hlp1_7 Hp1 Hpts_y_new Hinb_y Hmv_x Htok_tmp Hp_tmp Hpts_x_new Hmv_y Hwp_it
    Htok_ret Hun_ret Htok0 [Hp0] Htok1 HdstU Hpool_unsync Hinb_x [Hcont]
  · unfold stackPlace; rw [← hp0_eq]; iexact Hp0
  · dsimp only [memSwapLFnSpec]; iexact Hcont

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Borrow-generalized `mutRefHandle` composition for `core::mem::swap<T>` (ready for Mode-2
    `WellFormedDag` `&'a mut U` / `&'a U` callers via `RegionAbs.mutRefHandle_swap_values`):
    swaps `(a_x, a_y)` inside `memSwapLFnSpec` and restores both `mutRefHandle` backward wands. -/
theorem memSwap_mutRefHandle_compose
    (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (p_x p_y : MrPlace) (a_x a_y : H_T.HiTy)
    (BackX BackY : (H_T.HiTy × LLBCVal) → IProp GF)
    (v_x v_y : LLBCVal) :
    let P := fun (p : MrPlace) (av : H_T.HiTy × LLBCVal) => H_T.ownHiPlace (T := T) (GF := GF) γt p av.1 av.2
    mutRefHandle P p_x (a_x, v_x) BackX -∗
    mutRefHandle P p_y (a_y, v_y) BackY -∗
    (∀ (v_x' : LLBCVal) (v_y' : LLBCVal),
      (H_T.ownHiPlace γt p_x a_y v_x' ∗ H_T.ownHiPlace γt p_y a_x v_y') -∗
      |={⊤}=> BackX (a_y, v_x') ∗ BackY (a_x, v_y')) := by
  intro P
  unfold mutRefHandle
  -- Direct extraction + backward restoration wrapper for `memSwapLFnSpec`
  iintro ⟨Hx, Hbx⟩ ⟨Hy, Hby⟩ %v_x' %v_y' ⟨Hx', Hy'⟩
  -- Note: `mutRefHandle_swap_values` applies directly when `v_x'`/`v_y'` match the wand input;
  -- here we apply each independent `BackX` / `BackY` wand to `(a_y, v_x')` and `(a_x, v_y')`.
  imod Hbx $$ %(a_y, v_x') Hx' with HresX
  imod Hby $$ %(a_x, v_y') Hy' with HresY
  imodintro; iframe HresX HresY

/-- Derived `core::mem::take<T>` Layer-2 specification obtained by instantiating
    `memReplaceLFnSpec` with default value `dflt : H_T.HiTy`. -/
noncomputable def memTakeLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel T GF Eff pc) (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (p_dest : MrPlace) (a_dest a_dflt : H_T.HiTy) (v_dest : LLBCVal) (mv_dflt : MrValue)
    (Ψ : H_T.HiTy × H_T.HiTy → IProp GF) : LFnSpec GF :=
  memReplaceLFnSpec MSpecs TermPost H_T hsized p_dest a_dest a_dflt v_dest mv_dflt Ψ

end MemReplaceAndSwapWP

/-! ## Section 5: Silent Kernel Sanity Canaries (`0` Banned Tokens) -/

section MemAndSliceCoreCanaries

private theorem canary_mem_replace_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dest src : α) :
    (mem_replace_itree dest src : _root_.ITree.ITree (termE ⊕ₑ Eff) (α × α)) = pure (dest, src) := rfl

private theorem canary_mem_swap_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (x y : α) :
    (mem_swap_itree x y : _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × α × α)) = pure ((), y, x) := rfl

private theorem canary_slice_index_oob_abort {Eff : _root_.ITree.Effect.{0}}
    (xs : List Nat) (idx : Usize64) (h : xs.length ≤ idx.toNat) :
    (slice_index_shr_itree xs idx : _root_.ITree.ITree (termE ⊕ₑ Eff) Nat) = TermE.term .Abort :=
  slice_index_shr_itree_eq_abort xs idx h

end MemAndSliceCoreCanaries

end Aeneas.Stdlib

