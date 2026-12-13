/-
  `Vec<T, Global>` `pop`, `Index` / `IndexMut` Core Weakest-Precondition Foundation (`Aeneas.Stdlib.VecPopIndexDropWPCore`).

  Wave-4A module (`M71a`, strictly isolated from `OwnVal*`/`OwnState*`, `VecCoreWPCore`,
  and `VecGrowAndPushWPCore`) providing:
  - **Section 1**: Canonical Layer-1 `ITree` models (`vec_pop_itree`, `vec_index_shr_itree`
      with `R4-P1-3` ZST/OOB `.Abort`, `vec_index_mut_itree` with `R4-P1-3` ZST/OOB `.Abort`)
      and `wpWith` algebraic laws for `vecDropItree`.
  - **Section 2**: `NaPool γt (↑unsyncN)` lifting combinators (`vecOps_*`), `VecZstPopSpec`,
      `VecDerefBridge`, Layer-2 `Vec::pop` empty & snoc bridges (`vecOwnRel_pop_empty`,
      `vecOwnRel_pop_snoc_zst`, `vecOwnRel_pop_snoc_nonZst`), `Index`/`IndexMut`
      element-focusing bridges with automatic `live_place_inbounds`, and target-parametric
      `[Target T]` uninitialized-buffer recombination & drop-loop bridges
      (`vecDrop_nonZst_to_heap_dealloc`, `vecDrop_pureDrop_step`, `vecDrop_elemLoop_step`).
  - **Section 3**: `Vec::pop`, `<Vec<T> as Index<usize>>::index`, and
      `<Vec<T> as IndexMut<usize>>::index_mut` `LFnSpec`s (each explicitly parameterized by
      receiver place `p_v : MrPlace`), monotonicity lemmas, MiniRust CFG `lfn_spec` proofs
      (handling ZST `Vec<()>` pop, non-ZST snoc pop, in-bounds `&T`/`&mut T` focus, and
      OOB/ZST `.Abort` termination), and canonical `X86_64` `VecHiRel` specializations.

  Companion module `Proofs.Aeneas.Stdlib.VecDropWPCore` builds `RawVec::drop`, `Vec<T>`
  `drop_glue`, recursive `Node::drop_glue` (Löb-inductive), and kernel sanity canaries
  on top of this module.
-/
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.HiRel.StructuralAdts
import Proofs.Aeneas.HiRel.DeinitRaw
import Proofs.Aeneas.Std.ScalarOps
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics
import Proofs.LLBC.CallCoreWP
import Proofs.LLBC.Showcases.StdAllocLayoutWP
import Proofs.LLBC.Showcases.StdAllocPtrWP
import Proofs.LLBC.Showcases.StdBoxAllocWP
import Proofs.LLBC.Showcases.GenericsAndContainersBoxShims

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP
open _root_.Aeneas.ITree hiding NoErrPost

local notation "ByteVal" => _root_.LLBC.ByteVal
local notation "Usize64" => _root_.Aeneas.Std.Usize

/-! ## Section 1: Layer-1 `ITree` Models & `wpWith` Laws (`pop`, `index`, `index_mut`, `drop`) -/

section Layer1VecPopIndexDropModels

private theorem vecPop_exists_snoc_of_ne_nil {α : Type} :
    ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    obtain ⟨init', last, heq⟩ := vecPop_exists_snoc_of_ne_nil (xs := y :: rest) (by simp)
    exact ⟨x :: init', last, by rw [heq]; rfl⟩

/-- Canonical Layer-1 `ITree` model for `Vec::pop(&mut self) -> Option<T>`:
    returns `(none, [])` on `[]` and `(some last, init)` when `xs = init ++ [last]`. -/
def vec_pop_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Option α × List α) :=
  match xs.reverse with
  | [] => _root_.Pure.pure (none, [])
  | last :: revInit => _root_.Pure.pure (some last, revInit.reverse)

@[simp] theorem vec_pop_itree_nil {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    vec_pop_itree (Eff := Eff) ([] : List α) = _root_.Pure.pure (none, []) := rfl

@[simp] theorem vec_pop_itree_snoc {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (init : List α) (last : α) :
    vec_pop_itree (Eff := Eff) (init ++ [last]) = _root_.Pure.pure (some last, init) := by
  simp [vec_pop_itree, List.reverse_append]

/-- Canonical Layer-1 `ITree` model for `<Vec<T> as Index<usize>>::index(&self, idx) -> &T`,
    enforcing the `R4-P1-3` non-ZST guard (`elemSz > 0`) alongside bounds checking (`idx < xs.length`),
    emitting `_root_.MiniRust.Iris.TermE.term .Abort` when `elemSz == 0` or `idx.val ≥ xs.length`. -/
def vec_index_shr_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) : _root_.ITree.ITree (termE ⊕ₑ Eff) α :=
  if h : 0 < elemSz ∧ idx.toNat < xs.length then
    _root_.Pure.pure (xs[idx.toNat]'h.2)
  else
    _root_.MiniRust.Iris.TermE.term .Abort

theorem vec_index_shr_itree_inBounds {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hpos : 0 < elemSz) (hidx : idx.toNat < xs.length) :
    vec_index_shr_itree (Eff := Eff) elemSz xs idx = _root_.Pure.pure (xs[idx.toNat]'hidx) := by
  have h : 0 < elemSz ∧ idx.toNat < xs.length := ⟨hpos, hidx⟩
  simp [vec_index_shr_itree, h]

theorem vec_index_shr_itree_zst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (idx : Usize64) :
    vec_index_shr_itree (Eff := Eff) 0 xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  simp [vec_index_shr_itree]

theorem vec_index_shr_itree_oob {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) (hoob : xs.length ≤ idx.toNat) :
    vec_index_shr_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  have hnot : ¬ (0 < elemSz ∧ idx.toNat < xs.length) := fun h => absurd h.2 (Nat.not_lt.mpr hoob)
  simp [vec_index_shr_itree, hnot]

theorem vec_index_shr_itree_oob_of_val_ge {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) (hoob : Int.ofNat xs.length ≤ idx.val) :
    vec_index_shr_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  rw [UScalar.val_eq_toNat] at hoob
  exact vec_index_shr_itree_oob elemSz xs idx (Int.ofNat_le.mp hoob)

/-- Canonical Layer-1 `ITree` model for `<Vec<T> as IndexMut<usize>>::index_mut(&mut self, idx) -> &mut T`,
    enforcing `R4-P1-3` (`elemSz > 0`) and `idx.toNat < xs.length`, returning
    `(xs[idx], fun v' => pure (xs.set idx v'))` in-bounds and `TermE.term .Abort` otherwise. -/
def vec_index_mut_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) :=
  if h : 0 < elemSz ∧ idx.toNat < xs.length then
    _root_.Pure.pure (xs[idx.toNat]'h.2, fun v' => _root_.Pure.pure (xs.set idx.toNat v'))
  else
    _root_.MiniRust.Iris.TermE.term .Abort

theorem vec_index_mut_itree_inBounds {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hpos : 0 < elemSz) (hidx : idx.toNat < xs.length) :
    vec_index_mut_itree (Eff := Eff) elemSz xs idx =
      _root_.Pure.pure (xs[idx.toNat]'hidx, fun v' => _root_.Pure.pure (xs.set idx.toNat v')) := by
  have h : 0 < elemSz ∧ idx.toNat < xs.length := ⟨hpos, hidx⟩
  simp [vec_index_mut_itree, h]

theorem vec_index_mut_itree_zst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (xs : List α) (idx : Usize64) :
    vec_index_mut_itree (Eff := Eff) 0 xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  simp [vec_index_mut_itree]

theorem vec_index_mut_itree_oob {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) (hoob : xs.length ≤ idx.toNat) :
    vec_index_mut_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  have hnot : ¬ (0 < elemSz ∧ idx.toNat < xs.length) := fun h => absurd h.2 (Nat.not_lt.mpr hoob)
  simp [vec_index_mut_itree, hnot]

theorem vec_index_mut_itree_oob_of_val_ge {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (elemSz : Nat) (xs : List α) (idx : Usize64) (hoob : Int.ofNat xs.length ≤ idx.val) :
    vec_index_mut_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
  rw [UScalar.val_eq_toNat] at hoob
  exact vec_index_mut_itree_oob elemSz xs idx (Int.ofNat_le.mp hoob)

section Layer1WpReductions

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_vec_pop_itree_nil {α : Type} (Φ : Option α × List α → IProp GF) :
    (|={M}=> Φ (none, [])) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_pop_itree (Eff := Eff) ([] : List α)) Φ := by
  rw [vec_pop_itree_nil, wpWith_pure]

theorem wpWith_vec_pop_itree_snoc {α : Type} (init : List α) (last : α)
    (Φ : Option α × List α → IProp GF) :
    (|={M}=> Φ (some last, init)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_pop_itree (Eff := Eff) (init ++ [last])) Φ := by
  rw [vec_pop_itree_snoc, wpWith_pure]

theorem wpWith_vec_pop_itree {α : Type} (xs : List α) (Φ : Option α × List α → IProp GF) :
    ((⌜xs = []⌝ -∗ Φ (none, [])) ∧
      (∀ init last, ⌜xs = init ++ [last]⌝ -∗ Φ (some last, init))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_pop_itree (Eff := Eff) xs) Φ := by
  cases xs with
  | nil =>
    rw [vec_pop_itree_nil, wpWith_pure]
    refine BI.and_elim_l.trans ?_
    iintro H; imodintro; iapply H; ipureintro; rfl
  | cons x rest =>
    obtain ⟨init, last, heq⟩ := vecPop_exists_snoc_of_ne_nil (xs := x :: rest) (by simp)
    rw [heq, vec_pop_itree_snoc, wpWith_pure]
    refine BI.and_elim_r.trans ?_
    iintro H; imodintro; iapply H $$ %init %last; ipureintro; rfl

theorem wpWith_vec_index_shr_itree_inBounds {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hpos : 0 < elemSz) (hidx : idx.toNat < xs.length) (Φ : α → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'hidx)) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_shr_itree (Eff := Eff) elemSz xs idx) Φ := by
  rw [vec_index_shr_itree_inBounds elemSz xs idx hpos hidx, wpWith_pure]

theorem wpWith_vec_index_shr_itree_zst {α : Type} (xs : List α) (idx : Usize64) (Φ : α → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_shr_itree (Eff := Eff) 0 xs idx) Φ := by
  rw [vec_index_shr_itree_zst xs idx, wpWith_term_eq]

theorem wpWith_vec_index_shr_itree_oob {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hoob : xs.length ≤ idx.toNat) (Φ : α → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_shr_itree (Eff := Eff) elemSz xs idx) Φ := by
  rw [vec_index_shr_itree_oob elemSz xs idx hoob, wpWith_term_eq]

theorem wpWith_vec_index_shr_itree_branch {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (Φ : α → IProp GF) :
    ((∀ (_hpos : 0 < elemSz) (hidx : idx.toNat < xs.length), Φ (xs[idx.toNat]'hidx)) ∧
      TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_shr_itree (Eff := Eff) elemSz xs idx) Φ := by
  by_cases h : 0 < elemSz ∧ idx.toNat < xs.length
  · rw [vec_index_shr_itree_inBounds elemSz xs idx h.1 h.2, wpWith_pure]
    refine BI.and_elim_l.trans ?_
    iintro H; imodintro; iapply H $$ %h.1 %h.2
  · have hnot : ¬ (0 < elemSz ∧ idx.toNat < xs.length) := h
    have heq : vec_index_shr_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
      simp [vec_index_shr_itree, hnot]
    rw [heq, wpWith_term_eq]
    exact BI.and_elim_r.trans fupd_intro

theorem wpWith_vec_index_mut_itree_inBounds {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hpos : 0 < elemSz) (hidx : idx.toNat < xs.length)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> Φ (xs[idx.toNat]'hidx, fun v' => _root_.Pure.pure (xs.set idx.toNat v'))) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_mut_itree (Eff := Eff) elemSz xs idx) Φ := by
  rw [vec_index_mut_itree_inBounds elemSz xs idx hpos hidx, wpWith_pure]

theorem wpWith_vec_index_mut_itree_zst {α : Type} (xs : List α) (idx : Usize64)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_mut_itree (Eff := Eff) 0 xs idx) Φ := by
  rw [vec_index_mut_itree_zst xs idx, wpWith_term_eq]

theorem wpWith_vec_index_mut_itree_oob {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (hoob : xs.length ≤ idx.toNat)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    (|={M}=> TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_mut_itree (Eff := Eff) elemSz xs idx) Φ := by
  rw [vec_index_mut_itree_oob elemSz xs idx hoob, wpWith_term_eq]

theorem wpWith_vec_index_mut_itree_branch {α : Type} (elemSz : Nat) (xs : List α) (idx : Usize64)
    (Φ : (α × (α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    ((∀ (_hpos : 0 < elemSz) (hidx : idx.toNat < xs.length),
        Φ (xs[idx.toNat]'hidx, fun v' => _root_.Pure.pure (xs.set idx.toNat v'))) ∧
      TermPost .Abort) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vec_index_mut_itree (Eff := Eff) elemSz xs idx) Φ := by
  by_cases h : 0 < elemSz ∧ idx.toNat < xs.length
  · rw [vec_index_mut_itree_inBounds elemSz xs idx h.1 h.2, wpWith_pure]
    refine BI.and_elim_l.trans ?_
    iintro H; imodintro; iapply H $$ %h.1 %h.2
  · have hnot : ¬ (0 < elemSz ∧ idx.toNat < xs.length) := h
    have heq : vec_index_mut_itree (Eff := Eff) elemSz xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
      simp [vec_index_mut_itree, hnot]
    rw [heq, wpWith_term_eq]
    exact BI.and_elim_r.trans fupd_intro

end Layer1WpReductions

section Layer1VecDropLaws

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

@[simp] theorem vecDropItree_nil (H_T : HiTyRel T GF Eff pc) :
    vecDropItree H_T [] = _root_.Pure.pure () := rfl

@[simp] theorem vecDropItree_cons (H_T : HiTyRel T GF Eff pc) (a : H_T.HiTy) (xs : List H_T.HiTy) :
    vecDropItree H_T (a :: xs) = (do H_T.dropItree a; vecDropItree H_T xs) := rfl

theorem vecDropItree_append (H_T : HiTyRel T GF Eff pc) :
    ∀ (xs ys : List H_T.HiTy),
      vecDropItree H_T (xs ++ ys) = (do vecDropItree H_T xs; vecDropItree H_T ys)
  | [], ys => by simp [vecDropItree]
  | a :: xs, ys => by
    simp only [List.cons_append, vecDropItree_cons, bind_assoc]
    congr 1; funext _; exact vecDropItree_append H_T xs ys

theorem vecDropItree_pureDrop (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T] :
    ∀ (xs : List H_T.HiTy), vecDropItree H_T xs = _root_.Pure.pure ()
  | [] => rfl
  | a :: xs => by
    rw [vecDropItree_cons, hd.dropItree_eq a, pure_bind]
    exact vecDropItree_pureDrop H_T xs

theorem wpWith_vecDropItree_pureDrop {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} (H_T : HiTyRel T GF Eff pc) [HiPureDrop H_T]
    (xs : List H_T.HiTy) (Φ : Unit → IProp GF) :
    Φ () ⊢@{IProp GF} wpWith MSpecs M TermPost (vecDropItree H_T xs) Φ := by
  rw [vecDropItree_pureDrop H_T xs, wpWith_pure]; exact fupd_intro

theorem wpWith_vecDropItree_cons {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} (H_T : HiTyRel T GF Eff pc)
    (a : H_T.HiTy) (xs : List H_T.HiTy) (Φ : Unit → IProp GF) :
    wpWith MSpecs M TermPost (H_T.dropItree a)
      (fun () => wpWith MSpecs M TermPost (vecDropItree H_T xs) Φ) ⊢@{IProp GF}
      wpWith MSpecs M TermPost (vecDropItree H_T (a :: xs)) Φ := by
  rw [vecDropItree_cons, wpWith_bind_eq]

end Layer1VecDropLaws

end Layer1VecPopIndexDropModels

/-! ## Section 2: `NaPool` Combinators, `Vec::pop` / `Index` / `drop` Layer-2 Bridges -/

section Layer2PopIndexDropAlgebra

section VecOpsNaPoolHelpers

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vecOps_naPool_combine (γt : LLBCThreadId) (F : CoPset) :
    NaPool (GF := GF) γt (↑unsyncN) ∗ NaPool γt F ⊢@{IProp GF}
      ⌜(↑unsyncN : CoPset) ⊆ (↑unsyncN ∪ F) ∧ F ## (↑unsyncN : CoPset)⌝ ∗
      NaPool γt (↑unsyncN ∪ F) := by
  iintro ⟨Hu, HF⟩
  icases NaPool_disjoint $$ Hu HF with %hdisj
  isplitr
  · ipureintro; exact ⟨fun _ hx => LawfulSet.mem_union.mpr (Or.inl hx), LawfulSet.disjoint_symm hdisj⟩
  · iapply (NaPool_union hdisj).mpr; iframe Hu HF

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem vecOps_naPool_split (γt : LLBCThreadId) (F : CoPset)
    (hdisj : F ## (↑unsyncN : CoPset)) :
    NaPool (GF := GF) γt (↑unsyncN ∪ F) ⊢@{IProp GF}
      NaPool γt (↑unsyncN) ∗ NaPool γt F :=
  (NaPool_union (LawfulSet.disjoint_symm hdisj)).mp

theorem vecOps_lfn_wp_mono_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args)
    (hPost : ∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_wp pc TermPost func spec₁ ⊢@{IProp GF} lfn_wp pc TermPost func spec₂ := by
  unfold lfn_wp live_fn_wp
  iintro Hwp %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (hPre γt args) $$ Hpre2 with Hpre1
  imodintro
  iapply Hwp $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; · iexact Hpre1
    iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts
    iapply threadWP_fupd
    imod (hPost γt rv) $$ Hp1 with Hp2
    imodintro
    iapply Hcont $$ [] [Hp2 Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hp2]; · iexact Hp2
      iexact Hpool'

theorem vecOps_lfn_spec_mono_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args)
    (hPost : ∀ γt rv, spec₁.Post γt rv ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_spec pc TermPost func spec₁ ⊢@{IProp GF} lfn_spec pc TermPost func spec₂ := by
  unfold lfn_spec; iintro #H; imodintro
  iapply (vecOps_lfn_wp_mono_fupd pc TermPost func spec₁ spec₂ hPre hPost); iexact H

theorem vecOps_lfn_spec_frame_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec₁ spec₂ : LFnSpec GF) (R : LLBCThreadId → IProp GF)
    (hPre : ∀ γt args, spec₂.Pre γt args ⊢@{IProp GF} |={⊤}=> spec₁.Pre γt args ∗ R γt)
    (hPost : ∀ γt rv, spec₁.Post γt rv ∗ R γt ⊢@{IProp GF} |={⊤}=> spec₂.Post γt rv) :
    lfn_spec pc TermPost func spec₁ ⊢@{IProp GF} lfn_spec pc TermPost func spec₂ := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre2, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (hPre γt args) $$ Hpre2 with ⟨Hpre1, HR⟩
  imodintro
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hpre1 Hpool] Hret Hargs Hdst [HR Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre1]; · iexact Hpre1
    iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hp1, Hpool'⟩ Hpts
    iapply threadWP_fupd
    imod (hPost γt rv) $$ [Hp1 HR] with Hp2
    · iframe Hp1 HR
    imodintro
    iapply Hcont $$ [] [Hp2 Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hp2]; · iexact Hp2
      iexact Hpool'

theorem vecOps_lfn_spec_of_live_fn_spec_fupd (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF)
    (P : SpecList (MrValue × Ty) → IProp GF) (Q : MrValue → IProp GF)
    (hstep : ∀ (γt : LLBCThreadId) (args : SpecList (MrValue × Ty)),
      spec.Pre γt args ⊢@{IProp GF}
        |={⊤}=> ∃ R : IProp GF, P args ∗ R ∗ (∀ rv, Q rv ∗ R ={⊤}=∗ spec.Post γt rv)) :
    live_fn_spec pc.env TermPost func P Q ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold live_fn_spec lfn_spec lfn_wp live_fn_wp
  iintro #Hspec; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iapply threadWP_fupd
  imod (hstep γt args) $$ Hpre with ⟨%R, HP, HR, Hback⟩
  imodintro
  iapply Hspec $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] HP Hret Hargs Hdst [HR Hback Hpool Hcont]
  · ipureintro; exact hp
  · iintro %rv %cth %hjmp HQ Hpts
    iapply threadWP_fupd
    ihave Hupd := Hback $$ %rv [HQ HR]
    · iframe HQ HR
    imod Hupd with Hpost
    imodintro
    iapply Hcont $$ %rv %cth [] [Hpost Hpool] Hpts
    · ipureintro; exact hjmp
    · isplitl [Hpost]; · iexact Hpost
      iexact Hpool

end VecOpsNaPoolHelpers

section ZstAndPopAlgebra

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem vecPop_usize_canRep_mono {m n : Nat} (hle : m ≤ n)
    (hn : (IntType.usizeTy T).canRepresent (Int.ofNat n) = true) :
    (IntType.usizeTy T).canRepresent (Int.ofNat m) = true :=
  specInt_inBounds_unsigned_le (Int.natCast_nonneg m) (Int.ofNat_le.mpr hle) hn

/-- Capability to extract `val_valid ∗ H_T.hiOwnVal` from a ZST `Vec` element stored via
    `concretizes ∗ ownNoAddr ∗ ownRel`. Automatically satisfied by every `mkNoSafePtrHiTyRel`
    and vacuously discharged when `elemSz.bytesNat ≠ 0`. -/
structure VecZstPopSpec (H_T : HiTyRel T GF Eff pc) : Prop where
  zst_pop : ∀ γt a v mv,
    H_T.semInterp.concretizes v mv ∗ H_T.semInterp.ownNoAddr γt v ∗ H_T.ownRel γt a v ⊢@{IProp GF}
      val_valid T pc.env mv H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt a mv

theorem VecZstPopSpec.of_nonZst {H_T : HiTyRel T GF Eff pc} {elemSz : Size}
    (hnz : elemSz.bytesNat ≠ 0) (h : elemSz.bytesNat = 0) : VecZstPopSpec H_T :=
  absurd h hnz

theorem mkNoSafePtrHiTyRel_vecZstPopSpec
    (HiTy ShrWit : Type) [Inhabited HiTy]
    (semInterp : SemTyInterp T GF pc)
    (zeroShareSteps : ∀ v, semInterp.shareSteps v = 0 ∧ semInterp.unshareSteps v = 0)
    (hNoSafe : semInterp.resolvedTy.ty.hasNoSafePtrs = true)
    (ownRel : LLBCThreadId → HiTy → LLBCVal → IProp GF)
    (shrRel : LLBCThreadId → Qp → HiTy → ShrWit → LLBCVal → IProp GF)
    (ownRel_wf : ∀ γt a v, ownRel γt a v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝)
    (shrRel_wf : ∀ γt q a w u, shrRel γt q a w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝)
    (shrRel_fractional : ∀ γt a w u, Fractional (PROP := IProp GF) (fun q => shrRel γt q a w u))
    (hiUnshareMask : HiTy → ShrWit → LLBCVal → CoPset)
    (hiUnshareMask_sub : ∀ a w u, hiUnshareMask a w u ⊆ ↑syncN)
    (sem_unshareMask_le : ∀ a w u, semInterp.unshareMask u ⊆ hiUnshareMask a w u)
    (hi_share : ∀ γt a v u E F, ↑syncN ⊆ E → ShareRel v u →
      ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF} |={E}=> ∃ w : ShrWit, shrRel γt 1 a w u ∗ NaPool γt F)
    (hi_unshare : ∀ γt a w u v' E F, hiUnshareMask a w u ⊆ E → ShareRel v' u →
      shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF} |={E}=> ownRel γt a v' ∗ NaPool γt F)
    (dropItree : HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit := fun _ => _root_.Pure.pure ()) :
    VecZstPopSpec (mkNoSafePtrHiTyRel HiTy ShrWit semInterp zeroShareSteps hNoSafe
      ownRel shrRel ownRel_wf shrRel_wf shrRel_fractional hiUnshareMask hiUnshareMask_sub
      sem_unshareMask_le hi_share hi_unshare dropItree) := by
  constructor; intro γt a v mv
  dsimp only [mkNoSafePtrHiTyRel]
  iintro ⟨#Hc, Hna, Hown⟩
  ihave #Hval := semInterp.concretizes_valid v mv $$ Hc
  isplitr; · iexact Hval
  iexists v; iframe Hc Hna Hown

theorem unitHiTyRel_vecZstPopSpec (pc : ProgCtx T) :
    VecZstPopSpec (unitHiTyRel (GF := GF) (Eff := Eff) pc) := by
  constructor; intro γt a v mv
  iintro ⟨#Hc, Hna, Hown⟩
  ihave #Hval := (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.concretizes_valid v mv $$ Hc
  isplitr; · iexact Hval
  dsimp only [unitHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel]
  iexists v; iframe Hc Hna Hown

theorem fnDefHiTyRel_vecZstPopSpec (pc : ProgCtx T) :
    VecZstPopSpec (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) := by
  constructor; intro γt a v mv
  iintro ⟨#Hc, Hna, Hown⟩
  ihave #Hval := (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.concretizes_valid v mv $$ Hc
  isplitr; · iexact Hval
  dsimp only [fnDefHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel]
  iexists v; iframe Hc Hna Hown

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_pop_elemPlace_shift_zero {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz i) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (0 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_pop_elemPlace_shift_succ {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + (i + 1))) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + 1 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem vecPop_bigSepL_indexed_snoc {α : Type _} (f : Nat → α → IProp GF) :
    ∀ (k : Nat) (init : List α) (last : α),
      ([∗list] i ↦ x ∈ (init ++ [last]), f (k + i) x) ⊣⊢@{IProp GF}
        ([∗list] i ↦ x ∈ init, f (k + i) x) ∗ f (k + init.length) last
  | k, [], last => by
    simp only [List.nil_append]
    rw [BigSepL.bigSepL_singleton.to_eq, BigSepL.bigSepL_nil.to_eq]
    exact BI.emp_sep.symm
  | k, a :: init, last => by
    have ih := vecPop_bigSepL_indexed_snoc f (k + 1) init last
    have hsh1 : ([∗list] i ↦ x ∈ (init ++ [last]), f (k + (i + 1)) x : IProp GF) =
        ([∗list] i ↦ x ∈ (init ++ [last]), f (k + 1 + i) x) :=
      BigSepL.bigSepL_eq fun {i _} _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    have hsh2 : ([∗list] i ↦ x ∈ init, f (k + (i + 1)) x : IProp GF) =
        ([∗list] i ↦ x ∈ init, f (k + 1 + i) x) :=
      BigSepL.bigSepL_eq fun {i _} _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    rw [List.cons_append, BigSepL.bigSepL_cons.to_eq, hsh1, BigSepL.bigSepL_cons.to_eq, hsh2]
    isplit
    · iintro ⟨Ha, Htl⟩
      icases ih.mp $$ Htl with ⟨Hinit, Hlast⟩
      isplitl [Ha Hinit]; · iframe Ha Hinit
      · rw [List.length_cons, show k + (init.length + 1) = k + 1 + init.length by omega]
        iexact Hlast
    · iintro ⟨⟨Ha, Hinit⟩, Hlast⟩
      isplitl [Ha]; · iexact Ha
      iapply ih.mpr; isplitl [Hinit]; · iexact Hinit
      have hlen_eq : k + 1 + init.length = k + (a :: init).length := by
        simp only [List.length_cons]; omega
      rw [hlen_eq]; iexact Hlast

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Convert a single `live_place_pts_uninit` element at `elemPlace ptr elemSz i` inside a `Vec`
    heap allocation `(aid, ptr.thin_pointer.addr, allocSz, elemAl)` into `liveSlicePtsUninit`
    (target-parametric `[Target T]`). -/
theorem vecDrop_elem_uninit_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem T))
    (ptr : MrPtr) (elemTy : Ty) (elemSz : Size) (elemAl : Align)
    (aid : AllocId) (allocSz : Size) (i : Nat)
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl))
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit T env (elemPlace ptr elemSz i) (.own 1) elemTy
      ⊢@{IProp GF}
      liveSlicePtsUninit (T := T) aid ⟨i * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat := by
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨#Hi, %bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi', Hsl⟩
  have hid : aid = id' := by
    have h1 := hp.2.1; simp only [elemPlace_provenance, hprov] at h1; cases h1; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) aid .Heap k' ptr.thin_pointer.addr ba' allocSz asz' elemAl aal' $$ Hi Hi'
  obtain ⟨_, hba, _, _⟩ := heq
  subst hba
  have hsz_eq : sz' = elemSz := by
    have h1 := hp.2.2.2.1; rw [hlay] at h1; cases h1; rfl
  subst sz'
  have hoff_eq : off' = ⟨i * elemSz.bytesNat⟩ := by
    cases off' with | mk r =>
    have h1 : (r : Int) = (ptr.thin_pointer.addr + Int.ofNat i * elemSz.bytes) - ptr.thin_pointer.addr := by
      simpa [elemPlace_addr, Size.bytes] using hp.2.2.1
    have hr : r = i * elemSz.bytesNat := by
      have h2 : (r : Int) = Int.ofNat (i * elemSz.bytesNat) := by
        simpa [Size.bytes, Size.bytesNat, Int.natCast_mul] using
          (by omega : (r : Int) = Int.ofNat i * elemSz.bytes)
      exact Int.ofNat.inj h2
    subst hr; rfl
  subst hoff_eq
  unfold liveSlicePtsUninit
  iexists bs
  isplitr; · ipureintro; exact hp.2.2.2.2.2.2
  iexact Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Merge `m` contiguous `live_place_pts_uninit` elements starting at index `k` into a single
    `liveSlicePtsUninit` chunk of size `m * elemSz.bytesNat` (`[Target T]`). -/
theorem vecDrop_range_elems_uninit_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem T))
    (ptr : MrPtr) (elemTy : Ty) (elemSz : Size) (elemAl : Align)
    (aid : AllocId) (allocSz : Size)
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl))
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    ∀ (m k : Nat),
      alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        ([∗list] i ∈ List.range m,
          live_place_pts_uninit T env (elemPlace ptr elemSz (k + i)) (.own 1) elemTy)
        ⊢@{IProp GF}
        liveSlicePtsUninit (T := T) aid ⟨k * elemSz.bytesNat⟩ (.own 1) (m * elemSz.bytesNat)
  | 0, k => by
    iintro _; rw [Nat.zero_mul]
    iapply (liveSlicePtsUninit_zero (T := T) (GF := GF) aid ⟨k * elemSz.bytesNat⟩ (.own 1)).mpr
    itrivial
  | m + 1, k => by
    have hrange : List.range (m + 1) = 0 :: List.map Nat.succ (List.range m) :=
      List.range_succ_eq_map
    have hshift : ([∗list] i ∈ List.map Nat.succ (List.range m),
          live_place_pts_uninit T env (elemPlace ptr elemSz (k + i)) (.own 1) elemTy : IProp GF) =
        ([∗list] i ∈ List.range m,
          live_place_pts_uninit T env (elemPlace ptr elemSz ((k + 1) + i)) (.own 1) elemTy) := by
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_eq; intro _ i _; rw [show k + Nat.succ i = k + 1 + i by omega]
    rw [hrange, BigSepL.bigSepL_cons.to_eq, hshift]
    iintro ⟨#Hi, H0, Hrest⟩
    have ih := vecDrop_range_elems_uninit_to_liveSlicePtsUninit env ptr elemTy elemSz elemAl aid allocSz hlay hprov m (k + 1)
    have h0eq : elemPlace ptr elemSz (k + 0) = elemPlace ptr elemSz k := by simp
    ihave Hhd : liveSlicePtsUninit (T := T) aid ⟨k * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat $$ [H0]
    · iapply (vecDrop_elem_uninit_to_liveSlicePtsUninit (T := T) (GF := GF) env ptr elemTy elemSz elemAl aid allocSz k hlay hprov)
      isplitr; · iexact Hi
      rw [← h0eq]; iexact H0
    ihave Htl := ih $$ [Hrest]
    · isplitr; · iexact Hi
      iexact Hrest
    have hcomb := (liveSlicePtsUninit_split_at (T := T) (GF := GF) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
      elemSz.bytesNat (m * elemSz.bytesNat)).mpr
    have hmul1 : elemSz.bytesNat + m * elemSz.bytesNat = (m + 1) * elemSz.bytesNat := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hoff1 : (⟨(⟨k * elemSz.bytesNat⟩ : Offset).bytesNat + elemSz.bytesNat⟩ : Offset) =
        ⟨(k + 1) * elemSz.bytesNat⟩ := by
      simp [Size.bytesNat, Nat.succ_mul]
    rw [hmul1] at hcomb; rw [hoff1] at hcomb
    iapply hcomb; iframe Hhd Htl

/-- Recombine `alloc_info ∗ ([∗list] i ∈ List.range len, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗ trailing uninit`
    into whole-capacity `liveSlicePtsUninit` (`[Target T]`). -/
theorem vecDrop_recombine_elems_uninit
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (ptr : MrPtr) (aid : AllocId) (allocSz : Size) (len cap : Nat)
    (hprov : ptr.thin_pointer.provenance = some (aid, ()))
    (hle : len ≤ cap) :
    alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      ([∗list] i ∈ List.range len, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
      liveSlicePtsUninit (T := T) aid ⟨len * elemSz.bytesNat⟩ (.own 1)
        ((cap - len) * elemSz.bytesNat)
      ⊢@{IProp GF}
      liveSlicePtsUninit (T := T) aid Size.ZERO (.own 1) (cap * elemSz.bytesNat) := by
  iintro ⟨#Hi, Hde, Hun⟩
  have hshift : ([∗list] i ∈ List.range len,
        live_place_pts_uninit T pc.env (elemPlace ptr elemSz i) (.own 1) H_T.semInterp.resolvedTy.ty : IProp GF) =
      ([∗list] i ∈ List.range len,
        live_place_pts_uninit T pc.env (elemPlace ptr elemSz (0 + i)) (.own 1) H_T.semInterp.resolvedTy.ty) := by
    apply BigSepL.bigSepL_eq; intro _ i _; simp
  ihave Helems : [∗list] i ∈ List.range len,
      live_place_pts_uninit T pc.env (elemPlace ptr elemSz (0 + i)) (.own 1) H_T.semInterp.resolvedTy.ty $$ [Hde]
  · rw [← hshift]
    iapply BigSepL.bigSepL_mono
    · intro _ i _; exact hdeinit (elemPlace ptr elemSz i)
    · iexact Hde
  ihave Hprefix := vecDrop_range_elems_uninit_to_liveSlicePtsUninit pc.env ptr
    H_T.semInterp.resolvedTy.ty elemSz elemAl aid allocSz hlay hprov len 0 $$ [Helems]
  · isplitr; · iexact Hi
    iexact Helems
  have htot : len * elemSz.bytesNat + (cap - len) * elemSz.bytesNat = cap * elemSz.bytesNat := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  have hoff0 : (⟨0 * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by simp [Size.ZERO]
  have hoff_z : (⟨Size.ZERO.bytesNat + len * elemSz.bytesNat⟩ : Offset) = ⟨len * elemSz.bytesNat⟩ := by
    simp [Size.ZERO, Size.bytesNat]
  rw [← htot]
  iapply (liveSlicePtsUninit_split_at (T := T) aid Size.ZERO (.own 1)
    (len * elemSz.bytesNat) ((cap - len) * elemSz.bytesNat)).mpr
  isplitl [Hprefix]
  · rw [← hoff0]; iexact Hprefix
  · rw [hoff_z]; iexact Hun

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Recombine `alloc_info ∗ liveSlicePtsUninit` into `stackSlotTok ∗ live_place_pts_uninit`
    over an arbitrary `[Target T]`. -/
theorem vecDrop_liveSlicePtsUninit_to_heap_alloc (env : GlobalEnv (BasicMem T))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (allocSz : Size) (elemAl : Align) (bufTy : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : bufTy.layout? T = some (.Sized allocSz elemAl))
    (hal : elemAl.isAligned ptr.addr = true)
    (hpos : allocSz.bytesNat > 0) :
    alloc_info (T := T) id .Heap ptr.addr allocSz elemAl ∗
      liveSlicePtsUninit (T := T) id Size.ZERO (.own 1) allocSz.bytesNat
      ⊢@{IProp GF}
      stackSlotTok T id .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy := by
  have hptr_eq : (⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ : MrPlace) =
      { ptr := ptr.widen none, aligned := true } := by
    cases ptr; simp only at hprov; subst hprov; rfl
  have hcast : live_place_pts_uninit (GF := GF) T env ⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ (.own 1) bufTy ⊢
      live_place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy := by
    rw [hptr_eq]
  unfold liveSlicePtsUninit
  iintro ⟨#Hi, %bs, %hlen, Hsl⟩
  icases (live_slice_pts_of_whole_alloc id .Heap ptr.addr allocSz elemAl (.own 1) bs hlen hpos).mpr $$
      [Hsl] with ⟨_, Hal, Hraw⟩
  · isplitr; · iexact Hi
    iexact Hsl
  ihave ⟨Htok, Hun⟩ := (live_place_pts_uninit_of_whole_alloc env id .Heap ptr.addr allocSz elemAl bs bufTy hlay hlen hal) $$
      [Hal Hraw]
  · iframe Hi Hal Hraw
  isplitl [Htok]; · iexact Htok
  iapply hcast; iexact Hun

/-- Combine `vecDrop_recombine_elems_uninit` + `vecDrop_liveSlicePtsUninit_to_heap_alloc`
    into `stackSlotTok ∗ live_place_pts_uninit` ready for `RawVec::drop` / `__rust_dealloc`. -/
theorem vecDrop_nonZst_to_heap_dealloc
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (ptr : MrPtr) (aid : AllocId) (allocSz : Size) (len : Nat) (cap : Int)
    (hhdr_al : elemAl.isAligned ptr.thin_pointer.addr = true)
    (halloc : VecAllocPure T elemSz elemAl ptr cap aid allocSz)
    (hle : len ≤ cap.toNat) (hcap_pos : 0 < cap)
    (bufTy : Ty) (hbuf_lay : bufTy.layout? T = some (.Sized allocSz elemAl)) :
    alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      ([∗list] i ∈ List.range len, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
      liveSlicePtsUninit (T := T) aid ⟨len * elemSz.bytesNat⟩ (.own 1)
        ((cap.toNat - len) * elemSz.bytesNat)
      ⊢@{IProp GF}
      stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true } (.own 1) bufTy := by
  have hasz_pos : 0 < allocSz.bytesNat := by
    rw [halloc.2.1]; exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hnz)
  iintro ⟨#Hi, Hde, Hun⟩
  ihave Hun_all := (vecDrop_recombine_elems_uninit H_T elemSz elemAl hlay hdeinit ptr aid allocSz len cap.toNat
      halloc.1 hle) $$ [Hde Hun]
  · isplitr; · iexact Hi
    iframe Hde Hun
  iapply (vecDrop_liveSlicePtsUninit_to_heap_alloc pc.env aid ptr.thin_pointer allocSz elemAl bufTy
    halloc.1 hbuf_lay hhdr_al hasz_pos)
  isplitr; · iexact Hi
  rw [halloc.2.1]; iexact Hun_all

/-- Non-consuming `vecOwnRel` header extraction (target-parametric `[Target T]`). -/
theorem vecOps_ownRel_extract_header (H_T : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)⌝ ∗
        vecOwnRel H_T elemSz elemAl γt xs v := by
  unfold vecOwnRel
  cases hex : extractVecFields? v with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      iintro ⟨%hhdr, %hcap, He⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hcap⟩
      isplitr; · ipureintro; exact hhdr
      isplitr; · ipureintro; exact hcap
      iexact He
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hhdr, %hle, Hrest⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hle⟩
      isplitr; · ipureintro; exact hhdr
      isplitr; · ipureintro; exact hle
      iexact Hrest

/-- Non-consuming `vecShrRel` header extraction (target-parametric `[Target T]`). -/
theorem vecOps_shrRel_extract_header (H_T : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (q : Qp)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧
          ws.length = xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)⌝ ∗
        vecShrRel H_T elemSz elemAl γt q xs ws u := by
  unfold vecShrRel
  cases hex : extractVecFields? u with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      iintro ⟨⟨%hhdr, %hw⟩, %hcap, He⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hw, hcap⟩
      isplitr; · ipureintro; exact ⟨hhdr, hw⟩
      isplitr; · ipureintro; exact hcap
      iexact He
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%hhdr, %hw⟩, %hle, Hrest⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hw, hle⟩
      isplitr; · ipureintro; exact ⟨hhdr, hw⟩
      isplitr; · ipureintro; exact hle
      iexact Hrest

/-- **Layer-2 Empty `Vec::pop` Bridge (`xs = []`)**: preserves `vecOwnRel ... [] v` identically. -/
theorem vecOwnRel_pop_empty (H_T : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (v : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt [] v ⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt [] v := .rfl

/-- **Layer-2 ZST Snoc `Vec::pop` Bridge (`elemSz.bytesNat = 0`, `xs = init ++ [last]`)**:
    extracts the popped `last` element's `(val_valid ∗ H_T.hiOwnVal)` via `VecZstPopSpec` and
    updates `vecOwnRel` to `init` at any `v_new` with `extractVecFields? v_new = some (ptr, 0, init.length)`. -/
theorem vecOwnRel_pop_snoc_zst (H_T : HiTyRel T GF Eff pc) (hzPop : VecZstPopSpec H_T)
    (elemSz : Size) (elemAl : Align) (hz : elemSz.bytesNat = 0)
    (γt : LLBCThreadId) (init : List H_T.HiTy) (last : H_T.HiTy) {v_old v_new : LLBCVal}
    {ptr : MrPtr} {cap len : Int}
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, 0, Int.ofNat init.length)) :
    vecOwnRel H_T elemSz elemAl γt (init ++ [last]) v_old ⊢@{IProp GF}
      ∃ mv_last : MrValue,
        val_valid T pc.env mv_last H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt last mv_last ∗
        vecOwnRel H_T elemSz elemAl γt init v_new := by
  have hzbt : (elemSz.bytesNat == 0) = true := beq_iff_eq.mpr hz
  unfold vecOwnRel
  rw [hex_old, hex_new]; dsimp only
  simp only [hzbt, ↓reduceIte]
  iintro ⟨%hhdr, %hcap, Helems⟩
  have hlen_nat : len = Int.ofNat (init.length + 1) := by simpa [Int.ofNat_eq_natCast] using hhdr.1
  have hcan : (IntType.usizeTy T).canRepresent (Int.ofNat (init.length + 1)) = true := hlen_nat ▸ hhdr.2.2.1
  have hrep_init : (IntType.usizeTy T).canRepresent (Int.ofNat init.length) = true :=
    vecPop_usize_canRep_mono (Nat.le_succ _) hcan
  have hrep_0 : (IntType.usizeTy T).canRepresent 0 = true := by simpa [hcap] using hhdr.2.2.2.1
  have hhdr_new : VecHeaderPure T elemAl ptr 0 (Int.ofNat init.length) init.length :=
    ⟨rfl, Int.le_refl 0, hrep_init, hrep_0, hhdr.2.2.2.2⟩
  rw [(BigSepL.bigSepL_append (PROP := IProp GF)).to_eq, BigSepL.bigSepL_singleton.to_eq]
  icases Helems with ⟨Hinit, %v_last, %mv_last, Hc, Hna, Hown⟩
  icases hzPop.zst_pop γt last v_last mv_last $$ [Hc Hna Hown] with ⟨#Hval, Hhi⟩
  · iframe Hc Hna Hown
  iexists mv_last
  isplitr; · iexact Hval
  isplitl [Hhi]; · iexact Hhi
  isplitr; · ipureintro; exact hhdr_new
  isplitr; · ipureintro; first | rfl | trivial
  iexact Hinit

/-- **Layer-2 Non-ZST Snoc `Vec::pop` Bridge (`elemSz.bytesNat ≠ 0`, `xs = init ++ [last]`)**:
    unwraps the last element at `elemPlace ptr elemSz init.length` via `H_T.hi_load_val_hiPlace`,
    produces `(val_valid ∗ H_T.hiOwnVal γt last mv_last)`, deinitializes the popped slot back
    into `liveSlicePtsUninit` and merges it into the trailing uninit capacity slice, restoring
    `vecOwnRel ... init v_new` for any `v_new` with `extractVecFields? v_new = some (ptr, cap, init.length)`. -/
theorem vecOwnRel_pop_snoc_nonZst (H_T : HiTyRel T GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (init : List H_T.HiTy) (last : H_T.HiTy) {v_old v_new : LLBCVal}
    {ptr : MrPtr} {cap len : Int}
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, cap, Int.ofNat init.length)) :
    vecOwnRel H_T elemSz elemAl γt (init ++ [last]) v_old ⊢@{IProp GF}
      ∃ mv_last : MrValue,
        ⌜0 < cap ∧ len = Int.ofNat (init.length + 1) ∧ len ≤ cap⌝ ∗
        val_valid T pc.env mv_last H_T.semInterp.resolvedTy.ty ∗
        H_T.hiOwnVal γt last mv_last ∗
        vecOwnRel H_T elemSz elemAl γt init v_new := by
  have hzbf : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
  unfold vecOwnRel
  rw [hex_old, hex_new]; dsimp only
  simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
  by_cases hcap : cap == 0
  · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %hf⟩
    simp at hf
  · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%hhdr, %hle, %aid, %allocSz, %halloc, #Hi, Hun_tail, Helems⟩
    have hcap_nz : cap ≠ 0 := fun h => by simp [h] at hcap
    have hcap_pos : 0 < cap := Int.lt_iff_le_and_ne.mpr ⟨hhdr.2.1, hcap_nz.symm⟩
    have hcap0 := hhdr.2.1
    have hlen_eq : len = Int.ofNat (init.length + 1) := by simpa using hhdr.1
    have hle_init : Int.ofNat init.length ≤ cap := by
      have : Int.ofNat init.length ≤ Int.ofNat (init.length + 1) := Int.ofNat_le.mpr (Nat.le_succ _)
      omega
    have hcan : (IntType.usizeTy T).canRepresent (Int.ofNat (init.length + 1)) = true := hlen_eq ▸ hhdr.2.2.1
    have hrep_init : (IntType.usizeTy T).canRepresent (Int.ofNat init.length) = true :=
      vecPop_usize_canRep_mono (Nat.le_succ _) hcan
    have hhdr_new : VecHeaderPure T elemAl ptr cap (Int.ofNat init.length) init.length :=
      ⟨rfl, hhdr.2.1, hrep_init, hhdr.2.2.2.1, hhdr.2.2.2.2⟩
    have hsnoc := (vecPop_bigSepL_indexed_snoc
      (fun k x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt (elemPlace ptr elemSz k) x_i v_i))
      0 init last).mp
    rw [← bigSepL_pop_elemPlace_shift_zero
      (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))] at hsnoc
    icases hsnoc $$ Helems with ⟨Hinit, %v_last, Hlast⟩
    icases H_T.hi_load_val_hiPlace γt (elemPlace ptr elemSz (0 + init.length)) last v_last hsized $$
      Hlast with ⟨%mv_last, Hpts_last, #Hval, Hhi_last⟩
    have h0add : elemPlace ptr elemSz (0 + init.length) = elemPlace ptr elemSz init.length := by simp
    ihave Hun_last := live_place_pts_to_uninit pc.env (elemPlace ptr elemSz init.length) (.own 1)
      mv_last H_T.semInterp.resolvedTy.ty $$ [Hpts_last]
    · rw [← h0add]; iexact Hpts_last
    ihave Hsl_last := (vecDrop_elem_uninit_to_liveSlicePtsUninit pc.env ptr H_T.semInterp.resolvedTy.ty
        elemSz elemAl aid allocSz init.length hlay halloc.1) $$ [Hun_last]
    · isplitr; · iexact Hi
      iexact Hun_last
    have hoff_eq : (⟨(⟨init.length * elemSz.bytesNat⟩ : Offset).bytesNat + elemSz.bytesNat⟩ : Offset) =
        ⟨(init ++ [last]).length * elemSz.bytesNat⟩ := by
      simp [List.length_append, Nat.succ_mul, Size.bytesNat]
    have hsum_un : elemSz.bytesNat + (cap.toNat - (init ++ [last]).length) * elemSz.bytesNat =
        (cap.toNat - init.length) * elemSz.bytesNat := by
      have hle_nat : init.length + 1 ≤ cap.toNat := by
        have hle' := hle
        rw [hlen_eq] at hle'
        exact Int.ofNat_le.mp (by simpa [Int.toNat_of_nonneg hcap0] using hle')
      have h1 : 1 + (cap.toNat - (init.length + 1)) = cap.toNat - init.length := by omega
      simp only [List.length_append, List.length_singleton]
      calc elemSz.bytesNat + (cap.toNat - (init.length + 1)) * elemSz.bytesNat
          = 1 * elemSz.bytesNat + (cap.toNat - (init.length + 1)) * elemSz.bytesNat := by rw [Nat.one_mul]
        _ = (1 + (cap.toNat - (init.length + 1))) * elemSz.bytesNat := by rw [← Nat.add_mul]
        _ = (cap.toNat - init.length) * elemSz.bytesNat := by rw [h1]
    ihave Hun_new : liveSlicePtsUninit (T := T) aid ⟨init.length * elemSz.bytesNat⟩ (.own 1)
        ((cap.toNat - init.length) * elemSz.bytesNat) $$ [Hsl_last Hun_tail]
    · rw [← hsum_un]
      iapply (liveSlicePtsUninit_split_at (T := T) aid ⟨init.length * elemSz.bytesNat⟩ (.own 1)
        elemSz.bytesNat ((cap.toNat - (init ++ [last]).length) * elemSz.bytesNat)).mpr
      isplitl [Hsl_last]; · iexact Hsl_last
      rw [hoff_eq]; iexact Hun_tail
    iexists mv_last
    isplitr; · ipureintro; exact ⟨hcap_pos, hlen_eq, hle⟩
    isplitr; · iexact Hval
    isplitl [Hhi_last]; · iexact Hhi_last
    isplitr; · ipureintro; exact hhdr_new
    isplitr; · ipureintro; exact hle_init
    iexists aid, allocSz
    isplitr; · ipureintro; exact halloc
    isplitr; · iexact Hi
    isplitl [Hun_new]; · iexact Hun_new
    rw [bigSepL_pop_elemPlace_shift_zero
      (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
    iexact Hinit

omit [LLBCBaseGS GF] in
/-- Automatic `live_place_inbounds T (elemPlace ptr elemSz i) elemSz` from `alloc_info` and
    `VecHeaderPure`/`VecAllocPure` bounds (`i < len ≤ cap`). -/
theorem elemPlace_inbounds_of_vecAlloc {elemSz : Size} {elemAl : Align}
    {ptr : MrPtr} {cap len : Int} {xsLen i : Nat} {aid : AllocId} {allocSz : Size}
    (hhdr : VecHeaderPure T elemAl ptr cap len xsLen)
    (halloc : VecAllocPure T elemSz elemAl ptr cap aid allocSz)
    (hle : len ≤ cap) (hi : i < xsLen) :
    alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ⊢@{IProp GF}
      live_place_inbounds T (elemPlace ptr elemSz i) elemSz := by
  iintro #Hi
  unfold live_place_inbounds
  by_cases hz : elemSz.bytesNat = 0
  · simp only [hz, ↓reduceIte]; itrivial
  · simp only [hz, ↓reduceIte]
    iexists aid, .Heap, ptr.thin_pointer.addr, allocSz, elemAl
    isplitr; · ipureintro
               refine ⟨by simpa [elemPlace_provenance] using halloc.1, ?_, ?_⟩
               · simp only [elemPlace_addr, Size.bytes]
                 have hsub0 : ∀ x y : Int, x + y - x = y := fun x y => by omega
                 rw [hsub0]
                 exact Int.mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg elemSz.raw)
               · have h1 := hhdr.1
                 have h2 := hhdr.2.1
                 have hcap_eq : cap = Int.ofNat cap.toNat := (Int.toNat_of_nonneg h2).symm
                 have hle' : Int.ofNat xsLen ≤ Int.ofNat cap.toNat := hcap_eq ▸ (h1 ▸ hle)
                 have hxs_le : xsLen ≤ cap.toNat := Int.ofNat_le.mp hle'
                 have hle_nat : i + 1 ≤ cap.toNat := by omega
                 have hmul_le : (i + 1) * elemSz.bytesNat ≤ cap.toNat * elemSz.bytesNat :=
                   Nat.mul_le_mul_right elemSz.bytesNat hle_nat
                 have hsub0 : ∀ x y : Int, x + y - x = y := fun x y => by omega
                 have heq1 : (elemPlace ptr elemSz i).ptr.thin_pointer.addr - ptr.thin_pointer.addr + elemSz.bytes =
                     Int.ofNat ((i + 1) * elemSz.bytesNat) := by
                   simp only [elemPlace_addr, Size.bytes, Size.bytesNat]
                   rw [hsub0]
                   simp only [Nat.succ_mul, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
                 have hasz_eq : allocSz.raw = cap.toNat * elemSz.bytesNat := halloc.2.1
                 rw [heq1, Size.bytes, hasz_eq]; exact Int.ofNat_le.mpr hmul_le
    · iexact Hi

private theorem elemPlace_pos_and_end_inBounds_of_vecAlloc {elemSz : Size} {elemAl : Align}
    {ptr : MrPtr} {cap len : Int} {xsLen i : Nat} {aid : AllocId} {allocSz : Size}
    (hhdr : VecHeaderPure T elemAl ptr cap len xsLen)
    (hal : VecAllocPure T elemSz elemAl ptr cap aid allocSz)
    (hle : len ≤ cap) (hi : i < xsLen) :
    0 < (elemPlace ptr elemSz i).ptr.thin_pointer.addr ∧
    SpecInt.inBounds ((elemPlace ptr elemSz i).ptr.thin_pointer.addr + elemSz.bytes)
      .Unsigned (Target.ptrSize T) = true := by
  have hpos_i : 0 < (elemPlace ptr elemSz i).ptr.thin_pointer.addr := by
    simp only [elemPlace_addr]
    exact Int.add_pos_of_pos_of_nonneg hhdr.2.2.2.2.1
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  refine ⟨hpos_i, ?_⟩
  have hle' : Int.ofNat xsLen ≤ cap := hhdr.1 ▸ hle
  have hxs_le : xsLen ≤ cap.toNat :=
    Int.ofNat_le.mp (by simpa [Int.toNat_of_nonneg hhdr.2.1] using hle')
  have hmul : (i + 1) * elemSz.bytesNat ≤ cap.toNat * elemSz.bytesNat :=
    Nat.mul_le_mul_right elemSz.bytesNat (by omega)
  have hmul_le : Int.ofNat (i + 1) * elemSz.bytes ≤ allocSz.bytes := by
    have hlhs : Int.ofNat (i + 1) * elemSz.bytes = Int.ofNat ((i + 1) * elemSz.bytesNat) := by
      simp [Size.bytes, Size.bytesNat, Int.natCast_mul]
    have hasz_eq : allocSz.raw = cap.toNat * elemSz.bytesNat := hal.2.1
    rw [hlhs, Size.bytes, hasz_eq]; exact Int.ofNat_le.mpr hmul
  have hnn : 0 ≤ (elemPlace ptr elemSz i).ptr.thin_pointer.addr + elemSz.bytes :=
    Int.add_nonneg (Int.le_of_lt hpos_i) (Int.natCast_nonneg _)
  have hle_end : (elemPlace ptr elemSz i).ptr.thin_pointer.addr + elemSz.bytes ≤
      ptr.thin_pointer.addr + allocSz.bytes := by
    simp only [elemPlace_addr]
    have heq : ptr.thin_pointer.addr + Int.ofNat i * elemSz.bytes + elemSz.bytes =
        ptr.thin_pointer.addr + Int.ofNat (i + 1) * elemSz.bytes := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_assoc]
    rw [heq]; exact Int.add_le_add_left hmul_le _
  exact specInt_inBounds_unsigned_le hnn hle_end hal.2.2.2

/-- Focused shared index accessor over `vecShrRel`, returning `H_T.shrHiPlace` + automatic
    `live_place_inbounds` + element end-address `SpecInt.inBounds` + zero-step restoration wand. -/
theorem vecShrRel_index_focus (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) {i : Nat} (hi : i < xs.length) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (hiw : i < ws.length),
        (let p_elem := elemPlace ptr elemSz i
        iprop(⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧ len ≤ cap ∧
          0 < p_elem.ptr.thin_pointer.addr ∧
          SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        H_T.shrHiPlace γt q p_elem (xs[i]'hi) (ws[i]'hiw).2 (ws[i]'hiw).1 ∗
        live_place_inbounds T p_elem elemSz ∗
        (H_T.shrHiPlace γt q p_elem (xs[i]'hi) (ws[i]'hiw).2 (ws[i]'hiw).1 -∗
          vecShrRel H_T elemSz elemAl γt q xs ws u))) := by
  unfold vecShrRel
  cases hex : extractVecFields? u with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %hxs, _⟩; subst hxs; simp at hi
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%hp, %hwlen⟩, %hle, %aid, %allocSz, %hal, #Hi, Hun, Hlist⟩
      have hiw : i < ws.length := hwlen ▸ hi
      have hiz : i < (xs.zip ws).length := by simp [List.length_zip, hwlen, hi]
      have hgetz : (xs.zip ws)[i]? = some (xs[i]'hi, ws[i]'hiw) := by
        rw [List.getElem?_eq_getElem hiz, List.getElem_zip]
      icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hgetz) $$ Hlist with ⟨Hi_elem, Hclose⟩
      ihave #Hinb := elemPlace_inbounds_of_vecAlloc (T := T) (GF := GF) hp hal hle hi $$ Hi
      obtain ⟨hpos_i, hinb_i⟩ := elemPlace_pos_and_end_inBounds_of_vecAlloc hp hal hle hi
      iexists ptr, cap, len, hiw
      isplitr; · ipureintro; exact ⟨rfl, hp, hwlen, hle, hpos_i, hinb_i⟩
      isplitl [Hi_elem]; · iexact Hi_elem
      isplitr; · iexact Hinb
      iintro Hi_elem'
      isplitr; · { ipureintro; exact ⟨hp, hwlen⟩ }; isplitr; · { ipureintro; exact hle }
      iexists aid, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
      isplitl [Hun]; · iexact Hun
      let p_i := (xs[i]'hi, ws[i]'hiw)
      ihave Hlist' := Hclose $$ %p_i Hi_elem'
      iapply (show ([∗list] k ↦ z ∈ (xs.zip ws).set i p_i,
            H_T.shrHiPlace γt q (elemPlace ptr elemSz k) z.1 z.2.2 z.2.1) ⊢@{IProp GF}
          ([∗list] k ↦ z ∈ xs.zip ws,
            H_T.shrHiPlace γt q (elemPlace ptr elemSz k) z.1 z.2.2 z.2.1) from by
        have hself : (xs.zip ws).set i p_i = xs.zip ws := by
          simpa [p_i, List.getElem_zip] using List.set_getElem_self hiz
        rw [hself])
      iexact Hlist'

/-- Focused mutable index accessor over `vecOwnRel`, returning `H_T.ownHiPlace` + automatic
    `live_place_inbounds` + element end-address `SpecInt.inBounds` + polymorphic `xs.set i a'` restoration wand. -/
theorem vecOwnRel_index_focus (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal)
    {i : Nat} (hi : i < xs.length) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (v_i : LLBCVal),
        (let p_elem := elemPlace ptr elemSz i
        iprop(⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧ len ≤ cap ∧
          0 < p_elem.ptr.thin_pointer.addr ∧
          SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
        H_T.ownHiPlace γt p_elem (xs[i]'hi) v_i ∗
        live_place_inbounds T p_elem elemSz ∗
        (∀ (a' : H_T.HiTy) (v_i' : LLBCVal),
          H_T.ownHiPlace γt p_elem a' v_i' -∗
          vecOwnRel H_T elemSz elemAl γt (xs.set i a') v))) := by
  unfold vecOwnRel
  cases extractVecFields? v with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %hxs⟩; subst hxs; simp at hi
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hp, %hle, %aid, %allocSz, %hal, #Hi, Hun, Helems⟩
      icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) (List.getElem?_eq_getElem hi)) $$ Helems with
        ⟨⟨%v_i, Hi_elem⟩, Hclose⟩
      ihave #Hinb := elemPlace_inbounds_of_vecAlloc (T := T) (GF := GF) hp hal hle hi $$ Hi
      obtain ⟨hpos_i, hinb_i⟩ := elemPlace_pos_and_end_inBounds_of_vecAlloc hp hal hle hi
      iexists ptr, cap, len, v_i
      isplitr; · ipureintro; exact ⟨rfl, hp, hle, hpos_i, hinb_i⟩
      isplitl [Hi_elem]; · iexact Hi_elem
      isplitr; · iexact Hinb
      iintro %a' %v_i' Hi_elem'
      isplitr; · ipureintro; exact ⟨by simpa [List.length_set] using hp.1, hp.2⟩
      isplitr; · ipureintro; exact hle
      iexists aid, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
      isplitl [Hun]; · { simp only [List.length_set]; iexact Hun }
      iapply Hclose $$ %a'; iexists v_i'; iexact Hi_elem'

/-- For any sized `H_T`, `H_T.ownHiPlace` deinitializes to `live_place_pts_uninit` (`[Target T]`). -/
theorem vecDrop_hiTyRel_ownHiPlace_to_uninit (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (a : H_T.HiTy) (v : LLBCVal) :
    H_T.ownHiPlace γt p a v ⊢@{IProp GF}
      live_place_pts_uninit T pc.env p (.own 1) H_T.semInterp.resolvedTy.ty := by
  iintro Hhi
  icases H_T.hi_load_val_hiPlace γt p a v hsized $$ Hhi with ⟨%mv, Hpts, _, _⟩
  iapply live_place_pts_to_uninit pc.env p (.own 1) mv H_T.semInterp.resolvedTy.ty $$ Hpts

private theorem vecDrop_ownHiPlaces_recombine_uninit (H_T : HiTyRel T GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (ptr : MrPtr) (aid : AllocId) (allocSz : Size) (cap : Nat)
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    ∀ (k : Nat) (xs : List H_T.HiTy),
      k + xs.length ≤ cap →
      alloc_info (T := T) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ∗
        liveSlicePtsUninit (T := T) aid ⟨(k + xs.length) * elemSz.bytesNat⟩ (.own 1)
          ((cap - (k + xs.length)) * elemSz.bytesNat)
        ⊢@{IProp GF}
        liveSlicePtsUninit (T := T) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
          ((cap - k) * elemSz.bytesNat)
  | k, [], _hle => by
    simp only [List.length_nil, Nat.add_zero]
    iintro ⟨_, _, Hun⟩; iexact Hun
  | k, x :: xs, hle => by
    have hshift : ([∗list] i ↦ y ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + (i + 1))) y v_i) : IProp GF) =
        ([∗list] i ↦ y ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz ((k + 1) + i)) y v_i)) := by
      apply BigSepL.bigSepL_eq; intro i y _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hlen_succ : (k + 1) + xs.length = k + (x :: xs).length := by simp; omega
    have hle' : (k + 1) + xs.length ≤ cap := by rw [hlen_succ]; exact hle
    rw [BigSepL.bigSepL_cons.to_eq, hshift, ← hlen_succ]
    iintro ⟨#Hi, ⟨⟨%v0, H0⟩, Hrest⟩, Hun⟩
    have ih := vecDrop_ownHiPlaces_recombine_uninit H_T hsized elemSz elemAl hlay γt ptr aid allocSz cap hprov (k + 1) xs hle'
    ihave Hun_tl := ih $$ [Hrest Hun]
    · isplitr; · iexact Hi
      iframe Hrest Hun
    have h0eq : elemPlace ptr elemSz (k + 0) = elemPlace ptr elemSz k := by simp
    ihave Hun0_raw := vecDrop_hiTyRel_ownHiPlace_to_uninit H_T hsized γt (elemPlace ptr elemSz (k + 0)) x v0 $$ H0
    ihave Hun0 : liveSlicePtsUninit (T := T) aid ⟨k * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat $$ [Hun0_raw]
    · iapply (vecDrop_elem_uninit_to_liveSlicePtsUninit (T := T) (GF := GF) pc.env ptr H_T.semInterp.resolvedTy.ty
        elemSz elemAl aid allocSz k hlay hprov)
      isplitr; · iexact Hi
      rw [← h0eq]; iexact Hun0_raw
    have hsum : elemSz.bytesNat + (cap - (k + 1)) * elemSz.bytesNat = (cap - k) * elemSz.bytesNat := by
      have h1 : 1 + (cap - (k + 1)) = cap - k := by omega
      calc elemSz.bytesNat + (cap - (k + 1)) * elemSz.bytesNat
          = 1 * elemSz.bytesNat + (cap - (k + 1)) * elemSz.bytesNat := by rw [Nat.one_mul]
        _ = (1 + (cap - (k + 1))) * elemSz.bytesNat := by rw [← Nat.add_mul]
        _ = (cap - k) * elemSz.bytesNat := by rw [h1]
    have hoff : (⟨(⟨k * elemSz.bytesNat⟩ : Offset).bytesNat + elemSz.bytesNat⟩ : Offset) =
        ⟨(k + 1) * elemSz.bytesNat⟩ := by
      simp [Size.bytesNat, Nat.succ_mul]
    rw [← hsum]
    iapply (liveSlicePtsUninit_split_at (T := T) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
      elemSz.bytesNat ((cap - (k + 1)) * elemSz.bytesNat)).mpr
    isplitl [Hun0]; · iexact Hun0
    rw [hoff]; iexact Hun_tl

/-- **Layer-2 `[HiPureDrop H_T]` `Vec::drop_glue` Step**: unpacks `(vecHiTyRelWithSem ...).ownHiPlace`
    and `wpWith ... (vecDropItree H_T xs) Ψ` into `live_place_pts` on `p_v`, `Ψ ()`, and either:
    - empty/ZST (`elemSz = 0 ∨ cap = 0`), needing zero `__rust_dealloc` calls, OR
    - non-ZST `0 < cap`, exposing `stackSlotTok T aid .Heap ... ∗ live_place_pts_uninit T pc.env ... (bufTyOf cap.toNat)`. -/
theorem vecDrop_pureDrop_step
    (H_T : HiTyRel T GF Eff pc) [hd : HiPureDrop H_T]
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hsized_vec : vecSem.resolvedTy.pointee.layout.isSized = true)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal)
    (Ψ : Unit → IProp GF)
    (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c →
      (bufTyOf c).layout? T = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl)) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
      wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ ⊢@{IProp GF}
      |={⊤}=> ∃ (mv_vec : MrValue),
        live_place_pts T pc.env p_v (.own 1) mv_vec vecSem.resolvedTy.ty ∗
        val_valid T pc.env mv_vec vecSem.resolvedTy.ty ∗
        Ψ () ∗
        ((⌜elemSz.bytesNat = 0⌝ ∗ emp) ∨
          (∃ (v_vec' : LLBCVal) (ptr : MrPtr) (cap len : Int),
            ⌜extractVecFields? v_vec' = some (ptr, cap, len) ∧
              VecHeaderPure T elemAl ptr cap len xs.length ∧ elemSz.bytesNat ≠ 0 ∧ cap = 0⌝) ∨
          (∃ (v_vec' : LLBCVal) (ptr : MrPtr) (cap len : Int) (aid : AllocId) (allocSz : Size),
            ⌜extractVecFields? v_vec' = some (ptr, cap, len) ∧
              VecHeaderPure T elemAl ptr cap len xs.length ∧
              VecAllocPure T elemSz elemAl ptr cap aid allocSz ∧
              elemSz.bytesNat ≠ 0 ∧ 0 < cap ∧ 0 < allocSz.bytesNat⌝ ∗
            stackSlotTok T aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            live_place_pts_uninit T pc.env { ptr := ptr.thin_pointer.widen none, aligned := true }
              (.own 1) (bufTyOf cap.toNat))) := by
  iintro ⟨Hhi, Hwp⟩
  icases (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hi_load_val_hiPlace γt p_v xs v_vec
      (by simp [vecHiTyRelWithSem, mkNoSafePtrHiTyRel]; exact hsized_vec) $$ Hhi with
    ⟨%mv_vec, Hpts_v, #Hv_v, Hhi_val⟩
  dsimp only [vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  icases Hhi_val with ⟨%v_vec', _, _, Hown⟩
  imod (show wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ ⊢@{IProp GF} |={⊤}=> Ψ () by
    rw [vecDropItree_pureDrop H_T xs, wpWith_pure]) $$ Hwp with Hψ
  imodintro
  iexists mv_vec
  isplitl [Hpts_v]; · iexact Hpts_v
  isplitr; · iexact Hv_v
  isplitl [Hψ]; · iexact Hψ
  by_cases hz : elemSz.bytesNat = 0
  · ileft; isplitr; · { ipureintro; exact hz }; itrivial
  · iright
    unfold vecOwnRel
    cases hex : extractVecFields? v_vec' with
    | none => iexfalso; iapply Hown
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩; dsimp only
      simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : cap == 0
      · simp only [hcap, ↓reduceIte]
        ileft
        icases Hown with ⟨%hhdr, _, _⟩
        iexists v_vec', ptr, cap, len; ipureintro; exact ⟨hex, hhdr, hz, beq_iff_eq.mp hcap⟩
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        iright
        icases Hown with ⟨%hhdr, %hle, %aid, %allocSz, %halloc, #Hi, Hun, Helems⟩
        have hcap_nz : cap ≠ 0 := fun h => by simp [h] at hcap
        have hcap_pos : 0 < cap := Int.lt_iff_le_and_ne.mpr ⟨hhdr.2.1, hcap_nz.symm⟩
        have hcap_nat_pos : 0 < cap.toNat := by omega
        have hasz_pos : 0 < allocSz.bytesNat := by
          rw [halloc.2.1]; exact Nat.mul_pos hcap_nat_pos (Nat.pos_of_ne_zero hz)
        have hasz_eq : allocSz = ⟨cap.toNat * elemSz.bytesNat⟩ := by
          cases allocSz with | mk r =>
          have hr : r = cap.toNat * elemSz.bytesNat := halloc.2.1; subst hr; rfl
        have hbuf' : (bufTyOf cap.toNat).layout? T = some (.Sized allocSz elemAl) := by
          rw [hasz_eq]; exact hbufLay cap.toNat hcap_nat_pos
        have hle_cap : 0 + xs.length ≤ cap.toNat := by
          have h1 := hhdr.1; have h2 := hhdr.2.1
          simp only [Int.ofNat_eq_natCast] at h1 h2 hle; omega
        have hshift : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
              H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i) : IProp GF) =
            ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
              H_T.ownHiPlace γt (elemPlace ptr elemSz (0 + i)) x_i v_i)) := by
          apply BigSepL.bigSepL_eq; intro i x _; simp
        have hoff0 : (⟨(0 + xs.length) * elemSz.bytesNat⟩ : Offset) = ⟨xs.length * elemSz.bytesNat⟩ := by simp
        have hsub0 : (cap.toNat - (0 + xs.length)) * elemSz.bytesNat = (cap.toNat - xs.length) * elemSz.bytesNat := by simp
        have hoff_z : (⟨0 * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by simp [Size.ZERO]
        have hlen_z : (cap.toNat - 0) * elemSz.bytesNat = allocSz.bytesNat := by
          simpa [Nat.sub_zero] using halloc.2.1.symm
        ihave Hun_all := (vecDrop_ownHiPlaces_recombine_uninit H_T hsized elemSz elemAl hlay
          γt ptr aid allocSz cap.toNat halloc.1 0 xs hle_cap) $$ [Helems Hun]
        · isplitr; · iexact Hi
          isplitl [Helems]; · rw [← hshift]; iexact Helems
          rw [hoff0, hsub0]; iexact Hun
        iexists v_vec', ptr, cap, len, aid, allocSz
        isplitr; · ipureintro; exact ⟨hex, hhdr, halloc, hz, hcap_pos, hasz_pos⟩
        iapply (vecDrop_liveSlicePtsUninit_to_heap_alloc pc.env aid ptr.thin_pointer allocSz elemAl
          (bufTyOf cap.toNat) halloc.1 hbuf' hhdr.2.2.2.2.2.2.2 hasz_pos)
        isplitr; · iexact Hi
        rw [← hoff_z, ← hlen_z]; iexact Hun_all

/-- Inductive element-destructor loop bridge for arbitrary non-pure-drop `H_T`:
    sequentially discharges `vecDropItree H_T xs` element-by-element via `hElemDrop` across
    `k .. k + xs.length - 1`, accumulating `H_T.deinitPlace (elemPlace ptr elemSz i)` and `Ψ ()`. -/
theorem vecDrop_elemLoop_step
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (ptr : MrPtr)
    (hElemDrop : ∀ (p_el : MrPlace) (x : H_T.HiTy) (v_el : LLBCVal) (Φ : Unit → IProp GF),
      H_T.ownHiPlace γt p_el x v_el ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x) Φ ⊢@{IProp GF}
        |={⊤}=>
          H_T.deinitPlace p_el ∗ NaPool γt (↑unsyncN) ∗ Φ ()) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (Ψ : Unit → IProp GF),
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ ⊢@{IProp GF}
        |={⊤}=>
          ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz (k + i))) ∗
          NaPool γt (↑unsyncN) ∗ Ψ ()
  | k, [], Ψ => by
    rw [BigSepL.bigSepL_nil.to_eq, List.length_nil, List.range_zero, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool, Hwp⟩
    imod (show wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T []) Ψ ⊢@{IProp GF} |={⊤}=> Ψ () by
      rw [vecDropItree_nil, wpWith_pure]) $$ Hwp with Hψ
    imodintro; isplitr; · itrivial
    iframe Hpool Hψ
  | k, x :: xs, Ψ => by
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_pop_elemPlace_shift_succ
        (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i)) ptr elemSz k xs]
    iintro ⟨⟨⟨%v0, H0⟩, Hrest⟩, Hpool, Hwp⟩
    have hstep0 := hElemDrop (elemPlace ptr elemSz (k + 0)) x v0
      (fun () => wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ)
    have hwp_eq : wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T (x :: xs)) Ψ =
        wpWith (MSpecs γt) ⊤ TermPost (H_T.dropItree x)
          (fun () => wpWith (MSpecs γt) ⊤ TermPost (vecDropItree H_T xs) Ψ) := by
      rw [vecDropItree_cons, wpWith_bind_eq]
    rw [hwp_eq]
    imod hstep0 $$ [H0 Hpool Hwp] with ⟨Hde0, Hpool1, Hwp_rest⟩
    · iframe H0 Hpool Hwp
    imod (vecDrop_elemLoop_step H_T elemSz MSpecs TermPost γt ptr hElemDrop (k + 1) xs Ψ) $$
      [Hrest Hpool1 Hwp_rest] with ⟨Hde_rest, Hpool2, Hψ⟩
    · iframe Hrest Hpool1 Hwp_rest
    imodintro
    have hrange : List.range (x :: xs).length = 0 :: List.map Nat.succ (List.range xs.length) := by
      simp only [List.length_cons]; exact List.range_succ_eq_map
    have hshift : ([∗list] i ∈ List.map Nat.succ (List.range xs.length),
          H_T.deinitPlace (elemPlace ptr elemSz (k + i)) : IProp GF) =
        ([∗list] i ∈ List.range xs.length, H_T.deinitPlace (elemPlace ptr elemSz ((k + 1) + i))) := by
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_eq; intro _ i _; rw [show k + Nat.succ i = k + 1 + i by omega]
    isplitl [Hde0 Hde_rest]
    · rw [hrange, BigSepL.bigSepL_cons.to_eq, hshift]; iframe Hde0 Hde_rest
    · iframe Hpool2 Hψ

end ZstAndPopAlgebra

end Layer2PopIndexDropAlgebra

/-! ## Section 3: `Vec::pop`, `Index<usize>`, & `IndexMut<usize>` `LFnSpec`s & `lfn_spec` Proofs -/

section VecPopAndIndexSpecs

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ### 3.1 `VecDerefBridge`, `Option<T>` Adapter, & `Vec::pop` (`vecPopSpec`) -/

/-- Check-deref bridge for `&Vec<T>` / `&mut Vec<T>` / `*const Vec<T>` / `*mut Vec<T>` arguments
    passed to MiniRust `.InPlace (.Local ...)` calls. Automatically discharged for both raw
    pointers (`safePointee = none`) and `X86_64` canonical safe references. -/
structure VecDerefBridge (H_vec : HiTyRel T GF Eff pc) (callerPtrTy : PtrType)
    (vecSize : Size) : Prop where
  deref_own : ∀ {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId}
    {γt : LLBCThreadId} {p_v : MrPlace} {xs : H_vec.HiTy} {v_vec : LLBCVal},
    p_v.ptr.metadata = none →
    H_vec.ownHiPlace γt p_v xs v_vec ∗ live_place_inbounds T p_v vecSize ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () =>
          iprop(H_vec.ownHiPlace γt p_v xs v_vec ∗ live_place_inbounds T p_v vecSize) }}
  deref_shr : ∀ {SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF}
    {tid : ThreadId}
    {γt : LLBCThreadId} {q : Qp} {p_v : MrPlace} {xs : H_vec.HiTy} {w : H_vec.ShrWit} {u_vec : LLBCVal},
    p_v.ptr.metadata = none →
    H_vec.shrHiPlace γt q p_v xs w u_vec ∗ live_place_inbounds T p_v vecSize ⊢@{IProp GF}
      WPi (embedLangStep tid (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run) @>
        langH T SpawnOblig NoErrPost; ⊤ {{ fun () =>
          iprop(H_vec.shrHiPlace γt q p_v xs w u_vec ∗ live_place_inbounds T p_v vecSize) }}

theorem vecDerefBridge_of_raw (H_vec : HiTyRel T GF Eff pc) (callerPtrTy : PtrType) (vecSize : Size)
    (hsafe : callerPtrTy.safePointee = none) :
    VecDerefBridge H_vec callerPtrTy vecSize where
  deref_own := by
    intro SpawnOblig tid γt p_v xs v_vec _hmeta
    have hrun : (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run = .ret (.ok ()) := by
      unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang
      rw [hsafe]; rfl
    iintro H; rw [hrun, embedLangStep_ret_ok]; iapply wpi_pure; iexact H
  deref_shr := by
    intro SpawnOblig tid γt q p_v xs w u_vec _hmeta
    have hrun : (pc.env.checkValueDerefLang (.Ptr p_v.ptr) (.Ptr callerPtrTy)).run = .ret (.ok ()) := by
      unfold GlobalEnv.checkValueDerefLang GlobalEnv.checkPtrDerefLang
      rw [hsafe]; rfl
    iintro H; rw [hrun, embedLangStep_ret_ok]; iapply wpi_pure; iexact H

/-- Layer-2 `Option<T>` adapter for `Vec::pop` connecting `Option H_T.HiTy` to any
    Layer-2 `H_opt : HiTyRel` (e.g. `enumHiTyRelWithSem` on Charon's `core::option::Option<T>`). -/
structure VecPopOptionSpec (H_T H_opt : HiTyRel T GF Eff pc) : Type where
  toOpt : Option H_T.HiTy → H_opt.HiTy
  mkNone : MrValue
  mkSome : MrValue → MrValue
  hmk : H_opt.semInterp.resolvedTy.pointee.layout.metaKind = .None
  hwf : H_opt.semInterp.resolvedTy.ty.Wf T pc.env.prog
  none_valid : ⊢@{IProp GF} val_valid T pc.env mkNone H_opt.semInterp.resolvedTy.ty
  none_hiOwnVal : ∀ γt, ⊢@{IProp GF} H_opt.hiOwnVal γt (toOpt none) mkNone
  some_valid : ∀ mv_x : MrValue,
    val_valid T pc.env mv_x H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
      val_valid T pc.env (mkSome mv_x) H_opt.semInterp.resolvedTy.ty
  some_hiOwnVal : ∀ γt (x : H_T.HiTy) (mv_x : MrValue),
    val_valid T pc.env mv_x H_T.semInterp.resolvedTy.ty ∗
    H_T.hiOwnVal γt x mv_x ⊢@{IProp GF}
      H_opt.hiOwnVal γt (toOpt (some x)) (mkSome mv_x)

/-- Construct a `VecPopOptionSpec` from a 2-variant `enumHiTyRelWithSem` (`noneVar`, `someVar`). -/
noncomputable def vecPopOptionSpec_of_enum
    (H_T : HiTyRel T GF Eff pc)
    (noneVar someVar : EnumVariantHiSpec T GF Eff pc)
    (enumSem : SemTyInterp T GF pc)
    (br : EnumSemBridge pc [noneVar, someVar] enumSem)
    (hmk : enumSem.resolvedTy.pointee.layout.metaKind = .None)
    (hnone_empty : noneVar.fields = .nil)
    (hsome_single : someVar.fields = .cons H_T .nil)
    (hnone_val : ⊢@{IProp GF} val_valid T pc.env (.Variant noneVar.disc (.Tuple [])) enumSem.resolvedTy.ty)
    (hsome_val : ∀ mv_x : MrValue,
      val_valid T pc.env mv_x H_T.semInterp.resolvedTy.ty ⊢@{IProp GF}
        val_valid T pc.env (.Variant someVar.disc (.Tuple [mv_x])) enumSem.resolvedTy.ty) :
    VecPopOptionSpec H_T (enumHiTyRelWithSem [noneVar, someVar] (by simp) enumSem br) where
  toOpt
    | none => ⟨⟨0, by simp⟩, cast (by change Unit = noneVar.fields.HiTy; rw [hnone_empty]) ()⟩
    | some x => ⟨⟨1, by simp⟩, cast (by change (H_T.HiTy × Unit) = someVar.fields.HiTy; rw [hsome_single]) (x, ())⟩
  mkNone := .Variant noneVar.disc (.Tuple [])
  mkSome mv := .Variant someVar.disc (.Tuple [mv])
  hmk := hmk
  hwf := enumSem.tyWf.ty_wf
  none_valid := hnone_val
  none_hiOwnVal γt := by
    dsimp only [enumHiTyRelWithSem, enumHiOwnVal]
    change ⊢@{IProp GF} if noneVar.disc == noneVar.disc then
      noneVar.fields.hiOwnValList γt
        (cast (by change Unit = noneVar.fields.HiTy; rw [hnone_empty]) ()) [] else iprop(⌜False⌝)
    simp only [beq_self_eq_true, ↓reduceIte]
    have hgen : ∀ (f : FieldHiList T GF Eff pc) (hf : f = .nil),
        ⊢@{IProp GF} f.hiOwnValList γt (cast (by rw [hf]) ()) [] := by
      intro f hf; subst hf; change ⊢@{IProp GF} emp; itrivial
    exact hgen noneVar.fields hnone_empty
  some_valid := hsome_val
  some_hiOwnVal γt x mv_x := by
    dsimp only [enumHiTyRelWithSem, enumHiOwnVal]
    change (val_valid T pc.env mv_x H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x mv_x) ⊢@{IProp GF}
      if someVar.disc == someVar.disc then
        someVar.fields.hiOwnValList γt
          (cast (by change (H_T.HiTy × Unit) = someVar.fields.HiTy; rw [hsome_single]) (x, ())) [mv_x]
      else iprop(⌜False⌝)
    simp only [beq_self_eq_true, ↓reduceIte]
    have hgen : ∀ (f : FieldHiList T GF Eff pc) (hf : f = .cons H_T .nil),
        (val_valid T pc.env mv_x H_T.semInterp.resolvedTy.ty ∗ H_T.hiOwnVal γt x mv_x) ⊢@{IProp GF}
          f.hiOwnValList γt (cast (by rw [hf]) (x, ())) [mv_x] := by
      intro f hf; subst hf
      iintro ⟨_, Hhi⟩
      dsimp only [FieldHiList.hiOwnValList]
      simp only [cast_eq]
      isplitl [Hhi]; · iexact Hhi
      itrivial
    exact hgen someVar.fields hsome_single

/-- High-level `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec<T, Global>::pop(&mut self) -> Option<T>`
    over `vecHiTyRelWithSem`, coupled to `vec_pop_itree xs`. -/
noncomputable def vecPopSpec
    (H_T H_opt : HiTyRel T GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp T GF pc)
    (br : VecSemBridge pc vecSem) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy)
    (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(∃ v_vec : LLBCVal,
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v vecSize ∗
    NaPool γt (↑unsyncN) ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree xs) Ψ)
  Post γt rv := iprop(∃ (res : Option H_T.HiTy) (xs' : List H_T.HiTy) (v_vec' : LLBCVal),
    H_opt.hiOwnVal γt (optSpec.toOpt res) rv ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs' v_vec' ∗
    live_place_inbounds T p_v vecSize ∗
    NaPool γt (↑unsyncN) ∗
    Ψ (res, xs'))

theorem vecPopSpec_mono
    (H_T H_opt : HiTyRel T GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp T GF pc)
    (br : VecSemBridge pc vecSem) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy)
    (Ψ₁ Ψ₂ : Option H_T.HiTy × List H_T.HiTy → IProp GF)
    (hback : ∀ r, Ψ₂ r ⊢@{IProp GF} Ψ₁ r) (hfwd : ∀ r, Ψ₁ r ⊢@{IProp GF} Ψ₂ r) :
    lfn_spec pc TermPost func (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs Ψ₁)
      ⊢@{IProp GF}
    lfn_spec pc TermPost func (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecPopSpec
    iintro ⟨%v_vec, %ha, Hhi, #Hinb, Hpool, Hwp⟩
    iexists v_vec; isplitr; · ipureintro; exact ha
    iframe Hhi Hinb Hpool
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %r Hr; iapply hback; iexact Hr
  · intro γt rv; iunfold vecPopSpec
    iintro ⟨%res, %xs', %v_vec', Hopt, Hhi, #Hinb, Hpool, Hψ⟩
    iexists res, xs', v_vec'
    iframe Hopt Hhi Hinb Hpool
    iapply hfwd; iexact Hψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 empty `vec_pop_itree []` view-shift producing `Option::None` and preserving `ownHiPlace`. -/
theorem vecPop_empty_step
    (H_T H_opt : HiTyRel T GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp T GF pc)
    (br : VecSemBridge pc vecSem) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_v : MrPlace) (v_vec : LLBCVal)
    (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v [] v_vec ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree ([] : List H_T.HiTy)) Ψ ⊢@{IProp GF}
      |={⊤}=>
        H_opt.hiOwnVal γt (optSpec.toOpt none) optSpec.mkNone ∗
        val_valid T pc.env optSpec.mkNone H_opt.semInterp.resolvedTy.ty ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v [] v_vec ∗
        Ψ (none, []) := by
  iintro ⟨Hhi, Hwp⟩
  imod (show wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) ([] : List H_T.HiTy)) Ψ ⊢@{IProp GF}
      |={⊤}=> Ψ (none, []) by rw [vec_pop_itree_nil, wpWith_pure]) $$ Hwp with Hψ
  imodintro
  ihave Hn := optSpec.none_hiOwnVal γt
  ihave #Hv := optSpec.none_valid
  iframe Hn Hv Hhi Hψ

private theorem vecPop_nodup_get_ne {α : Type} : ∀ {xs : List α}, xs.Nodup →
    ∀ (i j : Nat) (hi : i < xs.length := by simp) (hj : j < xs.length := by simp) (_hij : i ≠ j := by decide),
    xs[i] ≠ xs[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => by
    have h1 := (List.nodup_cons.mp hnd).1
    intro heq; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => by
    have h1 := (List.nodup_cons.mp hnd).1
    intro heq; simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact h1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hij =>
    vecPop_nodup_get_ne (List.nodup_cons.mp hnd).2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

private theorem vecPop_step_opt_validate_goto
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (popAct : StackPopAction (BasicProvenance Unit))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (wb nxt : BbName) (stmts : List MiniRust.Statement)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit))
    (v : MrValue)
    (hbb : func.blocks.get wb = some ⟨stmts, .Goto nxt, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some p)
    (hwf : ty.Wf T env.prog) (hno : ty.hasNoSafePtrs = true) :
    ▷ (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ func := func, locals := locals, stack_pop_action := popAct,
                                   next_block := nxt, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩],
          state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpts, Hk⟩
  rcases hstmts with rfl | rfl
  · iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]
    inext; iapply Hk $$ Hpts
  · iapply (live_wp_validate_local_noSafePtrs hwide)
    { exact hbb }; { rfl }; { rfl }; { exact hfty }; { exact hloc }; { exact hwf }; { exact hno }
    inext; isplitl [Hpts]; { iexact Hpts }
    iintro Hpts'
    iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]
    inext; iapply Hk $$ Hpts'

private theorem vecPop_step_opt_validate_goto_ptr
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T) (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (func : Function)
    (locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (popAct : StackPopAction (BasicProvenance Unit)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (wb nxt : BbName) (stmts : List MiniRust.Statement)
    (loc : LocalName) (ty : Ty) (p : ThinPointer (BasicProvenance Unit)) (v : MrValue) (D : IProp GF)
    (hbb : func.blocks.get wb = some ⟨stmts, .Goto nxt, .Regular⟩)
    (hstmts : stmts = [] ∨ stmts = [.Validate (.Local loc) false])
    (hfty : func.locals.get loc = some ty) (hloc : locals.get loc = some p) (hwf : ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang v ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }}) :
    ▷ (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty ∗ D ∗
      (live_place_pts T env { ptr := p.widen none, aligned := true } (.own 1) v ty -∗ D -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ func := func, locals := locals, stack_pop_action := popAct,
                                   next_block := nxt, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [⟨func, locals, popAct, wb, 0, ()⟩], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hpts, HD, Hk⟩
  rcases hstmts with rfl | rfl
  · iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]; inext; iapply Hk $$ Hpts HD
  · iapply (live_wp_validate_local_ptr hwide)
    { exact hbb }; { rfl }; { rfl }; { exact hfty }; { exact hloc }; { exact hwf }; { exact hd }
    inext; isplitl [Hpts]; { iexact Hpts }; isplitl [HD]; { iexact HD }
    iintro Hpts' HD'
    iapply live_wp_goto; { exact hbb }; { rfl }; { rfl }
    dsimp only [StackFrame.jumpToBlock]; inext; iapply Hk $$ Hpts' HD'

private theorem vecOps_cfg_adequacy {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (th : Thread (BasicMem T)) :
    cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) th ⊢@{IProp GF} threadWP env TermPost tid th := by
  unfold cfg_region_wp region_wp_of
  iintro H; iapply H; iintro %_ %_ _ Hf; iexfalso; iexact Hf

private theorem vecOps_enter_lfn_1
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (P : IProp GF) (b0 : BbName)
    (ret_ty arg1_ty : Ty) (ret_sz arg1_sz : Size) (ret_al arg1_al : Align)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (hf0 : func.locals.get (ln 0) = some ret_ty) (hf1 : func.locals.get (ln 1) = some arg1_ty)
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hlay1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (hbody : ∀ (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 : ThinPointer (BasicProvenance Unit)) (id0 id1 : AllocId) (v1 : MrValue) (ty1 : Ty),
      LiveLocals (ln 2) fr_locals [(ln 0, ret_ptr), (ln 1, p1)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) →
      □ P ∗ spec.Pre γt [(v1, ty1)] ∗ NaPool γt F ∗
        stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++
              [{ func := func, locals := fr_locals,
                 stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := b0, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up }) :
    □ P ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #HP; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  rcases hp with ⟨rfl, hret_ty, hfr_fn, hfr_pop, hfr_blk, hfr_stmt, hfr_ex, hperm, hlen1, hlen2, _⟩
  rw [hret, hf0] at hret_ty; cases hret_ty
  rcases args with _ | ⟨⟨v1, ty1⟩, _ | _⟩ <;> simp [hargs] at hlen1
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr ret_ty ret_sz ret_al hlay0 $$ Hret with
    ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args (ln 1) [] hargs p1 [] (v1, ty1) [] $$ Hargs with
    ⟨Ha1, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr (ln 1) p1 v1 ty1 arg1_ty arg1_sz arg1_al
      (by rw [hfr_fn]; exact hf1) hlay1 $$ Ha1 with
    ⟨%id1, %⟨hloc1, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  have hperm1 : List.Perm callee_fr.locals.entries [(ln 0, ret_ptr), (ln 1, p1)] := by
    simpa [hargs, hret] using hperm
  rw [hfr_fn, hret] at hloc0
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hlive : LiveLocals (ln 2) callee_fr.locals [(ln 0, ret_ptr), (ln 1, p1)] :=
    ⟨specMapSortedAbove_of_all_lt (ln 2) callee_fr.locals (fun p hmem => by
        have hp' := hperm1.mem_iff.mp hmem; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp'
        rcases hp' with rfl | rfl
        · exact (by decide : compare (ln 0) (ln 2) = .lt)
        · exact (by decide : compare (ln 1) (ln 2) = .lt)),
      hperm1, by simp [hne01], fun p hmem => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
        rcases hmem with rfl | rfl; exact hloc0; exact hloc1⟩
  let fr0 : StackFrame (BasicMem T) :=
    { func := func, locals := callee_fr.locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := b0, next_stmt := 0, extra := () }
  have hfr_eq : callee_fr = fr0 := by
    cases callee_fr; simp only at hfr_fn hfr_pop hfr_blk hfr_stmt hfr_ex
    subst hfr_fn hfr_pop hfr_ex; rw [hfr_blk, hstart, hfr_stmt]
  rw [hfr_eq]
  have heq_stack : callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] := by simp
  rw [heq_stack]
  iapply vecOps_cfg_adequacy
  iapply (hbody γt F tid callers caller_fr nb ub caller_ret_ptr up callee_fr.locals ret_ptr p1 id0 id1 v1 ty1
    hlive hprov0 hprov1)
  isplitl [HP]; · iexact HP
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hpool]; · iexact Hpool
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hun0]; · iexact Hun0
  isplitl [Htok1]; · iexact Htok1
  isplitl [Hp1]; · iexact Hp1
  isplitl [Hdst]; · iexact Hdst
  iintro %rv %cth %hjmp Hp Hpool' Hpts_c
  iapply Hcont $$ %rv %cth [] [Hp Hpool'] Hpts_c
  · ipureintro; exact hjmp
  · isplitl [Hp]; · iexact Hp
    iexact Hpool'

private theorem vecOps_enter_lfn_2
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF) (func : Function) (spec : LFnSpec GF)
    (P : IProp GF) (b0 : BbName)
    (ret_ty arg1_ty arg2_ty : Ty) (ret_sz arg1_sz arg2_sz : Size) (ret_al arg1_al arg2_al : Align)
    (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (hf0 : func.locals.get (ln 0) = some ret_ty) (hf1 : func.locals.get (ln 1) = some arg1_ty)
    (hf2 : func.locals.get (ln 2) = some arg2_ty)
    (hlay0 : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (hlay1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (hlay2 : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (hbody : ∀ (γt : LLBCThreadId) (F : CoPset) (tid : ThreadId)
      (callers : SpecList (StackFrame (BasicMem T))) (caller_fr : StackFrame (BasicMem T))
      (nb : BbName) (ub : Option BbName) (caller_ret_ptr : ThinPointer (BasicProvenance Unit))
      (up : SpecList (ThinPointer (BasicProvenance Unit)))
      (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 p2 : ThinPointer (BasicProvenance Unit)) (id0 id1 id2 : AllocId)
      (v1 v2 : MrValue) (ty1 ty2 : Ty),
      LiveLocals (ln 3) fr_locals [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) → p2.provenance = some (id2, ()) →
      □ P ∗ spec.Pre γt [(v1, ty1), (v2, ty2)] ∗ NaPool γt F ∗
        stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗
        live_place_pts T pc.env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        stackSlotTok T id2 .Stack p2.addr arg2_sz arg2_al ∗
        live_place_pts T pc.env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        live_place_pts_uninit T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th',
          ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
            Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          spec.Post γt ret_val -∗ NaPool γt F -∗
          live_place_pts T pc.env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          threadWP pc.env TermPost tid caller_th') ⊢@{IProp GF}
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++
              [{ func := func, locals := fr_locals,
                 stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := b0, next_stmt := 0, extra := () }],
            state := .Enabled, unwind_payloads := up }) :
    □ P ⊢@{IProp GF} lfn_spec pc TermPost func spec := by
  unfold lfn_spec lfn_wp live_fn_wp
  iintro #HP; imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  rcases hp with ⟨rfl, hret_ty, hfr_fn, hfr_pop, hfr_blk, hfr_stmt, hfr_ex, hperm, hlen1, hlen2, _⟩
  rw [hret, hf0] at hret_ty; cases hret_ty
  rcases args with _ | ⟨⟨v1, ty1⟩, _ | ⟨⟨v2, ty2⟩, _ | _⟩⟩ <;> simp [hargs] at hlen1
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  icases live_frame_ret_pts_unpack pc.env callee_fr ret_ptr ret_ty ret_sz ret_al hlay0 $$ Hret with
    ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons pc.env callee_fr func.args (ln 1) [ln 2] hargs p1 [p2] (v1, ty1) [(v2, ty2)] $$ Hargs with
    ⟨Ha1, Ha2r⟩
  icases live_frame_args_pts_cons pc.env callee_fr [ln 2] (ln 2) [] rfl p2 [] (v2, ty2) [] $$ Ha2r with ⟨Ha2, _⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr (ln 1) p1 v1 ty1 arg1_ty arg1_sz arg1_al
      (by rw [hfr_fn]; exact hf1) hlay1 $$ Ha1 with
    ⟨%id1, %⟨hloc1, _, hprov1, _, _, _⟩, Htok1, Hp1⟩
  icases live_frame_arg_pts_unpack pc.env callee_fr (ln 2) p2 v2 ty2 arg2_ty arg2_sz arg2_al
      (by rw [hfr_fn]; exact hf2) hlay2 $$ Ha2 with
    ⟨%id2, %⟨hloc2, _, hprov2, _, _, _⟩, Htok2, Hp2⟩
  have hperm2 : List.Perm callee_fr.locals.entries [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)] := by
    simpa [hargs, hret] using hperm
  rw [hfr_fn, hret] at hloc0
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ ln 2 := by decide
  have hne12 : ln 1 ≠ ln 2 := by decide
  have hlive : LiveLocals (ln 3) callee_fr.locals [(ln 0, ret_ptr), (ln 1, p1), (ln 2, p2)] :=
    ⟨specMapSortedAbove_of_all_lt (ln 3) callee_fr.locals (fun p hmem => by
        have hp' := hperm2.mem_iff.mp hmem; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact (by decide : compare (ln 0) (ln 3) = .lt)
        · exact (by decide : compare (ln 1) (ln 3) = .lt)
        · exact (by decide : compare (ln 2) (ln 3) = .lt)),
      hperm2, by simp [hne01, hne02, hne12], fun p hmem => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
        rcases hmem with rfl | rfl | rfl; exact hloc0; exact hloc1; exact hloc2⟩
  let fr0 : StackFrame (BasicMem T) :=
    { func := func, locals := callee_fr.locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
      next_block := b0, next_stmt := 0, extra := () }
  have hfr_eq : callee_fr = fr0 := by
    cases callee_fr; simp only at hfr_fn hfr_pop hfr_blk hfr_stmt hfr_ex
    subst hfr_fn hfr_pop hfr_ex; rw [hfr_blk, hstart, hfr_stmt]
  rw [hfr_eq]
  have heq_stack : callers ++ [caller_fr, fr0] = (callers ++ [caller_fr]) ++ [fr0] := by simp
  rw [heq_stack]
  iapply vecOps_cfg_adequacy
  iapply (hbody γt F tid callers caller_fr nb ub caller_ret_ptr up callee_fr.locals ret_ptr p1 p2 id0 id1 id2
    v1 v2 ty1 ty2 hlive hprov0 hprov1 hprov2)
  isplitl [HP]; · iexact HP
  isplitl [Hpre]; · iexact Hpre
  isplitl [Hpool]; · iexact Hpool
  isplitl [Htok0]; · iexact Htok0
  isplitl [Hun0]; · iexact Hun0
  isplitl [Htok1]; · iexact Htok1
  isplitl [Hp1]; · iexact Hp1
  isplitl [Htok2]; · iexact Htok2
  isplitl [Hp2]; · iexact Hp2
  isplitl [Hdst]; · iexact Hdst
  iintro %rv %cth %hjmp Hp Hpool' Hpts_c
  iapply Hcont $$ %rv %cth [] [Hp Hpool'] Hpts_c
  · ipureintro; exact hjmp
  · isplitl [Hp]; · iexact Hp
    iexact Hpool'

omit [LLBCBaseGS GF] in
private theorem vecOps_call_1_byVal_local
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argCal : LocalName) (argVal : MrValue) (D P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.ByValue (.Load (.Local argLoc))] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argCal]) (hcal_arg : callee.locals.get argCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true)
    (hpack : P_pre ∗ D ⊢ Pre [(argVal, arg_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        D ∗ P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, HP, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.ByValue (.Load (.Local argLoc))] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ P_pre)
    (live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty)
    [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    icases live_place_pts_extract_val_valid env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty $$ Ha with ⟨Ha, #Hva⟩
    ihave Hld := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
      { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } env caller_fr
      argLoc arg_ty argPtr (.own 1) argVal D (Thread.curFrame_append_singleton callers caller_fr .Enabled up)
      hfty_arg hget_arg hwf_arg hd $$ [Ha Hd]
    · iframe Ha Hd
    dsimp only [evalArgsWP, Thread.evalArgumentLang, listSep]
    iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Ha', Hd'⟩; subst hres; dsimp only
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hva }; iempintro }
    isplitl [Hp Hd']; · iapply hpack; iframe Hp Hd'
    iexact Ha'
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD HP]; · iframe Harg HD HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Ha' Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Ha'

omit [LLBCBaseGS GF] in
private theorem vecOps_call_1_ptr
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argCal : LocalName) (argVal : MrValue) (D P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argCal]) (hcal_arg : callee.locals.get argCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true)
    (hpack : P_pre ∗ D ⊢ Pre [(argVal, arg_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        D ∗ P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, HP, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ P_pre)
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal D hfty_arg hget_arg hwf_arg hd)
    isplitl [Ha]; · iexact Ha
    isplitl [Hd]; · iexact Hd
    iintro Hua #Hva Hd'; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hva }; iempintro }
    isplitl [Hp Hd']; · iapply hpack; iframe Hp Hd'
    iexact Hua
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD HP]; · iframe Harg HD HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Hq Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hq

omit [LLBCBaseGS GF] in
private theorem vecOps_call_2_ptr1
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1Loc arg2Loc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr arg1Ptr arg2Ptr retPtr : ThinPointer (BasicProvenance Unit))
    (arg1_ty arg2_ty cal_arg1_ty cal_arg2_ty ret_ty : Ty)
    (arg1Cal arg2Cal : LocalName) (arg1Val arg2Val : MrValue) (D1 P_pre : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv
      [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc)] (.Local retLoc) (some nb) ub)
    (hfty_1 : caller_fr.func.locals.get arg1Loc = some arg1_ty) (hget_1 : caller_fr.locals.get arg1Loc = some arg1Ptr)
    (hwf_1 : arg1_ty.Wf T env.prog)
    (hd1 : D1 ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang arg1Val arg1_ty)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D1 }})
    (hfty_2 : caller_fr.func.locals.get arg2Loc = some arg2_ty) (hget_2 : caller_fr.locals.get arg2Loc = some arg2Ptr)
    (hwf_2 : arg2_ty.Wf T env.prog) (hno_2 : arg2_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [arg1Cal, arg2Cal])
    (hcal_1 : callee.locals.get arg1Cal = some cal_arg1_ty) (hcompat_1 : checkAbiCompatibility arg1_ty cal_arg1_ty = .ret true)
    (hcal_2 : callee.locals.get arg2Cal = some cal_arg2_ty) (hcompat_2 : checkAbiCompatibility arg2_ty cal_arg2_ty = .ret true)
    (hpack : P_pre ∗ D1 ⊢ Pre [(arg1Val, arg1_ty), (arg2Val, arg2_ty)]) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗
        D1 ∗ live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗
        P_pre ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty -∗
          live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Ha1, HD1, Ha2, HP, Hfn, Hk⟩
  let Q : IProp GF :=
    iprop(live_place_pts_uninit T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1_ty ∗
      live_place_pts_uninit T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2_ty)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1Loc), .InPlace (.Local arg2Loc)]
    retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := arg1Ptr.widen none, aligned := true } (.own 1) arg1Val arg1_ty ∗ D1 ∗
      live_place_pts T env { ptr := arg2Ptr.widen none, aligned := true } (.own 1) arg2Val arg2_ty ∗ P_pre)
    Q [(arg1Val, arg1_ty), (arg2Val, arg2_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, HD1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid arg1Loc [ArgumentExpr.InPlace (.Local arg2Loc)]
      callers caller_fr up arg1_ty arg1Ptr arg1Val D1 hfty_1 hget_1 hwf_1 hd1)
    isplitl [Ha1]; · iexact Ha1
    isplitl [HD1]; · iexact HD1
    iintro Hu1 #Hv1 HD1'
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2Loc []
      callers caller_fr up arg2_ty arg2Ptr arg2Val hfty_2 hget_2 hwf_2 hno_2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2
    dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · { isplitr; { iexact Hv1 }; isplitr; { iexact Hv2 }; iempintro }
    isplitl [Hp HD1']; · iapply hpack; iframe Hp HD1'
    dsimp only [Q]; iframe Hu1 Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_arg1_ty, hcal_1, hcompat_1, hwf_1⟩
    · exact ⟨cal_arg2_ty, hcal_2, hcompat_2, hwf_2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Ha1 HD1 Ha2 HP]; · iframe Ha1 HD1 Ha2 HP
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

/-- **MiniRust CFG `Vec::pop` Proof (`vecPop_lfn_spec`)**:
    verifies compiled `Vec::pop(&mut self) -> Option<T>` MiniRust CFGs that query `self.len`,
    branch on `len == 0` between returning `Option::None` (preserving `xs = []`) and invoking
    `popSomeFn(&mut *self)` (for ZST `Vec<()>` or non-ZST `Vec<T>`, updating `len := len - 1`
    and returning `Option::Some(last)`). -/
theorem vecPop_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T H_opt : HiTyRel T GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp T GF pc)
    (br : VecSemBridge pc vecSem) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (hDeref : VecDerefBridge (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) callerPtrTy vecSize)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF)
    (func lenFn popSomeFn : Function) (lenName popSomeName : FnName)
    (lenPtr popSomePtr : ThinPointer (BasicProvenance Unit))
    (t_len t_isEmpty c_len c_pop : LocalName)
    (b0 b_check b_empty b_some b_ret : BbName)
    (w_len w_pop : BbName) (uw_len uw_pop : Option BbName)
    (w_len_stmts w_pop_stmts : List MiniRust.Statement)
    (emptyCases : SpecMap Int BbName) (emptyFallback : BbName)
    (noneDisc : Int) (noneTupleTy : Ty)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hopt_lay : ∃ sz al, H_opt.semInterp.resolvedTy.ty.layout? T = some (.Sized sz al))
    (hnone_eq : optSpec.mkNone = .Variant noneDisc (.Tuple []))
    (_hnoneTuple_wf : noneTupleTy.Wf T pc.env.prog)
    (_hnoneTuple_lay : noneTupleTy.layout? T = some (.Sized Size.ZERO Align.ONE))
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t_len, t_isEmpty], compare (ln 2) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, t_len, t_isEmpty].Nodup)
    (hf0 : func.locals.get (ln 0) = some H_opt.semInterp.resolvedTy.ty)
    (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf_len : func.locals.get t_len = some u64Ty)
    (hf_empty : func.locals.get t_isEmpty = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.StorageLive t_len, .StorageLive t_isEmpty],
      .Call (.Constant (.FnPointer lenName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_len) (some w_len) uw_len, .Regular⟩)
    (hbbWLen : func.blocks.get w_len = some ⟨w_len_stmts, .Goto b_check, .Regular⟩)
    (hwLen : w_len_stmts = [] ∨ w_len_stmts = [.Validate (.Local t_len) false])
    (hbbCheck : func.blocks.get b_check = some ⟨
      [.Assign (.Local t_isEmpty) (.BinOp (.Rel .Eq) (.Load (.Local t_len)) (.Constant (.Int 0) u64Ty))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_isEmpty))) emptyCases emptyFallback, .Regular⟩)
    (hempty_tgt : ∀ b : Bool, (emptyCases.get (if b then 1 else 0)).getD emptyFallback =
      if b then b_empty else b_some)
    (hbbEmpty : func.blocks.get b_empty = some ⟨
      [.Assign (.Local (ln 0)) (.Variant noneDisc (.Tuple [] noneTupleTy) H_opt.semInterp.resolvedTy.ty)],
      .Goto b_ret, .Regular⟩)
    (hbbSome : func.blocks.get b_some = some ⟨
      [],
      .Call (.Constant (.FnPointer popSomeName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1))] (.Local (ln 0)) (some w_pop) uw_pop, .Regular⟩)
    (hbbWPop : func.blocks.get w_pop = some ⟨w_pop_stmts, .Goto b_ret, .Regular⟩)
    (hwPop : w_pop_stmts = [] ∨ w_pop_stmts = [.Validate (.Local (ln 0)) false])
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_isEmpty, .StorageDead t_len], .Return, .Regular⟩)
    (hlen_ptr : pc.env.fn_ptrs.get lenName = some lenPtr)
    (hlen_from : (pc.env.fnFromPtr (.Ptr (lenPtr.widen none))).run = .ret (.ok lenFn))
    (hlen_wf : Function.Wf T lenFn pc.env.prog) (hlen_vsz : lenFn.localsValidSize T = true)
    (hlen_conv : func.calling_convention = lenFn.calling_convention)
    (hlen_ret : lenFn.locals.get lenFn.ret = some u64Ty)
    (hlen_args : lenFn.args = [c_len]) (hlen_a0 : lenFn.locals.get c_len = some (.Ptr callerPtrTy))
    (hp_ptr : pc.env.fn_ptrs.get popSomeName = some popSomePtr)
    (hp_from : (pc.env.fnFromPtr (.Ptr (popSomePtr.widen none))).run = .ret (.ok popSomeFn))
    (hp_wf : Function.Wf T popSomeFn pc.env.prog) (hp_vsz : popSomeFn.localsValidSize T = true)
    (hp_conv : func.calling_convention = popSomeFn.calling_convention)
    (hp_ret : popSomeFn.locals.get popSomeFn.ret = some H_opt.semInterp.resolvedTy.ty)
    (hp_args : popSomeFn.args = [c_pop]) (hp_a0 : popSomeFn.locals.get c_pop = some (.Ptr callerPtrTy))
    (hcompat_opt : checkAbiCompatibility H_opt.semInterp.resolvedTy.ty H_opt.semInterp.resolvedTy.ty = .ret true) :
    (∀ (γt : LLBCThreadId) (v_vec : LLBCVal),
      lfn_spec pc TermPost lenFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN))
          Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat xs.length)⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN)) }) ∗
    (∀ (init : List H_T.HiTy) (last : H_T.HiTy), ⌜xs = init ++ [last]⌝ -∗
      lfn_spec pc TermPost popSomeFn
        { Pre := fun γt args => iprop(∃ v_vec : LLBCVal,
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN) ∗
            wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ)
          Post := fun γt rv => iprop(∃ v_vec' : LLBCVal,
            H_opt.hiOwnVal γt (optSpec.toOpt (some last)) rv ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v init v_vec' ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN) ∗
            Ψ (some last, init)) }) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs Ψ) := by
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  rcases hopt_lay with ⟨optSz, optAl, hlay_opt⟩
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf0 : H_opt.semInterp.resolvedTy.ty.Wf T pc.env.prog := optSpec.hwf
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf_len : u64Ty.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_len).1
  have hwf_b : Ty.Bool.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_empty).1
  have hno_len : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_b : Ty.Bool.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have hsz_len := ty_wf_layout_sized_validSize T pc.env.prog u64Ty ⟨8⟩ _ hwf_len rfl
  have hsz_b := ty_wf_layout_sized_validSize T pc.env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b rfl
  have ht_len_ge := ht_ge t_len (by simp); have ht_emp_ge := ht_ge t_isEmpty (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne0l := vecPop_nodup_get_ne ht_nodup 0 2 (by simp) (by simp) (by decide)
  have hne1l := vecPop_nodup_get_ne ht_nodup 1 2 (by simp) (by simp) (by decide)
  have hne0e := vecPop_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide)
  have hne1e := vecPop_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide)
  have hnele := vecPop_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  let P_ctx : IProp GF := iprop(
    (∀ (γt : LLBCThreadId) (v_vec : LLBCVal),
      lfn_spec pc TermPost lenFn
        { Pre := fun γt' args => iprop(⌜γt' = γt ∧ args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN))
          Post := fun _ rv => iprop(⌜rv = .Int (Int.ofNat xs.length)⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN)) }) ∗
    (∀ (init : List H_T.HiTy) (last : H_T.HiTy), ⌜xs = init ++ [last]⌝ -∗
      lfn_spec pc TermPost popSomeFn
        { Pre := fun γt args => iprop(∃ v_vec : LLBCVal,
            ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN) ∗
            wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ)
          Post := fun γt rv => iprop(∃ v_vec' : LLBCVal,
            H_opt.hiOwnVal γt (optSpec.toOpt (some last)) rv ∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v init v_vec' ∗
            live_place_inbounds T p_v vecSize ∗
            NaPool γt (↑unsyncN) ∗
            Ψ (some last, init)) }))
  iintro ⟨#HlenSpec, #HpopSomeSpec⟩
  iapply (vecOps_enter_lfn_1 pc TermPost func _ P_ctx b0 H_opt.semInterp.resolvedTy.ty (.Ptr callerPtrTy)
    optSz (Target.ptrSize T) optAl (Target.ptrAlign T) hargs hret hstart hf0 hf1 hlay_opt hlay_p1)
  {
  intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    hlive hprov0 hprov1
  iunfold vecPopSpec
  iintro ⟨#Hboth, ⟨%v_vec, %⟨harg, hpv_meta, hpv_al, hpv_nz⟩, Hhi_v, #Hinb_v, Hpool_u, Hwp⟩,
    Hpool, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  icases Hboth with ⟨#HlenSpec, #HpopSomeSpec⟩
  injection harg with hv1 _; injection hv1 with hv1_eq hty1_eq; subst hv1_eq; subst hty1_eq
  std_sl_hl hlive pt_len id_len hprov_len Htok_len Hun_len at t_len with hbb0, hf_len, hsz_len
  std_sl_hl hlive pt_emp id_emp hprov_emp Htok_emp Hun_emp at t_isEmpty with hbb0, hf_empty, hsz_b
  ihave #HlenLive := lfn_spec_to_live_fn_spec pc TermPost lenFn _ γt F $$ (HlenSpec $$ %γt %v_vec)
  let D_len : IProp GF := iprop(
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v vecSize)
  let Pre_len : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
    (⌜γt = γt ∧ args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
      live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)
  let Post_len : MrValue → IProp GF := fun rv => iprop(
    (⌜rv = .Int (Int.ofNat xs.length)⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
      live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)
  iapply (vecOps_call_1_byVal_local hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
    _ up _ lenName (.Ptr .FnPtr) func.calling_convention (ln 1) t_len w_len uw_len lenFn lenPtr p1 pt_len
    (.Ptr callerPtrTy) (.Ptr callerPtrTy) u64Ty c_len (.Ptr p_v.ptr) D_len iprop(NaPool γt (↑unsyncN) ∗ NaPool γt F)
    Pre_len Post_len)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { exact hDeref.deref_own hpv_meta }
  { exact hf_len }; { exact hlive.get (by live_mem) }
  { exact hlen_ptr }; { exact hlen_from }; { exact hlen_wf }; { exact hlen_vsz }; { exact hlen_conv }
  { exact hlen_ret }; { exact std_abi_self_u64 }; { exact hlen_args }; { exact hlen_a0 }; { exact hcompat_ptr }
  { iintro ⟨⟨Hu, HF⟩, ⟨Hhi, #Hinb⟩⟩; dsimp only [Pre_len]
    isplitl [Hu Hhi]; · isplitr; · ipureintro; exact ⟨rfl, rfl⟩
                        iframe Hhi Hinb Hu
    iexact HF }
  inext; isplitl [Hun_len]; { iexact Hun_len }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [Hhi_v]; { dsimp only [D_len]; iframe Hhi_v Hinb_v }
  isplitl [Hpool_u Hpool]; { iframe Hpool_u Hpool }
  isplitr; { iexact HlenLive }
  iintro %rv_len ⟨⟨%hrv_len, Hhi_v, _, Hpool_u⟩, Hpool⟩ _ Hpt_len Hp1
  subst hrv_len; dsimp only [StackFrame.jumpToBlock]
  iapply (vecPop_step_opt_validate_goto hwide pc.env TermPost tid _ (callers ++ [caller_fr]) func _
    (.BackToCaller (some nb) ub caller_ret_ptr) up w_len b_check w_len_stmts t_len u64Ty pt_len
    (.Int (Int.ofNat xs.length)) hbbWLen hwLen hf_len (hlive.get (by live_mem)) hwf_len hno_len)
  inext; isplitl [Hpt_len]; { iexact Hpt_len }; iintro Hpt_len
  let bEmpty : Bool := decide (xs.length = 0)
  have hrel_eq : @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare (Int.ofNat xs.length) 0) =
      (.Bool bEmpty, .Bool) := by
    cases xs with
    | nil => simp [bEmpty, GlobalEnv.evalRelOp]
    | cons a tl =>
      have hne0 : (a :: tl).length ≠ 0 := by simp
      have hcmp : compare (Int.ofNat (a :: tl).length) 0 = .gt :=
        Int.compare_eq_gt.mpr (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hne0))
      simp only [bEmpty, hne0, decide_false, GlobalEnv.evalRelOp, hcmp]; rfl
  iapply (std_live_wp_assign_relop_int_zero_uninit hwide)
  { exact hbbCheck }; { rfl }; { rfl }; { exact hf_empty }; { exact hlive.get (by live_mem) }
  { exact hf_len }; { exact hlive.get (by live_mem) }; { exact hwf_b }; { exact hwf_len }; { decide }; { exact hrel_eq }
  inext; isplitl [Hun_emp]; { iexact Hun_emp }; isplitl [Hpt_len]; { iexact Hpt_len }; iintro Hpt_emp Hpt_len
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbbCheck }; { rfl }; { rfl }; { exact hf_empty }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt_emp]; { iexact Hpt_emp }; isplitr; { iempintro }; iintro Hpt_emp _
  dsimp only [StackFrame.jumpToBlock]; rw [hempty_tgt bEmpty]
  cases xs with
  | nil =>
    have hbTrue : bEmpty = true := by simp [bEmpty]
    rw [hbTrue]; simp only [↓reduceIte]
    iapply (cfg_region_wp_fupd pc.env TermPost tid (fun _ _ => iprop(False)))
    imod (vecPop_empty_step H_T H_opt optSpec elemSz elemAl vecSem br hZst MSpecs TermPost γt p_v v_vec Ψ) $$
      [Hhi_v Hwp] with ⟨Hopt_v, #Hv_none, Hhi_v, Hψ⟩
    · iframe Hhi_v Hwp
    imodintro
    let P_emp : IProp GF := iprop(
      live_place_pts_uninit T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1) H_opt.semInterp.resolvedTy.ty ∗
      val_valid T pc.env (.Variant noneDisc (.Tuple [])) H_opt.semInterp.resolvedTy.ty ∗
      (live_place_pts T pc.env { ptr := ret_ptr.widen none, aligned := true } (.own 1)
          (.Variant noneDisc (.Tuple [])) H_opt.semInterp.resolvedTy.ty -∗
        cfg_region_wp pc.env TermPost tid (fun _ _ => iprop(False))
          { stack := (callers ++ [caller_fr]) ++
              [{ func := func, locals := (fr_locals.insertOnly t_len pt_len).insertOnly t_isEmpty pt_emp,
                 stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
                 next_block := b_empty, next_stmt := 0 + 1, extra := () }],
            state := .Enabled, unwind_payloads := up }))
    iapply (live_wp_assign_place_uninit pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _
      (.Local (ln 0)) (.Variant noneDisc (.Tuple [] noneTupleTy) H_opt.semInterp.resolvedTy.ty) P_emp)
    { exact hbbEmpty }; { rfl }; { rfl }
    · iintro ⟨Hun0', #Hv_none', Hk⟩
      iapply IrisITree.wpi_wand
      · iapply (iwp_evalPlace_local (threadWP pc.env TermPost) NoErrPost tid _ pc.env (ln 0) _
          H_opt.semInterp.resolvedTy.ty ret_ptr)
        · exact Thread.curFrame_append_singleton (callers ++ [caller_fr]) _ .Enabled up
        · exact hf0
        · exact hlive.get (by live_mem)
        · itrivial
      iintro %res %hres; subst hres; dsimp only
      let th_emp : Thread (BasicMem T) :=
        { stack := (callers ++ [caller_fr]) ++
            [{ func := func, locals := (fr_locals.insertOnly t_len pt_len).insertOnly t_isEmpty pt_emp,
               stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr,
               next_block := b_empty, next_stmt := 0, extra := () }],
          state := .Enabled, unwind_payloads := up }
      have h_var : (emp : IProp GF) ⊢ WPi embedLangStep tid
          (th_emp.evalValueLang pc.env (.Variant noneDisc (.Tuple [] noneTupleTy) H_opt.semInterp.resolvedTy.ty)).run @>
            langH T (threadWP pc.env TermPost) NoErrPost; ⊤
            {{ fun ((v, ty), th') => iprop(⌜v = .Variant noneDisc (.Tuple []) ∧ ty = H_opt.semInterp.resolvedTy.ty ∧ th' = th_emp⌝) }} := by
        apply iwp_evalValue_variant (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th_emp pc.env
          noneDisc (.Tuple [] noneTupleTy) H_opt.semInterp.resolvedTy.ty
        apply iwp_evalValue_tuple (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th_emp pc.env [] noneTupleTy
        have h_nil := iwp_evalValueList_nil (GF := GF) (threadWP pc.env TermPost) NoErrPost tid (Ms := ⊤) th_emp pc.env
        iintro _
        iapply IrisITree.wpi_wand
        · iapply h_nil; itrivial
        · iintro %r %hr; rcases hr with rfl; dsimp only; ipureintro; exact ⟨rfl, rfl, rfl⟩
      iapply IrisITree.wpi_wand; · iapply h_var; itrivial
      iintro %r ⟨%hr1, %hr2, %hr3⟩
      rcases r with ⟨⟨v_r, ty_r⟩, th_r⟩; dsimp only at hr1 hr2 hr3; subst hr1 hr2 hr3
      isplitr; · ipureintro; exact ⟨rfl, hwide, hwf0⟩
      isplitl [Hun0']; · iexact Hun0'
      isplitr; · iexact Hv_none'
      iintro Hp0
      iexists (callers ++ [caller_fr]), _; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      iapply Hk $$ Hp0
    inext; dsimp only [P_emp]
    isplitl [Hun0]; { iexact Hun0 }; isplitr; { rw [← hnone_eq]; iexact Hv_none }
    iintro Hp0
    iapply live_wp_goto; { exact hbbEmpty }; { rfl }; { rfl }; inext
    dsimp only [StackFrame.jumpToBlock]
    std_sd_hb hlive Htok_emp Hpt_emp at t_isEmpty with hbbRet, hf_empty
    std_sd_hb hlive Htok_len Hpt_len at t_len with hbbRet, hf_len
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    icases H_opt.hiOwnVal_acc_deref γt (optSpec.toOpt none) optSpec.mkNone $$ Hopt_v with ⟨Hdtok, Hback_opt⟩
    iapply (live_wp_return_fn_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr H_opt.semInterp.resolvedTy.ty optSpec.mkNone id0 optSz optAl
      [(ln 1, p1)] (H_opt.hiDerefTok optSpec.mkNone)
      (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v [] Ψ |>.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { exact hlay_opt }; { exact hwf0 }
    { exact H_opt.hi_check_deref (threadWP pc.env TermPost) ⊤ tid optSpec.mkNone }
    isplitl [Hdtok]; { iexact Hdtok }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { rw [hnone_eq]; iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold vecPopSpec at Hpost
      iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hback_opt Hhi_v Hpool_u Hψ]
    · dsimp only [listSep]
      isplitl [Htok1 Hp1]
      · iapply (live_local_slot_res_of_pts pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
          (.Ptr p_v.ptr) (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
        iframe Htok1 Hp1
      · iempintro
    · iintro Hdtok'; ihave Hopt_v' := Hback_opt $$ Hdtok'
      iunfold vecPopSpec; iexists none, [], v_vec; rw [hnone_eq]; iframe Hopt_v' Hhi_v Hinb_v Hpool_u Hψ
  | cons a tl =>
    obtain ⟨init, last, hsnoc⟩ := vecPop_exists_snoc_of_ne_nil (xs := a :: tl) (by simp)
    have hbFalse : bEmpty = false := by simp [bEmpty]
    rw [hbFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    let popSomeSpec : LFnSpec GF :=
      { Pre := fun γt args => iprop(∃ v_vec : LLBCVal,
          ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec ∗
          live_place_inbounds T p_v vecSize ∗
          NaPool γt (↑unsyncN) ∗
          wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ)
        Post := fun γt rv => iprop(∃ v_vec' : LLBCVal,
          H_opt.hiOwnVal γt (optSpec.toOpt (some last)) rv ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v init v_vec' ∗
          live_place_inbounds T p_v vecSize ∗
          NaPool γt (↑unsyncN) ∗
          Ψ (some last, init)) }
    have hpop_step : (⌜a :: tl = init ++ [last]⌝ -∗ lfn_spec pc TermPost popSomeFn popSomeSpec) ⊢@{IProp GF}
        lfn_spec pc TermPost popSomeFn popSomeSpec := by
      iintro H; iapply H; ipureintro; exact hsnoc
    ihave #HpopSpec0 := hpop_step $$ (HpopSomeSpec $$ %init %last)
    ihave #HpopLive := lfn_spec_to_live_fn_spec pc TermPost popSomeFn popSomeSpec γt F $$ HpopSpec0
    have hcast_hi : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (a :: tl) v_vec ⊢@{IProp GF}
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec := by
      rw [hsnoc]
    have hcast_wp : wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) (a :: tl)) Ψ ⊢@{IProp GF}
        wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) (init ++ [last])) Ψ := by
      rw [hsnoc]
    ihave Hhi_v := hcast_hi $$ Hhi_v
    ihave Hwp := hcast_wp $$ Hwp
    let D_pop : IProp GF := iprop(
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec ∗
      live_place_inbounds T p_v vecSize)
    let Pre_pop : SpecList (MrValue × Ty) → IProp GF := fun args => iprop(
      (∃ v_vec0 : LLBCVal, ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (init ++ [last]) v_vec0 ∗
        live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN) ∗
        wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ) ∗ NaPool γt F)
    let Post_pop : MrValue → IProp GF := fun rv => iprop(
      (∃ v_vec' : LLBCVal, H_opt.hiOwnVal γt (optSpec.toOpt (some last)) rv ∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v init v_vec' ∗
        live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN) ∗ Ψ (some last, init)) ∗ NaPool γt F)
    iapply (vecOps_call_1_ptr hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ popSomeName (.Ptr .FnPtr) func.calling_convention (ln 1) (ln 0) w_pop uw_pop popSomeFn popSomePtr
      p1 ret_ptr (.Ptr callerPtrTy) (.Ptr callerPtrTy) H_opt.semInterp.resolvedTy.ty c_pop (.Ptr p_v.ptr)
      D_pop iprop(NaPool γt (↑unsyncN) ∗ wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ ∗ NaPool γt F)
      Pre_pop Post_pop)
    { exact hbbSome }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hDeref.deref_own hpv_meta }
    { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hp_ptr }; { exact hp_from }; { exact hp_wf }; { exact hp_vsz }; { exact hp_conv }
    { exact hp_ret }; { exact hcompat_opt }; { exact hp_args }; { exact hp_a0 }; { exact hcompat_ptr }
    { iintro ⟨⟨Hu, Hwp', HF⟩, ⟨Hhi, #Hinb⟩⟩; dsimp only [Pre_pop]
      isplitl [Hu Hwp' Hhi]
      · iexists v_vec; isplitr; · ipureintro; rfl
        iframe Hhi Hinb Hu Hwp'
      · iexact HF }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }
    isplitl [Hhi_v]; { dsimp only [D_pop]; iframe Hhi_v Hinb_v }
    isplitl [Hpool_u Hwp Hpool]; { iframe Hpool_u Hwp Hpool }
    isplitr; { iexact HpopLive }
    iintro %rv_pop ⟨⟨%v_vec', Hopt_v, Hhi_v', _, Hpool_u, Hψ⟩, Hpool⟩ _ Hp0 Hun1
    dsimp only [StackFrame.jumpToBlock]
    icases H_opt.hiOwnVal_acc_deref γt (optSpec.toOpt (some last)) rv_pop $$ Hopt_v with ⟨Hdtok, Hback_opt⟩
    iapply (vecPop_step_opt_validate_goto_ptr hwide pc.env TermPost tid _ (callers ++ [caller_fr]) func _
      (.BackToCaller (some nb) ub caller_ret_ptr) up w_pop b_ret w_pop_stmts (ln 0)
      H_opt.semInterp.resolvedTy.ty ret_ptr rv_pop (H_opt.hiDerefTok rv_pop))
    { exact hbbWPop }; { exact hwPop }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hwf0 }; { exact H_opt.hi_check_deref (threadWP pc.env TermPost) ⊤ tid rv_pop }
    inext; isplitl [Hp0]; { iexact Hp0 }; isplitl [Hdtok]; { iexact Hdtok }; iintro Hp0 Hdtok
    std_sd_hb hlive Htok_emp Hpt_emp at t_isEmpty with hbbRet, hf_empty
    std_sd_hb hlive Htok_len Hpt_len at t_len with hbbRet, hf_len
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    iapply (live_wp_return_fn_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr H_opt.semInterp.resolvedTy.ty rv_pop id0 optSz optAl
      [(ln 1, p1)] (H_opt.hiDerefTok rv_pop)
      (vecPopSpec H_T H_opt optSpec elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v (a :: tl) Ψ |>.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { exact hlay_opt }; { exact hwf0 }
    { exact H_opt.hi_check_deref (threadWP pc.env TermPost) ⊤ tid rv_pop }
    isplitl [Hdtok]; { iexact Hdtok }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iunfold vecPopSpec at Hpost
      iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hback_opt Hhi_v' Hpool_u Hψ]
    · dsimp only [listSep]
      isplitl [Htok1 Hun1]
      · iapply (live_local_slot_res_of_uninit pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
          (.Ptr callerPtrTy) hf1 hlay_p1 hprov1)
        iframe Htok1 Hun1
      · iempintro
    · iintro Hdtok'; ihave Hopt_v' := Hback_opt $$ Hdtok'
      iunfold vecPopSpec; iexists (some last), init, v_vec'
      rw [hsnoc]; iframe Hopt_v' Hhi_v' Hinb_v Hpool_u Hψ }
  imodintro; dsimp only [P_ctx]; isplitr; · iexact HlenSpec
  iexact HpopSomeSpec

/-! ### 3.2 `<Vec<T> as Index<usize>>::index` & `<Vec<T> as IndexMut<usize>>::index_mut` -/

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<Vec<T> as Index<usize>>::index(&self, idx) -> &T`,
    returning fractional `H_T.shrHiPlace` + `live_place_inbounds` + restore wand in-bounds,
    and terminating cleanly via `TermPost .Abort` on ZST (`elemSz = 0`) or out-of-bounds. -/
noncomputable def vecIndexShrSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (q : Qp) (p_v : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u_vec : LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ∗
    live_place_inbounds T p_v vecSize ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree elemSz.bytesNat xs idx) Ψ)
  Post γt rv := iprop(
    ∃ (ptr : MrPtr) (cap len : Int) (hix : 0 < elemSz.bytesNat ∧ idx.toNat < xs.length)
      (hiw : idx.toNat < ws.length),
      (let p_elem := elemPlace ptr elemSz idx.toNat
      iprop(⌜extractVecFields? u_vec = some (ptr, cap, len) ∧ rv = .Ptr p_elem.ptr ∧
        0 < p_elem.ptr.thin_pointer.addr ∧
        SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hix.2) (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 ∗
      live_place_inbounds T p_elem elemSz ∗
      (H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hix.2) (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 -∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec) ∗
      Ψ (xs[idx.toNat]'hix.2))))

theorem vecIndexShrSpec_mono
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (q : Qp) (p_v : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u_vec : LLBCVal) (idx : Usize64) (Ψ₁ Ψ₂ : H_T.HiTy → IProp GF)
    (hback : ∀ a, Ψ₂ a ⊢@{IProp GF} Ψ₁ a) (hfwd : ∀ a, Ψ₁ a ⊢@{IProp GF} Ψ₂ a) :
    lfn_spec pc TermPost func (vecIndexShrSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost q p_v xs ws u_vec idx Ψ₁)
      ⊢@{IProp GF}
    lfn_spec pc TermPost func (vecIndexShrSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost q p_v xs ws u_vec idx Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecIndexShrSpec
    iintro ⟨%ha, Hpool, Hshr, #Hinb, Hwp⟩
    isplitr; · ipureintro; exact ha
    iframe Hpool Hshr Hinb
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %a Ha; iapply hback; iexact Ha
  · intro γt rv; iunfold vecIndexShrSpec
    iintro ⟨%ptr, %cap, %len, %hix, %hiw, %heq, Hpool, Hshr, #Hinb, Hclose, Hψ⟩
    iexists ptr, cap, len, hix, hiw
    isplitr; · ipureintro; exact heq
    iframe Hpool Hshr Hinb Hclose
    iapply hfwd; iexact Hψ

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `<Vec<T> as IndexMut<usize>>::index_mut(&mut self, idx) -> &mut T`,
    returning `H_T.ownHiPlace` + `live_place_inbounds` + `xs.set idx.toNat a'` give-back wand in-bounds,
    and terminating cleanly via `TermPost .Abort` on ZST (`elemSz = 0`) or out-of-bounds. -/
noncomputable def vecIndexMutSpec
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args := iprop(
    ⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
      p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0⌝ ∗
    NaPool γt (↑unsyncN) ∗
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
    live_place_inbounds T p_v vecSize ∗
    wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree elemSz.bytesNat xs idx) Ψ)
  Post γt rv := iprop(
    ∃ (ptr : MrPtr) (cap len : Int) (v_i : LLBCVal)
      (hix : 0 < elemSz.bytesNat ∧ idx.toNat < xs.length),
      (let p_elem := elemPlace ptr elemSz idx.toNat
      iprop(⌜extractVecFields? v_vec = some (ptr, cap, len) ∧ rv = .Ptr p_elem.ptr ∧
        0 < p_elem.ptr.thin_pointer.addr ∧
        SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
      NaPool γt (↑unsyncN) ∗
      H_T.ownHiPlace γt p_elem (xs[idx.toNat]'hix.2) v_i ∗
      live_place_inbounds T p_elem elemSz ∗
      (∀ (a' : H_T.HiTy) (v_i' : LLBCVal),
        H_T.ownHiPlace γt p_elem a' v_i' -∗
        (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs.set idx.toNat a') v_vec) ∗
      Ψ (xs[idx.toNat]'hix.2, fun a' => _root_.Pure.pure (xs.set idx.toNat a')))))

theorem vecIndexMutSpec_mono
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecSize : Size)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
    (Ψ₁ Ψ₂ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (hback : ∀ r, Ψ₂ r ⊢@{IProp GF} Ψ₁ r) (hfwd : ∀ r, Ψ₁ r ⊢@{IProp GF} Ψ₂ r) :
    lfn_spec pc TermPost func (vecIndexMutSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec idx Ψ₁)
      ⊢@{IProp GF}
    lfn_spec pc TermPost func (vecIndexMutSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec idx Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecIndexMutSpec
    iintro ⟨%ha, Hpool, Hown, #Hinb, Hwp⟩
    isplitr; · ipureintro; exact ha
    iframe Hpool Hown Hinb
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %r Hr; iapply hback; iexact Hr
  · intro γt rv; iunfold vecIndexMutSpec
    iintro ⟨%ptr, %cap, %len, %v_i, %hix, %heq, Hpool, Hown, #Hinb, Hclose, Hψ⟩
    iexists ptr, cap, len, v_i, hix
    isplitr; · ipureintro; exact heq
    iframe Hpool Hown Hinb Hclose
    iapply hfwd; iexact Hψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `Vec::index` focus step for `0 < elemSz.bytesNat ∧ idx.toNat < xs.length`:
    combines `vecShrRel_index_focus` with `vec_index_shr_itree` reduction. -/
theorem vecIndexShr_focus_step
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (q : Qp) (p_v : MrPlace)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u_vec : LLBCVal)
    (idx : Usize64) (hpos : 0 < elemSz.bytesNat) (hidx : idx.toNat < xs.length)
    (Ψ : H_T.HiTy → IProp GF) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree elemSz.bytesNat xs idx) Ψ ⊢@{IProp GF}
      |={⊤}=>
        ∃ (ptr : MrPtr) (cap len : Int) (hiw : idx.toNat < ws.length),
          (let p_elem := elemPlace ptr elemSz idx.toNat
          iprop(⌜extractVecFields? u_vec = some (ptr, cap, len) ∧
            0 < p_elem.ptr.thin_pointer.addr ∧
            SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hidx) (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 ∗
          live_place_inbounds T p_elem elemSz ∗
          (H_T.shrHiPlace γt q p_elem (xs[idx.toNat]'hidx) (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 -∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec) ∗
          Ψ (xs[idx.toNat]'hidx))) := by
  have h_unfold : (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ⊣⊢@{IProp GF}
      vecShrRel H_T elemSz elemAl γt q xs ws u_vec ∗ vecSem.shrPlace γt q p_v u_vec := .rfl
  iintro ⟨Hshr_hi, Hwp⟩
  icases h_unfold.mp $$ Hshr_hi with ⟨Hshr, Hpl⟩
  imod (show wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree elemSz.bytesNat xs idx) Ψ ⊢@{IProp GF}
      |={⊤}=> Ψ (xs[idx.toNat]'hidx) by
    rw [vec_index_shr_itree_inBounds elemSz.bytesNat xs idx hpos hidx, wpWith_pure]) $$ Hwp with Hψ
  have hnz : elemSz.bytesNat ≠ 0 := Nat.ne_of_gt hpos
  icases (vecShrRel_index_focus H_T elemSz elemAl hnz γt q xs ws u_vec hidx) $$ Hshr with
    ⟨%ptr, %cap, %len, %hiw, %⟨hex, _, _, _, hpos_i, hinb_i⟩, H_el, #Hinb_el, Hback⟩
  imodintro
  iexists ptr, cap, len, hiw
  isplitr; · ipureintro; exact ⟨hex, hpos_i, hinb_i⟩
  isplitl [H_el]; · iexact H_el
  isplitr; · iexact Hinb_el
  isplitl [Hback Hpl]
  · iintro H_el'
    iapply h_unfold.mpr
    isplitl [Hback H_el']; · iapply Hback $$ H_el'
    · iexact Hpl
  · iexact Hψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `Vec::index_mut` focus step for `0 < elemSz.bytesNat ∧ idx.toNat < xs.length`:
    combines `vecOwnRel_index_focus` with `vec_index_mut_itree` reduction. -/
theorem vecIndexMut_focus_step
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_v : MrPlace)
    (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
    (hpos : 0 < elemSz.bytesNat) (hidx : idx.toNat < xs.length)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree elemSz.bytesNat xs idx) Ψ ⊢@{IProp GF}
      |={⊤}=>
        ∃ (ptr : MrPtr) (cap len : Int) (v_i : LLBCVal),
          (let p_elem := elemPlace ptr elemSz idx.toNat
          iprop(⌜extractVecFields? v_vec = some (ptr, cap, len) ∧
            0 < p_elem.ptr.thin_pointer.addr ∧
            SpecInt.inBounds (p_elem.ptr.thin_pointer.addr + elemSz.bytes) .Unsigned (Target.ptrSize T) = true⌝ ∗
          H_T.ownHiPlace γt p_elem (xs[idx.toNat]'hidx) v_i ∗
          live_place_inbounds T p_elem elemSz ∗
          (∀ (a' : H_T.HiTy) (v_i' : LLBCVal),
            H_T.ownHiPlace γt p_elem a' v_i' -∗
            (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v (xs.set idx.toNat a') v_vec) ∗
          Ψ (xs[idx.toNat]'hidx, fun a' => _root_.Pure.pure (xs.set idx.toNat a')))) := by
  have h_unfold : ∀ xs', (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs' v_vec ⊣⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt xs' v_vec ∗ vecSem.ownPlace γt p_v v_vec := fun _ => .rfl
  iintro ⟨Hown_hi, Hwp⟩
  icases (h_unfold xs).mp $$ Hown_hi with ⟨Hown, Hpl⟩
  imod (show wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree elemSz.bytesNat xs idx) Ψ ⊢@{IProp GF}
      |={⊤}=> Ψ (xs[idx.toNat]'hidx, fun a' => _root_.Pure.pure (xs.set idx.toNat a')) by
    rw [vec_index_mut_itree_inBounds elemSz.bytesNat xs idx hpos hidx, wpWith_pure]) $$ Hwp with Hψ
  have hnz : elemSz.bytesNat ≠ 0 := Nat.ne_of_gt hpos
  icases (vecOwnRel_index_focus H_T elemSz elemAl hnz γt xs v_vec hidx) $$ Hown with
    ⟨%ptr, %cap, %len, %v_i, %⟨hex, _, _, hpos_i, hinb_i⟩, H_el, #Hinb_el, Hback⟩
  imodintro
  iexists ptr, cap, len, v_i
  isplitr; · ipureintro; exact ⟨hex, hpos_i, hinb_i⟩
  isplitl [H_el]; · iexact H_el
  isplitr; · iexact Hinb_el
  isplitl [Hback Hpl]
  · iintro %a' %v_i' H_el'
    iapply (h_unfold (xs.set idx.toNat a')).mpr
    isplitl [Hback H_el']; · iapply Hback $$ %a' %v_i' H_el'
    · iexact Hpl
  · iexact Hψ

omit [LLBCBaseGS GF] in
private theorem vecIdx_abort_block
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (retLoc : LocalName) (ret_ty : Ty) (ret_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Abort [] (.Local retLoc) none)
    (hfty : fr.func.locals.get retLoc = some ret_ty) (hget : fr.locals.get retLoc = some ret_ptr) :
    ▷ TermPost .Abort ⊢@{IProp GF}
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Htp
  iapply (cfg_region_wp_abort env TermPost tid exits callers fr up blk [] (.Local retLoc) none hblk heq hterm (TermPost .Abort) ?_)
  · iintro Hp
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env retLoc fr ret_ty ret_ptr
        (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hget)
      itrivial
    iintro %res %hres; subst hres; dsimp only
    rw [show (SpecList.mapStateM [] ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
        (fun arg th => th.evalValueLang env arg)) =
        (pure (([] : SpecList (Value (BasicProvenance Unit) × Ty)),
          ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))) :
          LangStepM (BasicMem T) (SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T))) from rfl]
    rw [embedLangStep_pure]; iapply wpi_pure; iexact Hp
  · inext; iexact Htp

/-- Generic MiniRust CFG bounds-check + branch dispatcher for `<Vec<T> as Index{,Mut}<usize>>`,
    covering both OOB/ZST `.Abort` (`b_oob`) and in-bounds delegate call (`b_inb`) with
    optional post-call `.Validate` + `live_wp_return_fn_ptr_live` return. -/
private theorem vecIdx_dispatch_lfn_spec
    (hwide : Target.WidePtrWf T)
    (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (elemSz : Size) (callerPtrTy : PtrType) (retRefTy : Ty)
    (xsLen : Nat) (idx : Usize64)
    (func lenFn inbFn : Function) (lenName inbName : FnName)
    (lenPtr inbPtr : ThinPointer (BasicProvenance Unit))
    (t_len t_inb c_len c_idx1 c_idx2 : LocalName)
    (b0 b_check b_inb b_oob b_ret : BbName) (w_len : BbName) (uw_len uw_inb : Option BbName)
    (w_len_stmts : List MiniRust.Statement) (inbCases : SpecMap Int BbName) (inbFallback : BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (hret_lay : retRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf_ret : retRefTy.Wf T pc.env.prog)
    (hcompat_ret : checkAbiCompatibility retRefTy retRefTy = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t_len, t_inb], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t_len, t_inb].Nodup)
    (hf0 : func.locals.get (ln 0) = some retRefTy) (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf2 : func.locals.get (ln 2) = some (.Int (IntType.usizeTy T)))
    (hf_len : func.locals.get t_len = some (.Int (IntType.usizeTy T)))
    (hf_inb : func.locals.get t_inb = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_len, .StorageLive t_inb],
      .Call (.Constant (.FnPointer lenName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_len) (some w_len) uw_len, .Regular⟩)
    (hbbWLen : func.blocks.get w_len = some ⟨w_len_stmts, .Goto b_check, .Regular⟩)
    (hwLen : w_len_stmts = [] ∨ w_len_stmts = [.Validate (.Local t_len) false])
    (hbbCheck : func.blocks.get b_check = some ⟨
      [.Assign (.Local t_inb) (.BinOp (.Rel .Lt) (.Load (.Local (ln 2))) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_inb))) inbCases inbFallback, .Regular⟩)
    (hinb_tgt : ∀ b : Bool, (inbCases.get (if b then 1 else 0)).getD inbFallback =
      if b && decide (0 < elemSz.bytesNat) then b_inb else b_oob)
    (hbbOob : func.blocks.get b_oob = some ⟨[], .Intrinsic .Abort [] (.Local (ln 0)) none, .Regular⟩)
    (hbbInb : func.blocks.get b_inb = some ⟨[],
      .Call (.Constant (.FnPointer inbName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1)), .InPlace (.Local (ln 2))] (.Local (ln 0)) (some b_ret) uw_inb, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_inb, .StorageDead t_len], .Return, .Regular⟩)
    (hlen_ptr : pc.env.fn_ptrs.get lenName = some lenPtr)
    (hlen_from : (pc.env.fnFromPtr (.Ptr (lenPtr.widen none))).run = .ret (.ok lenFn))
    (hlen_wf : Function.Wf T lenFn pc.env.prog) (hlen_vsz : lenFn.localsValidSize T = true)
    (hlen_conv : func.calling_convention = lenFn.calling_convention)
    (hlen_ret : lenFn.locals.get lenFn.ret = some (.Int (IntType.usizeTy T)))
    (hlen_args : lenFn.args = [c_len]) (hlen_a0 : lenFn.locals.get c_len = some (.Ptr callerPtrTy))
    (hi_ptr : pc.env.fn_ptrs.get inbName = some inbPtr)
    (hi_from : (pc.env.fnFromPtr (.Ptr (inbPtr.widen none))).run = .ret (.ok inbFn))
    (hi_wf : Function.Wf T inbFn pc.env.prog) (hi_vsz : inbFn.localsValidSize T = true)
    (hi_conv : func.calling_convention = inbFn.calling_convention)
    (hi_ret : inbFn.locals.get inbFn.ret = some retRefTy)
    (hi_args : inbFn.args = [c_idx1, c_idx2])
    (hi_a0 : inbFn.locals.get c_idx1 = some (.Ptr callerPtrTy))
    (hi_a1 : inbFn.locals.get c_idx2 = some (.Int (IntType.usizeTy T)))
    (spec : LFnSpec GF) (lenSpec : LFnSpec GF) (inbSpec : LFnSpec GF)
    (PureP : MrPtr → Prop) (R_in : LLBCThreadId → IProp GF) (R_wp : LLBCThreadId → IProp GF)
    (hpre_unpack : ∀ γt args, spec.Pre γt args ⊢@{IProp GF} ∃ p_ptr : MrPtr,
      ⌜args = [(.Ptr p_ptr, .Ptr callerPtrTy), (.Int idx.val, .Int (IntType.usizeTy T))] ∧
        PureP p_ptr⌝ ∗ R_in γt ∗ R_wp γt)
    (hderef_in : ∀ tid γt p_ptr, PureP p_ptr → R_in γt ⊢@{IProp GF}
      WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang (.Ptr p_ptr) (.Ptr callerPtrTy))) @>
        langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _u, R_in γt }})
    (hlen_pack : ∀ γt p_ptr, PureP p_ptr →
      R_in γt ⊢@{IProp GF} lenSpec.Pre γt [(.Ptr p_ptr, .Ptr callerPtrTy)])
    (hlen_out : ∀ γt rv, lenSpec.Post γt rv ⊢@{IProp GF} ⌜rv = .Int (Int.ofNat xsLen)⌝ ∗ R_in γt)
    (hoob_abort : ∀ γt, ¬ (0 < elemSz.bytesNat ∧ idx.toNat < xsLen) →
      R_wp γt ⊢@{IProp GF} |={⊤}=> TermPost .Abort)
    (hinb_pack : ∀ γt p_ptr, PureP p_ptr → 0 < elemSz.bytesNat → idx.toNat < xsLen →
      R_in γt ∗ R_wp γt ⊢@{IProp GF}
        inbSpec.Pre γt [(.Ptr p_ptr, .Ptr callerPtrTy), (.Int idx.val, .Int (IntType.usizeTy T))])
    (hinb_deref : ∀ tid γt rv, inbSpec.Post γt rv ⊢@{IProp GF}
      ∃ D_ret : IProp GF, D_ret ∗
        ⌜D_ret ⊢ WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang rv retRefTy)) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤{{ _u, D_ret }}⌝ ∗
        (D_ret -∗ spec.Post γt rv)) :
    lfn_spec pc TermPost lenFn lenSpec ∗
    (∀ (_ : 0 < elemSz.bytesNat) (_ : idx.toNat < xsLen), lfn_spec pc TermPost inbFn inbSpec) ⊢@{IProp GF}
      lfn_spec pc TermPost func spec := by
  have hcompat_ptr : checkAbiCompatibility (.Ptr callerPtrTy) (.Ptr callerPtrTy) = .ret true :=
    checkAbiCompatibility_thin_ptr_refl callerPtrTy hcaller_mk
  have hcompat_us : checkAbiCompatibility (.Int (IntType.usizeTy T)) (.Int (IntType.usizeTy T)) = .ret true := by
    simp [checkAbiCompatibility]; rfl
  have hlay_p1 : (Ty.Ptr callerPtrTy).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [ite_eq_left (by simp [hcaller_mk])]
  have hwf1 : (Ty.Ptr callerPtrTy).Wf T pc.env.prog := (Function.wf_locals_get hwf hf1).1
  have hwf2 : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog := (Function.wf_locals_get hwf hf2).1
  have hwf_len : (Ty.Int (IntType.usizeTy T)).Wf T pc.env.prog := (Function.wf_locals_get hwf hf_len).1
  have hwf_b : Ty.Bool.Wf T pc.env.prog := (Function.wf_locals_get hwf hf_inb).1
  have hno_us : (Ty.Int (IntType.usizeTy T)).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  have ⟨al_us, hlay_us⟩ : ∃ al_us, (Ty.Int (IntType.usizeTy T)).layout? T = some (.Sized (Target.ptrSize T) al_us) := by
    have hwf2' : (Ty.Int (IntType.usizeTy T)).checkWf T pc.env.prog = .ok () := by
      have h := hwf2; unfold Ty.Wf at h
      cases hc : (Ty.Int (IntType.usizeTy T)).checkWf T pc.env.prog with
      | ok _ => rfl
      | error _ => simp [hc, Except.isOk, Except.toBool] at h
    unfold Ty.checkWf at hwf2'
    obtain ⟨_, hchk, _⟩ := wf_bind_ok _ _ _ hwf2'
    simp only [IntType.checkWf, ensureWfPure] at hchk
    cases hp2 : SpecInt.isPowerOfTwo (IntType.usizeTy T).size.bytes with
    | false => rw [hp2] at hchk; cases hchk
    | true =>
      refine ⟨min ⟨(IntType.usizeTy T).size.bytes.toNat.log2⟩ (Target.intMaxAlign T), ?_⟩
      simp only [Ty.layout?, IntType.align?, Align.fromBytes]
      rw [hp2]; rfl
  have hsz_us := ty_wf_layout_sized_validSize T pc.env.prog (.Int (IntType.usizeTy T)) (Target.ptrSize T) al_us hwf_len hlay_us
  have hsz_b := ty_wf_layout_sized_validSize T pc.env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b rfl
  have ht_len_ge := ht_ge t_len (by simp); have ht_inb_ge := ht_ge t_inb (by simp)
  have hne01 : ln 0 ≠ ln 1 := by decide
  have hne02 : ln 0 ≠ ln 2 := by decide
  have hne12 : ln 1 ≠ ln 2 := by decide
  have hne0l := vecPop_nodup_get_ne ht_nodup 0 3 (by simp) (by simp) (by decide)
  have hne1l := vecPop_nodup_get_ne ht_nodup 1 3 (by simp) (by simp) (by decide)
  have hne2l := vecPop_nodup_get_ne ht_nodup 2 3 (by simp) (by simp) (by decide)
  have hne0i := vecPop_nodup_get_ne ht_nodup 0 4 (by simp) (by simp) (by decide)
  have hne1i := vecPop_nodup_get_ne ht_nodup 1 4 (by simp) (by simp) (by decide)
  have hne2i := vecPop_nodup_get_ne ht_nodup 2 4 (by simp) (by simp) (by decide)
  have hneli := vecPop_nodup_get_ne ht_nodup 3 4 (by simp) (by simp) (by decide)
  let P_ctx : IProp GF := iprop(
    lfn_spec pc TermPost lenFn lenSpec ∗
    (∀ (_ : 0 < elemSz.bytesNat) (_ : idx.toNat < xsLen), lfn_spec pc TermPost inbFn inbSpec))
  iintro ⟨#HlenSpec, #HInbSpec⟩
  iapply (vecOps_enter_lfn_2 pc TermPost func spec P_ctx b0 retRefTy (.Ptr callerPtrTy) (.Int (IntType.usizeTy T))
    (Target.ptrSize T) (Target.ptrSize T) (Target.ptrSize T) (Target.ptrAlign T) (Target.ptrAlign T) al_us
    hargs hret hstart hf0 hf1 hf2 hret_lay hlay_p1 hlay_us)
  {
  intro γt F tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2
    hlive hprov0 hprov1 hprov2
  iintro ⟨#Hboth, Hpre, Hpool, Htok0, Hun0, Htok1, Hp1, Htok2, Hp2, Hdst, Hcont⟩
  icases Hboth with ⟨#HlenSpec, #HInbSpec⟩
  icases hpre_unpack γt [(v1, ty1), (v2, ty2)] $$ Hpre with ⟨%p_ptr, %⟨harg, hp_pure⟩, HR, Hwp⟩
  injection harg with hv1 hr1; injection hr1 with hv2 _
  injection hv1 with hv1_eq hty1_eq; injection hv2 with hv2_eq hty2_eq
  subst hv1_eq; subst hty1_eq; subst hv2_eq; subst hty2_eq
  std_sl_hl hlive pt_len id_len hprov_len Htok_len Hun_len at t_len with hbb0, hf_len, hsz_us
  std_sl_hl hlive pt_inb id_inb hprov_inb Htok_inb Hun_inb at t_inb with hbb0, hf_inb, hsz_b
  ihave #HlenLive := lfn_spec_to_live_fn_spec pc TermPost lenFn lenSpec γt F $$ HlenSpec
  iapply (vecOps_call_1_byVal_local hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
    _ up _ lenName (.Ptr .FnPtr) func.calling_convention (ln 1) t_len w_len uw_len lenFn lenPtr p1 pt_len
    (.Ptr callerPtrTy) (.Ptr callerPtrTy) (.Int (IntType.usizeTy T)) c_len (.Ptr p_ptr)
    (R_in γt) (NaPool γt F)
    (fun args => iprop(lenSpec.Pre γt args ∗ NaPool γt F))
    (fun rv => iprop(lenSpec.Post γt rv ∗ NaPool γt F)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
  { exact hderef_in tid γt p_ptr hp_pure }
  { exact hf_len }; { exact hlive.get (by live_mem) }
  { exact hlen_ptr }; { exact hlen_from }; { exact hlen_wf }; { exact hlen_vsz }; { exact hlen_conv }
  { exact hlen_ret }; { exact hcompat_us }; { exact hlen_args }; { exact hlen_a0 }; { exact hcompat_ptr }
  { iintro ⟨HF, HR'⟩; isplitl [HR']; · iapply hlen_pack γt p_ptr hp_pure; iexact HR'
    iexact HF }
  inext; isplitl [Hun_len]; { iexact Hun_len }; isplitl [Hp1]; { iexact Hp1 }
  isplitl [HR]; { iexact HR }; isplitl [Hpool]; { iexact Hpool }; isplitr; { iexact HlenLive }
  iintro %rv_len ⟨Hpost_len, Hpool⟩ _ Hpt_len Hp1
  icases hlen_out γt rv_len $$ Hpost_len with ⟨%hrv_len, HR⟩
  subst hrv_len; dsimp only [StackFrame.jumpToBlock]
  iapply (vecPop_step_opt_validate_goto hwide pc.env TermPost tid _ (callers ++ [caller_fr]) func _
    (.BackToCaller (some nb) ub caller_ret_ptr) up w_len b_check w_len_stmts t_len
    (.Int (IntType.usizeTy T)) pt_len (.Int (Int.ofNat xsLen)) hbbWLen hwLen
    hf_len (hlive.get (by live_mem)) hwf_len hno_us)
  inext; isplitl [Hpt_len]; { iexact Hpt_len }; iintro Hpt_len
  let bLt : Bool := decide (idx.val < Int.ofNat xsLen)
  have hlt_eq : evalIntRelBool .Lt idx.val (Int.ofNat xsLen) = bLt := rfl
  iapply (live_wp_assign_binop_rel_ll_uninit hwide)
  { exact hbbCheck }; { rfl }; { rfl }
  { exact hf_inb }; { exact hf2 }; { exact hf_len }
  { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }; { exact hlive.get (by live_mem) }
  { exact hwf_b }; { exact hwf_len }; { decide }
  inext; isplitl [Hun_inb]; { iexact Hun_inb }; isplitl [Hp2]; { iexact Hp2 }; isplitl [Hpt_len]; { iexact Hpt_len }
  iintro Hpt_inb Hp2 Hpt_len
  rw [hlt_eq]
  iapply (std_live_wp_switch_bool_transmute (R := iprop(emp)))
  { exact hbbCheck }; { rfl }; { rfl }; { exact hf_inb }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hpt_inb]; { iexact Hpt_inb }; isplitr; { iempintro }; iintro Hpt_inb _
  dsimp only [StackFrame.jumpToBlock]; rw [hinb_tgt bLt]
  by_cases hcond : 0 < elemSz.bytesNat ∧ idx.toNat < xsLen
  · have hb_t : bLt = true := by
      simp only [bLt, UScalar.val_eq_toNat]; exact decide_eq_true (Int.ofNat_lt.mpr hcond.2)
    rw [hb_t, decide_eq_true hcond.1]
    ihave #HInbLive := lfn_spec_to_live_fn_spec pc TermPost inbFn inbSpec γt F $$ (HInbSpec $$ %hcond.1 %hcond.2)
    iapply (vecOps_call_2_ptr1 hwide pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr])
      _ up _ inbName (.Ptr .FnPtr) func.calling_convention (ln 1) (ln 2) (ln 0) b_ret uw_inb
      inbFn inbPtr p1 p2 ret_ptr (.Ptr callerPtrTy) (.Int (IntType.usizeTy T))
      (.Ptr callerPtrTy) (.Int (IntType.usizeTy T)) retRefTy c_idx1 c_idx2 (.Ptr p_ptr) (.Int idx.val)
      (R_in γt) iprop(R_wp γt ∗ NaPool γt F)
      (fun args => iprop(inbSpec.Pre γt args ∗ NaPool γt F))
      (fun rv => iprop(inbSpec.Post γt rv ∗ NaPool γt F)))
    { exact hbbInb }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf1 }
    { exact hderef_in tid γt p_ptr hp_pure }
    { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hno_us }
    { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hi_ptr }; { exact hi_from }; { exact hi_wf }; { exact hi_vsz }; { exact hi_conv }
    { exact hi_ret }; { exact hcompat_ret }; { exact hi_args }; { exact hi_a0 }; { exact hcompat_ptr }
    { exact hi_a1 }; { exact hcompat_us }
    { iintro ⟨⟨Hwp', HF⟩, HR'⟩; isplitl [HR' Hwp']
      · iapply hinb_pack γt p_ptr hp_pure hcond.1 hcond.2; iframe HR' Hwp'
      · iexact HF }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; isplitl [HR]; { iexact HR }
    isplitl [Hp2]; { iexact Hp2 }; isplitl [Hwp Hpool]; { iframe Hwp Hpool }; isplitr; { iexact HInbLive }
    iintro %rv_inb ⟨Hpost_inb, Hpool⟩ _ Hp0 Hun1 Hun2
    dsimp only [StackFrame.jumpToBlock]
    std_sd_hb hlive Htok_inb Hpt_inb at t_inb with hbbRet, hf_inb
    std_sd_hb hlive Htok_len Hpt_len at t_len with hbbRet, hf_len
    icases hinb_deref tid γt rv_inb $$ Hpost_inb with ⟨%D_ret, HD_ret, %hd_ret, Hto_post⟩
    have hperm_ret := hlive.perm_ret (ret := ln 0) (ptr := ret_ptr) [(ln 1, p1), (ln 2, p2)] (by live_mem) (by
      rw [std_removeLocal_cons_eq, std_removeLocal_cons_ne hne01.symm, std_removeLocal_cons_ne hne02.symm, std_removeLocal_nil])
    rw [← hret] at hperm_ret
    iapply (live_wp_return_fn_ptr_live hwide pc.env TermPost tid (fun _ _ => iprop(False)) caller_fr _ callers up _
      nb ub caller_ret_ptr ret_ptr retRefTy rv_inb id0 (Target.ptrSize T) (Target.ptrAlign T)
      [(ln 1, p1), (ln 2, p2)] D_ret (spec.Post γt))
    { exact hbbRet }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }; { rw [hret]; exact hlive.get (by live_mem) }
    { exact hperm_ret }; { exact hprov0 }; { exact hret_lay }; { exact hwf_ret }; { exact hd_ret }
    isplitl [HD_ret]; { iexact HD_ret }; isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst]; { iexact Hdst }
    isplitl [Hcont Hpool]
    · iintro %rv %cth %hjmp Hpost Hpts_c; iapply Hcont $$ %rv %cth [] Hpost Hpool Hpts_c
      ipureintro; exact hjmp
    isplitr [Hto_post]
    · dsimp only [listSep]
      isplitl [Htok1 Hun1]
      · iapply (live_local_slot_res_of_uninit pc.env func (ln 1) p1 id1 (Target.ptrSize T) (Target.ptrAlign T)
          (.Ptr callerPtrTy) hf1 hlay_p1 hprov1); iframe Htok1 Hun1
      isplitr []
      · iapply (live_local_slot_res_of_uninit pc.env func (ln 2) p2 id2 _ _ (.Int (IntType.usizeTy T))
          hf2 hlay_us hprov2); iframe Htok2 Hun2
      · iempintro
    · iexact Hto_post
  · have hb_f : (bLt && decide (0 < elemSz.bytesNat)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hpos : 0 < elemSz.bytesNat
      · left; simp only [bLt, decide_eq_false_iff_not]
        intro h; exact hcond ⟨hpos, Int.ofNat_lt.mp (by simpa [UScalar.val_eq_toNat] using h)⟩
      · right; simp only [decide_eq_false_iff_not]; exact hpos
    rw [hb_f]
    iapply (cfg_region_wp_fupd pc.env TermPost tid (fun _ _ => iprop(False)))
    imod (hoob_abort γt hcond) $$ Hwp with Htp
    imodintro
    iapply (vecIdx_abort_block pc.env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) _ up _
      (ln 0) retRefTy ret_ptr)
    { exact hbbOob }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    inext; iexact Htp }
  imodintro; dsimp only [P_ctx]; isplitr; · iexact HlenSpec
  iexact HInbSpec

/-- **MiniRust CFG `<Vec<T> as Index<usize>>::index` Proof (`vecIndexShr_lfn_spec`)**:
    covers both in-bounds fractional `&T` focus and OOB / ZST `.Abort` termination. -/
theorem vecIndexShr_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (elemRefTy : Ty) (vecSize : Size)
    (hDeref : VecDerefBridge (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) callerPtrTy vecSize)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (q : Qp) (p_v : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u_vec : LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF)
    (func lenFn elemShrFn : Function) (lenName elemShrName : FnName)
    (lenPtr elemShrPtr : ThinPointer (BasicProvenance Unit))
    (t_len t_inb c_len c_idx1 c_idx2 : LocalName)
    (b0 b_check b_inb b_oob b_ret : BbName) (w_len : BbName) (uw_len uw_inb : Option BbName)
    (w_len_stmts : List MiniRust.Statement) (inbCases : SpecMap Int BbName) (inbFallback : BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (helemRef_lay : elemRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf_elemRef : elemRefTy.Wf T pc.env.prog)
    (hcompat_elemRef : checkAbiCompatibility elemRefTy elemRefTy = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t_len, t_inb], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t_len, t_inb].Nodup)
    (hf0 : func.locals.get (ln 0) = some elemRefTy) (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf2 : func.locals.get (ln 2) = some (.Int (IntType.usizeTy T)))
    (hf_len : func.locals.get t_len = some (.Int (IntType.usizeTy T)))
    (hf_inb : func.locals.get t_inb = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_len, .StorageLive t_inb],
      .Call (.Constant (.FnPointer lenName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_len) (some w_len) uw_len, .Regular⟩)
    (hbbWLen : func.blocks.get w_len = some ⟨w_len_stmts, .Goto b_check, .Regular⟩)
    (hwLen : w_len_stmts = [] ∨ w_len_stmts = [.Validate (.Local t_len) false])
    (hbbCheck : func.blocks.get b_check = some ⟨
      [.Assign (.Local t_inb) (.BinOp (.Rel .Lt) (.Load (.Local (ln 2))) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_inb))) inbCases inbFallback, .Regular⟩)
    (hinb_tgt : ∀ b : Bool, (inbCases.get (if b then 1 else 0)).getD inbFallback =
      if b && decide (0 < elemSz.bytesNat) then b_inb else b_oob)
    (hbbOob : func.blocks.get b_oob = some ⟨[], .Intrinsic .Abort [] (.Local (ln 0)) none, .Regular⟩)
    (hbbInb : func.blocks.get b_inb = some ⟨[],
      .Call (.Constant (.FnPointer elemShrName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1)), .InPlace (.Local (ln 2))] (.Local (ln 0)) (some b_ret) uw_inb, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_inb, .StorageDead t_len], .Return, .Regular⟩)
    (hlen_ptr : pc.env.fn_ptrs.get lenName = some lenPtr)
    (hlen_from : (pc.env.fnFromPtr (.Ptr (lenPtr.widen none))).run = .ret (.ok lenFn))
    (hlen_wf : Function.Wf T lenFn pc.env.prog) (hlen_vsz : lenFn.localsValidSize T = true)
    (hlen_conv : func.calling_convention = lenFn.calling_convention)
    (hlen_ret : lenFn.locals.get lenFn.ret = some (.Int (IntType.usizeTy T)))
    (hlen_args : lenFn.args = [c_len]) (hlen_a0 : lenFn.locals.get c_len = some (.Ptr callerPtrTy))
    (hes_ptr : pc.env.fn_ptrs.get elemShrName = some elemShrPtr)
    (hes_from : (pc.env.fnFromPtr (.Ptr (elemShrPtr.widen none))).run = .ret (.ok elemShrFn))
    (hes_wf : Function.Wf T elemShrFn pc.env.prog) (hes_vsz : elemShrFn.localsValidSize T = true)
    (hes_conv : func.calling_convention = elemShrFn.calling_convention)
    (hes_ret : elemShrFn.locals.get elemShrFn.ret = some elemRefTy)
    (hes_args : elemShrFn.args = [c_idx1, c_idx2])
    (hes_a0 : elemShrFn.locals.get c_idx1 = some (.Ptr callerPtrTy))
    (hes_a1 : elemShrFn.locals.get c_idx2 = some (.Int (IntType.usizeTy T))) :
    let lenSpec : LFnSpec GF :=
      { Pre := fun γt args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ∗
          live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN))
        Post := fun γt rv => iprop(⌜rv = .Int (Int.ofNat xs.length)⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ∗
          live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN)) }
    let inbSpec := vecIndexShrSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost q p_v xs ws u_vec idx Ψ
    lfn_spec pc TermPost lenFn lenSpec ∗
    (∀ (_ : 0 < elemSz.bytesNat) (_ : idx.toNat < xs.length), lfn_spec pc TermPost elemShrFn inbSpec) ∗
    ⌜∀ (tid : ThreadId) (γt : LLBCThreadId) (ptr : MrPtr) (hix : 0 < elemSz.bytesNat ∧ idx.toNat < xs.length)
        (hiw : idx.toNat < ws.length),
      H_T.shrHiPlace γt q (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2)
          (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 ∗
        live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz ⊢@{IProp GF}
        WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang (.Ptr (elemPlace ptr elemSz idx.toNat).ptr) elemRefTy)) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
          iprop(H_T.shrHiPlace γt q (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2)
              (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 ∗
            live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz) }}⌝ ⊢@{IProp GF}
      lfn_spec pc TermPost func inbSpec := by
  intro lenSpec inbSpec
  iintro ⟨#Hlen, #Hinb, %Hret_deref⟩
  iapply (vecIdx_dispatch_lfn_spec hwide pc TermPost elemSz callerPtrTy elemRefTy xs.length idx
    func lenFn elemShrFn lenName elemShrName lenPtr elemShrPtr t_len t_inb c_len c_idx1 c_idx2
    b0 b_check b_inb b_oob b_ret w_len uw_len uw_inb w_len_stmts inbCases inbFallback
    hcaller_mk helemRef_lay hwf_elemRef hcompat_elemRef hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hf2 hf_len hf_inb hbb0 hbbWLen hwLen hbbCheck hinb_tgt hbbOob hbbInb hbbRet
    hlen_ptr hlen_from hlen_wf hlen_vsz hlen_conv hlen_ret hlen_args hlen_a0
    hes_ptr hes_from hes_wf hes_vsz hes_conv hes_ret hes_args hes_a0 hes_a1
    inbSpec lenSpec inbSpec
    (fun p_ptr => p_ptr = p_v.ptr ∧ p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0)
    (fun γt => iprop(NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_v xs ws u_vec ∗
      live_place_inbounds T p_v vecSize))
    (fun γt => wpWith (MSpecs γt) ⊤ TermPost (vec_index_shr_itree elemSz.bytesNat xs idx) Ψ)
    (fun γt args => by
      dsimp only [inbSpec]; iunfold vecIndexShrSpec; iintro ⟨%⟨ha, hm, hal, hnz⟩, Hp, Hs, #Hi, Hwp⟩
      iexists p_v.ptr; isplitr; · ipureintro; exact ⟨ha, rfl, hm, hal, hnz⟩
      iframe Hp Hs Hi Hwp)
    (fun tid γt p_ptr ⟨hpeq, hm, _⟩ => by
      subst hpeq
      iintro ⟨Hp, Hs, #Hi⟩
      ihave Hchk := (hDeref.deref_shr (tid := tid) (γt := γt) (q := q)
        (p_v := p_v) (xs := xs) (w := ws) (u_vec := u_vec) hm) $$ [Hs]
      · iframe Hs Hi
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ ⟨Hs', #Hi'⟩
      iframe Hp Hs' Hi')
    (fun γt p_ptr ⟨hpeq, _⟩ => by
      subst hpeq; iintro ⟨Hp, Hs, #Hi⟩
      isplitr; · ipureintro; rfl
      iframe Hs Hi Hp)
    (fun γt rv => by
      iintro ⟨%hrv, Hs, #Hi, Hp⟩; isplitr; · ipureintro; exact hrv
      iframe Hp Hs Hi)
    (fun γt hnot => by
      iintro Hwp
      have heq : vec_index_shr_itree (Eff := Eff) elemSz.bytesNat xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
        simp [vec_index_shr_itree, hnot]
      rw [heq, wpWith_term_eq]; exact .rfl)
    (fun γt p_ptr ⟨hpeq, hm, hal, hnz⟩ _ _ => by
      subst hpeq; dsimp only [inbSpec]; iunfold vecIndexShrSpec; iintro ⟨⟨Hp, Hs, #Hi⟩, Hwp⟩
      isplitr; · ipureintro; exact ⟨rfl, hm, hal, hnz⟩
      iframe Hp Hs Hi Hwp)
    (fun tid γt rv => by
      dsimp only [inbSpec]; iunfold vecIndexShrSpec
      iintro ⟨%ptr, %cap, %len, %hix, %hiw, %⟨hex, hrv, hpos_i, hinb_i⟩, Hp, H_el, #Hi_el, Hback, Hψ⟩
      subst hrv
      iexists iprop(H_T.shrHiPlace γt q (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2)
          (ws[idx.toNat]'hiw).2 (ws[idx.toNat]'hiw).1 ∗
        live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz)
      isplitl [H_el]; · iframe H_el Hi_el
      isplitr; · ipureintro; exact Hret_deref tid γt ptr hix hiw
      iintro ⟨H_el', _⟩; iexists ptr, cap, len, hix, hiw
      isplitr; · ipureintro; exact ⟨hex, rfl, hpos_i, hinb_i⟩
      iframe Hp H_el' Hi_el Hback Hψ))
  isplitr; · iexact Hlen
  iexact Hinb

/-- **MiniRust CFG `<Vec<T> as IndexMut<usize>>::index_mut` Proof (`vecIndexMut_lfn_spec`)**:
    covers both in-bounds mutable `&mut T` focus (`xs.set idx a'`) and OOB / ZST `.Abort` termination. -/
theorem vecIndexMut_lfn_spec
    (hwide : Target.WidePtrWf T)
    (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (elemRefTy : Ty) (vecSize : Size)
    (hDeref : VecDerefBridge (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) callerPtrTy vecSize)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (func lenFn elemMutFn : Function) (lenName elemMutName : FnName)
    (lenPtr elemMutPtr : ThinPointer (BasicProvenance Unit))
    (t_len t_inb c_len c_idx1 c_idx2 : LocalName)
    (b0 b_check b_inb b_oob b_ret : BbName) (w_len : BbName) (uw_len uw_inb : Option BbName)
    (w_len_stmts : List MiniRust.Statement) (inbCases : SpecMap Int BbName) (inbFallback : BbName)
    (hcaller_mk : callerPtrTy.metaKind = .None)
    (helemRef_lay : elemRefTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)))
    (hwf_elemRef : elemRefTy.Wf T pc.env.prog)
    (hcompat_elemRef : checkAbiCompatibility elemRefTy elemRefTy = .ret true)
    (hwf : func.Wf T pc.env.prog) (hargs : func.args = [ln 1, ln 2]) (hret : func.ret = ln 0) (hstart : func.start = b0)
    (ht_ge : ∀ t ∈ [t_len, t_inb], compare (ln 3) t ≠ .gt)
    (ht_nodup : [ln 0, ln 1, ln 2, t_len, t_inb].Nodup)
    (hf0 : func.locals.get (ln 0) = some elemRefTy) (hf1 : func.locals.get (ln 1) = some (.Ptr callerPtrTy))
    (hf2 : func.locals.get (ln 2) = some (.Int (IntType.usizeTy T)))
    (hf_len : func.locals.get t_len = some (.Int (IntType.usizeTy T)))
    (hf_inb : func.locals.get t_inb = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t_len, .StorageLive t_inb],
      .Call (.Constant (.FnPointer lenName) (.Ptr .FnPtr)) func.calling_convention
        [.ByValue (.Load (.Local (ln 1)))] (.Local t_len) (some w_len) uw_len, .Regular⟩)
    (hbbWLen : func.blocks.get w_len = some ⟨w_len_stmts, .Goto b_check, .Regular⟩)
    (hwLen : w_len_stmts = [] ∨ w_len_stmts = [.Validate (.Local t_len) false])
    (hbbCheck : func.blocks.get b_check = some ⟨
      [.Assign (.Local t_inb) (.BinOp (.Rel .Lt) (.Load (.Local (ln 2))) (.Load (.Local t_len)))],
      .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local t_inb))) inbCases inbFallback, .Regular⟩)
    (hinb_tgt : ∀ b : Bool, (inbCases.get (if b then 1 else 0)).getD inbFallback =
      if b && decide (0 < elemSz.bytesNat) then b_inb else b_oob)
    (hbbOob : func.blocks.get b_oob = some ⟨[], .Intrinsic .Abort [] (.Local (ln 0)) none, .Regular⟩)
    (hbbInb : func.blocks.get b_inb = some ⟨[],
      .Call (.Constant (.FnPointer elemMutName) (.Ptr .FnPtr)) func.calling_convention
        [.InPlace (.Local (ln 1)), .InPlace (.Local (ln 2))] (.Local (ln 0)) (some b_ret) uw_inb, .Regular⟩)
    (hbbRet : func.blocks.get b_ret = some ⟨[.StorageDead t_inb, .StorageDead t_len], .Return, .Regular⟩)
    (hlen_ptr : pc.env.fn_ptrs.get lenName = some lenPtr)
    (hlen_from : (pc.env.fnFromPtr (.Ptr (lenPtr.widen none))).run = .ret (.ok lenFn))
    (hlen_wf : Function.Wf T lenFn pc.env.prog) (hlen_vsz : lenFn.localsValidSize T = true)
    (hlen_conv : func.calling_convention = lenFn.calling_convention)
    (hlen_ret : lenFn.locals.get lenFn.ret = some (.Int (IntType.usizeTy T)))
    (hlen_args : lenFn.args = [c_len]) (hlen_a0 : lenFn.locals.get c_len = some (.Ptr callerPtrTy))
    (hem_ptr : pc.env.fn_ptrs.get elemMutName = some elemMutPtr)
    (hem_from : (pc.env.fnFromPtr (.Ptr (elemMutPtr.widen none))).run = .ret (.ok elemMutFn))
    (hem_wf : Function.Wf T elemMutFn pc.env.prog) (hem_vsz : elemMutFn.localsValidSize T = true)
    (hem_conv : func.calling_convention = elemMutFn.calling_convention)
    (hem_ret : elemMutFn.locals.get elemMutFn.ret = some elemRefTy)
    (hem_args : elemMutFn.args = [c_idx1, c_idx2])
    (hem_a0 : elemMutFn.locals.get c_idx1 = some (.Ptr callerPtrTy))
    (hem_a1 : elemMutFn.locals.get c_idx2 = some (.Int (IntType.usizeTy T))) :
    let lenSpec : LFnSpec GF :=
      { Pre := fun γt args => iprop(⌜args = [(.Ptr p_v.ptr, .Ptr callerPtrTy)]⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
          live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN))
        Post := fun γt rv => iprop(⌜rv = .Int (Int.ofNat xs.length)⌝ ∗
          (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
          live_place_inbounds T p_v vecSize ∗ NaPool γt (↑unsyncN)) }
    let inbSpec := vecIndexMutSpec H_T elemSz elemAl vecSem br hZst callerPtrTy vecSize MSpecs TermPost p_v xs v_vec idx Ψ
    lfn_spec pc TermPost lenFn lenSpec ∗
    (∀ (_ : 0 < elemSz.bytesNat) (_ : idx.toNat < xs.length), lfn_spec pc TermPost elemMutFn inbSpec) ∗
    ⌜∀ (tid : ThreadId) (γt : LLBCThreadId) (ptr : MrPtr) (v_i : LLBCVal)
        (hix : 0 < elemSz.bytesNat ∧ idx.toNat < xs.length),
      H_T.ownHiPlace γt (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2) v_i ∗
        live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz ⊢@{IProp GF}
        WPi embedLangStep tid (ExceptT.run (pc.env.checkValueDerefLang (.Ptr (elemPlace ptr elemSz idx.toNat).ptr) elemRefTy)) @>
          langH T (threadWP pc.env TermPost) NoErrPost; ⊤ {{ fun () =>
          iprop(H_T.ownHiPlace γt (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2) v_i ∗
            live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz) }}⌝ ⊢@{IProp GF}
      lfn_spec pc TermPost func inbSpec := by
  intro lenSpec inbSpec
  iintro ⟨#Hlen, #Hinb, %Hret_deref⟩
  iapply (vecIdx_dispatch_lfn_spec hwide pc TermPost elemSz callerPtrTy elemRefTy xs.length idx
    func lenFn elemMutFn lenName elemMutName lenPtr elemMutPtr t_len t_inb c_len c_idx1 c_idx2
    b0 b_check b_inb b_oob b_ret w_len uw_len uw_inb w_len_stmts inbCases inbFallback
    hcaller_mk helemRef_lay hwf_elemRef hcompat_elemRef hwf hargs hret hstart ht_ge ht_nodup
    hf0 hf1 hf2 hf_len hf_inb hbb0 hbbWLen hwLen hbbCheck hinb_tgt hbbOob hbbInb hbbRet
    hlen_ptr hlen_from hlen_wf hlen_vsz hlen_conv hlen_ret hlen_args hlen_a0
    hem_ptr hem_from hem_wf hem_vsz hem_conv hem_ret hem_args hem_a0 hem_a1
    inbSpec lenSpec inbSpec
    (fun p_ptr => p_ptr = p_v.ptr ∧ p_v.ptr.metadata = none ∧ p_v.aligned = true ∧ p_v.ptr.thin_pointer.addr ≠ 0)
    (fun γt => iprop(NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_v xs v_vec ∗
      live_place_inbounds T p_v vecSize))
    (fun γt => wpWith (MSpecs γt) ⊤ TermPost (vec_index_mut_itree elemSz.bytesNat xs idx) Ψ)
    (fun γt args => by
      dsimp only [inbSpec]; iunfold vecIndexMutSpec; iintro ⟨%⟨ha, hm, hal, hnz⟩, Hp, Ho, #Hi, Hwp⟩
      iexists p_v.ptr; isplitr; · ipureintro; exact ⟨ha, rfl, hm, hal, hnz⟩
      iframe Hp Ho Hi Hwp)
    (fun tid γt p_ptr ⟨hpeq, hm, _⟩ => by
      subst hpeq
      iintro ⟨Hp, Ho, #Hi⟩
      ihave Hchk := (hDeref.deref_own (tid := tid) (γt := γt)
        (p_v := p_v) (xs := xs) (v_vec := v_vec) hm) $$ [Ho]
      · iframe Ho Hi
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ ⟨Ho', #Hi'⟩
      iframe Hp Ho' Hi')
    (fun γt p_ptr ⟨hpeq, _⟩ => by
      subst hpeq; iintro ⟨Hp, Ho, #Hi⟩
      isplitr; · ipureintro; rfl
      iframe Ho Hi Hp)
    (fun γt rv => by
      iintro ⟨%hrv, Ho, #Hi, Hp⟩; isplitr; · ipureintro; exact hrv
      iframe Hp Ho Hi)
    (fun γt hnot => by
      iintro Hwp
      have heq : vec_index_mut_itree (Eff := Eff) elemSz.bytesNat xs idx = _root_.MiniRust.Iris.TermE.term .Abort := by
        simp [vec_index_mut_itree, hnot]
      rw [heq, wpWith_term_eq]; exact .rfl)
    (fun γt p_ptr ⟨hpeq, hm, hal, hnz⟩ _ _ => by
      subst hpeq; dsimp only [inbSpec]; iunfold vecIndexMutSpec; iintro ⟨⟨Hp, Ho, #Hi⟩, Hwp⟩
      isplitr; · ipureintro; exact ⟨rfl, hm, hal, hnz⟩
      iframe Hp Ho Hi Hwp)
    (fun tid γt rv => by
      dsimp only [inbSpec]; iunfold vecIndexMutSpec
      iintro ⟨%ptr, %cap, %len, %v_i, %hix, %⟨hex, hrv, hpos_i, hinb_i⟩, Hp, H_el, #Hi_el, Hback, Hψ⟩
      subst hrv
      iexists iprop(H_T.ownHiPlace γt (elemPlace ptr elemSz idx.toNat) (xs[idx.toNat]'hix.2) v_i ∗
        live_place_inbounds T (elemPlace ptr elemSz idx.toNat) elemSz)
      isplitl [H_el]; · iframe H_el Hi_el
      isplitr; · ipureintro; exact Hret_deref tid γt ptr v_i hix
      iintro ⟨H_el', _⟩; iexists ptr, cap, len, v_i, hix
      isplitr; · ipureintro; exact ⟨hex, rfl, hpos_i, hinb_i⟩
      iframe Hp H_el' Hi_el Hback Hψ))
  isplitr; · iexact Hlen
  iexact Hinb

end VecPopAndIndexSpecs

section VecX86_64Specs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {Eff : _root_.ITree.Effect.{0}}

private def vecPopCanonMrVal (ptr : MrPtr) (cap len : Int) : MrValue :=
  .Tuple [.Ptr ptr, .Int cap, .Int len]

private def vecPopCanonLLBCVal (ptr : MrPtr) (cap len : Int) : LLBCVal :=
  .tuple [.rawPtr ptr, .int cap, .int len]

omit [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem vecPop_pure_keep {P : IProp GF} {φ : Prop} (h : P ⊢@{IProp GF} ⌜φ⌝) :
    P ⊢@{IProp GF} ⌜φ⌝ ∗ P :=
  (BI.and_intro h .rfl).trans <| BI.imp_elim <| BI.pure_elim' fun hφ =>
    BI.imp_intro <| BI.and_elim_r.trans (by iintro HP; isplitr; · { ipureintro; exact hφ }; iexact HP)

theorem vecDerefBridge_x86_64 {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (vecPointee : PointeeInfo)
    (hsafe : callerPtrTy.safePointee = some vecPointee)
    (hpt_lay : vecPointee.layout = .Sized (Size.fromBytesConst 24) (⟨3⟩ : Align)) :
    VecDerefBridge (vecHiTyRel H_T elemSz elemAl hZst) callerPtrTy (Size.fromBytesConst 24) where
  deref_own := by
    intro SpawnOblig tid γt p_v xs v_vec hmeta
    have h_unfold : (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_v xs v_vec ⊣⊢@{IProp GF}
        vecOwnRel H_T elemSz elemAl γt xs v_vec ∗ (vecSemTyInterp_x86_64 pc).ownPlace γt p_v v_vec := .rfl
    iintro ⟨Hown_hi, #Hinb⟩
    icases h_unfold.mp $$ Hown_hi with ⟨Hown, Hpl⟩
    icases vecOps_ownRel_extract_header H_T elemSz elemAl γt xs v_vec $$ Hown with
      ⟨%ptr, %cap, %len, %⟨hex, _⟩, Hown⟩
    have h_nl : vecOwnRel H_T elemSz elemAl γt xs v_vec ⊢@{IProp GF} ⌜v_vec.hasNoLoans = true⌝ := by
      change (vecHiTyRel H_T elemSz elemAl hZst).ownRel γt xs v_vec ⊢@{IProp GF} ⌜v_vec.hasNoLoans = true⌝
      iintro H; icases (vecHiTyRel H_T elemSz elemAl hZst).ownRel_wf γt xs v_vec $$ H with %hwf
      ipureintro; exact hwf.2.1
    icases (vecPop_pure_keep h_nl) $$ Hown with ⟨%hnl, Hown⟩
    have hno_loan : v_vec.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hnl
    cases hv : v_vec with
    | tuple fs =>
      subst hv
      dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
      rw [hno_loan]
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpl with ⟨%mv, Hpts, %hp, %hsh⟩
      have hlay : (vecResolvedTy X86_64).ty.layout? X86_64 =
          some (.Sized (Size.fromBytesConst 24) (⟨3⟩ : Align)) := rfl
      have hsz : pc.env.computeSize vecPointee.layout p_v.ptr.metadata = .ret (Size.fromBytesConst 24) := by
        rw [hpt_lay, hmeta]; rfl
      ihave Hchk := live_checkValueDeref_ptr_sized SpawnOblig NoErrPost tid pc.env p_v (.own 1) mv
        (vecResolvedTy X86_64).ty callerPtrTy vecPointee (Size.fromBytesConst 24) ⟨3⟩ hsafe hsz hlay $$ [Hpts]
      · iframe Hpts Hinb
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ ⟨Hpts', #Hinb'⟩
      isplitl [Hown Hpts']
      · iapply h_unfold.mpr
        isplitl [Hown]; · iexact Hown
        dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]; rw [hno_loan]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists mv; isplitl [Hpts']; · iexact Hpts'
        isplitr; · ipureintro; exact hp
        · ipureintro; exact hsh
      · iexact Hinb'
    | _ => simp [extractVecFields?, hv] at hex
  deref_shr := by
    intro SpawnOblig tid γt q p_v xs w u_vec hmeta
    have h_unfold : (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_v xs w u_vec ⊣⊢@{IProp GF}
        vecShrRel H_T elemSz elemAl γt q xs w u_vec ∗ (vecSemTyInterp_x86_64 pc).shrPlace γt q p_v u_vec := .rfl
    iintro ⟨Hshr_hi, #Hinb⟩
    icases h_unfold.mp $$ Hshr_hi with ⟨Hshr, Hpl⟩
    icases vecOps_shrRel_extract_header H_T elemSz elemAl γt q xs w u_vec $$ Hshr with
      ⟨%ptr, %cap, %len, %⟨hex, _⟩, Hshr⟩
    have h_nl : vecShrRel H_T elemSz elemAl γt q xs w u_vec ⊢@{IProp GF} ⌜u_vec.hasNoLoans = true⌝ := by
      change (vecHiTyRel H_T elemSz elemAl hZst).shrRel γt q xs w u_vec ⊢@{IProp GF} ⌜u_vec.hasNoLoans = true⌝
      iintro H; icases (vecHiTyRel H_T elemSz elemAl hZst).shrRel_wf γt q xs w u_vec $$ H with %hwf
      ipureintro; exact hwf.1
    icases (vecPop_pure_keep h_nl) $$ Hshr with ⟨%hnl, Hshr⟩
    have hno_loan : u_vec.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hnl
    cases hu : u_vec with
    | tuple fs =>
      subst hu
      dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
      rw [hno_loan]
      simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hpl with ⟨%mv, Hpts, %hp, %hsh⟩
      have hlay : (vecResolvedTy X86_64).ty.layout? X86_64 =
          some (.Sized (Size.fromBytesConst 24) (⟨3⟩ : Align)) := rfl
      have hsz : pc.env.computeSize vecPointee.layout p_v.ptr.metadata = .ret (Size.fromBytesConst 24) := by
        rw [hpt_lay, hmeta]; rfl
      ihave Hchk := live_checkValueDeref_ptr_sized SpawnOblig NoErrPost tid pc.env p_v (.own q) mv
        (vecResolvedTy X86_64).ty callerPtrTy vecPointee (Size.fromBytesConst 24) ⟨3⟩ hsafe hsz hlay $$ [Hpts]
      · iframe Hpts Hinb
      iapply IrisITree.wpi_wand $$ Hchk; iintro %_ ⟨Hpts', #Hinb'⟩
      isplitl [Hshr Hpts']
      · iapply h_unfold.mpr
        isplitl [Hshr]; · iexact Hshr
        dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]; rw [hno_loan]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexists mv; isplitl [Hpts']; · iexact Hpts'
        isplitr; · ipureintro; exact hp
        · ipureintro; exact hsh
      · iexact Hinb'
    | _ => simp [extractVecFields?, hu] at hex

/-- Specialization of `vecPopSpec` to canonical `X86_64` `vecHiTyRel`. -/
noncomputable abbrev vecPopHiRelSpec {pc : ProgCtx X86_64}
    (H_T H_opt : HiTyRel X86_64 GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy)
    (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF) : LFnSpec GF :=
  vecPopSpec H_T H_opt optSpec elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc)
    hZst callerPtrTy (Size.fromBytesConst 24) MSpecs TermPost p_v xs Ψ

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Layer-2 `Vec::pop` step for canonical `X86_64` `vecPopHiRelSpec` when `xs = init ++ [last]`:
    handles BOTH ZST (`elemSz.bytesNat = 0`) and non-ZST (`elemSz.bytesNat ≠ 0`) uniformly,
    updating `p_v`'s physical header `len := init.length` and returning `Some(mv_last)`. -/
theorem vecPop_snoc_canon_step {pc : ProgCtx X86_64}
    (H_T H_opt : HiTyRel X86_64 GF Eff pc) (optSpec : VecPopOptionSpec H_T H_opt)
    (elemSz : Size) (elemAl : Align)
    (hzPop : elemSz.bytesNat = 0 → VecZstPopSpec H_T)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (γt : LLBCThreadId) (p_v : MrPlace) (init : List H_T.HiTy) (last : H_T.HiTy) (v_vec : LLBCVal)
    (Ψ : Option H_T.HiTy × List H_T.HiTy → IProp GF) :
    (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_v (init ++ [last]) v_vec ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (init ++ [last])) Ψ ⊢@{IProp GF}
      |={⊤}=> ∃ (ptr : MrPtr) (cap : Int) (mv_last : MrValue) (v_new : LLBCVal),
        ⌜extractVecFields? v_vec = some (ptr, cap, Int.ofNat (init.length + 1)) ∧
          (if elemSz.bytesNat == 0 then cap = 0 else Int.ofNat (init.length + 1) ≤ cap) ∧
          VecHeaderPure X86_64 elemAl ptr cap (Int.ofNat init.length) init.length⌝ ∗
        live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr cap (Int.ofNat (init.length + 1))) (vecCanonTy X86_64) ∗
        (live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr cap (Int.ofNat init.length)) (vecCanonTy X86_64) -∗
          H_opt.hiOwnVal γt (optSpec.toOpt (some last)) (optSpec.mkSome mv_last) ∗
          val_valid X86_64 pc.env (optSpec.mkSome mv_last) H_opt.semInterp.resolvedTy.ty ∗
          (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_v init v_new ∗
          Ψ (some last, init)) := by
  have h_unfold : ∀ xs' v', (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_v xs' v' ⊣⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt xs' v' ∗ (vecSemTyInterp_x86_64 pc).ownPlace γt p_v v' := fun _ _ => .rfl
  iintro ⟨Hown_hi, Hwp⟩
  icases (h_unfold (init ++ [last]) v_vec).mp $$ Hown_hi with ⟨Hown, Hpl⟩
  imod (show wpWith (MSpecs γt) ⊤ TermPost (vec_pop_itree (Eff := Eff) (init ++ [last])) Ψ ⊢@{IProp GF}
      |={⊤}=> Ψ (some last, init) by rw [vec_pop_itree_snoc, wpWith_pure]) $$ Hwp with Hψ
  icases vecOps_ownRel_extract_header H_T elemSz elemAl γt (init ++ [last]) v_vec $$ Hown with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hbr⟩, Hown⟩
  have hlen_eq : len = Int.ofNat (init.length + 1) := by simpa using hhdr.1
  rw [hlen_eq] at hex hhdr hbr
  have hex_new : extractVecFields? (vecPopCanonLLBCVal ptr cap (Int.ofNat init.length)) =
      some (ptr, cap, Int.ofNat init.length) := rfl
  have hcan : (IntType.usizeTy X86_64).canRepresent (Int.ofNat (init.length + 1)) = true :=
    hlen_eq ▸ hhdr.2.2.1
  have hrep_init : (IntType.usizeTy X86_64).canRepresent (Int.ofNat init.length) = true :=
    vecPop_usize_canRep_mono (Nat.le_succ _) hcan
  have hhdr_new : VecHeaderPure X86_64 elemAl ptr cap (Int.ofNat init.length) init.length :=
    ⟨rfl, hhdr.2.1, hrep_init, hhdr.2.2.2.1, hhdr.2.2.2.2⟩
  have h_nl : vecOwnRel H_T elemSz elemAl γt (init ++ [last]) v_vec ⊢@{IProp GF}
      ⌜v_vec.hasNoLoans = true⌝ := by
    change (vecHiTyRel H_T elemSz elemAl hZst).ownRel γt (init ++ [last]) v_vec ⊢@{IProp GF}
      ⌜v_vec.hasNoLoans = true⌝
    iintro H; icases (vecHiTyRel H_T elemSz elemAl hZst).ownRel_wf γt (init ++ [last]) v_vec $$ H with %hwf
    ipureintro; exact hwf.2.1
  icases (vecPop_pure_keep h_nl) $$ Hown with ⟨%hnl, Hown⟩
  have hno_loan : v_vec.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hnl
  cases hv : v_vec with
  | tuple fs =>
    subst hv
    dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
    rw [hno_loan]
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hpl with ⟨%mv_old, Hpts_old, %hp_old, %_⟩
    rcases hp_old with ⟨ptr', cap', len', hex', rfl, hinb', hmeta', hcap', hlen'⟩
    rw [hex] at hex'; cases hex'
    imodintro
    by_cases hz : elemSz.bytesNat = 0
    · have hcap0 : cap = 0 := by simpa [hz] using hbr
      subst hcap0
      icases (vecOwnRel_pop_snoc_zst H_T (hzPop hz) elemSz elemAl hz γt init last hex hex_new) $$
        Hown with ⟨%mv_last, #Hv_last, Hhi_last, Hown_new⟩
      iexists ptr, 0, mv_last, (vecPopCanonLLBCVal ptr 0 (Int.ofNat init.length))
      isplitr; · ipureintro; exact ⟨hex, by simp [hz], hhdr_new⟩
      isplitl [Hpts_old]
      · have hpts_cast : live_place_pts X86_64 pc.env p_v (.own 1) (.Tuple [.Ptr ptr, .Int 0, .Int (Int.ofNat (init.length + 1))]) (vecResolvedTy X86_64).ty ⊢@{IProp GF}
            live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr 0 (Int.ofNat (init.length + 1))) (vecCanonTy X86_64) := .rfl
        iapply hpts_cast; iexact Hpts_old
      iintro Hpts_new
      ihave Hopt := optSpec.some_hiOwnVal γt last mv_last $$ [Hhi_last]
      · isplitr; · iexact Hv_last
        iexact Hhi_last
      ihave #Hv_opt := optSpec.some_valid mv_last $$ Hv_last
      isplitl [Hopt]; · iexact Hopt
      isplitr; · iexact Hv_opt
      isplitl [Hown_new Hpts_new]
      · iapply (h_unfold init (vecPopCanonLLBCVal ptr 0 (Int.ofNat init.length))).mpr
        isplitl [Hown_new]; · iexact Hown_new
        have hnl_new : (vecPopCanonLLBCVal ptr 0 (Int.ofNat init.length)).hasOuterLoan = false := by
          simp [vecPopCanonLLBCVal, LLBCVal.hasOuterLoan_tuple, LLBCVal.hasOuterLoan]
        dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp, vecPopCanonLLBCVal] at hnl_new ⊢
        rw [hnl_new]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_new : ∃ ptr' cap' len',
            extractVecFields? (vecPopCanonLLBCVal ptr 0 (Int.ofNat init.length)) = some (ptr', cap', len') ∧
            vecPopCanonMrVal ptr 0 (Int.ofNat init.length) = .Tuple [.Ptr ptr', .Int cap', .Int len'] ∧
            SpecInt.inBounds ptr'.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr'.metadata = none ∧
            (IntType.usizeTy X86_64).canRepresent cap' = true ∧
            (IntType.usizeTy X86_64).canRepresent len' = true :=
          ⟨ptr, 0, Int.ofNat init.length, rfl, rfl, hinb', hmeta', hcap', hrep_init⟩
        iexists (vecPopCanonMrVal ptr 0 (Int.ofNat init.length))
        isplitl [Hpts_new]
        · have hpts_cast' : live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr 0 (Int.ofNat init.length)) (vecCanonTy X86_64) ⊢@{IProp GF}
              live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr 0 (Int.ofNat init.length)) (vecResolvedTy X86_64).ty := .rfl
          iapply hpts_cast'; iexact Hpts_new
        isplitr; · ipureintro; exact hp_new
        · ipureintro; exact ⟨vecPopCanonMrVal ptr 0 (Int.ofNat init.length), hp_new⟩
      · iexact Hψ
    · have hbr' : Int.ofNat (init.length + 1) ≤ cap := by simpa [hz] using hbr
      icases (vecOwnRel_pop_snoc_nonZst H_T elemSz elemAl hz hsized hlay γt init last hex hex_new) $$
        Hown with ⟨%mv_last, %_, #Hv_last, Hhi_last, Hown_new⟩
      iexists ptr, cap, mv_last, (vecPopCanonLLBCVal ptr cap (Int.ofNat init.length))
      isplitr; · ipureintro; refine ⟨hex, ?_, hhdr_new⟩; rw [beq_false_of_ne hz]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hbr'
      isplitl [Hpts_old]
      · have hpts_cast : live_place_pts X86_64 pc.env p_v (.own 1) (.Tuple [.Ptr ptr, .Int cap, .Int (Int.ofNat (init.length + 1))]) (vecResolvedTy X86_64).ty ⊢@{IProp GF}
            live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr cap (Int.ofNat (init.length + 1))) (vecCanonTy X86_64) := .rfl
        iapply hpts_cast; iexact Hpts_old
      iintro Hpts_new
      ihave Hopt := optSpec.some_hiOwnVal γt last mv_last $$ [Hhi_last]
      · isplitr; · iexact Hv_last
        iexact Hhi_last
      ihave #Hv_opt := optSpec.some_valid mv_last $$ Hv_last
      isplitl [Hopt]; · iexact Hopt
      isplitr; · iexact Hv_opt
      isplitl [Hown_new Hpts_new]
      · iapply (h_unfold init (vecPopCanonLLBCVal ptr cap (Int.ofNat init.length))).mpr
        isplitl [Hown_new]; · iexact Hown_new
        have hnl_new : (vecPopCanonLLBCVal ptr cap (Int.ofNat init.length)).hasOuterLoan = false := by
          simp [vecPopCanonLLBCVal, LLBCVal.hasOuterLoan_tuple, LLBCVal.hasOuterLoan]
        dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp, vecPopCanonLLBCVal] at hnl_new ⊢
        rw [hnl_new]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_new : ∃ ptr' cap' len',
            extractVecFields? (vecPopCanonLLBCVal ptr cap (Int.ofNat init.length)) = some (ptr', cap', len') ∧
            vecPopCanonMrVal ptr cap (Int.ofNat init.length) = .Tuple [.Ptr ptr', .Int cap', .Int len'] ∧
            SpecInt.inBounds ptr'.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
            ptr'.metadata = none ∧
            (IntType.usizeTy X86_64).canRepresent cap' = true ∧
            (IntType.usizeTy X86_64).canRepresent len' = true :=
          ⟨ptr, cap, Int.ofNat init.length, rfl, rfl, hinb', hmeta', hcap', hrep_init⟩
        iexists (vecPopCanonMrVal ptr cap (Int.ofNat init.length))
        isplitl [Hpts_new]
        · have hpts_cast' : live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr cap (Int.ofNat init.length)) (vecCanonTy X86_64) ⊢@{IProp GF}
              live_place_pts X86_64 pc.env p_v (.own 1) (vecPopCanonMrVal ptr cap (Int.ofNat init.length)) (vecResolvedTy X86_64).ty := .rfl
          iapply hpts_cast'; iexact Hpts_new
        isplitr; · ipureintro; exact hp_new
        · ipureintro; exact ⟨vecPopCanonMrVal ptr cap (Int.ofNat init.length), hp_new⟩
      · iexact Hψ
  | _ => simp [extractVecFields?, hv] at hex

/-- Specialization of `vecIndexShrSpec` to canonical `X86_64` `vecHiTyRel`. -/
noncomputable abbrev vecIndexShrHiRelSpec {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (q : Qp) (p_v : MrPlace) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u_vec : LLBCVal) (idx : Usize64) (Ψ : H_T.HiTy → IProp GF) : LFnSpec GF :=
  vecIndexShrSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    callerPtrTy (Size.fromBytesConst 24) MSpecs TermPost q p_v xs ws u_vec idx Ψ

/-- Specialization of `vecIndexMutSpec` to canonical `X86_64` `vecHiTyRel`. -/
noncomputable abbrev vecIndexMutHiRelSpec {pc : ProgCtx X86_64}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (p_v : MrPlace) (xs : List H_T.HiTy) (v_vec : LLBCVal) (idx : Usize64)
    (Ψ : (H_T.HiTy × (H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF :=
  vecIndexMutSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    callerPtrTy (Size.fromBytesConst 24) MSpecs TermPost p_v xs v_vec idx Ψ

end VecX86_64Specs

end Aeneas.Stdlib
