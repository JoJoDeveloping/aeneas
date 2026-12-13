/-
  Core `Vec<T, Global> ↔ List α` Weakest-Precondition Foundation (`Aeneas.Stdlib.VecCoreWPCore`).

  Implements `M69a` (`VecCoreWPCore.lean`, zero `OwnVal*`/`OwnState*` imports so `M69` can wrap
  into `ExternFunCharon` while `M70`/`M71` build directly on this module):
  - **Section 1**: `Usize64` and canonical Layer-1 `ITree` models shared across `M69`/`M70`/`M71`:
      `vec_new_itree`, `vecWithCapSafeBound`, `vec_with_capacity_itree`, `vec_len_itree`,
      `vec_is_empty_itree`, `vec_capacity_model`, `vec_as_slice_itree` (`R4-P1-3`),
      `vec_as_mut_slice_itree` (`R4-P1-3`), `vec_drop_elems_itree`, `vec_clear_itree`,
      plus `wpWith` / `wp` reduction rules.
  - **Section 2**: `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`/`lfn_wp`/`lfn_spec` combinators,
      `NonNull::dangling()` and heap-buffer (`stackSlotTok` + `live_place_pts_uninit` ↔
      `alloc_info` + `liveSlicePtsUninit`) constructors/destructors for `vecOwnRel` / `hiOwnVal`,
      header/slice-inbounds accessors, and element-drop `clear` recombination (`vecOwnRel_clear_*`).
  - **Section 3**: `RawVec::new_in`, `RawVecInner::with_capacity_in`, `allocate_in`, and
      `NonNull::dangling` helper `LFnSpec`s & `lfn_wp`/`lfn_spec` proofs wiring `sglob.inv`
      (`PromotedCache4`) and `StdAllocLayoutWP`.
  - **Section 4**: `NaPool γt (↑unsyncN)`-absorbing `LFnSpec`s & `lfn_wp`/`lfn_spec` proofs for
      `Vec::new`, `Vec::with_capacity`, `Vec::len`, `Vec::is_empty`, `Vec::capacity`,
      `Vec::as_slice` / `Deref::deref`, `Vec::as_mut_slice` / `DerefMut::deref_mut`,
      and `Vec::clear` (both `[HiPureDrop H_T]` and element-drop loop).
  - **Section 5**: Silent kernel sanity canaries.
-/
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.PromotedCache4
import Proofs.Aeneas.IrisWP.StaticGlobals
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.Std.ScalarOps
import Proofs.Aeneas.Std.AeneasStdBridge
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
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.ITree _root_.Aeneas.IrisWP

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: `Usize64` & Canonical Layer-1 `ITree` Models for Core `Vec<T>` Operations -/

section Layer1VecModels

/-- Canonical 64-bit unsigned pointer-sized machine scalar (`Aeneas.Std.Usize`). -/
abbrev Usize64 : Type := _root_.Aeneas.Std.Usize

/-- `2^64 - 1` as a `Nat` (`usize::MAX` on 64-bit targets). -/
def vecUsizeMaxNat : Nat := 2^64 - 1

/-- `2^63 - 1` as a `Nat` (`isize::MAX` on 64-bit targets). -/
def vecIsizeMaxNat : Nat := 2^63 - 1

theorem vecUsizeMaxNat_eq_stdUsizeMax : Int.ofNat vecUsizeMaxNat = stdUsizeMax := rfl

theorem vecIsizeMaxNat_eq_vecIsizeMax : Int.ofNat vecIsizeMaxNat = vecIsizeMax := rfl

theorem vecIsizeMax_eq_stdIsizeMax : vecIsizeMax = stdIsizeMax := rfl

/-- Construct `Usize64` from a bounded natural number `n < 2^64`. -/
def usize64OfNat (n : Nat) (_h : n < 2^64 := by omega) : Usize64 :=
  ⟨BitVec.ofNat 64 n⟩

@[simp] theorem usize64OfNat_toNat {n : Nat} (h : n < 2^64) :
    (usize64OfNat n h).toNat = n := by
  simp [usize64OfNat, UScalar.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

@[simp] theorem usize64OfNat_val {n : Nat} (h : n < 2^64) :
    (usize64OfNat n h).val = Int.ofNat n := by
  simp [UScalar.val_eq_toNat, usize64OfNat_toNat h]

theorem x86_64_usize_canRepresent_iff (z : Int) :
    (IntType.usizeTy X86_64).canRepresent z = true ↔ 0 ≤ z ∧ z < (2 : Int) ^ 64 := by
  change u64IntTy.canRepresent z = true ↔ 0 ≤ z ∧ z < (2 : Int) ^ 64
  simpa using (u64_canRepresent_iff z)

theorem x86_64_usize_canRepresent_ofNat {n : Nat} (hn : n < 2^64) :
    (IntType.usizeTy X86_64).canRepresent (Int.ofNat n) = true := by
  rw [x86_64_usize_canRepresent_iff]
  exact ⟨Int.natCast_nonneg n, by simpa using Int.ofNat_lt.mpr hn⟩

theorem x86_64_usize_canRepresent_toNat_lt {z : Int}
    (hz : (IntType.usizeTy X86_64).canRepresent z = true) :
    0 ≤ z ∧ z.toNat < 2^64 := by
  rw [x86_64_usize_canRepresent_iff] at hz
  exact ⟨hz.1, by omega⟩

/-- Construct `RustLayout` directly from MiniRust sized layout `(sz, al)`. -/
def rustLayoutOfSized (sz : Size) (al : Align) : RustLayout :=
  ⟨sz.bytesNat, al.bytesNat⟩

@[simp] theorem rustLayoutOfSized_size (sz : Size) (al : Align) :
    (rustLayoutOfSized sz al).size = sz.bytesNat := rfl

@[simp] theorem rustLayoutOfSized_align (sz : Size) (al : Align) :
    (rustLayoutOfSized sz al).align = al.bytesNat := rfl

/-- Canonical Layer-1 `ITree` model for `Vec::new() -> Vec<T>` (`pure []`). -/
def vec_new_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  pure []

/-- Exact `RawVecInner::with_capacity_in` safety bound for `Vec::with_capacity(cap)`:
    ZSTs (`lay_T.size == 0`) succeed for all `cap`; non-ZSTs require
    `cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1)`. -/
def vecWithCapSafeBound (lay_T : RustLayout) (cap : Nat) : Bool :=
  if lay_T.size == 0 then
    true
  else
    decide (cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1))

theorem vecWithCapSafeBound_zst {lay_T : RustLayout} (cap : Nat) (hz : lay_T.size = 0) :
    vecWithCapSafeBound lay_T cap = true := by simp [vecWithCapSafeBound, hz]

theorem vecWithCapSafeBound_nonZst {lay_T : RustLayout} (cap : Nat) (hnz : lay_T.size ≠ 0) :
    vecWithCapSafeBound lay_T cap = decide (cap * lay_T.size ≤ (2^63 - 1) - (lay_T.align - 1)) := by
  simp [vecWithCapSafeBound, hnz]

theorem vecWithCapSafeBound_iff_int {lay_T : RustLayout} {cap : Usize64}
    (hal : 1 ≤ lay_T.align) (hal_ub : lay_T.align ≤ 2^63 ∨ 0 < cap.toNat) (hnz : lay_T.size ≠ 0) :
    vecWithCapSafeBound lay_T cap.toNat = true ↔
      cap.val * Int.ofNat lay_T.size ≤ vecIsizeMax - (Int.ofNat lay_T.align - 1) := by
  rw [vecWithCapSafeBound_nonZst cap.toNat hnz, decide_eq_true_eq, UScalar.val_eq_toNat]
  unfold vecIsizeMax
  have h1 : Int.ofNat (cap.toNat * lay_T.size) = Int.ofNat cap.toNat * Int.ofNat lay_T.size := Int.natCast_mul _ _
  rw [← h1]
  constructor
  · intro h
    have hmul_pos : lay_T.align ≤ 2^63 := by
      rcases hal_ub with hub | hcp
      · exact hub
      · have hpos : 0 < cap.toNat * lay_T.size := Nat.mul_pos hcp (Nat.pos_of_ne_zero hnz)
        omega
    have h2 : Int.ofNat ((2^63 - 1) - (lay_T.align - 1)) = 9223372036854775807 - (Int.ofNat lay_T.align - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [← h2]; exact Int.ofNat_le.mpr h
  · intro h
    have hpos : (0 : Int) ≤ Int.ofNat (cap.toNat * lay_T.size) := Int.natCast_nonneg _
    have hle_nat : lay_T.align ≤ 2^63 := by simp only [Int.ofNat_eq_natCast] at h hpos; omega
    have h2 : Int.ofNat ((2^63 - 1) - (lay_T.align - 1)) = 9223372036854775807 - (Int.ofNat lay_T.align - 1) := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [← h2] at h; exact Int.ofNat_le.mp h

/-- Canonical Layer-1 `ITree` model for `Vec::with_capacity(cap) -> Vec<T>`:
    returns `pure []` for ZSTs or when `cap * lay_T.size ≤ isize::MAX - (lay_T.align - 1)`,
    and deterministically aborts (`TermE.term .Abort`) on capacity overflow. -/
def vec_with_capacity_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (cap : Usize64) : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  if vecWithCapSafeBound lay_T cap.toNat then Pure.pure [] else _root_.Aeneas.ITree.panic

@[simp] theorem vec_with_capacity_itree_safe {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {cap : Usize64} (hsafe : vecWithCapSafeBound lay_T cap.toNat = true) :
    vec_with_capacity_itree (Eff := Eff) (α := α) lay_T cap = Pure.pure [] := by
  simp [vec_with_capacity_itree, hsafe]

@[simp] theorem vec_with_capacity_itree_overflow {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} {cap : Usize64} (hfail : vecWithCapSafeBound lay_T cap.toNat = false) :
    vec_with_capacity_itree (Eff := Eff) (α := α) lay_T cap = _root_.Aeneas.ITree.panic := by
  simp [vec_with_capacity_itree, hfail]

/-- Canonical Layer-1 `ITree` model for `Vec::len(&self) -> usize`. -/
def vec_len_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Usize64 :=
  if h : xs.length < 2^64 then Pure.pure (usize64OfNat xs.length h) else _root_.Aeneas.ITree.panic

@[simp] theorem vec_len_itree_ok {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {xs : List α} (hlt : xs.length < 2^64) :
    vec_len_itree (Eff := Eff) xs = Pure.pure (usize64OfNat xs.length hlt) := by simp [vec_len_itree, hlt]

@[simp] theorem vec_len_itree_overflow {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {xs : List α} (hge : ¬ xs.length < 2^64) :
    vec_len_itree (Eff := Eff) xs = _root_.Aeneas.ITree.panic := by simp [vec_len_itree, hge]

/-- Canonical Layer-1 `ITree` model for `Vec::is_empty(&self) -> bool`. -/
def vec_is_empty_itree {Eff : _root_.ITree.Effect.{0}} {α : Type} (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) Bool := Pure.pure xs.isEmpty

/-- Layer-1 relational postcondition model for `Vec::capacity(&self) -> usize`:
    for ZSTs (`lay_T.size == 0`), returns `usize::MAX` (`2^64 - 1`);
    for non-ZSTs, satisfies `xs.length ≤ capOut.toNat`. -/
def vec_capacity_model (lay_T : RustLayout) {α : Type} (xs : List α) (capOut : Usize64) : Prop :=
  if lay_T.size == 0 then capOut.val = stdUsizeMax else xs.length ≤ capOut.toNat

theorem vec_capacity_model_zst {lay_T : RustLayout} {α : Type} {xs : List α} {capOut : Usize64}
    (hz : lay_T.size = 0) : vec_capacity_model lay_T xs capOut ↔ capOut.val = stdUsizeMax := by
  simp [vec_capacity_model, hz]

theorem vec_capacity_model_nonZst {lay_T : RustLayout} {α : Type} {xs : List α} {capOut : Usize64}
    (hnz : lay_T.size ≠ 0) : vec_capacity_model lay_T xs capOut ↔ xs.length ≤ capOut.toNat := by
  simp [vec_capacity_model, hnz]

/-- Canonical Layer-1 `ITree` model for `Vec::as_slice(&self)` / `<Vec<T> as Deref>::deref`,
    enforcing the `R4-P1-3` non-ZST guard (`if lay_T.size == 0 then TermE.term .Abort else pure xs`). -/
def vec_as_slice_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (xs : List α) : _root_.ITree.ITree (termE ⊕ₑ Eff) (List α) :=
  if lay_T.size == 0 then _root_.Aeneas.ITree.panic else Pure.pure xs

@[simp] theorem vec_as_slice_itree_zst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (xs : List α) (hz : lay_T.size = 0) :
    vec_as_slice_itree (Eff := Eff) lay_T xs = _root_.Aeneas.ITree.panic := by simp [vec_as_slice_itree, hz]

@[simp] theorem vec_as_slice_itree_nonZst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (xs : List α) (hpos : 0 < lay_T.size) :
    vec_as_slice_itree (Eff := Eff) lay_T xs = Pure.pure xs := by
  have hne : (lay_T.size == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [vec_as_slice_itree, hne]

/-- Canonical Layer-1 `ITree` model for `Vec::as_mut_slice(&mut self)` / `DerefMut::deref_mut`,
    guarding `lay_T.size == 0` (`R4-P1-3`) and validating preserved slice length `xs'.length = xs.length`
    in its backward give-back continuation. -/
def vec_as_mut_slice_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (lay_T : RustLayout) (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (List α × (List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) :=
  if lay_T.size == 0 then _root_.Aeneas.ITree.panic
  else Pure.pure (xs, fun xs' => if xs'.length == xs.length then Pure.pure xs' else _root_.Aeneas.ITree.panic)

@[simp] theorem vec_as_mut_slice_itree_zst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (xs : List α) (hz : lay_T.size = 0) :
    vec_as_mut_slice_itree (Eff := Eff) lay_T xs = _root_.Aeneas.ITree.panic := by
  simp [vec_as_mut_slice_itree, hz]

@[simp] theorem vec_as_mut_slice_itree_nonZst {Eff : _root_.ITree.Effect.{0}} {α : Type}
    {lay_T : RustLayout} (xs : List α) (hpos : 0 < lay_T.size) :
    vec_as_mut_slice_itree (Eff := Eff) lay_T xs =
      Pure.pure (xs, fun xs' => if xs'.length == xs.length then Pure.pure xs' else _root_.Aeneas.ITree.panic) := by
  have hne : (lay_T.size == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  simp [vec_as_mut_slice_itree, hne]

/-- Sequential element-drop helper matching `VecHiRel.vecDropItree`. -/
def vec_drop_elems_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) :
    List α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | [] => pure ()
  | a :: xs => do dropElem a; vec_drop_elems_itree dropElem xs

/-- Canonical Layer-1 `ITree` model for `Vec::clear(&mut self)`, dropping all elements in order
    and returning `((), [])`. -/
def vec_clear_itree {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) (xs : List α) :
    _root_.ITree.ITree (termE ⊕ₑ Eff) (Unit × List α) := do
  vec_drop_elems_itree dropElem xs
  pure ((), [])

theorem vec_drop_elems_itree_eq_vecDropItree {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    (H_T : HiTyRel T GF Eff pc) (xs : List H_T.HiTy) :
    vec_drop_elems_itree H_T.dropItree xs = vecDropItree H_T xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (do H_T.dropItree a; vec_drop_elems_itree H_T.dropItree xs) =
      (do H_T.dropItree a; vecDropItree H_T xs)
    rw [ih]

theorem vec_drop_elems_itree_pure {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (hpure : ∀ a, dropElem a = pure ()) :
    ∀ xs : List α, vec_drop_elems_itree dropElem xs = pure ()
  | [] => rfl
  | a :: xs => by
    change (do dropElem a; vec_drop_elems_itree dropElem xs) = pure ()
    rw [hpure a, pure_bind]
    exact vec_drop_elems_itree_pure dropElem hpure xs

theorem vec_clear_itree_pure {Eff : _root_.ITree.Effect.{0}} {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (hpure : ∀ a, dropElem a = pure ()) (xs : List α) :
    vec_clear_itree dropElem xs = pure ((), []) := by
  unfold vec_clear_itree
  rw [vec_drop_elems_itree_pure dropElem hpure xs, pure_bind]

section Layer1WpLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : _root_.ITree.Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

theorem wpWith_vec_new_itree {α : Type} (Φ : List α → IProp GF) :
    Φ [] ⊢ wpWith MSpecs M TermPost (vec_new_itree (Eff := Eff) (α := α)) Φ := by
  rw [vec_new_itree, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_with_capacity_itree_safe {α : Type}
    {lay_T : RustLayout} {cap : Usize64}
    (hsafe : vecWithCapSafeBound lay_T cap.toNat = true) (Φ : List α → IProp GF) :
    Φ [] ⊢ wpWith MSpecs M TermPost (vec_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  rw [vec_with_capacity_itree_safe hsafe, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_with_capacity_itree_overflow {α : Type}
    {lay_T : RustLayout} {cap : Usize64}
    (hfail : vecWithCapSafeBound lay_T cap.toNat = false) (Φ : List α → IProp GF) :
    TermPost .Abort ⊢ wpWith MSpecs M TermPost (vec_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  rw [vec_with_capacity_itree_overflow hfail, wpWith_panic]
  exact fupd_intro

theorem wpWith_vec_with_capacity_itree {α : Type}
    (lay_T : RustLayout) (cap : Usize64) (Φ : List α → IProp GF) :
    iprop((⌜vecWithCapSafeBound lay_T cap.toNat = true⌝ -∗ Φ []) ∧ TermPost .Abort) ⊢
      wpWith MSpecs M TermPost (vec_with_capacity_itree (Eff := Eff) lay_T cap) Φ := by
  cases h : vecWithCapSafeBound lay_T cap.toNat
  · exact BI.and_elim_r.trans (wpWith_vec_with_capacity_itree_overflow h Φ)
  · refine BI.and_elim_l.trans ?_
    refine .trans ?_ (wpWith_vec_with_capacity_itree_safe h Φ)
    iintro H; iapply H; ipureintro; rfl

theorem wpWith_vec_len_itree_ok {α : Type} {xs : List α} (hlt : xs.length < 2^64)
    (Φ : Usize64 → IProp GF) :
    Φ (usize64OfNat xs.length hlt) ⊢
      wpWith MSpecs M TermPost (vec_len_itree (Eff := Eff) xs) Φ := by
  rw [vec_len_itree_ok hlt, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_is_empty_itree {α : Type} (xs : List α) (Φ : Bool → IProp GF) :
    Φ xs.isEmpty ⊢ wpWith MSpecs M TermPost (vec_is_empty_itree (Eff := Eff) xs) Φ := by
  rw [vec_is_empty_itree, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_as_slice_itree_nonZst {α : Type} {lay_T : RustLayout} (xs : List α)
    (hpos : 0 < lay_T.size) (Φ : List α → IProp GF) :
    Φ xs ⊢ wpWith MSpecs M TermPost (vec_as_slice_itree (Eff := Eff) lay_T xs) Φ := by
  rw [vec_as_slice_itree_nonZst xs hpos, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_as_slice_itree {α : Type} (lay_T : RustLayout) (xs : List α)
    (Φ : List α → IProp GF) :
    iprop((⌜0 < lay_T.size⌝ -∗ Φ xs) ∧ TermPost .Abort) ⊢
      wpWith MSpecs M TermPost (vec_as_slice_itree (Eff := Eff) lay_T xs) Φ := by
  by_cases hz : lay_T.size = 0
  · rw [vec_as_slice_itree_zst xs hz, wpWith_panic (MSpecs := MSpecs) (M := M) (TermPost := TermPost)]
    exact BI.and_elim_r.trans fupd_intro
  · have hpos : 0 < lay_T.size := Nat.pos_of_ne_zero hz
    refine BI.and_elim_l.trans ?_
    refine .trans ?_ (wpWith_vec_as_slice_itree_nonZst xs hpos Φ)
    iintro H; iapply H; ipureintro; exact hpos

theorem wpWith_vec_as_mut_slice_itree_nonZst {α : Type} {lay_T : RustLayout} (xs : List α)
    (hpos : 0 < lay_T.size)
    (Φ : (List α × (List α → _root_.ITree.ITree (termE ⊕ₑ Eff) (List α))) → IProp GF) :
    Φ (xs, fun xs' => if xs'.length == xs.length then pure xs' else panic) ⊢
      wpWith MSpecs M TermPost (vec_as_mut_slice_itree (Eff := Eff) lay_T xs) Φ := by
  rw [vec_as_mut_slice_itree_nonZst xs hpos, wpWith_pure]
  exact fupd_intro

theorem wpWith_vec_clear_itree {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit) (xs : List α)
    (Φ : Unit × List α → IProp GF) :
    wpWith MSpecs M TermPost (vec_drop_elems_itree dropElem xs) (fun () => Φ ((), [])) ⊢
      wpWith MSpecs M TermPost (vec_clear_itree dropElem xs) Φ := by
  unfold vec_clear_itree
  rw [wpWith_bind_eq]
  refine wpWith_mono fun u => ?_
  cases u; rw [wpWith_pure]; exact fupd_intro

theorem wpWith_vec_clear_itree_pure {α : Type}
    (dropElem : α → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit)
    (hpure : ∀ a, dropElem a = pure ()) (xs : List α)
    (Φ : Unit × List α → IProp GF) :
    Φ ((), []) ⊢ wpWith MSpecs M TermPost (vec_clear_itree dropElem xs) Φ := by
  rw [vec_clear_itree_pure dropElem hpure xs, wpWith_pure]
  exact fupd_intro

end Layer1WpLaws

end Layer1VecModels

/-! ## Section 2: `NaPool` Lifting, Dangling & Heap Buffer Algebra, & `Vec` Borrow/Clear Bridges -/

section NaPoolAndVecAlgebra

section NaPoolCombinators

section NaPoolBasic

variable {GF : BundledGFunctors} [LLBCBaseGS GF]

/-- Combine `NaPool γt (↑unsyncN)` with an arbitrary frame pool `NaPool γt F`. -/
theorem naPool_unsync_combine (γt : LLBCThreadId) (F : CoPset) :
    NaPool (GF := GF) γt (↑unsyncN) ∗ NaPool γt F ⊢@{IProp GF}
      ⌜(↑unsyncN : CoPset) ## F⌝ ∗ NaPool γt ((↑unsyncN : CoPset) ∪ F) := by
  iintro ⟨Hu, HF⟩
  icases NaPool_disjoint $$ Hu HF with %hdisj
  isplitr; · ipureintro; exact hdisj
  iapply (NaPool_union hdisj).mpr
  iframe Hu HF

/-- Split `NaPool γt (↑unsyncN ∪ F)` back into `NaPool γt (↑unsyncN) ∗ NaPool γt F`. -/
theorem naPool_unsync_split (γt : LLBCThreadId) (F : CoPset) (hdisj : (↑unsyncN : CoPset) ## F) :
    NaPool (GF := GF) γt ((↑unsyncN : CoPset) ∪ F) ⊢@{IProp GF}
      NaPool γt (↑unsyncN) ∗ NaPool γt F :=
  (NaPool_union hdisj).mp

end NaPoolBasic

variable {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Frame `NaPool γt (↑unsyncN)` into any `LFnSpec`, absorbing it cleanly
    into both `Pre` and `Post`. -/
def withUnsyncNaPool (spec : LFnSpec GF) : LFnSpec GF where
  Pre  := fun γt args => iprop(spec.Pre γt args ∗ NaPool γt (↑unsyncN))
  Post := fun γt rv => iprop(spec.Post γt rv ∗ NaPool γt (↑unsyncN))

theorem lfn_spec_absorb_unsyncNaPool (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) :
    lfn_spec pc TermPost func spec ⊢@{IProp GF}
      lfn_spec pc TermPost func (withUnsyncNaPool spec) := by
  unfold lfn_spec lfn_wp live_fn_wp withUnsyncNaPool
  iintro #Hspec
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty %hp ⟨⟨Hpre, Hna⟩, Hpool⟩ Hret Hargs Hdst Hcont
  iapply Hspec $$ %γt %F %tid %callers %caller_fr %nb %ub %crp %st %up
    %cfr %rp %ap %args %crty [] [Hpre Hpool] Hret Hargs Hdst [Hna Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]; · iexact Hpre
    iexact Hpool
  · iintro %rv %cth %hj ⟨Hpost, Hpool'⟩ Hpts
    iapply Hcont $$ %rv %cth [] [Hpost Hna Hpool'] Hpts
    · ipureintro; exact hj
    · isplitl [Hpost Hna]
      · isplitl [Hpost]; · iexact Hpost
        iexact Hna
      · iexact Hpool'

/-- Lift any `live_fn_spec` directly into a `NaPool γt (↑unsyncN)`-absorbing `lfn_spec`. -/
theorem live_fn_spec_to_lfn_spec_unsyncNaPool (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) (γt_fixed : LLBCThreadId)
    (hpre : ∀ γt args, spec.Pre γt args ⊢@{IProp GF} spec.Pre γt_fixed args)
    (hpost : ∀ γt rv, spec.Post γt_fixed rv ⊢@{IProp GF} spec.Post γt rv) :
    live_fn_spec pc.env TermPost func (spec.Pre γt_fixed) (spec.Post γt_fixed) ⊢@{IProp GF}
      lfn_spec pc TermPost func (withUnsyncNaPool spec) :=
  (lfn_spec_of_live_fn_spec pc TermPost func spec γt_fixed hpre hpost).trans
    (lfn_spec_absorb_unsyncNaPool pc TermPost func spec)

/-- Lift a diverging (`!`-returning) `ldiverging_fn_spec` into a `NaPool γt (↑unsyncN)`-absorbing
    `lfn_spec` with arbitrary postcondition. -/
theorem ldiverging_fn_spec_to_lfn_spec_unsyncNaPool (pc : ProgCtx T)
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (Pre : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post : LLBCThreadId → MrValue → IProp GF := fun _ _ => iprop(False)) :
    ldiverging_fn_spec pc TermPost func Pre ⊢@{IProp GF}
      lfn_spec pc TermPost func
        { Pre := fun γt args => iprop(Pre γt args ∗ NaPool γt (↑unsyncN)), Post := Post } := by
  iintro #Hdiv
  iapply (lfn_spec_mono pc TermPost func
    { Pre := Pre, Post := Post }
    { Pre := fun γt args => iprop(Pre γt args ∗ NaPool γt (↑unsyncN)), Post := Post }
    (fun _ _ => BI.sep_elim_left) (fun _ _ => .rfl))
  iapply (ldiverging_fn_spec_to_lfn_spec pc TermPost func Pre Post)
  iexact Hdiv

/-- Weaken `lfn_spec` postcondition while threading `NaPool γt (↑unsyncN)` untouched. -/
theorem lfn_spec_unsyncNaPool_mono (pc : ProgCtx T) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Pre₁ Pre₂ : LLBCThreadId → SpecList (MrValue × Ty) → IProp GF)
    (Post₁ Post₂ : LLBCThreadId → MrValue → IProp GF)
    (hPre : ∀ γt args, Pre₂ γt args ⊢@{IProp GF} Pre₁ γt args)
    (hPost : ∀ γt rv, Post₁ γt rv ⊢@{IProp GF} Post₂ γt rv) :
    lfn_spec pc TermPost func
      { Pre := fun γt args => iprop(Pre₁ γt args ∗ NaPool γt (↑unsyncN)),
        Post := fun γt rv => iprop(Post₁ γt rv ∗ NaPool γt (↑unsyncN)) } ⊢@{IProp GF}
    lfn_spec pc TermPost func
      { Pre := fun γt args => iprop(Pre₂ γt args ∗ NaPool γt (↑unsyncN)),
        Post := fun γt rv => iprop(Post₂ γt rv ∗ NaPool γt (↑unsyncN)) } :=
  lfn_spec_mono pc TermPost func _ _
    (fun γt args => BI.sep_mono_left (hPre γt args))
    (fun γt rv => BI.sep_mono_left (hPost γt rv))

end NaPoolCombinators

section VecHeaderAndBufferAlgebra

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Canonical dangling aligned `MrPtr` at address `elemAl.bytes` (`provenance = none`). -/
def vecDanglingPtr (elemAl : Align) : MrPtr :=
  ({ addr := elemAl.bytes, provenance := none } : MrThinPtr).widen none

/-- Canonical `X86_64` flat `Vec<T, Global>` `MrValue` `[ptr, cap, len]`. -/
def vecCanonMrVal (ptr : MrPtr) (cap len : Int) : MrValue :=
  .Tuple [.Ptr ptr, .Int cap, .Int len]

/-- Canonical `X86_64` flat `Vec<T, Global>` `LLBCVal` `[rawPtr ptr, int cap, int len]`. -/
def vecCanonLLBCVal (ptr : MrPtr) (cap len : Int) : LLBCVal :=
  .tuple [.rawPtr ptr, .int cap, .int len]

/-- Canonical `X86_64` `PointeeInfo` for `&Vec<T>` / `&mut Vec<T>` (24 bytes, align 8). -/
def vecCanonPointee : PointeeInfo :=
  sizedPointee ⟨24⟩ ⟨3⟩

/-- Canonical `X86_64` `&Vec<T>` type. -/
abbrev vecCanonShrRefTy : Ty := shrRefTy vecCanonPointee

/-- Canonical `X86_64` `&mut Vec<T>` type. -/
abbrev vecCanonMutRefTy : Ty := mutRefTy vecCanonPointee

theorem isValidVecAlign_pos_lt64 {elemAl : Align} (hal : elemAl.log2 < 64) :
    0 < elemAl.bytes ∧ (IntType.usizeTy X86_64).canRepresent elemAl.bytes = true := by
  have h1 : 1 ≤ 2 ^ elemAl.log2 := Nat.one_le_two_pow
  have hlt : 2 ^ elemAl.log2 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hal
  have hpos : (0 : Int) < Int.ofNat (2 ^ elemAl.log2) :=
    Int.natCast_pos.mpr (Nat.lt_of_lt_of_le (by decide) h1)
  refine ⟨by simpa [Align.bytes, Align.bytesNat] using hpos, ?_⟩
  rw [x86_64_usize_canRepresent_iff]
  refine ⟨by simp [Align.bytes, Align.bytesNat]; exact Int.natCast_nonneg _, ?_⟩
  change Int.ofNat (2 ^ elemAl.log2) < (2 : Int) ^ 64
  simpa using Int.ofNat_lt.mpr hlt

theorem vecDanglingPtr_aligned (elemAl : Align) :
    elemAl.isAligned (vecDanglingPtr elemAl).thin_pointer.addr = true := by
  change (Int.emod elemAl.bytes elemAl.bytes == 0) = true
  rw [show elemAl.bytes.emod elemAl.bytes = 0 from Int.emod_self]; rfl

theorem vecHeaderPure_dangling_empty (elemAl : Align) (hal : elemAl.log2 < 64) :
    VecHeaderPure X86_64 elemAl (vecDanglingPtr elemAl) 0 0 0 := by
  obtain ⟨hpos, _hrep⟩ := isValidVecAlign_pos_lt64 hal
  refine ⟨rfl, Int.le_refl 0, x86_64_usize_canRepresent_ofNat (by decide),
    x86_64_usize_canRepresent_ofNat (by decide), ?_, rfl,
    isValidVecAlign_of_align elemAl hal, vecDanglingPtr_aligned elemAl⟩
  simpa [vecDanglingPtr, ThinPointer.widen] using hpos

/-- Unconditional `vecOwnRel` construction for an empty dangling-aligned `Vec<T>` (`cap = 0, xs = []`),
    working identically for **both** ZST `elemSz = 0` (`Vec<()>`) and non-ZST `elemSz > 0` (`Vec<T>`)
    and any `v` whose `extractVecFields? v = some (vecDanglingPtr elemAl, 0, 0)`. -/
theorem vecOwnRel_dangling_empty (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hal : elemAl.log2 < 64)
    (γt : LLBCThreadId) {v : LLBCVal}
    (hex : extractVecFields? v = some (vecDanglingPtr elemAl, 0, 0)) :
    ⊢@{IProp GF} vecOwnRel H_T elemSz elemAl γt [] v := by
  unfold vecOwnRel
  rw [hex]
  dsimp only
  isplitr
  · ipureintro; exact vecHeaderPure_dangling_empty elemAl hal
  by_cases hz : elemSz.bytesNat = 0
  · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
    isplitr; · ipureintro; trivial
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    isplitr; · ipureintro; exact Int.le_refl 0
    simp only [beq_self_eq_true, ↓reduceIte]; ipureintro; trivial

/-- Generic `hiOwnVal` construction from `vecSem.concretizes`, `vecSem.ownNoAddr`, and `vecOwnRel`. -/
theorem vecHiTyRelWithSem_hiOwnVal_of_rel (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (vecSem : SemTyInterp X86_64 GF pc)
    (br : VecSemBridge pc vecSem) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) (mv : MrValue) :
    vecSem.concretizes v mv ∗ vecSem.ownNoAddr γt v ∗ vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt xs mv := by
  dsimp only [vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨#Hc, Hna, Hown⟩
  iexists v
  iframe Hc Hna Hown

/-- Canonical `X86_64` `vecHiTyRel.hiOwnVal` for an empty dangling-aligned `Vec<T>` (`cap = 0, len = 0`),
    working unconditionally for both ZST `elemSz = 0` and non-ZST `elemSz > 0`. -/
theorem vecHiTyRel_hiOwnVal_dangling_empty (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hal : elemAl.log2 < 64) (γt : LLBCThreadId) :
    let ptr := vecDanglingPtr elemAl;
    ⊢@{IProp GF}
      (vecHiTyRel H_T elemSz elemAl hZst).hiOwnVal γt [] (vecCanonMrVal ptr 0 0) := by
  intro ptr
  obtain ⟨_, hrep⟩ := isValidVecAlign_pos_lt64 hal
  have hex : extractVecFields? (vecCanonLLBCVal ptr 0 0) = some (ptr, 0, 0) := rfl
  have hrep0 : (IntType.usizeTy X86_64).canRepresent 0 = true :=
    x86_64_usize_canRepresent_ofNat (by decide)
  dsimp only [vecHiTyRel]
  iapply (vecHiTyRelWithSem_hiOwnVal_of_rel H_T elemSz elemAl _ (vecSemBridge_x86_64 pc) hZst
    γt [] (vecCanonLLBCVal ptr 0 0) (vecCanonMrVal ptr 0 0))
  isplitr
  · dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
    ipureintro
    exact ⟨ptr, 0, 0, hex, rfl, hrep, rfl, hrep0, hrep0⟩
  isplitr
  · dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
    ipureintro
    exact ⟨vecCanonMrVal ptr 0 0, ptr, 0, 0, hex, rfl, hrep, rfl, hrep0, hrep0⟩
  · iapply (vecOwnRel_dangling_empty H_T elemSz elemAl hal γt hex)

omit [LLBCBaseGS GF] in
/-- Convert a live heap allocation (`stackSlotTok` + `live_place_pts_uninit` of any buffer type `bufTy`
    having `bufTy.layout? X86_64 = some (.Sized allocSz elemAl)`) directly into
    `alloc_info ∗ liveSlicePtsUninit` for `Vec` ownership. -/
theorem heap_alloc_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem X86_64))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (allocSz : Size) (elemAl : Align) (bufTy : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : bufTy.layout? X86_64 = some (.Sized allocSz elemAl))
    (hpos : allocSz.bytesNat > 0) :
    stackSlotTok X86_64 id .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy
      ⊢@{IProp GF}
      alloc_info (T := X86_64) id .Heap ptr.addr allocSz elemAl ∗
      liveSlicePtsUninit (T := X86_64) id Size.ZERO (.own 1) allocSz.bytesNat := by
  have hptr_eq : (⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ : MrPlace) =
      { ptr := ptr.widen none, aligned := true } := by
    cases ptr; simp only at hprov; subst hprov; rfl
  have hcast : live_place_pts_uninit (GF := GF) X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy ⊢
      live_place_pts_uninit X86_64 env ⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ (.own 1) bufTy := by
    rw [hptr_eq]
  iintro ⟨Htok, Hun⟩
  ihave Hun' := hcast $$ Hun
  icases (live_place_pts_uninit_to_whole_alloc env id .Heap ptr.addr allocSz elemAl bufTy hlay) $$
      [Htok Hun'] with ⟨%bs, %hlen, #Hi, Hal, Hraw⟩
  · iframe Htok Hun'
  icases (live_slice_pts_of_whole_alloc id .Heap ptr.addr allocSz elemAl (.own 1) bs hlen hpos).mp $$
      [Hal Hraw] with ⟨_, Hsl⟩
  · isplitr; · iexact Hi
    iframe Hal Hraw
  isplitr; · iexact Hi
  unfold liveSlicePtsUninit
  iexists bs
  isplitr; · ipureintro; exact hlen
  iexact Hsl

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Exact converse of `heap_alloc_to_liveSlicePtsUninit`: recombine `alloc_info ∗ liveSlicePtsUninit`
    into `stackSlotTok ∗ live_place_pts_uninit` for deallocation or reallocation (`M70`/`M71`). -/
theorem liveSlicePtsUninit_to_heap_alloc (env : GlobalEnv (BasicMem X86_64))
    (id : AllocId) (ptr : ThinPointer (BasicProvenance Unit))
    (allocSz : Size) (elemAl : Align) (bufTy : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hlay : bufTy.layout? X86_64 = some (.Sized allocSz elemAl))
    (hal : elemAl.isAligned ptr.addr = true)
    (hpos : allocSz.bytesNat > 0) :
    alloc_info (T := X86_64) id .Heap ptr.addr allocSz elemAl ∗
      liveSlicePtsUninit (T := X86_64) id Size.ZERO (.own 1) allocSz.bytesNat
      ⊢@{IProp GF}
      stackSlotTok X86_64 id .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy := by
  have hptr_eq : (⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ : MrPlace) =
      { ptr := ptr.widen none, aligned := true } := by
    cases ptr; simp only at hprov; subst hprov; rfl
  have hcast : live_place_pts_uninit (GF := GF) X86_64 env ⟨⟨⟨ptr.addr, some (id, ())⟩, .none⟩, true⟩ (.own 1) bufTy ⊢
      live_place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy := by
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

/-- Build `vecOwnRel ... [] v` from a non-zero heap allocation (`stackSlotTok` + `live_place_pts_uninit`). -/
theorem vecOwnRel_of_heap_alloc (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hal_lt : elemAl.log2 < 64)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId)
    (aid : AllocId) (ptr : MrThinPtr) (cap : Usize64)
    (allocSz : Size) (bufTy : Ty) {v : LLBCVal}
    (hcap_pos : 0 < cap.toNat)
    (hsz_eq : allocSz.bytesNat = cap.toNat * elemSz.bytesNat)
    (hsz_max : allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1))
    (hlay : bufTy.layout? X86_64 = some (.Sized allocSz elemAl))
    (haddr_pos : 0 < ptr.addr)
    (haddr_al : elemAl.isAligned ptr.addr = true)
    (haddr_end : SpecInt.inBounds (ptr.addr + allocSz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hprov : ptr.provenance = some (aid, ()))
    (hex : extractVecFields? v = some (ptr.widen none, cap.val, 0)) :
    stackSlotTok X86_64 aid .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy
      ⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt [] v := by
  have hasz_pos : allocSz.bytesNat > 0 := by
    rw [hsz_eq]; exact Nat.mul_pos hcap_pos (Nat.pos_of_ne_zero hnz)
  have hcap_nz : (cap.val == 0) = false := by
    apply beq_false_of_ne
    rw [UScalar.val_eq_toNat]
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hcap_pos)
  have hcap_rep : (IntType.usizeTy X86_64).canRepresent cap.val = true := by
    rw [UScalar.val_eq_toNat]
    exact x86_64_usize_canRepresent_ofNat cap.toNat_lt
  have hhdr : VecHeaderPure X86_64 elemAl (ptr.widen none) cap.val 0 0 :=
    ⟨rfl, UScalar.val_nonneg cap, x86_64_usize_canRepresent_ofNat (by decide), hcap_rep,
      by simpa [ThinPointer.widen] using haddr_pos, rfl,
      isValidVecAlign_of_align elemAl hal_lt,
      by simpa [ThinPointer.widen] using haddr_al⟩
  have halloc : VecAllocPure X86_64 elemSz elemAl (ptr.widen none) cap.val aid allocSz :=
    ⟨by simpa [ThinPointer.widen] using hprov,
      by simpa [UScalar.val_eq_toNat] using hsz_eq, hsz_max,
      by simpa [ThinPointer.widen] using haddr_end⟩
  have hlen_un : allocSz.bytesNat = (cap.val.toNat - ([] : List H_T.HiTy).length) * elemSz.bytesNat := by
    simp only [List.length_nil, Nat.sub_zero, UScalar.val_eq_toNat, Int.ofNat_eq_natCast]
    simpa using hsz_eq
  have hoff_un : (⟨([] : List H_T.HiTy).length * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by
    simp [Size.ZERO]
  have haddr_w : (ptr.widen none).thin_pointer.addr = ptr.addr := rfl
  iintro Hbuf
  icases (heap_alloc_to_liveSlicePtsUninit pc.env aid ptr allocSz elemAl bufTy hprov hlay hasz_pos) $$
      Hbuf with ⟨#Hi, Hun⟩
  unfold vecOwnRel
  rw [hex]
  dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte, hcap_nz]
  isplitr; · ipureintro; exact hhdr
  isplitr; · ipureintro; exact UScalar.val_nonneg cap
  iexists aid, allocSz
  isplitr; · ipureintro; exact halloc
  isplitr; · rw [haddr_w]; iexact Hi
  isplitl [Hun]
  · rw [hoff_un, ← hlen_un]; iexact Hun
  · rw [BigSepL.bigSepL_nil.to_eq]; itrivial

/-- Extract `(stackSlotTok ∗ live_place_pts_uninit)` back from an empty non-ZST `vecOwnRel`
    with `cap > 0` (for `M70`/`M71` reallocation and drop). -/
theorem vecOwnRel_empty_to_heap_alloc (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (v : LLBCVal)
    (ptr : MrPtr) (cap len : Int)
    (hex : extractVecFields? v = some (ptr, cap, len)) (hcap_pos : 0 < cap)
    (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c →
      (bufTyOf c).layout? X86_64 = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl)) :
    vecOwnRel H_T elemSz elemAl γt [] v ⊢@{IProp GF}
      ∃ (aid : AllocId) (allocSz : Size),
        ⌜VecHeaderPure X86_64 elemAl ptr cap len 0 ∧
          VecAllocPure X86_64 elemSz elemAl ptr cap aid allocSz ∧ 0 < allocSz.bytesNat⌝ ∗
        stackSlotTok X86_64 aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        live_place_pts_uninit X86_64 pc.env { ptr := ptr.thin_pointer.widen none, aligned := true }
          (.own 1) (bufTyOf cap.toNat) := by
  have hcap_nz : (cap == 0) = false := beq_false_of_ne (Int.ne_of_gt hcap_pos)
  unfold vecOwnRel
  rw [hex]
  dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte, hcap_nz]
  iintro ⟨%hhdr, _, %aid, %allocSz, %halloc, #Hi, Hun, _⟩
  have hcap_nat_pos : 0 < cap.toNat := by omega
  have hasz_eq : allocSz = ⟨cap.toNat * elemSz.bytesNat⟩ := by
    cases allocSz with | mk r =>
    have hr : r = cap.toNat * elemSz.bytesNat := halloc.2.1
    subst hr; rfl
  have hasz_pos : 0 < allocSz.bytesNat := by
    rw [halloc.2.1]; exact Nat.mul_pos hcap_nat_pos (Nat.pos_of_ne_zero hnz)
  have hlay := hbufLay cap.toNat hcap_nat_pos
  rw [← hasz_eq] at hlay
  have hlen_un : (cap.toNat - ([] : List H_T.HiTy).length) * elemSz.bytesNat = allocSz.bytesNat := by
    simp only [List.length_nil, Nat.sub_zero]; exact halloc.2.1.symm
  have hoff_un : (⟨([] : List H_T.HiTy).length * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by
    simp [Size.ZERO]
  iexists aid, allocSz
  isplitr; · ipureintro; exact ⟨hhdr, halloc, hasz_pos⟩
  iapply (liveSlicePtsUninit_to_heap_alloc pc.env aid ptr.thin_pointer allocSz elemAl
    (bufTyOf cap.toNat) halloc.1 hlay hhdr.2.2.2.2.2.2.2 hasz_pos)
  isplitr; · iexact Hi
  rw [← hlen_un, ← hoff_un]
  iexact Hun

/-- Non-consuming pure header extraction from `vecOwnRel`. -/
theorem vecOwnRel_extract_header (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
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

/-- Non-consuming pure header extraction from `vecShrRel`. -/
theorem vecShrRel_extract_header (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (γt : LLBCThreadId) (q : Qp)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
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

omit [LLBCBaseGS GF] in
private theorem vec_heap_slice_inbounds {len : Int} {xsLen : Nat}
    (elemSz : Size) (elemAl : Align) {ptr : MrPtr} {cap : Int} {aid : AllocId} {allocSz : Size}
    (hhdr_len : len = Int.ofNat xsLen) (hhdr_nn : 0 ≤ cap)
    (hle : len ≤ cap) (halloc : VecAllocPure X86_64 elemSz elemAl ptr cap aid allocSz) :
    alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ⊢@{IProp GF}
      live_place_inbounds X86_64
        { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        ⟨xsLen * elemSz.bytesNat⟩ := by
  unfold live_place_inbounds
  by_cases hzs : (⟨xsLen * elemSz.bytesNat⟩ : Size).bytesNat = 0
  · simp only [hzs, ↓reduceIte]; iintro _; itrivial
  · simp only [hzs, ↓reduceIte]; iintro #Hi
    iexists aid, .Heap, ptr.thin_pointer.addr, allocSz, elemAl
    isplitr
    · ipureintro
      refine ⟨by simpa [ThinPointer.widen] using halloc.1, by simp [ThinPointer.widen], ?_⟩
      have hle_nat : xsLen ≤ cap.toNat := by simp only [Int.ofNat_eq_natCast] at hhdr_len hhdr_nn hle; omega
      have hmul : xsLen * elemSz.bytesNat ≤ cap.toNat * elemSz.bytesNat := Nat.mul_le_mul_right elemSz.bytesNat hle_nat
      simp only [ThinPointer.widen, Int.sub_self, Size.bytes]
      change 0 + Int.ofNat (xsLen * elemSz.bytesNat) ≤ Int.ofNat allocSz.bytesNat
      rw [Int.zero_add, halloc.2.1]; exact Int.ofNat_le.mpr hmul
    · iexact Hi

/-- Automatic `live_place_inbounds` for the heap slice place `p_slice` derived from `vecOwnRel`
    without consuming `vecOwnRel` (needed by `Vec::as_slice` / `Vec::as_mut_slice`). -/
theorem vecOwnRel_slice_inbounds (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ ptr cap len,
        let p_slice : MrPlace :=
          { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        iprop(⌜extractVecFields? v = some (ptr, cap, len) ∧
            VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧ len ≤ cap⌝ ∗
          live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ∗
          vecOwnRel H_T elemSz elemAl γt xs v) := by
  unfold vecOwnRel
  cases hex : extractVecFields? v with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]
      iintro ⟨%hhdr, %hle, %hxs⟩; subst hxs; iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hle⟩
      isplitr
      · unfold live_place_inbounds; simp only [List.length_nil, Nat.zero_mul, Size.bytesNat, ↓reduceIte]; itrivial
      · isplitr; · (ipureintro; exact hhdr)
        isplitr; · (ipureintro; exact hle)
        ipureintro; rfl
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hhdr, %hle, %aid, %allocSz, %halloc, #Hi, Hun, He⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hle⟩
      isplitr
      · iapply (vec_heap_slice_inbounds elemSz elemAl hhdr.1 hhdr.2.1 hle halloc); iexact Hi
      · isplitr; · (ipureintro; exact hhdr)
        isplitr; · (ipureintro; exact hle)
        iexists aid, allocSz; isplitr; · (ipureintro; exact halloc)
        isplitr; · iexact Hi
        iframe Hun He

/-- Automatic `live_place_inbounds` for `p_slice` derived from `vecShrRel` without consuming it. -/
theorem vecShrRel_slice_inbounds (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ ptr cap len,
        let p_slice : MrPlace :=
          { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        iprop(⌜extractVecFields? u = some (ptr, cap, len) ∧
            VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧ len ≤ cap⌝ ∗
          live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ∗
          vecShrRel H_T elemSz elemAl γt q xs ws u) := by
  unfold vecShrRel
  cases hex : extractVecFields? u with
  | none => iintro %hf; cases hf
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]
      iintro ⟨⟨%hhdr, %hw⟩, %hle, %hem⟩
      have hxs : xs = [] := hem.1; subst hxs; iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hw, hle⟩
      isplitr
      · unfold live_place_inbounds; simp only [List.length_nil, Nat.zero_mul, Size.bytesNat, ↓reduceIte]; itrivial
      · isplitr; · (ipureintro; exact ⟨hhdr, hw⟩)
        isplitr; · (ipureintro; exact hle)
        ipureintro; exact ⟨rfl, hem.2⟩
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%hhdr, %hw⟩, %hle, %aid, %allocSz, %halloc, #Hi, Hun, He⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hhdr, hw, hle⟩
      isplitr
      · iapply (vec_heap_slice_inbounds elemSz elemAl hhdr.1 hhdr.2.1 hle halloc); iexact Hi
      · isplitr; · (ipureintro; exact ⟨hhdr, hw⟩)
        isplitr; · (ipureintro; exact hle)
        iexists aid, allocSz; isplitr; · (ipureintro; exact halloc)
        isplitr; · iexact Hi
        iframe Hun He

/-- Pure `vec_capacity_model` validity derived from `vecOwnRel` (or `vecShrRel`). -/
theorem vec_capacity_model_of_header {α : Type} (lay_T : RustLayout) (elemSz : Size) (elemAl : Align)
    (hlay : lay_T.size = elemSz.bytesNat)
    (xsLen : Nat) (ptr : MrPtr) (cap len : Int)
    (hhdr : VecHeaderPure X86_64 elemAl ptr cap len xsLen)
    (hbranch : if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)
    (capOut : Usize64)
    (hcap_out : capOut.val = if elemSz.bytesNat == 0 then stdUsizeMax else cap)
    (xs : List α) (hxlen : xs.length = xsLen) :
    vec_capacity_model lay_T xs capOut := by
  unfold vec_capacity_model
  by_cases hz : elemSz.bytesNat = 0
  · have hz_lay : lay_T.size = 0 := hlay.trans hz
    simp only [beq_iff_eq.mpr hz_lay, ↓reduceIte]
    simpa [hz] using hcap_out
  · have hnz_lay : (lay_T.size == 0) = false := beq_false_of_ne (by rw [hlay]; exact hz)
    simp only [hnz_lay, Bool.false_eq_true, ↓reduceIte]
    have hle : len ≤ cap := by simpa [hz] using hbranch
    have hval : capOut.val = cap := by simpa [hz] using hcap_out
    have hlen_eq : len = Int.ofNat xs.length := hhdr.1.trans (by rw [hxlen])
    rw [UScalar.val_eq_toNat] at hval
    simp only [Int.ofNat_eq_natCast] at hlen_eq hval hle
    omega

omit [InvGS_gen hlc GF] [LLBCBaseGS GF] in
/-- Convert a single `live_place_pts_uninit` element at `elemPlace ptr elemSz i` inside a `Vec`
    allocation `(aid, ptr.thin_pointer.addr, allocSz, elemAl)` into `liveSlicePtsUninit`. -/
private theorem elem_uninit_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem X86_64))
    (ptr : MrPtr) (elemTy : Ty) (elemSz : Size) (elemAl : Align)
    (aid : AllocId) (allocSz : Size) (i : Nat)
    (hlay : elemTy.layout? X86_64 = some (.Sized elemSz elemAl))
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 env (elemPlace ptr elemSz i) (.own 1) elemTy
      ⊢@{IProp GF}
      liveSlicePtsUninit (T := X86_64) aid ⟨i * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat := by
  unfold live_place_pts_uninit live_place_pts_raw
  iintro ⟨#Hi, %bs, %id', %k', %ba', %asz', %aal', %off', %sz', %al', %hp, #Hi', Hsl⟩
  have hid : aid = id' := by
    have h1 := hp.2.1; simp only [elemPlace_provenance, hprov] at h1; cases h1; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := X86_64) aid .Heap k' ptr.thin_pointer.addr ba' allocSz asz' elemAl aal' $$ Hi Hi'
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

omit [LLBCBaseGS GF] in
/-- Merge `m` contiguous `live_place_pts_uninit` elements starting at element index `k` into a single
    `liveSlicePtsUninit` chunk of size `m * elemSz.bytesNat`. -/
private theorem range_elems_uninit_to_liveSlicePtsUninit (env : GlobalEnv (BasicMem X86_64))
    (ptr : MrPtr) (elemTy : Ty) (elemSz : Size) (elemAl : Align)
    (aid : AllocId) (allocSz : Size)
    (hlay : elemTy.layout? X86_64 = some (.Sized elemSz elemAl))
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    ∀ (m k : Nat),
      alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        ([∗list] i ∈ List.range m,
          live_place_pts_uninit X86_64 env (elemPlace ptr elemSz (k + i)) (.own 1) elemTy)
        ⊢@{IProp GF}
        liveSlicePtsUninit (T := X86_64) aid ⟨k * elemSz.bytesNat⟩ (.own 1) (m * elemSz.bytesNat)
  | 0, k => by
    iintro _
    rw [Nat.zero_mul]
    iapply (liveSlicePtsUninit_zero (T := X86_64) (GF := GF) aid ⟨k * elemSz.bytesNat⟩ (.own 1)).mpr
    itrivial
  | m + 1, k => by
    have hrange : List.range (m + 1) = 0 :: List.map Nat.succ (List.range m) :=
      List.range_succ_eq_map
    have hshift : ([∗list] i ∈ List.map Nat.succ (List.range m),
          live_place_pts_uninit X86_64 env (elemPlace ptr elemSz (k + i)) (.own 1) elemTy : IProp GF) =
        ([∗list] i ∈ List.range m,
          live_place_pts_uninit X86_64 env (elemPlace ptr elemSz ((k + 1) + i)) (.own 1) elemTy) := by
      rw [BigSepL.bigSepL_map]
      apply BigSepL.bigSepL_eq; intro _ i _; rw [show k + Nat.succ i = k + 1 + i by omega]
    rw [hrange, BigSepL.bigSepL_cons.to_eq, hshift]
    iintro ⟨#Hi, H0, Hrest⟩
    have ih := range_elems_uninit_to_liveSlicePtsUninit env ptr elemTy elemSz elemAl aid allocSz hlay hprov m (k + 1)
    have h0eq : elemPlace ptr elemSz (k + 0) = elemPlace ptr elemSz k := by simp
    ihave Hhd : liveSlicePtsUninit (T := X86_64) aid ⟨k * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat $$ [H0]
    · iapply (elem_uninit_to_liveSlicePtsUninit (GF := GF) env ptr elemTy elemSz elemAl aid allocSz k hlay hprov)
      isplitr; · iexact Hi
      rw [← h0eq]; iexact H0
    ihave Htl := ih $$ [Hrest]
    · isplitr; · iexact Hi
      iexact Hrest
    have hcomb := (liveSlicePtsUninit_split_at (T := X86_64) (GF := GF) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
      elemSz.bytesNat (m * elemSz.bytesNat)).mpr
    have hmul1 : elemSz.bytesNat + m * elemSz.bytesNat = (m + 1) * elemSz.bytesNat := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hoff1 : (⟨(⟨k * elemSz.bytesNat⟩ : Offset).bytesNat + elemSz.bytesNat⟩ : Offset) =
        ⟨(k + 1) * elemSz.bytesNat⟩ := by
      simp [Size.bytesNat, Nat.succ_mul]
    rw [hmul1] at hcomb
    rw [hoff1] at hcomb
    iapply hcomb
    iframe Hhd Htl

/-- Fold dropped element `deinitPlace`s (`0 .. xs.length - 1`) and trailing uninitialized bytes
    `liveSlicePtsUninit id ⟨xs.length * elemSz⟩ (.own 1) ((cap - xs.length) * elemSz)` back into
    whole-capacity `liveSlicePtsUninit id ⟨0⟩ (.own 1) (cap * elemSz)`. -/
theorem vec_clear_recombine_elems_uninit
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (ptr : MrPtr) (aid : AllocId) (allocSz : Size) (len cap : Nat)
    (hprov : ptr.thin_pointer.provenance = some (aid, ()))
    (hle : len ≤ cap) :
    alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      ([∗list] i ∈ List.range len, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
      liveSlicePtsUninit (T := X86_64) aid ⟨len * elemSz.bytesNat⟩ (.own 1)
        ((cap - len) * elemSz.bytesNat)
      ⊢@{IProp GF}
      liveSlicePtsUninit (T := X86_64) aid Size.ZERO (.own 1) (cap * elemSz.bytesNat) := by
  iintro ⟨#Hi, Hde, Hun⟩
  have hshift : ([∗list] i ∈ List.range len,
        live_place_pts_uninit X86_64 pc.env (elemPlace ptr elemSz i) (.own 1) H_T.semInterp.resolvedTy.ty : IProp GF) =
      ([∗list] i ∈ List.range len,
        live_place_pts_uninit X86_64 pc.env (elemPlace ptr elemSz (0 + i)) (.own 1) H_T.semInterp.resolvedTy.ty) := by
    apply BigSepL.bigSepL_eq; intro _ i _; simp
  ihave Helems : [∗list] i ∈ List.range len,
      live_place_pts_uninit X86_64 pc.env (elemPlace ptr elemSz (0 + i)) (.own 1) H_T.semInterp.resolvedTy.ty $$ [Hde]
  · rw [← hshift]
    iapply BigSepL.bigSepL_mono
    · intro _ i _; exact hdeinit (elemPlace ptr elemSz i)
    · iexact Hde
  ihave Hprefix := range_elems_uninit_to_liveSlicePtsUninit pc.env ptr
    H_T.semInterp.resolvedTy.ty elemSz elemAl aid allocSz hlay hprov len 0 $$ [Helems]
  · isplitr; · iexact Hi
    iexact Helems
  have htot : len * elemSz.bytesNat + (cap - len) * elemSz.bytesNat = cap * elemSz.bytesNat := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hle]
  have hoff0 : (⟨0 * elemSz.bytesNat⟩ : Offset) = Size.ZERO := by simp [Size.ZERO]
  have hoff_z : (⟨Size.ZERO.bytesNat + len * elemSz.bytesNat⟩ : Offset) = ⟨len * elemSz.bytesNat⟩ := by
    simp [Size.ZERO, Size.bytesNat]
  rw [← htot]
  iapply (liveSlicePtsUninit_split_at (T := X86_64) aid Size.ZERO (.own 1)
    (len * elemSz.bytesNat) ((cap - len) * elemSz.bytesNat)).mpr
  isplitl [Hprefix]
  · rw [← hoff0]; iexact Hprefix
  · rw [hoff_z]; iexact Hun

/-- For any sized `H_T`, `H_T.ownHiPlace` directly deinitializes to `live_place_pts_uninit`
    via `H_T.hi_load_val` + `live_place_pts_to_uninit` (used by `[HiPureDrop H_T]` `Vec::clear`). -/
theorem hiTyRel_ownHiPlace_to_uninit (H_T : HiTyRel X86_64 GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (γt : LLBCThreadId) (p : MrPlace) (a : H_T.HiTy) (v : LLBCVal) :
    H_T.ownHiPlace γt p a v ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p (.own 1) H_T.semInterp.resolvedTy.ty := by
  iintro Hhi
  icases H_T.hi_load_val_hiPlace γt p a v hsized $$ Hhi with ⟨%mv, Hpts, _, _⟩
  iapply live_place_pts_to_uninit pc.env p (.own 1) mv H_T.semInterp.resolvedTy.ty $$ Hpts

/-- Merge `xs.length` element `live_place_pts_uninit` places (from `0 .. xs.length - 1`) with
    trailing `liveSlicePtsUninit` into whole-capacity `liveSlicePtsUninit`. -/
private theorem vec_clear_ownHiPlaces_recombine_uninit (H_T : HiTyRel X86_64 GF Eff pc)
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (ptr : MrPtr) (aid : AllocId) (allocSz : Size) (cap : Nat)
    (hprov : ptr.thin_pointer.provenance = some (aid, ())) :
    ∀ (k : Nat) (xs : List H_T.HiTy),
      k + xs.length ≤ cap →
      alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
        ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
          H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ∗
        liveSlicePtsUninit (T := X86_64) aid ⟨(k + xs.length) * elemSz.bytesNat⟩ (.own 1)
          ((cap - (k + xs.length)) * elemSz.bytesNat)
        ⊢@{IProp GF}
        liveSlicePtsUninit (T := X86_64) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
          ((cap - k) * elemSz.bytesNat)
  | k, [], _hle => by
    simp only [List.length_nil, Nat.add_zero]
    iintro ⟨_, _, Hun⟩
    iexact Hun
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
    have ih := vec_clear_ownHiPlaces_recombine_uninit H_T hsized elemSz elemAl hlay γt ptr aid allocSz cap hprov (k + 1) xs hle'
    ihave Hun_tl := ih $$ [Hrest Hun]
    · isplitr; · iexact Hi
      isplitl [Hrest]; · iexact Hrest
      iexact Hun
    have h0eq : elemPlace ptr elemSz (k + 0) = elemPlace ptr elemSz k := by simp
    ihave Hun0_raw := hiTyRel_ownHiPlace_to_uninit H_T hsized γt (elemPlace ptr elemSz (k + 0)) x v0 $$ H0
    ihave Hun0 : liveSlicePtsUninit (T := X86_64) aid ⟨k * elemSz.bytesNat⟩ (.own 1) elemSz.bytesNat $$ [Hun0_raw]
    · iapply (elem_uninit_to_liveSlicePtsUninit (GF := GF) pc.env ptr H_T.semInterp.resolvedTy.ty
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
    iapply (liveSlicePtsUninit_split_at (T := X86_64) aid ⟨k * elemSz.bytesNat⟩ (.own 1)
      elemSz.bytesNat ((cap - (k + 1)) * elemSz.bytesNat)).mpr
    isplitl [Hun0]; · iexact Hun0
    rw [hoff]; iexact Hun_tl

/-- Re-establish `vecOwnRel ... [] v_new` from dropped non-ZST `deinitPlace`s (preserving `ptr` and `cap`),
    or from empty/ZST `cap = 0`. -/
theorem vecOwnRel_recombine_cleared_nonZst (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hnz : elemSz.bytesNat ≠ 0)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hdeinit : ∀ p', H_T.deinitPlace p' ⊢@{IProp GF}
      live_place_pts_uninit X86_64 pc.env p' (.own 1) H_T.semInterp.resolvedTy.ty)
    (γt : LLBCThreadId) {v_new : LLBCVal} {ptr : MrPtr} {cap : Int}
    (hex_new : extractVecFields? v_new = some (ptr, cap, 0))
    (hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0) (hle0 : 0 ≤ cap)
    (aid : AllocId) (allocSz : Size) (len : Nat)
    (halloc : VecAllocPure X86_64 elemSz elemAl ptr cap aid allocSz) (hlen_cap : len ≤ cap.toNat)
    (hcap_pos : 0 < cap) :
    alloc_info (T := X86_64) aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
      ([∗list] i ∈ List.range len, H_T.deinitPlace (elemPlace ptr elemSz i)) ∗
      liveSlicePtsUninit (T := X86_64) aid ⟨len * elemSz.bytesNat⟩ (.own 1)
        ((cap.toNat - len) * elemSz.bytesNat)
      ⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt [] v_new := by
  have hcap_nz : (cap == 0) = false := beq_false_of_ne (Int.ne_of_gt hcap_pos)
  iintro ⟨#Hi, Hde, Hun⟩
  ihave Hun_all := (vec_clear_recombine_elems_uninit H_T elemSz elemAl hlay hdeinit ptr aid allocSz len cap.toNat
      halloc.1 hlen_cap) $$ [Hde Hun]
  · isplitr; · iexact Hi
    iframe Hde Hun
  unfold vecOwnRel
  rw [hex_new]
  dsimp only
  simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte, hcap_nz]
  isplitr; · ipureintro; exact hhdr0
  isplitr; · ipureintro; exact hle0
  iexists aid, allocSz
  isplitr; · ipureintro; exact halloc
  isplitr; · iexact Hi
  isplitl [Hun_all]
  · simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero]
    have hz : (⟨0⟩ : Offset) = Size.ZERO := rfl
    rw [← hz]
    iexact Hun_all
  · rw [BigSepL.bigSepL_nil.to_eq]; itrivial

/-- Fast-path `[HiPureDrop H_T]` (and ZST/empty) 0-step `Vec::clear` transformation on `vecOwnRel`:
    reclaims element storage as uninitialized capacity bytes while preserving `(ptr, cap)`! -/
theorem vecOwnRel_clear_pureDrop (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    [HiPureDrop H_T]
    (γt : LLBCThreadId) (xs : List H_T.HiTy) {v_old v_new : LLBCVal}
    {ptr : MrPtr} {cap len : Int}
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, cap, 0)) :
    vecOwnRel H_T elemSz elemAl γt xs v_old ⊢@{IProp GF}
      vecOwnRel H_T elemSz elemAl γt [] v_new := by
  unfold vecOwnRel
  rw [hex_old, hex_new]
  dsimp only
  by_cases hz : elemSz.bytesNat = 0
  · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
    iintro ⟨%hhdr, %hcap, _⟩
    have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
      ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
    isplitr; · ipureintro; exact hhdr0
    isplitr; · ipureintro; exact hcap
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]
      iintro ⟨%hhdr, %hle, _⟩
      have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
        ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
      isplitr; · ipureintro; exact hhdr0
      isplitr; · ipureintro; exact Int.le_of_eq (beq_iff_eq.mp hcap).symm
      ipureintro; trivial
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hhdr, %hle, %aid, %allocSz, %halloc, #Hi, Hun, Helems⟩
      have hhdr0 : VecHeaderPure X86_64 elemAl ptr cap 0 0 :=
        ⟨rfl, hhdr.2.1, x86_64_usize_canRepresent_ofNat (by decide), hhdr.2.2.2.1, hhdr.2.2.2.2⟩
      have hle_cap : 0 + xs.length ≤ cap.toNat := by
        have h1 := hhdr.1; have h2 := hhdr.2.1
        simp only [Int.ofNat_eq_natCast] at h1 h2 hle; omega
      have hshift : ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i) : IProp GF) =
          ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
            H_T.ownHiPlace γt (elemPlace ptr elemSz (0 + i)) x_i v_i)) := by
        apply BigSepL.bigSepL_eq; intro i x _; simp
      have hoff0 : (⟨(0 + xs.length) * elemSz.bytesNat⟩ : Offset) = ⟨xs.length * elemSz.bytesNat⟩ := by
        simp
      have hsub0 : (cap.toNat - (0 + xs.length)) * elemSz.bytesNat = (cap.toNat - xs.length) * elemSz.bytesNat := by
        simp
      have hsz_nil : (⟨([] : List H_T.HiTy).length * elemSz.bytesNat⟩ : Offset) = ⟨0 * elemSz.bytesNat⟩ := by
        simp
      have hlen_nil : (cap.toNat - ([] : List H_T.HiTy).length) * elemSz.bytesNat = (cap.toNat - 0) * elemSz.bytesNat := by
        simp
      ihave Hun_all := (vec_clear_ownHiPlaces_recombine_uninit H_T hsized elemSz elemAl hlay
        γt ptr aid allocSz cap.toNat halloc.1 0 xs hle_cap) $$ [Helems Hun]
      · isplitr; · iexact Hi
        isplitl [Helems]; · rw [← hshift]; iexact Helems
        rw [hoff0, hsub0]; iexact Hun
      isplitr; · ipureintro; exact hhdr0
      isplitr; · ipureintro; exact hhdr.2.1
      iexists aid, allocSz
      isplitr; · ipureintro; exact halloc
      isplitr; · iexact Hi
      isplitl [Hun_all]
      · rw [hsz_nil, hlen_nil]; iexact Hun_all
      · rw [BigSepL.bigSepL_nil.to_eq]; itrivial

end VecHeaderAndBufferAlgebra

end NaPoolAndVecAlgebra

/-! ## Section 3: `RawVec` / `NonNull::dangling` / `allocate_in` / `with_capacity_in` Helpers (`M69`, `M70`, `M71`) -/

section RawVecAndAllocHelpers

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

/-- Canonical `X86_64` 2-field `RawVec<T, Global>` `Ty` `(NonNull<T>, usize)` (16 bytes, align 8). -/
def vecRawCanonTy : Ty :=
  .Tuple [(Size.ZERO, stdNonNullThinTy), (⟨8⟩, u64Ty)] ⟨⟨16⟩, ⟨3⟩, none⟩ none

/-- Canonical `X86_64` `RawVec<T, Global>` `MrValue` `[ptr, cap]`. -/
def vecRawCanonMrVal (ptr : MrPtr) (cap : Int) : MrValue :=
  .Tuple [.Ptr ptr, .Int cap]

/-- Canonical `X86_64` `RawVec<T, Global>` `LLBCVal` `[rawPtr ptr, int cap]`. -/
def vecRawCanonLLBCVal (ptr : MrPtr) (cap : Int) : LLBCVal :=
  .tuple [.rawPtr ptr, .int cap]

theorem vecRawCanonTy_wf (prog : Program) : vecRawCanonTy.Wf X86_64 prog := by
  unfold vecRawCanonTy stdNonNullThinTy u64Ty u64IntTy Ty.Wf Ty.checkWf
  rfl

theorem vecRawCanonTy_hasNoSafePtrs : vecRawCanonTy.hasNoSafePtrs = true := by
  simp [vecRawCanonTy, stdNonNullThinTy, u64Ty, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields,
    PtrType.safePointee]

theorem vecRawCanonTy_layout? : vecRawCanonTy.layout? X86_64 = some (.Sized ⟨16⟩ ⟨3⟩) := rfl

theorem vecCanonTy_wf (prog : Program) : (vecCanonTy X86_64).Wf X86_64 prog := by
  unfold vecCanonTy IntType.usizeTy Target.ptrSize Target.PTR_SIZE Ty.Wf Ty.checkWf
  rfl

theorem vecCanonTy_hasNoSafePtrs : (vecCanonTy X86_64).hasNoSafePtrs = true := by
  simp [vecCanonTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, PtrType.safePointee]

theorem vecCanonTy_layout? : (vecCanonTy X86_64).layout? X86_64 = some (.Sized ⟨24⟩ ⟨3⟩) := rfl

theorem checkAbiCompatibility_vecCanonTy :
    checkAbiCompatibility (vecCanonTy X86_64) (vecCanonTy X86_64) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only [vecCanonTy]
  change (assertM true _ >>= fun _ => if false = true then Pure.pure false else
    checkFieldsAbi [(Size.ZERO, .Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]
      [(Size.ZERO, .Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))] >>=
      fun ok => Pure.pure (ok && true && true)) = .ret true
  rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else
    checkAbiCompatibility (.Ptr (.Raw .None)) (.Ptr (.Raw .None)) >>= fun ok => if !ok = true then Pure.pure false else
    checkFieldsAbi [(Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]
      [(Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
        ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]) >>= _ = .ret true
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_rawPtr .None (Or.inl rfl)]
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; dsimp only
  have hiu : checkAbiCompatibility (.Int (IntType.usizeTy X86_64)) (.Int (IntType.usizeTy X86_64)) = .ret true :=
    std_abi_self_u64
  change (if false = true then Pure.pure false else
    checkAbiCompatibility (.Int (IntType.usizeTy X86_64)) (.Int (IntType.usizeTy X86_64)) >>= fun ok =>
    if !ok = true then Pure.pure false else
    checkFieldsAbi [((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]
      [((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))]) >>= _ = .ret true
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), hiu]
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else
    checkAbiCompatibility (.Int (IntType.usizeTy X86_64)) (.Int (IntType.usizeTy X86_64)) >>= fun ok =>
    if !ok = true then Pure.pure false else checkFieldsAbi [] []) >>= _ = .ret true
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), hiu]
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

theorem checkAbiCompatibility_vecCanonShrRef :
    checkAbiCompatibility vecCanonShrRefTy vecCanonShrRefTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; rfl

theorem checkAbiCompatibility_vecCanonMutRef :
    checkAbiCompatibility vecCanonMutRefTy vecCanonMutRefTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; rfl

omit [LLBCBaseGS GF] in
theorem vecRawCanonTy_val_valid (env : GlobalEnv (BasicMem X86_64))
    (ptr : MrThinPtr) (cap : Int)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hnz : ptr.addr ≠ 0) (hcap : u64IntTy.canRepresent cap = true) :
    ⊢@{IProp GF} val_valid X86_64 env (vecRawCanonMrVal (ptr.widen none) cap) vecRawCanonTy := by
  unfold vecRawCanonMrVal vecRawCanonTy val_valid
  unfold tuple_fields_valid
  isplitr; · ipureintro; rfl
  isplitr
  · unfold stdNonNullThinTy val_valid; isplitr
    · unfold val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee, ThinPointer.widen]
      isplitr; · ipureintro; exact hinb
      isplitr; · ipureintro; trivial
      itrivial
    · ipureintro; exact hnz
  unfold tuple_fields_valid
  isplitr; · unfold val_valid; ipureintro; exact hcap
  unfold tuple_fields_valid; itrivial

omit [LLBCBaseGS GF] in
theorem vecCanonTy_val_valid (env : GlobalEnv (BasicMem X86_64))
    (ptr : MrPtr) (cap len : Int)
    (hmeta : ptr.metadata = none)
    (hinb : SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hcap : (IntType.usizeTy X86_64).canRepresent cap = true)
    (hlen : (IntType.usizeTy X86_64).canRepresent len = true) :
    ⊢@{IProp GF} val_valid X86_64 env (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) := by
  unfold vecCanonMrVal vecCanonTy val_valid
  unfold tuple_fields_valid
  isplitr; · ipureintro; rfl
  isplitr
  · unfold val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
    rw [hmeta]
    isplitr; · ipureintro; exact hinb
    isplitr; · ipureintro; trivial
    itrivial
  unfold tuple_fields_valid
  isplitr; · unfold val_valid; ipureintro; exact hcap
  unfold tuple_fields_valid
  isplitr; · unfold val_valid; ipureintro; exact hlen
  unfold tuple_fields_valid; itrivial

section VecLUpdHelpers

variable {sem : SemCtx X86_64 GF pc}

/-- Pure `LUpd1` introduction from an Iris entailment (`P ⊢ Q`). -/
private theorem lupd1_of_entails (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} {P Q : IProp GF} (h : P ⊢@{IProp GF} Q) :
    P ⊢@{IProp GF} LUpd1 κ γt γf E F Q := by
  unfold LUpd1 LUpd
  iintro HP Hframe Hpool
  imodintro
  iframe Hframe Hpool
  iapply h; iexact HP

/-- Zero-step `LUpd1` introducing an empty dangling-aligned `Vec<T>` (`hiOwnVal` at `[]`) for both
    ZST `elemSz = 0` and non-ZST `elemSz > 0`. -/
theorem lupd_vec_dangling_empty (κ : InstCtx X86_64 GF pc sem) (γt : LLBCThreadId) (γf : GName)
    {E F : CoPset} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hal : elemAl.log2 < 64) :
    ⊢@{IProp GF} LUpd1 κ γt γf E F
      ((vecHiTyRel H_T elemSz elemAl hZst).hiOwnVal γt [] (vecCanonMrVal (vecDanglingPtr elemAl) 0 0)) := by
  unfold LUpd1 LUpd
  iintro Hframe Hpool
  imodintro
  iframe Hframe Hpool
  exact vecHiTyRel_hiOwnVal_dangling_empty H_T elemSz elemAl hZst hal γt

/-- Zero-step `LUpd1` turning a freshly allocated heap buffer (`stackSlotTok ∗ live_place_pts_uninit`)
    into `vecOwnRel H_T elemSz elemAl γt [] v` (usable by `M69` `with_capacity` and `M70` `grow`). -/
theorem lupd_vec_heap_alloc_to_vecOwnRel (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset}
    (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hal_lt : elemAl.log2 < 64)
    (hnz : elemSz.bytesNat ≠ 0) (aid : AllocId) (ptr : MrThinPtr) (cap : Usize64)
    (allocSz : Size) (bufTy : Ty) {v : LLBCVal}
    (hcap_pos : 0 < cap.toNat) (hsz_eq : allocSz.bytesNat = cap.toNat * elemSz.bytesNat)
    (hsz_max : allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1))
    (hlay : bufTy.layout? X86_64 = some (.Sized allocSz elemAl))
    (haddr_pos : 0 < ptr.addr) (haddr_al : elemAl.isAligned ptr.addr = true)
    (haddr_end : SpecInt.inBounds (ptr.addr + allocSz.bytes) .Unsigned (Target.ptrSize X86_64) = true)
    (hprov : ptr.provenance = some (aid, ()))
    (hex : extractVecFields? v = some (ptr.widen none, cap.val, 0)) :
    stackSlotTok X86_64 aid .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) bufTy
      ⊢@{IProp GF} LUpd1 κ γt γf E F (vecOwnRel H_T elemSz elemAl γt [] v) :=
  lupd1_of_entails κ γt γf
    (vecOwnRel_of_heap_alloc H_T elemSz elemAl hal_lt hnz γt aid ptr cap allocSz bufTy
      hcap_pos hsz_eq hsz_max hlay haddr_pos haddr_al haddr_end hprov hex)

/-- Zero-step `LUpd1` unpacking an empty non-ZST `vecOwnRel` (`cap > 0`) back into
    `(stackSlotTok ∗ live_place_pts_uninit)` for `M70` reallocation or `M71` `Drop`. -/
theorem lupd_vec_empty_to_heap_alloc (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (v : LLBCVal) (ptr : MrPtr) (cap len : Int)
    (hex : extractVecFields? v = some (ptr, cap, len)) (hcap_pos : 0 < cap)
    (bufTyOf : Nat → Ty)
    (hbufLay : ∀ c : Nat, 0 < c →
      (bufTyOf c).layout? X86_64 = some (.Sized ⟨c * elemSz.bytesNat⟩ elemAl)) :
    vecOwnRel H_T elemSz elemAl γt [] v ⊢@{IProp GF}
      LUpd1 κ γt γf E F
        (iprop(∃ (aid : AllocId) (allocSz : Size),
          ⌜VecHeaderPure X86_64 elemAl ptr cap len 0 ∧
            VecAllocPure X86_64 elemSz elemAl ptr cap aid allocSz ∧ 0 < allocSz.bytesNat⌝ ∗
          stackSlotTok X86_64 aid .Heap ptr.thin_pointer.addr allocSz elemAl ∗
          live_place_pts_uninit X86_64 pc.env { ptr := ptr.thin_pointer.widen none, aligned := true }
            (.own 1) (bufTyOf cap.toNat))) :=
  lupd1_of_entails κ γt γf
    (vecOwnRel_empty_to_heap_alloc H_T elemSz elemAl hnz γt v ptr cap len hex hcap_pos bufTyOf hbufLay)

/-- Zero-step `LUpd1` clearing a `[HiPureDrop H_T]` `vecOwnRel` preserving `(ptr, cap)`. -/
theorem lupd_vec_clear_pureDrop (κ : InstCtx X86_64 GF pc sem)
    (γt : LLBCThreadId) (γf : GName) {E F : CoPset}
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    [HiPureDrop H_T] (xs : List H_T.HiTy) {v_old v_new : LLBCVal}
    {ptr : MrPtr} {cap len : Int}
    (hex_old : extractVecFields? v_old = some (ptr, cap, len))
    (hex_new : extractVecFields? v_new = some (ptr, cap, 0)) :
    vecOwnRel H_T elemSz elemAl γt xs v_old ⊢@{IProp GF}
      LUpd1 κ γt γf E F (vecOwnRel H_T elemSz elemAl γt [] v_new) :=
  lupd1_of_entails κ γt γf
    (vecOwnRel_clear_pureDrop H_T elemSz elemAl hlay hsized γt xs hex_old hex_new)

end VecLUpdHelpers

section RawVecCFGSpecs

variable [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Canonical `X86_64` `stdLayoutTy` `val_valid` helper from `elemSz` / `elemAl`. -/
theorem vec_stdLayoutTy_val_valid (env : GlobalEnv (BasicMem X86_64))
    (sz : Nat) (al : Align) (hsz : sz < 2^64) (hal : al.log2 < 64) :
    ⊢@{IProp GF} val_valid X86_64 env (stdLayoutVal (Int.ofNat sz) al.bytes) stdLayoutTy :=
  stdLayoutTy_val_valid env
    (x86_64_usize_canRepresent_ofNat hsz)
    (isValidVecAlign_of_align al hal)

private theorem mapIdx_init_none_eq (l : List UInt8)
    (g : Nat → Option (ProvenanceFrag (BasicProvenance Unit))) (hg : ∀ i, g i = none) :
    l.mapIdx (fun idx b => AbstractByte.Init b (g idx)) =
    l.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit))) := by
  induction l generalizing g with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mapIdx_cons, hg 0, List.map_cons]
    congr 1
    exact ih (fun i => g (i + 1)) (fun i => hg (i + 1))

private theorem u64_bytes_eq_encodePtr_bytes {x : Int}
    (hx : u64IntTy.canRepresent x = true) :
    ∃ bs : SpecList (AbstractByte (BasicProvenance Unit)),
      Ty.encode X86_64 u64Ty (.Int x) = .ret bs ∧
      OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) =
        .ret (some (.Ptr (({ addr := x, provenance := none } : MrThinPtr).widen none))) := by
  let thin : MrThinPtr := { addr := x, provenance := none }
  have haddr : SpecInt.inBounds thin.addr .Unsigned (Target.ptrSize X86_64) = true := hx
  obtain ⟨bs_u8, hle, henc_raw, _⟩ := encodePtr_eq_ret X86_64 thin haddr
  have henc_u64 : encodeIntBytes X86_64 u64IntTy x (Prov := BasicProvenance Unit) =
      .ret (bs_u8.map fun b => AbstractByte.Init b none) := by
    unfold encodeIntBytes
    have heq_le : (Target.endianness X86_64).encode .Unsigned u64IntTy.size x = some bs_u8 := by
      exact hle
    rw [heq_le]; rfl
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin.provenance.map fun p => ⟨p, i⟩)
  have hbs_eq : bs = bs_u8.map (fun b => AbstractByte.Init b none) :=
    mapIdx_init_none_eq bs_u8 _ (fun _ => rfl)
  have hdec_ptr := decodePtr_encodePtr_ret X86_64 thin bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_raw : OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) =
      .ret (some (.Ptr (thin.widen none))) := by
    unfold Ty.decode; have hwp0 : (PtrType.Raw .None).asWidePair X86_64 = .ret none := rfl
    simp only [OptionT.run_bind, hwp0]
    change OptionT.run (do let ptr ← decodePtr X86_64 bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  refine ⟨bs, ?_, hdec_raw⟩
  unfold u64Ty; rw [Ty.encode, hbs_eq]; exact henc_u64

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `NonNull::<T>::dangling() -> NonNull<T>`. -/
noncomputable def nonNullDanglingLFnSpec (elemAl : Align) : LFnSpec GF where
  Pre _ args := iprop(⌜args = []⌝)
  Post _ rv := iprop(⌜rv = .Ptr (vecDanglingPtr elemAl)⌝)

noncomputable def nonNullDanglingFullLFnSpec (elemAl : Align) : LFnSpec GF :=
  withUnsyncNaPool (nonNullDanglingLFnSpec elemAl)

omit [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem nonNullDangling_val_valid (env : GlobalEnv (BasicMem X86_64))
    (elemAl : Align) (hal : elemAl.log2 < 64) :
    ⊢@{IProp GF} val_valid X86_64 env (.Ptr (vecDanglingPtr elemAl)) stdNonNullThinTy := by
  obtain ⟨hpos, hrep⟩ := isValidVecAlign_pos_lt64 hal
  unfold vecDanglingPtr ThinPointer.widen stdNonNullThinTy val_valid
  isplitr
  · unfold val_valid ptr_valid; dsimp only [PtrType.metaKind, PtrType.safePointee]
    isplitr; · ipureintro; exact hrep
    isplitr; · ipureintro; trivial
    itrivial
  · ipureintro; exact Int.ne_of_gt hpos

/-- End-to-end CFG verification of `NonNull::<T>::dangling()` constructing an aligned dangling
    `NonNull<T>` pointer (`elemAl.bytes ↦ stdNonNullThinTy`) and absorbing `NaPool γt (↑unsyncN)`. -/
theorem lfn_spec_nonNullDangling (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 : LocalName) (b0 : BbName)
    (elemAl : Align) (hal : elemAl.log2 < 64)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 1) t1 ≠ .gt) (hne01 : ln 0 ≠ t1)
    (hf0 : func.locals.get (ln 0) = some stdNonNullThinTy)
    (hf1 : func.locals.get t1 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.StorageLive t1,
       .Assign (.Local t1) (.Constant (.Int elemAl.bytes) u64Ty),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute stdNonNullThinTy)) (.Load (.Local t1))),
       .StorageDead t1],
      .Return, .Regular⟩) :
    ⊢@{IProp GF} lfn_spec pc TermPost func (nonNullDanglingFullLFnSpec elemAl) := by
  unfold nonNullDanglingFullLFnSpec
  iapply (live_fn_spec_to_lfn_spec_unsyncNaPool pc TermPost func (nonNullDanglingLFnSpec elemAl) ⟨0⟩
    (fun _ _ => .rfl) (fun _ _ => .rfl))
  obtain ⟨hpos, hrep⟩ := isValidVecAlign_pos_lt64 hal
  obtain ⟨bs, henc_u64, hdec_raw⟩ := u64_bytes_eq_encodePtr_bytes hrep
  have hdec_nn : OptionT.run (@Ty.decode X86_64 _ (BasicProvenance Unit) instBEqProd stdNonNullThinTy bs) =
      .ret (some (.Ptr (vecDanglingPtr elemAl))) := by
    have hnz_b : (elemAl.bytes == 0) = false := beq_false_of_ne (Int.ne_of_gt hpos)
    unfold stdNonNullThinTy; rw [Ty.decode]; simp only [OptionT.run_bind, hdec_raw, Option.elimM]
    dsimp only [vecDanglingPtr, ThinPointer.widen]
    simp only [Bind.bind, Specr.ITree.bind, Option.elim, OptionT.run, OptionT.pure, Pure.pure,
      Specr.ITree.pure]
    rw [ite_eq_right (by simp [hnz_b])]
    rfl
  have hwf0 : stdNonNullThinTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hlay_nn : stdNonNullThinTy.layout? X86_64 = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
  refine std_enter_fn_0 pc.env TermPost func (ln 1) stdNonNullThinTy ⟨8⟩ ⟨3⟩
    ((nonNullDanglingLFnSpec elemAl).Pre ⟨0⟩) ((nonNullDanglingLFnSpec elemAl).Post ⟨0⟩)
    hargs (by rw [hret]; exact hf0) (by rw [hret]; decide) hlay_nn ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨_, Htok0, Hun0, Hdst, Hcont⟩
  dsimp only [fr]; rw [hstart]; rw [hret] at hlive
  std_sl_hl hlive pt1 id1 hprov1 Htok1 Hun1 at t1 with hbb0, hf1, hsz_8
  iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }
  { exact hwf1 }; { exact hrep }
  inext; isplitl [Hun1]; { iexact Hun1 }; iintro Hp1
  iapply (std_live_wp_assign_transmute_local_core widePtrWf_X86_64 (bs := bs)
    (v_src := .Int elemAl.bytes) (v_dst := .Ptr (vecDanglingPtr elemAl)))
  { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf0 }; { exact hwf1 }
  { exact ty_hasNoSafePtrs_u64 }; { exact stdNonNullThinTy_hasNoSafePtrs }
  { rfl }; { rfl }; { exact henc_u64 }; { exact hdec_nn }; { exact nonNullDangling_val_valid pc.env elemAl hal }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hp1]; { iexact Hp1 }; iintro Hp0 Hp1
  std_sd_hb hlive Htok1 Hp1 at t1 with hbb0, hf1
  iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := ⟨8⟩) (ret_al := ⟨3⟩)
    (Post := (nonNullDanglingLFnSpec elemAl).Post ⟨0⟩))
  { exact hbb0 }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }
  { rw [hret]; exact hlive.get (by live_mem) }
  { rw [hret]; exact hlive.perm_ret [] (by live_mem) rfl }
  { exact hprov0 }; { exact hlay_nn }; { exact hwf0 }; { exact stdNonNullThinTy_hasNoSafePtrs }
  isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
  isplitl [Hdst]; { iexact Hdst }
  isplitl [Hcont]; { iexact Hcont }
  · isplitr; · (unfold listSep; itrivial)
    unfold nonNullDanglingLFnSpec; ipureintro; rfl

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `RawVec<T, Global>::new_in(Global) -> RawVec<T, Global>`
    (zero-arg canonical specialization over `vecRawCanonTy`). -/
noncomputable def rawVecNewInLFnSpec (elemAl : Align) : LFnSpec GF where
  Pre _ args := iprop(⌜args = []⌝)
  Post _ rv := iprop(⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝)

noncomputable def rawVecNewInFullLFnSpec (elemAl : Align) : LFnSpec GF :=
  withUnsyncNaPool (rawVecNewInLFnSpec elemAl)

omit [LLBCBaseGS GF] in
theorem vec_live_wp_call_0
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (caller_fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention) (retLoc : LocalName)
    (nb : BbName) (ub : Option BbName) (callee : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [] (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf X86_64 callee env.prog) (hvsz : Function.localsValidSize X86_64 callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true) (hargs_nil : callee.args = []) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        Pre [] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid X86_64 env ret_val ret_ty -∗
          live_place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hpre, #Hfn, Hk⟩
  iapply (live_wp_call_live widePtrWf_X86_64 env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post hbb hlen hterm hfty_ret hget_ret
    hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(Pre [] ∗ live_fn_spec env TermPost callee Pre Post ∗
      (∀ ret_val, Post ret_val -∗ val_valid X86_64 env ret_val ret_ty -∗
        live_place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ?_)
  · iintro ⟨Hp, #Hf, Hc⟩; dsimp only [evalArgsWP, listSep]
    iexists callers, caller_fr, up; isplitr
    · ipureintro; simp [hargs_nil]
    isplitr; · itrivial
    isplitr; · iexact Hf
    isplitl [Hp]; · iexact Hp
    iintro %rv Hp' Hr; icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hc $$ Hp' Hv Hr
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Hpre]; · iexact Hpre
    isplitr; · iexact Hfn
    iexact Hk

theorem lfn_spec_to_live_fn_spec_frame (TermPost : TerminationInfo → IProp GF)
    (func : Function) (spec : LFnSpec GF) (γt : LLBCThreadId) (F : CoPset)
    (Pre' : SpecList (MrValue × Ty) → IProp GF) (Post' : MrValue → IProp GF)
    (hpre : ∀ args, Pre' args ⊢@{IProp GF} spec.Pre γt args)
    (hpost : ∀ rv, spec.Post γt rv ⊢@{IProp GF} Post' rv) :
    lfn_spec pc TermPost func spec ⊢@{IProp GF}
      live_fn_spec pc.env TermPost func
        (fun args => iprop(Pre' args ∗ NaPool γt F))
        (fun rv => iprop(Post' rv ∗ NaPool γt F)) := by
  unfold lfn_spec lfn_wp live_fn_spec live_fn_wp
  iintro #Hs; imodintro
  iintro %tid %cs %cfr %nb %ub %crp %st %up %cf %rp %ap %args %cty %hp ⟨Hpre, HF⟩ Hret Hargs Hdst Hcont
  iapply Hs $$ %γt %F %tid %cs %cfr %nb %ub %crp %st %up %cf %rp %ap %args %cty [] [Hpre HF] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitl [Hpre]
    · iapply hpre; iexact Hpre
    · iexact HF
  · iintro %rv %cth %hj ⟨Hp_r, HF'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hp_r HF'] Hpt
    · ipureintro; exact hj
    · isplitr [HF']
      · iapply hpost; iexact Hp_r
      · iexact HF'

/-- End-to-end CFG verification of `RawVec<T, Global>::new_in()` calling `NonNull::dangling()`
    and constructing `vecRawCanonMrVal (vecDanglingPtr elemAl) 0` (no heap allocation, valid for both ZST & non-ZST). -/
theorem lfn_spec_rawVecNewIn (TermPost : TerminationInfo → IProp GF)
    (func danglingFn : Function) (danglingName : FnName) (danglingPtr : ThinPointer (BasicProvenance Unit))
    (t1 t2 : LocalName) (b0 w1 b1 : BbName) (w1_stmts : List Statement) (uw1 : Option BbName)
    (elemAl : Align) (hal : elemAl.log2 < 64)
    (hwf_fn : Function.Wf X86_64 func pc.env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0)
    (ht1_ge : compare (ln 1) t1 ≠ .gt) (ht2_ge : compare (ln 1) t2 ≠ .gt)
    (hne01 : ln 0 ≠ t1) (hne02 : ln 0 ≠ t2) (hne12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some vecRawCanonTy)
    (hf1 : func.locals.get t1 = some stdNonNullThinTy) (hf2 : func.locals.get t2 = some u64Ty)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t1, .StorageLive t2],
      .Call (.Constant (.FnPointer danglingName) (.Ptr .FnPtr)) func.calling_convention [] (.Local t1) (some w1) uw1, .Regular⟩)
    (hbbW1 : func.blocks.get w1 = some ⟨w1_stmts, .Goto b1, .Regular⟩)
    (hw1 : w1_stmts = [] ∨ w1_stmts = [.Validate (.Local t1) false])
    (hbb1 : func.blocks.get b1 = some ⟨
      [.Assign (.Local t2) (.Constant (.Int 0) u64Ty),
       .Assign (.Local (ln 0)) (.Tuple [.Load (.Local t1), .Load (.Local t2)] vecRawCanonTy),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩)
    (hd_ptr : pc.env.fn_ptrs.get danglingName = some danglingPtr)
    (hd_from : (pc.env.fnFromPtr (.Ptr (danglingPtr.widen none))).run = .ret (.ok danglingFn))
    (hd_wf : Function.Wf X86_64 danglingFn pc.env.prog) (hd_vsz : danglingFn.localsValidSize X86_64 = true)
    (hd_conv : func.calling_convention = danglingFn.calling_convention)
    (hd_ret : danglingFn.locals.get danglingFn.ret = some stdNonNullThinTy)
    (hd_args : danglingFn.args = []) :
    lfn_spec pc TermPost danglingFn (nonNullDanglingFullLFnSpec elemAl) ⊢@{IProp GF}
      lfn_spec pc TermPost func (rawVecNewInFullLFnSpec elemAl) := by
  iintro #Hd_wp
  unfold rawVecNewInFullLFnSpec withUnsyncNaPool rawVecNewInLFnSpec lfn_spec lfn_wp live_fn_wp
  imodintro
  iintro %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  ihave #Hd_live : live_fn_spec pc.env TermPost danglingFn
      (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Ptr (vecDanglingPtr elemAl)⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) $$ []
  · iapply (lfn_spec_to_live_fn_spec_frame (pc := pc) TermPost danglingFn (nonNullDanglingFullLFnSpec elemAl) γt F
      (fun a => iprop(⌜a = []⌝ ∗ NaPool γt (↑unsyncN)))
      (fun rv => iprop(⌜rv = .Ptr (vecDanglingPtr elemAl)⌝ ∗ NaPool γt (↑unsyncN)))
      (fun _ => .rfl) (fun _ => .rfl))
    unfold lfn_spec lfn_wp live_fn_wp; iexact Hd_wp
  have hwf0 : vecRawCanonTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf1 : stdNonNullThinTy.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf2 : u64Ty.Wf X86_64 pc.env.prog := (Function.wf_locals_get hwf_fn hf2).1
  have hsz_8 : Target.validSize X86_64 ⟨8⟩ = true := by decide
  have hrep0 : u64IntTy.canRepresent 0 = true := x86_64_usize_canRepresent_ofNat (by decide)
  obtain ⟨hpos, hrep⟩ := isValidVecAlign_pos_lt64 hal
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨⟨%_, Hna⟩, Hpool⟩ Hret Hargs Hdst Hcont
  have hargs_eq : args = [] := List.eq_nil_of_length_eq_zero (by simpa [hargs] using hp.2.2.2.2.2.2.2.2.1.symm)
  have hlive_spec : ⊢@{IProp GF} live_fn_spec pc.env TermPost func
      (fun a => iprop(((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F) ∗
        live_fn_spec pc.env TermPost danglingFn
          (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
          (fun rv => iprop((⌜rv = .Ptr (vecDanglingPtr elemAl)⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))))
      (fun rv => iprop((⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)) := by
    refine std_enter_fn_0 pc.env TermPost func (ln 1) vecRawCanonTy ⟨16⟩ ⟨3⟩ _ _
      hargs (by rw [hret]; exact hf0) (by rw [hret]; decide) rfl ?_
    intro tid' callers' caller_fr' nb' ub' caller_ret_ptr' up' fr_locals ret_ptr' id0 fr' hlive hprov0
    iintro ⟨⟨⟨⟨%_, Hna'⟩, Hpool'⟩, #Hd_live⟩, Htok0, Hun0, Hdst', Hcont'⟩
    dsimp only [fr']; rw [hstart]; rw [hret] at hlive
    std_sl_hl hlive pt1 id1 hprov1 Htok1 Hun1 at t1 with hbb0, hf1, hsz_8
    std_sl_hl hlive pt2 id2 hprov2 Htok2 Hun2 at t2 with hbb0, hf2, hsz_8
    iapply (vec_live_wp_call_0 pc.env TermPost tid' _ (callers' ++ [caller_fr']) _ up' _
      danglingName (.Ptr .FnPtr) func.calling_convention t1 w1 uw1 danglingFn danglingPtr pt1 stdNonNullThinTy
      (fun a => iprop((⌜a = []⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F))
      (fun rv => iprop((⌜rv = .Ptr (vecDanglingPtr elemAl)⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb0 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }
    { exact hd_ptr }; { exact hd_from }; { exact hd_wf }; { exact hd_vsz }
    { exact hd_conv }; { exact hd_ret }; { exact std_abi_self_nonNull .None (Or.inl rfl) }; { exact hd_args }
    inext; isplitl [Hun1]; { iexact Hun1 }
    isplitl [Hna' Hpool']
    · isplitr [Hpool']
      · isplitr; · ipureintro; rfl
        iexact Hna'
      · iexact Hpool'
    isplitr; · iexact Hd_live
    iintro %rv ⟨⟨%hrv, Hna''⟩, Hpool''⟩ _ Hpt1
    subst hrv; dsimp only [StackFrame.jumpToBlock]
    std_opt_val_goto widePtrWf_X86_64 hlive hwf1 Hpt1 stdNonNullThinTy_hasNoSafePtrs at hbbW1, hf1, hw1
    iapply (live_wp_assign_const_int_uninit widePtrWf_X86_64)
    { exact hbb1 }; { rfl }; { rfl }; { exact hf2 }; { exact hlive.get (by live_mem) }; { exact hwf2 }; { exact hrep0 }
    inext; isplitl [Hun2]; { iexact Hun2 }; iintro Hpt2
    iapply (std_live_wp_assign_tuple2_uninit widePtrWf_X86_64 (v1 := .Ptr (vecDanglingPtr elemAl)) (v2 := .Int 0))
    { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hf2 }; { exact hlive.get (by live_mem) }
    { exact hwf0 }; { exact hwf1 }; { exact hwf2 }; { exact stdNonNullThinTy_hasNoSafePtrs }; { exact ty_hasNoSafePtrs_u64 }
    { iintro #_
      have hvv := vecRawCanonTy_val_valid (GF := GF) pc.env ⟨elemAl.bytes, none⟩ 0 hrep (Int.ne_of_gt hpos) hrep0
      unfold vecDanglingPtr; unfold vecRawCanonMrVal at hvv; iapply hvv }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt1]; { iexact Hpt1 }; isplitl [Hpt2]; { iexact Hpt2 }
    iintro Hp0 Hpt1 Hpt2
    std_sd_hb hlive Htok2 Hpt2 at t2 with hbb1, hf2
    std_sd_hb hlive Htok1 Hpt1 at t1 with hbb1, hf1
    iapply (live_wp_return_fn_live widePtrWf_X86_64 (ret_sz := ⟨16⟩) (ret_al := ⟨3⟩)
      (Post := fun rv => iprop((⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝ ∗ NaPool γt (↑unsyncN)) ∗ NaPool γt F)))
    { exact hbb1 }; { rfl }; { rfl }; { rfl }; { rw [hret]; exact hf0 }
    { rw [hret]; exact hlive.get (by live_mem) }; { rw [hret]; exact hlive.perm_ret [] (by live_mem) rfl }
    { exact hprov0 }; { exact vecRawCanonTy_layout? }; { exact hwf0 }; { exact vecRawCanonTy_hasNoSafePtrs }
    isplitl [Htok0]; { iexact Htok0 }; isplitl [Hp0]; { iexact Hp0 }
    isplitl [Hdst']; { iexact Hdst' }; isplitl [Hcont']; { iexact Hcont' }
    · isplitl []
      · unfold listSep; itrivial
      · isplitr [Hpool'']
        · isplitr; · ipureintro; rfl
          iexact Hna''
        · iexact Hpool''
  ihave Henter := hlive_spec
  iunfold live_fn_spec at Henter; iunfold live_fn_wp at Henter
  iapply Henter $$ %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty [] [Hna Hpool Hd_live] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hd_live]
    · isplitr [Hpool]
      · isplitr
        · ipureintro; exact hargs_eq
        · iexact Hna
      · iexact Hpool
    · try unfold live_fn_spec live_fn_wp
      iexact Hd_live
  · iintro %rv %cth %hj ⟨⟨%hrv, Hna'⟩, Hp'⟩ Hpt
    iapply Hcont $$ %rv %cth [] [Hna' Hp'] Hpt
    · ipureintro; exact hj
    · isplitr [Hp']
      · isplitr
        · ipureintro; exact hrv
        · iexact Hna'
      · iexact Hp'

/-- Canonical postcondition payload of `RawVecInner::with_capacity_in` / `allocate_in`:
    - When `elemSz == 0 ∨ cap == 0`: dangling aligned pointer with `cap = 0`.
    - When non-ZST `0 < cap` & safe bound holds: live heap `(aid, ptr, allocSz)` with `stackSlotTok` +
      `live_place_pts_uninit` of `bufTyOf cap.toNat`.
    - When capacity overflows `isize::MAX - (elemAl - 1)`: `False` (diverges to `TermPost .Abort`). -/
noncomputable def rawVecWithCapPost (pc : ProgCtx X86_64) (elemSz : Size) (elemAl : Align)
    (bufTyOf : Nat → Ty) (cap : Usize64) (rv : MrValue) : IProp GF :=
  if elemSz.bytesNat == 0 ∨ cap.toNat == 0 then
    iprop(⌜rv = vecRawCanonMrVal (vecDanglingPtr elemAl) 0⌝)
  else if vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat then
    iprop(∃ (aid : AllocId) (ptr : MrThinPtr) (allocSz : Size),
      ⌜rv = vecRawCanonMrVal (ptr.widen none) cap.val ∧
        0 < ptr.addr ∧ elemAl.isAligned ptr.addr = true ∧
        SpecInt.inBounds (ptr.addr + allocSz.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
        SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
        ptr.provenance = some (aid, ()) ∧
        allocSz.bytesNat = cap.toNat * elemSz.bytesNat ∧
        allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1)⌝ ∗
      stackSlotTok X86_64 aid .Heap ptr.addr allocSz elemAl ∗
      live_place_pts_uninit X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (bufTyOf cap.toNat))
  else
    iprop(⌜False⌝)

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `RawVec<T, Global>::with_capacity_in(cap)`. -/
noncomputable def rawVecWithCapInFullLFnSpec (pc : ProgCtx X86_64)
    (TermPost : TerminationInfo → IProp GF)
    (elemSz : Size) (elemAl : Align)
    (bufTyOf : Nat → Ty) (cap : Usize64) : LFnSpec GF :=
  withUnsyncNaPool
    { Pre := fun _ args =>
        iprop(⌜args = [(.Int cap.val, u64Ty)]⌝ ∗
          (if elemSz.bytesNat == 0 ∨ cap.toNat == 0 then emp
           else if vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat then emp
           else TermPost .Abort))
      Post := fun _ rv => rawVecWithCapPost pc elemSz elemAl bufTyOf cap rv }

/-- Combined `sglob.inv` (`PromotedCache4`) bundle providing `LAYOUT` (`elemSz`, `elemAl`) and
    `isize::MAX` `lfn_spec`s directly for `RawVecInner::with_capacity_in` / `allocate_in` (`M69`, `M70`). -/
theorem StaticGlobalEnv.prom4_rawVec_layout_isize_specs
    (sglob : StaticGlobalEnv X86_64 GF Eff pc) (TermPost : TerminationInfo → IProp GF)
    {cfg : PromotedCache4Cfg} (hcfg : sglob.prom4Cfg? = some cfg)
    (layoutFn layoutInnerFn isizeFn isizeInnerFn : Function)
    (layoutInnerName isizeInnerName : FnName)
    (retL flagL unitL retI flagI unitI : LocalName)
    (postL unlockL postI unlockI : BbName)
    (hwfL : PromotedCacheOuterWf layoutFn cfg.lockName cfg.layout.flagName cfg.layout.retBufName stdLayoutTy
      retL flagL unitL (cacheBb 6) postL unlockL [cfg.layout.flagName])
    (hwfI : PromotedCacheOuterWf isizeFn cfg.lockName cfg.isizeMax.flagName cfg.isizeMax.retBufName stdI64Ty
      retI flagI unitI (cacheBb 6) postI unlockI [cfg.isizeMax.flagName])
    (hbb6L : layoutFn.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.layout.flagName] (.Local flagL) (some (cacheBb 7)), .Regular⟩)
    (hbb7L : layoutFn.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagL)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postL, .Regular⟩)
    (hbb8L : layoutFn.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer layoutInnerName) (.Ptr .FnPtr)) layoutFn.calling_convention [] (.Local retL) (some postL) none, .Regular⟩)
    (hbb6I : isizeFn.blocks.get (cacheBb 6) = some ⟨[], .Intrinsic .AtomicLoad [cachePtrExpr cfg.isizeMax.flagName] (.Local flagI) (some (cacheBb 7)), .Regular⟩)
    (hbb7I : isizeFn.blocks.get (cacheBb 7) = some ⟨[], .Switch (.Load (.Local flagI)) (SpecMap.empty.insert 0 (cacheBb 8)).2 postI, .Regular⟩)
    (hbb8I : isizeFn.blocks.get (cacheBb 8) = some ⟨[], .Call (.Constant (.FnPointer isizeInnerName) (.Ptr .FnPtr)) isizeFn.calling_convention [] (.Local retI) (some postI) none, .Regular⟩)
    (hL_vsz : layoutFn.localsValidSize X86_64 = true) (hI_vsz : isizeFn.localsValidSize X86_64 = true)
    (lip : ThinPointer (BasicProvenance Unit)) (hLp : pc.env.fn_ptrs.get layoutInnerName = some lip)
    (hLf : (pc.env.fnFromPtr (.Ptr (lip.widen none))).run = .ret (.ok layoutInnerFn))
    (hLwf : Function.Wf X86_64 layoutInnerFn pc.env.prog) (hLvsz : layoutInnerFn.localsValidSize X86_64 = true)
    (hLc : layoutFn.calling_convention = layoutInnerFn.calling_convention)
    (hLr : layoutInnerFn.locals.get layoutInnerFn.ret = some stdLayoutTy) (hLa : layoutInnerFn.args = [])
    (iip : ThinPointer (BasicProvenance Unit)) (hIp : pc.env.fn_ptrs.get isizeInnerName = some iip)
    (hIf : (pc.env.fnFromPtr (.Ptr (iip.widen none))).run = .ret (.ok isizeInnerFn))
    (hIwf : Function.Wf X86_64 isizeInnerFn pc.env.prog) (hIvsz : isizeInnerFn.localsValidSize X86_64 = true)
    (hIc : isizeFn.calling_convention = isizeInnerFn.calling_convention)
    (hIr : isizeInnerFn.locals.get isizeInnerFn.ret = some stdI64Ty) (hIa : isizeInnerFn.args = [])
    (hwf_lay : stdLayoutTy.Wf X86_64 pc.env.prog) :
    sglob.inv ∗
      lfn_spec pc TermPost layoutInnerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 pc.env (cfg.layoutEntryHi (T := X86_64)).toCacheEntry 0)
          Post := fun _ rv => iprop(⌜rv = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 pc.env (cfg.layoutEntryHi (T := X86_64)).toCacheEntry fPub) } ∗
      lfn_spec pc TermPost isizeInnerFn
        { Pre := fun _ args => iprop(⌜args = []⌝ ∗ cacheEntryLockTok X86_64 pc.env (cfg.isizeMaxEntryHi (T := X86_64)).toCacheEntry 0)
          Post := fun _ rv => iprop(⌜rv = .Int stdIsizeMax⌝ ∗
            ∃ fPub : Int, ⌜fPub = 1 ∨ fPub = 2⌝ ∗ cacheEntryLockTok X86_64 pc.env (cfg.isizeMaxEntryHi (T := X86_64)).toCacheEntry fPub) }
      ⊢@{IProp GF}
      lfn_spec pc TermPost layoutFn
        { Pre := fun _ args => iprop(⌜args = []⌝),
          Post := fun _ rv => iprop(⌜rv = stdLayoutVal cfg.layout.elemSize cfg.layout.elemAlign⌝) } ∗
      lfn_spec pc TermPost isizeFn
        { Pre := fun _ args => iprop(⌜args = []⌝),
          Post := fun _ rv => iprop(⌜rv = .Int stdIsizeMax⌝) } := by
  iintro ⟨#Hinv, #HL_in, #HI_in⟩
  have hwf_i64 : stdI64Ty.Wf X86_64 pc.env.prog := by unfold stdI64Ty Ty.Wf Ty.checkWf IntType.checkWf; rfl
  have hwf_u8 : (Ty.Int cacheU8IntTy).Wf X86_64 pc.env.prog := by unfold cacheU8IntTy Ty.Wf Ty.checkWf IntType.checkWf; rfl
  have hwf_u : _root_.MiniRust.unitTy.Wf X86_64 pc.env.prog := ty_wf_unit_X86_64 pc.env.prog
  have hmax1 : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize X86_64) := by decide
  have habi_i64 : checkAbiCompatibility stdI64Ty stdI64Ty = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
  isplitr
  · iapply (sglob.prom4_layout_outer_lfn_spec widePtrWf_X86_64 TermPost hcfg layoutFn layoutInnerFn layoutInnerName
      retL flagL unitL postL unlockL hwfL hbb6L hbb7L hbb8L hwf_lay hwf_u8 hwf_u hL_vsz hmax1
      lip hLp hLf hLwf hLvsz hLc hLr std_abi_self_layout hLa)
    isplitr; · iexact Hinv
    iexact HL_in
  · iapply (sglob.prom4_isizeMax_outer_lfn_spec widePtrWf_X86_64 TermPost hcfg isizeFn isizeInnerFn isizeInnerName
      retI flagI unitI postI unlockI hwfI hbb6I hbb7I hbb8I hwf_i64 hwf_u8 hwf_u hI_vsz hmax1
      iip hIp hIf hIwf hIvsz hIc hIr habi_i64 hIa)
    isplitr; · iexact Hinv
    iexact HI_in

/-- Helper lifting `std_live_fn_spec_globalAllocate`'s postcondition (or `RawVec` heap allocation)
    into `rawVecWithCapInFullLFnSpec` when `0 < cap.toNat`, `elemSz.bytesNat ≠ 0`, and
    `vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true`. -/
theorem rawVecWithCapIn_nonZst_safe_of_globalAlloc
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (elemSz : Size) (elemAl : Align) (bufTyOf : Nat → Ty) (cap : Usize64)
    (hnz : elemSz.bytesNat ≠ 0) (hcap_pos : 0 < cap.toNat)
    (hsafe : vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true) :
    lfn_spec pc TermPost func
      (withUnsyncNaPool
        { Pre := fun _ args => iprop(⌜args = [(.Int cap.val, u64Ty)]⌝)
          Post := fun _ rv =>
            iprop(∃ (aid : AllocId) (ptr : MrThinPtr),
              ⌜rv = vecRawCanonMrVal (ptr.widen none) cap.val ∧
                0 < ptr.addr ∧ elemAl.isAligned ptr.addr = true ∧
                SpecInt.inBounds (ptr.addr + (⟨cap.toNat * elemSz.bytesNat⟩ : Size).bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
                SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize X86_64) = true ∧
                ptr.provenance = some (aid, ())⌝ ∗
              stackSlotTok X86_64 aid .Heap ptr.addr ⟨cap.toNat * elemSz.bytesNat⟩ elemAl ∗
              live_place_pts_uninit X86_64 pc.env { ptr := ptr.widen none, aligned := true } (.own 1) (bufTyOf cap.toNat)) })
      ⊢@{IProp GF} lfn_spec pc TermPost func (rawVecWithCapInFullLFnSpec pc TermPost elemSz elemAl bufTyOf cap) := by
  have hne_or : ¬ (elemSz.bytesNat == 0 ∨ cap.toNat == 0) := by
    intro h; rcases h with h1 | h2
    · exact hnz (beq_iff_eq.mp h1)
    · exact Nat.ne_of_gt hcap_pos (beq_iff_eq.mp h2)
  have h1_le_al : 1 ≤ elemAl.bytesNat := Nat.one_le_two_pow
  have hbound : (⟨cap.toNat * elemSz.bytesNat⟩ : Size).bytes ≤ vecIsizeMax - (elemAl.bytes - 1) := by
    have hiff := (vecWithCapSafeBound_iff_int (lay_T := rustLayoutOfSized elemSz elemAl) (cap := cap) h1_le_al (Or.inr hcap_pos) hnz).mp hsafe
    simpa [UScalar.val_eq_toNat, Size.bytes, Size.bytesNat, Align.bytes, Align.bytesNat, Int.natCast_mul] using hiff
  refine lfn_spec_mono pc TermPost func _ _ (fun _ _ => ?_) fun γt rv => ?_
  · dsimp only [rawVecWithCapInFullLFnSpec, withUnsyncNaPool]
    rw [ite_eq_right (fun h => absurd h hne_or)]
    simp only [hsafe, ↓reduceIte]
    exact BI.sep_mono_left BI.sep_elim_left
  unfold rawVecWithCapInFullLFnSpec withUnsyncNaPool rawVecWithCapPost
  dsimp only
  rw [ite_eq_right (fun h => absurd h hne_or)]
  simp only [hsafe, ↓reduceIte]
  iintro ⟨⟨%aid, %ptr, %⟨hrv, hpos, hal_ok, hinb_end, hinb_addr, hprov⟩, Htok, Hun⟩, Hpool⟩
  isplitr [Hpool]
  · iexists aid, ptr, ⟨cap.toNat * elemSz.bytesNat⟩
    isplitr
    · ipureintro; exact ⟨hrv, hpos, hal_ok, hinb_end, hinb_addr, hprov, rfl, hbound⟩
    · iframe Htok Hun
  · iexact Hpool

/-- `rawVecWithCapInFullLFnSpec` from a diverging capacity-overflow `ldiverging_fn_spec` when
    `elemSz.bytesNat ≠ 0`, `0 < cap.toNat`, and `vecWithCapSafeBound ... = false`. -/
theorem lfn_spec_rawVecWithCapIn_overflow
    (TermPost : TerminationInfo → IProp GF) (func : Function)
    (elemSz : Size) (elemAl : Align) (bufTyOf : Nat → Ty) (cap : Usize64)
    (hnz : elemSz.bytesNat ≠ 0) (hcap_pos : 0 < cap.toNat)
    (hfail : vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = false) :
    ldiverging_fn_spec pc TermPost func
        (fun _ args => iprop(⌜args = [(.Int cap.val, u64Ty)]⌝ ∗ TermPost .Abort))
      ⊢@{IProp GF}
      lfn_spec pc TermPost func (rawVecWithCapInFullLFnSpec pc TermPost elemSz elemAl bufTyOf cap) := by
  have hne_or : ¬ (elemSz.bytesNat == 0 ∨ cap.toNat == 0) := by
    intro h; rcases h with h1 | h2
    · exact hnz (beq_iff_eq.mp h1)
    · exact Nat.ne_of_gt hcap_pos (beq_iff_eq.mp h2)
  refine (ldiverging_fn_spec_to_lfn_spec_unsyncNaPool pc TermPost func
    (fun _ args => iprop(⌜args = [(.Int cap.val, u64Ty)]⌝ ∗ TermPost .Abort)) (fun _ _ => iprop(⌜False⌝))).trans ?_
  unfold rawVecWithCapInFullLFnSpec withUnsyncNaPool
  refine lfn_spec_mono pc TermPost func _ _ (fun _ _ => ?_) fun γt rv => ?_
  · dsimp only
    rw [ite_eq_right (fun h => absurd h hne_or)]
    simp only [hfail, Bool.false_eq_true, ↓reduceIte]
    exact .rfl
  · unfold rawVecWithCapPost
    dsimp only; rw [ite_eq_right (fun h => absurd h hne_or)]
    simp only [hfail, Bool.false_eq_true, ↓reduceIte]
    iintro %hf; exact False.elim hf

end RawVecCFGSpecs

end RawVecAndAllocHelpers

/-! ## Section 4: `NaPool γt (↑unsyncN)`-Absorbing Core `Vec<T>` `LFnSpec`s & `lfn_wp`/`lfn_spec` Proofs -/

section CoreVecSpecsAndWPs

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx X86_64}

section VecFieldAndUnpackHelpers

theorem vec_nodup_get_ne {α : Type} : ∀ {xs : List α}, xs.Nodup →
    ∀ (i j : Nat) (hi : i < xs.length := by simp) (hj : j < xs.length := by simp) (_hij : i ≠ j := by decide),
    xs[i] ≠ xs[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: xs, hnd, 0, j + 1, _, hj, _ => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, hnd, i + 1, 0, hi, _, _ => fun heq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact (List.nodup_cons.mp hnd).1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, hij =>
    vec_nodup_get_ne (List.nodup_cons.mp hnd).2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem checkAbiCompatibility_vecRawCanonTy :
    checkAbiCompatibility vecRawCanonTy vecRawCanonTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only [vecRawCanonTy]
  change (assertM true _ >>= fun _ => if false = true then Pure.pure false else
    checkFieldsAbi [(Size.ZERO, stdNonNullThinTy), (⟨8⟩, u64Ty)] [(Size.ZERO, stdNonNullThinTy), (⟨8⟩, u64Ty)] >>=
      fun ok => Pure.pure (ok && true && true)) = .ret true
  rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else
    checkAbiCompatibility stdNonNullThinTy stdNonNullThinTy >>= fun ok => if !ok = true then Pure.pure false else
    checkFieldsAbi [(⟨8⟩, u64Ty)] [(⟨8⟩, u64Ty)]) >>= _ = .ret true
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_nonNull .None (Or.inl rfl)]
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else
    checkAbiCompatibility u64Ty u64Ty >>= fun ok => if !ok = true then Pure.pure false else
    checkFieldsAbi [] []) >>= _ = .ret true
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_u64]
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vec_align8_add_emod (addr : Int) (k : Int)
    (hal : (⟨3⟩ : Align).isAligned addr = true) (hk : k % 8 = 0) :
    (⟨3⟩ : Align).isAligned (addr + k) = true := by
  have hp8 : addr % 8 = 0 := (beq_iff_eq.mp hal : addr.emod 8 = 0)
  change ((addr + k) % (8 : Int) == 0) = true
  rw [Int.add_emod, hp8, hk]; rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecRawCanonTy_field_aligned (p : ThinPointer (BasicProvenance Unit))
    (hal : (⟨3⟩ : Align).isAligned p.addr = true) :
    ∀ f ∈ [(Size.ZERO, stdNonNullThinTy), (⟨8⟩, u64Ty)],
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (p.addr + f.1.bytes) = true := by
  intro f hf fsz fal hflay
  have hpa : Target.ptrAlign X86_64 = ⟨3⟩ := rfl
  have hmin : min ⟨u64IntTy.size.bytes.toNat.log2⟩ (Target.intMaxAlign X86_64) = ⟨3⟩ := by decide
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
  rcases hf with rfl | rfl <;> cases hflay
  · rw [hpa]; simpa [Size.ZERO, Size.bytes] using hal
  · rw [hmin]; exact vec_align8_add_emod p.addr 8 hal rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecRawCanonTy_field_inbounds (p : ThinPointer (BasicProvenance Unit))
    (hpos : 0 < p.addr) (hinb : SpecInt.inBounds (p.addr + 16) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds (p.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
    SpecInt.inBounds (p.addr + (⟨8⟩ : Offset).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
  have hpos_i : (0 : Int) < p.addr := hpos
  have h8 : (⟨8⟩ : Offset).bytes = 8 := rfl
  refine ⟨by simpa [Size.ZERO, Size.bytes] using specInt_inBounds_unsigned_le (Int.le_of_lt hpos_i) (by omega) hinb, ?_⟩
  rw [h8]; exact specInt_inBounds_unsigned_le (by omega) (by omega) hinb

omit [LLBCBaseGS GF] in
theorem vec_live_wp_assign_tuple3_uninit
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem X86_64) → IProp GF) (callers : SpecList (StackFrame (BasicMem X86_64)))
    (fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst s1 s2 s3 : LocalName) (tup_ty ty1 ty2 ty3 : Ty) (dst_ptr p1 p2 p3 : ThinPointer (BasicProvenance Unit))
    (dq1 dq2 dq3 : DFrac) (v1 v2 v3 : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Tuple [.Load (.Local s1), .Load (.Local s2), .Load (.Local s3)] tup_ty)))
    (hfdst : fr.func.locals.get dst = some tup_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs1 : fr.func.locals.get s1 = some ty1) (hs1 : fr.locals.get s1 = some p1)
    (hfs2 : fr.func.locals.get s2 = some ty2) (hs2 : fr.locals.get s2 = some p2)
    (hfs3 : fr.func.locals.get s3 = some ty3) (hs3 : fr.locals.get s3 = some p3)
    (hwf_tup : tup_ty.Wf X86_64 env.prog)
    (hwf1 : ty1.Wf X86_64 env.prog) (hwf2 : ty2.Wf X86_64 env.prog) (hwf3 : ty3.Wf X86_64 env.prog)
    (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true) (hno3 : ty3.hasNoSafePtrs = true)
    (hval_tup : val_valid X86_64 env v1 ty1 ∗ val_valid X86_64 env v2 ty2 ∗ val_valid X86_64 env v3 ty3
      ⊢@{IProp GF} val_valid X86_64 env (.Tuple [v1, v2, v3]) tup_ty) :
    ▷ (live_place_pts_uninit X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tup_ty ∗
      live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 ∗
      live_place_pts X86_64 env { ptr := p3.widen none, aligned := true } dq3 v3 ty3 ∗
      (live_place_pts X86_64 env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v1, v2, v3]) tup_ty -∗
        live_place_pts X86_64 env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        live_place_pts X86_64 env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 -∗
        live_place_pts X86_64 env { ptr := p3.widen none, aligned := true } dq3 v3 ty3 -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst)
    (.Tuple [.Load (.Local s1), .Load (.Local s2), .Load (.Local s3)] tup_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hs1, Hs2, Hs3, Hk⟩
  ihave Hpl := iwp_evalPlace_local (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env dst fr tup_ty dst_ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfdst hdst $$ []
  · itrivial
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 $$ Hs1 with ⟨Hs1, #Hv1⟩
  icases live_place_pts_extract_val_valid env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 $$ Hs2 with ⟨Hs2, #Hv2⟩
  icases live_place_pts_extract_val_valid env { ptr := p3.widen none, aligned := true } dq3 v3 ty3 $$ Hs3 with ⟨Hs3, #Hv3⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s1 ty1 p1 dq1 v1
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfs1 hs1 hwf1 hno1 $$ Hs1
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s2 ty2 p2 dq2 v2
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfs2 hs2 hwf2 hno2 $$ Hs2
  ihave Hld3 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s3 ty3 p3 dq3 v3
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfs3 hs3 hwf3 hno3 $$ Hs3
  apply (iwp_evalValue_tuple (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, #Hv1⟩, #Hv2⟩, #Hv3⟩, Hld1⟩, Hld2⟩, Hld3⟩
  iapply IrisITree.wpi_wand $$ Hld1; iintro %r1 ⟨%hr1, Hs1'⟩; subst hr1; dsimp only
  apply (iwp_evalValueList_cons (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, #Hv1⟩, #Hv2⟩, #Hv3⟩, Hld2⟩, Hld3⟩, Hs1'⟩
  iapply IrisITree.wpi_wand $$ Hld2; iintro %r2 ⟨%hr2, Hs2'⟩; subst hr2; dsimp only
  apply (iwp_evalValueList_cons (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, #Hv1⟩, #Hv2⟩, #Hv3⟩, Hld3⟩, Hs1'⟩, Hs2'⟩
  iapply IrisITree.wpi_wand $$ Hld3; iintro %r3 ⟨%hr3, Hs3'⟩; subst hr3; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) _root_.MiniRust.Iris.NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %r4 %hr4; rcases hr4 with rfl; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, widePtrWf_X86_64, hwf_tup⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · (iapply hval_tup; iframe Hv1 Hv2 Hv3)
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hs1' Hs2' Hs3'

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem extractVecFields?_is_tuple {u : LLBCVal} {ptr : MrPtr} {cap len : Int}
    (h : extractVecFields? u = some (ptr, cap, len)) :
    ∃ fs, u = .tuple fs := by
  cases u with
  | tuple fs => exact ⟨fs, rfl⟩
  | _ => simp [extractVecFields?] at h

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract underlying `vecShrRel` + `live_place_pts` of canonical 3-tuple `[ptr, cap, len]`
    from `(vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace`, together with restoration wand. -/
theorem vecHiTyRel_shrHiPlace_unpack (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (q : Qp) (p_vec : MrPlace)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs ws u ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)⌝ ∗
        live_place_pts X86_64 pc.env p_vec (.own q) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
        (live_place_pts X86_64 pc.env p_vec (.own q) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) -∗
          (vecHiTyRel H_T elemSz elemAl hZst).shrHiPlace γt q p_vec xs ws u) := by
  unfold HiTyRel.shrHiPlace
  dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨Hshr, Hpl⟩
  icases vecShrRel_extract_header H_T elemSz elemAl γt q xs ws u $$ Hshr with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hwlen, hbr⟩, Hshr'⟩
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  irevert Hpl; dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨%mv, Hpts, %hp1, %hp2⟩
  rcases hp1 with ⟨ptr', cap', len', hex', rfl, hinb', _⟩
  rw [hex] at hex'; injection hex' with h1; injection h1 with h2 h3; injection h3 with h4 h5; subst h2 h4 h5
  iexists ptr, cap, len
  isplitr; · ipureintro; exact ⟨hex, hhdr, hwlen, hbr⟩
  isplitl [Hpts]; · (unfold vecCanonMrVal; iexact Hpts)
  iintro Hpts'
  isplitl [Hshr']; · iexact Hshr'
  iexists (vecCanonMrVal ptr cap len)
  isplitl [Hpts']; · iexact Hpts'
  ipureintro
  exact ⟨⟨ptr, cap, len, hex, rfl, hinb', hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩,
    vecCanonMrVal ptr cap len, ptr, cap, len, hex, rfl, hinb', hhdr.2.2.2.2.2.1, hhdr.2.2.2.1, hhdr.2.2.1⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
/-- Extract underlying `vecOwnRel` + `live_place_pts` of canonical 3-tuple `[ptr, cap, len]`
    from `(vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace`, together with restoration wand. -/
theorem vecHiTyRel_ownHiPlace_unpack (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) :
    (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs v ⊢@{IProp GF}
      ∃ ptr cap len,
        ⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
          (if elemSz.bytesNat == 0 then cap = 0 else len ≤ cap)⌝ ∗
        live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr cap len) (vecCanonTy X86_64) ∗
        (∀ xs' v', vecOwnRel H_T elemSz elemAl γt xs' v' ∗
          (∃ ptr' cap' len', ⌜extractVecFields? v' = some (ptr', cap', len') ∧
            VecHeaderPure X86_64 elemAl ptr' cap' len' xs'.length⌝ ∗
            live_place_pts X86_64 pc.env p_vec (.own 1) (vecCanonMrVal ptr' cap' len') (vecCanonTy X86_64)) -∗
          (vecHiTyRel H_T elemSz elemAl hZst).ownHiPlace γt p_vec xs' v') := by
  unfold HiTyRel.ownHiPlace
  dsimp only [vecHiTyRel, vecHiTyRelWithSem, mkNoSafePtrHiTyRel]
  iintro ⟨Hown, Hpl⟩
  icases vecOwnRel_extract_header H_T elemSz elemAl γt xs v $$ Hown with
    ⟨%ptr, %cap, %len, %⟨hex, hhdr, hbr⟩, Hown'⟩
  obtain ⟨fs, rfl⟩ := extractVecFields?_is_tuple hex
  have hlo : (LLBCVal.tuple fs).hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex).2.1
  have hty_res : (vecResolvedTy X86_64).ty = vecCanonTy X86_64 := rfl
  irevert Hpl; dsimp only [vecSemTyInterp_x86_64, mkPrimSemTyInterp]
  rw [ite_eq_right (fun h => absurd h (by simp [hlo])), hty_res]
  iintro ⟨%mv, Hpts, %hp1, %hp2⟩
  rcases hp1 with ⟨ptr', cap', len', hex', rfl, _⟩
  rw [hex] at hex'; injection hex' with h1; injection h1 with h2 h3; injection h3 with h4 h5; subst h2 h4 h5
  iexists ptr, cap, len
  isplitr; · ipureintro; exact ⟨hex, hhdr, hbr⟩
  isplitl [Hpts]; · (unfold vecCanonMrVal; iexact Hpts)
  iintro %xs' %v' ⟨Hown', %ptr', %cap', %len', %⟨hex', hhdr'⟩, Hpts'⟩
  obtain ⟨fs', rfl⟩ := extractVecFields?_is_tuple hex'
  have hlo' : (LLBCVal.tuple fs').hasOuterLoan = false :=
    LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans (extractVecFields?_wf hex').2.1
  icases live_place_pts_extract_val_valid pc.env p_vec (.own 1) (vecCanonMrVal ptr' cap' len') (vecCanonTy X86_64) $$ Hpts' with ⟨Hpts', #Hvv'⟩
  have hvv_pure : val_valid (GF := GF) X86_64 pc.env (vecCanonMrVal ptr' cap' len') (vecCanonTy X86_64) ⊢
      iprop(⌜SpecInt.inBounds ptr'.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true⌝) := by
    unfold vecCanonMrVal vecCanonTy val_valid tuple_fields_valid val_valid ptr_valid
    iintro ⟨_, ⟨%hinb', _⟩, _⟩; ipureintro; exact hinb'
  icases hvv_pure $$ Hvv' with %hinb'
  isplitl [Hown']; · iexact Hown'
  dsimp only; rw [ite_eq_right (fun h => absurd h (by simp [hlo']))]
  iexists (vecCanonMrVal ptr' cap' len')
  isplitl [Hpts']; · iexact Hpts'
  ipureintro
  exact ⟨⟨ptr', cap', len', hex', rfl, hinb', hhdr'.2.2.2.2.2.1, hhdr'.2.2.2.1, hhdr'.2.2.1⟩,
    vecCanonMrVal ptr' cap' len', ptr', cap', len', hex', rfl, hinb', hhdr'.2.2.2.2.2.1, hhdr'.2.2.2.1, hhdr'.2.2.1⟩

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecCanonTy_field_aligned (p : ThinPointer (BasicProvenance Unit))
    (hal : (⟨3⟩ : Align).isAligned p.addr = true) :
    ∀ f ∈ [(Size.ZERO, Ty.Ptr (.Raw .None)), (Target.ptrSize X86_64, .Int (IntType.usizeTy X86_64)),
      ((Target.ptrSize X86_64).mulNat 2, .Int (IntType.usizeTy X86_64))],
      ∀ fsz fal, f.2.layout? X86_64 = some (.Sized fsz fal) → fal.isAligned (p.addr + f.1.bytes) = true := by
  intro f hf fsz fal hflay
  have hpa : Target.ptrAlign X86_64 = ⟨3⟩ := rfl
  have hmin : min ⟨(IntType.usizeTy X86_64).size.bytes.toNat.log2⟩ (Target.intMaxAlign X86_64) = ⟨3⟩ := by decide
  have h8 : (Target.ptrSize X86_64).bytes = 8 := rfl
  have h16 : ((Target.ptrSize X86_64).mulNat 2).bytes = 16 := rfl
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hf
  rcases hf with rfl | rfl | rfl <;> cases hflay
  · rw [hpa]; simpa [Size.ZERO, Size.bytes] using hal
  · rw [hmin, h8]; exact vec_align8_add_emod p.addr 8 hal rfl
  · rw [hmin, h16]; exact vec_align8_add_emod p.addr 16 hal rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem vecCanonTy_field_inbounds (p : ThinPointer (BasicProvenance Unit))
    (hpos : 0 < p.addr) (hinb : SpecInt.inBounds (p.addr + 24) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds (p.addr + Size.ZERO.bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
    SpecInt.inBounds (p.addr + (Target.ptrSize X86_64).bytes) .Unsigned (Target.ptrSize X86_64) = true ∧
    SpecInt.inBounds (p.addr + ((Target.ptrSize X86_64).mulNat 2).bytes) .Unsigned (Target.ptrSize X86_64) = true := by
  have hpos_i : (0 : Int) < p.addr := hpos
  have h8 : (Target.ptrSize X86_64).bytes = 8 := rfl
  have h16 : ((Target.ptrSize X86_64).mulNat 2).bytes = 16 := rfl
  refine ⟨by simpa [Size.ZERO, Size.bytes] using specInt_inBounds_unsigned_le (Int.le_of_lt hpos_i) (by omega) hinb,
    ?_, ?_⟩
  · rw [h8]; exact specInt_inBounds_unsigned_le (by omega) (by omega) hinb
  · rw [h16]; exact specInt_inBounds_unsigned_le (by omega) (by omega) hinb

end VecFieldAndUnpackHelpers

section VecCoreLFnSpecs

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::new() -> Vec<T>`
    over `vecHiTyRelWithSem` (unconditional for both ZST `Vec<()>` and non-ZST `Vec<T>`). -/
noncomputable def vecNewLFnSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    LFnSpec GF where
  Pre γt args := iprop(⌜args = []⌝ ∗ NaPool γt (↑unsyncN))
  Post γt rv := iprop((vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗ NaPool γt (↑unsyncN))

/-- Canonical `X86_64` specialization of `vecNewLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecNewHiRelSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    LFnSpec GF :=
  vecNewLFnSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::with_capacity(cap) -> Vec<T>`
    over `vecHiTyRelWithSem`, coupled to `wpWith (MSpecs γt) ⊤ TermPost (vec_with_capacity_itree ...) Ψ`
    (covering `cap == 0`, ZST `elemSz == 0`, valid non-ZST heap allocation, and overflow panic). -/
noncomputable def vecWithCapacityLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (cap : Usize64) (Ψ : List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Int cap.val, u64Ty)]⌝ ∗ NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_with_capacity_itree (rustLayoutOfSized elemSz elemAl) cap) Ψ)
  Post γt rv :=
    iprop(⌜vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat = true⌝ ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).hiOwnVal γt [] rv ∗
      NaPool γt (↑unsyncN) ∗ Ψ [])

/-- Canonical `X86_64` specialization of `vecWithCapacityLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecWithCapacityHiRelSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (cap : Usize64) (Ψ : List H_T.HiTy → IProp GF) : LFnSpec GF :=
  vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl
    (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst cap Ψ

theorem vecWithCapacityLFnSpec_mono
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (func : Function) (cap : Usize64) (Ψ₁ Ψ₂ : List H_T.HiTy → IProp GF)
    (hback : Ψ₂ [] ⊢@{IProp GF} Ψ₁ []) (hfwd : Ψ₁ [] ⊢@{IProp GF} Ψ₂ []) :
    lfn_spec pc TermPost func
        (vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecWithCapacityLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst cap Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecWithCapacityLFnSpec
    iintro ⟨%ha, Hpool, Hwp⟩
    isplitr; · ipureintro; exact ha
    isplitl [Hpool]; · iexact Hpool
    cases h : vecWithCapSafeBound (rustLayoutOfSized elemSz elemAl) cap.toNat
    · rw [vec_with_capacity_itree_overflow h]
      dsimp only [_root_.Aeneas.ITree.panic]; rw [wpWith_term_eq, wpWith_term_eq]; iexact Hwp
    · rw [vec_with_capacity_itree_safe h, wpWith_pure, wpWith_pure]
      imod Hwp with Hψ; imodintro; iapply hback; iexact Hψ
  · intro γt rv; iunfold vecWithCapacityLFnSpec
    iintro ⟨%hs, Hhi, Hpool, Hψ⟩
    isplitr; · ipureintro; exact hs
    iframe Hhi Hpool; iapply hfwd; iexact Hψ

/-- Fractional `q : Qp` `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::len(&self) -> usize`
    over `vecHiTyRelWithSem` (unconditional for both ZST `Vec<()>` and non-ZST `Vec<T>`). -/
noncomputable def vecLenLFnSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  Post γt rv :=
    iprop(∃ n : Usize64,
        ⌜rv = .Int (Int.ofNat xs.length) ∧ n.toNat = xs.length ∧ n.val = Int.ofNat xs.length⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)

/-- Canonical `X86_64` specialization of `vecLenLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecLenHiRelSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF :=
  vecLenLFnSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    (.Ref .Immutable vecCanonPointee) q p_vec xs ws u

/-- Fractional `q : Qp` `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::is_empty(&self) -> bool`
    over `vecHiTyRelWithSem`. -/
noncomputable def vecIsEmptyLFnSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  Post γt rv :=
    iprop(⌜rv = .Bool xs.isEmpty⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)

/-- Canonical `X86_64` specialization of `vecIsEmptyLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecIsEmptyHiRelSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF :=
  vecIsEmptyLFnSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    (.Ref .Immutable vecCanonPointee) q p_vec xs ws u

/-- Fractional `q : Qp` `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::capacity(&self) -> usize`
    over `vecHiTyRelWithSem` (ZST `usize::MAX` vs non-ZST `cap ≥ xs.length`). -/
noncomputable def vecCapacityLFnSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  Post γt rv :=
    iprop(∃ capOut : Usize64,
        ⌜rv = .Int capOut.val ∧ vec_capacity_model (rustLayoutOfSized elemSz elemAl) xs capOut⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)

/-- Canonical `X86_64` specialization of `vecCapacityLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecCapacityHiRelSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : LFnSpec GF :=
  vecCapacityLFnSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    (.Ref .Immutable vecCanonPointee) q p_vec xs ws u

/-- Fractional `q : Qp` `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::as_slice(&self)` /
    `<Vec<T> as Deref>::deref`, coupled to `wpWith (MSpecs γt) ⊤ TermPost (vec_as_slice_itree ...) Ψ`
    (non-ZST returns `(sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace` + restore wand;
    ZST `elemSz.bytesNat = 0` aborts cleanly via `TermPost .Abort`). -/
noncomputable def vecAsSliceLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (Ψ : List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        sbr.elem_sz = elemSz ∧ sbr.elem_al = elemAl ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_as_slice_itree (rustLayoutOfSized elemSz elemAl) xs) Ψ)
  Post γt rv :=
    iprop(∃ (ptr : MrPtr) (cap len : Int),
      ⌜rv = .Ptr (ptr.thin_pointer.widen (some (.ElementCount len))) ∧
        extractVecFields? u = some (ptr, cap, len) ∧
        VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧
        0 < elemSz.bytesNat⌝ ∗
      (let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
       let ws_sl := ws.map Prod.snd
       let us_sl := ws.map Prod.fst
       iprop(NaPool γt (↑unsyncN) ∗
         (sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) ∗
         live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ∗
         ((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) -∗
           (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).shrHiPlace γt q p_vec xs ws u ∗
           live_place_inbounds X86_64 p_vec ⟨24⟩) ∗
         Ψ xs)))

theorem vecAsSliceLFnSpec_mono
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (func : Function) (q : Qp) (p_vec : MrPlace) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal)
    (Ψ₁ Ψ₂ : List H_T.HiTy → IProp GF)
    (hback : Ψ₂ xs ⊢@{IProp GF} Ψ₁ xs) (hfwd : Ψ₁ xs ⊢@{IProp GF} Ψ₂ xs) :
    lfn_spec pc TermPost func
        (vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecAsSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy q p_vec xs ws u Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecAsSliceLFnSpec
    iintro ⟨%ha, Hna, Hshr, #Hinb, Hwp⟩
    isplitr; · ipureintro; exact ha
    iframe Hna Hshr Hinb
    by_cases hz : elemSz.bytesNat = 0
    · have hz' : (rustLayoutOfSized elemSz elemAl).size = 0 := hz
      rw [vec_as_slice_itree_zst xs hz']
      dsimp only [_root_.Aeneas.ITree.panic]; rw [wpWith_term_eq, wpWith_term_eq]; iexact Hwp
    · rw [vec_as_slice_itree_nonZst xs (Nat.pos_of_ne_zero hz), wpWith_pure, wpWith_pure]
      imod Hwp with Hψ; imodintro; iapply hback; iexact Hψ
  · intro γt rv; iunfold vecAsSliceLFnSpec
    iintro ⟨%ptr, %cap, %len, %hp, Hna, Hsl, #Hi_sl, Hw, Hψ⟩
    iexists ptr, cap, len; isplitr; · ipureintro; exact hp
    dsimp only; iframe Hna Hsl Hi_sl Hw; iapply hfwd; iexact Hψ

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::as_mut_slice(&mut self)` /
    `<Vec<T> as DerefMut>::deref_mut`, coupled to `wpWith (MSpecs γt) ⊤ TermPost (vec_as_mut_slice_itree ...) Ψ`
    (non-ZST returns `(sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace` + length-preserving give-back wand;
    ZST `elemSz.bytesNat = 0` aborts cleanly via `TermPost .Abort`). -/
noncomputable def vecAsMutSliceLFnSpec
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF) :
    LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        sbr.elem_sz = elemSz ∧ sbr.elem_al = elemAl ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_as_mut_slice_itree (rustLayoutOfSized elemSz elemAl) xs) Ψ)
  Post γt rv :=
    iprop(∃ (ptr : MrPtr) (cap len : Int) (vs : List LLBCVal),
      ⌜rv = .Ptr (ptr.thin_pointer.widen (some (.ElementCount len))) ∧
        extractVecFields? v = some (ptr, cap, len) ∧
        VecHeaderPure X86_64 elemAl ptr cap len xs.length ∧
        0 < elemSz.bytesNat ∧ vs.length = xs.length⌝ ∗
      (let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
       iprop(NaPool γt (↑unsyncN) ∗
         (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs (.slice vs) ∗
         live_place_inbounds X86_64 p_slice ⟨xs.length * elemSz.bytesNat⟩ ∗
         (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
           (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs' (.slice vs') -∗
           ⌜xs'.length = xs.length⌝ ∗
           (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs' v ∗
           live_place_inbounds X86_64 p_vec ⟨24⟩) ∗
         Ψ (xs, fun xs' => if xs'.length == xs.length then Pure.pure xs' else _root_.Aeneas.ITree.panic))))

theorem vecAsMutSliceLFnSpec_mono
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (sliceSem : SemTyInterp X86_64 GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (callerPtrTy : PtrType) (func : Function) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ₁ Ψ₂ : (List H_T.HiTy × (List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (List H_T.HiTy))) → IProp GF)
    (hback : ∀ r, Ψ₂ r ⊢@{IProp GF} Ψ₁ r) (hfwd : ∀ r, Ψ₁ r ⊢@{IProp GF} Ψ₂ r) :
    lfn_spec pc TermPost func
        (vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ₁) ⊢@{IProp GF}
      lfn_spec pc TermPost func
        (vecAsMutSliceLFnSpec MSpecs TermPost H_T elemSz elemAl vecSem br hZst sliceSem sbr callerPtrTy p_vec xs v Ψ₂) := by
  refine lfn_spec_mono pc TermPost func _ _ ?_ ?_
  · intro γt args; iunfold vecAsMutSliceLFnSpec
    iintro ⟨%ha, Hna, Hown, #Hinb, Hwp⟩
    isplitr; · ipureintro; exact ha
    iframe Hna Hown Hinb
    iapply (wpWith_wand (MSpecs := MSpecs γt)) $$ [] Hwp
    iintro %r Hr; iapply hback; iexact Hr
  · intro γt rv; iunfold vecAsMutSliceLFnSpec
    iintro ⟨%ptr, %cap, %len, %vs, %hp, Hna, Hsl, #Hi_sl, Hw, Hψ⟩
    iexists ptr, cap, len, vs; isplitr; · ipureintro; exact hp
    dsimp only; iframe Hna Hsl Hi_sl Hw; iapply hfwd; iexact Hψ

/-- `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::clear(&mut self)` under `[HiPureDrop H_T]`
    over `vecHiTyRelWithSem` (0-step element drop, setting `len := 0` and preserving `ptr`, `cap`,
    and `liveSlicePtsUninit`). -/
noncomputable def vecClearPureDropLFnSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)
  Post γt rv :=
    iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
      (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩)

/-- Canonical `X86_64` specialization of `vecClearPureDropLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecClearPureDropHiRelSpec (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal) : LFnSpec GF :=
  vecClearPureDropLFnSpec H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    (.Ref .Mutable vecCanonPointee) p_vec xs v

/-- General `NaPool γt (↑unsyncN)`-absorbing `LFnSpec` for `Vec::<T>::clear(&mut self)`
    over `vecHiTyRelWithSem`, coupled to `wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ`,
    supporting arbitrary impure `Drop` loops (`Vec<Box<U>>`, `Vec<Vec<U>>`, etc.). -/
noncomputable def vecClearLFnSpec (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp X86_64 GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (callerPtrTy : PtrType) (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ : Unit × List H_T.HiTy → IProp GF) : LFnSpec GF where
  Pre γt args :=
    iprop(⌜args = [(.Ptr p_vec.ptr, .Ptr callerPtrTy)] ∧
        p_vec.ptr.metadata = none ∧ p_vec.aligned = true ∧
        p_vec.ptr.thin_pointer.addr ≠ 0⌝ ∗
      NaPool γt (↑unsyncN) ∗
      (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec xs v ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗
      wpWith (MSpecs γt) ⊤ TermPost (vec_clear_itree H_T.dropItree xs) Ψ)
  Post γt rv :=
    iprop(⌜rv = .Tuple []⌝ ∗ NaPool γt (↑unsyncN) ∗
      (∃ v' : LLBCVal, (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst).ownHiPlace γt p_vec [] v') ∗
      live_place_inbounds X86_64 p_vec ⟨24⟩ ∗ Ψ ((), []))

/-- Canonical `X86_64` specialization of `vecClearLFnSpec` over `vecHiTyRel`. -/
noncomputable abbrev vecClearHiRelSpec (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (p_vec : MrPlace) (xs : List H_T.HiTy) (v : LLBCVal)
    (Ψ : Unit × List H_T.HiTy → IProp GF) : LFnSpec GF :=
  vecClearLFnSpec MSpecs TermPost H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst
    (.Ref .Mutable vecCanonPointee) p_vec xs v Ψ

end VecCoreLFnSpecs

end CoreVecSpecsAndWPs

end Aeneas.Stdlib
