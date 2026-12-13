/-
  Layer-2 `Vec<T, Global> ↔ List H_T.HiTy` Resourceful Refinement & Recursive `Node` Proof-of-Concept
  (`Aeneas.Stdlib.VecHiRel`).

  Implements `M41` over untouched Layer-3 `SemCtx.empty` + `ValOwnDst` (`§3.2` item 4, `§3.4`
  lines 308–423, `§3.6` line 446, `R4-P1-2`):
  - **Section 1**: `vecIsizeMax`, `IsValidVecAlign`, `liveSlicePtsUninit` (`Timeless` + `Fractional` +
      interval splitting), and flexible `extractVecFields? : LLBCVal → Option (MrPtr × Int × Int)`
      supporting Charon `0.1.340` nested `(RawVec<T, Global>, usize)` tuples as well as flat
      3-tuples `[.rawPtr ptr, .int cap, .int len]`, with deep-freeze / `ShareRel` uniqueness.
  - **Section 2**: `elemPlace`, `vecOwnRel` (separating ZST `elemSz.bytesNat == 0` where `cap = 0`
      while `len = xs.length` grows, from non-ZST `elemSz.bytesNat != 0` with `len ≤ cap`,
      `cap == 0 → xs = []`, and `cap > 0` owning `alloc_info` + trailing `liveSlicePtsUninit` +
      element `H_T.ownHiPlace`), `ShrWit`-indexed `vecShrRel` (`ws : List (LLBCVal × H_T.ShrWit)`),
      and zero-ghost-map `Fractional` proof.
  - **Section 3**: `VecSemBridge`, canonical `vecSemTyInterp_x86_64`, `VecZstShareSpec`,
      element-wise `vecDropItree`, and `vecHiTyRelWithSem` / `vecHiTyRel` built on
      `mkNoSafePtrHiTyRel` (0-step `hi_load_val`, `hi_store_val`, `hi_check_deref`, `hi_share`,
      `hi_unshare`).
  - **Section 4**: `[HiPureDrop]`, `[HiSend]`, `[HiSync]` (closing both ZST via
      `H_T.shrRel_split_timeless` and non-ZST via `HiSync.shrHiPlace_split_timeless` + `Timeless`
      fractional `liveSlicePtsUninit`), and `[HiAgree]` instances.
  - **Section 5**: Non-ZST `as_slice` / `as_mut_slice` borrow-splitting bridges connecting
      `vecOwnRel` / `vecShrRel` (`cap > 0` or empty dangling-aligned `xs = []`) to `sliceHiTyRel`'s
      `ownHiPlace` / `shrHiPlace` + magic wand restoration, plus direct element-index accessors.
  - **Section 6**: Recursive `struct Node { val: i32, children: Vec<Node> }` proof-of-concept
      via plain structural recursion on `Node` and `NodeShrWit` (`nodeOwnRel`, `nodeShrRel`,
      `nodeHiTyRelWithSem`, `nodeHiTyRel_x86_64`, and `[HiPureDrop]` / `[HiSend]` / `[HiSync]`
      instances).
-/
import Proofs.Aeneas.HiRel.BoxAndSliceHiRel
import Proofs.Aeneas.HiRel.DeinitRawAlgebra
import Proofs.Aeneas.ITree.WeakestPreLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.Poly
open _root_.Aeneas.HiRel _root_.Aeneas.ITree

local notation "ByteVal" => _root_.LLBC.ByteVal

/-! ## Section 1: Uninit Byte-Slice Algebra & Structural `extractVecFields?` -/

section SharedHelpersAndUninit

/-- Canonical `isize::MAX` on 64-bit targets (`2^63 - 1`). -/
def vecIsizeMax : Int := 9223372036854775807

/-- Valid alignment power-of-two predicate for `core::ptr::Alignment` (`2^k` for `k < 64`). -/
def IsValidVecAlign (d : Int) : Prop :=
  ∃ k : Nat, k < 64 ∧ d = Int.ofNat (2 ^ k)

theorem isValidVecAlign_of_align (al : Align) (hk : al.log2 < 64) : IsValidVecAlign al.bytes :=
  ⟨al.log2, hk, rfl⟩

theorem isValidVecAlign_pow2 (k : Nat) (hk : k < 64) : IsValidVecAlign (Int.ofNat (2 ^ k)) :=
  ⟨k, hk, rfl⟩

private theorem copset_union_sub_left {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx))

private theorem copset_union_sub_right {A B C : CoPset} (h : A ∪ B ⊆ C) : B ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))

private theorem copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  rcases (LawfulSet.mem_union).mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

private theorem false_entails {GF : BundledGFunctors} {P : IProp GF} :
    iprop(⌜False⌝) ⊢@{IProp GF} P := by
  iintro %hf; cases hf

private theorem fractional_false {GF : BundledGFunctors} :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

private theorem prop_keep {GF : BundledGFunctors} {P : IProp GF} {φ : Prop}
    (h : P ⊢@{IProp GF} ⌜φ⌝) : P ⊢@{IProp GF} ⌜φ⌝ ∗ P :=
  (BI.and_intro h .rfl).trans <| BI.imp_elim <| BI.pure_elim' fun hφ =>
    BI.imp_intro <| BI.and_elim_r.trans (by
      iintro HP
      isplitr
      · ipureintro; exact hφ
      · iexact HP)

private theorem split_timeless_false {GF : BundledGFunctors}
    (P : LLBCThreadId → Qp → IProp GF) (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
    fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H; isplitl [H]
    · iapply (hP γt q); iexact H
    · itrivial
  · iintro ⟨%hf, _⟩; cases hf

section LiveSlicePtsUninit

variable {T : Type} {GF : BundledGFunctors} [BasicMemGS T GF]

/-- Live uninitialized byte-slice ownership of length `len` at `(id, off)` with fractional
    permissions `dq` (carrying `live_slice_pts` without typing constraints). -/
def liveSlicePtsUninit (T : Type) {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (off : Offset) (dq : DFrac) (len : Nat) : IProp GF :=
  iprop(∃ bs : List ByteVal, ⌜bs.length = len⌝ ∗ live_slice_pts (T := T) id off dq bs)

instance instTimelessLiveSlicePtsUninit (id : AllocId) (off : Offset) (dq : DFrac) (len : Nat) :
    Timeless (PROP := IProp GF) (liveSlicePtsUninit T id off dq len) := by
  unfold liveSlicePtsUninit; infer_instance

instance instPersistentLiveSlicePtsUninit (id : AllocId) (off : Offset) (len : Nat) :
    Persistent (PROP := IProp GF) (liveSlicePtsUninit T id off .discard len) := by
  unfold liveSlicePtsUninit; infer_instance

theorem liveSlicePtsUninit_zero (id : AllocId) (off : Offset) (dq : DFrac) :
    liveSlicePtsUninit T (GF := GF) id off dq 0 ⊣⊢@{IProp GF} emp := by
  unfold liveSlicePtsUninit; isplit
  · iintro _; itrivial
  · iintro _; iexists []; isplitr; · { ipureintro; rfl }; iapply (live_slice_pts_nil id off dq).mpr; itrivial

theorem liveSlicePtsUninit_split_dfrac (id : AllocId) (off : Offset) (dq1 dq2 : DFrac)
    (len : Nat) :
    liveSlicePtsUninit T (GF := GF) id off (dq1 • dq2) len ⊣⊢@{IProp GF}
      liveSlicePtsUninit T id off dq1 len ∗ liveSlicePtsUninit T id off dq2 len := by
  unfold liveSlicePtsUninit; isplit
  · iintro ⟨%bs, %hlen, Hsl⟩
    icases (live_slice_pts_split_dfrac id off dq1 dq2 bs).mp $$ Hsl with ⟨H1, H2⟩
    isplitl [H1]
    · iexists bs; isplitr; · { ipureintro; exact hlen }; iexact H1
    · iexists bs; isplitr; · { ipureintro; exact hlen }; iexact H2
  · iintro ⟨⟨%bs1, %hl1, H1⟩, ⟨%bs2, %hl2, H2⟩⟩
    icases live_slice_pts_combine id off dq1 dq2 bs1 bs2 (hl1.trans hl2.symm) $$ H1 H2 with ⟨Hc, _⟩
    iexists bs1; isplitr; · { ipureintro; exact hl1 }; iexact Hc

theorem liveSlicePtsUninit_split_qp (id : AllocId) (off : Offset) (q1 q2 : Qp) (len : Nat) :
    liveSlicePtsUninit T (GF := GF) id off (.own (q1 + q2)) len ⊣⊢@{IProp GF}
      liveSlicePtsUninit T id off (.own q1) len ∗
      liveSlicePtsUninit T id off (.own q2) len :=
  liveSlicePtsUninit_split_dfrac id off (.own q1) (.own q2) len

instance instFractionalLiveSlicePtsUninit (id : AllocId) (off : Offset) (len : Nat) :
    Fractional (PROP := IProp GF) (fun q => liveSlicePtsUninit T id off (.own q) len) where
  fractional q1 q2 := liveSlicePtsUninit_split_qp id off q1 q2 len

instance instAsFractionalLiveSlicePtsUninit {ioΦ ioq} (id : AllocId) (off : Offset)
    (q : Qp) (len : Nat) :
    AsFractional (PROP := IProp GF) (liveSlicePtsUninit T id off (.own q) len) ioΦ
      (fun r => liveSlicePtsUninit T id off (.own r) len) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalLiveSlicePtsUninit id off len

theorem liveSlicePtsUninit_split_at (id : AllocId) (off : Offset) (dq : DFrac) (n1 n2 : Nat) :
    liveSlicePtsUninit T (GF := GF) id off dq (n1 + n2) ⊣⊢@{IProp GF}
      liveSlicePtsUninit T id off dq n1 ∗
      liveSlicePtsUninit T id ⟨off.bytesNat + n1⟩ dq n2 := by
  unfold liveSlicePtsUninit; isplit
  · iintro ⟨%bs, %hlen, Hsl⟩
    have hsplit : bs = bs.take n1 ++ bs.drop n1 := (List.take_append_drop n1 bs).symm
    have hlen1 : (bs.take n1).length = n1 := List.length_take_of_le (by omega)
    have hlen2 : (bs.drop n1).length = n2 := by simp [List.length_drop, hlen]
    have hconv : live_slice_pts (T := T) id off dq bs ⊢@{IProp GF}
        live_slice_pts (T := T) id off dq (bs.take n1 ++ bs.drop n1) := by
      rw [← hsplit]
    icases hconv $$ Hsl with Hsl'
    icases (live_slice_pts_append id off dq (bs.take n1) (bs.drop n1)).mp $$ Hsl' with ⟨H1, H2⟩
    isplitl [H1]
    · iexists (bs.take n1); isplitr; · { ipureintro; exact hlen1 }; iexact H1
    · iexists (bs.drop n1); isplitr; · { ipureintro; exact hlen2 }; rw [hlen1]; iexact H2
  · iintro ⟨⟨%bs1, %hl1, H1⟩, ⟨%bs2, %hl2, H2⟩⟩
    iexists (bs1 ++ bs2)
    isplitr; · ipureintro; simp [hl1, hl2]
    iapply (live_slice_pts_append id off dq bs1 bs2).mpr
    isplitl [H1]
    · iexact H1
    · rw [hl1]; iexact H2

end LiveSlicePtsUninit

section ExtractVecFields

private abbrev LLBCValWf (v : LLBCVal) : Prop :=
  v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
    v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true

private theorem tuple_wf_of_fields {fs : List LLBCVal} (h : ∀ f ∈ fs, LLBCValWf f) :
    LLBCValWf (.tuple fs) := by
  simp only [LLBCValWf, LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple,
    LLBCVal.isDeepFreezeVal_tuple, List.all_eq_true]
  refine ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2.1, fun f hf => (h f hf).2.2.1, ?_, ?_,
    fun f hf => (h f hf).2.2.2.2.2⟩
  · unfold LLBCVal.hasNoOuterAdt; rw [List.all_eq_true]; rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.1
  · unfold LLBCVal.hasNoOuterUnsafeCell; rw [List.all_eq_true]
    rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.2.1

private theorem unitTuple_wf : LLBCValWf (.tuple []) :=
  tuple_wf_of_fields (fun _ hmem => nomatch hmem)

private theorem int_wf (n : Int) : LLBCValWf (.int n) := by
  simp [LLBCValWf, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]

/-- Extract a raw pointer from `.rawPtr ptr`, 1-field `.tuple [p]`, or `Unique<T>`-style
    `.tuple [p, .tuple []]`. -/
def extractVecPtr? : LLBCVal → Option MrPtr
  | .rawPtr ptr => some ptr
  | .tuple [p] => extractVecPtr? p
  | .tuple [p, .tuple []] => extractVecPtr? p
  | _ => none

/-- Extract an integer scalar from `.int n` or 1-field newtype `.tuple [.int n]`. -/
def extractVecInt? : LLBCVal → Option Int
  | .int n => some n
  | .tuple [x] => extractVecInt? x
  | _ => none

/-- Extract `(ptr, cap)` from Charon `0.1.340` `RawVec<T, Global>` / `RawVecInner<Global>`
    Layer-3 `.tuple` representations. -/
def extractRawVecFields? : LLBCVal → Option (MrPtr × Int)
  | .tuple [ptrVal, capVal, .tuple []] =>
    match extractVecPtr? ptrVal, extractVecInt? capVal with
    | some ptr, some cap => some (ptr, cap)
    | _, _ => none
  | .tuple [inner, .tuple []] => extractRawVecFields? inner
  | .tuple [ptrVal, capVal] =>
    match extractVecPtr? ptrVal, extractVecInt? capVal with
    | some ptr, some cap => some (ptr, cap)
    | _, _ => none
  | _ => none

/-- Extract `(ptr, cap, len)` from either Charon `0.1.340` `alloc::vec::Vec<T, Global>`'s
    nested `(RawVec<T, Global>, usize)` `.tuple` or a flat 3-tuple `[.rawPtr ptr, .int cap, .int len]`. -/
def extractVecFields? : LLBCVal → Option (MrPtr × Int × Int)
  | .tuple [ptrVal, capVal, lenVal] =>
    match extractVecPtr? ptrVal, extractVecInt? capVal, extractVecInt? lenVal with
    | some ptr, some cap, some len => some (ptr, cap, len)
    | _, _, _ => none
  | .tuple [rawVecVal, lenVal] =>
    match extractRawVecFields? rawVecVal, extractVecInt? lenVal with
    | some (ptr, cap), some len => some (ptr, cap, len)
    | _, _ => none
  | _ => none

@[simp] theorem extractVecFields?_flat (ptr : MrPtr) (cap len : Int) :
    extractVecFields? (.tuple [.rawPtr ptr, .int cap, .int len]) = some (ptr, cap, len) := rfl

@[simp] theorem extractVecFields?_charon (ptr : MrPtr) (cap len : Int) :
    extractVecFields?
      (.tuple [.tuple [.tuple [.tuple [.rawPtr ptr, .tuple []], .int cap, .tuple []], .tuple []],
        .int len]) = some (ptr, cap, len) := rfl

@[simp] theorem extractVecFields?_charonCap (ptr : MrPtr) (cap len : Int) :
    extractVecFields?
      (.tuple [.tuple [.tuple [.tuple [.rawPtr ptr, .tuple []], .tuple [.int cap], .tuple []],
        .tuple []], .int len]) = some (ptr, cap, len) := rfl

private theorem extractVecPtr?_wf (v : LLBCVal) : ∀ {ptr : MrPtr},
    extractVecPtr? v = some ptr → LLBCValWf v := by
  induction v using LLBCVal.ind with
  | rawPtr _ =>
    intro _ h; cases h; simp [LLBCValWf, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]
  | tuple fs ih =>
    intro ptr h
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil =>
        have hf0 := ih f0 (by simp) h
        exact tuple_wf_of_fields fun f hf => by simp at hf; subst hf; exact hf0
      | cons f1 fs2 =>
        cases fs2 with
        | nil =>
          cases f1 with
          | tuple fs1' =>
            cases fs1' with
            | nil =>
              have hf0 := ih f0 (by simp) h
              exact tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl; exact hf0; exact unitTuple_wf
            | cons _ _ => simp [extractVecPtr?] at h
          | _ => simp [extractVecPtr?] at h
        | cons _ _ => simp [extractVecPtr?] at h
  | _ => intro _ h; cases h

private theorem extractVecInt?_wf (v : LLBCVal) : ∀ {n : Int},
    extractVecInt? v = some n → LLBCValWf v := by
  induction v using LLBCVal.ind with
  | int n => intro _ h; cases h; exact int_wf n
  | tuple fs ih =>
    intro n h
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil =>
        have hf0 := ih f0 (by simp) h
        exact tuple_wf_of_fields fun f hf => by simp at hf; subst hf; exact hf0
      | cons _ _ => cases h
  | _ => intro _ h; cases h

private theorem extractRawVecPair_wf (f0 f1 : LLBCVal) {res : MrPtr × Int}
    (h : (match extractVecPtr? f0, extractVecInt? f1 with
      | some ptr, some cap => some (ptr, cap)
      | _, _ => none) = some res) : LLBCValWf (.tuple [f0, f1]) := by
  cases hp : extractVecPtr? f0 with
  | none => rw [hp] at h; cases h
  | some _ =>
    cases hc : extractVecInt? f1 with
    | none => rw [hp, hc] at h; cases h
    | some _ =>
      have h1 := extractVecPtr?_wf f0 hp
      have h2 := extractVecInt?_wf f1 hc
      exact tuple_wf_of_fields fun f hf => by simp at hf; rcases hf with rfl | rfl; exact h1; exact h2

private theorem extractRawVecFields?_wf (v : LLBCVal) : ∀ {res : MrPtr × Int},
    extractRawVecFields? v = some res → LLBCValWf v := by
  induction v using LLBCVal.ind with
  | tuple fs ih =>
    intro res h
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil => cases h
      | cons f1 fs2 =>
        cases fs2 with
        | nil =>
          cases f1 with
          | tuple fs1' =>
            cases fs1' with
            | nil =>
              have hf0 := ih f0 (by simp) h
              exact tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl; exact hf0; exact unitTuple_wf
            | cons _ _ => exact extractRawVecPair_wf f0 _ h
          | _ => exact extractRawVecPair_wf f0 _ h
        | cons f2 fs3 =>
          cases fs3 with
          | nil =>
            cases f2 with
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
                    have h1 := extractVecPtr?_wf f0 hp
                    have h2 := extractVecInt?_wf f1 hc
                    exact tuple_wf_of_fields fun f hf => by
                      simp at hf; rcases hf with rfl | rfl | rfl; exact h1; exact h2; exact unitTuple_wf
              | cons _ _ => simp [extractRawVecFields?] at h
            | _ => simp [extractRawVecFields?] at h
          | cons _ _ => simp [extractRawVecFields?] at h
  | _ => intro _ h; cases h

theorem extractVecFields?_wf {v : LLBCVal} {res : MrPtr × Int × Int}
    (h : extractVecFields? v = some res) : LLBCValWf v := by
  cases v with
  | tuple fs =>
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil => cases h
      | cons f1 fs2 =>
        cases fs2 with
        | nil =>
          dsimp only [extractVecFields?] at h
          cases hr : extractRawVecFields? f0 with
          | none => rw [hr] at h; cases h
          | some _ =>
            cases hl : extractVecInt? f1 with
            | none => rw [hr, hl] at h; cases h
            | some _ =>
              have h1 := extractRawVecFields?_wf f0 hr
              have h2 := extractVecInt?_wf f1 hl
              exact tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl; exact h1; exact h2
        | cons f2 fs3 =>
          cases fs3 with
          | nil =>
            dsimp only [extractVecFields?] at h
            cases hp : extractVecPtr? f0 with
            | none => rw [hp] at h; cases h
            | some _ =>
              cases hc : extractVecInt? f1 with
              | none => rw [hp, hc] at h; cases h
              | some _ =>
                cases hl : extractVecInt? f2 with
                | none => rw [hp, hc, hl] at h; cases h
                | some _ =>
                  have h1 := extractVecPtr?_wf f0 hp
                  have h2 := extractVecInt?_wf f1 hc
                  have h3 := extractVecInt?_wf f2 hl
                  exact tuple_wf_of_fields fun f hf => by
                    simp at hf; rcases hf with rfl | rfl | rfl
                    · exact h1
                    · exact h2
                    · exact h3
          | cons _ _ => cases h
  | _ => cases h

theorem extractVecFields?_shareRel_left {v u : LLBCVal} {res : MrPtr × Int × Int}
    (hex : extractVecFields? v = some res) (hsh : ShareRel v u) : u = v :=
  ShareRel.eq_of_isDeepFreezeVal_left hsh (extractVecFields?_wf hex).2.2.2.2.2

theorem extractVecFields?_shareRel_right {v' u : LLBCVal} {res : MrPtr × Int × Int}
    (hex : extractVecFields? u = some res) (hsh : ShareRel v' u) : v' = u :=
  ShareRel.eq_of_isDeepFreezeVal_right hsh (extractVecFields?_wf hex).2.2.2.2.2

end ExtractVecFields

end SharedHelpersAndUninit

/-! ## Section 2: `elemPlace`, `vecOwnRel`, `vecShrRel`, & Fractionality -/

section VecOwnAndShrRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Element place at index `i` within a `Vec<T>` buffer rooted at `ptr`. -/
def elemPlace (ptr : MrPtr) (elemSz : Size) (i : Nat) : MrPlace :=
  { ptr := ({ addr := ptr.thin_pointer.addr + Int.ofNat i * elemSz.bytes
              provenance := ptr.thin_pointer.provenance } : MrThinPtr).widen none
    aligned := true }

@[simp] theorem elemPlace_addr (ptr : MrPtr) (elemSz : Size) (i : Nat) :
    (elemPlace ptr elemSz i).ptr.thin_pointer.addr =
      ptr.thin_pointer.addr + Int.ofNat i * elemSz.bytes := by
  simp [elemPlace, ThinPointer.widen]

@[simp] theorem elemPlace_provenance (ptr : MrPtr) (elemSz : Size) (i : Nat) :
    (elemPlace ptr elemSz i).ptr.thin_pointer.provenance = ptr.thin_pointer.provenance := by
  simp [elemPlace, ThinPointer.widen]

@[simp] theorem elemPlace_metadata (ptr : MrPtr) (elemSz : Size) (i : Nat) :
    (elemPlace ptr elemSz i).ptr.metadata = none := by
  simp [elemPlace, ThinPointer.widen]

@[simp] theorem elemPlace_aligned (ptr : MrPtr) (elemSz : Size) (i : Nat) :
    (elemPlace ptr elemSz i).aligned = true := rfl

theorem elemPlace_eq_sliceElemPlace (ptr : MrPtr)
    (meta? : Option (PointerMeta (BasicProvenance Unit))) (elemSz : Size) (i : Nat) :
    elemPlace ptr elemSz i =
      sliceElemPlace { ptr := ptr.thin_pointer.widen meta?, aligned := true } elemSz i := by
  simp only [elemPlace, sliceElemPlace, placeOffset, ThinPointer.widen, Size.bytes,
    Int.ofNat_eq_natCast]
  congr 3

theorem elemPlace_eq_placeOffset (ptr : MrPtr) (elemSz : Size) (i : Nat) :
    elemPlace ptr elemSz i =
      placeOffset { ptr := ptr.thin_pointer.widen none, aligned := true } ⟨i * elemSz.raw⟩ :=
  elemPlace_eq_sliceElemPlace ptr none elemSz i

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_elemPlace_shift_zero {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz i) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (0 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; simp

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_elemPlace_shift_succ {α : Type _} (f : MrPlace → α → IProp GF)
    (ptr : MrPtr) (elemSz : Size) (k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + (i + 1))) x) =
      ([∗list] i ↦ x ∈ xs, f (elemPlace ptr elemSz (k + 1 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

/-- Pure pointer/capacity/length side conditions shared by `vecOwnRel` and `vecShrRel`. -/
def VecHeaderPure (T : Type) [Target T] (elemAl : Align) (ptr : MrPtr) (cap len : Int)
    (xsLen : Nat) : Prop :=
  len = Int.ofNat xsLen ∧ 0 ≤ cap ∧
  (IntType.usizeTy T).canRepresent len = true ∧
  (IntType.usizeTy T).canRepresent cap = true ∧
  0 < ptr.thin_pointer.addr ∧ ptr.metadata = none ∧
  IsValidVecAlign elemAl.bytes ∧
  elemAl.isAligned ptr.thin_pointer.addr = true

/-- Pure heap-allocation side conditions for non-ZST `Vec<T>` with `cap > 0`. -/
def VecAllocPure (T : Type) [Target T] (elemSz : Size) (elemAl : Align)
    (ptr : MrPtr) (cap : Int) (id : AllocId) (allocSz : Size) : Prop :=
  ptr.thin_pointer.provenance = some (id, ()) ∧
  allocSz.bytesNat = cap.toNat * elemSz.bytesNat ∧
  allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) ∧
  SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true

/-- Layer-2 owned refinement `vecOwnRel`: separates ZST elements (`elemSz.bytesNat == 0`, where
    `cap = 0` while `len = xs.length` grows) from non-ZST elements (`elemSz.bytesNat != 0`,
    owning `alloc_info`, trailing `liveSlicePtsUninit`, and `H_T.ownHiPlace` for each element). -/
def vecOwnRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) : IProp GF :=
  match extractVecFields? v with
  | some (ptr, cap, len) =>
    iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length⌝ ∗
      if elemSz.bytesNat == 0 then
        iprop(⌜cap = 0⌝ ∗
          [∗list] x_i ∈ xs, iprop(∃ v_i mv_i,
            H_T.semInterp.concretizes v_i mv_i ∗
            H_T.semInterp.ownNoAddr γt v_i ∗
            H_T.ownRel γt x_i v_i))
      else
        iprop(⌜len ≤ cap⌝ ∗
          if cap == 0 then
            iprop(⌜xs = []⌝)
          else
            iprop(∃ (id : AllocId) (allocSz : Size),
              ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
              alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              liveSlicePtsUninit (T := T) id
                ⟨xs.length * elemSz.bytesNat⟩ (.own 1)
                ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
              [∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
                H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i))))
  | none => iprop(⌜False⌝)

/-- Layer-2 `ShrWit`-indexed shared refinement `vecShrRel` (`ws : List (LLBCVal × H_T.ShrWit)`),
    containing zero existentials over ghost names, fractions, or shared element values. -/
def vecShrRel (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : IProp GF :=
  match extractVecFields? u with
  | some (ptr, cap, len) =>
    iprop(⌜VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length⌝ ∗
      if elemSz.bytesNat == 0 then
        iprop(⌜cap = 0⌝ ∗
          [∗list] pair ∈ xs.zip ws,
            iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
              H_T.shrRel γt q pair.1 pair.2.2 pair.2.1))
      else
        iprop(⌜len ≤ cap⌝ ∗
          if cap == 0 then
            iprop(⌜xs = [] ∧ ws = []⌝)
          else
            iprop(∃ (id : AllocId) (allocSz : Size),
              ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
              alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
              liveSlicePtsUninit (T := T) id
                ⟨xs.length * elemSz.bytesNat⟩ (.own q)
                ((cap.toNat - xs.length) * elemSz.bytesNat) ∗
              [∗list] i ↦ pair ∈ xs.zip ws,
                H_T.shrHiPlace γt q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1)))
  | none => iprop(⌜False⌝)

private theorem vecZstShrList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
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
    have hf_tl := vecZstShrList_fractional H_T γt rest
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
      · isplitr; · iexact Hc
        iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2

private theorem vecNonZstShrList_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] i ↦ pair ∈ pairs,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1)
  | _, [] => by
    constructor; intro _ _; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, (x, (u_i, w_i)) :: rest => by
    have hf_hd := H_T.shrHiPlace_fractional γt (elemPlace ptr elemSz (k + 0)) x w_i u_i
    have hf_tl := vecNonZstShrList_fractional H_T γt ptr elemSz (k + 1) rest
    have hcomm : ∀ q, ([∗list] i ↦ pair ∈ rest,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + (i + 1))) pair.1 pair.2.2 pair.2.1 : IProp GF) =
        ([∗list] i ↦ pair ∈ rest,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + 1 + i)) pair.1 pair.2.2 pair.2.1) :=
      fun q => bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz k rest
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

private theorem vecNonZstShrList_zero_fractional (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (ptr : MrPtr) (elemSz : Size) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    Fractional (PROP := IProp GF) (fun q =>
      [∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) := by
  have hfun : (fun q => ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1 : IProp GF)) =
      (fun q => [∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (0 + i)) pair.1 pair.2.2 pair.2.1) :=
    funext fun q => bigSepL_elemPlace_shift_zero
      (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz pairs
  rw [hfun]
  exact vecNonZstShrList_fractional H_T γt ptr elemSz 0 pairs

theorem vecShrRel_fractional (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
    (u : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => vecShrRel H_T elemSz elemAl γt q xs ws u) := by
  unfold vecShrRel
  cases hex : extractVecFields? u with
  | none => exact fractional_false
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      have hf := vecZstShrList_fractional H_T γt (xs.zip ws)
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%hp, %hc, Hlist⟩
        icases (hf.fractional q₁ q₂).mp $$ Hlist with ⟨H1, H2⟩
        isplitl [H1]
        · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }; iexact H1
        · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }; iexact H2
      · iintro ⟨⟨%hp1, %hc1, H1⟩, ⟨_, _, H2⟩⟩
        isplitr; · { ipureintro; exact hp1 }; isplitr; · { ipureintro; exact hc1 }
        iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : cap == 0
      · simp only [hcap, ↓reduceIte]
        constructor; intro _ _; isplit
        · iintro ⟨%hp, %hle, %hem⟩
          isplitl [] <;> (isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }; ipureintro; exact hem)
        · iintro ⟨⟨%hp1, %hle1, %hem1⟩, _⟩
          isplitr; · { ipureintro; exact hp1 }; isplitr; · { ipureintro; exact hle1 }; ipureintro; exact hem1
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        have hf := vecNonZstShrList_zero_fractional H_T γt ptr elemSz (xs.zip ws)
        constructor; intro q₁ q₂; isplit
        · iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          icases (liveSlicePtsUninit_split_qp id ⟨xs.length * elemSz.bytesNat⟩ q₁ q₂ _).mp $$ Hun with ⟨Hu1, Hu2⟩
          icases (hf.fractional q₁ q₂).mp $$ Hlist with ⟨H1, H2⟩
          isplitl [Hu1 H1]
          · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hu1 H1
          · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hu2 H2
        · iintro ⟨⟨%hp1, %hle1, %id1, %allocSz1, %hal1, #Hi1, Hu1, H1⟩,
              ⟨_, _, %id2, %allocSz2, %hal2, _, Hu2, H2⟩⟩
          have hid : id1 = id2 := by have a := hal1.1; have b := hal2.1; rw [a] at b; cases b; rfl
          subst hid
          have hasz : allocSz1 = allocSz2 := by
            cases allocSz1 with | mk r1 => cases allocSz2 with | mk r2 =>
            have a : r1 = cap.toNat * elemSz.bytesNat := hal1.2.1
            have b : r2 = cap.toNat * elemSz.bytesNat := hal2.2.1
            subst a b; rfl
          subst hasz
          isplitr; · { ipureintro; exact hp1 }; isplitr; · { ipureintro; exact hle1 }
          iexists id1, allocSz1; isplitr; · { ipureintro; exact hal1 }; isplitr; · iexact Hi1
          isplitl [Hu1 Hu2]
          · iapply (liveSlicePtsUninit_split_qp id1 ⟨xs.length * elemSz.bytesNat⟩ q₁ q₂ _).mpr
            iframe Hu1 Hu2
          · iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2

end VecOwnAndShrRel

/-! ## Section 3: `VecSemBridge`, `vecSemTyInterp_x86_64`, & `vecHiTyRel` Combinator -/

section VecBridgeSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T}

/-- Bridge interface packaging any Layer-3 `vecSem : SemTyInterp T GF pc` (canonical
    `vecSemTyInterp_x86_64` or Charon `alloc::vec::Vec<T, Global>` via `evalPolyTySem`). -/
structure VecSemBridge (pc : ProgCtx T) (vecSem : SemTyInterp T GF pc) : Prop where
  zeroShareSteps : ∀ v, vecSem.shareSteps v = 0 ∧ vecSem.unshareSteps v = 0
  noSafePtrs : vecSem.resolvedTy.ty.hasNoSafePtrs = true
  semSend : IsSemSend vecSem
  semSync : IsSemSync vecSem
  shrPlace_split_timeless : ∀ p u,
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, vecSem.shrPlace γt q p u ⊣⊢@{IProp GF} Spine ∗ Core q)

/-- Build a `VecSemBridge` from `Timeless` `vecSem.shrPlace`, `IsSemSend`, and `IsSemSync`
    (e.g. for `evalPolyTySem` over Charon's `alloc::vec::Vec<T, Global>`). -/
theorem vecSemBridge_of_timeless (pc : ProgCtx T) (vecSem : SemTyInterp T GF pc)
    (hz : ∀ v, vecSem.shareSteps v = 0 ∧ vecSem.unshareSteps v = 0)
    (hnsp : vecSem.resolvedTy.ty.hasNoSafePtrs = true)
    (hsend : IsSemSend vecSem) (hsync : IsSemSync vecSem)
    (htim : ∀ γt q p u, Timeless (PROP := IProp GF) (vecSem.shrPlace γt q p u)) :
    VecSemBridge pc vecSem where
  zeroShareSteps := hz
  noSafePtrs := hnsp
  semSend := hsend
  semSync := hsync
  shrPlace_split_timeless p u := by
    let γt₀ : LLBCThreadId := ⟨default⟩
    refine ⟨iprop(emp), fun q => vecSem.shrPlace γt₀ q p u,
      inferInstance, vecSem.shrPlace_fractional γt₀ p u, fun q => htim γt₀ q p u, fun γt q => ?_⟩
    exact ⟨(hsync γt γt₀ q p u).trans BI.emp_sep.symm.1, BI.emp_sep.1.trans (hsync γt₀ γt q p u)⟩

/-- Canonical `Ty` for `Vec<T, Global>` (`[ptr : *const u8, cap : usize, len : usize]`). -/
def vecCanonTy (T : Type) [Target T] : Ty :=
  .Tuple
    [ (Size.ZERO, .Ptr (.Raw .None)),
      (Target.ptrSize T, .Int (IntType.usizeTy T)),
      ((Target.ptrSize T).mulNat 2, .Int (IntType.usizeTy T)) ]
    { «end» := (Target.ptrSize T).mulNat 3, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `ResolvedTy` for `Vec<T, Global>` on `T`. -/
def vecResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := vecCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 3) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

end VecBridgeSection

section VecCanonX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem vecResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (vecResolvedTy X86_64) := by
  have hwf : (vecCanonTy X86_64).checkWf X86_64 pc.env.prog = .ok () := by
    unfold vecCanonTy Ty.checkWf; rfl
  refine ⟨by rw [vecResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold vecResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

omit [LLBCBaseGS GF] in
private theorem vecSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : ∃ ptr cap len,
      extractVecFields? v = some (ptr, cap, len) ∧
      mv = .Tuple [.Ptr ptr, .Int cap, .Int len] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (vecResolvedTy X86_64).ty := by
  rcases hp with ⟨ptr, cap, len, _, rfl, hinb, hmeta, hcap, hlen⟩
  simp only [vecResolvedTy, vecCanonTy, val_valid, tuple_fields_valid, SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]
    rw [hmeta]; ipureintro; exact ⟨hinb, trivial, trivial⟩
  isplitr; · ipureintro; exact hcap
  isplitr; · ipureintro; exact hlen
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem vecSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : ∃ ptr cap len,
      extractVecFields? v = some (ptr, cap, len) ∧
      mv = .Tuple [.Ptr ptr, .Int cap, .Int len] ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ShareRel v v := by
  rcases hp with ⟨ptr, cap, len, hex, rfl, _⟩
  have hwf := extractVecFields?_wf hex
  exact ShareRel.refl_of_isDeepFreezeVal hwf.2.1 hwf.2.2.1 hwf.2.2.2.2.2

/-- Canonical Layer-3 `SemTyInterp` for `Vec<T, Global>` on `X86_64`. -/
def vecSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (vecResolvedTy X86_64) (vecResolvedTy_wf_x86_64 pc) rfl _
    (vecSem_hValid_x86_64 pc) vecSem_hShare_x86_64

theorem vecSemBridge_x86_64 (pc : ProgCtx X86_64) :
    VecSemBridge pc (vecSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps := mkPrimSemTyInterp_zeroShareSteps pc _ _ _ _ (vecSem_hValid_x86_64 pc) vecSem_hShare_x86_64
  noSafePtrs := by simp [vecSemTyInterp_x86_64, mkPrimSemTyInterp, vecResolvedTy, vecCanonTy,
    Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend := mkPrimSemTyInterp_send pc _ _ _ _ (vecSem_hValid_x86_64 pc) vecSem_hShare_x86_64
  semSync := mkPrimSemTyInterp_sync pc _ _ _ _ (vecSem_hValid_x86_64 pc) vecSem_hShare_x86_64
  shrPlace_split_timeless := mkPrimSemTyInterp_shrPlace_split_timeless pc _ _ _ _ (vecSem_hValid_x86_64 pc) vecSem_hShare_x86_64

end VecCanonX86_64

section VecCombinatorSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Place-free ZST sharing/unsharing capability for elements with `elemSz.bytesNat = 0`.
    Automatically satisfied by all `PrimHiSpec` ZSTs (`unitHiTyRel`, `fnDefHiTyRel`) and
    vacuously discharged whenever `elemSz.bytesNat ≠ 0`. -/
structure VecZstShareSpec (H_T : HiTyRel T GF Eff pc) : Prop where
  zst_share : ∀ γt a v mv E F,
    ↑syncN ⊆ E →
    H_T.semInterp.concretizes v mv ∗ H_T.semInterp.ownNoAddr γt v ∗
      H_T.ownRel γt a v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (w : H_T.ShrWit) (u : LLBCVal) (mv' : MrValue),
        H_T.semInterp.concretizes u mv' ∗ H_T.shrRel γt 1 a w u ∗ NaPool γt F
  zst_unshare : ∀ γt a w u mv E F,
    H_T.hiUnshareMask a w u ⊆ E →
    H_T.semInterp.concretizes u mv ∗ H_T.shrRel γt 1 a w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ (v' : LLBCVal) (mv' : MrValue),
        H_T.semInterp.concretizes v' mv' ∗ H_T.semInterp.ownNoAddr γt v' ∗
        H_T.ownRel γt a v' ∗ NaPool γt F

theorem unitHiTyRel_vecZstShareSpec (pc : ProgCtx T) :
    VecZstShareSpec (unitHiTyRel (GF := GF) (Eff := Eff) pc) where
  zst_share γt a v mv E F _ := by
    cases a
    iintro ⟨#Hc, _, Hown, Hpool⟩
    icases (by rw [unitHiTyRel_ownRel] :
      (unitHiTyRel pc).ownRel γt () v ⊢@{IProp GF} ⌜v = .unit⌝) $$ Hown with %hv
    subst hv
    imodintro; iexists (), .unit, mv
    rw [unitHiTyRel_shrRel]
    isplitr; · iexact Hc
    isplitr; · ipureintro; rfl
    iexact Hpool
  zst_unshare γt a w u mv E F _ := by
    cases a; cases w
    iintro ⟨_, Hshr, Hpool⟩
    have hmake : (unitHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt 1 () () u ⊢@{IProp GF}
        ∃ v', (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.concretizes v' (.Tuple []) ∗
          (unitHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.ownNoAddr γt v' ∗
          (unitHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt () v' := by
      have h_hov : (unitHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt 1 () () u ⊢@{IProp GF}
          (unitHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt () (.Tuple []) := by
        iintro _; iapply (unitHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () (.Tuple [])).mpr
        ipureintro; rfl
      dsimp only [unitHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel] at h_hov ⊢
      exact h_hov
    icases hmake $$ Hshr with ⟨%v', Hc', Hna', Hown'⟩
    imodintro; iexists v', (.Tuple [])
    iframe Hc' Hna' Hown' Hpool

theorem fnDefHiTyRel_vecZstShareSpec (pc : ProgCtx T) :
    VecZstShareSpec (fnDefHiTyRel (GF := GF) (Eff := Eff) pc) where
  zst_share γt a v mv E F _ := by
    cases a
    iintro ⟨#Hc, _, Hown, Hpool⟩
    icases (by rw [fnDefHiTyRel_ownRel] :
      (fnDefHiTyRel pc).ownRel γt () v ⊢@{IProp GF} ⌜v = .fnDef⌝) $$ Hown with %hv
    subst hv
    imodintro; iexists (), .fnDef, mv
    rw [fnDefHiTyRel_shrRel]
    isplitr; · iexact Hc
    isplitr; · ipureintro; rfl
    iexact Hpool
  zst_unshare γt a w u mv E F _ := by
    cases a; cases w
    iintro ⟨_, Hshr, Hpool⟩
    have hmake : (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt 1 () () u ⊢@{IProp GF}
        ∃ v', (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.concretizes v' (.Tuple []) ∗
          (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).semInterp.ownNoAddr γt v' ∗
          (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).ownRel γt () v' := by
      have h_hov : (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).shrRel γt 1 () () u ⊢@{IProp GF}
          (fnDefHiTyRel (GF := GF) (Eff := Eff) pc).hiOwnVal γt () (.Tuple []) := by
        iintro _; iapply (fnDefHiTyRel_hiOwnVal_iff (GF := GF) (Eff := Eff) pc γt () (.Tuple [])).mpr
        ipureintro; rfl
      dsimp only [fnDefHiTyRel, mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel] at h_hov ⊢
      exact h_hov
    icases hmake $$ Hshr with ⟨%v', Hc', Hna', Hown'⟩
    imodintro; iexists v', (.Tuple [])
    iframe Hc' Hna' Hown' Hpool

/-- Sequential element-by-element Layer-1 destructor ITree for `Vec<T>`. -/
def vecDropItree (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | [] => pure ()
  | a :: xs => do H_T.dropItree a; vecDropItree H_T xs

/-- Finite union of element unshare masks for `Vec<T>`. -/
def vecElemUnshareMask (H_T : HiTyRel T GF Eff pc) :
    List H_T.HiTy → List (LLBCVal × H_T.ShrWit) → CoPset
  | a :: xs, (u_i, w_i) :: ws => H_T.hiUnshareMask a w_i u_i ∪ vecElemUnshareMask H_T xs ws
  | _, _ => ∅

private theorem vecElemUnshareMask_sub (H_T : HiTyRel T GF Eff pc) :
    ∀ (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)), vecElemUnshareMask H_T xs ws ⊆ ↑syncN
  | a :: xs, (u_i, w_i) :: ws =>
    copset_subset_union (H_T.hiUnshareMask_sub a w_i u_i) (vecElemUnshareMask_sub H_T xs ws)
  | [], _ | _ :: _, [] => LawfulSet.empty_subset

/-- Combined unshare mask for `vecHiTyRelWithSem`. -/
def vecHiUnshareMask (H_T : HiTyRel T GF Eff pc) (vecSem : SemTyInterp T GF pc)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) : CoPset :=
  vecSem.unshareMask u ∪ vecElemUnshareMask H_T xs ws

theorem vecHiUnshareMask_sub (H_T : HiTyRel T GF Eff pc) (vecSem : SemTyInterp T GF pc)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    vecHiUnshareMask H_T vecSem xs ws u ⊆ ↑syncN :=
  copset_subset_union (vecSem.unshareMask_sub u) (vecElemUnshareMask_sub H_T xs ws)

private theorem vec_zst_share_list (H_T : HiTyRel T GF Eff pc)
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
    imod (vec_zst_share_list H_T hz γt E hsub xs F) $$ [Hrest Hpool1] with
      ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · { ipureintro; simp [hlen'] }
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hshr0]
      · isplitr [Hshr0]
        · iexists mv0'; iexact Hc0'
        · iexact Hshr0
      · iexact Hshr_rest
    · iexact Hpool2

private theorem vec_zst_unshare_list (H_T : HiTyRel T GF Eff pc)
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
    imod (hz.zst_unshare γt x w0 u0 mv0 E F (copset_union_sub_left hmask)) $$
      [Hc0 Hshr0 Hpool] with ⟨%v0', %mv0', Hc0', Hna0', Hown0', Hpool1⟩
    · iframe Hc0 Hshr0 Hpool
    imod (vec_zst_unshare_list H_T hz γt E xs ws F hlen (copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hc0' Hna0' Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq]
      isplitl [Hc0' Hna0' Hown0']; · { iexists v0', mv0'; iframe Hc0' Hna0' Hown0' }
      iexact Hown_rest
    · iexact Hpool2

private theorem vec_nonZst_share_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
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
      bigSepL_elemPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
        ptr elemSz k xs]
    iintro ⟨⟨⟨%v0, Hown0⟩, Hrest⟩, Hpool⟩
    imod (H_T.hi_share_hiPlace γt (elemPlace ptr elemSz (k + 0)) x v0 E F hsub) $$
      [Hown0 Hpool] with ⟨%w0, %u0, _, Hshr0, Hpool1⟩
    · iframe Hown0 Hpool
    imod (vec_nonZst_share_list H_T γt ptr elemSz E hsub (k + 1) xs F) $$
      [Hrest Hpool1] with ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists ((u0, w0) :: ws')
    isplitr; · { ipureintro; simp [hlen'] }
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
        bigSepL_elemPlace_shift_succ
          (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
            H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs.zip ws')]
      iframe Hshr0 Hshr_rest
    · iexact Hpool2

private theorem vec_nonZst_unshare_list (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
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
      bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs.zip ws)]
    iintro ⟨⟨Hshr0, Hrest⟩, Hpool⟩
    imod (H_T.hi_unshare_hiPlace γt (elemPlace ptr elemSz (k + 0)) x w0 u0 E F
        (copset_union_sub_left hmask)) $$
      [Hshr0 Hpool] with ⟨%v0', _, Hown0', Hpool1⟩
    · iframe Hshr0 Hpool
    imod (vec_nonZst_unshare_list H_T γt ptr elemSz E (k + 1) xs ws F hlen
        (copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro
    isplitl [Hown0' Hown_rest]
    · rw [BigSepL.bigSepL_cons.to_eq,
        bigSepL_elemPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
          ptr elemSz k xs]
      isplitl [Hown0']; · { iexists v0'; iexact Hown0' }
      iexact Hown_rest
    · iexact Hpool2

/-- Generic Layer-2 `Vec<T, Global> ↔ List H_T.HiTy` `HiTyRel` combinator built on
    `mkNoSafePtrHiTyRel` over any `VecSemBridge`. -/
def vecHiTyRelWithSem (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) : HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel
    (List H_T.HiTy)
    (List (LLBCVal × H_T.ShrWit))
    vecSem
    br.zeroShareSteps
    br.noSafePtrs
    (vecOwnRel H_T elemSz elemAl)
    (vecShrRel H_T elemSz elemAl)
    (fun _γt _xs v => by
      unfold vecOwnRel
      cases hex : extractVecFields? v with
      | none => exact false_entails
      | some _ =>
        iintro _; have hwf := extractVecFields?_wf hex
        ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩)
    (fun _γt _q _xs _ws u => by
      unfold vecShrRel
      cases hex : extractVecFields? u with
      | none => exact false_entails
      | some _ =>
        iintro _; have hwf := extractVecFields?_wf hex
        ipureintro; exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩)
    (vecShrRel_fractional H_T elemSz elemAl)
    (vecHiUnshareMask H_T vecSem)
    (vecHiUnshareMask_sub H_T vecSem)
    (fun _xs _ws u => fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx))
    (fun γt xs v u E F hsub hsh => by
      unfold vecOwnRel vecShrRel
      cases hex : extractVecFields? v with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨ptr, cap, len⟩
        have heq := extractVecFields?_shareRel_left hex hsh
        subst heq; simp only [hex]
        by_cases hz : elemSz.bytesNat = 0
        · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
          iintro ⟨⟨%hp, %hcap, Helems⟩, Hpool⟩
          imod (vec_zst_share_list H_T (hZst hz) γt E hsub xs F) $$ [Helems Hpool] with
            ⟨%ws, %hlen, Hshrs, Hpool'⟩
          · iframe Helems Hpool
          imodintro; iexists ws; isplitr [Hpool']
          · isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }; isplitr; · { ipureintro; exact hcap }; iexact Hshrs
          · iexact Hpool'
        · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cap == 0
          · simp only [hcap, ↓reduceIte]
            iintro ⟨⟨%hp, %hle, %hxs⟩, Hpool⟩; subst hxs
            imodintro; iexists []; isplitr [Hpool]
            · isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }; isplitr; · { ipureintro; exact hle }; ipureintro; exact ⟨rfl, rfl⟩
            · iexact Hpool
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Helems⟩, Hpool⟩
            have hstep := vec_nonZst_share_list H_T γt ptr elemSz E hsub 0 xs F
            rw [← bigSepL_elemPlace_shift_zero
              (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))] at hstep
            imod hstep $$ [Helems Hpool] with ⟨%ws, %hlen, Hshrs, Hpool'⟩
            · iframe Helems Hpool
            imodintro; iexists ws; isplitr [Hpool']
            · isplitr; · { ipureintro; exact ⟨hp, hlen⟩ }; isplitr; · { ipureintro; exact hle }
              iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
              isplitl [Hun]; · iexact Hun
              rw [bigSepL_elemPlace_shift_zero
                (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                  H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)]
              iexact Hshrs
            · iexact Hpool')
    (fun γt xs ws u v' E F hmask hsh => by
      unfold vecShrRel vecOwnRel
      cases hex : extractVecFields? u with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨ptr, cap, len⟩
        have heq := extractVecFields?_shareRel_right hex hsh
        subst heq; simp only [hex]
        have hmask_el : vecElemUnshareMask H_T xs ws ⊆ E :=
          CoPset.subseteq_trans (fun _ hx => (LawfulSet.mem_union).mpr (Or.inr hx)) hmask
        by_cases hz : elemSz.bytesNat = 0
        · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
          iintro ⟨⟨⟨%hp, %hlen⟩, %hcap, Hshrs⟩, Hpool⟩
          imod (vec_zst_unshare_list H_T (hZst hz) γt E xs ws F hlen hmask_el) $$
            [Hshrs Hpool] with ⟨Howns, Hpool'⟩
          · iframe Hshrs Hpool
          imodintro; isplitr [Hpool']
          · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hcap }; iexact Howns
          · iexact Hpool'
        · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
          by_cases hcap : cap == 0
          · simp only [hcap, ↓reduceIte]
            iintro ⟨⟨⟨%hp, _⟩, %hle, %hxs, _⟩, Hpool⟩
            imodintro; isplitr [Hpool]
            · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }; ipureintro; exact hxs
            · iexact Hpool
          · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨⟨%hp, %hlen⟩, %hle, %id, %allocSz, %hal, #Hi, Hun, Hshrs⟩, Hpool⟩
            have hstep := vec_nonZst_unshare_list H_T γt ptr elemSz E 0 xs ws F hlen hmask_el
            rw [← bigSepL_elemPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt 1 p' pair.1 pair.2.2 pair.2.1)] at hstep
            imod hstep $$ [Hshrs Hpool] with ⟨Howns, Hpool'⟩
            · iframe Hshrs Hpool
            imodintro; isplitr [Hpool']
            · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
              iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
              isplitl [Hun]; · iexact Hun
              rw [bigSepL_elemPlace_shift_zero
                (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
              iexact Howns
            · iexact Hpool')
    (vecDropItree H_T)

/-- Non-ZST specialization of `vecHiTyRelWithSem`, auto-discharging `VecZstShareSpec`. -/
def vecHiTyRelNonZst (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hnz : elemSz.bytesNat ≠ 0) : HiTyRel T GF Eff pc :=
  vecHiTyRelWithSem H_T elemSz elemAl vecSem br (fun h => absurd h hnz)

end VecCombinatorSection

section VecX86_64Alias

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Canonical `X86_64` `vecHiTyRel` over `vecSemTyInterp_x86_64`. -/
def vecHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) :
    HiTyRel X86_64 GF Eff pc :=
  vecHiTyRelWithSem H_T elemSz elemAl (vecSemTyInterp_x86_64 pc) (vecSemBridge_x86_64 pc) hZst

end VecX86_64Alias

/-! ## Section 4: Marker Typeclass Instances (`HiPureDrop`, `HiSend`, `HiSync`, `HiAgree`) -/

section VecMarkers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem vecHiTyRelWithSem_hiPureDrop (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hd : HiPureDrop H_T] :
    HiPureDrop (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) := by
  constructor; intro xs; induction xs with
  | nil => rfl
  | cons a xs ih => change (do H_T.dropItree a; vecDropItree H_T xs) = pure (); rw [hd.dropItree_eq a, pure_bind]; exact ih

private theorem vecZstOwnList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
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

private theorem vecNonZstOwnList_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (ptr : MrPtr) (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt₁ (elemPlace ptr elemSz i) x_i v_i)) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt₂ (elemPlace ptr elemSz i) x_i v_i)) :=
  BigSepL.bigSepL_mono fun {i x_i} _ => by
    iintro ⟨%v_i, Hhi⟩; iexists v_i
    iapply hs.ownHiPlace γt₁ γt₂ (elemPlace ptr elemSz i) x_i v_i $$ Hhi

theorem vecHiTyRelWithSem_hiSend (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hs : HiSend H_T] :
    HiSend (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) := by
  refine mkNoSafePtrHiTyRel_hiSend _ _ vecSem br.zeroShareSteps br.noSafePtrs
    (vecOwnRel H_T elemSz elemAl) (vecShrRel H_T elemSz elemAl) _ _ _ _ _ _ _ _
    (vecDropItree H_T) _ br.semSend (fun γt₁ γt₂ xs v => ?_)
  unfold vecOwnRel
  cases extractVecFields? v with
  | none => exact .rfl
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩; dsimp only
    by_cases hz : elemSz.bytesNat == 0
    · simp only [hz, ↓reduceIte]
      iintro ⟨%hp, %hcap, Helems⟩
      isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hcap }
      iapply vecZstOwnList_send H_T γt₁ γt₂ xs $$ Helems
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hcap : cap == 0
      · simp only [hcap, ↓reduceIte]; exact .rfl
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
        isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
        iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
        isplitl [Hun]; · iexact Hun
        iapply vecNonZstOwnList_send H_T ptr elemSz γt₁ γt₂ xs $$ Helems

private theorem vecZstShrList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    ([∗list] pair ∈ pairs, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
        H_T.shrRel γt₁ q pair.1 pair.2.2 pair.2.1)) ⊢@{IProp GF}
      ([∗list] pair ∈ pairs, iprop((∃ mv_i, H_T.semInterp.concretizes pair.2.1 mv_i) ∗
        H_T.shrRel γt₂ q pair.1 pair.2.2 pair.2.1)) :=
  BigSepL.bigSepL_mono fun {_ pair} _ => by
    iintro ⟨Hc, Hshr⟩; isplitl [Hc]
    · iexact Hc
    · iapply hs.shrRel_sync γt₁ γt₂ q pair.1 pair.2.2 pair.2.1 $$ Hshr

private theorem vecNonZstShrList_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (ptr : MrPtr) (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (q : Qp)
    (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt₁ q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) ⊢@{IProp GF}
      ([∗list] i ↦ pair ∈ pairs,
        H_T.shrHiPlace γt₂ q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) := by
  iintro H; iapply BigSepL.bigSepL_mono
  · intro i pair _; exact hs.shrHiPlace γt₁ γt₂ q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1
  · iexact H

private theorem vecZstShrList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T] :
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
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := vecZstShrList_split_timeless H_T rest
    haveI : Persistent (PROP := IProp GF) (∃ mv_i, H_T.semInterp.concretizes u_i mv_i) :=
      @Iris.BI.exists_persistent _ _ _ _ (fun mv_i => H_T.semInterp.concretizes_persistent u_i mv_i)
    refine ⟨iprop((∃ mv_i, H_T.semInterp.concretizes u_i mv_i) ∗ S1 ∗ S2),
      fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq]; dsimp only; isplit
    · iintro ⟨⟨#Hc, H1⟩, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []
      · iframe Hc HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨#Hc, HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]
      · isplitr
        · iexact Hc
        · iapply (hEq1 γt q).mpr; iframe HS1 HC1
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

private theorem vecNonZstShrList_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (ptr : MrPtr) (elemSz : Size) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, ([∗list] i ↦ pair ∈ pairs,
          H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) ⊣⊢@{IProp GF}
            Spine ∗ Core q)
  | _, [] => ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact BI.emp_sep.symm⟩
  | k, (x, (u_i, w_i)) :: rest => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := hs.shrHiPlace_split_timeless (elemPlace ptr elemSz (k + 0)) x w_i u_i
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := vecNonZstShrList_split_timeless H_T ptr elemSz (k + 1) rest
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz k rest]
    dsimp only; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitl []
      · iframe HS1 HS2
      · iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem vecHiTyRelWithSem_hiSync (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T) [hs : HiSync H_T] :
    HiSync (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) where
  sem_sync := br.semSync
  shrRel_sync γt₁ γt₂ q xs ws u := by
    dsimp only [vecHiTyRelWithSem, mkNoSafePtrHiTyRel, vecShrRel]
    cases extractVecFields? u with
    | none => exact .rfl
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        iintro ⟨%hp, %hcap, Hlist⟩
        isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hcap }
        iapply vecZstShrList_sync H_T γt₁ γt₂ q (xs.zip ws) $$ Hlist
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; exact .rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
          isplitl [Hun]; · iexact Hun
          iapply vecNonZstShrList_sync H_T ptr elemSz γt₁ γt₂ q (xs.zip ws) $$ Hlist
  shrRel_split_timeless xs ws u := by
    dsimp only [vecHiTyRelWithSem, mkNoSafePtrHiTyRel, vecShrRel]
    cases extractVecFields? u with
    | none => exact split_timeless_false _ fun _ _ => .rfl
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        obtain ⟨S, C, hP, hF, hT, hEq⟩ := vecZstShrList_split_timeless H_T (xs.zip ws)
        refine ⟨iprop(⌜(VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length) ∧ cap = 0⌝ ∗ S),
          C, inferInstance, hF, hT, fun γt q => ?_⟩
        isplit
        · iintro ⟨%hp, %hc, Hlist⟩
          icases (hEq γt q).mp $$ Hlist with ⟨#HS, HC⟩
          isplitl []; · { isplitr; · { ipureintro; exact ⟨hp, hc⟩ }; iexact HS }; iexact HC
        · iintro ⟨⟨%hpc, #HS⟩, HC⟩
          isplitr; · { ipureintro; exact hpc.1 }; isplitr; · { ipureintro; exact hpc.2 }
          iapply (hEq γt q).mpr; iframe HS HC
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          let cond := (VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length) ∧
            len ≤ cap ∧ xs = [] ∧ ws = []
          refine ⟨iprop(⌜cond⌝), fun _ => iprop(emp), inferInstance, inferInstance,
            fun _ => inferInstance, fun _ _ => ?_⟩
          isplit
          · iintro ⟨%hp, %hle, %hem⟩; isplitr; · { ipureintro; exact ⟨hp, hle, hem⟩ }; itrivial
          · iintro ⟨%hc, _⟩; isplitr; · { ipureintro; exact hc.1 }; isplitr; · { ipureintro; exact hc.2.1 }
            ipureintro; exact hc.2.2
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          cases hprov : ptr.thin_pointer.provenance with
          | none =>
            refine split_timeless_false _ fun _ _ => ?_
            iintro ⟨_, _, %id, %allocSz, %hal, _⟩
            have h1 := hal.1; rw [hprov] at h1; cases h1
          | some prov =>
            rcases prov with ⟨id, ⟨⟩⟩
            let allocSz : Size := ⟨cap.toNat * elemSz.bytesNat⟩
            let off : Offset := ⟨xs.length * elemSz.bytesNat⟩
            let uninitLen : Nat := (cap.toNat - xs.length) * elemSz.bytesNat
            obtain ⟨S_el, C_el, hP_el, hF_el, hT_el, hEq_el⟩ :=
              vecNonZstShrList_split_timeless H_T ptr elemSz 0 (xs.zip ws)
            let cond : Prop :=
              (VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length) ∧ len ≤ cap ∧
              allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) ∧
              SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true
            refine ⟨iprop(⌜cond⌝ ∗ alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗ S_el),
              fun q => iprop(liveSlicePtsUninit (T := T) id off (.own q) uninitLen ∗ C_el q),
              inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
            rw [bigSepL_elemPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1)]
            isplit
            · iintro ⟨%hp, %hle, %id', %allocSz', %hal, #Hi, Hun, Hlist⟩
              have hid : id = id' := by have h := hal.1; rw [hprov] at h; cases h; rfl
              subst hid
              have hasz : allocSz = allocSz' := by
                cases allocSz' with | mk r => have h : r = cap.toNat * elemSz.bytesNat := hal.2.1; subst h; rfl
              subst hasz
              icases (hEq_el γt q).mp $$ Hlist with ⟨#HS, HC⟩
              isplitl [Hi]
              · isplitr; · { ipureintro; exact ⟨hp, hle, hal.2.2.1, hal.2.2.2⟩ }; iframe Hi HS
              · isplitl [Hun]
                · iexact Hun
                · iexact HC
            · iintro ⟨⟨%hc, #Hi, #HS⟩, Hun, HC⟩
              isplitr; · { ipureintro; exact hc.1 }; isplitr; · { ipureintro; exact hc.2.1 }
              iexists id, allocSz; isplitr; · { ipureintro; exact ⟨hprov, rfl, hc.2.2.1, hc.2.2.2⟩ }
              isplitr
              · iexact Hi
              · isplitl [Hun]
                · iexact Hun
                · iapply (hEq_el γt q).mpr; iframe HS HC
  shrPlace_split_timeless := br.shrPlace_split_timeless

/-- Element-level agreement across shared borrows at the same place, enabling `HiAgree` for
    `Vec<T>` (where shared element values `u_i` live in `ShrWit`, not in `u = (ptr, cap, len)`). -/
structure VecElemAgree (H_T : HiTyRel T GF Eff pc) (elemSz : Size) : Prop where
  zst_own_agree : elemSz.bytesNat = 0 →
    ∀ γt a₁ a₂ v₁ v₂, H_T.ownRel γt a₁ v₁ -∗ H_T.ownRel γt a₂ v₂ -∗ (⌜a₁ = a₂⌝ : IProp GF)
  zst_shr_agree : elemSz.bytesNat = 0 →
    ∀ γt q₁ q₂ a₁ a₂ w₁ w₂ u₁ u₂,
      H_T.shrRel γt q₁ a₁ w₁ u₁ -∗ H_T.shrRel γt q₂ a₂ w₂ u₂ -∗ (⌜a₁ = a₂⌝ : IProp GF)
  nonZst_shrHiPlace_agree : elemSz.bytesNat ≠ 0 →
    ∀ γt q₁ q₂ p a₁ a₂ w₁ w₂ u₁ u₂,
      H_T.shrHiPlace γt q₁ p a₁ w₁ u₁ -∗ H_T.shrHiPlace γt q₂ p a₂ w₂ u₂ -∗ (⌜a₁ = a₂⌝ : IProp GF)

theorem vecElemAgree_of_subsingleton (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    [Subsingleton H_T.HiTy] : VecElemAgree H_T elemSz where
  zst_own_agree _ _ a₁ a₂ _ _ := by iintro _ _; ipureintro; exact Subsingleton.elim a₁ a₂
  zst_shr_agree _ _ _ _ a₁ a₂ _ _ _ _ := by iintro _ _; ipureintro; exact Subsingleton.elim a₁ a₂
  nonZst_shrHiPlace_agree _ _ _ _ _ a₁ a₂ _ _ _ _ := by iintro _ _; ipureintro; exact Subsingleton.elim a₁ a₂

theorem vecElemAgree_of_shrPin (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hnz : elemSz.bytesNat ≠ 0) [ha : HiAgree H_T]
    (hpin : ∀ γt q₁ q₂ p u₁ u₂,
      H_T.semInterp.shrPlace γt q₁ p u₁ -∗
      H_T.semInterp.shrPlace γt q₂ p u₂ -∗ (⌜u₁ = u₂⌝ : IProp GF)) :
    VecElemAgree H_T elemSz where
  zst_own_agree hz := absurd hz hnz
  zst_shr_agree hz := absurd hz hnz
  nonZst_shrHiPlace_agree _ γt q₁ q₂ p a₁ a₂ w₁ w₂ u₁ u₂ := by
    unfold HiTyRel.shrHiPlace
    iintro ⟨Hs1, Hp1⟩ ⟨Hs2, Hp2⟩
    ihave %hu := hpin γt q₁ q₂ p u₁ u₂ $$ Hp1 Hp2
    subst hu; iapply ha.shrRel_agree γt q₁ q₂ a₁ a₂ w₁ w₂ u₁ $$ Hs1 Hs2

theorem vecElemAgree_of_primSpec (spec : PrimHiSpec T GF pc)
    (elemSz : Size) (hnz : elemSz.bytesNat ≠ 0) [ha : HiAgree (mkPrimHiTyRelOfSpec (Eff := Eff) spec)]
    (hpinP : ∀ v₁ v₂ mv, spec.P v₁ mv → spec.P v₂ mv → v₁ = v₂) :
    VecElemAgree (mkPrimHiTyRelOfSpec (Eff := Eff) spec) elemSz :=
  vecElemAgree_of_shrPin (mkPrimHiTyRelOfSpec spec) elemSz hnz fun γt q₁ q₂ p u₁ u₂ => by
    dsimp only [mkPrimHiTyRelOfSpec, mkPureLeafHiTyRel, mkNoSafePtrHiTyRel, mkPrimSemTyInterp]
    by_cases h1 : u₁.hasOuterLoan = true
    · simp only [h1, ↓reduceIte]; iintro %hf _; cases hf
    · have h1f : u₁.hasOuterLoan = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : u₂.hasOuterLoan = true
      · simp only [h2, ↓reduceIte]; iintro _ %hf; cases hf
      · have h2f : u₂.hasOuterLoan = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
        cases u₁ <;> cases u₂
        all_goals first
          | (iintro %hf _; cases hf)
          | (iintro _ %hf; cases hf)
          | (iintro ⟨%mv₁, Hpt1, %hp1, _⟩ ⟨%mv₂, Hpt2, %hp2, _⟩
             ihave %hmv := live_place_pts_agree pc.env p (.own q₁) (.own q₂) mv₁ mv₂ spec.rty.ty $$ Hpt1 Hpt2
             subst hmv; ipureintro; exact hpinP _ _ mv₁ hp1 hp2)

omit [LLBCBaseGS GF] in
private theorem live_place_pts_own_one_excl
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v₁ v₂ : MrValue) (ty : Ty)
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

private theorem vecZstOwnList_agree (H_T : HiTyRel T GF Eff pc)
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
    ihave %htl := vecZstOwnList_agree H_T hz_ag γt xs₁ xs₂ hlen $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

private theorem vecZstShrList_agree (H_T : HiTyRel T GF Eff pc)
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
    ihave %htl := vecZstShrList_agree H_T hz_ag γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ hlen hw1 hw2 $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

private theorem vecNonZstShrList_agree (H_T : HiTyRel T GF Eff pc) (ptr : MrPtr) (elemSz : Size)
    (hag : ∀ γt q₁ q₂ p a₁ a₂ w₁ w₂ u₁ u₂,
      H_T.shrHiPlace γt q₁ p a₁ w₁ u₁ -∗ H_T.shrHiPlace γt q₂ p a₂ w₂ u₂ -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (γt : LLBCThreadId) (q₁ q₂ : Qp) :
    ∀ (k : Nat) (xs₁ xs₂ : List H_T.HiTy) (ws₁ ws₂ : List (LLBCVal × H_T.ShrWit)),
      xs₁.length = xs₂.length → ws₁.length = xs₁.length → ws₂.length = xs₂.length →
      ([∗list] i ↦ pair ∈ xs₁.zip ws₁,
        H_T.shrHiPlace γt q₁ (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) -∗
      ([∗list] i ↦ pair ∈ xs₂.zip ws₂,
        H_T.shrHiPlace γt q₂ (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | _, [], [], _, _, _, _, _ => by iintro _ _; ipureintro; rfl
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, hw1, _ => by simp at hw1
  | _, _, _ :: _, _, [], _, _, hw2 => by simp at hw2
  | k, x₁ :: xs₁, x₂ :: xs₂, (u₁, w₁) :: ws₁, (u₂, w₂) :: ws₂, hlen, hw1, hw2 => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen hw1 hw2
    rw [List.zip_cons_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q₁ p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs₁.zip ws₁),
      bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q₂ p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs₂.zip ws₂)]
    iintro ⟨Hs1, Ht1⟩ ⟨Hs2, Ht2⟩
    ihave %hx := hag γt q₁ q₂ (elemPlace ptr elemSz (k + 0)) x₁ x₂ w₁ w₂ u₁ u₂ $$ Hs1 Hs2
    ihave %htl := vecNonZstShrList_agree H_T ptr elemSz hag γt q₁ q₂ (k + 1) xs₁ xs₂ ws₁ ws₂
      hlen hw1 hw2 $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

theorem vecHiTyRelWithSem_hiAgree (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (vecSem : SemTyInterp T GF pc) (br : VecSemBridge pc vecSem)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hag : VecElemAgree H_T elemSz) :
    HiAgree (vecHiTyRelWithSem H_T elemSz elemAl vecSem br hZst) := by
  refine mkNoSafePtrHiTyRel_hiAgree _ _ vecSem br.zeroShareSteps br.noSafePtrs
    (vecOwnRel H_T elemSz elemAl) (vecShrRel H_T elemSz elemAl) _ _ _ _ _ _ _ _
    (vecDropItree H_T) _ ?_ ?_
  · intro γt xs₁ xs₂ v
    unfold vecOwnRel
    cases extractVecFields? v with
    | none => iintro %hf _; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        have hz0 : elemSz.bytesNat = 0 := beq_iff_eq.mp hz
        iintro ⟨%hp1, _, He1⟩ ⟨%hp2, _, He2⟩
        have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
        iapply vecZstOwnList_agree H_T (hag.zst_own_agree hz0) γt xs₁ xs₂ hlen $$ He1 He2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hnz : elemSz.bytesNat ≠ 0 := by simpa using hz
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %h1⟩ ⟨_, _, %h2⟩; ipureintro; subst h1 h2; rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp1, _, %id1, %allocSz1, _, _, _, He1⟩ ⟨%hp2, _, %id2, %allocSz2, _, _, _, He2⟩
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
              icases H_T.hi_load_val_hiPlace γt (elemPlace ptr elemSz 0) x₁ v₁ hsized $$ H1 with
                ⟨%mv₁, Hpt1, _, _⟩
              icases H_T.hi_load_val_hiPlace γt (elemPlace ptr elemSz 0) x₂ v₂ hsized $$ H2 with
                ⟨%mv₂, Hpt2, _, _⟩
              ihave %hf := live_place_pts_own_one_excl pc.env (elemPlace ptr elemSz 0) mv₁ mv₂
                H_T.semInterp.resolvedTy.ty elemSz elemAl hlay (Nat.pos_of_ne_zero hnz) $$ Hpt1 Hpt2
              cases hf
  · intro γt q₁ q₂ xs₁ xs₂ ws₁ ws₂ u
    unfold vecShrRel
    cases extractVecFields? u with
    | none => iintro %hf _; cases hf
    | some fields =>
      rcases fields with ⟨ptr, cap, len⟩; dsimp only
      by_cases hz : elemSz.bytesNat == 0
      · simp only [hz, ↓reduceIte]
        have hz0 : elemSz.bytesNat = 0 := beq_iff_eq.mp hz
        iintro ⟨⟨%hp1, %hw1⟩, _, He1⟩ ⟨⟨%hp2, %hw2⟩, _, He2⟩
        have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
        iapply vecZstShrList_agree H_T (hag.zst_shr_agree hz0) γt q₁ q₂ xs₁ xs₂ ws₁ ws₂
          hlen hw1 hw2 $$ He1 He2
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        have hnz : elemSz.bytesNat ≠ 0 := by simpa using hz
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %h1, _⟩ ⟨_, _, %h2, _⟩; ipureintro; subst h1 h2; rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%hp1, %hw1⟩, _, %id1, %allocSz1, _, _, _, He1⟩
            ⟨⟨%hp2, %hw2⟩, _, %id2, %allocSz2, _, _, _, He2⟩
          have hlen : xs₁.length = xs₂.length := Int.ofNat.inj (hp1.1.symm.trans hp2.1)
          rw [bigSepL_elemPlace_shift_zero
            (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
              H_T.shrHiPlace γt q₁ p' pair.1 pair.2.2 pair.2.1),
            bigSepL_elemPlace_shift_zero
              (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
                H_T.shrHiPlace γt q₂ p' pair.1 pair.2.2 pair.2.1)]
          iapply vecNonZstShrList_agree H_T ptr elemSz (hag.nonZst_shrHiPlace_agree hnz)
            γt q₁ q₂ 0 xs₁ xs₂ ws₁ ws₂ hlen hw1 hw2 $$ He1 He2

end VecMarkers

section VecX86_64Instances

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

instance instHiPureDropVecHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiPureDrop H_T] :
    HiPureDrop (vecHiTyRel H_T elemSz elemAl hZst) :=
  vecHiTyRelWithSem_hiPureDrop H_T elemSz elemAl _ (vecSemBridge_x86_64 pc) hZst

instance instHiSendVecHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiSend H_T] :
    HiSend (vecHiTyRel H_T elemSz elemAl hZst) :=
  vecHiTyRelWithSem_hiSend H_T elemSz elemAl _ (vecSemBridge_x86_64 pc) hZst

instance instHiSyncVecHiTyRel {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    [HiSync H_T] :
    HiSync (vecHiTyRel H_T elemSz elemAl hZst) :=
  vecHiTyRelWithSem_hiSync H_T elemSz elemAl _ (vecSemBridge_x86_64 pc) hZst

theorem vecHiTyRel_hiAgree {pc : ProgCtx X86_64} (H_T : HiTyRel X86_64 GF Eff pc)
    (elemSz : Size) (elemAl : Align) (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (hlay : H_T.semInterp.resolvedTy.ty.layout? X86_64 = some (.Sized elemSz elemAl))
    (hsized : H_T.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hag : VecElemAgree H_T elemSz) :
    HiAgree (vecHiTyRel H_T elemSz elemAl hZst) :=
  vecHiTyRelWithSem_hiAgree H_T elemSz elemAl _ (vecSemBridge_x86_64 pc) hZst hlay hsized hag

end VecX86_64Instances

/-! ## Section 5: Slice-View (`as_slice` / `as_mut_slice`) Bridges & Indexing Accessors -/

section VecSliceViewBridges

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

private theorem vec_ownHiPlace_extract_list (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (ptr : MrPtr) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy),
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i)) ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜vs.length = xs.length⌝ ∗
        ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
        ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (elemPlace ptr elemSz (k + i)) v_i)
  | _, [] => by
    rw [BigSepL.bigSepL_nil.to_eq]; iintro _; iexists []
    isplitr; · { ipureintro; rfl }
    isplitr; · { rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial }
    rw [BigSepL.bigSepL_nil.to_eq]; itrivial
  | k, x :: xs => by
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
        ptr elemSz k xs]
    iintro ⟨⟨%v0, H0⟩, Hrest⟩
    icases (by unfold HiTyRel.ownHiPlace; exact .rfl :
      H_T.ownHiPlace γt (elemPlace ptr elemSz (k + 0)) x v0 ⊢@{IProp GF}
        H_T.ownRel γt x v0 ∗ H_T.semInterp.ownPlace γt (elemPlace ptr elemSz (k + 0)) v0) $$ H0 with
      ⟨Hown0, Hpl0⟩
    icases vec_ownHiPlace_extract_list H_T γt ptr elemSz (k + 1) xs $$ Hrest with
      ⟨%vs, %hlen, Howns, Hpls⟩
    iexists (v0 :: vs); isplitr; · { ipureintro; simp [hlen] }
    isplitl [Hown0 Howns]; · { rw [BigSepL2.bigSepL2_cons.to_eq]; iframe Hown0 Howns }
    rw [BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ (fun p' v_i => H_T.semInterp.ownPlace γt p' v_i) ptr elemSz k vs]
    iframe Hpl0 Hpls

private theorem vec_ownHiPlace_extract_list_zero (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (ptr : MrPtr) (elemSz : Size) (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
      H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) ⊢@{IProp GF}
    ∃ vs : List LLBCVal, ⌜vs.length = xs.length⌝ ∗
      ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
      ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (elemPlace ptr elemSz i) v_i) := by
  rw [bigSepL_elemPlace_shift_zero (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
  have h := vec_ownHiPlace_extract_list H_T γt ptr elemSz 0 xs
  iintro H; icases h $$ H with ⟨%vs, %hl, Ho, Hp⟩
  iexists vs; isplitr; · { ipureintro; exact hl }; isplitl [Ho]; · iexact Ho
  rw [bigSepL_elemPlace_shift_zero (fun p' v_i => H_T.semInterp.ownPlace γt p' v_i)]; iexact Hp

private theorem vec_ownHiPlace_recombine_list (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (ptr : MrPtr) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (vs : List LLBCVal),
      ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
      ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (elemPlace ptr elemSz (k + i)) v_i) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
        H_T.ownHiPlace γt (elemPlace ptr elemSz (k + i)) x_i v_i))
  | _, [], [] => by
    rw [BigSepL2.bigSepL2_nil.to_eq, BigSepL.bigSepL_nil.to_eq, BigSepL.bigSepL_nil.to_eq]
    iintro _; itrivial
  | _, [], _ :: _ | _, _ :: _, [] => by
    iintro ⟨H, _⟩; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | k, x :: xs, v :: vs => by
    rw [BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ (fun p' v_i => H_T.semInterp.ownPlace γt p' v_i) ptr elemSz k vs,
      BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))
        ptr elemSz k xs]
    iintro ⟨⟨Ho0, Hos⟩, ⟨Hp0, Hps⟩⟩
    isplitl [Ho0 Hp0]
    · iexists v; unfold HiTyRel.ownHiPlace; iframe Ho0 Hp0
    · iapply vec_ownHiPlace_recombine_list H_T γt ptr elemSz (k + 1) xs vs; iframe Hos Hps

private theorem vec_ownHiPlace_recombine_list_zero (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (ptr : MrPtr) (elemSz : Size) (xs : List H_T.HiTy) (vs : List LLBCVal) :
    ([∗list] x_i; v_i ∈ xs; vs, H_T.ownRel γt x_i v_i) ∗
    ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (elemPlace ptr elemSz i) v_i) ⊢@{IProp GF}
    ([∗list] i ↦ x_i ∈ xs, iprop(∃ v_i : LLBCVal,
      H_T.ownHiPlace γt (elemPlace ptr elemSz i) x_i v_i)) := by
  rw [bigSepL_elemPlace_shift_zero (fun p' v_i => H_T.semInterp.ownPlace γt p' v_i),
    bigSepL_elemPlace_shift_zero (fun p' x_i => iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p' x_i v_i))]
  exact vec_ownHiPlace_recombine_list H_T γt ptr elemSz 0 xs vs

private theorem vec_shrHiPlace_split_list (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr) (elemSz : Size) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)),
      ws.length = xs.length →
      ([∗list] i ↦ pair ∈ xs.zip ws,
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + i)) pair.1 pair.2.2 pair.2.1) ⊣⊢@{IProp GF}
      ([∗list] aw; u_i ∈ xs.zip (ws.map Prod.snd); ws.map Prod.fst,
        H_T.shrRel γt q aw.1 aw.2 u_i) ∗
      ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
        H_T.semInterp.shrPlace γt q (elemPlace ptr elemSz (k + i)) u_i)
  | _, [], [], _ => by
    simp only [List.zip_nil_left, List.map_nil, BigSepL.bigSepL_nil.to_eq, BigSepL2.bigSepL2_nil.to_eq]
    exact BI.emp_sep.symm
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h
  | k, x :: xs, (u0, w0) :: ws, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have ih := vec_shrHiPlace_split_list H_T γt q ptr elemSz (k + 1) xs ws hlen
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.zip_cons_cons,
      BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ
        (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1) ptr elemSz k (xs.zip ws),
      BigSepL2.bigSepL2_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      bigSepL_elemPlace_shift_succ (fun p' u_i => H_T.semInterp.shrPlace γt q p' u_i)
        ptr elemSz k (ws.map Prod.fst)]
    dsimp only; isplit
    · iintro ⟨H0, Hrest⟩
      icases (by unfold HiTyRel.shrHiPlace; exact .rfl :
        H_T.shrHiPlace γt q (elemPlace ptr elemSz (k + 0)) x w0 u0 ⊢@{IProp GF}
          H_T.shrRel γt q x w0 u0 ∗ H_T.semInterp.shrPlace γt q (elemPlace ptr elemSz (k + 0)) u0) $$
        H0 with ⟨Hshr0, Hpl0⟩
      icases ih.mp $$ Hrest with ⟨Hshrs, Hpls⟩
      isplitl [Hshr0 Hshrs]
      · iframe Hshr0 Hshrs
      · iframe Hpl0 Hpls
    · iintro ⟨⟨Hshr0, Hshrs⟩, ⟨Hpl0, Hpls⟩⟩
      isplitl [Hshr0 Hpl0]
      · unfold HiTyRel.shrHiPlace; iframe Hshr0 Hpl0
      · iapply ih.mpr; iframe Hshrs Hpls

private theorem vec_shrHiPlace_split_list_zero (H_T : HiTyRel T GF Eff pc)
    (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr) (elemSz : Size)
    (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (hlen : ws.length = xs.length) :
    ([∗list] i ↦ pair ∈ xs.zip ws,
      H_T.shrHiPlace γt q (elemPlace ptr elemSz i) pair.1 pair.2.2 pair.2.1) ⊣⊢@{IProp GF}
    ([∗list] aw; u_i ∈ xs.zip (ws.map Prod.snd); ws.map Prod.fst,
      H_T.shrRel γt q aw.1 aw.2 u_i) ∗
    ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
      H_T.semInterp.shrPlace γt q (elemPlace ptr elemSz i) u_i) := by
  rw [bigSepL_elemPlace_shift_zero
    (fun p' (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
      H_T.shrHiPlace γt q p' pair.1 pair.2.2 pair.2.1),
    bigSepL_elemPlace_shift_zero (fun p' u_i => H_T.semInterp.shrPlace γt q p' u_i)]
  exact vec_shrHiPlace_split_list H_T γt q ptr elemSz 0 xs ws hlen

/-- Borrow-splitting bridge for `&mut Vec<T> → &mut [T]` (`as_mut_slice` / `DerefMut` /
    `IndexMut`), handling both `cap > 0` and empty dangling-aligned `cap = 0, xs = []`, and
    returning a magic wand restoring `vecOwnRel` for any length-preserving updated slice `xs'`. -/
theorem vecOwnRel_to_sliceOwnHiPlace (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hnz : sbr.elem_sz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal) :
    vecOwnRel H_T sbr.elem_sz sbr.elem_al γt xs v ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (vs : List LLBCVal),
        let p_slice : MrPlace :=
          { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        iprop(⌜extractVecFields? v = some (ptr, cap, len) ∧
            VecHeaderPure T sbr.elem_al ptr cap len xs.length ∧ len ≤ cap ∧ vs.length = xs.length⌝ ∗
          (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs (.slice vs) ∗
          (∀ (xs' : List H_T.HiTy) (vs' : List LLBCVal),
            (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs' (.slice vs') -∗
            vecOwnRel H_T sbr.elem_sz sbr.elem_al γt xs' v)) := by
  unfold vecOwnRel
  cases hex : extractVecFields? v with
  | none => exact false_entails
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (sbr.elem_sz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
    have hpeq : ∀ i, elemPlace ptr sbr.elem_sz i = sliceElemPlace p_slice sbr.elem_sz i :=
      fun i => elemPlace_eq_sliceElemPlace ptr (some (.ElementCount len)) sbr.elem_sz i
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]
      iintro ⟨%hp, %hle, %hxs⟩; subst hxs
      have hlen0 : len = 0 := hp.1
      have hsp : SlicePlacePure T p_slice sbr.elem_al 0 :=
        ⟨by simp [p_slice, hlen0, ThinPointer.widen], rfl, hp.2.2.2.2.2.2.2,
          Int.ne_of_gt hp.2.2.2.2.1, by simpa [hlen0] using hp.2.2.1⟩
      iexists ptr, cap, len, []
      isplitr; · ipureintro; exact ⟨rfl, hp, hle, rfl⟩
      isplitl []
      · unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]
        isplitr; · { rw [BigSepL2.bigSepL2_nil.to_eq]; itrivial }
        iapply (sbr.ownPlace_slice_iff γt p_slice []).mpr; dsimp only [sliceOwnPlace]
        isplitr; · { ipureintro; exact hsp }; rw [BigSepL.bigSepL_nil.to_eq]; itrivial
      · iintro %xs' %vs' Hsl'
        icases slice_ownHiPlace_meta_withSem H_T sliceSem sbr γt p_slice xs' vs' $$ Hsl' with ⟨⟨%hlv, %hsp'⟩, _⟩
        have hlen_eq : Int.ofNat vs'.length = len := by
          have hm1 : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat vs'.length)) := hsp'.1
          have hm2 : p_slice.ptr.metadata = some (.ElementCount len) := rfl
          rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2; exact h2.symm
        have hxs'_nil : xs' = [] :=
          List.eq_nil_of_length_eq_zero (hlv ▸ Int.ofNat.inj (hlen_eq.trans hp.1))
        subst hxs'_nil
        isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hle }; ipureintro; trivial
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
      icases vec_ownHiPlace_extract_list_zero H_T γt ptr sbr.elem_sz xs $$ Helems with
        ⟨%vs, %hlen, Howns, Hpls⟩
      have hsp : SlicePlacePure T p_slice sbr.elem_al vs.length :=
        ⟨by simp [p_slice, hlen, hp.1, ThinPointer.widen], rfl, hp.2.2.2.2.2.2.2,
          Int.ne_of_gt hp.2.2.2.2.1, by simpa [hlen, hp.1] using hp.2.2.1⟩
      iexists ptr, cap, len, vs
      isplitr; · ipureintro; exact ⟨rfl, hp, hle, hlen⟩
      isplitl [Howns Hpls]
      · unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]
        isplitl [Howns]; · iexact Howns
        iapply (sbr.ownPlace_slice_iff γt p_slice vs).mpr; dsimp only [sliceOwnPlace]
        isplitr; · ipureintro; exact hsp
        have heq_pls : ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (elemPlace ptr sbr.elem_sz i) v_i : IProp GF) =
            ([∗list] i ↦ v_i ∈ vs, H_T.semInterp.ownPlace γt (sliceElemPlace p_slice sbr.elem_sz i) v_i) :=
          BigSepL.bigSepL_eq fun {i _} _ => by rw [← hpeq i]
        rw [← heq_pls]; iexact Hpls
      · iintro %xs' %vs' Hsl'
        icases slice_ownHiPlace_meta_withSem H_T sliceSem sbr γt p_slice xs' vs' $$ Hsl' with ⟨⟨%hlv, %hsp'⟩, Hsl'⟩
        have hlen_eq : xs'.length = xs.length := by
          have hm1 : p_slice.ptr.metadata = some (.ElementCount (Int.ofNat vs'.length)) := hsp'.1
          have hm2 : p_slice.ptr.metadata = some (.ElementCount len) := rfl
          rw [hm2] at hm1; injection hm1 with h1; injection h1 with h2
          rw [← hlv]; exact Int.ofNat.inj (h2.symm.trans hp.1)
        icases (by unfold HiTyRel.ownHiPlace; dsimp only [sliceHiTyRelWithSem, sliceOwnRel]; exact .rfl :
          (sliceHiTyRelWithSem H_T sliceSem sbr).ownHiPlace γt p_slice xs' (.slice vs') ⊢@{IProp GF}
            ([∗list] x_i; v_i ∈ xs'; vs', H_T.ownRel γt x_i v_i) ∗ sliceSem.ownPlace γt p_slice (.slice vs')) $$
          Hsl' with ⟨Howns', Hpls'⟩
        icases (sbr.ownPlace_slice_iff γt p_slice vs').mp $$ Hpls' with Hpls''
        iunfold sliceOwnPlace at Hpls''; icases Hpls'' with ⟨_, Hpls'''⟩
        have heq_pls' : ([∗list] i ↦ v_i ∈ vs', H_T.semInterp.ownPlace γt (sliceElemPlace p_slice sbr.elem_sz i) v_i : IProp GF) =
            ([∗list] i ↦ v_i ∈ vs', H_T.semInterp.ownPlace γt (elemPlace ptr sbr.elem_sz i) v_i) :=
          BigSepL.bigSepL_eq fun {i _} _ => by rw [hpeq i]
        have hconv_pls : ([∗list] i ↦ v_i ∈ vs', H_T.semInterp.ownPlace γt (sliceElemPlace p_slice sbr.elem_sz i) v_i) ⊢@{IProp GF}
            ([∗list] i ↦ v_i ∈ vs', H_T.semInterp.ownPlace γt (elemPlace ptr sbr.elem_sz i) v_i) := by
          rw [heq_pls']
        icases hconv_pls $$ Hpls''' with Hpls4
        ihave Helems' := vec_ownHiPlace_recombine_list_zero H_T γt ptr sbr.elem_sz xs' vs' $$ [Howns' Hpls4]
        · iframe Howns' Hpls4
        isplitr; · { ipureintro; exact ⟨by rw [hlen_eq]; exact hp.1, hp.2⟩ }
        isplitr; · ipureintro; exact hle
        iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
        isplitl [Hun]; · { rw [hlen_eq]; iexact Hun }; iexact Helems'

/-- Borrow-splitting bridge for `&Vec<T> → &[T]` (`as_slice` / `Deref` / `Index`), handling
    both `cap > 0` and empty dangling-aligned `cap = 0, xs = []`, and returning a magic wand
    restoring `vecShrRel` at fraction `q`. -/
theorem vecShrRel_to_sliceShrHiPlace (H_T : HiTyRel T GF Eff pc)
    (sliceSem : SemTyInterp T GF pc) (sbr : SliceSemBridge pc H_T.semInterp sliceSem)
    (hnz : sbr.elem_sz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) :
    vecShrRel H_T sbr.elem_sz sbr.elem_al γt q xs ws u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int),
        let p_slice : MrPlace :=
          { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
        let ws_sl := ws.map Prod.snd
        let us_sl := ws.map Prod.fst
        iprop(⌜extractVecFields? u = some (ptr, cap, len) ∧
            VecHeaderPure T sbr.elem_al ptr cap len xs.length ∧ ws.length = xs.length ∧ len ≤ cap⌝ ∗
          (sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) ∗
          ((sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs ws_sl (.slice us_sl) -∗
            vecShrRel H_T sbr.elem_sz sbr.elem_al γt q xs ws u)) := by
  unfold vecShrRel
  cases extractVecFields? u with
  | none => exact false_entails
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (sbr.elem_sz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    let p_slice : MrPlace := { ptr := ptr.thin_pointer.widen (some (.ElementCount len)), aligned := true }
    have hpeq : ∀ i, elemPlace ptr sbr.elem_sz i = sliceElemPlace p_slice sbr.elem_sz i :=
      fun i => elemPlace_eq_sliceElemPlace ptr (some (.ElementCount len)) sbr.elem_sz i
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]
      iintro ⟨⟨%hp, %hwlen⟩, %hle, %hxs, %hws⟩; subst hxs hws
      have hlen0 : len = 0 := hp.1
      have hsp : SlicePlacePure T p_slice sbr.elem_al 0 :=
        ⟨by simp [p_slice, hlen0, ThinPointer.widen], rfl, hp.2.2.2.2.2.2.2,
          Int.ne_of_gt hp.2.2.2.2.1, by simpa [hlen0] using hp.2.2.1⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hp, hwlen, hle⟩
      isplitl []
      · unfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRelWithSem, sliceShrRel]
        simp only [List.map_nil]
        isplitr
        · isplitr; · { ipureintro; rfl }; rw [List.zip_nil_left, BigSepL2.bigSepL2_nil.to_eq]; itrivial
        · iapply (sbr.shrPlace_slice_iff γt q p_slice []).mpr; dsimp only [sliceShrPlace]
          isplitr; · { ipureintro; exact hsp }; rw [BigSepL.bigSepL_nil.to_eq]; itrivial
      · iintro _
        isplitr; · { ipureintro; exact ⟨hp, hwlen⟩ }; isplitr; · { ipureintro; exact hle }
        ipureintro; trivial
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%hp, %hwlen⟩, %hle, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
      icases (vec_shrHiPlace_split_list_zero H_T γt q ptr sbr.elem_sz xs ws hwlen).mp $$ Hlist with
        ⟨Hshrs, Hpls⟩
      have hlen_us : (ws.map Prod.fst).length = xs.length := by simp [hwlen]
      have hsp : SlicePlacePure T p_slice sbr.elem_al (ws.map Prod.fst).length :=
        ⟨by simp [p_slice, hlen_us, hp.1, ThinPointer.widen], rfl, hp.2.2.2.2.2.2.2,
          Int.ne_of_gt hp.2.2.2.2.1, by simpa [hlen_us, hp.1] using hp.2.2.1⟩
      iexists ptr, cap, len
      isplitr; · ipureintro; exact ⟨rfl, hp, hwlen, hle⟩
      isplitl [Hshrs Hpls]
      · unfold HiTyRel.shrHiPlace; dsimp only [sliceHiTyRelWithSem, sliceShrRel]
        isplitl [Hshrs]
        · isplitr; · { ipureintro; simp [hwlen] }; iexact Hshrs
        · iapply (sbr.shrPlace_slice_iff γt q p_slice (ws.map Prod.fst)).mpr; dsimp only [sliceShrPlace]
          isplitr; · ipureintro; exact hsp
          have heq_pls : ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
                H_T.semInterp.shrPlace γt q (elemPlace ptr sbr.elem_sz i) u_i : IProp GF) =
              ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
                H_T.semInterp.shrPlace γt q (sliceElemPlace p_slice sbr.elem_sz i) u_i) :=
            BigSepL.bigSepL_eq fun {i _} _ => by rw [← hpeq i]
          rw [← heq_pls]; iexact Hpls
      · iintro Hsl'
        icases (by unfold HiTyRel.shrHiPlace; exact .rfl :
          (sliceHiTyRelWithSem H_T sliceSem sbr).shrHiPlace γt q p_slice xs (ws.map Prod.snd) (.slice (ws.map Prod.fst)) ⊢@{IProp GF}
            sliceShrRel H_T γt q xs (ws.map Prod.snd) (.slice (ws.map Prod.fst)) ∗
            sliceSem.shrPlace γt q p_slice (.slice (ws.map Prod.fst))) $$ Hsl' with ⟨Hshrs'', Hpls'⟩
        icases (by dsimp only [sliceShrRel]; exact .rfl :
          sliceShrRel H_T γt q xs (ws.map Prod.snd) (.slice (ws.map Prod.fst)) ⊢@{IProp GF}
            ⌜(ws.map Prod.snd).length = xs.length⌝ ∗
            [∗list] aw; u_i ∈ xs.zip (ws.map Prod.snd); ws.map Prod.fst,
              H_T.shrRel γt q aw.1 aw.2 u_i) $$ Hshrs'' with ⟨_, Hshrs'⟩
        icases (sbr.shrPlace_slice_iff γt q p_slice (ws.map Prod.fst)).mp $$ Hpls' with Hpls''
        iunfold sliceShrPlace at Hpls''; icases Hpls'' with ⟨_, Hpls'''⟩
        have heq_pls' : ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
              H_T.semInterp.shrPlace γt q (sliceElemPlace p_slice sbr.elem_sz i) u_i : IProp GF) =
            ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
              H_T.semInterp.shrPlace γt q (elemPlace ptr sbr.elem_sz i) u_i) :=
          BigSepL.bigSepL_eq fun {i _} _ => by rw [hpeq i]
        have hconv_pls : ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
              H_T.semInterp.shrPlace γt q (sliceElemPlace p_slice sbr.elem_sz i) u_i) ⊢@{IProp GF}
            ([∗list] i ↦ u_i ∈ ws.map Prod.fst,
              H_T.semInterp.shrPlace γt q (elemPlace ptr sbr.elem_sz i) u_i) := by
          rw [heq_pls']
        icases hconv_pls $$ Hpls''' with Hpls4
        ihave Hlist' := (vec_shrHiPlace_split_list_zero H_T γt q ptr sbr.elem_sz xs ws hwlen).mpr $$
          [Hshrs' Hpls4]
        · iframe Hshrs' Hpls4
        isplitr; · { ipureintro; exact ⟨hp, hwlen⟩ }; isplitr; · { ipureintro; exact hle }
        iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
        iframe Hun Hlist'

/-- Direct single-element mutable write/update accessor on non-ZST `vecOwnRel` at `i < xs.length`. -/
theorem vecOwnRel_index_acc (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (xs : List H_T.HiTy) (v : LLBCVal)
    {i : Nat} (hi : i < xs.length) :
    vecOwnRel H_T elemSz elemAl γt xs v ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (v_i : LLBCVal),
        ⌜extractVecFields? v = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧ len ≤ cap⌝ ∗
        H_T.ownHiPlace γt (elemPlace ptr elemSz i) (xs[i]'hi) v_i ∗
        (∀ (a' : H_T.HiTy) (v_i' : LLBCVal),
          H_T.ownHiPlace γt (elemPlace ptr elemSz i) a' v_i' -∗
          vecOwnRel H_T elemSz elemAl γt (xs.set i a') v) := by
  unfold vecOwnRel
  cases extractVecFields? v with
  | none => exact false_entails
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %hxs⟩; subst hxs; simp at hi
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%hp, %hle, %id, %allocSz, %hal, #Hi, Hun, Helems⟩
      icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) (List.getElem?_eq_getElem hi)) $$ Helems with
        ⟨⟨%v_i, Hi_elem⟩, Hclose⟩
      iexists ptr, cap, len, v_i
      isplitr; · ipureintro; exact ⟨rfl, hp, hle⟩
      isplitl [Hi_elem]; · iexact Hi_elem
      iintro %a' %v_i' Hi_elem'
      isplitr; · ipureintro; exact ⟨by simpa [List.length_set] using hp.1, hp.2⟩
      isplitr; · ipureintro; exact hle
      iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
      isplitl [Hun]; · { simp only [List.length_set]; iexact Hun }
      iapply Hclose $$ %a'; iexists v_i'; iexact Hi_elem'

/-- Direct single-element shared read accessor on non-ZST `vecShrRel` at `i < xs.length`. -/
theorem vecShrRel_index_acc (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (elemAl : Align)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp) (xs : List H_T.HiTy)
    (ws : List (LLBCVal × H_T.ShrWit)) (u : LLBCVal) {i : Nat} (hi : i < xs.length) :
    vecShrRel H_T elemSz elemAl γt q xs ws u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (cap len : Int) (hiw : i < ws.length),
        ⌜extractVecFields? u = some (ptr, cap, len) ∧
          VecHeaderPure T elemAl ptr cap len xs.length ∧ ws.length = xs.length ∧ len ≤ cap⌝ ∗
        H_T.shrHiPlace γt q (elemPlace ptr elemSz i) (xs[i]'hi) (ws[i]'hiw).2 (ws[i]'hiw).1 ∗
        (H_T.shrHiPlace γt q (elemPlace ptr elemSz i) (xs[i]'hi) (ws[i]'hiw).2 (ws[i]'hiw).1 -∗
          vecShrRel H_T elemSz elemAl γt q xs ws u) := by
  unfold vecShrRel
  cases extractVecFields? u with
  | none => exact false_entails
  | some fields =>
    rcases fields with ⟨ptr, cap, len⟩
    have hzbf : (elemSz.bytesNat == 0) = false := beq_false_of_ne hnz
    dsimp only; simp only [hzbf, Bool.false_eq_true, ↓reduceIte]
    by_cases hcap : cap == 0
    · simp only [hcap, ↓reduceIte]; iintro ⟨_, _, %hxs, _⟩; subst hxs; simp at hi
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%hp, %hwlen⟩, %hle, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
      have hiw : i < ws.length := hwlen ▸ hi
      have hiz : i < (xs.zip ws).length := by simp [List.length_zip, hwlen, hi]
      have hgetz : (xs.zip ws)[i]? = some (xs[i]'hi, ws[i]'hiw) := by
        rw [List.getElem?_eq_getElem hiz, List.getElem_zip]
      icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hgetz) $$ Hlist with ⟨Hi_elem, Hclose⟩
      iexists ptr, cap, len, hiw
      isplitr; · ipureintro; exact ⟨rfl, hp, hwlen, hle⟩
      isplitl [Hi_elem]; · iexact Hi_elem
      iintro Hi_elem'
      isplitr; · { ipureintro; exact ⟨hp, hwlen⟩ }; isplitr; · { ipureintro; exact hle }
      iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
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

end VecSliceViewBridges

/-! ## Section 6: Recursive `struct Node { val: i32, children: Vec<Node> }` Proof-of-Concept -/

section RecursiveNodeProofOfConcept

/-- Layer-1 pure inductive tree for Rust `struct Node { val: i32, children: Vec<Node> }`. -/
inductive Node where
  | mk (val : _root_.Aeneas.Std.I32) (children : List Node)
  deriving Repr, Inhabited

/-- Witness tree for genuinely `Fractional` shared borrows of recursive `Node`. -/
inductive NodeShrWit where
  | mk (children : List (LLBCVal × NodeShrWit))
  deriving Repr, Inhabited

/-- Extract `(i_val, ptr, cap, len)` from a Layer-3 `Node` tuple `[.int i_val, v_vec]`. -/
def extractNodeFields? : LLBCVal → Option (Int × MrPtr × Int × Int)
  | .tuple [.int i_val, v_vec] =>
    match extractVecFields? v_vec with
    | some (ptr, cap, len) => some (i_val, ptr, cap, len)
    | none => none
  | _ => none

@[simp] theorem extractNodeFields?_mk (i_val : Int) (v_vec : LLBCVal) :
    extractNodeFields? (.tuple [.int i_val, v_vec]) =
      (extractVecFields? v_vec).map (fun (ptr, cap, len) => (i_val, ptr, cap, len)) := by
  unfold extractNodeFields?; cases h : extractVecFields? v_vec <;> simp [h]

theorem extractNodeFields?_wf {v : LLBCVal} {res : Int × MrPtr × Int × Int}
    (h : extractNodeFields? v = some res) : LLBCValWf v := by
  cases v with
  | tuple fs =>
    cases fs with
    | nil => cases h
    | cons f0 fs1 =>
      cases fs1 with
      | nil => simp [extractNodeFields?] at h
      | cons f1 fs2 =>
        cases fs2 with
        | nil =>
          cases f0 with
          | int n =>
            dsimp only [extractNodeFields?] at h
            cases hv : extractVecFields? f1 with
            | none => rw [hv] at h; cases h
            | some _ =>
              have hvec := extractVecFields?_wf hv
              exact tuple_wf_of_fields fun f hf => by
                simp at hf; rcases hf with rfl | rfl; exact int_wf n; exact hvec
          | _ => simp [extractNodeFields?] at h
        | cons _ _ => simp [extractNodeFields?] at h
  | _ => cases h

theorem extractNodeFields?_shareRel_left {v u : LLBCVal} {res : Int × MrPtr × Int × Int}
    (hex : extractNodeFields? v = some res) (hsh : ShareRel v u) : u = v :=
  ShareRel.eq_of_isDeepFreezeVal_left hsh (extractNodeFields?_wf hex).2.2.2.2.2

theorem extractNodeFields?_shareRel_right {v' u : LLBCVal} {res : Int × MrPtr × Int × Int}
    (hex : extractNodeFields? u = some res) (hsh : ShareRel v' u) : v' = u :=
  ShareRel.eq_of_isDeepFreezeVal_right hsh (extractNodeFields?_wf hex).2.2.2.2.2

section NodeCanonX86_64

/-- Canonical Layer-3 `Ty` for `Node { val: i32, children: Vec<Node> }` on `X86_64` (32 bytes,
    align 8, `hasNoSafePtrs = true`). -/
def nodeCanonTy_x86_64 : Ty :=
  .Tuple
    [ (Size.ZERO, .Int ⟨.Signed, Size.fromBytesConst 4⟩),
      (Size.fromBytesConst 8, vecCanonTy X86_64) ]
    { «end» := Size.fromBytesConst 32, align := ⟨3⟩, packed_align := none }
    none

/-- Canonical `ResolvedTy` for `Node` on `X86_64`. -/
def nodeResolvedTy_x86_64 : ResolvedTy where
  ty := nodeCanonTy_x86_64
  pointee := {
    layout := .Sized (Size.fromBytesConst 32) ⟨3⟩
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem nodeResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog nodeResolvedTy_x86_64 := by
  have hwf : nodeCanonTy_x86_64.checkWf X86_64 pc.env.prog = .ok () := by
    unfold nodeCanonTy_x86_64 vecCanonTy Ty.checkWf; rfl
  refine ⟨by rw [nodeResolvedTy_x86_64, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold nodeResolvedTy_x86_64 PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

omit [LLBCBaseGS GF] in
private theorem nodeSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : ∃ i_val ptr cap len,
      extractNodeFields? v = some (i_val, ptr, cap, len) ∧
      mv = .Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]] ∧
      (IntType.mk .Signed (Size.fromBytesConst 4)).canRepresent i_val = true ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv nodeResolvedTy_x86_64.ty := by
  rcases hp with ⟨i_val, ptr, cap, len, _, rfl, hival, hinb, hmeta, hcap, hlen⟩
  simp only [nodeResolvedTy_x86_64, nodeCanonTy_x86_64, vecCanonTy, val_valid,
    tuple_fields_valid, SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact hival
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
private theorem nodeSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : ∃ i_val ptr cap len,
      extractNodeFields? v = some (i_val, ptr, cap, len) ∧
      mv = .Tuple [.Int i_val, .Tuple [.Ptr ptr, .Int cap, .Int len]] ∧
      (IntType.mk .Signed (Size.fromBytesConst 4)).canRepresent i_val = true ∧
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
      ptr.metadata = none ∧
      (IntType.usizeTy X86_64).canRepresent cap = true ∧
      (IntType.usizeTy X86_64).canRepresent len = true) :
    ShareRel v v := by
  rcases hp with ⟨i_val, ptr, cap, len, hex, rfl, _⟩
  have hwf := extractNodeFields?_wf hex
  exact ShareRel.refl_of_isDeepFreezeVal hwf.2.1 hwf.2.2.1 hwf.2.2.2.2.2

/-- Canonical Layer-3 `SemTyInterp` for `Node` on `X86_64` (`SemCtx.empty`, zero `▷`!). -/
def nodeSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc nodeResolvedTy_x86_64 (nodeResolvedTy_wf_x86_64 pc) rfl _
    (nodeSem_hValid_x86_64 pc) nodeSem_hShare_x86_64

theorem nodeSemBridge_x86_64 (pc : ProgCtx X86_64) :
    VecSemBridge pc (nodeSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps := mkPrimSemTyInterp_zeroShareSteps pc _ _ _ _ (nodeSem_hValid_x86_64 pc) nodeSem_hShare_x86_64
  noSafePtrs := by simp [nodeSemTyInterp_x86_64, mkPrimSemTyInterp, nodeResolvedTy_x86_64,
    nodeCanonTy_x86_64, vecCanonTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend := mkPrimSemTyInterp_send pc _ _ _ _ (nodeSem_hValid_x86_64 pc) nodeSem_hShare_x86_64
  semSync := mkPrimSemTyInterp_sync pc _ _ _ _ (nodeSem_hValid_x86_64 pc) nodeSem_hShare_x86_64
  shrPlace_split_timeless := mkPrimSemTyInterp_shrPlace_split_timeless pc _ _ _ _ (nodeSem_hValid_x86_64 pc) nodeSem_hShare_x86_64

end NodeCanonX86_64

section NodeCombinatorSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

mutual
  /-- Layer-2 `ownRel` for recursive `Node` by plain structural recursion on `Node` (zero
      Banach fixpoints or `▷` laters). -/
  def nodeOwnRel (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
      (γt : LLBCThreadId) (n : Node) (v : LLBCVal) : IProp GF :=
    match n, extractNodeFields? v with
    | .mk val children, some (i_val, ptr, cap, len) =>
      iprop(⌜i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧ len ≤ cap⌝ ∗
        if cap == 0 then iprop(⌜children = []⌝)
        else
          iprop(∃ (id : AllocId) (allocSz : Size),
            ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            liveSlicePtsUninit (T := T) id
              ⟨children.length * elemSz.bytesNat⟩ (.own 1)
              ((cap.toNat - children.length) * elemSz.bytesNat) ∗
            nodeOwnList elemSz elemAl nodeSem γt ptr 0 children))
    | _, _ => iprop(⌜False⌝)

  /-- Element-wise helper for `nodeOwnRel` over `children : List Node`. -/
  def nodeOwnList (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
      (γt : LLBCThreadId) (ptr : MrPtr) (i : Nat) : List Node → IProp GF
    | [] => iprop(emp)
    | c :: cs =>
      iprop((∃ v_i : LLBCVal,
          nodeOwnRel elemSz elemAl nodeSem γt c v_i ∗
          nodeSem.ownPlace γt (elemPlace ptr elemSz i) v_i) ∗
        nodeOwnList elemSz elemAl nodeSem γt ptr (i + 1) cs)
end

private theorem nodeOwnRel_wf (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (n : Node) (v : LLBCVal) :
    nodeOwnRel elemSz elemAl nodeSem γt n v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝ := by
  cases hex : extractNodeFields? v with
  | none => unfold nodeOwnRel; cases n; simp [hex]; exact false_entails
  | some _ =>
    iintro _; have hwf := extractNodeFields?_wf hex
    ipureintro; exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1⟩

mutual
  /-- Layer-2 `ShrWit`-indexed `shrRel` for recursive `Node` by plain structural recursion on `Node`
      and `NodeShrWit`. -/
  def nodeShrRel (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
      (γt : LLBCThreadId) (q : Qp) (n : Node) (w : NodeShrWit) (u : LLBCVal) : IProp GF :=
    match n, w, extractNodeFields? u with
    | .mk val children, .mk ws, some (i_val, ptr, cap, len) =>
      iprop(⌜i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧
          ws.length = children.length ∧ len ≤ cap⌝ ∗
        if cap == 0 then iprop(⌜children = [] ∧ ws = []⌝)
        else
          iprop(∃ (id : AllocId) (allocSz : Size),
            ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
            liveSlicePtsUninit (T := T) id
              ⟨children.length * elemSz.bytesNat⟩ (.own q)
              ((cap.toNat - children.length) * elemSz.bytesNat) ∗
            nodeShrList elemSz elemAl nodeSem γt q ptr 0 children ws))
    | _, _, _ => iprop(⌜False⌝)

  /-- Element-wise helper for `nodeShrRel` over `children : List Node` and `ws`. -/
  def nodeShrList (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
      (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr) (i : Nat) :
      List Node → List (LLBCVal × NodeShrWit) → IProp GF
    | [], [] => iprop(emp)
    | c :: cs, (u_i, w_i) :: ws =>
      iprop((nodeShrRel elemSz elemAl nodeSem γt q c w_i u_i ∗
          nodeSem.shrPlace γt q (elemPlace ptr elemSz i) u_i) ∗
        nodeShrList elemSz elemAl nodeSem γt q ptr (i + 1) cs ws)
    | _, _ => iprop(⌜False⌝)
end

mutual
  private theorem nodeShrRel_fractional_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (γt : LLBCThreadId) :
      ∀ (n : Node) (w : NodeShrWit) (u : LLBCVal),
        Fractional (PROP := IProp GF) (fun q => nodeShrRel elemSz elemAl nodeSem γt q n w u)
    | .mk val children, .mk ws, u => by
      cases hex : extractNodeFields? u with
      | none =>
        have hfun : (fun q => nodeShrRel elemSz elemAl nodeSem γt q (.mk val children) (.mk ws) u) =
            (fun _ => iprop(⌜False⌝)) := funext fun q => by unfold nodeShrRel; simp [hex]
        rw [hfun]; exact fractional_false
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩
        by_cases hcap : cap == 0
        · have hfun : (fun q => nodeShrRel elemSz elemAl nodeSem γt q (.mk val children) (.mk ws) u) =
              (fun _ => iprop(⌜i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧
                  ws.length = children.length ∧ len ≤ cap⌝ ∗ ⌜children = [] ∧ ws = []⌝)) :=
            funext fun q => by unfold nodeShrRel; simp [hex, hcap]
          rw [hfun]; constructor; intro _ _; isplit
          · iintro ⟨%h1, %h2⟩; isplitl [] <;> (isplitr; · { ipureintro; exact h1 }; ipureintro; exact h2)
          · iintro ⟨⟨%h1, %h2⟩, _⟩; isplitr; · { ipureintro; exact h1 }; ipureintro; exact h2
        · have hlist := nodeShrList_fractional_aux elemSz elemAl nodeSem γt ptr 0 children ws
          have hfun : (fun q => nodeShrRel elemSz elemAl nodeSem γt q (.mk val children) (.mk ws) u) =
              (fun q => iprop(⌜i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧
                  ws.length = children.length ∧ len ≤ cap⌝ ∗
                ∃ (id : AllocId) (allocSz : Size),
                  ⌜VecAllocPure T elemSz elemAl ptr cap id allocSz⌝ ∗
                  alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗
                  liveSlicePtsUninit (T := T) id ⟨children.length * elemSz.bytesNat⟩ (.own q)
                    ((cap.toNat - children.length) * elemSz.bytesNat) ∗
                  nodeShrList elemSz elemAl nodeSem γt q ptr 0 children ws)) :=
            funext fun q => by unfold nodeShrRel; simp [hex, hcap]
          rw [hfun]; constructor; intro q₁ q₂; isplit
          · iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
            icases (liveSlicePtsUninit_split_qp id ⟨children.length * elemSz.bytesNat⟩ q₁ q₂ _).mp $$
              Hun with ⟨Hu1, Hu2⟩
            icases (hlist.fractional q₁ q₂).mp $$ Hlist with ⟨Hl1, Hl2⟩
            isplitl [Hu1 Hl1]
            · isplitr
              · ipureintro; exact hp
              · iexists id, allocSz; isplitr; · { ipureintro; exact hal }
                isplitr
                · iexact Hi
                · iframe Hu1 Hl1
            · isplitr
              · ipureintro; exact hp
              · iexists id, allocSz; isplitr; · { ipureintro; exact hal }
                isplitr
                · iexact Hi
                · iframe Hu2 Hl2
          · iintro ⟨⟨%hp1, %id1, %allocSz1, %hal1, #Hi1, Hu1, Hl1⟩, ⟨_, %id2, %allocSz2, %hal2, _, Hu2, Hl2⟩⟩
            have hid : id1 = id2 := by have a := hal1.1; have b := hal2.1; rw [a] at b; cases b; rfl
            subst hid
            have hasz : allocSz1 = allocSz2 := by
              cases allocSz1 with | mk r1 => cases allocSz2 with | mk r2 =>
              have a : r1 = cap.toNat * elemSz.bytesNat := hal1.2.1
              have b : r2 = cap.toNat * elemSz.bytesNat := hal2.2.1; subst a b; rfl
            subst hasz
            isplitr; · ipureintro; exact hp1
            iexists id1, allocSz1; isplitr; · { ipureintro; exact hal1 }; isplitr; · iexact Hi1
            isplitl [Hu1 Hu2]
            · iapply (liveSlicePtsUninit_split_qp id1 ⟨children.length * elemSz.bytesNat⟩ q₁ q₂ _).mpr
              iframe Hu1 Hu2
            · iapply (hlist.fractional q₁ q₂).mpr; iframe Hl1 Hl2

  private theorem nodeShrList_fractional_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (γt : LLBCThreadId) (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node) (ws : List (LLBCVal × NodeShrWit)),
        Fractional (PROP := IProp GF) (fun q => nodeShrList elemSz elemAl nodeSem γt q ptr i cs ws)
    | i, [], [] => by
      rw [show (fun q => nodeShrList elemSz elemAl nodeSem γt q ptr i [] []) = (fun _ => iprop(emp)) from rfl]
      infer_instance
    | i, c :: cs, (u_i, w_i) :: ws => by
      have hf_c := nodeShrRel_fractional_aux elemSz elemAl nodeSem γt c w_i u_i
      have hf_p := nodeSem.shrPlace_fractional γt (elemPlace ptr elemSz i) u_i
      have hf_tl := nodeShrList_fractional_aux elemSz elemAl nodeSem γt ptr (i + 1) cs ws
      rw [show (fun q => nodeShrList elemSz elemAl nodeSem γt q ptr i (c :: cs) ((u_i, w_i) :: ws)) =
          (fun q => iprop((nodeShrRel elemSz elemAl nodeSem γt q c w_i u_i ∗
              nodeSem.shrPlace γt q (elemPlace ptr elemSz i) u_i) ∗
            nodeShrList elemSz elemAl nodeSem γt q ptr (i + 1) cs ws)) from rfl]
      infer_instance
    | i, [], x :: xs => by
      have hfun : (fun q => nodeShrList elemSz elemAl nodeSem γt q ptr i [] (x :: xs)) =
          (fun _ => iprop(⌜False⌝)) := funext fun _ => rfl
      rw [hfun]; exact fractional_false
    | i, c :: cs, [] => by
      have hfun : (fun q => nodeShrList elemSz elemAl nodeSem γt q ptr i (c :: cs) []) =
          (fun _ => iprop(⌜False⌝)) := funext fun _ => rfl
      rw [hfun]; exact fractional_false
end

private theorem nodeOwnList_cons (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (ptr : MrPtr) (i : Nat) (c : Node) (cs : List Node) :
    nodeOwnList elemSz elemAl nodeSem γt ptr i (c :: cs) =
      iprop((∃ v_i : LLBCVal, nodeOwnRel elemSz elemAl nodeSem γt c v_i ∗
          nodeSem.ownPlace γt (elemPlace ptr elemSz i) v_i) ∗
        nodeOwnList elemSz elemAl nodeSem γt ptr (i + 1) cs) := rfl

private theorem nodeShrList_cons (elemSz : Size) (elemAl : Align) (nodeSem : SemTyInterp T GF pc)
    (γt : LLBCThreadId) (q : Qp) (ptr : MrPtr) (i : Nat) (c : Node) (cs : List Node)
    (u_i : LLBCVal) (w_i : NodeShrWit) (ws : List (LLBCVal × NodeShrWit)) :
    nodeShrList elemSz elemAl nodeSem γt q ptr i (c :: cs) ((u_i, w_i) :: ws) =
      iprop((nodeShrRel elemSz elemAl nodeSem γt q c w_i u_i ∗
          nodeSem.shrPlace γt q (elemPlace ptr elemSz i) u_i) ∗
        nodeShrList elemSz elemAl nodeSem γt q ptr (i + 1) cs ws) := rfl

mutual
  private def nodeUnshareMaskAux (nodeSem : SemTyInterp T GF pc) :
      Node → NodeShrWit → LLBCVal → CoPset
    | .mk _ children, .mk ws, u => nodeSem.unshareMask u ∪ nodeUnshareMaskList nodeSem children ws
  private def nodeUnshareMaskList (nodeSem : SemTyInterp T GF pc) :
      List Node → List (LLBCVal × NodeShrWit) → CoPset
    | c :: cs, (u_i, w_i) :: ws =>
      nodeUnshareMaskAux nodeSem c w_i u_i ∪ nodeUnshareMaskList nodeSem cs ws
    | _, _ => ∅
end

mutual
  private theorem nodeUnshareMaskAux_sub (nodeSem : SemTyInterp T GF pc) :
      ∀ (n : Node) (w : NodeShrWit) (u : LLBCVal), nodeUnshareMaskAux nodeSem n w u ⊆ ↑syncN
    | .mk _ cs, .mk ws, u =>
      copset_subset_union (nodeSem.unshareMask_sub u) (nodeUnshareMaskList_sub nodeSem cs ws)
  private theorem nodeUnshareMaskList_sub (nodeSem : SemTyInterp T GF pc) :
      ∀ (cs : List Node) (ws : List (LLBCVal × NodeShrWit)), nodeUnshareMaskList nodeSem cs ws ⊆ ↑syncN
    | c :: cs, (u_i, w_i) :: ws =>
      copset_subset_union (nodeUnshareMaskAux_sub nodeSem c w_i u_i) (nodeUnshareMaskList_sub nodeSem cs ws)
    | [], _ | _ :: _, [] => LawfulSet.empty_subset
end

private theorem nodeSem_unshareMask_le (nodeSem : SemTyInterp T GF pc) :
    ∀ (n : Node) (w : NodeShrWit) (u : LLBCVal), nodeSem.unshareMask u ⊆ nodeUnshareMaskAux nodeSem n w u
  | .mk _ _, .mk _, _ => fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx)

mutual
  private theorem node_share_step (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hz : ∀ v, nodeSem.shareSteps v = 0 ∧ nodeSem.unshareSteps v = 0)
      (γt : LLBCThreadId) (E : CoPset) (hsub : ↑syncN ⊆ E) :
      ∀ (n : Node) (v u : LLBCVal) (F : CoPset), ShareRel v u →
        nodeOwnRel elemSz elemAl nodeSem γt n v ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> ∃ w : NodeShrWit, nodeShrRel elemSz elemAl nodeSem γt 1 n w u ∗ NaPool γt F
    | .mk val children, v, u, F, hsh => by
      unfold nodeOwnRel
      cases hex : extractNodeFields? v with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩
        have heq := extractNodeFields?_shareRel_left hex hsh
        subst heq; dsimp only
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          iintro ⟨⟨%hp, %hcs⟩, Hpool⟩; subst hcs
          imodintro; iexists (.mk []); unfold nodeShrRel; simp only [hex, hcap, ↓reduceIte]
          isplitr [Hpool]
          · isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, rfl, hp.2.2⟩ }; ipureintro; trivial
          · iexact Hpool
        · simp only [Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩, Hpool⟩
          imod (node_share_list elemSz elemAl nodeSem hz γt E hsub ptr 0 children F) $$
            [Hlist Hpool] with ⟨%ws, %hlen, Hshrs, Hpool'⟩
          · iframe Hlist Hpool
          imodintro; iexists (.mk ws); unfold nodeShrRel
          simp only [hex, Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]
          isplitr [Hpool']
          · isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hlen, hp.2.2⟩ }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hun Hshrs
          · iexact Hpool'

  private theorem node_share_list (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hz : ∀ v, nodeSem.shareSteps v = 0 ∧ nodeSem.unshareSteps v = 0)
      (γt : LLBCThreadId) (E : CoPset) (hsub : ↑syncN ⊆ E) (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node) (F : CoPset),
        nodeOwnList elemSz elemAl nodeSem γt ptr i cs ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> ∃ ws : List (LLBCVal × NodeShrWit),
            ⌜ws.length = cs.length⌝ ∗ nodeShrList elemSz elemAl nodeSem γt 1 ptr i cs ws ∗ NaPool γt F
    | _, [], F => by
      iintro ⟨_, Hpool⟩; imodintro; iexists []
      isplitr; · { ipureintro; rfl }; isplitr; · { unfold nodeShrList; itrivial }; iexact Hpool
    | i, c :: cs, F => by
      unfold nodeOwnList
      iintro ⟨⟨⟨%v_i, Hown_c, Hpl_c⟩, Hrest⟩, Hpool⟩
      icases prop_keep (nodeOwnRel_wf elemSz elemAl nodeSem γt c v_i) $$ Hown_c with ⟨%hwf, Hown_c⟩
      imod (nodeSem.share_keyed_zero γt (elemPlace ptr elemSz i) v_i E F hwf.2.1 hwf.2.2.1 (hz v_i).1) $$
        [Hpl_c Hpool] with ⟨%u_i, %hsh_i, Hspl_c, Hpool1⟩
      · iframe Hpl_c Hpool
      imod (node_share_step elemSz elemAl nodeSem hz γt E hsub c v_i u_i F hsh_i) $$
        [Hown_c Hpool1] with ⟨%w_i, Hshr_c, Hpool2⟩
      · iframe Hown_c Hpool1
      imod (node_share_list elemSz elemAl nodeSem hz γt E hsub ptr (i + 1) cs F) $$
        [Hrest Hpool2] with ⟨%ws, %hlen, Hshrs, Hpool3⟩
      · iframe Hrest Hpool2
      imodintro; iexists ((u_i, w_i) :: ws)
      isplitr; · ipureintro; simp [hlen]
      isplitr [Hpool3]
      · rw [nodeShrList_cons]; iframe Hshr_c Hspl_c Hshrs
      · iexact Hpool3
end

mutual
  private theorem node_unshare_step (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hz : ∀ v, nodeSem.shareSteps v = 0 ∧ nodeSem.unshareSteps v = 0)
      (γt : LLBCThreadId) (E : CoPset) :
      ∀ (n : Node) (w : NodeShrWit) (u v' : LLBCVal) (F : CoPset),
        nodeUnshareMaskAux nodeSem n w u ⊆ E → ShareRel v' u →
        nodeShrRel elemSz elemAl nodeSem γt 1 n w u ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> nodeOwnRel elemSz elemAl nodeSem γt n v' ∗ NaPool γt F
    | .mk val children, .mk ws, u, v', F, hmask, hsh => by
      unfold nodeShrRel
      cases hex : extractNodeFields? u with
      | none => iintro ⟨%hf, _⟩; cases hf
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩
        have heq := extractNodeFields?_shareRel_right hex hsh
        subst heq; dsimp only
        have hmask_cs : nodeUnshareMaskList nodeSem children ws ⊆ E := copset_union_sub_right hmask
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]
          iintro ⟨⟨%hp, %hcs, _⟩, Hpool⟩; subst hcs; imodintro; isplitr [Hpool]
          · unfold nodeOwnRel; simp only [hex, hcap, ↓reduceIte]
            isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.2⟩ }; ipureintro; trivial
          · iexact Hpool
        · simp only [Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩, Hpool⟩
          imod (node_unshare_list elemSz elemAl nodeSem hz γt E ptr 0 children ws F hmask_cs) $$
            [Hlist Hpool] with ⟨Howns, Hpool'⟩
          · iframe Hlist Hpool
          imodintro; isplitr [Hpool']
          · unfold nodeOwnRel; simp only [hex, Bool.eq_false_iff.mpr hcap, Bool.false_eq_true, ↓reduceIte]
            isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.2⟩ }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
            iframe Hun Howns
          · iexact Hpool'

  private theorem node_unshare_list (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hz : ∀ v, nodeSem.shareSteps v = 0 ∧ nodeSem.unshareSteps v = 0)
      (γt : LLBCThreadId) (E : CoPset) (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node) (ws : List (LLBCVal × NodeShrWit)) (F : CoPset),
        nodeUnshareMaskList nodeSem cs ws ⊆ E →
        nodeShrList elemSz elemAl nodeSem γt 1 ptr i cs ws ∗ NaPool γt F ⊢@{IProp GF}
          |={E}=> nodeOwnList elemSz elemAl nodeSem γt ptr i cs ∗ NaPool γt F
    | _, [], [], F, _ => by
      iintro ⟨_, Hpool⟩; imodintro; isplitr; · { unfold nodeOwnList; itrivial }; iexact Hpool
    | _, [], _ :: _, _, _ | _, _ :: _, [], _, _ => by
      unfold nodeShrList; iintro ⟨%hf, _⟩; cases hf
    | i, c :: cs, (u_i, w_i) :: ws, F, hmask => by
      unfold nodeUnshareMaskList at hmask
      have hm0 := copset_union_sub_left hmask
      have hms := copset_union_sub_right hmask
      have hm_sem : nodeSem.unshareMask u_i ⊆ E :=
        CoPset.subseteq_trans (nodeSem_unshareMask_le nodeSem c w_i u_i) hm0
      unfold nodeShrList
      iintro ⟨⟨⟨Hshr_c, Hspl_c⟩, Hrest⟩, Hpool⟩
      imod (nodeSem.unshare_keyed_zero γt (elemPlace ptr elemSz i) u_i E F hm_sem (hz u_i).2) $$
        [Hspl_c Hpool] with ⟨%v_i', %hsh_i, Hpl_c, Hpool1⟩
      · iframe Hspl_c Hpool
      imod (node_unshare_step elemSz elemAl nodeSem hz γt E c w_i u_i v_i' F hm0 hsh_i) $$
        [Hshr_c Hpool1] with ⟨Hown_c, Hpool2⟩
      · iframe Hshr_c Hpool1
      imod (node_unshare_list elemSz elemAl nodeSem hz γt E ptr (i + 1) cs ws F hms) $$
        [Hrest Hpool2] with ⟨Howns, Hpool3⟩
      · iframe Hrest Hpool2
      imodintro; isplitl [Hown_c Hpl_c Howns]
      · rw [nodeOwnList_cons]
        isplitl [Hown_c Hpl_c]
        · iexists v_i'; iframe Hown_c Hpl_c
        · iexact Howns
      · iexact Hpool3
end

/-- Recursive `Node` `HiTyRel` combinator over any `VecSemBridge` (zero Banach fixpoints or `▷`). -/
def nodeHiTyRelWithSem (elemSz : Size) (elemAl : Align)
    (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) : HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel
    Node NodeShrWit nodeSem br.zeroShareSteps br.noSafePtrs
    (nodeOwnRel elemSz elemAl nodeSem) (nodeShrRel elemSz elemAl nodeSem)
    (nodeOwnRel_wf elemSz elemAl nodeSem)
    (fun _γt _q n w u => by
      cases hex : extractNodeFields? u with
      | none => unfold nodeShrRel; cases n; cases w; simp [hex]; exact false_entails
      | some _ => iintro _; have hwf := extractNodeFields?_wf hex; ipureintro; exact ⟨hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩)
    (nodeShrRel_fractional_aux elemSz elemAl nodeSem)
    (nodeUnshareMaskAux nodeSem) (nodeUnshareMaskAux_sub nodeSem) (nodeSem_unshareMask_le nodeSem)
    (fun γt n v u E F hsub hsh => node_share_step elemSz elemAl nodeSem br.zeroShareSteps γt E hsub n v u F hsh)
    (fun γt n w u v' E F hmask hsh => node_unshare_step elemSz elemAl nodeSem br.zeroShareSteps γt E n w u v' F hmask hsh)

theorem nodeHiTyRelWithSem_hiPureDrop (elemSz : Size) (elemAl : Align)
    (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) :
    HiPureDrop (nodeHiTyRelWithSem (Eff := Eff) elemSz elemAl nodeSem br) :=
  ⟨fun _ => rfl⟩

mutual
  private theorem nodeOwnRel_send_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hs : IsSemSend nodeSem) (γt₁ γt₂ : LLBCThreadId) :
      ∀ (n : Node) (v : LLBCVal),
        nodeOwnRel elemSz elemAl nodeSem γt₁ n v ⊢@{IProp GF} nodeOwnRel elemSz elemAl nodeSem γt₂ n v
    | .mk val children, v => by
      unfold nodeOwnRel
      cases extractNodeFields? v with
      | none => exact .rfl
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩; dsimp only
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; exact .rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          isplitr; · ipureintro; exact hp
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
          isplitl [Hun]; · iexact Hun
          iapply nodeOwnList_send_aux elemSz elemAl nodeSem hs γt₁ γt₂ ptr 0 children $$ Hlist

  private theorem nodeOwnList_send_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hs : IsSemSend nodeSem) (γt₁ γt₂ : LLBCThreadId)
      (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node),
        nodeOwnList elemSz elemAl nodeSem γt₁ ptr i cs ⊢@{IProp GF}
          nodeOwnList elemSz elemAl nodeSem γt₂ ptr i cs
    | _, [] => .rfl
    | i, c :: cs => by
      unfold nodeOwnList
      iintro ⟨⟨%v_i, Hc, Hpl⟩, Hrest⟩
      isplitl [Hc Hpl]
      · iexists v_i
        isplitl [Hc]; · iapply nodeOwnRel_send_aux elemSz elemAl nodeSem hs γt₁ γt₂ c v_i $$ Hc
        · iapply hs.1 γt₁ γt₂ (elemPlace ptr elemSz i) v_i $$ Hpl
      · iapply nodeOwnList_send_aux elemSz elemAl nodeSem hs γt₁ γt₂ ptr (i + 1) cs $$ Hrest
end

theorem nodeHiTyRelWithSem_hiSend (elemSz : Size) (elemAl : Align)
    (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) :
    HiSend (nodeHiTyRelWithSem (Eff := Eff) elemSz elemAl nodeSem br) :=
  mkNoSafePtrHiTyRel_hiSend _ _ nodeSem br.zeroShareSteps br.noSafePtrs
    (nodeOwnRel elemSz elemAl nodeSem) (nodeShrRel elemSz elemAl nodeSem) _ _ _ _ _ _ _ _
    _ _ br.semSend (nodeOwnRel_send_aux elemSz elemAl nodeSem br.semSend)

mutual
  private theorem nodeShrRel_sync_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hs : IsSemSync nodeSem) (γt₁ γt₂ : LLBCThreadId) (q : Qp) :
      ∀ (n : Node) (w : NodeShrWit) (u : LLBCVal),
        nodeShrRel elemSz elemAl nodeSem γt₁ q n w u ⊢@{IProp GF}
          nodeShrRel elemSz elemAl nodeSem γt₂ q n w u
    | .mk val children, .mk ws, u => by
      unfold nodeShrRel
      cases extractNodeFields? u with
      | none => exact .rfl
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩; dsimp only
        by_cases hcap : cap == 0
        · simp only [hcap, ↓reduceIte]; exact .rfl
        · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hlist⟩
          isplitr; · ipureintro; exact hp
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · iexact Hi
          isplitl [Hun]; · iexact Hun
          iapply nodeShrList_sync_aux elemSz elemAl nodeSem hs γt₁ γt₂ q ptr 0 children ws $$ Hlist

  private theorem nodeShrList_sync_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (hs : IsSemSync nodeSem) (γt₁ γt₂ : LLBCThreadId)
      (q : Qp) (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node) (ws : List (LLBCVal × NodeShrWit)),
        nodeShrList elemSz elemAl nodeSem γt₁ q ptr i cs ws ⊢@{IProp GF}
          nodeShrList elemSz elemAl nodeSem γt₂ q ptr i cs ws
    | _, [], [] => .rfl
    | i, c :: cs, (u_i, w_i) :: ws => by
      unfold nodeShrList
      iintro ⟨⟨Hc, Hpl⟩, Hrest⟩
      isplitl [Hc Hpl]
      · isplitl [Hc]; · iapply nodeShrRel_sync_aux elemSz elemAl nodeSem hs γt₁ γt₂ q c w_i u_i $$ Hc
        · iapply hs γt₁ γt₂ q (elemPlace ptr elemSz i) u_i $$ Hpl
      · iapply nodeShrList_sync_aux elemSz elemAl nodeSem hs γt₁ γt₂ q ptr (i + 1) cs ws $$ Hrest
    | _, [], _ :: _ | _, _ :: _, [] => .rfl
end

mutual
  private theorem nodeShrRel_split_timeless_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) :
      ∀ (n : Node) (w : NodeShrWit) (u : LLBCVal),
        ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
          Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
          (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
          (∀ γt q, nodeShrRel elemSz elemAl nodeSem γt q n w u ⊣⊢@{IProp GF} Spine ∗ Core q)
    | .mk val children, .mk ws, u => by
      cases hex : extractNodeFields? u with
      | none =>
        exact split_timeless_false _ fun _ _ => by unfold nodeShrRel; simp [hex]
      | some fields =>
        rcases fields with ⟨i_val, ptr, cap, len⟩
        by_cases hcap : cap == 0
        · refine ⟨iprop(⌜(i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧
              ws.length = children.length ∧ len ≤ cap) ∧ (children = [] ∧ ws = [])⌝),
            fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
          unfold nodeShrRel; simp only [hex, hcap, ↓reduceIte]; isplit
          · iintro ⟨%h1, %h2⟩; isplitr; · { ipureintro; exact ⟨h1, h2⟩ }; itrivial
          · iintro ⟨%h, _⟩; isplitr; · { ipureintro; exact h.1 }; ipureintro; exact h.2
        · cases hprov : ptr.thin_pointer.provenance with
          | none =>
            refine split_timeless_false _ fun _ _ => ?_
            unfold nodeShrRel; simp only [hex, hcap, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨_, %id, %allocSz, %hal, _⟩; have h1 := hal.1; rw [hprov] at h1; cases h1
          | some prov =>
            rcases prov with ⟨id, ⟨⟩⟩
            let allocSz : Size := ⟨cap.toNat * elemSz.bytesNat⟩
            let off : Offset := ⟨children.length * elemSz.bytesNat⟩
            let uninitLen : Nat := (cap.toNat - children.length) * elemSz.bytesNat
            obtain ⟨S_l, C_l, hP_l, hF_l, hT_l, hEq_l⟩ :=
              nodeShrList_split_timeless_aux elemSz elemAl nodeSem br ptr 0 children ws
            let cond : Prop :=
              (i_val = val.val ∧ VecHeaderPure T elemAl ptr cap len children.length ∧
                ws.length = children.length ∧ len ≤ cap) ∧
              allocSz.bytes ≤ vecIsizeMax - (elemAl.bytes - 1) ∧
              SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true
            refine ⟨iprop(⌜cond⌝ ∗ alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz elemAl ∗ S_l),
              fun q => iprop(liveSlicePtsUninit (T := T) id off (.own q) uninitLen ∗ C_l q),
              inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
            unfold nodeShrRel; simp only [hex, hcap, Bool.false_eq_true, ↓reduceIte]; isplit
            · iintro ⟨%hp, %id', %allocSz', %hal, #Hi, Hun, Hlist⟩
              have hid : id = id' := by have h := hal.1; rw [hprov] at h; cases h; rfl
              subst hid
              have hasz : allocSz = allocSz' := by
                cases allocSz' with | mk r => have h : r = cap.toNat * elemSz.bytesNat := hal.2.1; subst h; rfl
              subst hasz
              icases (hEq_l γt q).mp $$ Hlist with ⟨#HS, HC⟩
              isplitl [Hi]; · { isplitr; · { ipureintro; exact ⟨hp, hal.2.2.1, hal.2.2.2⟩ }; iframe Hi HS }
              · iframe Hun HC
            · iintro ⟨⟨%hc, #Hi, #HS⟩, Hun, HC⟩
              isplitr; · ipureintro; exact hc.1
              iexists id, allocSz; isplitr; · { ipureintro; exact ⟨hprov, rfl, hc.2.1, hc.2.2⟩ }
              isplitr
              · iexact Hi
              · isplitl [Hun]
                · iexact Hun
                · iapply (hEq_l γt q).mpr; iframe HS HC

  private theorem nodeShrList_split_timeless_aux (elemSz : Size) (elemAl : Align)
      (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) (ptr : MrPtr) :
      ∀ (i : Nat) (cs : List Node) (ws : List (LLBCVal × NodeShrWit)),
        ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
          Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
          (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
          (∀ γt q, nodeShrList elemSz elemAl nodeSem γt q ptr i cs ws ⊣⊢@{IProp GF} Spine ∗ Core q)
    | _, [], [] =>
      ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
        fun _ _ => BI.emp_sep.symm⟩
    | i, c :: cs, (u_i, w_i) :: ws => by
      obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := nodeShrRel_split_timeless_aux elemSz elemAl nodeSem br c w_i u_i
      obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := br.shrPlace_split_timeless (elemPlace ptr elemSz i) u_i
      obtain ⟨S3, C3, hP3, hF3, hT3, hEq3⟩ := nodeShrList_split_timeless_aux elemSz elemAl nodeSem br ptr (i + 1) cs ws
      refine ⟨iprop(S1 ∗ S2 ∗ S3), fun q => iprop(C1 q ∗ C2 q ∗ C3 q),
        inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
      unfold nodeShrList; dsimp only; isplit
      · iintro ⟨⟨H1, H2⟩, H3⟩
        icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
        icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
        icases (hEq3 γt q).mp $$ H3 with ⟨#HS3, HC3⟩
        isplitl []
        · iframe HS1 HS2 HS3
        · iframe HC1 HC2 HC3
      · iintro ⟨⟨HS1, HS2, HS3⟩, ⟨HC1, HC2, HC3⟩⟩
        isplitl [HS1 HC1 HS2 HC2]
        · isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
          · iapply (hEq2 γt q).mpr; iframe HS2 HC2
        · iapply (hEq3 γt q).mpr; iframe HS3 HC3
    | _, [], _ :: _ | _, _ :: _, [] =>
      split_timeless_false _ fun _ _ => by unfold nodeShrList; exact .rfl
end

theorem nodeHiTyRelWithSem_hiSync (elemSz : Size) (elemAl : Align)
    (nodeSem : SemTyInterp T GF pc) (br : VecSemBridge pc nodeSem) :
    HiSync (nodeHiTyRelWithSem (Eff := Eff) elemSz elemAl nodeSem br) where
  sem_sync := br.semSync
  shrRel_sync γt₁ γt₂ q n w u :=
    nodeShrRel_sync_aux elemSz elemAl nodeSem br.semSync γt₁ γt₂ q n w u
  shrRel_split_timeless := nodeShrRel_split_timeless_aux elemSz elemAl nodeSem br
  shrPlace_split_timeless := br.shrPlace_split_timeless

end NodeCombinatorSection

section NodeX86_64Instances

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Canonical `X86_64` `HiTyRel` for recursive `struct Node { val: i32, children: Vec<Node> }`. -/
def nodeHiTyRel_x86_64 {pc : ProgCtx X86_64} : HiTyRel X86_64 GF Eff pc :=
  nodeHiTyRelWithSem (Size.fromBytesConst 32) ⟨3⟩
    (nodeSemTyInterp_x86_64 pc) (nodeSemBridge_x86_64 pc)

instance instHiPureDropNodeX86_64 {pc : ProgCtx X86_64} :
    HiPureDrop (nodeHiTyRel_x86_64 (GF := GF) (Eff := Eff) (pc := pc)) :=
  nodeHiTyRelWithSem_hiPureDrop _ _ _ (nodeSemBridge_x86_64 pc)

instance instHiSendNodeX86_64 {pc : ProgCtx X86_64} :
    HiSend (nodeHiTyRel_x86_64 (GF := GF) (Eff := Eff) (pc := pc)) :=
  nodeHiTyRelWithSem_hiSend _ _ _ (nodeSemBridge_x86_64 pc)

instance instHiSyncNodeX86_64 {pc : ProgCtx X86_64} :
    HiSync (nodeHiTyRel_x86_64 (GF := GF) (Eff := Eff) (pc := pc)) :=
  nodeHiTyRelWithSem_hiSync _ _ _ (nodeSemBridge_x86_64 pc)

end NodeX86_64Instances

end RecursiveNodeProofOfConcept

end Aeneas.Stdlib
