import Proofs.LLBC.ValOwnLaws
import Proofs.LLBC.LivePlaceDst

/-!
# LLBC Ownership Views for Dynamically Sized Pointees (`LLBC/ValOwnDst.lean`)

Derived LLBC-level ownership views outside the Banach fixpoint (`ValOwnFix.lean`) for
dynamically sized pointees (`[T]` slices and `dyn Trait` objects):

1. **Section 1 — Slice Views**:
   - `sliceElemPlace`: canonical element place coinciding with `ValOwnFix`'s array element
     places (`placeOffset p ⟨i * elemSz.raw⟩`) and `PlaceWP.lplace_index_slice`.
   - `ownSlicePlace` / `shrSlicePlace`: owned and fractional shared slice place views,
     carrying place alignment, element alignment, non-null base address, and `usize`-representable
     length (even for dangling empty slices).
   - `Fractional` / `AsFractional` instances, `shrSlicePlace_split` / `_combine`,
     `ownSlicePlace_elem_acc` / `shrSlicePlace_elem_acc`, `ownSlicePlace_len` / `shrSlicePlace_len`.
   - Unsizing coercion `&[T; N] → &[T]` (`shrValPlace_array_to_shrSlicePlace`,
     `ownValPlace_array_to_ownSlicePlace`, and reverse directions). Note that the one-way
     `*_array_to_*SlicePlace` coercions drop `place_meta`; use the `*_iff_*` versions for
     round trips.
   - Pure-scalar and empty/ZST bridges to `live_typed_slice_pts`, plus glue accessors for
     slice indexing (`shrSlicePlace_ptr_inbounds_acc`, `shrSlicePlace_index_facts`), length
     (`shrSlicePlace_len_usize`), and argument `val_valid` (`shrSlicePlace_val_valid`).

2. **Section 2 — Trait-Object Views**:
   - `ownDynPlace` / `shrDynPlace`: owned and fractional shared `dyn Trait` place views
     parameterized by `traitName : TraitName`, `vtName : VTableName`, and `implPty : PolyTyId`,
     mirroring `live_trait_object_pts`. Method coherence (`vtable.methods` implementing
     `traitName` for `implPty`) is deliberately NOT encoded here; it is supplied at dispatch
     time by a separate persistent method-spec predicate.
   - Unsizing coercion `&T → &dyn Trait` (`shrValPlace_to_shrDynPlace`,
     `ownValPlace_to_ownDynPlace`), `Fractional` / `AsFractional` instances,
     concrete opening/closing (`shrDynPlace_to_concrete`, `ownDynPlace_to_concrete`),
     vtable/argument `val_valid` extractors (`shrDynPlace_vtable_valid`, `shrDynPlace_val_valid`),
     and bridges to `live_trait_object_pts` for freeze sized pure-scalar and plain-struct
     concrete types.

3. **Section 3 — Non-Vacuity**:
   - Concrete witnesses inhabiting `[u64; 3] → [u64]`, `live_place_pts → shrSlicePlace`,
     and `ConstVal(u64) → dyn Eval` views over a populated `LayoutOracle`.

## Non-Goals and Scope Boundaries
- `ValOwnFix` defines `.Slice` and `.DynTrait` pointees as `False`, so `ownVal` / `shrVal` of
  any `&[T]` or `&dyn Trait` value is `False`; function specs must state `ownSlicePlace` /
  `shrSlicePlace` / `ownDynPlace` / `shrDynPlace` directly rather than going through `ownVal`.
- `&mut [T]` via the `.Ref .Mutable` `ValOwnFix` path, `Box<[T]>`, and `Box<dyn Trait>` are
  unsupported here.
- Slice elements and concrete `dyn` payloads are resolved with `allowPointeeOnly = false`.
-/

namespace LLBC

local stepindex Nat

open Iris Iris.BI Iris.ProofMode Specr MiniRust MiniRust.Poly MiniRust.Iris

/-! ## Section 1: Slice Views (`sliceElemPlace`, `ownSlicePlace`, `shrSlicePlace`) -/

section SliceViews

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Place of element `i` within an array or slice at `p` whose element size is `elemSz`. -/
def sliceElemPlace (p : MrPlace) (elemSz : Size) (i : Nat) : MrPlace :=
  placeOffset p ⟨i * elemSz.raw⟩

theorem sliceElemPlace_eq_placeOffset (p : MrPlace) (elemSz : Size) (i : Nat) :
    sliceElemPlace p elemSz i = placeOffset p ⟨i * elemSz.raw⟩ := rfl

@[simp] theorem sliceElemPlace_aligned (p : MrPlace) (elemSz : Size) (i : Nat) :
    (sliceElemPlace p elemSz i).aligned = p.aligned := rfl

@[simp] theorem sliceElemPlace_metadata (p : MrPlace) (elemSz : Size) (i : Nat) :
    (sliceElemPlace p elemSz i).ptr.metadata = none := rfl

@[simp] theorem sliceElemPlace_provenance (p : MrPlace) (elemSz : Size) (i : Nat) :
    (sliceElemPlace p elemSz i).ptr.thin_pointer.provenance = p.ptr.thin_pointer.provenance := rfl

@[simp] theorem sliceElemPlace_addr (p : MrPlace) (elemSz : Size) (i : Nat) :
    (sliceElemPlace p elemSz i).ptr.thin_pointer.addr =
      p.ptr.thin_pointer.addr + (⟨i * elemSz.raw⟩ : Offset).bytes := rfl

@[simp] theorem sliceElemPlace_widen (p : MrPlace)
    (meta? : Option (PointerMeta (BasicProvenance Unit))) (elemSz : Size) (i : Nat) :
    sliceElemPlace { p with ptr := p.ptr.thin_pointer.widen meta? } elemSz i =
      sliceElemPlace p elemSz i := by
  simp [sliceElemPlace, placeOffset, ThinPointer.widen]

theorem sliceElemPlace_zero (p : MrPlace) (elemSz : Size) :
    sliceElemPlace p elemSz 0 = placeOffset p Size.ZERO := by
  simp [sliceElemPlace, Size.ZERO]

theorem sliceElemPlace_zst (p : MrPlace) {elemSz : Size} (hz : elemSz.bytesNat = 0) (i : Nat) :
    sliceElemPlace p elemSz i = placeOffset p Size.ZERO := by
  have hraw : elemSz.raw = 0 := hz
  simp [sliceElemPlace, hraw, Size.ZERO]

/-- `sliceElemPlace root elemSz i` coincides with the element place produced by
    `PlaceWP.lplace_index_slice` at `index = Int.ofNat i`. -/
theorem sliceElemPlace_eq_index_slice_place (root : MrPlace) (elemSz : Size) (i : Nat) :
    sliceElemPlace root elemSz i =
      { root with
        ptr := ({ addr := root.ptr.thin_pointer.addr + elemSz.bytes * Int.ofNat i,
                  provenance := root.ptr.thin_pointer.provenance } : MrThinPtr).widen none } := by
  simp only [sliceElemPlace, placeOffset, Size.bytes, Int.ofNat_eq_natCast]
  congr 3
  rw [Nat.mul_comm, Int.natCast_mul]

/-- `sliceElemPlace root elemSz index.toNat` coincides with the element place produced by
    `PlaceWP.lplace_index_slice` for any non-negative `index : Int`. -/
theorem sliceElemPlace_toNat_eq_index_slice_place (root : MrPlace) (elemSz : Size)
    {index : Int} (hnn : 0 ≤ index) :
    sliceElemPlace root elemSz index.toNat =
      { root with
        ptr := ({ addr := root.ptr.thin_pointer.addr + elemSz.bytes * index,
                  provenance := root.ptr.thin_pointer.provenance } : MrThinPtr).widen none } := by
  rw [sliceElemPlace_eq_index_slice_place, Int.ofNat_eq_natCast, Int.toNat_of_nonneg hnn]

/-- Derived owned slice place view for `[T]` at wide place `p` with element type `elem`
    (resolved with `allowPointeeOnly = false`). Even for empty slices (`vs = []`), records
    `p.aligned = true`, element alignment, non-nullness of `p.ptr.thin_pointer.addr`, and
    `usize`-representability of `vs.length`. Note that `ValOwnFix` makes `.Slice` pointees `False`,
    so `ownVal` of `&[T]` is `False` and specs must use `ownSlicePlace` directly. -/
noncomputable def ownSlicePlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) : IProp GF :=
  iprop(∃ rty sz al,
    ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
      p.aligned = true ∧
      al.isAligned p.ptr.thin_pointer.addr = true ∧
      p.ptr.thin_pointer.addr ≠ 0 ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
    [∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p sz i) elem v)

/-- Derived fractional shared slice place view for `[T]` at wide place `p` with element type `elem`
    (resolved with `allowPointeeOnly = false`). Even for empty slices (`vs = []`), records
    `p.aligned = true`, element alignment, non-nullness of `p.ptr.thin_pointer.addr`, and
    `usize`-representability of `vs.length`. Note that `ValOwnFix` makes `.Slice` pointees `False`,
    so `shrVal` of `&[T]` is `False` and specs must use `shrSlicePlace` directly. -/
noncomputable def shrSlicePlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) : IProp GF :=
  iprop(∃ rty sz al,
    ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
      p.aligned = true ∧
      al.isAligned p.ptr.thin_pointer.addr = true ∧
      p.ptr.thin_pointer.addr ≠ 0 ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
    [∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p sz i) elem v)

/-! ### Metadata, Length, Fractionality, and Element Accessors -/

theorem ownSlicePlace_meta (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      (∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝) ∗
      ownSlicePlace κ γt p elem vs := by
  unfold ownSlicePlace
  iintro ⟨%rty, %sz, %al, %hp, Helems⟩
  isplitr [Helems]
  · iexists rty, sz, al; ipureintro; exact hp
  · iexists rty, sz, al; isplitr; · ipureintro; exact hp
    iexact Helems

theorem shrSlicePlace_meta (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      (∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝) ∗
      shrSlicePlace κ γt q p elem vs := by
  unfold shrSlicePlace
  iintro ⟨%rty, %sz, %al, %hp, Helems⟩
  isplitr [Helems]
  · iexists rty, sz, al; ipureintro; exact hp
  · iexists rty, sz, al; isplitr; · ipureintro; exact hp
    iexact Helems

theorem ownSlicePlace_len (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length))⌝ ∗
      ownSlicePlace κ γt p elem vs := by
  iintro Hs
  icases ownSlicePlace_meta κ γt p elem vs $$ Hs with ⟨⟨%rty, %sz, %al, %hp⟩, Hs'⟩
  isplitr; · ipureintro; exact hp.2.2.1
  iexact Hs'

theorem shrSlicePlace_len (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length))⌝ ∗
      shrSlicePlace κ γt q p elem vs := by
  iintro Hs
  icases shrSlicePlace_meta κ γt q p elem vs $$ Hs with ⟨⟨%rty, %sz, %al, %hp⟩, Hs'⟩
  isplitr; · ipureintro; exact hp.2.2.1
  iexact Hs'

/-- Extract both element-count metadata and `usize`-representability of `vs.length` from
    `ownSlicePlace` (for `ExprOpsWP.lval_getMetadata`). -/
theorem ownSlicePlace_len_usize (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
      ownSlicePlace κ γt p elem vs := by
  iintro Hs
  icases ownSlicePlace_meta κ γt p elem vs $$ Hs with ⟨⟨%rty, %sz, %al, %hp⟩, Hs'⟩
  isplitr; · ipureintro; exact ⟨hp.2.2.1, hp.2.2.2.2.2.2⟩
  iexact Hs'

/-- Extract both element-count metadata and `usize`-representability of `vs.length` from
    `shrSlicePlace` (for `ExprOpsWP.lval_getMetadata`, e.g. `xs.len()` in `slice_sum`). -/
theorem shrSlicePlace_len_usize (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
      shrSlicePlace κ γt q p elem vs := by
  iintro Hs
  icases shrSlicePlace_meta κ γt q p elem vs $$ Hs with ⟨⟨%rty, %sz, %al, %hp⟩, Hs'⟩
  isplitr; · ipureintro; exact ⟨hp.2.2.1, hp.2.2.2.2.2.2⟩
  iexact Hs'

private theorem fractional_bigSepL_shrValPlace
    (hSemWf : SemCtxPredsWf sem) (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) (sz : Size) :
    ∀ (k : Nat) (vs : List LLBCVal),
      Fractional (PROP := IProp GF)
        (fun q => [∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p sz (k + i)) elem v)
  | _, [] => by
    constructor; intro _ _
    simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, v :: vs => by
    have hf_head := shrValPlace_fractional hSemWf κ γt (sliceElemPlace p sz (k + 0)) elem v
    have hf_tail := fractional_bigSepL_shrValPlace hSemWf κ γt p elem sz (k + 1) vs
    have hcomm : (fun q => ([∗list] i ↦ w ∈ vs,
          shrValPlace κ γt q (sliceElemPlace p sz (k + (i + 1))) elem w : IProp GF)) =
        (fun q => ([∗list] i ↦ w ∈ vs,
          shrValPlace κ γt q (sliceElemPlace p sz (k + 1 + i)) elem w : IProp GF)) := by
      funext q
      apply BigSepL.bigSepL_eq
      intro i w _
      rw [show k + (i + 1) = k + 1 + i by omega]
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    rw [congrFun hcomm (q₁ + q₂), congrFun hcomm q₁, congrFun hcomm q₂]
    isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf_head.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf_tail.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]
      · iframe Hh1 Ht1
      · iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf_head.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tail.fractional q₁ q₂).mpr; iframe Ht1 Ht2

/-- `Persistent`-free fractional splitting and recombination for `shrSlicePlace`. -/
theorem shrSlicePlace_split (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) :
    shrSlicePlace κ γt (q₁ + q₂) p elem vs ⊣⊢@{IProp GF}
      shrSlicePlace κ γt q₁ p elem vs ∗ shrSlicePlace κ γt q₂ p elem vs := by
  have hzero : ∀ (sz : Size) (q : Qp),
      (([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p sz i) elem v) : IProp GF) =
      ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p sz (0 + i)) elem v) := by
    intro sz q; apply BigSepL.bigSepL_eq; intro i v _; simp
  isplit
  · unfold shrSlicePlace
    iintro ⟨%rty, %sz, %al, %hp, Helems⟩
    have hf := fractional_bigSepL_shrValPlace hSemWf κ γt p elem sz 0 vs
    have hsplit : ([∗list] i ↦ v ∈ vs, shrValPlace κ γt (q₁ + q₂) (sliceElemPlace p sz i) elem v) ⊣⊢@{IProp GF}
        ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q₁ (sliceElemPlace p sz i) elem v) ∗
        ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q₂ (sliceElemPlace p sz i) elem v) := by
      rw [hzero sz (q₁ + q₂), hzero sz q₁, hzero sz q₂]
      exact hf.fractional q₁ q₂
    icases hsplit.mp $$ Helems with ⟨H1, H2⟩
    isplitl [H1]
    · iexists rty, sz, al; isplitr; · ipureintro; exact hp
      iexact H1
    · iexists rty, sz, al; isplitr; · ipureintro; exact hp
      iexact H2
  · unfold shrSlicePlace
    iintro ⟨⟨%rty₁, %sz₁, %al₁, %hp₁, H1⟩, ⟨%rty₂, %sz₂, %al₂, %hp₂, H2⟩⟩
    have hrty : rty₁ = rty₂ := by
      have h := hp₁.1.symm.trans hp₂.1; exact Except.ok.inj h
    subst hrty
    have hlay : sz₁ = sz₂ ∧ al₁ = al₂ := by
      have h := hp₁.2.1.symm.trans hp₂.2.1
      cases Option.some.inj h; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hlay
    have hf := fractional_bigSepL_shrValPlace hSemWf κ γt p elem sz₁ 0 vs
    have hsplit : ([∗list] i ↦ v ∈ vs, shrValPlace κ γt (q₁ + q₂) (sliceElemPlace p sz₁ i) elem v) ⊣⊢@{IProp GF}
        ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q₁ (sliceElemPlace p sz₁ i) elem v) ∗
        ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q₂ (sliceElemPlace p sz₁ i) elem v) := by
      rw [hzero sz₁ (q₁ + q₂), hzero sz₁ q₁, hzero sz₁ q₂]
      exact hf.fractional q₁ q₂
    iexists rty₁, sz₁, al₁
    isplitr; · ipureintro; exact hp₁
    iapply hsplit.mpr
    iframe H1 H2

theorem shrSlicePlace_combine (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) :
    shrSlicePlace κ γt q₁ p elem vs ∗ shrSlicePlace κ γt q₂ p elem vs ⊢@{IProp GF}
      shrSlicePlace κ γt (q₁ + q₂) p elem vs :=
  (shrSlicePlace_split hSemWf κ γt q₁ q₂ p elem vs).2

instance instFractionalShrSlicePlace [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => shrSlicePlace κ γt q p elem vs) where
  fractional q₁ q₂ := shrSlicePlace_split hSemWf.wf κ γt q₁ q₂ p elem vs

instance instAsFractionalShrSlicePlace {ioΦ ioq} [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) (vs : List LLBCVal) :
    AsFractional (PROP := IProp GF) (shrSlicePlace κ γt q p elem vs) ioΦ
      (fun r => shrSlicePlace κ γt r p elem vs) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := ⟨fun q₁ q₂ => shrSlicePlace_split hSemWf.wf κ γt q₁ q₂ p elem vs⟩

/-- Existential element write accessor for `ownSlicePlace` at index `i < vs.length`. -/
theorem ownSlicePlace_elem_acc_ex (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) {i : Nat} (hi : i < vs.length) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      ∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
        ownValPlace κ γt (sliceElemPlace p sz i) elem (vs[i]'hi) ∗
        (∀ v' : LLBCVal,
          ownValPlace κ γt (sliceElemPlace p sz i) elem v' -∗
          ownSlicePlace κ γt p elem (vs.set i v')) := by
  have hget : vs[i]? = some (vs[i]'hi) := List.getElem?_eq_getElem hi
  unfold ownSlicePlace
  iintro ⟨%rty, %sz, %al, %hp, Helems⟩
  icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hget) $$ Helems with ⟨Hi, Hclose⟩
  iexists rty, sz, al
  isplitr; · ipureintro; exact hp
  isplitl [Hi]; · iexact Hi
  iintro %v' Hv'
  iexists rty, sz, al
  isplitr
  · ipureintro
    refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, ?_⟩
    · simpa [List.length_set] using hp.2.2.1
    · simpa [List.length_set] using hp.2.2.2.2.2.2
  · iapply Hclose; iexact Hv'

/-- Element write accessor for `ownSlicePlace` at index `i < vs.length` when element layout is known. -/
theorem ownSlicePlace_elem_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    {i : Nat} (hi : i < vs.length) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      ownValPlace κ γt (sliceElemPlace p sz i) elem (vs[i]'hi) ∗
      (∀ v' : LLBCVal,
        ownValPlace κ γt (sliceElemPlace p sz i) elem v' -∗
        ownSlicePlace κ γt p elem (vs.set i v')) := by
  iintro Hs
  icases ownSlicePlace_elem_acc_ex κ γt p elem vs hi $$ Hs with
    ⟨%rty', %sz', %al', ⟨%hres', %hlay', _⟩, Hi, Hclose⟩
  have hr : rty' = rty := Except.ok.inj (hres'.symm.trans hres)
  subst hr
  have hl : sz' = sz := by
    have h := Option.some.inj (hlay'.symm.trans hlay)
    cases h; rfl
  subst hl
  iframe Hi Hclose

/-- Existential element read accessor for `shrSlicePlace` at index `i < vs.length`. -/
theorem shrSlicePlace_elem_acc_ex (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal) {i : Nat} (hi : i < vs.length) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      ∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true⌝ ∗
        shrValPlace κ γt q (sliceElemPlace p sz i) elem (vs[i]'hi) ∗
        (shrValPlace κ γt q (sliceElemPlace p sz i) elem (vs[i]'hi) -∗
          shrSlicePlace κ γt q p elem vs) := by
  have hget : vs[i]? = some (vs[i]'hi) := List.getElem?_eq_getElem hi
  unfold shrSlicePlace
  iintro ⟨%rty, %sz, %al, %hp, Helems⟩
  icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hget) $$ Helems with ⟨Hi, Hclose⟩
  iexists rty, sz, al
  isplitr; · ipureintro; exact hp
  isplitl [Hi]; · iexact Hi
  iintro Hi'
  iexists rty, sz, al
  isplitr; · ipureintro; exact hp
  let vi := vs[i]'hi
  ihave Helems' := Hclose $$ %vi Hi'
  iapply (show ([∗list] k ↦ z ∈ vs.set i vi, shrValPlace κ γt q (sliceElemPlace p sz k) elem z) ⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p sz i) elem v) from by
    rw [List.set_getElem_self hi])
  iexact Helems'

/-- Element read accessor for `shrSlicePlace` at index `i < vs.length` when element layout is known. -/
theorem shrSlicePlace_elem_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) (vs : List LLBCVal)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    {i : Nat} (hi : i < vs.length) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      shrValPlace κ γt q (sliceElemPlace p sz i) elem (vs[i]'hi) ∗
      (shrValPlace κ γt q (sliceElemPlace p sz i) elem (vs[i]'hi) -∗
        shrSlicePlace κ γt q p elem vs) := by
  iintro Hs
  icases shrSlicePlace_elem_acc_ex κ γt q p elem vs hi $$ Hs with
    ⟨%rty', %sz', %al', ⟨%hres', %hlay', _⟩, Hi, Hclose⟩
  have hr : rty' = rty := Except.ok.inj (hres'.symm.trans hres)
  subst hr
  have hl : sz' = sz := by
    have h := Option.some.inj (hlay'.symm.trans hlay)
    cases h; rfl
  subst hl
  iframe Hi Hclose

/-! ### Local Array Unfoldings and `&[T; N] → &[T]` Unsizing Coercions -/

private theorem evalOwnPlaceArrayElems_eq_bigSepL
    (κ : InstCtx T GF pc sem) (elem : PolyTyId) (p : MrPlace) (elemSz : Size)
    (γt : LLBCThreadId) :
    ∀ (k : Nat) (vs : List LLBCVal),
      evalOwnPlaceArrayElems κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) p elemSz k γt vs 64 ⊣⊢@{IProp GF}
        [∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz (k + i)) elem v
  | _, [] => by
    unfold evalOwnPlaceArrayElems
    rw [BigSepL.bigSepL_nil.to_eq]
    exact .rfl
  | k, v :: vs => by
    rw [evalOwnPlaceArrayElems.eq_2, BigSepL.bigSepL_cons.to_eq]
    have hhead : evalOwnPlace κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) γt
          (placeOffset p ⟨k * elemSz.raw⟩) v 64 =
        ownValPlace κ γt (sliceElemPlace p elemSz (k + 0)) elem v := by
      rw [← evalTyAppPreds_ownPlace]
      rfl
    have ih := evalOwnPlaceArrayElems_eq_bigSepL κ elem p elemSz γt (k + 1) vs
    have htail : ([∗list] i ↦ w ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz (k + 1 + i)) elem w : IProp GF) =
        ([∗list] i ↦ w ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz (k + (i + 1))) elem w) := by
      apply BigSepL.bigSepL_eq
      intro i w _
      rw [show k + 1 + i = k + (i + 1) by omega]
    rw [hhead]
    isplit
    · iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
      rw [← htail]; iapply ih.mp; iexact Ht
    · iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
      iapply ih.mpr; rw [htail]; iexact Ht

private theorem evalShrPlaceArrayElems_eq_bigSepL
    (κ : InstCtx T GF pc sem) (elem : PolyTyId) (p : MrPlace) (elemSz : Size)
    (γt : LLBCThreadId) (q : Qp) :
    ∀ (k : Nat) (vs : List LLBCVal),
      evalShrPlaceArrayElems κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) q p elemSz k γt vs 64 ⊣⊢@{IProp GF}
        [∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz (k + i)) elem v
  | _, [] => by
    unfold evalShrPlaceArrayElems
    rw [BigSepL.bigSepL_nil.to_eq]
    exact .rfl
  | k, v :: vs => by
    rw [evalShrPlaceArrayElems.eq_2, BigSepL.bigSepL_cons.to_eq]
    have hhead : evalShrPlace κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) γt q
          (placeOffset p ⟨k * elemSz.raw⟩) v 64 =
        shrValPlace κ γt q (sliceElemPlace p elemSz (k + 0)) elem v := by
      rw [← evalTyAppPreds_shrPlace]
      rfl
    have ih := evalShrPlaceArrayElems_eq_bigSepL κ elem p elemSz γt q (k + 1) vs
    have htail : ([∗list] i ↦ w ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz (k + 1 + i)) elem w : IProp GF) =
        ([∗list] i ↦ w ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz (k + (i + 1))) elem w) := by
      apply BigSepL.bigSepL_eq
      intro i w _
      rw [show k + 1 + i = k + (i + 1) by omega]
    rw [hhead]
    isplit
    · iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
      rw [← htail]; iapply ih.mp; iexact Ht
    · iintro ⟨Hh, Ht⟩; isplitl [Hh]; · iexact Hh
      iapply ih.mpr; rw [htail]; iexact Ht

/-- Local array unfolding lemma for `ownValPlace` (`evalTyAppPreds_unfold` → `evalOwnPlacePoly`). -/
theorem ownValPlace_array_iff (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {rty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : κ.resolvePoly? arrPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) :
    ownValPlace κ γt p arrPty (.array vs) ⊣⊢@{IProp GF}
      ⌜vs.length = mCount.toNat⌝ ∗
      (∃ id off, place_meta T p rty.ty id off ∗
        [∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz i) elem v) := by
  have hres1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ arrPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ arrPty false 64).trans hres
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  have hElemApp : TyApp.poly elem ((List.range κ.tyArgs.length).map .base) κ.constArgs
      ((List.range κ.traitArgs.length).map .clause) = TyApp.ofPoly κ elem := rfl
  have hunfold : ownValPlace κ γt p arrPty (.array vs) =
      if (vs.length == mCount.toNat) = true then
        iprop(∃ id off, place_meta T p rty.ty id off ∗
          evalOwnPlaceArrayElems κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) p elemSz 0 γt vs 64)
      else iprop(⌜False⌝) := by
    unfold ownValPlace TyApp.ofPoly
    unfold TyApp.ofPoly at hres1
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres1, hrl, htrs, hgp, harr, hlay, hElemApp]
  rw [hunfold]
  have heq_elems := evalOwnPlaceArrayElems_eq_bigSepL κ elem p elemSz γt 0 vs
  have hzero : ([∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz (0 + i)) elem v : IProp GF) =
      ([∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz i) elem v) := by
    apply BigSepL.bigSepL_eq; intro i v _; simp
  rw [hzero] at heq_elems
  by_cases hlen : vs.length = mCount.toNat
  · have hbt : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen
    simp only [hbt, ↓reduceIte]
    isplit
    · iintro ⟨%id, %off, Hm, Helems⟩
      isplitr; · { ipureintro; exact hlen }
      iexists id, off; isplitl [Hm]; · iexact Hm
      iapply heq_elems.mp; iexact Helems
    · iintro ⟨_, %id, %off, Hm, Helems⟩
      iexists id, off; isplitl [Hm]; · iexact Hm
      iapply heq_elems.mpr; iexact Helems
  · have hbf : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%hlen', _⟩; exact False.elim (hlen hlen')

/-- Local array unfolding lemma for `shrValPlace` (`evalTyAppPreds_unfold` → `evalShrPlacePoly`). -/
theorem shrValPlace_array_iff (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {rty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {mElem : Ty} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres : κ.resolvePoly? arrPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (harr : rty.ty = .Array mElem mCount)
    (hlay : mElem.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal) :
    shrValPlace κ γt q p arrPty (.array vs) ⊣⊢@{IProp GF}
      ⌜vs.length = mCount.toNat⌝ ∗
      (∃ id off, place_meta T p rty.ty id off) ∗
      ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz i) elem v) := by
  have hres1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ arrPty) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ arrPty false 64).trans hres
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  have hElemApp : TyApp.poly elem ((List.range κ.tyArgs.length).map .base) κ.constArgs
      ((List.range κ.traitArgs.length).map .clause) = TyApp.ofPoly κ elem := rfl
  have hunfold : shrValPlace κ γt q p arrPty (.array vs) =
      if (vs.length == mCount.toNat) = true then
        iprop(∃ id off, place_meta T p rty.ty id off ∗
          evalShrPlaceArrayElems κ (evalTyAppPreds κ) (TyApp.ofPoly κ elem) q p elemSz 0 γt vs 64)
      else iprop(⌜False⌝) := by
    unfold shrValPlace TyApp.ofPoly
    unfold TyApp.ofPoly at hres1
    rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
    simp only [TyApp.polyWith_true, hres1, hrl, htrs, hgp, harr, hlay, hElemApp]
  rw [hunfold]
  have heq_elems := evalShrPlaceArrayElems_eq_bigSepL κ elem p elemSz γt q 0 vs
  have hzero : ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz (0 + i)) elem v : IProp GF) =
      ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz i) elem v) := by
    apply BigSepL.bigSepL_eq; intro i v _; simp
  rw [hzero] at heq_elems
  by_cases hlen : vs.length = mCount.toNat
  · have hbt : (vs.length == mCount.toNat) = true := beq_iff_eq.mpr hlen
    simp only [hbt, ↓reduceIte]
    isplit
    · iintro ⟨%id, %off, #Hm, Helems⟩
      isplitr; · { ipureintro; exact hlen }
      isplitr [Helems]
      · iexists id, off; iexact Hm
      · iapply heq_elems.mp; iexact Helems
    · iintro ⟨_, ⟨%id, %off, #Hm⟩, Helems⟩
      iexists id, off
      isplitr; · iexact Hm
      · iapply heq_elems.mpr; iexact Helems
  · have hbf : (vs.length == mCount.toNat) = false := beq_false_of_ne hlen
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    isplit
    · iintro %hf; cases hf
    · iintro ⟨%hlen', _⟩; exact False.elim (hlen hlen')

private theorem array_wf_nonneg_count (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {mElem : Ty} {mCount : Int}
    (hres : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (harr : arrRty.ty = .Array mElem mCount) :
    0 ≤ mCount := by
  have hwf := κ.resolvePoly?_ty_wf hres
  rw [harr] at hwf
  exact (Ty.wf_array T pc.env.prog mElem mCount hwf).1

omit [LLBCBaseGS GF] in
private theorem place_meta_array_aligned
    (prog : Program) (p : MrPlace) (arrTy elemTy : Ty) (mCount : Int)
    (elemSz : Size) (elemAl : Align) (id : AllocId) (off : Offset)
    (hwf : arrTy.Wf T prog) (harr : arrTy = .Array elemTy mCount)
    (hlay : elemTy.layout? T = some (.Sized elemSz elemAl)) :
    place_meta T p arrTy id off ⊢@{IProp GF}
      ⌜p.aligned = true ∧ elemAl.isAligned p.ptr.thin_pointer.addr = true⌝ := by
  subst harr
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T prog elemTy mCount elemSz elemAl hwf hlay
  unfold place_meta
  iintro ⟨%kind, %ba, %asz, %aal, %sz, %al, %hp, _⟩
  have hal_eq : al = elemAl := by
    have h := hp.2.2.2.1; rw [hlay_arr] at h; cases h; rfl
  ipureintro
  refine ⟨hp.1, ?_⟩
  rw [← hal_eq]
  exact hp.2.2.2.2.2

/-- Bi-entailment between array `ownValPlace` and wide `ownSlicePlace` (preserving `place_meta`).
    Derives `p.aligned = true` and `elemAl.isAligned p.ptr.thin_pointer.addr = true` from
    `place_meta`; takes `hnz` (`addr ≠ 0`) and `husize` (`usize`-representable length) as explicit
    satisfiable hypotheses because `place_meta` and `Target.validSize` (for ZSTs) do not encode
    non-nullness or ZST element-count bounds. -/
theorem ownValPlace_array_iff_ownSlicePlace (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    ownValPlace κ γt p arrPty (.array vs) ⊣⊢@{IProp GF}
      ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
      (∃ id off, place_meta T p arrRty.ty id off) ∗
      ownSlicePlace κ γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs := by
  have hwf := κ.resolvePoly?_ty_wf hres_arr
  have hnn : 0 ≤ mCount := array_wf_nonneg_count κ hres_arr harr
  have hiff := ownValPlace_array_iff κ hres_arr hgp harr hlay γt p vs
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
  have heq_big : (([∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p_wide elemSz i) elem v) : IProp GF) =
      ([∗list] i ↦ v ∈ vs, ownValPlace κ γt (sliceElemPlace p elemSz i) elem v) := by
    apply BigSepL.bigSepL_eq; intro i v _; rw [sliceElemPlace_widen]
  isplit
  · iintro Hown
    icases hiff.mp $$ Hown with ⟨%hlen, %id, %off, #Hm, Helems⟩
    have hcnt : Int.ofNat vs.length = mCount := by
      rw [hlen]; exact Int.toNat_of_nonneg hnn
    ihave ⟨%hal_p, %hal_addr⟩ :=
      place_meta_array_aligned pc.env.prog p arrRty.ty elemRty.ty mCount elemSz elemAl id off hwf harr hlay $$ Hm
    isplitr; · { ipureintro; exact ⟨hlen, hcnt⟩ }
    isplitr [Helems]
    · iexists id, off; iexact Hm
    · unfold ownSlicePlace
      iexists elemRty, elemSz, elemAl
      isplitr
      · ipureintro
        refine ⟨hres_elem, hlay, ?_, hal_p, hal_addr, hnz, ?_⟩
        · exact congrArg (fun c => some (PointerMeta.ElementCount c)) hcnt.symm
        · rw [hcnt]; exact husize
      · rw [heq_big]; iexact Helems
  · iintro ⟨⟨%hlen, %hcnt⟩, ⟨%id, %off, #Hm⟩, Hsl⟩
    iunfold ownSlicePlace at Hsl
    icases Hsl with ⟨%rty', %sz', %al', ⟨%hres', %hlay', _⟩, Helems⟩
    have hr : rty' = elemRty := Except.ok.inj (hres'.symm.trans hres_elem)
    subst hr
    have hsz : sz' = elemSz := by
      have h := Option.some.inj (hlay'.symm.trans hlay); cases h; rfl
    subst hsz
    iapply hiff.mpr
    isplitr; · ipureintro; exact hlen
    iexists id, off
    isplitr; · iexact Hm
    rw [← heq_big]; iexact Helems

/-- Unsizing coercion `&[T; N] → &[T]` for `ownValPlace` (drops `place_meta`; use
    `ownValPlace_array_iff_ownSlicePlace` for round trips). Derives alignment from `place_meta`;
    takes `hnz` (`addr ≠ 0`) and `husize` (`usize`-representable length) as explicit hypotheses. -/
theorem ownValPlace_array_to_ownSlicePlace (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    ownValPlace κ γt p arrPty (.array vs) ⊢@{IProp GF}
      ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
      ownSlicePlace κ γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs := by
  iintro Hown
  icases (ownValPlace_array_iff_ownSlicePlace κ hres_arr hgp hres_elem harr hlay γt p vs hnz husize).mp $$ Hown with
    ⟨%hf, _, Hsl⟩
  isplitr; · ipureintro; exact hf
  iexact Hsl

/-- Reverse coercion `&[T] → &[T; N]` for `ownSlicePlace` given `place_meta`. -/
theorem ownSlicePlace_to_ownValPlace_array (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (∃ id off, place_meta T p arrRty.ty id off) ∗
      ownSlicePlace κ γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs ⊢@{IProp GF}
      ownValPlace κ γt p arrPty (.array vs) := by
  have hnn : 0 ≤ mCount := array_wf_nonneg_count κ hres_arr harr
  have hcnt : Int.ofNat vs.length = mCount := by rw [hlen]; exact Int.toNat_of_nonneg hnn
  iintro ⟨Hm, Hsl⟩
  icases ownSlicePlace_meta κ γt _ elem vs $$ Hsl with ⟨⟨%_, %_, %_, %hp⟩, Hsl'⟩
  have hnz : p.ptr.thin_pointer.addr ≠ 0 := hp.2.2.2.2.2.1
  have husize : (IntType.usizeTy T).canRepresent mCount = true := by
    rw [← hcnt]; exact hp.2.2.2.2.2.2
  iapply (ownValPlace_array_iff_ownSlicePlace κ hres_arr hgp hres_elem harr hlay γt p vs hnz husize).mpr
  isplitr; · ipureintro; exact ⟨hlen, hcnt⟩
  iframe Hm Hsl'

/-- Bi-entailment between array `shrValPlace` and wide `shrSlicePlace` (preserving `place_meta`).
    Derives `p.aligned = true` and `elemAl.isAligned p.ptr.thin_pointer.addr = true` from
    `place_meta`; takes `hnz` (`addr ≠ 0`) and `husize` (`usize`-representable length) as explicit
    satisfiable hypotheses. -/
theorem shrValPlace_array_iff_shrSlicePlace (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    shrValPlace κ γt q p arrPty (.array vs) ⊣⊢@{IProp GF}
      ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
      (∃ id off, place_meta T p arrRty.ty id off) ∗
      shrSlicePlace κ γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs := by
  have hwf := κ.resolvePoly?_ty_wf hres_arr
  have hnn : 0 ≤ mCount := array_wf_nonneg_count κ hres_arr harr
  have hiff := shrValPlace_array_iff κ hres_arr hgp harr hlay γt q p vs
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
  have heq_big : (([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p_wide elemSz i) elem v) : IProp GF) =
      ([∗list] i ↦ v ∈ vs, shrValPlace κ γt q (sliceElemPlace p elemSz i) elem v) := by
    apply BigSepL.bigSepL_eq; intro i v _; rw [sliceElemPlace_widen]
  isplit
  · iintro Hshr
    icases hiff.mp $$ Hshr with ⟨%hlen, ⟨%id, %off, #Hm⟩, Helems⟩
    have hcnt : Int.ofNat vs.length = mCount := by
      rw [hlen]; exact Int.toNat_of_nonneg hnn
    ihave ⟨%hal_p, %hal_addr⟩ :=
      place_meta_array_aligned pc.env.prog p arrRty.ty elemRty.ty mCount elemSz elemAl id off hwf harr hlay $$ Hm
    isplitr; · { ipureintro; exact ⟨hlen, hcnt⟩ }
    isplitr [Helems]
    · iexists id, off; iexact Hm
    · unfold shrSlicePlace
      iexists elemRty, elemSz, elemAl
      isplitr
      · ipureintro
        refine ⟨hres_elem, hlay, ?_, hal_p, hal_addr, hnz, ?_⟩
        · exact congrArg (fun c => some (PointerMeta.ElementCount c)) hcnt.symm
        · rw [hcnt]; exact husize
      · rw [heq_big]; iexact Helems
  · iintro ⟨⟨%hlen, %hcnt⟩, ⟨%id, %off, #Hm⟩, Hsl⟩
    iunfold shrSlicePlace at Hsl
    icases Hsl with ⟨%rty', %sz', %al', ⟨%hres', %hlay', _⟩, Helems⟩
    have hr : rty' = elemRty := Except.ok.inj (hres'.symm.trans hres_elem)
    subst hr
    have hsz : sz' = elemSz := by
      have h := Option.some.inj (hlay'.symm.trans hlay); cases h; rfl
    subst hsz
    iapply hiff.mpr
    isplitr; · ipureintro; exact hlen
    isplitr [Helems]
    · iexists id, off; iexact Hm
    · rw [← heq_big]; iexact Helems

/-- Unsizing coercion `&[T; N] → &[T]` for `shrValPlace` (drops `place_meta`; use
    `shrValPlace_array_iff_shrSlicePlace` for round trips). Derives alignment from `place_meta`;
    takes `hnz` (`addr ≠ 0`) and `husize` (`usize`-representable length) as explicit hypotheses. -/
theorem shrValPlace_array_to_shrSlicePlace (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent mCount = true) :
    shrValPlace κ γt q p arrPty (.array vs) ⊢@{IProp GF}
      ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
      shrSlicePlace κ γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs := by
  iintro Hshr
  icases (shrValPlace_array_iff_shrSlicePlace κ hres_arr hgp hres_elem harr hlay γt q p vs hnz husize).mp $$ Hshr with
    ⟨%hf, _, Hsl⟩
  isplitr; · ipureintro; exact hf
  iexact Hsl

/-- Reverse coercion `&[T] → &[T; N]` for `shrSlicePlace` given `place_meta`. -/
theorem shrSlicePlace_to_shrValPlace_array (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (∃ id off, place_meta T p arrRty.ty id off) ∗
      shrSlicePlace κ γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs ⊢@{IProp GF}
      shrValPlace κ γt q p arrPty (.array vs) := by
  have hnn : 0 ≤ mCount := array_wf_nonneg_count κ hres_arr harr
  have hcnt : Int.ofNat vs.length = mCount := by rw [hlen]; exact Int.toNat_of_nonneg hnn
  iintro ⟨Hm, Hsl⟩
  icases shrSlicePlace_meta κ γt q _ elem vs $$ Hsl with ⟨⟨%_, %_, %_, %hp⟩, Hsl'⟩
  have hnz : p.ptr.thin_pointer.addr ≠ 0 := hp.2.2.2.2.2.1
  have husize : (IntType.usizeTy T).canRepresent mCount = true := by
    rw [← hcnt]; exact hp.2.2.2.2.2.2
  iapply (shrValPlace_array_iff_shrSlicePlace κ hres_arr hgp hres_elem harr hlay γt q p vs hnz husize).mpr
  isplitr; · ipureintro; exact ⟨hlen, hcnt⟩
  iframe Hm Hsl'

/-- Reverse coercion `&[T] → &[T; N]` for `shrSlicePlace` driven by `slice_meta`. -/
theorem shrSlicePlace_to_shrValPlace_array_of_slice_meta (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (∃ aid off, slice_meta T
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elemRty.ty mCount aid off) ∗
      shrSlicePlace κ γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs ⊢@{IProp GF}
      shrValPlace κ γt q p arrPty (.array vs) := by
  have hwf := κ.resolvePoly?_ty_wf hres_arr
  rw [harr] at hwf
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T pc.env.prog elemRty.ty mCount elemSz elemAl hwf hlay
  iintro ⟨⟨%aid, %off, #Hm⟩, Hsl⟩
  iapply (shrSlicePlace_to_shrValPlace_array κ hres_arr hgp hres_elem harr hlay γt q p vs hlen)
  isplitr [Hsl]
  · iexists aid, off
    rw [harr]
    iapply (place_meta_array_of_slice_meta T p elemRty.ty mCount aid off elemSz elemAl hlay hlay_arr)
    iexact Hm
  · iexact Hsl

/-- Reverse coercion `&[T] → &[T; N]` for `ownSlicePlace` driven by `slice_meta`. -/
theorem ownSlicePlace_to_ownValPlace_array_of_slice_meta (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    {elemRty : ResolvedTy} {mCount : Int} {elemSz : Size} {elemAl : Align}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (hres_elem : κ.resolvePoly? elem false 64 = .ok elemRty)
    (harr : arrRty.ty = .Array elemRty.ty mCount)
    (hlay : elemRty.ty.layout? T = some (.Sized elemSz elemAl))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal)
    (hlen : vs.length = mCount.toNat) :
    (∃ aid off, slice_meta T
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elemRty.ty mCount aid off) ∗
      ownSlicePlace κ γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
        elem vs ⊢@{IProp GF}
      ownValPlace κ γt p arrPty (.array vs) := by
  have hwf := κ.resolvePoly?_ty_wf hres_arr
  rw [harr] at hwf
  obtain ⟨_, _, _, hlay_arr⟩ := Ty.wf_array_layout T pc.env.prog elemRty.ty mCount elemSz elemAl hwf hlay
  iintro ⟨⟨%aid, %off, #Hm⟩, Hsl⟩
  iapply (ownSlicePlace_to_ownValPlace_array κ hres_arr hgp hres_elem harr hlay γt p vs hlen)
  isplitr [Hsl]
  · iexists aid, off
    rw [harr]
    iapply (place_meta_array_of_slice_meta T p elemRty.ty mCount aid off elemSz elemAl hlay hlay_arr)
    iexact Hm
  · iexact Hsl

/-- Derive element resolution and layout from array `resolvePoly?` under `BundleFuelStable`. -/
theorem resolvePoly?_array_elem_of_fuel (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    (hres : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count)) :
    ∃ elemRty mCount elemSz elemAl,
      arrRty.ty = .Array elemRty.ty mCount ∧
      0 ≤ mCount ∧
      elemRty.ty.layout? T = some (.Sized elemSz elemAl) ∧
      (mCount ≠ 0 → κ.resolvePoly? elem false 64 = .ok elemRty) := by
  unfold InstCtx.resolvePoly? MiniRust.Poly.resolvePoly? at hres
  rw [hgp] at hres
  dsimp only [bind, Except.bind] at hres
  cases hc : resolveConstInt? T pc.bundle κ.monoEnv count 63 with
  | error e => rw [hc] at hres; cases hres
  | ok mCount =>
    rw [hc] at hres
    by_cases hneg : mCount < 0
    · simp [hneg, throw, throwThe, MonadExceptOf.throw] at hres
    · simp only [hneg, ↓reduceIte] at hres
      cases he : MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv elem (false || mCount == 0) 63 true true with
      | error e => rw [he] at hres; cases hres
      | ok rElem =>
        rw [he] at hres
        cases hlay : (Ty.Array rElem.ty mCount).layout? T with
        | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hres
        | some layout =>
          cases layout with
          | Sized arrSz arrAl =>
            simp only [hlay] at hres
            by_cases hvis : !Target.validSize T arrSz
            · simp [hvis, throw, throwThe, MonadExceptOf.throw] at hres
            · simp only [hvis, Bool.false_eq_true, ↓reduceIte] at hres
              cases helay : rElem.pointee.layout with
              | Sized esz eal =>
                cases hecells : rElem.pointee.unsafe_cells with
                | Sized ecells =>
                  simp only [helay, hecells, Pure.pure, Except.pure, Except.ok.injEq] at hres
                  subst hres
                  have hnn : 0 ≤ mCount := Int.not_lt.mp hneg
                  have hlay_elem : rElem.ty.layout? T = some (.Sized esz eal) := by
                    have hwf_elem := LLBC.Poly.resolvePoly?_wf pc.oracleValid pc.polyTysWf κ.monoEnvWf he
                    rw [hwf_elem.layout_eq, helay]
                  refine ⟨rElem, mCount, esz, eal, rfl, hnn, hlay_elem, fun hnz => ?_⟩
                  have hbeq : (false || mCount == 0) = false := by simp [hnz]
                  rw [hbeq] at he
                  exact hFuel.up63 he
                | _ => simp [helay, hecells, throw, throwThe, MonadExceptOf.throw] at hres
              | _ => simp [helay, throw, throwThe, MonadExceptOf.throw] at hres
          | _ => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hres

/-- Fuel-stable `&[T; N] → &[T]` coercion for non-empty arrays (`mCount ≠ 0`) on `shrValPlace`.
    Takes `hnz` and `husize` as explicit satisfiable hypotheses. -/
theorem shrValPlace_array_to_shrSlicePlace_of_fuel (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true) :
    ∃ mCount : Int,
      (shrValPlace κ γt q p arrPty (.array vs) ⊢@{IProp GF}
        ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
        shrSlicePlace κ γt q
          { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
          elem vs) := by
  obtain ⟨elemRty, mCount, elemSz, elemAl, harr, hnn, hlay, hres_nz⟩ :=
    resolvePoly?_array_elem_of_fuel hFuel κ hres_arr hgp
  refine ⟨mCount, ?_⟩
  by_cases hnz_m : mCount = 0
  · subst hnz_m
    have hfalse : shrValPlace κ γt q p arrPty (.array vs) ⊢@{IProp GF} iprop(⌜False⌝) := by
      iintro Hshr
      icases (shrValPlace_array_iff κ hres_arr hgp harr hlay γt q p vs).mp $$ Hshr with ⟨%hlen, _⟩
      have h0 : vs.length = 0 := by simpa using hlen
      exact False.elim (hne (List.eq_nil_of_length_eq_zero h0))
    iintro Hshr
    ihave %hf := hfalse $$ Hshr
    cases hf
  · iintro Hshr
    icases (shrValPlace_array_iff κ hres_arr hgp harr hlay γt q p vs).mp $$ Hshr with
      ⟨%hlen, ⟨%id, %off, #Hm⟩, Helems⟩
    have hcnt : Int.ofNat vs.length = mCount := by rw [hlen]; exact Int.toNat_of_nonneg hnn
    have husize' : (IntType.usizeTy T).canRepresent mCount = true := by rw [← hcnt]; exact husize
    ihave Hshr' : shrValPlace κ γt q p arrPty (.array vs) $$ [Helems]
    · iapply (shrValPlace_array_iff κ hres_arr hgp harr hlay γt q p vs).mpr
      isplitr; · { ipureintro; exact hlen }
      isplitr [Helems]; · { iexists id, off; iexact Hm }
      iexact Helems
    iapply (shrValPlace_array_to_shrSlicePlace κ hres_arr hgp (hres_nz hnz_m) harr hlay γt q p vs hnz husize')
    iexact Hshr'

/-- Fuel-stable `&[T; N] → &[T]` coercion for non-empty arrays (`mCount ≠ 0`) on `ownValPlace`.
    Takes `hnz` and `husize` as explicit satisfiable hypotheses. -/
theorem ownValPlace_array_to_ownSlicePlace_of_fuel (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {arrPty : PolyTyId} {arrRty : ResolvedTy} {elem : PolyTyId} {count : PolyConst}
    (hres_arr : κ.resolvePoly? arrPty false 64 = .ok arrRty)
    (hgp : getPolyTy? pc.bundle arrPty = .ok (.Array elem count))
    (γt : LLBCThreadId) (p : MrPlace) (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true) :
    ∃ mCount : Int,
      (ownValPlace κ γt p arrPty (.array vs) ⊢@{IProp GF}
        ⌜vs.length = mCount.toNat ∧ Int.ofNat vs.length = mCount⌝ ∗
        ownSlicePlace κ γt
          { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount mCount)) }
          elem vs) := by
  obtain ⟨elemRty, mCount, elemSz, elemAl, harr, hnn, hlay, hres_nz⟩ :=
    resolvePoly?_array_elem_of_fuel hFuel κ hres_arr hgp
  refine ⟨mCount, ?_⟩
  by_cases hnz_m : mCount = 0
  · subst hnz_m
    have hfalse : ownValPlace κ γt p arrPty (.array vs) ⊢@{IProp GF} iprop(⌜False⌝) := by
      iintro Hown
      icases (ownValPlace_array_iff κ hres_arr hgp harr hlay γt p vs).mp $$ Hown with ⟨%hlen, _⟩
      have h0 : vs.length = 0 := by simpa using hlen
      exact False.elim (hne (List.eq_nil_of_length_eq_zero h0))
    iintro Hown
    ihave %hf := hfalse $$ Hown
    cases hf
  · iintro Hown
    icases (ownValPlace_array_iff κ hres_arr hgp harr hlay γt p vs).mp $$ Hown with
      ⟨%hlen, %id, %off, #Hm, Helems⟩
    have hcnt : Int.ofNat vs.length = mCount := by rw [hlen]; exact Int.toNat_of_nonneg hnn
    have husize' : (IntType.usizeTy T).canRepresent mCount = true := by rw [← hcnt]; exact husize
    ihave Hown' : ownValPlace κ γt p arrPty (.array vs) $$ [Helems]
    · iapply (ownValPlace_array_iff κ hres_arr hgp harr hlay γt p vs).mpr
      isplitr; · { ipureintro; exact hlen }
      iexists id, off
      isplitr; · iexact Hm
      iexact Helems
    iapply (ownValPlace_array_to_ownSlicePlace κ hres_arr hgp (hres_nz hnz_m) harr hlay γt p vs hnz husize')
    iexact Hown'

/-! ### Pure-Scalar Element Characterizations & Bridge to `live_typed_slice_pts` -/

/-- Classification of primitive scalar `PolyTyDef`s whose `shrPlace` / `ownPlace`
    directly unpacks to `live_place_pts` and `concretizesApp`. -/
def isPrimScalarPolyDef : PolyTyDef → Bool
  | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr
  | .RawPtr _ | .DynMetadata _ | .VTablePtr _ | .PtrMetadata _ => true
  | _ => false

theorem evalTyAppPreds_poly_shrPlace_prim_iff (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {ptyDef : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).shrPlace γt q p v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64 := by
  rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]
  unfold evalShrPlacePoly concretizesApp concretizesPolyApp
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
  cases ptyDef with
  | Int it =>
    dsimp only
    isplit
    · iintro ⟨%n, %hn, Hpts⟩; iexists (.Int n); isplitl [Hpts]; · iexact Hpts
      iexists n; ipureintro; exact ⟨hn.1, rfl, hn.2⟩
    · iintro ⟨%mv, Hpts, %n, %hn⟩; rcases hn with ⟨rfl, rfl, hcan⟩
      iexists n; isplitr; · { ipureintro; exact ⟨rfl, hcan⟩ }
      iexact Hpts
  | Bool =>
    dsimp only
    isplit
    · iintro ⟨%b, %hb, Hpts⟩; iexists (.Bool b); isplitl [Hpts]; · iexact Hpts
      iexists b; ipureintro; exact ⟨hb, rfl⟩
    · iintro ⟨%mv, Hpts, %b, %hb⟩; rcases hb with ⟨rfl, rfl⟩
      iexists b; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | Char =>
    dsimp only
    isplit
    · iintro ⟨%c, %hc, Hpts⟩; iexists (.Int (Int.ofNat c.toNat)); isplitl [Hpts]; · iexact Hpts
      iexists c; ipureintro; exact ⟨hc.1, rfl, hc.2⟩
    · iintro ⟨%mv, Hpts, %c, %hc⟩; rcases hc with ⟨rfl, rfl, hok⟩
      iexists c; isplitr; · { ipureintro; exact ⟨rfl, hok⟩ }
      iexact Hpts
  | RawByte =>
    dsimp only
    isplit
    · iintro ⟨%b, %hb, Hpts⟩; iexists (.Union [[b]]); isplitl [Hpts]; · iexact Hpts
      iexists b; ipureintro; exact ⟨hb, rfl⟩
    · iintro ⟨%mv, Hpts, %b, %hb⟩; rcases hb with ⟨rfl, rfl⟩
      iexists b; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | RawPtr _ | DynMetadata _ | VTablePtr _ =>
    dsimp only
    isplit
    · iintro ⟨%ptr, %hp, Hpts⟩
      ihave ⟨Hpts', #Hv⟩ := live_place_pts_extract_valid pc.env p (.own q) (.Ptr ptr) rty.ty $$ Hpts
      iexists (.Ptr ptr); isplitl [Hpts']; · iexact Hpts'
      iexists ptr; isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }
      iexact Hv
    · iintro ⟨%mv, Hpts, %ptr, %hp, _⟩; rcases hp with ⟨rfl, rfl⟩
      iexists ptr; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | FnDef =>
    dsimp only
    isplit
    · iintro ⟨%hv, Hpts⟩; iexists (.Tuple []); isplitl [Hpts]; · iexact Hpts
      ipureintro; exact ⟨hv, rfl⟩
    · iintro ⟨%mv, Hpts, %hv⟩; rcases hv with ⟨rfl, rfl⟩
      isplitr; · { ipureintro; rfl }
      iexact Hpts
  | FnPtr =>
    dsimp only
    isplit
    · iintro ⟨%ptr, %hp, Hpts⟩
      ihave ⟨Hpts', #Hv⟩ := live_place_pts_extract_valid pc.env p (.own q) (.Ptr (ptr.widen none)) rty.ty $$ Hpts
      iexists (.Ptr (ptr.widen none)); isplitl [Hpts']; · iexact Hpts'
      iexists ptr; isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }
      iexact Hv
    · iintro ⟨%mv, Hpts, %ptr, %hp, _⟩; rcases hp with ⟨rfl, rfl⟩
      iexists ptr; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | PtrMetadata _ =>
    dsimp only
    exact .rfl
  | _ => simp [isPrimScalarPolyDef] at hprim

theorem evalTyAppPreds_poly_ownPlace_prim_iff (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {ptyDef : PolyTyDef}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesApp κ (.poly id tyApps cArgs trArgs) v mv 64 := by
  rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]
  unfold evalOwnPlacePoly concretizesApp concretizesPolyApp
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
  split
  · rename_i heq_ol
    cases v <;> simp_all [LLBCVal.hasOuterLoan]
  cases ptyDef with
  | Int it =>
    dsimp only
    isplit
    · iintro ⟨%n, %hn, Hpts⟩; iexists (.Int n); isplitl [Hpts]; · iexact Hpts
      iexists n; ipureintro; exact ⟨hn.1, rfl, hn.2⟩
    · iintro ⟨%mv, Hpts, %n, %hn⟩; rcases hn with ⟨rfl, rfl, hcan⟩
      iexists n; isplitr; · { ipureintro; exact ⟨rfl, hcan⟩ }
      iexact Hpts
  | Bool =>
    dsimp only
    isplit
    · iintro ⟨%b, %hb, Hpts⟩; iexists (.Bool b); isplitl [Hpts]; · iexact Hpts
      iexists b; ipureintro; exact ⟨hb, rfl⟩
    · iintro ⟨%mv, Hpts, %b, %hb⟩; rcases hb with ⟨rfl, rfl⟩
      iexists b; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | Char =>
    dsimp only
    isplit
    · iintro ⟨%c, %hc, Hpts⟩; iexists (.Int (Int.ofNat c.toNat)); isplitl [Hpts]; · iexact Hpts
      iexists c; ipureintro; exact ⟨hc.1, rfl, hc.2⟩
    · iintro ⟨%mv, Hpts, %c, %hc⟩; rcases hc with ⟨rfl, rfl, hok⟩
      iexists c; isplitr; · { ipureintro; exact ⟨rfl, hok⟩ }
      iexact Hpts
  | RawByte =>
    dsimp only
    isplit
    · iintro ⟨%b, %hb, Hpts⟩; iexists (.Union [[b]]); isplitl [Hpts]; · iexact Hpts
      iexists b; ipureintro; exact ⟨hb, rfl⟩
    · iintro ⟨%mv, Hpts, %b, %hb⟩; rcases hb with ⟨rfl, rfl⟩
      iexists b; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | RawPtr _ | DynMetadata _ | VTablePtr _ =>
    dsimp only
    isplit
    · iintro ⟨%ptr, %hp, Hpts⟩
      ihave ⟨Hpts', #Hv⟩ := live_place_pts_extract_valid pc.env p (.own 1) (.Ptr ptr) rty.ty $$ Hpts
      iexists (.Ptr ptr); isplitl [Hpts']; · iexact Hpts'
      iexists ptr; isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }
      iexact Hv
    · iintro ⟨%mv, Hpts, %ptr, %hp, _⟩; rcases hp with ⟨rfl, rfl⟩
      iexists ptr; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | FnDef =>
    dsimp only
    isplit
    · iintro ⟨%hv, Hpts⟩; iexists (.Tuple []); isplitl [Hpts]; · iexact Hpts
      ipureintro; exact ⟨hv, rfl⟩
    · iintro ⟨%mv, Hpts, %hv⟩; rcases hv with ⟨rfl, rfl⟩
      isplitr; · { ipureintro; rfl }
      iexact Hpts
  | FnPtr =>
    dsimp only
    isplit
    · iintro ⟨%ptr, %hp, Hpts⟩
      ihave ⟨Hpts', #Hv⟩ := live_place_pts_extract_valid pc.env p (.own 1) (.Ptr (ptr.widen none)) rty.ty $$ Hpts
      iexists (.Ptr (ptr.widen none)); isplitl [Hpts']; · iexact Hpts'
      iexists ptr; isplitr; · { ipureintro; exact ⟨hp, rfl⟩ }
      iexact Hv
    · iintro ⟨%mv, Hpts, %ptr, %hp, _⟩; rcases hp with ⟨rfl, rfl⟩
      iexists ptr; isplitr; · { ipureintro; rfl }
      iexact Hpts
  | PtrMetadata _ =>
    dsimp only
    exact .rfl
  | _ => simp [isPrimScalarPolyDef] at hprim

theorem ownValPlace_prim_iff (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal} (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    ownValPlace κ γt p id v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        live_place_pts T pc.env p (.own 1) mv rty.ty ∗
        concretizesPoly κ id v mv := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  unfold ownValPlace concretizesPoly TyApp.ofPoly
  exact evalTyAppPreds_poly_ownPlace_prim_iff κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hprim γt p hne hno

theorem shrValPlace_prim_iff (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {rty : ResolvedTy} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ γt q p id v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        live_place_pts T pc.env p (.own q) mv rty.ty ∗
        concretizesPoly κ id v mv := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  unfold shrValPlace concretizesPoly TyApp.ofPoly
  exact evalTyAppPreds_poly_shrPlace_prim_iff κ h1 (resolveList?_ofPoly_base κ)
    (resolveTraitArgs?_ofPoly_clause κ) hgp hprim γt q p v

omit [LLBCBaseGS GF] in
private theorem slice_meta_of_place_meta_zero
    (p : MrPlace) (elem : Ty) (count : Int) (aid : AllocId) (off : Offset)
    (hmeta : p.ptr.metadata = some (.ElementCount count)) (hnn : 0 ≤ count) :
    place_meta T (placeOffset p Size.ZERO) elem aid off ⊢@{IProp GF}
      slice_meta T p elem count aid off := by
  unfold place_meta slice_meta
  iintro ⟨%kind, %ba, %asz, %aal, %elemSz, %elemAl, %hp, #Hi⟩
  iexists kind, ba, asz, aal, elemSz, elemAl
  isplitr
  · ipureintro
    refine ⟨hp.1, hmeta, hnn, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.1
    · simpa [placeOffset_addr, Size.ZERO, Size.bytes] using hp.2.2.2.2.2
  · iexact Hi

omit [LLBCBaseGS GF] in
private theorem live_place_pts_extract_place_meta
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (mv : MrValue) (ty : Ty) :
    live_place_pts T env p dq mv ty ⊢@{IProp GF}
      (∃ id off, place_meta T p ty id off) ∗ live_place_pts T env p dq mv ty := by
  iintro Hpts
  icases live_place_pts_decode env p dq mv ty $$ Hpts with ⟨%bs, %hdec, Hraw, Hv⟩
  iunfold live_place_pts_raw at Hraw
  icases Hraw with ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, %hp, #Hi, Hsl⟩
  isplitr [Hv Hsl]
  · iexists id, off; unfold place_meta; iexists kind, ba, asz, aal, sz, al
    isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩ }
    iexact Hi
  · iapply (live_place_pts_of_decode env p dq mv bs ty hdec) $$ [Hsl] Hv
    unfold live_place_pts_raw; iexists id, kind, ba, asz, aal, off, sz, al
    isplitr; · { ipureintro; exact hp }
    iframe Hi Hsl

omit [LLBCBaseGS GF] in
private theorem bigSepL_exists_live_place_pts_sep
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (dq : DFrac) (elemTy : Ty) (sz : Size)
    (C : LLBCVal → MrValue → IProp GF) :
    ∀ (k : Nat) (vs : List LLBCVal),
      ([∗list] i ↦ v ∈ vs,
        iprop(∃ mv : MrValue,
          live_place_pts T env (sliceElemPlace p sz (k + i)) dq mv elemTy ∗ C v mv)) ⊣⊢@{IProp GF}
        ∃ mvs : List MrValue,
          ⌜mvs.length = vs.length⌝ ∗
          ([∗list] i ↦ mv ∈ mvs,
            live_place_pts T env (sliceElemPlace p sz (k + i)) dq mv elemTy) ∗
          ([∗list] v; mv ∈ vs; mvs, C v mv)
  | _, [] => by
    simp only [BigSepL.bigSepL_nil.to_eq]
    isplit
    · iintro _; iexists []; isplitr; · { ipureintro; rfl }
      simp only [BigSepL.bigSepL_nil.to_eq, BigSepL2.bigSepL2_nil.to_eq]; isplitr <;> itrivial
    · iintro ⟨%mvs, %hmvs, _, _⟩; itrivial
  | k, v :: vs => by
    have ih := bigSepL_exists_live_place_pts_sep env p dq elemTy sz C (k + 1) vs
    have hcomm1 : ([∗list] i ↦ w ∈ vs, iprop(∃ mv : MrValue,
            live_place_pts T env (sliceElemPlace p sz (k + (i + 1))) dq mv elemTy ∗ C w mv) : IProp GF) =
        ([∗list] i ↦ w ∈ vs, iprop(∃ mv : MrValue,
            live_place_pts T env (sliceElemPlace p sz (k + 1 + i)) dq mv elemTy ∗ C w mv)) := by
      apply BigSepL.bigSepL_eq; intro i w _; rw [show k + (i + 1) = k + 1 + i by omega]
    have hcomm2 : ∀ mvs : List MrValue,
        ([∗list] i ↦ mv ∈ mvs, live_place_pts T env (sliceElemPlace p sz (k + (i + 1))) dq mv elemTy : IProp GF) =
        ([∗list] i ↦ mv ∈ mvs, live_place_pts T env (sliceElemPlace p sz (k + 1 + i)) dq mv elemTy) := by
      intro mvs; apply BigSepL.bigSepL_eq; intro i mv _; rw [show k + (i + 1) = k + 1 + i by omega]
    isplit
    · rw [BigSepL.bigSepL_cons.to_eq, hcomm1]; iintro ⟨⟨%mv, Hpts, Hc⟩, Hrest⟩
      icases ih.mp $$ Hrest with ⟨%mvs, %hmvs, Hpts_rest, Hc_rest⟩
      iexists (mv :: mvs); isplitr; · { ipureintro; simp [hmvs] }
      rw [BigSepL.bigSepL_cons.to_eq, hcomm2 mvs, BigSepL2.bigSepL2_cons.to_eq]
      isplitl [Hpts Hpts_rest]; · iframe Hpts Hpts_rest
      iframe Hc Hc_rest
    · rw [BigSepL.bigSepL_cons.to_eq, hcomm1]; iintro ⟨%mvs, %hmvs, Hpts_all, Hc_all⟩
      cases mvs with
      | nil => simp at hmvs
      | cons mv mvs' =>
        have hP : ([∗list] i ↦ mv0 ∈ (mv :: mvs'), live_place_pts T env (sliceElemPlace p sz (k + i)) dq mv0 elemTy) ⊢@{IProp GF}
            live_place_pts T env (sliceElemPlace p sz (k + 0)) dq mv elemTy ∗
            ([∗list] i ↦ mv0 ∈ mvs', live_place_pts T env (sliceElemPlace p sz (k + 1 + i)) dq mv0 elemTy) := by
          rw [BigSepL.bigSepL_cons.to_eq, hcomm2 mvs']
        have hC : ([∗list] v0; mv0 ∈ (v :: vs); (mv :: mvs'), C v0 mv0) ⊢@{IProp GF}
            C v mv ∗ ([∗list] v0; mv0 ∈ vs; mvs', C v0 mv0) := by rw [BigSepL2.bigSepL2_cons.to_eq]
        icases hP $$ Hpts_all with ⟨Hpts, Hpts_rest⟩; icases hC $$ Hc_all with ⟨Hc, Hc_rest⟩
        isplitl [Hpts Hc]; · { iexists mv; iframe Hpts Hc }
        iapply ih.mpr; iexists mvs'; isplitr; · { ipureintro; simpa using hmvs }
        iframe Hpts_rest Hc_rest

private theorem slice_bigSepL_iff
    (κ : InstCtx T GF pc sem) (p : MrPlace) (dq : DFrac) (elem : PolyTyId)
    (elemTy : Ty) (sz : Size) (vs : List LLBCVal)
    (F : MrPlace → LLBCVal → IProp GF)
    (helem_iff : ∀ (p' : MrPlace) (v' : LLBCVal), v' ∈ vs →
      F p' v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' dq mv elemTy ∗
          concretizesPoly κ elem v' mv) :
    ([∗list] i ↦ v ∈ vs, F (sliceElemPlace p sz i) v) ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨i * sz.raw⟩) dq mv elemTy) ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) := by
  have h1 : ([∗list] i ↦ v ∈ vs, F (sliceElemPlace p sz i) v) ⊣⊢@{IProp GF}
      ([∗list] i ↦ v ∈ vs,
        iprop(∃ mv : MrValue,
          live_place_pts T pc.env (sliceElemPlace p sz (0 + i)) dq mv elemTy ∗
            concretizesPoly κ elem v mv)) := by
    isplit <;> (iintro H; iapply BigSepL.bigSepL_mono) <;> try iexact H
    · intro i v hget
      simpa using (helem_iff (sliceElemPlace p sz i) v (List.mem_of_getElem? hget)).mp
    · intro i v hget
      simpa using (helem_iff (sliceElemPlace p sz i) v (List.mem_of_getElem? hget)).mpr
  have h2 : ∀ mvs : List MrValue,
      ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (sliceElemPlace p sz (0 + i)) dq mv elemTy : IProp GF) =
      ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨i * sz.raw⟩) dq mv elemTy) := by
    intro mvs; apply BigSepL.bigSepL_eq; intro i mv _; simp [sliceElemPlace_eq_placeOffset]
  refine h1.trans ((bigSepL_exists_live_place_pts_sep pc.env p dq elemTy sz
    (concretizesPoly κ elem) 0 vs).trans ?_)
  isplit <;> iintro ⟨%mvs, %hmvs, Hpts, Hc⟩ <;> iexists mvs <;>
    (isplitr; · { ipureintro; exact hmvs })
  · isplitl [Hpts]; · { rw [← h2 mvs]; iexact Hpts }
    iexact Hc
  · isplitl [Hpts]; · { rw [h2 mvs]; iexact Hpts }
    iexact Hc

/-- General slice bridge between `shrSlicePlace` (with `slice_meta`) and `live_typed_slice_pts`
    for arbitrary `vs` (including empty slices). Derives `p.aligned` and element alignment from
    `slice_meta`; takes `hnz` and `husize` as explicit satisfiable hypotheses in the backward
    direction. -/
theorem shrSlicePlace_iff_live_typed_slice_pts_with_meta
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true)
    (helem_iff : ∀ (q' : Qp) (p' : MrPlace) (v' : LLBCVal),
      shrValPlace κ γt q' p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own q') mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    (∃ aid off, slice_meta T p rty.ty (Int.ofNat vs.length) aid off) ∗
      shrSlicePlace κ γt q p elem vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ∗
        live_typed_slice_pts T pc.env p (.own q) mvs rty.ty := by
  have hwf : rty.ty.Wf T pc.env.prog := κ.resolvePoly?_ty_wf hres
  have hbig_iff := slice_bigSepL_iff κ p (.own q) elem rty.ty sz vs
    (fun p' v' => shrValPlace κ γt q p' elem v') (fun p' v' _ => helem_iff q p' v')
  isplit
  · iintro ⟨⟨%aid, %off, #Hm⟩, Hsl⟩
    iunfold shrSlicePlace at Hsl
    icases Hsl with ⟨%rty', %sz', %al', ⟨%hres', %hlay', _⟩, Helems⟩
    have hr : rty = rty' := Except.ok.inj (hres.symm.trans hres'); subst rty'
    have hsz : sz = sz' := by have h := Option.some.inj (hlay.symm.trans hlay'); cases h; rfl
    subst sz'
    icases hbig_iff.mp $$ Helems with ⟨%mvs, %hmvs, Hpts, Hc⟩
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply (live_typed_slice_pts_split pc.env p (.own q) mvs rty.ty sz al hwf hlay).mpr
    iexists aid, off; isplitr; · { rw [hmvs]; iexact Hm }
    iexact Hpts
  · iintro ⟨%mvs, %hmvs, Hc, Hts⟩
    icases (live_typed_slice_pts_split pc.env p (.own q) mvs rty.ty sz al hwf hlay).mp $$ Hts with
      ⟨%aid, %off, #Hm, Hpts⟩
    ihave %hsm_pure := (show slice_meta T p rty.ty (Int.ofNat mvs.length) aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧ al.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
      have ha_eq : a = al := by
        have h := hp.2.2.2.2.2.1; rw [hlay] at h; cases h; rfl
      ipureintro; refine ⟨?_, hp.1, ?_⟩
      · rw [← hmvs]; exact hp.2.1
      · rw [← ha_eq]; exact hp.2.2.2.2.2.2.2) $$ Hm
    isplitr [Hc Hpts]
    · iexists aid, off; rw [← hmvs]; iexact Hm
    · unfold shrSlicePlace; iexists rty, sz, al
      isplitr
      · ipureintro
        exact ⟨hres, hlay, hsm_pure.1, hsm_pure.2.1, hsm_pure.2.2, hnz, husize⟩
      iapply hbig_iff.mpr; iexists mvs
      isplitr; · { ipureintro; exact hmvs }
      iframe Hpts Hc

/-- General non-empty slice bridge between `shrSlicePlace` and `live_typed_slice_pts`,
    automatically recovering `slice_meta` from element `0`. Derives alignment from `slice_meta`;
    takes `hnz` and `husize` as explicit satisfiable hypotheses. -/
theorem shrSlicePlace_iff_live_typed_slice_pts
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true)
    (helem_iff : ∀ (q' : Qp) (p' : MrPlace) (v' : LLBCVal),
      shrValPlace κ γt q' p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own q') mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    shrSlicePlace κ γt q p elem vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ∗
        live_typed_slice_pts T pc.env p (.own q) mvs rty.ty := by
  have hwith := shrSlicePlace_iff_live_typed_slice_pts_with_meta κ γt q p elem hres hlay vs hnz husize helem_iff
  isplit
  · iintro Hsl
    have hlt : 0 < vs.length := Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
    icases shrSlicePlace_len κ γt q p elem vs $$ Hsl with ⟨%hmeta, Hsl'⟩
    icases shrSlicePlace_elem_acc κ γt q p elem vs hres hlay hlt $$ Hsl' with ⟨H0, Hclose⟩
    icases (helem_iff q (sliceElemPlace p sz 0) (vs[0]'hlt)).mp $$ H0 with ⟨%mv0, Hpts0, Hc0⟩
    ihave Hpts0_z : live_place_pts T pc.env (placeOffset p Size.ZERO) (.own q) mv0 rty.ty $$ [Hpts0]
    · rw [← sliceElemPlace_zero p sz]; iexact Hpts0
    icases live_place_pts_extract_place_meta pc.env (placeOffset p Size.ZERO) (.own q) mv0 rty.ty $$ Hpts0_z with
      ⟨⟨%aid, %off, #Hpm0⟩, Hpts0'⟩
    ihave H0' : shrValPlace κ γt q (sliceElemPlace p sz 0) elem (vs[0]'hlt) $$ [Hpts0' Hc0]
    · rw [sliceElemPlace_zero p sz]
      iapply (helem_iff q (placeOffset p Size.ZERO) (vs[0]'hlt)).mpr
      iexists mv0; iframe Hpts0' Hc0
    ihave Hsl'' := Hclose $$ H0'
    ihave #Hsm : slice_meta T p rty.ty (Int.ofNat vs.length) aid off $$ []
    · iapply (slice_meta_of_place_meta_zero p rty.ty (Int.ofNat vs.length) aid off hmeta (Int.natCast_nonneg _))
      iexact Hpm0
    iapply hwith.mp
    isplitr [Hsl'']; · { iexists aid, off; iexact Hsm }
    iexact Hsl''
  · iintro Hts; icases hwith.mpr $$ Hts with ⟨_, Hsl⟩; iexact Hsl

/-- Pure-scalar primitive bridge from `shrSlicePlace` to `live_typed_slice_pts` for non-empty slices. -/
theorem shrSlicePlace_prim_iff_live_typed_slice_pts
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle elem = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true) :
    shrSlicePlace κ γt q p elem vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ∗
        live_typed_slice_pts T pc.env p (.own q) mvs rty.ty :=
  shrSlicePlace_iff_live_typed_slice_pts κ γt q p elem hres hlay vs hne hnz husize
    (fun q' p' v' => shrValPlace_prim_iff κ hres hgp hprim γt q' p' v')

private theorem bigSepL2_concretizesPoly_int_iff
    (κ : InstCtx T GF pc sem) {elem : PolyTyId} {rty : ResolvedTy} {it : IntType}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle elem = .ok (.Int it)) :
    ∀ (vs : List LLBCVal) (mvs : List MrValue),
      ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ⊣⊢@{IProp GF}
        ⌜∃ ns : List Int, vs = ns.map LLBCVal.int ∧ mvs = ns.map Value.Int ∧
          ∀ n ∈ ns, it.canRepresent n = true⌝
  | [], [] => by
    simp only [BigSepL2.bigSepL2_nil.to_eq]
    isplit <;> iintro _
    · ipureintro; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    · isplitr; · { ipureintro; rfl }
      itrivial
  | [], _ :: _ => by
    isplit
    · iintro ⟨%h, _⟩; simp at h
    · iintro ⟨%ns, %h1, %h2, _⟩; cases ns <;> simp at h1 h2
  | _ :: _, [] => by
    isplit
    · iintro ⟨%h, _⟩; simp at h
    · iintro ⟨%ns, %h1, %h2, _⟩; cases ns <;> simp at h1 h2
  | v :: vs, mv :: mvs => by
    have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ elem) false 64 = .ok rty :=
      (TyApp.resolve?_ofPoly pc κ elem false 64).trans hres
    have hhead : concretizesPoly κ elem v mv =
        iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true⌝) := by
      unfold concretizesPoly TyApp.ofPoly concretizesApp concretizesPolyApp
      unfold TyApp.ofPoly at h1
      simp only [TyApp.polyWith_true, h1, resolveList?_ofPoly_base κ,
        resolveTraitArgs?_ofPoly_clause κ, hgp]
    have ih := bigSepL2_concretizesPoly_int_iff κ hres hgp vs mvs
    rw [BigSepL2.bigSepL2_cons.to_eq, hhead]
    isplit
    · iintro ⟨%hlen, ⟨%n, %hn⟩, Htail⟩
      ihave %hrest := ih.mp $$ [Htail]
      · isplitr; · { ipureintro; simpa using hlen }
        iexact Htail
      rcases hrest with ⟨ns, rfl, rfl, hcan⟩
      ipureintro; refine ⟨n :: ns, by simp [hn.1], by simp [hn.2.1], ?_⟩
      intro m hm; cases hm with | head _ => exact hn.2.2 | tail _ hm' => exact hcan m hm'
    · iintro ⟨%ns, %hvs, %hmvs, %hcan⟩
      cases ns with
      | nil => simp at hvs
      | cons n ns' =>
        simp only [List.map_cons, List.cons.injEq] at hvs hmvs
        have hpure : (⊢@{IProp GF}
            ⌜∃ ns0 : List Int, vs = ns0.map LLBCVal.int ∧ mvs = ns0.map Value.Int ∧
              ∀ m ∈ ns0, it.canRepresent m = true⌝) := by
          ipureintro; exact ⟨ns', hvs.2, hmvs.2, fun m hm => hcan m (List.mem_cons_of_mem _ hm)⟩
        ihave Htail := ih.mpr $$ []; · iapply hpure
        icases Htail with ⟨%hlen, Hc_tail⟩
        isplitr; · { ipureintro; simp [hlen] }
        isplitr [Hc_tail]
        · iexists n; ipureintro; exact ⟨hvs.1, hmvs.1, hcan n (by simp)⟩
        · iexact Hc_tail

/-- Direct integer-slice bridge (e.g. `&[u64]` in `slice_sum`) between `shrSlicePlace` and
    `live_typed_slice_pts` for non-empty slices. -/
theorem shrSlicePlace_int_iff_live_typed_slice_pts
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align} {it : IntType}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle elem = .ok (.Int it))
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true) :
    shrSlicePlace κ γt q p elem vs ⊣⊢@{IProp GF}
      ∃ ns : List Int,
        ⌜vs = ns.map LLBCVal.int ∧ ∀ n ∈ ns, it.canRepresent n = true⌝ ∗
        live_typed_slice_pts T pc.env p (.own q) (ns.map Value.Int) rty.ty := by
  have hprim := shrSlicePlace_prim_iff_live_typed_slice_pts κ γt q p elem hres hgp rfl hlay vs hne hnz husize
  have hc := bigSepL2_concretizesPoly_int_iff κ hres hgp
  isplit
  · iintro Hsl
    icases hprim.mp $$ Hsl with ⟨%mvs, %hmvs, Hc, Hts⟩
    ihave %hns := (hc vs mvs).mp $$ [Hc]; · { isplitr; · { ipureintro; exact hmvs }; iexact Hc }
    rcases hns with ⟨ns, hvs, rfl, hcan⟩
    iexists ns; isplitr; · { ipureintro; exact ⟨hvs, hcan⟩ }
    iexact Hts
  · iintro ⟨%ns, ⟨%hvs, %hcan⟩, Hts⟩
    iapply hprim.mpr
    have hpure : (⊢@{IProp GF}
        ⌜∃ ns0 : List Int, vs = ns0.map LLBCVal.int ∧
          ns.map (Value.Int : Int → MrValue) = ns0.map (Value.Int : Int → MrValue) ∧
          ∀ n ∈ ns0, it.canRepresent n = true⌝) := by
      ipureintro; exact ⟨ns, hvs, rfl, hcan⟩
    ihave Hc := (hc vs (ns.map Value.Int)).mpr $$ []; · iapply hpure
    icases Hc with ⟨%hmvs, Hc'⟩
    iexists (ns.map Value.Int); isplitr; · { ipureintro; exact hmvs }
    iframe Hc' Hts

/-- General non-empty slice bridge between `ownSlicePlace` and `live_typed_slice_pts`. -/
theorem ownSlicePlace_iff_live_typed_slice_pts
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (hne : vs ≠ [])
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true)
    (helem_iff : ∀ (p' : MrPlace) (v' : LLBCVal), v' ∈ vs →
      ownValPlace κ γt p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own 1) mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    ownSlicePlace κ γt p elem vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ∗
        live_typed_slice_pts T pc.env p (.own 1) mvs rty.ty := by
  have hwf : rty.ty.Wf T pc.env.prog := κ.resolvePoly?_ty_wf hres
  have hbig_iff := slice_bigSepL_iff κ p (.own 1) elem rty.ty sz vs
    (fun p' v' => ownValPlace κ γt p' elem v') helem_iff
  isplit
  · iintro Hsl
    have hlt : 0 < vs.length := Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
    iunfold ownSlicePlace at Hsl
    icases Hsl with ⟨%rty', %sz', %al', ⟨%hres', %hlay', %hmeta, _⟩, Helems⟩
    have hr : rty = rty' := Except.ok.inj (hres.symm.trans hres'); subst rty'
    have hsz : sz = sz' := by have h := Option.some.inj (hlay.symm.trans hlay'); cases h; rfl
    subst sz'
    icases hbig_iff.mp $$ Helems with ⟨%mvs, %hmvs, Hpts, Hc⟩
    have hm_lt : 0 < mvs.length := by omega
    have hget0 : mvs[0]? = some (mvs[0]'hm_lt) := List.getElem?_eq_getElem hm_lt
    icases (BigSepL.bigSepL_insert_acc (PROP := IProp GF) hget0) $$ Hpts with ⟨Hpts0, Hclose⟩
    have hoff0 : (⟨0 * sz.raw⟩ : Offset) = Size.ZERO := by simp [Size.ZERO]
    ihave Hpts0_z : live_place_pts T pc.env (placeOffset p Size.ZERO) (.own 1) (mvs[0]'hm_lt) rty.ty $$ [Hpts0]
    · rw [← hoff0]; iexact Hpts0
    icases live_place_pts_extract_place_meta pc.env (placeOffset p Size.ZERO) (.own 1)
        (mvs[0]'hm_lt) rty.ty $$ Hpts0_z with ⟨⟨%aid, %off, #Hpm0⟩, Hpts0'⟩
    let mv0 := mvs[0]'hm_lt
    ihave Hpts' : ([∗list] k ↦ x ∈ mvs.set 0 mv0,
          live_place_pts T pc.env (placeOffset p ⟨k * sz.raw⟩) (.own 1) x rty.ty) $$ [Hpts0' Hclose]
    · iapply Hclose $$ %mv0; rw [hoff0]; iexact Hpts0'
    have Hpts_eq : ([∗list] k ↦ x ∈ mvs.set 0 mv0,
          live_place_pts T pc.env (placeOffset p ⟨k * sz.raw⟩) (.own 1) x rty.ty) ⊢@{IProp GF}
        ([∗list] i ↦ mv ∈ mvs, live_place_pts T pc.env (placeOffset p ⟨i * sz.raw⟩) (.own 1) mv rty.ty) := by
      rw [List.set_getElem_self hm_lt]
    ihave Hpts'' := Hpts_eq $$ Hpts'
    ihave #Hsm : slice_meta T p rty.ty (Int.ofNat mvs.length) aid off $$ []
    · rw [hmvs]
      iapply (slice_meta_of_place_meta_zero p rty.ty (Int.ofNat vs.length) aid off hmeta (Int.natCast_nonneg _))
      iexact Hpm0
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply (live_typed_slice_pts_split pc.env p (.own 1) mvs rty.ty sz al hwf hlay).mpr
    iexists aid, off; iframe Hsm Hpts''
  · iintro ⟨%mvs, %hmvs, Hc, Hts⟩
    icases (live_typed_slice_pts_split pc.env p (.own 1) mvs rty.ty sz al hwf hlay).mp $$ Hts with
      ⟨%aid, %off, #Hm, Hpts⟩
    ihave %hsm_pure := (show slice_meta T p rty.ty (Int.ofNat mvs.length) aid off ⊢@{IProp GF}
        ⌜p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
          p.aligned = true ∧ al.isAligned p.ptr.thin_pointer.addr = true⌝ from by
      unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
      have ha_eq : a = al := by
        have h := hp.2.2.2.2.2.1; rw [hlay] at h; cases h; rfl
      ipureintro; refine ⟨?_, hp.1, ?_⟩
      · rw [← hmvs]; exact hp.2.1
      · rw [← ha_eq]; exact hp.2.2.2.2.2.2.2) $$ Hm
    unfold ownSlicePlace; iexists rty, sz, al
    isplitr
    · ipureintro
      exact ⟨hres, hlay, hsm_pure.1, hsm_pure.2.1, hsm_pure.2.2, hnz, husize⟩
    iapply hbig_iff.mpr; iexists mvs
    isplitr; · { ipureintro; exact hmvs }
    iframe Hpts Hc

/-- Empty-slice characterization for `ownSlicePlace`. -/
theorem ownSlicePlace_nil_iff (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (elem : PolyTyId) :
    ownSlicePlace κ γt p elem [] ⊣⊢@{IProp GF}
      ∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount 0) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent 0 = true⌝ := by
  unfold ownSlicePlace; simp only [List.length_nil, BigSepL.bigSepL_nil.to_eq]
  isplit
  · iintro ⟨%rty, %sz, %al, %hp, _⟩; iexists rty, sz, al; ipureintro; exact hp
  · iintro ⟨%rty, %sz, %al, %hp⟩; iexists rty, sz, al; isplitr; · { ipureintro; exact hp }
    itrivial

/-- Empty-slice characterization for `shrSlicePlace`. -/
theorem shrSlicePlace_nil_iff (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (elem : PolyTyId) :
    shrSlicePlace κ γt q p elem [] ⊣⊢@{IProp GF}
      ∃ rty sz al,
        ⌜κ.resolvePoly? elem false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          p.ptr.metadata = some (.ElementCount 0) ∧
          p.aligned = true ∧
          al.isAligned p.ptr.thin_pointer.addr = true ∧
          p.ptr.thin_pointer.addr ≠ 0 ∧
          (IntType.usizeTy T).canRepresent 0 = true⌝ := by
  unfold shrSlicePlace; simp only [List.length_nil, BigSepL.bigSepL_nil.to_eq]
  isplit
  · iintro ⟨%rty, %sz, %al, %hp, _⟩; iexists rty, sz, al; ipureintro; exact hp
  · iintro ⟨%rty, %sz, %al, %hp⟩; iexists rty, sz, al; isplitr; · { ipureintro; exact hp }
    itrivial

/-- Empty-slice conversion from `live_typed_slice_pts` to `shrSlicePlace`. Derives `p.aligned`
    and `al.isAligned` from `slice_meta`; takes `hnz` and `husize0` as explicit hypotheses. -/
theorem shrSlicePlace_nil_of_live_typed_slice_pts (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (elem : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize0 : (IntType.usizeTy T).canRepresent 0 = true) :
    live_typed_slice_pts T pc.env p (.own q) [] rty.ty ⊢@{IProp GF}
      shrSlicePlace κ γt q p elem [] := by
  have hwf := κ.resolvePoly?_ty_wf hres
  iintro Hts
  icases (live_typed_slice_pts_split pc.env p (.own q) [] rty.ty sz al hwf hlay).mp $$ Hts with
    ⟨%aid, %off, #Hm, _⟩
  ihave %hsm_pure := (show slice_meta T p rty.ty (Int.ofNat ([] : List MrValue).length) aid off ⊢@{IProp GF}
      ⌜p.ptr.metadata = some (.ElementCount 0) ∧
        p.aligned = true ∧ al.isAligned p.ptr.thin_pointer.addr = true⌝ from by
    unfold slice_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
    have ha_eq : a = al := by
      have h := hp.2.2.2.2.2.1; rw [hlay] at h; cases h; rfl
    ipureintro; refine ⟨by simpa using hp.2.1, hp.1, ?_⟩
    rw [← ha_eq]; exact hp.2.2.2.2.2.2.2) $$ Hm
  iapply (shrSlicePlace_nil_iff κ γt q p elem).mpr
  iexists rty, sz, al; ipureintro
  exact ⟨hres, hlay, hsm_pure.1, hsm_pure.2.1, hsm_pure.2.2, hnz, husize0⟩

/-- ZST-element / empty-slice conversion from `shrSlicePlace` (with `slice_meta`) to raw `slice_pts`. -/
theorem shrSlicePlace_zst_iff_slice_pts (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (elem : PolyTyId)
    {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hz : sz.bytesNat = 0)
    (vs : List LLBCVal)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true)
    (helem_iff : ∀ (q' : Qp) (p' : MrPlace) (v' : LLBCVal),
      shrValPlace κ γt q' p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own q') mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    (∃ aid off, slice_meta T p rty.ty (Int.ofNat vs.length) aid off) ∗
      shrSlicePlace κ γt q p elem vs ⊣⊢@{IProp GF}
      ∃ mvs : List MrValue,
        ⌜mvs.length = vs.length⌝ ∗
        ([∗list] v; mv ∈ vs; mvs, concretizesPoly κ elem v mv) ∗
        slice_pts T pc.env p (.own q) mvs rty.ty := by
  have hwith := shrSlicePlace_iff_live_typed_slice_pts_with_meta κ γt q p elem hres hlay vs hnz husize helem_iff
  have hmul : ∀ mvs : List MrValue, mvs.length * sz.bytesNat = 0 := fun _ => by simp [hz]
  isplit
  · iintro H; icases hwith.mp $$ H with ⟨%mvs, %hmvs, Hc, Hts⟩
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply (live_typed_slice_pts_zst pc.env p (.own q) mvs rty.ty sz al hlay (hmul mvs)).mp
    iexact Hts
  · iintro ⟨%mvs, %hmvs, Hc, Hpts⟩; iapply hwith.mpr
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply (live_typed_slice_pts_zst pc.env p (.own q) mvs rty.ty sz al hlay (hmul mvs)).mpr
    iexact Hpts

/-! ### Glue Accessors for Slice Indexing, Length, `ptr_inbounds_alive`, and `val_valid` -/

private theorem dst_specInt_inBounds_pos_raw {x : Int} {signed : Signedness} {sz : Size}
    (h : SpecInt.inBounds x signed sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq] at h
  exact Nat.pos_of_ne_zero h.1

private theorem dst_specInt_inBounds_unsigned_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Unsigned sz = true ↔
      0 ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8)) := by
  have hnz : sz.isZero = false := by simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]; omega
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro h; rw [h]; exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩
  · intro ⟨hge, hlt⟩; exact (Int.emod_eq_of_lt hge hlt).symm

private theorem dst_specInt_inBounds_signed_iff {x : Int} {sz : Size} (hpos : 0 < sz.raw) :
    SpecInt.inBounds x .Signed sz = true ↔
      -(Int.ofNat (2 ^ (sz.raw * 8 - 1))) ≤ x ∧ x < Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
  have hnz : sz.isZero = false := by simp only [Size.isZero, beq_eq_false_iff_ne, ne_eq]; omega
  have hbits : sz.raw * 8 = (sz.raw * 8 - 1) + 1 := by omega
  have hpow_nat : 2 ^ (sz.raw * 8) = 2 * 2 ^ (sz.raw * 8 - 1) := by
    conv => lhs; rw [hbits]; rw [Nat.pow_succ, Nat.mul_comm]
  have hpow : Int.ofNat (2 ^ (sz.raw * 8)) = 2 * Int.ofNat (2 ^ (sz.raw * 8 - 1)) := by
    rw [hpow_nat, Nat.two_mul]
    change Int.ofNat (2 ^ (sz.raw * 8 - 1) + 2 ^ (sz.raw * 8 - 1)) = _
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hm_pos : (0 : Int) < Int.ofNat (2 ^ (sz.raw * 8)) :=
    Int.natCast_pos.mpr (Nat.two_pow_pos _)
  unfold SpecInt.inBounds SpecInt.bringInBounds
  simp only [hnz, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_iff_eq]
  constructor
  · intro heq; rw [heq]
    have hrem0 : 0 ≤ x.emod (Int.ofNat (2 ^ (sz.raw * 8))) := Int.emod_nonneg x (by omega)
    have hrem_lt : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) < Int.ofNat (2 ^ (sz.raw * 8)) :=
      Int.emod_lt_of_pos x hm_pos
    split <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases hnonneg : 0 ≤ x
    · have hlt_m : x < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x := Int.emod_eq_of_lt hnonneg hlt_m
      have hge_false : ¬ (x.emod (Int.ofNat (2 ^ (sz.raw * 8))) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1))) := by
        rw [hrem]; omega
      simp only [hge_false, ↓reduceIte]; exact hrem.symm
    · have hneg : x < 0 := Int.not_le.mp hnonneg
      have hxm_nn : 0 ≤ x + Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hxm_lt : x + Int.ofNat (2 ^ (sz.raw * 8)) < Int.ofNat (2 ^ (sz.raw * 8)) := by omega
      have hrem : x.emod (Int.ofNat (2 ^ (sz.raw * 8))) = x + Int.ofNat (2 ^ (sz.raw * 8)) := by
        change x % Int.ofNat (2 ^ (sz.raw * 8)) = x + Int.ofNat (2 ^ (sz.raw * 8))
        have hadd : (x + Int.ofNat (2 ^ (sz.raw * 8))) % Int.ofNat (2 ^ (sz.raw * 8)) =
            x % Int.ofNat (2 ^ (sz.raw * 8)) := by simp
        rw [← hadd]; exact Int.emod_eq_of_lt hxm_nn hxm_lt
      rw [hrem]
      simp only [show x + Int.ofNat (2 ^ (sz.raw * 8)) ≥ Int.ofNat (2 ^ (sz.raw * 8 - 1)) from by omega, ↓reduceIte]
      omega

private theorem dst_specInt_inBounds_unsigned_mono {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Unsigned sz = true) :
    SpecInt.inBounds x .Unsigned sz = true := by
  have hpos := dst_specInt_inBounds_pos_raw hy
  obtain ⟨_, hlt⟩ := (dst_specInt_inBounds_unsigned_iff hpos).mp hy
  exact (dst_specInt_inBounds_unsigned_iff hpos).mpr ⟨h0, by omega⟩

private theorem dst_specInt_inBounds_signed_mono {x y : Int} {sz : Size}
    (h0 : 0 ≤ x) (hle : x ≤ y) (hy : SpecInt.inBounds y .Signed sz = true) :
    SpecInt.inBounds x .Signed sz = true := by
  have hpos := dst_specInt_inBounds_pos_raw hy
  obtain ⟨_, hhi⟩ := (dst_specInt_inBounds_signed_iff hpos).mp hy
  exact (dst_specInt_inBounds_signed_iff hpos).mpr ⟨by omega, by omega⟩

omit [LLBCBaseGS GF] in
/-- Shrink a whole-slice `live_place_inbounds` witness to any prefix `k ≤ n`. -/
theorem live_place_inbounds_slice_prefix (p : MrPlace) (sz : Size) {k n : Nat} (hk : k ≤ n) :
    live_place_inbounds T p ⟨n * sz.raw⟩ ⊢@{IProp GF}
      live_place_inbounds T p ⟨k * sz.raw⟩ := by
  have hle_sz : k * sz.raw ≤ n * sz.raw := Nat.mul_le_mul_right sz.raw hk
  have hle_int : (k * sz.raw : Int) ≤ (n * sz.raw : Int) := by exact_mod_cast hle_sz
  by_cases hkz : (⟨k * sz.raw⟩ : Size).bytesNat = 0
  · iintro _; unfold live_place_inbounds; simp only [hkz, ↓reduceIte]; itrivial
  · have hkz' : k * sz.raw ≠ 0 := hkz
    have hnz : (⟨n * sz.raw⟩ : Size).bytesNat ≠ 0 := by
      change n * sz.raw ≠ 0; intro hn; rw [hn] at hle_sz; exact hkz' (Nat.eq_zero_of_le_zero hle_sz)
    unfold live_place_inbounds; simp only [hkz, hnz, ↓reduceIte]
    iintro ⟨%id, %kind, %ba, %asz, %aal, ⟨%hp1, %hp2, %hp3⟩, #Hi⟩
    iexists id, kind, ba, asz, aal
    isplitr
    · ipureintro; refine ⟨hp1, hp2, ?_⟩
      change (p.ptr.thin_pointer.addr - ba) + (k * sz.raw : Int) ≤ asz.bytes
      change (p.ptr.thin_pointer.addr - ba) + (n * sz.raw : Int) ≤ asz.bytes at hp3
      exact Int.le_trans (Int.add_le_add_left hle_int _) hp3
    · iexact Hi

/-- Zero-offset / empty-slice `ptr_inbounds_alive` accessor for `shrSlicePlace`. -/
theorem shrSlicePlace_nil_ptr_inbounds_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (elem : PolyTyId) :
    shrSlicePlace κ γt q p elem [] ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer 0 dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer 0 dq -∗
          shrSlicePlace κ γt q p elem []) := by
  iintro Hsl
  iexists .discard
  isplitr [Hsl]
  · unfold ptr_inbounds_alive; simp only [↓reduceIte]; itrivial
  · iintro _; iexact Hsl

/-- Zero-offset / empty-slice `ptr_inbounds_alive` accessor for `ownSlicePlace`. -/
theorem ownSlicePlace_nil_ptr_inbounds_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) :
    ownSlicePlace κ γt p elem [] ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer 0 dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer 0 dq -∗
          ownSlicePlace κ γt p elem []) := by
  iintro Hsl
  iexists .discard
  isplitr [Hsl]
  · unfold ptr_inbounds_alive; simp only [↓reduceIte]; itrivial
  · iintro _; iexact Hsl

omit [LLBCBaseGS GF] in
private theorem live_typed_slice_pts_ptr_inbounds_acc (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (dq0 : DFrac) (mvs : List MrValue) (elemTy : Ty) {sz : Size} {al : Align}
    (hlay : elemTy.layout? T = some (.Sized sz al)) {k : Nat}
    (hk_pos : 0 < k) (hsz_pos : 0 < sz.bytesNat) (hk : k ≤ mvs.length) :
    live_typed_slice_pts T env p dq0 mvs elemTy ∗ live_place_inbounds T p ⟨k * sz.raw⟩ ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq -∗
          live_typed_slice_pts T env p dq0 mvs elemTy) := by
  have hmpos : mvs.length * sz.bytesNat > 0 := Nat.mul_pos (Nat.lt_of_lt_of_le hk_pos hk) hsz_pos
  have hoff_gt : sz.bytes * Int.ofNat k > 0 := by
    have : (0 : Int) < (sz.raw : Int) * (k : Int) := by exact_mod_cast Nat.mul_pos hsz_pos hk_pos
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact this
  have hoff_ne : sz.bytes * Int.ofNat k ≠ 0 := Int.ne_of_gt hoff_gt
  have hzero_raw : (⟨k * sz.raw⟩ : Size).bytesNat ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hk_pos hsz_pos)
  have hinb_eq : live_place_inbounds (T := T) (GF := GF) p ⟨k * sz.raw⟩ =
      iprop(∃ id kind ba asz aal,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - ba ∧
          (p.ptr.thin_pointer.addr - ba) + (⟨k * sz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
        alloc_info (T := T) id kind ba asz aal) := by
    unfold live_place_inbounds; simp only [hzero_raw, ↓reduceIte]
  have hpi_eq : ∀ dq', (ptr_inbounds_alive (T := T) (GF := GF)
        p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq' : IProp GF) =
      iprop(∃ id kind base_addr alloc_sz alloc_al,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - base_addr ∧
          (p.ptr.thin_pointer.addr - base_addr) + ((sz.bytes * Int.ofNat k).natAbs : Int) ≤ alloc_sz.bytes⌝ ∗
        alloc_info (T := T) id kind base_addr alloc_sz alloc_al ∗
        alloc_alive (T := T) id kind alloc_sz dq') := by
    intro dq'; unfold ptr_inbounds_alive; simp only [hoff_ne, hoff_gt, ↓reduceIte]
  iintro ⟨Hts, #Hinb⟩
  icases live_typed_slice_pts_with_alive_acc env p dq0 mvs elemTy sz al hlay hmpos $$ Hts with
    ⟨%id, %kind, %ba, %asz, %aal, ⟨%hprov, _⟩, #Hinfo, Hpts, Hal, Hclose⟩
  have hinb_ent : live_place_inbounds (T := T) (GF := GF) p ⟨k * sz.raw⟩ ⊢
      iprop(∃ id kind ba asz aal,
        ⌜p.ptr.thin_pointer.provenance = some (id, ()) ∧
          0 ≤ p.ptr.thin_pointer.addr - ba ∧
          (p.ptr.thin_pointer.addr - ba) + (⟨k * sz.raw⟩ : Size).bytes ≤ asz.bytes⌝ ∗
        alloc_info (T := T) id kind ba asz aal) := by rw [hinb_eq]
  icases hinb_ent $$ Hinb with ⟨%id0, %kind0, %ba0, %asz0, %aal0, ⟨%hprov0, %hge0, %hle0⟩, #Hinfo0⟩
  have hid : id = id0 := by rw [hprov0] at hprov; cases hprov; rfl
  subst hid
  ihave %heq := alloc_info_agree (T := T) id kind kind0 ba ba0 asz asz0 aal aal0 $$ Hinfo Hinfo0
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  let dq_al := scaleDFrac dq0 (qpMulNat (mvs.length * sz.bytesNat) hmpos (qp_nat_inv_default asz.bytesNat))
  iexists dq_al
  isplitl [Hal]
  · rw [hpi_eq dq_al]
    have hlen_nat : ((sz.bytes * Int.ofNat k).natAbs : Int) = (⟨k * sz.raw⟩ : Size).bytes := by
      have hnn : 0 ≤ sz.bytes * Int.ofNat k := Int.le_of_lt hoff_gt
      rw [Int.natAbs_of_nonneg hnn]
      simp only [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_comm]
    iexists id, kind, ba, asz, aal
    isplitr; · { ipureintro; refine ⟨hprov0, hge0, ?_⟩; rw [hlen_nat]; exact hle0 }
    iframe Hinfo0 Hal
  · rw [hpi_eq dq_al]
    iintro ⟨%id', %k', %ba', %asz', %aal', ⟨%hprov', _⟩, #Hi', Hal'⟩
    have hid' : id = id' := by rw [hprov'] at hprov; cases hprov; rfl
    subst hid'
    ihave %heq' := alloc_info_agree (T := T) id kind k' ba ba' asz asz' aal aal' $$ Hinfo0 Hi'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
    iapply Hclose $$ Hpts Hal'

omit [LLBCBaseGS GF] in
private theorem ptr_inbounds_alive_zero_of_mul {P : IProp GF} (p : MrPlace) (sz : Size) {k : Nat}
    (hzero : k * sz.bytesNat = 0) :
    P ⊢@{IProp GF} ∃ dq : DFrac,
      ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq ∗
      (ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq -∗ P) := by
  have hmul0 : sz.bytes * Int.ofNat k = 0 := by
    have h0 : sz.bytesNat * k = 0 := by rw [Nat.mul_comm]; exact hzero
    have : (sz.raw : Int) * (k : Int) = 0 := by exact_mod_cast h0
    simp only [Size.bytes, Int.ofNat_eq_natCast]; exact this
  iintro HP; iexists .discard; isplitr [HP]
  · unfold ptr_inbounds_alive; simp only [hmul0, ↓reduceIte]; itrivial
  · iintro _; iexact HP

/-- Frame-preserving `ptr_inbounds_alive` accessor for `shrSlicePlace` at byte offset `sz.bytes * k`
    (`k ≤ vs.length`). Matches the exact shape consumed by `PlaceWP.lplace_index_slice` (at `k = i`)
    and `PlaceWP.lplace_deref_safe` (at `k = vs.length`). Uses `LivePlaceDst.live_typed_slice_pts_with_alive_acc`
    for `alloc_alive`/`alloc_info` and `live_place_inbounds T p ⟨k * sz.raw⟩` (which is `emp` when
    `k = 0` or `sz.bytesNat = 0`) for the in-bounds address witness. -/
theorem shrSlicePlace_ptr_inbounds_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {k : Nat} (hk : k ≤ vs.length)
    (helem_iff : ∀ (q' : Qp) (p' : MrPlace) (v' : LLBCVal),
      shrValPlace κ γt q' p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own q') mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    shrSlicePlace κ γt q p elem vs ∗ live_place_inbounds T p ⟨k * sz.raw⟩ ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq -∗
          shrSlicePlace κ γt q p elem vs) := by
  by_cases hzero : k * sz.bytesNat = 0
  · iintro ⟨Hsl, _⟩; iapply ptr_inbounds_alive_zero_of_mul p sz hzero; iexact Hsl
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < sz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hne : vs ≠ [] := fun h => by subst h; simp at hk; exact absurd hk (Nat.ne_of_gt hk_pos)
    iintro ⟨Hsl, Hinb⟩
    icases shrSlicePlace_meta κ γt q p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
    have hbridge := shrSlicePlace_iff_live_typed_slice_pts κ γt q p elem hres hlay vs hne
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 helem_iff
    icases hbridge.mp $$ Hsl' with ⟨%mvs, %hmvs, Hc, Hts⟩
    icases live_typed_slice_pts_ptr_inbounds_acc pc.env p (.own q) mvs rty.ty hlay
        hk_pos hsz_pos (hmvs ▸ hk) $$ [Hts Hinb] with ⟨%dq, Hpi, Hclose⟩
    · iframe Hts Hinb
    iexists dq; isplitl [Hpi]; · iexact Hpi
    iintro Hpi; iapply hbridge.mpr
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply Hclose $$ Hpi

/-- Primitive-element specialization of `shrSlicePlace_ptr_inbounds_acc` (e.g. `&[u64]` in
    `slice_sum`). -/
theorem shrSlicePlace_prim_ptr_inbounds_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle elem = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {k : Nat} (hk : k ≤ vs.length) :
    shrSlicePlace κ γt q p elem vs ∗ live_place_inbounds T p ⟨k * sz.raw⟩ ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq -∗
          shrSlicePlace κ γt q p elem vs) :=
  shrSlicePlace_ptr_inbounds_acc κ γt q p elem hres hlay vs hk
    (fun q' p' v' => shrValPlace_prim_iff κ hres hgp hprim γt q' p' v')

/-- Frame-preserving `ptr_inbounds_alive` accessor for `ownSlicePlace` at byte offset `sz.bytes * k`
    (`k ≤ vs.length`). -/
theorem ownSlicePlace_ptr_inbounds_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {k : Nat} (hk : k ≤ vs.length)
    (helem_iff : ∀ (p' : MrPlace) (v' : LLBCVal), v' ∈ vs →
      ownValPlace κ γt p' elem v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p' (.own 1) mv rty.ty ∗
          concretizesPoly κ elem v' mv) :
    ownSlicePlace κ γt p elem vs ∗ live_place_inbounds T p ⟨k * sz.raw⟩ ⊢@{IProp GF}
      ∃ dq : DFrac,
        ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq ∗
        (ptr_inbounds_alive T p.ptr.thin_pointer (sz.bytes * Int.ofNat k) dq -∗
          ownSlicePlace κ γt p elem vs) := by
  by_cases hzero : k * sz.bytesNat = 0
  · iintro ⟨Hsl, _⟩; iapply ptr_inbounds_alive_zero_of_mul p sz hzero; iexact Hsl
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hsz_pos : 0 < sz.bytesNat := Nat.pos_of_ne_zero (fun h => hzero (by simp [h]))
    have hne : vs ≠ [] := fun h => by subst h; simp at hk; exact absurd hk (Nat.ne_of_gt hk_pos)
    iintro ⟨Hsl, Hinb⟩
    icases ownSlicePlace_meta κ γt p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
    have hbridge := ownSlicePlace_iff_live_typed_slice_pts κ γt p elem hres hlay vs hne
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 helem_iff
    icases hbridge.mp $$ Hsl' with ⟨%mvs, %hmvs, Hc, Hts⟩
    icases live_typed_slice_pts_ptr_inbounds_acc pc.env p (.own 1) mvs rty.ty hlay
        hk_pos hsz_pos (hmvs ▸ hk) $$ [Hts Hinb] with ⟨%dq, Hpi, Hclose⟩
    · iframe Hts Hinb
    iexists dq; isplitl [Hpi]; · iexact Hpi
    iintro Hpi; iapply hbridge.mpr
    iexists mvs; isplitr; · { ipureintro; exact hmvs }
    isplitl [Hc]; · iexact Hc
    iapply Hclose $$ Hpi

private theorem slice_computeSize_eq (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (sz : Size) (al : Align) (n : Nat)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat n))) :
    env.computeSize (.Slice sz al) p.ptr.metadata = .ret ⟨sz.bytesNat * n⟩ := by
  have hmul : sz.mulM (Int.ofNat n) = .ret ⟨sz.bytesNat * n⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (sz.bytes * Int.ofNat n < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (sz.bytes * Int.ofNat n).toNat } : Size) = _
    congr 1
  rw [hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
  dsimp only; rw [hmul]; rfl

private theorem slice_computeAlign_eq (env : GlobalEnv (BasicMem T)) (p : MrPlace)
    (sz : Size) (al : Align) (n : Nat)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat n))) :
    env.computeAlign (.Slice sz al) p.ptr.metadata = .ret al := by
  have hmul : sz.mulM (Int.ofNat n) = .ret ⟨sz.bytesNat * n⟩ := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ (sz.bytes * Int.ofNat n < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    change ITree.ret ({ raw := (sz.bytes * Int.ofNat n).toNat } : Size) = _
    congr 1
  rw [hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
  dsimp only; rw [hmul]; rfl

private theorem slice_index_facts_pure (env : GlobalEnv (BasicMem T))
    (p : MrPlace) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {i : Nat} (hi : i < vs.length)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)))
    (halign : p.aligned = true) (hal : al.isAligned p.ptr.thin_pointer.addr = true)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize T) = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hend_inb : SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat vs.length)
      .Unsigned (Target.ptrSize T) = true) :
    p.aligned = true ∧
      al.isAligned p.ptr.thin_pointer.addr = true ∧
      p.ptr.thin_pointer.addr ≠ 0 ∧
      p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
      (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true ∧
      0 ≤ Int.ofNat i ∧ Int.ofNat i < Int.ofNat vs.length ∧
      rty.ty.layout T = .ret (.Sized sz al) ∧
      (Ty.Slice rty.ty).layout T = .ret (.Slice sz al) ∧
      env.computeSize (.Slice sz al) p.ptr.metadata = .ret ⟨sz.bytesNat * vs.length⟩ ∧
      env.computeAlign (.Slice sz al) p.ptr.metadata = .ret al ∧
      SpecInt.inBounds (sz.bytes * Int.ofNat i) .Signed (Target.ptrSize T) = true ∧
      SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat i)
        .Unsigned (Target.ptrSize T) = true := by
  have hlay_ret : rty.ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T rty.ty (.Sized sz al) hlay
  have hsl_ret : (Ty.Slice rty.ty).layout T = .ret (.Slice sz al) := by
    unfold Ty.layout; change Specr.ITree.bind (rty.ty.layout T) _ = _; rw [hlay_ret]; rfl
  have hpos_ptr := dst_specInt_inBounds_pos_raw haddr_inb
  have haddr_nn : 0 ≤ p.ptr.thin_pointer.addr :=
    ((dst_specInt_inBounds_unsigned_iff hpos_ptr).mp haddr_inb).1
  have hsz_i_nn : 0 ≤ sz.bytes * Int.ofNat i :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsz_le : sz.bytes * Int.ofNat i ≤ sz.bytes * Int.ofNat vs.length := by
    refine Int.mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
    simp only [Int.ofNat_eq_natCast]; omega
  exact ⟨halign, hal, hnz, hmeta, husize, Int.natCast_nonneg _,
    (by simp only [Int.ofNat_eq_natCast]; omega), hlay_ret, hsl_ret,
    slice_computeSize_eq env p sz al vs.length hmeta,
    slice_computeAlign_eq env p sz al vs.length hmeta,
    dst_specInt_inBounds_signed_mono hsz_i_nn hsz_le hsz_inb,
    dst_specInt_inBounds_unsigned_mono (Int.add_nonneg haddr_nn hsz_i_nn)
      (Int.add_le_add_left hsz_le _) hend_inb⟩

/-- Extract slice layout, alignment, non-nullness, metadata, `computeSize`/`computeAlign`, and
    the Signed/Unsigned `inBounds` facts needed by `PlaceWP.lplace_index_slice` (and
    `lplace_deref_safe`) from `shrSlicePlace`. -/
theorem shrSlicePlace_index_facts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {i : Nat} (hi : i < vs.length)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize T) = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hend_inb : SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat vs.length)
      .Unsigned (Target.ptrSize T) = true) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      ⌜p.aligned = true ∧
        al.isAligned p.ptr.thin_pointer.addr = true ∧
        p.ptr.thin_pointer.addr ≠ 0 ∧
        p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true ∧
        0 ≤ Int.ofNat i ∧ Int.ofNat i < Int.ofNat vs.length ∧
        rty.ty.layout T = .ret (.Sized sz al) ∧
        (Ty.Slice rty.ty).layout T = .ret (.Slice sz al) ∧
        pc.env.computeSize (.Slice sz al) p.ptr.metadata = .ret ⟨sz.bytesNat * vs.length⟩ ∧
        pc.env.computeAlign (.Slice sz al) p.ptr.metadata = .ret al ∧
        SpecInt.inBounds (sz.bytes * Int.ofNat i) .Signed (Target.ptrSize T) = true ∧
        SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat i)
          .Unsigned (Target.ptrSize T) = true⌝ ∗
      shrSlicePlace κ γt q p elem vs := by
  iintro Hsl
  icases shrSlicePlace_meta κ γt q p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
  have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.1); subst rty'
  have hlay_eq : sz = sz' ∧ al = al' := by
    have h := Option.some.inj (hlay.symm.trans hp.2.1); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlay_eq
  isplitr
  · ipureintro
    exact slice_index_facts_pure pc.env p hlay vs hi hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 hsz_inb haddr_inb hend_inb
  · iexact Hsl'

/-- Owned-slice counterpart of `shrSlicePlace_index_facts`. -/
theorem ownSlicePlace_index_facts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) {i : Nat} (hi : i < vs.length)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize T) = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hend_inb : SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat vs.length)
      .Unsigned (Target.ptrSize T) = true) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      ⌜p.aligned = true ∧
        al.isAligned p.ptr.thin_pointer.addr = true ∧
        p.ptr.thin_pointer.addr ≠ 0 ∧
        p.ptr.metadata = some (.ElementCount (Int.ofNat vs.length)) ∧
        (IntType.usizeTy T).canRepresent (Int.ofNat vs.length) = true ∧
        0 ≤ Int.ofNat i ∧ Int.ofNat i < Int.ofNat vs.length ∧
        rty.ty.layout T = .ret (.Sized sz al) ∧
        (Ty.Slice rty.ty).layout T = .ret (.Slice sz al) ∧
        pc.env.computeSize (.Slice sz al) p.ptr.metadata = .ret ⟨sz.bytesNat * vs.length⟩ ∧
        pc.env.computeAlign (.Slice sz al) p.ptr.metadata = .ret al ∧
        SpecInt.inBounds (sz.bytes * Int.ofNat i) .Signed (Target.ptrSize T) = true ∧
        SpecInt.inBounds (p.ptr.thin_pointer.addr + sz.bytes * Int.ofNat i)
          .Unsigned (Target.ptrSize T) = true⌝ ∗
      ownSlicePlace κ γt p elem vs := by
  iintro Hsl
  icases ownSlicePlace_meta κ γt p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
  have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.1); subst rty'
  have hlay_eq : sz = sz' ∧ al = al' := by
    have h := Option.some.inj (hlay.symm.trans hp.2.1); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlay_eq
  isplitr
  · ipureintro
    exact slice_index_facts_pure pc.env p hlay vs hi hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 hsz_inb haddr_inb hend_inb
  · iexact Hsl'

omit [LLBCBaseGS GF] in
private theorem slice_val_valid_of_pure (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (sz : Size) (al : Align) (len : Nat) (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .Slice sz al) (hinh : pointee.inhabited = true)
    (hmeta : p.ptr.metadata = some (.ElementCount (Int.ofNat len)))
    (hal : al.isAligned p.ptr.thin_pointer.addr = true) (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (husize : (IntType.usizeTy T).canRepresent (Int.ofNat len) = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat len) .Signed (Target.ptrSize T) = true) :
    ⊢@{IProp GF} val_valid T env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) := by
  have hcsz : env.computeSize pointee.layout p.ptr.metadata = .ret ⟨sz.bytesNat * len⟩ := by
    rw [hpt_lay]; exact slice_computeSize_eq env p sz al len hmeta
  have hcal : env.computeAlign pointee.layout p.ptr.metadata = .ret al := by
    rw [hpt_lay]; exact slice_computeAlign_eq env p sz al len hmeta
  have hsz_bytes : (⟨sz.bytesNat * len⟩ : Size).bytes = sz.bytes * Int.ofNat len := by
    simp [Size.bytes, Size.bytesNat, Int.ofNat_eq_natCast, Int.natCast_mul]
  unfold val_valid ptr_valid
  isplitr; · ipureintro; exact haddr_inb
  isplitr
  · ipureintro; simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind, hmeta]; exact husize
  · dsimp only [PtrType.safePointee]
    iexists ⟨sz.bytesNat * len⟩, al
    ipureintro
    refine ⟨hcsz, hcal, ?_, hnz, hal, hinh⟩
    rw [hsz_bytes]; exact hsz_inb

/-- Derive persistent `val_valid` for a slice reference `&[elem]` (or `&mut [elem]`) from
    `shrSlicePlace`, keeping the view. -/
theorem shrSlicePlace_val_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .Slice sz al)
    (hinh : pointee.inhabited = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize T) = true) :
    shrSlicePlace κ γt q p elem vs ⊢@{IProp GF}
      val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) ∗
      shrSlicePlace κ γt q p elem vs := by
  iintro Hsl
  icases shrSlicePlace_meta κ γt q p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
  have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.1); subst rty'
  have hlay_eq : sz = sz' ∧ al = al' := by
    have h := Option.some.inj (hlay.symm.trans hp.2.1); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlay_eq
  isplitr [Hsl']
  · iapply (slice_val_valid_of_pure pc.env p sz al vs.length mutbl pointee hpt_lay hinh
      hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 haddr_inb hsz_inb)
  · iexact Hsl'

/-- Owned-slice counterpart of `shrSlicePlace_val_valid`. -/
theorem ownSlicePlace_val_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (elem : PolyTyId) {rty : ResolvedTy} {sz : Size} {al : Align}
    (hres : κ.resolvePoly? elem false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (vs : List LLBCVal) (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .Slice sz al)
    (hinh : pointee.inhabited = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds (sz.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize T) = true) :
    ownSlicePlace κ γt p elem vs ⊢@{IProp GF}
      val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) ∗
      ownSlicePlace κ γt p elem vs := by
  iintro Hsl
  icases ownSlicePlace_meta κ γt p elem vs $$ Hsl with ⟨⟨%rty', %sz', %al', %hp⟩, Hsl'⟩
  have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.1); subst rty'
  have hlay_eq : sz = sz' ∧ al = al' := by
    have h := Option.some.inj (hlay.symm.trans hp.2.1); cases h; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlay_eq
  isplitr [Hsl']
  · iapply (slice_val_valid_of_pure pc.env p sz al vs.length mutbl pointee hpt_lay hinh
      hp.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2 haddr_inb hsz_inb)
  · iexact Hsl'

end SliceViews

/-! ## Section 2: Trait-Object Views (`ownDynPlace`, `shrDynPlace`) -/

section DynTraitViews

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Derived owned trait-object view for `dyn Trait` at wide place `p` backed by concrete type
    `implPty` (resolved with `allowPointeeOnly = false`), trait `traitName`, and vtable `vtName`,
    mirroring `LivePlaceDst.live_trait_object_pts`.

    - **Trait identity**: `vtable.trait_name = traitName` is recorded in the pure part.
    - **Method coherence**: Deliberately NOT encoded here; callers supply a separate persistent
      method-spec predicate certifying that `vtable.methods` implements `traitName` for `implPty`
      at dispatch time.
    - **Non-goal**: `ValOwnFix` makes `.DynTrait` pointees `False`, so `ownVal` of `&dyn Trait`
      is `False` and specs must use `ownDynPlace` directly. -/
noncomputable def ownDynPlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) : IProp GF :=
  iprop(∃ vtPtr vtable rty sz al,
    ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
      pc.env.vtable_ptrs.get vtName = some vtPtr ∧
      pc.env.prog.vtables.get vtName = some vtable ∧
      (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
      vtable.trait_name = traitName ∧
      κ.resolvePoly? implPty false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      vtable.size = sz ∧
      vtable.align = al⌝ ∗
    ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v)

/-- Derived fractional shared trait-object view for `dyn Trait` at wide place `p` backed by
    concrete type `implPty` (resolved with `allowPointeeOnly = false`), trait `traitName`, and
    vtable `vtName`, mirroring `LivePlaceDst.live_trait_object_pts`.

    - **Trait identity**: `vtable.trait_name = traitName` is recorded in the pure part.
    - **Method coherence**: Deliberately NOT encoded here; callers supply a separate persistent
      method-spec predicate certifying that `vtable.methods` implements `traitName` for `implPty`
      at dispatch time.
    - **Non-goal**: `ValOwnFix` makes `.DynTrait` pointees `False`, so `shrVal` of `&dyn Trait`
      is `False` and specs must use `shrDynPlace` directly. -/
noncomputable def shrDynPlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) : IProp GF :=
  iprop(∃ vtPtr vtable rty sz al,
    ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
      pc.env.vtable_ptrs.get vtName = some vtPtr ∧
      pc.env.prog.vtables.get vtName = some vtable ∧
      (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
      vtable.trait_name = traitName ∧
      κ.resolvePoly? implPty false 64 = .ok rty ∧
      rty.ty.layout? T = some (.Sized sz al) ∧
      vtable.size = sz ∧
      vtable.align = al⌝ ∗
    shrValPlace κ γt q { p with ptr := p.ptr.thin_pointer.widen none } implPty v)

/-! ### Unsizing Coercions `&T → &dyn Trait` -/

/-- Unsizing coercion `&T → &dyn Trait` for `shrValPlace`, widening a thin place `p`
    (`p.ptr.metadata = none`) with `some (.VTablePointer vtPtr)`. -/
theorem shrValPlace_to_shrDynPlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable)
    (rty : ResolvedTy) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none)
    (hvt_ptr : pc.env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : pc.env.prog.vtables.get vtName = some vtable)
    (hfrom : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (htrait : vtable.trait_name = traitName)
    (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al) :
    shrValPlace κ γt q p implPty v ⊢@{IProp GF}
      shrDynPlace κ γt q
        { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
        traitName vtName implPty v := by
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
  have hp_eq : ({ p_wide with ptr := p_wide.ptr.thin_pointer.widen none } : MrPlace) = p := by
    rcases p with ⟨⟨tp, m⟩, aligned⟩
    dsimp only at hmeta
    subst hmeta
    rfl
  unfold shrDynPlace
  iintro Hshr
  iexists vtPtr, vtable, rty, sz, al
  isplitr [Hshr]
  · ipureintro; exact ⟨rfl, hvt_ptr, hvt, hfrom, htrait, hres, hlay, hsz, hal⟩
  · rw [hp_eq]; iexact Hshr

/-- Unsizing coercion `&T → &dyn Trait` for `ownValPlace`, widening a thin place `p`
    (`p.ptr.metadata = none`) with `some (.VTablePointer vtPtr)`. -/
theorem ownValPlace_to_ownDynPlace (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) (vtPtr : ThinPointer (BasicProvenance Unit)) (vtable : VTable)
    (rty : ResolvedTy) (sz : Size) (al : Align)
    (hmeta : p.ptr.metadata = none)
    (hvt_ptr : pc.env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : pc.env.prog.vtables.get vtName = some vtable)
    (hfrom : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (htrait : vtable.trait_name = traitName)
    (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hsz : vtable.size = sz)
    (hal : vtable.align = al) :
    ownValPlace κ γt p implPty v ⊢@{IProp GF}
      ownDynPlace κ γt
        { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
        traitName vtName implPty v := by
  let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
  have hp_eq : ({ p_wide with ptr := p_wide.ptr.thin_pointer.widen none } : MrPlace) = p := by
    rcases p with ⟨⟨tp, m⟩, aligned⟩
    dsimp only at hmeta
    subst hmeta
    rfl
  unfold ownDynPlace
  iintro Hown
  iexists vtPtr, vtable, rty, sz, al
  isplitr [Hown]
  · ipureintro; exact ⟨rfl, hvt_ptr, hvt, hfrom, htrait, hres, hlay, hsz, hal⟩
  · rw [hp_eq]; iexact Hown

/-! ### Fractionality for `shrDynPlace` -/

theorem shrDynPlace_split (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q₁ q₂ : Qp) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) :
    shrDynPlace κ γt (q₁ + q₂) p traitName vtName implPty v ⊣⊢@{IProp GF}
      shrDynPlace κ γt q₁ p traitName vtName implPty v ∗
      shrDynPlace κ γt q₂ p traitName vtName implPty v := by
  let p_thin : MrPlace := { p with ptr := p.ptr.thin_pointer.widen none }
  have hfrac := shrValPlace_fractional hSemWf κ γt p_thin implPty v
  unfold shrDynPlace
  isplit
  · iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hshr⟩
    icases (hfrac.fractional q₁ q₂).mp $$ Hshr with ⟨H1, H2⟩
    isplitl [H1]
    · iexists vtPtr, vt, rty, sz, al; isplitr; · { ipureintro; exact hp }
      iexact H1
    · iexists vtPtr, vt, rty, sz, al; isplitr; · { ipureintro; exact hp }
      iexact H2
  · iintro ⟨⟨%vtPtr₁, %vt₁, %rty₁, %sz₁, %al₁, %hp₁, H1⟩,
      ⟨%vtPtr₂, %vt₂, %rty₂, %sz₂, %al₂, %hp₂, H2⟩⟩
    iexists vtPtr₁, vt₁, rty₁, sz₁, al₁
    isplitr; · { ipureintro; exact hp₁ }
    iapply (hfrac.fractional q₁ q₂).mpr
    iframe H1 H2

theorem shrDynPlace_combine (hSemWf : SemCtxPredsWf sem)
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q₁ q₂ : Qp) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) :
    shrDynPlace κ γt q₁ p traitName vtName implPty v ∗
      shrDynPlace κ γt q₂ p traitName vtName implPty v ⊢@{IProp GF}
      shrDynPlace κ γt (q₁ + q₂) p traitName vtName implPty v :=
  (shrDynPlace_split hSemWf κ γt q₁ q₂ p traitName vtName implPty v).2

instance instFractionalShrDynPlace [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) :
    Fractional (PROP := IProp GF) (fun q => shrDynPlace κ γt q p traitName vtName implPty v) where
  fractional q₁ q₂ := shrDynPlace_split hSemWf.wf κ γt q₁ q₂ p traitName vtName implPty v

instance instAsFractionalShrDynPlace {ioΦ ioq} [hSemWf : HasSemCtxPredsWf sem]
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) (shrDynPlace κ γt q p traitName vtName implPty v) ioΦ
      (fun r => shrDynPlace κ γt r p traitName vtName implPty v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := ⟨fun q₁ q₂ => shrDynPlace_split hSemWf.wf κ γt q₁ q₂ p traitName vtName implPty v⟩

/-! ### Vtable Metadata Extraction and Concrete Opening/Closing (without Method Coherence) -/

/-- Non-destructively extract vtable/metadata/layout/trait-name witnesses from `shrDynPlace`. -/
theorem shrDynPlace_extract_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      shrDynPlace κ γt q p traitName vtName implPty v := by
  unfold shrDynPlace
  iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hshr⟩
  isplitr [Hshr]
  · iexists vtPtr, vt, rty, sz, al; ipureintro; exact hp
  · iexists vtPtr, vt, rty, sz, al; isplitr; · { ipureintro; exact hp }
    iexact Hshr

/-- Non-destructively extract vtable/metadata/layout/trait-name witnesses from `ownDynPlace`. -/
theorem ownDynPlace_extract_vtable (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    ownDynPlace κ γt p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      ownDynPlace κ γt p traitName vtName implPty v := by
  unfold ownDynPlace
  iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hown⟩
  isplitr [Hown]
  · iexists vtPtr, vt, rty, sz, al; ipureintro; exact hp
  · iexists vtPtr, vt, rty, sz, al; isplitr; · { ipureintro; exact hp }
    iexact Hown

/-- Open `shrDynPlace` to thin-pointer `shrValPlace` and all vtable/metadata/layout/trait-name facts. -/
theorem shrDynPlace_to_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      shrValPlace κ γt q { p with ptr := p.ptr.thin_pointer.widen none } implPty v := by
  unfold shrDynPlace
  iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hshr⟩
  isplitr [Hshr]
  · iexists vtPtr, vt, rty, sz, al; ipureintro; exact hp
  · iexact Hshr

/-- Open `ownDynPlace` to thin-pointer `ownValPlace` and all vtable/metadata/layout/trait-name facts. -/
theorem ownDynPlace_to_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    ownDynPlace κ γt p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v := by
  unfold ownDynPlace
  iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hown⟩
  isplitr [Hown]
  · iexists vtPtr, vt, rty, sz, al; ipureintro; exact hp
  · iexact Hown

theorem shrDynPlace_of_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    (∃ vtPtr vtable rty sz al,
      ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
        pc.env.vtable_ptrs.get vtName = some vtPtr ∧
        pc.env.prog.vtables.get vtName = some vtable ∧
        (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
        vtable.trait_name = traitName ∧
        κ.resolvePoly? implPty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al) ∧
        vtable.size = sz ∧
        vtable.align = al⌝) ∗
    shrValPlace κ γt q { p with ptr := p.ptr.thin_pointer.widen none } implPty v ⊢@{IProp GF}
      shrDynPlace κ γt q p traitName vtName implPty v := by
  unfold shrDynPlace
  iintro ⟨⟨%vtPtr, %vt, %rty, %sz, %al, %hp⟩, Hshr⟩
  iexists vtPtr, vt, rty, sz, al
  isplitr; · { ipureintro; exact hp }
  iexact Hshr

theorem ownDynPlace_of_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    (∃ vtPtr vtable rty sz al,
      ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
        pc.env.vtable_ptrs.get vtName = some vtPtr ∧
        pc.env.prog.vtables.get vtName = some vtable ∧
        (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
        vtable.trait_name = traitName ∧
        κ.resolvePoly? implPty false 64 = .ok rty ∧
        rty.ty.layout? T = some (.Sized sz al) ∧
        vtable.size = sz ∧
        vtable.align = al⌝) ∗
    ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v ⊢@{IProp GF}
      ownDynPlace κ γt p traitName vtName implPty v := by
  unfold ownDynPlace
  iintro ⟨⟨%vtPtr, %vt, %rty, %sz, %al, %hp⟩, Hown⟩
  iexists vtPtr, vt, rty, sz, al
  isplitr; · { ipureintro; exact hp }
  iexact Hown

theorem shrDynPlace_iff_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊣⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      shrValPlace κ γt q { p with ptr := p.ptr.thin_pointer.widen none } implPty v :=
  ⟨shrDynPlace_to_concrete κ γt q p traitName vtName implPty v,
   shrDynPlace_of_concrete κ γt q p traitName vtName implPty v⟩

theorem ownDynPlace_iff_concrete (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    ownDynPlace κ γt p traitName vtName implPty v ⊣⊢@{IProp GF}
      (∃ vtPtr vtable rty sz al,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          pc.env.vtable_ptrs.get vtName = some vtPtr ∧
          pc.env.prog.vtables.get vtName = some vtable ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable) ∧
          vtable.trait_name = traitName ∧
          κ.resolvePoly? implPty false 64 = .ok rty ∧
          rty.ty.layout? T = some (.Sized sz al) ∧
          vtable.size = sz ∧
          vtable.align = al⌝) ∗
      ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v :=
  ⟨ownDynPlace_to_concrete κ γt p traitName vtName implPty v,
   ownDynPlace_of_concrete κ γt p traitName vtName implPty v⟩

/-- Frame-preserving accessor opening `ownDynPlace` to thin-pointer `ownValPlace`, allowing
    mutation to any new concrete `v'`. -/
theorem ownDynPlace_acc (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) :
    ownDynPlace κ γt p traitName vtName implPty v ⊢@{IProp GF}
      ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v ∗
      (∀ v' : LLBCVal,
        ownValPlace κ γt { p with ptr := p.ptr.thin_pointer.widen none } implPty v' -∗
        ownDynPlace κ γt p traitName vtName implPty v') := by
  unfold ownDynPlace
  iintro ⟨%vtPtr, %vt, %rty, %sz, %al, %hp, Hown⟩
  isplitl [Hown]; · iexact Hown
  iintro %v' Hown'
  iexists vtPtr, vt, rty, sz, al
  isplitr; · { ipureintro; exact hp }
  iexact Hown'

/-- Extract `val_valid` for the vtable metadata pointer and all metadata/trait-name witnesses
    required by `ExprOpsWP.lval_getMetadata_vtable` from `shrDynPlace`, keeping the view
    (LLBC analogue of `LivePlaceDst.live_trait_object_pts_vtable_valid`). -/
theorem shrDynPlace_vtable_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal)
    (hinb : ∀ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr →
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vt,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
          vt.trait_name = traitName⌝ ∗
        val_valid T pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName))) ∗
      shrDynPlace κ γt q p traitName vtName implPty v := by
  iintro Hdyn
  icases shrDynPlace_extract_vtable κ γt q p traitName vtName implPty v $$ Hdyn with
    ⟨⟨%vtPtr, %vt, %rty, %sz, %al, ⟨%hmeta, %hvt_ptr, _, %hfrom, %htrait, _⟩⟩, Hdyn'⟩
  have hvt_inb := hinb vtPtr hvt_ptr
  isplitr [Hdyn']
  · iexists vtPtr, vt
    isplitr; · { ipureintro; exact ⟨hmeta, hvt_inb, hfrom, htrait⟩ }
    iapply (IrisExt.val_valid_vtablePtr pc.env vtPtr traitName vt hvt_inb hfrom htrait)
    itrivial
  · iexact Hdyn'

/-- Owned counterpart of `shrDynPlace_vtable_valid`. -/
theorem ownDynPlace_vtable_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal)
    (hinb : ∀ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr →
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true) :
    ownDynPlace κ γt p traitName vtName implPty v ⊢@{IProp GF}
      (∃ vtPtr vt,
        ⌜p.ptr.metadata = some (.VTablePointer vtPtr) ∧
          SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true ∧
          (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vt) ∧
          vt.trait_name = traitName⌝ ∗
        val_valid T pc.env (.Ptr (vtPtr.widen none)) (.Ptr (.VTablePtr traitName))) ∗
      ownDynPlace κ γt p traitName vtName implPty v := by
  iintro Hdyn
  icases ownDynPlace_extract_vtable κ γt p traitName vtName implPty v $$ Hdyn with
    ⟨⟨%vtPtr, %vt, %rty, %sz, %al, ⟨%hmeta, %hvt_ptr, _, %hfrom, %htrait, _⟩⟩, Hdyn'⟩
  have hvt_inb := hinb vtPtr hvt_ptr
  isplitr [Hdyn']
  · iexists vtPtr, vt
    isplitr; · { ipureintro; exact ⟨hmeta, hvt_inb, hfrom, htrait⟩ }
    iapply (IrisExt.val_valid_vtablePtr pc.env vtPtr traitName vt hvt_inb hfrom htrait)
    itrivial
  · iexact Hdyn'

omit [LLBCBaseGS GF] in
private theorem dyn_val_valid_of_pure (env : GlobalEnv (BasicMem T))
    (p : MrPlace) (traitName : TraitName) (vtPtr : ThinPointer (BasicProvenance Unit)) (vt : VTable)
    (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .TraitObject traitName) (hinh : pointee.inhabited = true)
    (hmeta : p.ptr.metadata = some (.VTablePointer vtPtr))
    (hfrom : (env.vtableFromPtr vtPtr).run = .ret (.ok vt)) (htrait : vt.trait_name = traitName)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (hinb_vt : SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : SpecInt.inBounds vt.size.bytes .Signed (Target.ptrSize T) = true)
    (hal : vt.align.isAligned p.ptr.thin_pointer.addr = true) :
    ⊢@{IProp GF} val_valid T env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) := by
  have hvtl : env.vtableLookup vtPtr = .ret vt := IrisExt.vtableLookup_of_vtableFromPtr env vtPtr vt hfrom
  have hcsz : env.computeSize pointee.layout p.ptr.metadata = .ret vt.size := by
    rw [hpt_lay, hmeta]; unfold GlobalEnv.computeSize LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  have hcal : env.computeAlign pointee.layout p.ptr.metadata = .ret vt.align := by
    rw [hpt_lay, hmeta]; unfold GlobalEnv.computeAlign LayoutStrategy.computeSizeAndAlign
    dsimp only; rw [hvtl]; rfl
  unfold val_valid ptr_valid
  isplitr; · ipureintro; exact haddr_inb
  isplitr
  · ipureintro
    simp only [PtrType.metaKind, hpt_lay, LayoutStrategy.metaKind, hmeta]
    exact ⟨hinb_vt, vt, hfrom, htrait⟩
  · dsimp only [PtrType.safePointee]
    iexists vt.size, vt.align; ipureintro; exact ⟨hcsz, hcal, hsz_inb, hnz, hal, hinh⟩

/-- Derive persistent `val_valid` for a `&dyn Trait` (or `&mut dyn Trait`) reference from
    `shrDynPlace`, keeping the view. -/
theorem shrDynPlace_val_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .TraitObject traitName)
    (hinh : pointee.inhabited = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (hinb_vt : ∀ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr →
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : ∀ vt, pc.env.prog.vtables.get vtName = some vt →
      SpecInt.inBounds vt.size.bytes .Signed (Target.ptrSize T) = true)
    (hal : ∀ vt, pc.env.prog.vtables.get vtName = some vt →
      vt.align.isAligned p.ptr.thin_pointer.addr = true) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊢@{IProp GF}
      val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) ∗
      shrDynPlace κ γt q p traitName vtName implPty v := by
  iintro Hdyn
  icases shrDynPlace_extract_vtable κ γt q p traitName vtName implPty v $$ Hdyn with
    ⟨⟨%vtPtr, %vt, %rty, %sz, %al, ⟨%hmeta, %hvt_ptr, %hvt, %hfrom, %htrait, _⟩⟩, Hdyn'⟩
  isplitr [Hdyn']
  · iapply (dyn_val_valid_of_pure pc.env p traitName vtPtr vt mutbl pointee hpt_lay hinh hmeta hfrom
      htrait haddr_inb hnz (hinb_vt vtPtr hvt_ptr) (hsz_inb vt hvt) (hal vt hvt))
  · iexact Hdyn'

/-- Owned counterpart of `shrDynPlace_val_valid`. -/
theorem ownDynPlace_val_valid (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) (mutbl : Mutability) (pointee : PointeeInfo)
    (hpt_lay : pointee.layout = .TraitObject traitName)
    (hinh : pointee.inhabited = true)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (hinb_vt : ∀ vtPtr, pc.env.vtable_ptrs.get vtName = some vtPtr →
      SpecInt.inBounds vtPtr.addr .Unsigned (Target.ptrSize T) = true)
    (hsz_inb : ∀ vt, pc.env.prog.vtables.get vtName = some vt →
      SpecInt.inBounds vt.size.bytes .Signed (Target.ptrSize T) = true)
    (hal : ∀ vt, pc.env.prog.vtables.get vtName = some vt →
      vt.align.isAligned p.ptr.thin_pointer.addr = true) :
    ownDynPlace κ γt p traitName vtName implPty v ⊢@{IProp GF}
      val_valid T pc.env (.Ptr p.ptr) (.Ptr (.Ref mutbl pointee)) ∗
      ownDynPlace κ γt p traitName vtName implPty v := by
  iintro Hdyn
  icases ownDynPlace_extract_vtable κ γt p traitName vtName implPty v $$ Hdyn with
    ⟨⟨%vtPtr, %vt, %rty, %sz, %al, ⟨%hmeta, %hvt_ptr, %hvt, %hfrom, %htrait, _⟩⟩, Hdyn'⟩
  isplitr [Hdyn']
  · iapply (dyn_val_valid_of_pure pc.env p traitName vtPtr vt mutbl pointee hpt_lay hinh hmeta hfrom
      htrait haddr_inb hnz (hinb_vt vtPtr hvt_ptr) (hsz_inb vt hvt) (hal vt hvt))
  · iexact Hdyn'

/-! ### Bridges to `live_trait_object_pts` for Pure-Scalar & Plain-Struct Concrete Types -/

/-- General bridge between `shrDynPlace` and `live_trait_object_pts` for any concrete type
    whose `shrValPlace` equates to `live_place_pts ∗ concretizesPoly`. Requires `htrait` for
    the backward (`live_trait_object_pts → shrDynPlace`) direction. -/
theorem shrDynPlace_iff_live_trait_object_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) {rty : ResolvedTy} (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hconcrete_iff : ∀ p_thin : MrPlace,
      shrValPlace κ γt q p_thin implPty v ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p_thin (.own q) mv rty.ty ∗
          concretizesPoly κ implPty v mv) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        concretizesPoly κ implPty v mv ∗
        live_trait_object_pts T pc.env p (.own q) vtName rty.ty mv := by
  let p_thin : MrPlace := { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned }
  unfold shrDynPlace live_trait_object_pts
  isplit
  · iintro ⟨%vtPtr, %vt, %rty', %sz, %al, %hp, Hshr⟩
    have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.2.2.2.2.2.1); subst rty'
    icases (hconcrete_iff p_thin).mp $$ Hshr with ⟨%mv, Hpts, Hc⟩
    iexists mv; isplitl [Hc]; · iexact Hc
    iexists vtPtr, vt, sz, al
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
    iexact Hpts
  · iintro ⟨%mv, Hc, %vtPtr, %vt, %sz, %al, %hp, Hpts⟩
    iexists vtPtr, vt, rty, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, htrait vt hp.2.2.1, hres,
        hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    iapply (hconcrete_iff p_thin).mpr; iexists mv; iframe Hpts Hc

/-- General bridge between `ownDynPlace` and `live_trait_object_pts`. -/
theorem ownDynPlace_iff_live_trait_object_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) {rty : ResolvedTy} (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hconcrete_iff : ∀ p_thin : MrPlace,
      ownValPlace κ γt p_thin implPty v ⊣⊢@{IProp GF}
        ∃ mv : MrValue, live_place_pts T pc.env p_thin (.own 1) mv rty.ty ∗
          concretizesPoly κ implPty v mv) :
    ownDynPlace κ γt p traitName vtName implPty v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        concretizesPoly κ implPty v mv ∗
        live_trait_object_pts T pc.env p (.own 1) vtName rty.ty mv := by
  let p_thin : MrPlace := { ptr := p.ptr.thin_pointer.widen none, aligned := p.aligned }
  unfold ownDynPlace live_trait_object_pts
  isplit
  · iintro ⟨%vtPtr, %vt, %rty', %sz, %al, %hp, Hown⟩
    have hr : rty = rty' := Except.ok.inj (hres.symm.trans hp.2.2.2.2.2.1); subst rty'
    icases (hconcrete_iff p_thin).mp $$ Hown with ⟨%mv, Hpts, Hc⟩
    iexists mv; isplitl [Hc]; · iexact Hc
    iexists vtPtr, vt, sz, al
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩
    iexact Hpts
  · iintro ⟨%mv, Hc, %vtPtr, %vt, %sz, %al, %hp, Hpts⟩
    iexists vtPtr, vt, rty, sz, al
    isplitr
    · ipureintro
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, htrait vt hp.2.2.1, hres,
        hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    iapply (hconcrete_iff p_thin).mpr; iexists mv; iframe Hpts Hc

/-- Bridge from `shrDynPlace` to `live_trait_object_pts` for primitive/pure-scalar concrete types. -/
theorem shrDynPlace_prim_iff_live_trait_object_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    (v : LLBCVal) {rty : ResolvedTy} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle implPty = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        concretizesPoly κ implPty v mv ∗
        live_trait_object_pts T pc.env p (.own q) vtName rty.ty mv :=
  shrDynPlace_iff_live_trait_object_pts κ γt q p traitName vtName implPty v hres htrait
    (fun p_thin => shrValPlace_prim_iff κ hres hgp hprim γt q p_thin v)

/-- Bridge from `ownDynPlace` to `live_trait_object_pts` for primitive/pure-scalar concrete types. -/
theorem ownDynPlace_prim_iff_live_trait_object_pts (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    (p : MrPlace) (traitName : TraitName) (vtName : VTableName) (implPty : PolyTyId)
    {v : LLBCVal} {rty : ResolvedTy} {ptyDef : PolyTyDef}
    (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle implPty = .ok ptyDef)
    (hprim : isPrimScalarPolyDef ptyDef = true)
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hne : v ≠ .bot) (hno : v.hasOuterLoan = false) :
    ownDynPlace κ γt p traitName vtName implPty v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        concretizesPoly κ implPty v mv ∗
        live_trait_object_pts T pc.env p (.own 1) vtName rty.ty mv :=
  ownDynPlace_iff_live_trait_object_pts κ γt p traitName vtName implPty v hres htrait
    (fun p_thin => ownValPlace_prim_iff κ hres hgp hprim γt p_thin hne hno)

/-! ### Plain-Struct Concrete Type Bridge (e.g. `ConstVal(u64)`) -/

private theorem evalShrPlaceFieldList_iff_live_place_pts
    (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) (q : Qp) (p : MrPlace) :
    ∀ (fieldApps : List TyApp) (sizedFields : List (Offset × Ty)) (vs : List LLBCVal),
      sizedFields.length = fieldApps.length →
      (∀ (i : Nat) (hi1 : i < fieldApps.length) (hi2 : i < sizedFields.length)
          (p' : MrPlace) (v' : LLBCVal),
        (evalTyAppPreds κ (fieldApps[i]'hi1)).shrPlace γt q p' v' ⊣⊢@{IProp GF}
          ∃ mv : MrValue,
            live_place_pts T pc.env p' (.own q) mv (sizedFields[i]'hi2).2 ∗
            concretizesApp κ (fieldApps[i]'hi1) v' mv 64) →
      evalShrPlaceFieldList κ (evalTyAppPreds κ) fieldApps q p sizedFields γt vs 64 ⊣⊢@{IProp GF}
        ∃ mvs : List MrValue,
          ⌜vs.length = fieldApps.length ∧ mvs.length = fieldApps.length⌝ ∗
          ([∗list] f; mv ∈ sizedFields; mvs,
            live_place_pts T pc.env (placeOffset p f.1) (.own q) mv f.2) ∗
          concretizesList κ 64 fieldApps vs mvs
  | [], [], [], _, _ => by
    unfold evalShrPlaceFieldList concretizesList
    isplit
    · iintro _; iexists []; isplitr; · { ipureintro; exact ⟨rfl, rfl⟩ }
      rw [BigSepL2.bigSepL2_nil.to_eq]; isplitr <;> itrivial
    · iintro ⟨%mvs, ⟨_, %hmvs⟩, _, _⟩; cases mvs <;> simp at hmvs; itrivial
  | [], [], _ :: _, _, _ => by
    unfold evalShrPlaceFieldList; isplit; · { iintro %hf; cases hf }; · { iintro ⟨%mvs, ⟨%h, _⟩, _, _⟩; simp at h }
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _ => by
    unfold evalShrPlaceFieldList; isplit; · { iintro %hf; cases hf }; · { iintro ⟨%mvs, ⟨%h, _⟩, _, _⟩; simp at h }
  | ft :: fts, sf :: sfs, v :: vs, hlen, hstep => by
    have hlen' : sfs.length = fts.length := by simpa using hlen
    have h0 := hstep 0 (by simp) (by simp) (placeOffset p sf.1) v
    simp only [List.getElem_cons_zero] at h0
    have ih := evalShrPlaceFieldList_iff_live_place_pts κ γt q p fts sfs vs hlen'
      (fun i hi1 hi2 => hstep (i + 1) (by simp [hi1]) (by simp [hi2]))
    unfold evalShrPlaceFieldList; rw [evalTyAppPreds_shrPlace] at h0
    isplit
    · iintro ⟨Hf, Hfs⟩
      icases h0.mp $$ Hf with ⟨%mv, Hpts, Hc⟩
      icases ih.mp $$ Hfs with ⟨%mvs, ⟨%hvs, %hmvs⟩, Hptss, Hcs⟩
      iexists (mv :: mvs); isplitr; · { ipureintro; constructor <;> simp [hvs, hmvs] }
      rw [BigSepL2.bigSepL2_cons.to_eq]
      rw [show concretizesList κ 64 (ft :: fts) (v :: vs) (mv :: mvs) =
          iprop(concretizesApp κ ft v mv 64 ∗ concretizesList κ 64 fts vs mvs) from by
        conv => lhs; unfold concretizesList]
      isplitl [Hpts Hptss]; · iframe Hpts Hptss
      iframe Hc Hcs
    · iintro ⟨%mvs, ⟨%hvs, %hmvs⟩, Hptss, Hcs⟩
      cases mvs with
      | nil => simp at hmvs
      | cons mv mvs' =>
        have hP2 : ([∗list] f; mv0 ∈ (sf :: sfs); (mv :: mvs'),
              live_place_pts T pc.env (placeOffset p f.1) (.own q) mv0 f.2) ⊢@{IProp GF}
            live_place_pts T pc.env (placeOffset p sf.1) (.own q) mv sf.2 ∗
            ([∗list] f; mv0 ∈ sfs; mvs',
              live_place_pts T pc.env (placeOffset p f.1) (.own q) mv0 f.2) := by
          rw [BigSepL2.bigSepL2_cons.to_eq]
        have hC2 : concretizesList κ 64 (ft :: fts) (v :: vs) (mv :: mvs') ⊢@{IProp GF}
            concretizesApp κ ft v mv 64 ∗ concretizesList κ 64 fts vs mvs' := by
          conv => lhs; unfold concretizesList
        icases hP2 $$ Hptss with ⟨Hpts, Hptss'⟩
        icases hC2 $$ Hcs with ⟨Hc, Hcs'⟩
        isplitl [Hpts Hc]
        · iapply h0.mpr; iexists mv; iframe Hpts Hc
        · iapply ih.mpr; iexists mvs'
          isplitr; · { ipureintro; exact ⟨by simpa using hvs, by simpa using hmvs⟩ }
          iframe Hptss' Hcs'

private theorem tupleFieldsAligned_of_live_place_pts_struct
    (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {rty : ResolvedTy} {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hnotBox : adt.isBox = false) (hkind : adt.kind = .Struct fields)
    (hnotPack : ∀ pk, adt.repr.alignModif ≠ some (.Pack pk))
    (htup : rty.ty = .Tuple sizedFields head none)
    (p : MrPlace) (dq : DFrac) (mv : MrValue) :
    live_place_pts T pc.env p dq mv rty.ty ⊢@{IProp GF}
      ⌜tupleFieldsAligned T p sizedFields = true⌝ ∗ live_place_pts T pc.env p dq mv rty.ty := by
  have hres64 : κ.resolvePoly? id false (63 + 1) = .ok rty := hres
  obtain ⟨_, _, _, _, sizedFields', head', _,
    _, _, htup', _, _, _, _, _, halign_prop, _, _, _, _, _, _, _, _, _⟩ :=
    κ.resolvePoly?_struct_inv hgp hadt hnotBox hkind hres64
  rw [htup] at htup'; cases htup'
  have hlay_tup : rty.ty.layout? T = some (.Sized head.headSizeAndAlign.1 head.align) := by
    rw [htup]; rfl
  have ⟨hf_wf, _⟩ := Ty.wf_tuple_none T pc.env.prog sizedFields head
    (by rw [← htup]; exact κ.resolvePoly?_ty_wf hres)
  iintro Hpts
  icases live_place_pts_extract_place_meta pc.env p dq mv rty.ty $$ Hpts with
    ⟨⟨%aid, %off, #Hpm⟩, Hpts'⟩
  ihave %hal_head := (show place_meta T p rty.ty aid off ⊢@{IProp GF}
      ⌜head.align.isAligned p.ptr.thin_pointer.addr = true⌝ from by
    unfold place_meta; iintro ⟨%k, %ba, %asz, %aal, %s, %a, %hp, _⟩
    have hs : a = head.align := by have h := hp.2.2.2.1; rw [hlay_tup] at h; cases h; rfl
    ipureintro; rw [← hs]; exact hp.2.2.2.2.2) $$ Hpm
  isplitr
  · ipureintro; unfold tupleFieldsAligned; rw [List.all_eq_true]
    intro ⟨off, fty⟩ hf
    obtain ⟨_, fsz, fal, hfl, _⟩ := hf_wf (off, fty) hf
    obtain ⟨hle, hdvd⟩ := halign_prop hnotPack off fty fsz fal hf hfl
    rw [hfl]
    exact Align.isAligned_add_of_le_of_dvd hle hal_head hdvd
  · iexact Hpts'

/-- Shared place equivalence for non-packed plain structs whose fields satisfy
    `evalTyAppPreds_shrPlace` ↔ `live_place_pts ∗ concretizesApp`. -/
theorem shrValPlace_struct_iff (κ : InstCtx T GF pc sem) (γt : LLBCThreadId)
    {id : PolyTyId} {rty : ResolvedTy} {declId : Nat}
    {tArgs : List PolyTyId} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int}
    {rTraits' : List ResolvedTraitRef} {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? id false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields) (hnone : sem.adtEnv declId = none)
    (hnotBox : adt.isBox = false) (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (hnotPack : ∀ pk, adt.repr.alignModif ≠ some (.Pack pk))
    (hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv cArgs trArgs 63 =
      .ok (mConsts', rTraits'))
    (htup : rty.ty = .Tuple sizedFields head none) (hlen_sf : sizedFields.length = fields.length)
    (hfields_iff : ∀ (i : Nat) (hi1 : i < fields.length) (hi2 : i < sizedFields.length)
        (q' : Qp) (p' : MrPlace) (v' : LLBCVal),
      let subApps := mkAdtSubApps pc.bundle adt tArgs
        ((List.range κ.tyArgs.length).map .base) κ.constArgs ((List.range κ.traitArgs.length).map .clause)
      let subTrArgs := buildTraitArgs pc.bundle
        ((List.range κ.tyArgs.length).map .base) κ.constArgs ((List.range κ.traitArgs.length).map .clause)
        trArgs rTraits'
      let ft := TyApp.poly (fields[i]'hi1) subApps mConsts' subTrArgs
      (evalTyAppPreds κ ft).shrPlace γt q' p' v' ⊣⊢@{IProp GF}
        ∃ mv : MrValue,
          live_place_pts T pc.env p' (.own q') mv (sizedFields[i]'hi2).2 ∗
          concretizesApp κ ft v' mv 64)
    (q : Qp) (p : MrPlace) (v : LLBCVal) :
    shrValPlace κ γt q p id v ⊣⊢@{IProp GF}
      ∃ mv : MrValue, live_place_pts T pc.env p (.own q) mv rty.ty ∗ concretizesPoly κ id v mv := by
  have h1 : TyApp.resolve? T pc κ (TyApp.ofPoly κ id) false 64 = .ok rty :=
    (TyApp.resolve?_ofPoly pc κ id false 64).trans hres
  have hrl := resolveList?_ofPoly_base κ 64
  have htrs := resolveTraitArgs?_ofPoly_clause κ
  have hwf := κ.resolvePoly?_ty_wf hres; rw [htup] at hwf
  let tyApps0 := (List.range κ.tyArgs.length).map TyApp.base
  let trArgs0 : List (TraitArg TyApp) := (List.range κ.traitArgs.length).map TraitArg.clause
  let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps0 κ.constArgs trArgs0
  let subTrArgs := buildTraitArgs pc.bundle tyApps0 κ.constArgs trArgs0 trArgs rTraits'
  let fieldApps := fields.map (fun fid => TyApp.poly fid subApps mConsts' subTrArgs)
  have hlen_fa : sizedFields.length = fieldApps.length := by simpa [fieldApps] using hlen_sf
  have hct' : resolveConstsAndTraits T pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) }
      cArgs trArgs 63 = .ok (mConsts', rTraits') := hct
  have hct_local : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := κ.tyArgs.map (·.resolvedTy), constArgs := κ.constArgs,
        traitArgs := κ.traitArgs.map (·.resolvedRef) }
      cArgs trArgs 63 = .ok (mConsts', rTraits') := hct
  by_cases htup_v : ∃ vs, v = .tuple vs
  · rcases htup_v with ⟨vs, rfl⟩
    have hfl_iff := evalShrPlaceFieldList_iff_live_place_pts κ γt q p fieldApps sizedFields vs hlen_fa
      (fun i hi1 hi2 p' v' => by
        have hi1' : i < fields.length := by simpa [fieldApps] using hi1
        have hfa_i : fieldApps[i]'hi1 = TyApp.poly (fields[i]'hi1') subApps mConsts' subTrArgs := by simp [fieldApps]
        rw [hfa_i]; exact hfields_iff i hi1' hi2 q p' v')
    have hunfold_conc : concretizesPoly κ id (.tuple vs) =
        fun mv => match mv with
          | .Tuple mvs =>
            iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
              concretizesList κ 64 fieldApps vs mvs ∗ val_valid T pc.env (.Tuple mvs) rty.ty)
          | _ => iprop(⌜False⌝) := by
      funext mv; unfold concretizesPoly TyApp.ofPoly concretizesApp concretizesPolyApp
      unfold TyApp.ofPoly at h1
      dsimp only [fieldApps, subApps, subTrArgs]
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct', hnone, hnotBox, hnotUC, hkind,
        htup, tyApps0, trArgs0, Bool.false_eq_true, ↓reduceIte]
      cases mv <;> rfl
    isplit
    · iintro Hshr
      by_cases halign : tupleFieldsAligned T p sizedFields = true
      · by_cases hlen_vs : vs.length = fields.length
        · have hlen_pair : vs.length = sizedFields.length ∧ vs.length = fields.length :=
            ⟨hlen_vs.trans hlen_sf.symm, hlen_vs⟩
          have heq_shr := evalTyAppPreds_poly_shrPlace_struct_aligned κ h1 hrl htrs hgp hadt hkind hct
            hnone hnotBox hnotUC htup γt q p vs hlen_pair halign
          ihave Hshr' := (show shrValPlace κ γt q p id (.tuple vs) ⊢@{IProp GF}
              ∃ allocId off, place_meta T p rty.ty allocId off ∗
                evalShrPlaceFieldList κ (evalTyAppPreds κ) fieldApps q p sizedFields γt vs 64 ∗
                ([∗list] g ∈ tuplePaddingGaps T head sizedFields,
                  ∃ padBs : List ByteVal, ⌜padBs.length = g.2.bytesNat⌝ ∗
                    live_slice_pts (T := T) allocId ⟨off.bytesNat + g.1.bytesNat⟩ (.own q) padBs) from by
            unfold shrValPlace TyApp.ofPoly; rw [heq_shr]) $$ Hshr
          icases Hshr' with ⟨%allocId, %allocOff, #Hm, Hfl, Hgaps⟩
          icases hfl_iff.mp $$ Hfl with ⟨%mvs, ⟨_, %hmvs⟩, Hptss, Hcs⟩
          have hsplit := live_place_pts_tuple_split (GF := GF) pc.env p (.own q) mvs sizedFields head
            hwf (tupleFieldsAligned_implies p sizedFields halign)
          ihave Hpts : live_place_pts T pc.env p (.own q) (.Tuple mvs) rty.ty $$ [Hptss Hgaps]
          · rw [htup]; iapply hsplit.mpr; iexists allocId, allocOff
            isplitr; · { rw [← htup]; iexact Hm }
            isplitr; · { ipureintro; omega }
            iframe Hptss Hgaps
          icases live_place_pts_extract_valid pc.env p (.own q) (.Tuple mvs) rty.ty $$ Hpts with ⟨Hpts', #Hv⟩
          iexists (.Tuple mvs); isplitl [Hpts']; · iexact Hpts'
          rw [hunfold_conc]
          isplitr; · { ipureintro; exact ⟨hlen_vs, by simpa [fieldApps] using hmvs⟩ }
          iframe Hcs Hv
        · have hunf : shrValPlace κ γt q p id (.tuple vs) = iprop(⌜False⌝) := by
            unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
            have h1' : TyApp.resolve? T pc κ (.poly id tyApps0 κ.constArgs trArgs0) false 64 = .ok rty := h1
            simp only [TyApp.polyWith_true, h1', hrl, htrs, hgp, hadt, hct_local, hnone, hnotBox, hnotUC,
              hkind, htup, tyApps0, trArgs0, Bool.false_eq_true, ↓reduceIte]
            simp [hlen_vs]
          ihave %hf := (show shrValPlace κ γt q p id (.tuple vs) ⊢@{IProp GF} ⌜False⌝ from by
            rw [hunf]) $$ Hshr
          cases hf
      · have halign_f : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr halign
        have heq_false := evalTyAppPreds_poly_shrPlace_struct_unaligned κ h1 hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt q p vs halign_f
        ihave %hf := (show shrValPlace κ γt q p id (.tuple vs) ⊢@{IProp GF} ⌜False⌝ from by
          unfold shrValPlace TyApp.ofPoly; rw [heq_false]) $$ Hshr
        cases hf
    · iintro ⟨%mv, Hpts, Hc⟩
      icases tupleFieldsAligned_of_live_place_pts_struct κ hres hgp hadt hnotBox hkind hnotPack htup
        p (.own q) mv $$ Hpts with ⟨%halign, Hpts'⟩
      ihave Hc' := (show concretizesPoly κ id (.tuple vs) mv ⊢@{IProp GF}
          (match mv with
          | .Tuple mvs =>
            iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
              concretizesList κ 64 fieldApps vs mvs ∗ val_valid T pc.env (.Tuple mvs) rty.ty)
          | _ => iprop(⌜False⌝)) from by rw [hunfold_conc]) $$ Hc
      cases mv with
      | Tuple mvs =>
        icases Hc' with ⟨⟨%hlen_vs, %hmvs⟩, Hcs, _⟩
        have hlen_pair : vs.length = sizedFields.length ∧ vs.length = fields.length :=
          ⟨hlen_vs.trans hlen_sf.symm, hlen_vs⟩
        have heq_shr := evalTyAppPreds_poly_shrPlace_struct_aligned κ h1 hrl htrs hgp hadt hkind hct
          hnone hnotBox hnotUC htup γt q p vs hlen_pair halign
        have hsplit := live_place_pts_tuple_split (GF := GF) pc.env p (.own q) mvs sizedFields head
          hwf (tupleFieldsAligned_implies p sizedFields halign)
        ihave Hpts'' := (show live_place_pts T pc.env p (.own q) (.Tuple mvs) rty.ty ⊢@{IProp GF}
            live_place_pts T pc.env p (.own q) (.Tuple mvs) (.Tuple sizedFields head none) from by rw [htup]) $$ Hpts'
        icases hsplit.mp $$ Hpts'' with ⟨%allocId, %allocOff, #Hm, _, Hptss, Hgaps⟩
        unfold shrValPlace TyApp.ofPoly; rw [heq_shr]
        iexists allocId, allocOff
        isplitr; · { rw [htup]; iexact Hm }
        isplitl [Hptss Hcs]
        · iapply hfl_iff.mpr; iexists mvs
          isplitr; · { ipureintro; exact ⟨by simpa [fieldApps] using hlen_vs, by simpa [fieldApps] using hmvs⟩ }
          iframe Hptss Hcs
        · iexact Hgaps
      | _ => icases Hc' with %hf; cases hf
  · have hnt : ∀ vs, v ≠ .tuple vs := fun vs h => htup_v ⟨vs, h⟩
    have hunfold_shr : shrValPlace κ γt q p id v = iprop(⌜False⌝) := by
      unfold shrValPlace TyApp.ofPoly; rw [evalTyAppPreds_shrPlace, evalShrPlace_poly]; unfold evalShrPlacePoly
      have h1' : TyApp.resolve? T pc κ (.poly id tyApps0 κ.constArgs trArgs0) false 64 = .ok rty := h1
      simp only [TyApp.polyWith_true, h1', hrl, htrs, hgp, hadt, hct_local, hnone, hnotBox, hnotUC,
        hkind, htup, tyApps0, trArgs0, Bool.false_eq_true, ↓reduceIte]
      cases hv : v with
      | tuple vs => exact absurd hv (hnt vs)
      | _ => rfl
    have hunfold_conc : ∀ mv : MrValue, concretizesPoly κ id v mv = iprop(⌜False⌝) := by
      intro mv; unfold concretizesPoly TyApp.ofPoly concretizesApp concretizesPolyApp; unfold TyApp.ofPoly at h1
      simp only [TyApp.polyWith_true, h1, hrl, htrs, hgp, hadt, hct', hnone, hnotBox, hnotUC, hkind,
        htup, Bool.false_eq_true, ↓reduceIte]
      cases hv : v with
      | tuple vs => exact absurd hv (hnt vs)
      | _ => cases mv <;> rfl
    rw [hunfold_shr]; isplit
    · iintro %hf; cases hf
    · iintro ⟨%mv, _, Hc⟩
      ihave %hf := (show concretizesPoly κ id v mv ⊢@{IProp GF} ⌜False⌝ from by
        rw [hunfold_conc mv]) $$ Hc
      cases hf

/-- Bridge from `shrDynPlace` to `live_trait_object_pts` for a non-generic plain struct whose
    fields are primitive pure scalars (e.g. `ConstVal(u64)` in `containers.rs`). -/
theorem shrDynPlace_plainStruct_prim_iff_live_trait_object_pts (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (traitName : TraitName) (vtName : VTableName)
    (implPty : PolyTyId) (v : LLBCVal) {rty : ResolvedTy} {declId : Nat} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout}
    (hres : κ.resolvePoly? implPty false 64 = .ok rty)
    (hgp : getPolyTy? pc.bundle implPty = .ok (.Adt declId [] [] []))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Struct fields)
    (hnone : sem.adtEnv declId = none) (hnotBox : adt.isBox = false)
    (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (hnotPack : ∀ pk, adt.repr.alignModif ≠ some (.Pack pk))
    (htup : rty.ty = .Tuple sizedFields head none) (hlen_sf : sizedFields.length = fields.length)
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hfields_prim : ∀ (i : Nat) (hi1 : i < fields.length) (hi2 : i < sizedFields.length),
      ∃ (r_i : ResolvedTy) (pty_i : PolyTyDef),
        MiniRust.Poly.resolvePoly? T pc.bundle { tyArgs := [], constArgs := [], traitArgs := [] }
          (fields[i]'hi1) false 64 = .ok r_i ∧
        r_i.ty = (sizedFields[i]'hi2).2 ∧
        getPolyTy? pc.bundle (fields[i]'hi1) = .ok pty_i ∧
        isPrimScalarPolyDef pty_i = true) :
    shrDynPlace κ γt q p traitName vtName implPty v ⊣⊢@{IProp GF}
      ∃ mv : MrValue,
        concretizesPoly κ implPty v mv ∗
        live_trait_object_pts T pc.env p (.own q) vtName rty.ty mv := by
  have hct : resolveConstsAndTraitsLocal T pc.bundle κ.monoEnv [] [] 63 = .ok ([], []) := rfl
  refine shrDynPlace_iff_live_trait_object_pts κ γt q p traitName vtName implPty v hres htrait (fun p_thin => ?_)
  refine shrValPlace_struct_iff κ γt hres hgp hadt hkind hnone hnotBox hnotUC hnotPack hct htup hlen_sf
    (fun i hi1 hi2 q' p' v' => ?_) q p_thin v
  obtain ⟨r_i, pty_i, hres_i, hty_i, hgp_i, hprim_i⟩ := hfields_prim i hi1 hi2
  have hsub_empty : mkAdtSubApps pc.bundle adt []
      ((List.range κ.tyArgs.length).map .base) κ.constArgs ((List.range κ.traitArgs.length).map .clause) = [] := rfl
  have htr_empty : buildTraitArgs pc.bundle
      ((List.range κ.tyArgs.length).map .base) κ.constArgs ((List.range κ.traitArgs.length).map .clause) [] [] = [] := rfl
  dsimp only; rw [hsub_empty, htr_empty]
  have hres_app : TyApp.resolve? T pc κ (.poly (fields[i]'hi1) [] [] []) false 64 = .ok r_i := by
    unfold TyApp.resolve?; exact hres_i
  rw [← hty_i]; exact evalTyAppPreds_poly_shrPlace_prim_iff κ hres_app rfl rfl hgp_i hprim_i γt q' p' v'

end DynTraitViews

/-! ## Section 3: Non-Vacuity Concrete Witnesses -/

section NonVacuity

private def dstU64Int : IntType := ⟨.Unsigned, Size.fromBytesConst 8⟩
private def dstU64Ty : Ty := .Int dstU64Int
private def dstSz8 : Size := Size.fromBytesConst 8
private def dstAl8 : Align := ⟨3⟩
private def dstConstValHead : TupleHeadLayout := { «end» := dstSz8, align := dstAl8, packed_align := none }
private def dstConstValTy : Ty := .Tuple [(Size.ZERO, dstU64Ty)] dstConstValHead none

private def dstConstValAdt : PolyAdtDecl where
  id := 0; name := "ConstVal"; numTypeVars := 0; numConstVars := 0
  numTraitClauses := 0; isUnsafeCell := false; isBox := false; kind := .Struct [0]

private def dstConstValPointee : PointeeInfo where
  layout := .Sized dstSz8 dstAl8
  inhabited := true
  unsafe_cells := .Sized []
  freeze := true
  unpin := true

private def dstConstValOracleEntry : OracleEntry where
  declId := 0
  name := "ConstVal"
  typeArgs := []
  typeArgPointees := []
  typeArgPointeeOnly := []
  typeArgNicheTrees := []
  typeArgDynAssocs := []
  typeArgDynAssocArgKeys := []
  typeArgDynAssocValKeys := []
  typeArgNominalKeys := []
  typeArgRawMarkers := []
  constArgs := []
  traitRefs := []
  resolvedTraitArgs := []
  monoTy := dstConstValTy
  pointeeInfo := some dstConstValPointee
  markerTraitsExact := true
  pointeeOnly := false

private def dstShowcaseBundle : PolyBundle where
  crateName := "dst_views_nonvacuity"; targetTriple := "x86_64-unknown-linux-gnu"
  targetPtrBytes := 8; cEnumMinBytes := 4
  polyTypes := #[.Int dstU64Int, .Array 0 (.Int 3 (IntType.usizeTy X86_64)), .Adt 0 [] [] []]
  monoTypes := #[]; traitRefs := #[]; oracle := { entries := [dstConstValOracleEntry] }
  adts := #[dstConstValAdt]
  traits := #[]; traitImpls := #[]; globals := #[]; functions := #[]; startFn := none

private def dstU64Resolved : ResolvedTy where
  ty := dstU64Ty
  pointee := { layout := .Sized dstSz8 dstAl8, inhabited := true, unsafe_cells := .Sized [],
               freeze := true, unpin := true }
  nominalKey := .int dstU64Int

private def dstArr3Resolved : ResolvedTy where
  ty := .Array dstU64Ty 3
  pointee := { layout := .Sized (Size.fromBytesConst 24) dstAl8, inhabited := true,
               unsafe_cells := .Sized [], freeze := true, unpin := true }
  nominalKey := .array (.int dstU64Int) 3

private def dstConstValResolved : ResolvedTy where
  ty := dstConstValTy
  pointee := dstConstValPointee
  nominalKey := .adt 0 [] []

private theorem dst_resolve_u64_env (env : MonoEnv) (allowPo : Bool) (fuel : Nat) :
    MiniRust.Poly.resolvePoly? X86_64 dstShowcaseBundle env 0 allowPo (fuel + 1) =
      .ok dstU64Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? dstShowcaseBundle 0 = .ok (.Int dstU64Int) := rfl
  rw [hget]
  dsimp only [bind, Except.bind]
  rfl

private theorem dst_resolve_arr_env (env : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 dstShowcaseBundle env 1 false 64 =
      .ok dstArr3Resolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? dstShowcaseBundle 1 = .ok (.Array 0 (.Int 3 (IntType.usizeTy X86_64))) := rfl
  have hconst : resolveConstInt? X86_64 dstShowcaseBundle env (.Int 3 (IntType.usizeTy X86_64)) 63 = .ok 3 := rfl
  have hlay : (Ty.Array dstU64Ty 3).layout? X86_64 = some (.Sized (Size.fromBytesConst 24) dstAl8) := rfl
  have hval : (!Target.validSize X86_64 (Size.fromBytesConst 24)) = false := by decide
  rw [hget]
  dsimp only [bind, Except.bind]
  rw [hconst]
  dsimp only [bind, Except.bind]
  simp only [show ¬ (3 : Int) < 0 from by decide, ↓reduceIte,
    show (false || (3 : Int) == 0) = false from by decide]
  have hcells : arrayUnsafeCells dstSz8 (Int.toNat 3) [] = [] := by cbv
  rw [dst_resolve_u64_env env false 62]
  dsimp only [bind, Except.bind, dstU64Resolved]
  rw [hlay]; dsimp only
  rw [hval]; simp only [Bool.false_eq_true, ↓reduceIte, hcells,
    PointeeOnlyTree.mkArray, ReprCNicheTree.mkArray, ite_self,
    show (true || (3 : Int) == 0) = true from by decide,
    show (false && (3 : Int) != 0) = false from by decide]
  rfl

private theorem dst_cv_lookup :
    dstShowcaseBundle.oracle.lookup? 0 [] [] [] [] [] [] [] [] [] [] [] =
      some dstConstValOracleEntry := by
  have hm : dstConstValOracleEntry.matchesKey 0 [] [] [] [] [] [] [] [] [] [] [] = true := by
    unfold OracleEntry.matchesKey dstConstValOracleEntry
    decide
  unfold LayoutOracle.lookup?
  dsimp only [dstShowcaseBundle, List.find?]
  rw [hm]

private theorem dst_resolve_cv_env (env : MonoEnv) :
    MiniRust.Poly.resolvePoly? X86_64 dstShowcaseBundle env 2 false 64 =
      .ok dstConstValResolved := by
  unfold MiniRust.Poly.resolvePoly?
  have hget : getPolyTy? dstShowcaseBundle 2 = .ok (.Adt 0 [] [] []) := rfl
  have hadt : findAdt? dstShowcaseBundle 0 = .ok dstConstValAdt := rfl
  have hpo : dstShowcaseBundle.hasPointeeOnly = false := rfl
  have hre : dstShowcaseBundle.hasReprCEnum = false := rfl
  rw [hget]
  dsimp only [bind, Except.bind]
  rw [hadt]
  dsimp only [bind, Except.bind, List.zipIdx, List.forIn_nil, List.forIn_cons, Pure.pure,
    Except.pure, List.map]
  erw [dst_cv_lookup]
  dsimp only [dstConstValOracleEntry, dstConstValPointee]
  rw [hpo, hre]
  rfl

/-- Sanity check: `resolvePoly?` on `dstShowcaseBundle` resolves `ConstVal` (poly type 2) to `.ok _`. -/
private theorem dstShowcaseBundle_resolvePoly_constVal :
    MiniRust.Poly.resolvePoly? X86_64 dstShowcaseBundle
      { tyArgs := [], constArgs := [], traitArgs := [] } 2 false 64 =
      .ok dstConstValResolved :=
  dst_resolve_cv_env _

private theorem dst_resolve_u64 {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (κ : InstCtx X86_64 GF pc sem) (hbundle : pc.bundle = dstShowcaseBundle) :
    κ.resolvePoly? 0 false 64 = .ok dstU64Resolved := by
  rw [InstCtx.resolvePoly?, hbundle]; exact dst_resolve_u64_env _ false 63

private theorem dst_resolve_arr {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (κ : InstCtx X86_64 GF pc sem) (hbundle : pc.bundle = dstShowcaseBundle) :
    κ.resolvePoly? 1 false 64 = .ok dstArr3Resolved := by
  rw [InstCtx.resolvePoly?, hbundle]; exact dst_resolve_arr_env _

private theorem dst_resolve_cv {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    [BasicMemGS X86_64 GF] [LLBCBaseGS GF] (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc)
    (κ : InstCtx X86_64 GF pc sem) (hbundle : pc.bundle = dstShowcaseBundle) :
    κ.resolvePoly? 2 false 64 = .ok dstConstValResolved := by
  rw [InstCtx.resolvePoly?, hbundle]; exact dst_resolve_cv_env _

/-- Witness 1: `[u64; 3]` coerced to `shrSlicePlace` (`&[u64]`), observing length `3` and element `1`. -/
private theorem dst_witness1_slice_shr_coerce {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (κ : InstCtx X86_64 GF pc sem)
    (hbundle : pc.bundle = dstShowcaseBundle) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (hnz : p.ptr.thin_pointer.addr ≠ 0) :
    let vs : List LLBCVal := [.int 10, .int 20, .int 30]
    let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount 3)) }
    shrValPlace κ γt q p 1 (.array vs) ⊢@{IProp GF}
      ⌜p_wide.ptr.metadata = some (.ElementCount 3)⌝ ∗
      shrValPlace κ γt q (sliceElemPlace p_wide dstSz8 1) 0 (.int 20) := by
  intro vs p_wide
  have hres_u64 := dst_resolve_u64 pc sem κ hbundle
  have hres_arr := dst_resolve_arr pc sem κ hbundle
  have hgp_arr : getPolyTy? pc.bundle 1 = .ok (.Array 0 (.Int 3 (IntType.usizeTy X86_64))) := by rw [hbundle]; rfl
  have harr' : dstArr3Resolved.ty = .Array dstU64Resolved.ty 3 := rfl
  have hlay : dstU64Resolved.ty.layout? X86_64 = some (.Sized dstSz8 dstAl8) := rfl
  have husize : (IntType.usizeTy X86_64).canRepresent 3 = true := by decide
  iintro Hshr
  icases shrValPlace_array_to_shrSlicePlace κ hres_arr hgp_arr hres_u64 harr' hlay γt q p vs hnz husize $$ Hshr with
    ⟨_, Hsl⟩
  icases shrSlicePlace_len κ γt q p_wide 0 vs $$ Hsl with ⟨%hmeta, Hsl'⟩
  icases shrSlicePlace_elem_acc κ γt q p_wide 0 vs hres_u64 hlay (i := 1) (by decide) $$ Hsl' with ⟨H1, _⟩
  isplitr [H1]; · { ipureintro; exact hmeta }
  rw [← show vs[1] = .int 20 from rfl]; iexact H1

/-- Witness 2: indexing a `[u64; 3]` slice via `shrSlicePlace_int_iff_live_typed_slice_pts` + `live_typed_slice_pts_elem_acc`. -/
private theorem dst_witness2_slice_shr_index_live_pts {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (κ : InstCtx X86_64 GF pc sem)
    (hbundle : pc.bundle = dstShowcaseBundle) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (hnz : p.ptr.thin_pointer.addr ≠ 0) :
    let vs : List LLBCVal := [.int 10, .int 20, .int 30]
    let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount 3)) }
    shrValPlace κ γt q p 1 (.array vs) ⊢@{IProp GF}
      live_place_pts X86_64 pc.env (sliceElemPlace p_wide dstSz8 1) (.own q) (.Int 20) dstU64Ty := by
  intro vs p_wide
  have hres_u64 := dst_resolve_u64 pc sem κ hbundle
  have hres_arr := dst_resolve_arr pc sem κ hbundle
  have hgp_arr : getPolyTy? pc.bundle 1 = .ok (.Array 0 (.Int 3 (IntType.usizeTy X86_64))) := by rw [hbundle]; rfl
  have hgp_u64 : getPolyTy? pc.bundle 0 = .ok (.Int dstU64Int) := by rw [hbundle]; rfl
  have harr' : dstArr3Resolved.ty = .Array dstU64Resolved.ty 3 := rfl
  have hlay : dstU64Resolved.ty.layout? X86_64 = some (.Sized dstSz8 dstAl8) := rfl
  have husize : (IntType.usizeTy X86_64).canRepresent 3 = true := by decide
  have hwf_u64 : dstU64Ty.Wf X86_64 pc.env.prog := κ.resolvePoly?_ty_wf hres_u64
  iintro Hshr
  icases shrValPlace_array_to_shrSlicePlace κ hres_arr hgp_arr hres_u64 harr' hlay γt q p vs hnz husize $$ Hshr with
    ⟨_, Hsl⟩
  icases (shrSlicePlace_int_iff_live_typed_slice_pts κ γt q p_wide 0 hres_u64 hgp_u64 hlay vs (by decide) hnz husize).mp $$ Hsl with
    ⟨%ns, ⟨%hvs, _⟩, Hts⟩
  have hns : ns = [10, 20, 30] := by
    rcases ns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [vs] at hvs
    obtain ⟨rfl, rfl, rfl⟩ := hvs; rfl
  subst hns
  have Hts' : live_typed_slice_pts X86_64 pc.env p_wide (.own q) ([10, 20, 30].map Value.Int)
      dstU64Resolved.ty ⊢@{IProp GF}
      live_typed_slice_pts X86_64 pc.env p_wide (.own q) ([10, 20, 30].map Value.Int) dstU64Ty := .rfl
  ihave Hts0 := Hts' $$ Hts
  icases (live_typed_slice_pts_elem_acc pc.env p_wide (.own q) ([10, 20, 30].map Value.Int)
      dstU64Ty dstSz8 dstAl8 1 (.Int 20) hwf_u64 rfl rfl) $$ Hts0 with ⟨H1, _⟩
  rw [sliceElemPlace_eq_placeOffset]; iexact H1

/-- Witness 3: owned `[u64; 3]` coerced via `ownValPlace_array_to_ownSlicePlace` and updated at index `1`. -/
private theorem dst_witness3_slice_own_coerce_update {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (κ : InstCtx X86_64 GF pc sem)
    (hbundle : pc.bundle = dstShowcaseBundle) (γt : LLBCThreadId) (p : MrPlace)
    (hnz : p.ptr.thin_pointer.addr ≠ 0) :
    let vs : List LLBCVal := [.int 10, .int 20, .int 30]
    let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.ElementCount 3)) }
    ownValPlace κ γt p 1 (.array vs) ⊢@{IProp GF}
      ownValPlace κ γt (sliceElemPlace p_wide dstSz8 1) 0 (.int 20) ∗
      (ownValPlace κ γt (sliceElemPlace p_wide dstSz8 1) 0 (.int 99) -∗
        ownSlicePlace κ γt p_wide 0 [.int 10, .int 99, .int 30]) := by
  intro vs p_wide
  have hres_u64 := dst_resolve_u64 pc sem κ hbundle
  have hres_arr := dst_resolve_arr pc sem κ hbundle
  have hgp_arr : getPolyTy? pc.bundle 1 = .ok (.Array 0 (.Int 3 (IntType.usizeTy X86_64))) := by rw [hbundle]; rfl
  have harr' : dstArr3Resolved.ty = .Array dstU64Resolved.ty 3 := rfl
  have hlay : dstU64Resolved.ty.layout? X86_64 = some (.Sized dstSz8 dstAl8) := rfl
  have husize : (IntType.usizeTy X86_64).canRepresent 3 = true := by decide
  iintro Hown
  icases ownValPlace_array_to_ownSlicePlace κ hres_arr hgp_arr hres_u64 harr' hlay γt p vs hnz husize $$ Hown with
    ⟨_, Hsl⟩
  icases ownSlicePlace_elem_acc κ γt p_wide 0 vs hres_u64 hlay (i := 1) (by decide) $$ Hsl with ⟨H1, Hclose⟩
  isplitl [H1]; · { rw [← show vs[1] = .int 20 from rfl]; iexact H1 }
  iintro H99; rw [show ([.int 10, .int 99, .int 30] : List LLBCVal) = vs.set 1 (.int 99) from rfl]
  iapply Hclose $$ %(.int 99); iexact H99

/-- Witness 4: thin shared `ConstVal(u64)` coerced to `shrDynPlace` and bridged to `live_trait_object_pts`. -/
private theorem dst_witness4_dyn_constval_live_pts {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (κ : InstCtx X86_64 GF pc sem)
    (hbundle : pc.bundle = dstShowcaseBundle) (hsem : sem.adtEnv 0 = none)
    (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (traitName : TraitName) (vtName : VTableName) (vtPtr : ThinPointer (BasicProvenance Unit))
    (vtable : VTable) (hmeta : p.ptr.metadata = none)
    (hvt_ptr : pc.env.vtable_ptrs.get vtName = some vtPtr)
    (hvt : pc.env.prog.vtables.get vtName = some vtable)
    (hfrom : (pc.env.vtableFromPtr vtPtr).run = .ret (.ok vtable))
    (htrait : ∀ vt, pc.env.prog.vtables.get vtName = some vt → vt.trait_name = traitName)
    (hsz : vtable.size = dstSz8) (hal : vtable.align = dstAl8) :
    let p_wide : MrPlace := { p with ptr := p.ptr.thin_pointer.widen (some (.VTablePointer vtPtr)) }
    shrValPlace κ γt q p 2 (.tuple [.int 5]) ⊢@{IProp GF}
      ∃ mv : MrValue, concretizesPoly κ 2 (.tuple [.int 5]) mv ∗
        live_trait_object_pts X86_64 pc.env p_wide (.own q) vtName dstConstValTy mv := by
  intro p_wide
  have hres_cv := dst_resolve_cv pc sem κ hbundle
  have hres_u64_0 := dst_resolve_u64_env { tyArgs := [], constArgs := [], traitArgs := [] } false 63
  have hgp_cv : getPolyTy? pc.bundle 2 = .ok (.Adt 0 [] [] []) := by rw [hbundle]; rfl
  have hadt : findAdt? pc.bundle 0 = .ok dstConstValAdt := by rw [hbundle]; rfl
  have hlay : dstConstValResolved.ty.layout? X86_64 = some (.Sized dstSz8 dstAl8) := rfl
  iintro Hshr
  ihave Hdyn := shrValPlace_to_shrDynPlace κ γt q p traitName vtName 2 (.tuple [.int 5]) vtPtr vtable
    dstConstValResolved dstSz8 dstAl8 hmeta hvt_ptr hvt hfrom (htrait vtable hvt) hres_cv hlay hsz hal $$ Hshr
  have hbridge := shrDynPlace_plainStruct_prim_iff_live_trait_object_pts κ γt q p_wide traitName vtName 2
    (.tuple [.int 5]) hres_cv hgp_cv hadt rfl hsem rfl rfl (fun _ => by simp [dstConstValAdt]) rfl rfl htrait
    (fun i hi1 _ => by
      have hi0 : i = 0 := by simp at hi1; exact hi1
      subst hi0; refine ⟨dstU64Resolved, .Int dstU64Int, ?_, rfl, ?_, rfl⟩ <;> rw [hbundle]
      · exact hres_u64_0
      · rfl)
  have hbridge' : shrDynPlace κ γt q p_wide traitName vtName 2 (.tuple [.int 5]) ⊣⊢@{IProp GF}
      ∃ mv : MrValue, concretizesPoly κ 2 (.tuple [.int 5]) mv ∗
        live_trait_object_pts X86_64 pc.env p_wide (.own q) vtName dstConstValTy mv := hbridge
  iapply hbridge'.mp; iexact Hdyn

/-- Witness 5: derive `shrSlicePlace` directly from concrete `live_typed_slice_pts` (without
    going through `[T; N]`), then exercise `shrSlicePlace_val_valid`, `shrSlicePlace_len_usize`,
    `shrSlicePlace_index_facts`, and `shrSlicePlace_prim_ptr_inbounds_acc`. -/
private theorem dst_witness5_slice_from_live_pts {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
    (pc : ProgCtx X86_64) (sem : SemCtx X86_64 GF pc) (κ : InstCtx X86_64 GF pc sem)
    (hbundle : pc.bundle = dstShowcaseBundle) (γt : LLBCThreadId) (q : Qp) (p : MrPlace)
    (hnz : p.ptr.thin_pointer.addr ≠ 0)
    (haddr_inb : SpecInt.inBounds p.ptr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hend_inb : SpecInt.inBounds (p.ptr.thin_pointer.addr + dstSz8.bytes * 3)
      .Unsigned (Target.ptrSize X86_64) = true) :
    let vs : List LLBCVal := [.int 10, .int 20, .int 30]
    let mvs : List MrValue := [.Int 10, .Int 20, .Int 30]
    let slicePt : PointeeInfo :=
      { layout := .Slice dstSz8 dstAl8, inhabited := true, unsafe_cells := .Slice [],
        freeze := true, unpin := true }
    live_typed_slice_pts X86_64 pc.env p (.own q) mvs dstU64Ty ∗
      live_place_inbounds X86_64 p ⟨3 * dstSz8.raw⟩ ⊢@{IProp GF}
      val_valid X86_64 pc.env (.Ptr p.ptr) (.Ptr (.Ref .Immutable slicePt)) ∗
      ∃ dq : DFrac,
        ptr_inbounds_alive X86_64 p.ptr.thin_pointer (dstSz8.bytes * 1) dq ∗
        (ptr_inbounds_alive X86_64 p.ptr.thin_pointer (dstSz8.bytes * 1) dq -∗
          shrSlicePlace κ γt q p 0 vs) := by
  intro vs mvs slicePt
  have hres_u64 := dst_resolve_u64 pc sem κ hbundle
  have hgp_u64 : getPolyTy? pc.bundle 0 = .ok (.Int dstU64Int) := by rw [hbundle]; rfl
  have hlay : dstU64Resolved.ty.layout? X86_64 = some (.Sized dstSz8 dstAl8) := rfl
  have husize : (IntType.usizeTy X86_64).canRepresent (Int.ofNat vs.length) = true := by decide
  have hsz_inb : SpecInt.inBounds (dstSz8.bytes * Int.ofNat vs.length) .Signed (Target.ptrSize X86_64) = true := by
    decide
  iintro ⟨Hts, #Hinb⟩
  ihave Hsl : shrSlicePlace κ γt q p 0 vs $$ [Hts]
  · iapply (shrSlicePlace_int_iff_live_typed_slice_pts κ γt q p 0 hres_u64 hgp_u64 hlay vs (by decide) hnz husize).mpr
    iexists [10, 20, 30]
    isplitr
    · ipureintro; refine ⟨rfl, fun n hn => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> decide
    · iapply (show live_typed_slice_pts X86_64 pc.env p (.own q) mvs dstU64Ty ⊢@{IProp GF}
          live_typed_slice_pts X86_64 pc.env p (.own q) ([10, 20, 30].map Value.Int) dstU64Resolved.ty from .rfl)
      iexact Hts
  icases shrSlicePlace_val_valid κ γt q p 0 hres_u64 hlay vs .Immutable slicePt rfl rfl haddr_inb hsz_inb $$ Hsl with
    ⟨#Hvv, Hsl'⟩
  icases shrSlicePlace_len_usize κ γt q p 0 vs $$ Hsl' with ⟨%husize', Hsl'⟩
  icases shrSlicePlace_index_facts κ γt q p 0 hres_u64 hlay vs (i := 1) (by decide) hsz_inb haddr_inb hend_inb $$ Hsl' with
    ⟨%hidx_facts, Hsl'⟩
  isplitr [Hsl']; · iexact Hvv
  ihave #Hinb1 := live_place_inbounds_slice_prefix p dstSz8 (k := 1) (n := 3) (by decide) $$ Hinb
  iapply (shrSlicePlace_prim_ptr_inbounds_acc κ γt q p 0 hres_u64 hgp_u64 rfl hlay vs (k := 1) (by decide))
  iframe Hsl' Hinb1

end NonVacuity

end LLBC
