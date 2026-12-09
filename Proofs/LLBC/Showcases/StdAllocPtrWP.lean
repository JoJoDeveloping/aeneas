/-
  Standard Core & Alloc Pointer / Layout / Allocation Specifications
  (`Showcases/StdAllocPtrWP.lean`).

  Reusable, parametric `live_fn_spec` combinators matching the exact Charon `0.1.340`
  monomorphized MiniRust CFGs shared across `containers.llbc` (`Box<u64>`) and
  `arc.llbc` (`Box<ArcInner<u64>>`):

  - Section 0: Canonical Std Types (`Alignment`, `Layout`, `NonNull`, `Option`,
    `Result`, `ControlFlow`) & Core `cfg_region_wp` Helpers (`.Assume`, transmutes,
    bool-transmute switches, tuples, discriminant/downcast, deref-field loads).
  - Section 1: UB & Raw-Pointer Helpers (`check_language_ub::runtime`,
    `check_language_ub`, `mut_ptr::cast`, `mut_ptr::cast_const`, `const_ptr::cast`,
    `non_null::cast`, `const_ptr::addr`, `const_ptr::is_null::runtime`,
    `const_ptr::is_null`, `mut_ptr::is_null`, `NonNull::new_unchecked`, `NonNull::new`,
    `NonNull::as_ptr`, `Option::ok_or`, `Result::branch`).
  - Section 2: Layout & Size/Align Intrinsics (`Layout::size`, `Layout::alignment`,
    `alignment::new_unchecked`, `Layout::from_size_align_unchecked`,
    `Layout::from_size_alignment_unchecked`, `intrinsics::size_of_val`, `size_of_val_raw`,
    `intrinsics::align_of_val`, `align_of_val_raw`, `alignment::of_val_raw`,
    `Layout::for_value_raw`).
  - Section 3: Heap Alloc & Dealloc Chain (`__rust_no_alloc_shim_is_unstable_v2`,
    `__rust_alloc`, `alloc::alloc::alloc`, `alloc_impl_runtime`, `alloc_impl`,
    `Global::allocate`, `__rust_dealloc`, `dealloc_nonnull`, `deallocate_impl_runtime`,
    `deallocate_impl`, `Global::deallocate`).
-/
import Proofs.LLBC.LiveTacticsBorrows
import Proofs.LLBC.IrisExt.IntrinsicExtWP

local stepindex Nat

namespace LLBC.Showcases

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris
open _root_.LLBC _root_.LLBC.IrisExt

/-! ## Section 0: Canonical Std Types & Core Wave-1a Helpers -/

section StdTypes

/-- 64-bit `usize` integer type. -/
abbrev stdU64Ty : Ty := u64Ty

/-- 64-bit signed `isize` integer type. -/
abbrev stdI64IntTy : IntType := ⟨.Signed, Size.fromBytesConst 8⟩

/-- 64-bit signed `isize` `Ty`. -/
abbrev stdI64Ty : Ty := .Int stdI64IntTy

/-- `core::mem::AlignmentEnum` entries (`2^0 .. 2^63` on 64-bit targets). -/
def stdAlignEnumEntries : List (Int × Variant) :=
  (List.range 64).map fun k =>
    let d : Int := Int.ofNat (2 ^ k)
    (d, { ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
          tagger := SpecMap.mk [(⟨0⟩, (u64IntTy, d))] })

/-- `core::mem::AlignmentEnum` discriminator branch entries. -/
def stdAlignEnumDiscrEntries : List ((Int × Int) × Discriminator) :=
  (List.range 64).map fun k =>
    let d : Int := Int.ofNat (2 ^ k)
    ((d, d + 1), .Known d)

/-- `core::mem::AlignmentEnum` `Ty`. -/
def stdAlignEnumTy : Ty :=
  .Enum (SpecMap.mk stdAlignEnumEntries) u64IntTy
    (.Branch ⟨0⟩ u64IntTy .Invalid (SpecMap.mk stdAlignEnumDiscrEntries)) ⟨8⟩ ⟨3⟩

/-- `core::ptr::Alignment` `Ty`. -/
def stdAlignTy : Ty :=
  .Tuple [(⟨0⟩, stdAlignEnumTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none

/-- `core::alloc::Layout` `Ty` (field 0 = `size` at offset 8, field 1 = `align` at offset 0). -/
def stdLayoutTy : Ty :=
  .Tuple [(⟨8⟩, u64Ty), (⟨0⟩, stdAlignTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none

/-- Anonymous `(usize, Alignment)` pair returned by `Layout::size_align_raw` etc. -/
def stdPairUsizeAlignTy : Ty :=
  .Tuple [(⟨0⟩, u64Ty), (⟨8⟩, stdAlignTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none

/-- Thin `core::ptr::NonNull<T>` `Ty`. -/
abbrev stdNonNullThinTy : Ty :=
  .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull

/-- Wide slice `core::ptr::NonNull<[T]>` `Ty`. -/
abbrev stdNonNullSliceTy : Ty :=
  .PatternedPrim (.Ptr (.Raw .ElementCount)) .PatternedPtrNonNull

/-- `core::option::Option<NonNull<T>>` `Ty` (discriminant 0 = `None`, 1 = `Some`). -/
def stdOptionNonNullTy : Ty :=
  .Enum (SpecMap.mk
    [ (0, { ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] })
    , (1, { ty := .Tuple [(⟨0⟩, stdNonNullThinTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [] }) ])
    stdI64IntTy
    (.Branch ⟨0⟩ stdI64IntTy (.Known 1) (SpecMap.mk [((0, 1), .Known 0)]))
    ⟨8⟩ ⟨3⟩

/-- `core::result::Result<NonNull<T>, ()>` `Ty` (discriminant 0 = `Ok(NonNull)`, 1 = `Err(())`). -/
def stdResultNonNullUnitTy : Ty :=
  .Enum (SpecMap.mk
    [ (0, { ty := .Tuple [(⟨0⟩, stdNonNullThinTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [] })
    , (1, { ty := .Tuple [(⟨0⟩, unitTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] }) ])
    stdI64IntTy
    (.Branch ⟨0⟩ stdI64IntTy (.Known 0) (SpecMap.mk [((0, 1), .Known 1)]))
    ⟨8⟩ ⟨3⟩

/-- `core::convert::Infallible` `Ty`. -/
def stdInfallibleTy : Ty :=
  .Enum (SpecMap.mk []) ⟨.Unsigned, Size.fromBytesConst 1⟩ .Invalid ⟨0⟩ ⟨0⟩

/-- `Result<(), Infallible>` (residual error payload inside `ControlFlow<Result<Infallible, ()>, NonNull<u8>>`). -/
def stdResidualErrTy : Ty :=
  .Enum (SpecMap.mk
    [ (0, { ty := .Tuple [(⟨0⟩, stdInfallibleTy)] ⟨⟨0⟩, ⟨0⟩, none⟩ none
            tagger := SpecMap.mk [] })
    , (1, { ty := .Tuple [(⟨0⟩, unitTy)] ⟨⟨0⟩, ⟨0⟩, none⟩ none
            tagger := SpecMap.mk [] }) ])
    stdI64IntTy (.Known 1) ⟨0⟩ ⟨0⟩

/-- `core::ops::ControlFlow<Result<Infallible, ()>, NonNull<u8>>` `Ty`. -/
def stdControlFlowUnitNonNullTy : Ty :=
  .Enum (SpecMap.mk
    [ (0, { ty := .Tuple [(⟨0⟩, stdNonNullThinTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [] })
    , (1, { ty := .Tuple [(⟨0⟩, stdResidualErrTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] }) ])
    stdI64IntTy
    (.Branch ⟨0⟩ stdI64IntTy (.Known 0) (SpecMap.mk [((0, 1), .Known 1)]))
    ⟨8⟩ ⟨3⟩

/-- `core::result::Result<NonNull<[u8]>, AllocError>` `Ty`. -/
def stdResultSliceNonNullAllocErrorTy : Ty :=
  .Enum (SpecMap.mk
    [ (0, { ty := .Tuple [(⟨0⟩, stdNonNullSliceTy)] ⟨⟨16⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [] })
    , (1, { ty := .Tuple [(⟨0⟩, .Tuple [] ⟨⟨0⟩, ⟨0⟩, none⟩ none)] ⟨⟨16⟩, ⟨3⟩, none⟩ none
            tagger := SpecMap.mk [(⟨0⟩, (stdI64IntTy, 0))] }) ])
    stdI64IntTy
    (.Branch ⟨0⟩ stdI64IntTy (.Known 0) (SpecMap.mk [((0, 1), .Known 1)]))
    ⟨16⟩ ⟨3⟩

/-- `PointeeInfo` for `&Layout` (`size = 16, align = 8`). -/
def stdLayoutPointee : PointeeInfo :=
  sizedPointee ⟨16⟩ ⟨3⟩

/-- `&Layout` `Ty`. -/
abbrev stdLayoutRefTy : Ty := shrRefTy stdLayoutPointee

/-- `&Global` `Ty` (`Global` is a 1-align ZST). -/
abbrev stdGlobalRefTy : Ty := shrRefTy unitPointee

/-- Canonical `isize::MAX` on 64-bit targets (`2^63 - 1`). -/
def stdIsizeMax : Int := 9223372036854775807

/-- Canonical `Alignment` value `Variant d (Tuple [])`. -/
def stdAlignEnumVal (d : Int) : MrValue := .Variant d (.Tuple [])

/-- Canonical `Alignment` tuple value `.Tuple [Variant d (Tuple [])]`. -/
def stdAlignVal (d : Int) : MrValue := .Tuple [stdAlignEnumVal d]

/-- Canonical `Layout` value `.Tuple [Int sz, stdAlignVal al]`. -/
def stdLayoutVal (sz al : Int) : MrValue := .Tuple [.Int sz, stdAlignVal al]

/-- Valid alignment power-of-two predicate for `core::ptr::Alignment`. -/
def IsValidStdAlign (d : Int) : Prop :=
  ∃ k : Nat, k < 64 ∧ d = Int.ofNat (2 ^ k)

theorem isValidStdAlign_of_pow2 (k : Nat) (hk : k < 64) : IsValidStdAlign (Int.ofNat (2 ^ k)) :=
  ⟨k, hk, rfl⟩

theorem isValidStdAlign_eight : IsValidStdAlign 8 := ⟨3, by decide, rfl⟩

private theorem std_hasNoSafePtrsVariants_forall (entries : List (Int × Variant))
    (h : ∀ p ∈ entries, p.2.ty.hasNoSafePtrs = true) :
    Ty.hasNoSafePtrsVariants entries = true := by
  induction entries with
  | nil => rw [Ty.hasNoSafePtrsVariants.eq_def]
  | cons p rest ih =>
    rcases p with ⟨d, ⟨vty, tag⟩⟩
    have hp : vty.hasNoSafePtrs = true := h (d, ⟨vty, tag⟩) (by simp)
    rw [Ty.hasNoSafePtrsVariants.eq_def]
    simp only [hp, Bool.true_and]
    exact ih (fun q hq => h q (by simp [hq]))

theorem stdAlignEnumTy_hasNoSafePtrs : stdAlignEnumTy.hasNoSafePtrs = true := by
  rw [stdAlignEnumTy, Ty.hasNoSafePtrs]
  apply std_hasNoSafePtrsVariants_forall
  intro p hp
  simp only [stdAlignEnumEntries, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, _, rfl⟩
  simp [Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

theorem stdAlignTy_hasNoSafePtrs : stdAlignTy.hasNoSafePtrs = true := by
  simp [stdAlignTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, stdAlignEnumTy_hasNoSafePtrs]

theorem stdLayoutTy_hasNoSafePtrs : stdLayoutTy.hasNoSafePtrs = true := by
  simp [stdLayoutTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields, stdAlignTy_hasNoSafePtrs]

theorem stdNonNullThinTy_hasNoSafePtrs : stdNonNullThinTy.hasNoSafePtrs = true := by
  simp [stdNonNullThinTy, Ty.hasNoSafePtrs, PtrType.safePointee]

theorem stdNonNullSliceTy_hasNoSafePtrs : stdNonNullSliceTy.hasNoSafePtrs = true := by
  simp [stdNonNullSliceTy, Ty.hasNoSafePtrs, PtrType.safePointee]

theorem stdOptionNonNullTy_hasNoSafePtrs : stdOptionNonNullTy.hasNoSafePtrs = true := by
  simp [stdOptionNonNullTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsVariants, Ty.hasNoSafePtrsFields,
    stdNonNullThinTy_hasNoSafePtrs]

theorem stdResultNonNullUnitTy_hasNoSafePtrs : stdResultNonNullUnitTy.hasNoSafePtrs = true := by
  simp [stdResultNonNullUnitTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsVariants, Ty.hasNoSafePtrsFields,
    stdNonNullThinTy_hasNoSafePtrs, unitTy]

theorem stdControlFlowUnitNonNullTy_hasNoSafePtrs :
    stdControlFlowUnitNonNullTy.hasNoSafePtrs = true := by
  simp [stdControlFlowUnitNonNullTy, stdResidualErrTy, stdInfallibleTy,
    Ty.hasNoSafePtrs, Ty.hasNoSafePtrsVariants, Ty.hasNoSafePtrsFields,
    stdNonNullThinTy_hasNoSafePtrs, unitTy]

theorem stdResultSliceNonNullAllocErrorTy_hasNoSafePtrs :
    stdResultSliceNonNullAllocErrorTy.hasNoSafePtrs = true := by
  simp [stdResultSliceNonNullAllocErrorTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsVariants,
    Ty.hasNoSafePtrsFields, stdNonNullSliceTy_hasNoSafePtrs]

private theorem except_toBool_eq_true {ε α : Type} (e : Except ε α) :
    e.toBool = true ↔ ∃ a, e = .ok a := by
  cases e <;> simp [Except.toBool]

theorem stdNonNullThinTy_wf_X86_64 (prog : Program) : stdNonNullThinTy.Wf X86_64 prog := by
  rw [Ty.Wf, except_toBool_eq_true]
  exact ⟨(), by rfl⟩

theorem stdNonNullSliceTy_wf_X86_64 (prog : Program) : stdNonNullSliceTy.Wf X86_64 prog := by
  rw [Ty.Wf, except_toBool_eq_true]
  exact ⟨(), by rfl⟩

theorem std_fn_local_ty_wf {T : Type} [Target T] {prog : Program} {func : Function}
    (hwf : func.Wf T prog) {loc : LocalName} {ty : Ty}
    (hget : func.locals.get loc = some ty) : ty.Wf T prog :=
  (Function.wf_locals_get hwf hget).1

theorem stdAlignEnumEntries_get_pow2 (k : Nat) (hk : k < 64) :
    (SpecMap.mk stdAlignEnumEntries).get (Int.ofNat (2 ^ k)) =
      some { ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
             tagger := SpecMap.mk [(⟨0⟩, (u64IntTy, Int.ofNat (2 ^ k)))] } := by
  have hk_mem : k ∈ List.range 64 := List.mem_range.mpr hk
  have hnodup : ∀ l : List Nat, l.Nodup → k ∈ l →
      (l.map fun m => (Int.ofNat (2 ^ m),
        ({ ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
           tagger := SpecMap.mk [(⟨0⟩, (u64IntTy, Int.ofNat (2 ^ m)))] } : Variant))).find?
        (fun p => compare p.1 (Int.ofNat (2 ^ k)) == .eq) =
        some (Int.ofNat (2 ^ k),
          ({ ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
             tagger := SpecMap.mk [(⟨0⟩, (u64IntTy, Int.ofNat (2 ^ k)))] } : Variant)) := by
    intro l hnd hm
    induction l with
    | nil => cases hm
    | cons m rest ih =>
      simp only [List.map_cons, List.find?_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with rfl | hrest
      · simp
      · have hne : m ≠ k := fun heq => hnd'.1 (heq ▸ hrest)
        have hpow_ne : Int.ofNat (2 ^ m) ≠ Int.ofNat (2 ^ k) := by
          intro heq
          have heq_nat : 2 ^ m = 2 ^ k := Int.ofNat.inj heq
          rcases Nat.lt_trichotomy m k with hlt | rfl | hgt
          · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt) heq_nat
          · exact hne rfl
          · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt) heq_nat
        have hcmp : (compare (Int.ofNat (2 ^ m)) (Int.ofNat (2 ^ k)) == .eq) = false := by
          cases hc : compare (Int.ofNat (2 ^ m)) (Int.ofNat (2 ^ k)) with
          | eq => exact absurd (Int.compare_eq_eq.mp hc) hpow_ne
          | lt | gt => rfl
        rw [hcmp]
        exact ih hnd'.2 hrest
  unfold SpecMap.get stdAlignEnumEntries
  rw [hnodup (List.range 64) List.nodup_range hk_mem]

theorem stdAlignEnumEntries_get_some_pow2 {d : Int} {var : Variant}
    (hget : (SpecMap.mk stdAlignEnumEntries).get d = some var) :
    IsValidStdAlign d ∧
      var = { ty := .Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none
              tagger := SpecMap.mk [(⟨0⟩, (u64IntTy, d))] } := by
  unfold SpecMap.get at hget
  cases hf : stdAlignEnumEntries.find? (fun p => compare p.1 d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    injection hget with hp_snd
    have hmem := List.mem_of_find?_eq_some hf
    have hcmp := List.find?_some hf
    have hpeq : p.1 = d := Int.compare_eq_eq.mp (beq_iff_eq.mp hcmp)
    simp only [stdAlignEnumEntries, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    dsimp only at hpeq hp_snd
    refine ⟨⟨k, hk, hpeq.symm⟩, ?_⟩
    rw [← hp_snd, hpeq]

theorem isValidStdAlign_pow2_pos {d : Int} (hd : IsValidStdAlign d) :
    0 < d ∧ (u64IntTy.canRepresent d = true) := by
  rcases hd with ⟨k, hk, rfl⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  refine ⟨Int.ofNat_lt.mpr h1, ?_⟩
  rw [u64_canRepresent_iff]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h64⟩

theorem stdAlignTy_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) {d : Int} (hd : IsValidStdAlign d) :
    (emp : IProp GF) ⊢ val_valid T env (stdAlignVal d) stdAlignTy := by
  rcases hd with ⟨k, hk, rfl⟩
  have hget := stdAlignEnumEntries_get_pow2 k hk
  iintro _
  unfold val_valid stdAlignVal stdAlignTy stdAlignEnumVal stdAlignEnumTy
  unfold tuple_fields_valid
  isplitr; · ipureintro; rfl
  isplitr
  · unfold val_valid
    dsimp only
    rw [hget]
    unfold val_valid tuple_fields_valid
    ipureintro
    exact ⟨rfl, trivial⟩
  unfold tuple_fields_valid; itrivial

theorem stdLayoutTy_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) {sz d : Int}
    (hsz : u64IntTy.canRepresent sz = true) (hd : IsValidStdAlign d) :
    (emp : IProp GF) ⊢ val_valid T env (stdLayoutVal sz d) stdLayoutTy := by
  iintro _
  have Hal := stdAlignTy_val_valid (GF := GF) env hd
  unfold val_valid stdLayoutVal stdLayoutTy tuple_fields_valid
  isplitr; · ipureintro; rfl
  isplitr; · unfold val_valid; ipureintro; exact hsz
  unfold tuple_fields_valid
  isplitr; · iapply Hal; itrivial
  unfold tuple_fields_valid; itrivial

private theorem std_nonNull_tuple1_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (mk : Option (PointerMeta (BasicProvenance Unit))) (pmk : PointerMetaKind) (sz : Size)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : ptr.addr ≠ 0)
    (hmeta : match mk, pmk with
      | none, .None => True
      | some (.ElementCount c), .ElementCount => (IntType.usizeTy T).canRepresent c = true
      | _, _ => False) :
    (emp : IProp GF) ⊢ val_valid T env (.Tuple [.Ptr (ptr.widen mk)])
      (.Tuple [(⟨0⟩, .PatternedPrim (.Ptr (.Raw pmk)) .PatternedPtrNonNull)] ⟨sz, ⟨3⟩, none⟩ none) := by
  iintro _; unfold val_valid tuple_fields_valid; isplitr; · ipureintro; rfl
  isplitr
  · unfold val_valid; isplitr
    · unfold val_valid ptr_valid; isplitr; · ipureintro; exact hinb
      isplitr
      · ipureintro
        cases mk with
        | none => cases pmk <;> first | exact False.elim hmeta | exact trivial
        | some pm => cases pm <;> cases pmk <;> first | exact False.elim hmeta | exact hmeta
      · dsimp only [PtrType.safePointee]; itrivial
    · ipureintro; simpa [ThinPointer.widen] using hnz
  unfold tuple_fields_valid; itrivial

theorem stdOptionNonNullTy_some_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : ptr.addr ≠ 0) :
    (emp : IProp GF) ⊢ val_valid T env (.Variant 1 (.Tuple [.Ptr (ptr.widen none)])) stdOptionNonNullTy := by
  unfold val_valid stdOptionNonNullTy; exact std_nonNull_tuple1_val_valid env ptr none .None ⟨8⟩ hinb hnz trivial

theorem stdResultNonNullUnitTy_ok_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : ptr.addr ≠ 0) :
    (emp : IProp GF) ⊢ val_valid T env (.Variant 0 (.Tuple [.Ptr (ptr.widen none)])) stdResultNonNullUnitTy := by
  unfold val_valid stdResultNonNullUnitTy; exact std_nonNull_tuple1_val_valid env ptr none .None ⟨8⟩ hinb hnz trivial

theorem stdControlFlowUnitNonNullTy_continue_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit))
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : ptr.addr ≠ 0) :
    (emp : IProp GF) ⊢ val_valid T env (.Variant 0 (.Tuple [.Ptr (ptr.widen none)])) stdControlFlowUnitNonNullTy := by
  unfold val_valid stdControlFlowUnitNonNullTy; exact std_nonNull_tuple1_val_valid env ptr none .None ⟨8⟩ hinb hnz trivial

theorem stdResultSliceNonNullAllocErrorTy_ok_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (ptr : ThinPointer (BasicProvenance Unit)) (count : Int)
    (hinb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hcnt : (IntType.usizeTy T).canRepresent count = true) (hnz : ptr.addr ≠ 0) :
    (emp : IProp GF) ⊢
      val_valid T env (.Variant 0 (.Tuple [.Ptr (ptr.widen (some (.ElementCount count)))]))
        stdResultSliceNonNullAllocErrorTy := by
  unfold val_valid stdResultSliceNonNullAllocErrorTy
  exact std_nonNull_tuple1_val_valid env ptr (some (.ElementCount count)) .ElementCount ⟨16⟩ hinb hnz hcnt

theorem stdAlignTy_layout? (T : Type) [Target T] :
    stdAlignTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl

theorem stdLayoutTy_layout? (T : Type) [Target T] :
    stdLayoutTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl

theorem stdPairUsizeAlignTy_layout? (T : Type) [Target T] :
    stdPairUsizeAlignTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl

theorem stdOptionNonNullTy_layout? (T : Type) [Target T] :
    stdOptionNonNullTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl

theorem stdResultNonNullUnitTy_layout? (T : Type) [Target T] :
    stdResultNonNullUnitTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl

theorem stdControlFlowUnitNonNullTy_layout? (T : Type) [Target T] :
    stdControlFlowUnitNonNullTy.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl

theorem stdResultSliceNonNullAllocErrorTy_layout? (T : Type) [Target T] :
    stdResultSliceNonNullAllocErrorTy.layout? T = some (.Sized ⟨16⟩ ⟨3⟩) := rfl

end StdTypes

section CoreWPHelpers

private theorem wpi_evalPlace_local_pure
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ⊢@{IProp GF} WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalPlaceLang env (.Local loc))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = (({ ptr := ptr.widen none, aligned := true }, ty),
          { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝) }} :=
  iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env loc fr ty ptr
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc

/-- `cfg_region_wp` rule for `Terminator.Intrinsic .Assume [cond] (.Local retLoc) (some nb)`. -/
theorem std_cfg_region_wp_assume_bool
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (cond : ValueExpr) (retLoc : LocalName) (nb : BbName)
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (argTy : Ty) (P Q : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic .Assume [cond] (.Local retLoc) (some nb))
    (hfret : fr.func.locals.get retLoc = some unitTy)
    (hret : fr.locals.get retLoc = some ret_ptr)
    (hwf_unit : unitTy.Wf T env.prog)
    (hcond : P ⊢ WPi embedLangStep tid (ExceptT.run
        (({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).evalValueLang env cond)) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, argTy),
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up })⌝ ∗ Q) }}) :
    ▷ (live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy ∗
      P ∗
      (live_place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitValue unitTy -∗
        Q -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  refine cfg_region_wp_intrinsic env TermPost tid exits callers fr up blk
    .Assume [cond] (.Local retLoc) nb hblk heq hterm _ ?_
  refine iwp_evalTerminator_intrinsic hwide (threadWP env TermPost) TermPost tid self env
    .Assume [cond] (.Local retLoc) nb _ _ ?_
  iintro ⟨Hret_u, HP, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up retLoc unitTy ret_ptr hfret hret
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res1 %hres1; subst hres1; dsimp only
  dsimp only [SpecList.mapStateM]
  iapply (wpi_lang_noErr_bind (threadWP env TermPost) NoErrPost tid ⊤ ⊤ ⊤)
  ihave Hc := hcond $$ HP
  iapply IrisITree.wpi_wand $$ Hc; iintro %res2 ⟨%hres2, HQ⟩; subst hres2; dsimp only
  rw [pure_bind, embedLangStep_pure]
  iapply (wpi_pure (PROP := IProp GF))
  ihave Hass := iwp_evalIntrinsic_assume_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    self env true argTy
  iapply IrisITree.wpi_wand $$ [Hass]
  · iapply Hass; ipureintro; rfl
  · iintro %res3 %hres3
    rcases hres3 with rfl
    dsimp only
    icases live_place_pts_uninit_acc_write env { ptr := ret_ptr.widen none, aligned := true } (.own 1) unitTy $$
      Hret_u with ⟨Hun_raw, Hret_close⟩
    have hjb : self.jumpToBlock nb = ITree.ret { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up } :=
      Thread.jumpToBlock_append_singleton callers fr .Enabled up nb
    iexists { stack := callers ++ [fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }
    isplitr; · ipureintro; exact ⟨hwf_unit, hjb⟩
    have hunit : (Value.Tuple [] : Value (Memory.Provenance (BasicMem T))) = unitValue := rfl
    rw [hunit]
    isplitr
    · iapply (val_valid_unit (GF := GF) env); itrivial
    isplitl [Hun_raw]; · iexact Hun_raw
    iintro Hret_p
    isplitr; · ipureintro; rfl
    ihave Hw := BI.and_elim_l $$ Hret_close
    ihave Hret_live := Hw $$ %unitValue Hret_p
    iapply Hk $$ Hret_live HQ

/-- Step `Terminator.Switch (.UnOp (.Cast (.Transmute u8)) (.Load (.Local scrut))) cases defaultBb`. -/
theorem std_live_wp_switch_bool_transmute
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (scrut : LocalName) (scrut_ptr : ThinPointer (BasicProvenance Unit))
    (cases : SpecMap Int BbName) (defaultBb : BbName) (dq : DFrac) (b : Bool) (R : IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator =
      .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.Load (.Local scrut)))
        cases defaultBb)
    (hfty : fr.func.locals.get scrut = some .Bool)
    (hloc : fr.locals.get scrut = some scrut_ptr)
    (hwf : Ty.Bool.Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗ R ∗
      (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Bool b) .Bool -∗
        R -∗ cfg_region_wp env TermPost tid exits
          { stack := callers ++ [fr.jumpToBlock ((cases.get (if b then 1 else 0)).getD defaultBb)],
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk
    (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩))) (.Load (.Local scrut)))
    cases defaultBb hblk heq hterm _ ?_
  iintro ⟨Hs, HR, Hk⟩
  let self : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  let th2 : Thread (BasicMem T) :=
    { stack := callers ++ [fr.jumpToBlock ((cases.get (if b then 1 else 0)).getD defaultBb)],
      state := .Enabled, unwind_payloads := up }
  let Φ0 : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF := fun (vty, th') =>
    iprop(∃ discr th_next,
      ⌜vty.1 = .Int discr ∧ th'.jumpToBlock ((cases.get discr).getD defaultBb) = .ret th_next ∧
        th_next.state = .Enabled⌝ ∗
      cfg_region_wp env TermPost tid exits th_next)
  let P0 : IProp GF := iprop(live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗ R ∗
    (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Bool b) .Bool -∗
      R -∗ cfg_region_wp env TermPost tid exits th2))
  iapply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid
    self env (.Load (.Local scrut)) Φ0 P0)
  · iintro ⟨Hs', HR', Hk'⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      self env fr scrut .Bool scrut_ptr dq (.Bool b)
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc hwf (by simp [Ty.hasNoSafePtrs]) $$ Hs'
    iapply IrisITree.wpi_wand $$ Hld
    iintro %res ⟨%hres, Hs''⟩; subst hres
    iexists b
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    dsimp only [Φ0]
    iexists (if b then 1 else 0), th2
    isplitr
    · ipureintro
      exact ⟨rfl, Thread.jumpToBlock_append_singleton callers fr .Enabled up ((cases.get (if b then 1 else 0)).getD defaultBb), rfl⟩
    iapply Hk' $$ Hs'' HR'
  · dsimp only [P0]; iframe Hs HR Hk

/-- Step `Assign (.Local dst) (.Constant (.Bool b) .Bool)` into uninitialized `dst`. -/
theorem std_live_wp_assign_const_bool_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (b : Bool) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Constant (.Bool b) .Bool)))
    (hfdst : fr.func.locals.get dst = some .Bool) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_bool : Ty.Bool.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Constant (.Bool b) .Bool) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst .Bool dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hc := iwp_evalValue_constant_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env b
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %res2 %hres2; subst hres2; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_bool⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; trivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst'

/-- Step `Assign (.Local dst) (.Constant (.Bool b) .Bool)` overwriting initialized `dst`. -/
theorem std_live_wp_assign_const_bool
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst : LocalName) (b : Bool) (v_old : MrValue) (dst_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Constant (.Bool b) .Bool)))
    (hfdst : fr.func.locals.get dst = some .Bool) (hdst : fr.locals.get dst = some dst_ptr)
    (hwf_bool : Ty.Bool.Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_old .Bool ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place env TermPost tid exits callers fr up blk
    (.Local dst) (.Constant (.Bool b) .Bool) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst .Bool dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hc := iwp_evalValue_constant_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env b
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %res2 %hres2; subst hres2; dsimp only
  iexists v_old
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_bool⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; trivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst'

private theorem std_instLawfulBEqBasicProv : @LawfulBEq (BasicProvenance Unit) instBEqProd := by
  refine { rfl := ?_, eq_of_beq := ?_ }
  · intro a; rcases a with ⟨⟨x⟩, ⟨⟩⟩
    change (x == x && (() == ())) = true
    simp
  · intro a b h; rcases a with ⟨⟨x⟩, ⟨⟩⟩; rcases b with ⟨⟨y⟩, ⟨⟩⟩
    change (x == y && (() == ())) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩; rfl

private theorem std_beq_eq_of_lawful {α : Type} (b1 b2 : BEq α)
    (l1 : @LawfulBEq α b1) (l2 : @LawfulBEq α b2) : b1 = b2 := by
  have hfn : b1.beq = b2.beq := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; have heq := @eq_of_beq α b1 l1 x y h; subst heq; exact @beq_self_eq_true α b2 l2.toReflBEq x
    · intro h; have heq := @eq_of_beq α b2 l2 x y h; subst heq; exact @beq_self_eq_true α b1 l1.toReflBEq x
  cases b1; cases b2; cases hfn; rfl

private theorem std_basicProv_beq_eq {T : Type} [Target T] :
    (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) =
      (instBEqProd : BEq (BasicProvenance Unit)) :=
  std_beq_eq_of_lawful _ _ inferInstance std_instLawfulBEqBasicProv

private theorem std_ty_decode_basicProv_to_mem {T : Type} [Target T] (ty : Ty)
    (bytes : SpecList (AbstractByte (BasicProvenance Unit))) (v : Value (BasicProvenance Unit))
    (h : @OptionT.run _ _ (@Ty.decode T _ (BasicProvenance Unit) instBEqProd ty bytes) = .ret (some v)) :
    @OptionT.run _ _ (@Ty.decode T _ (Memory.Provenance (BasicMem T))
      (@instBEqOfDecidableEq (Memory.Provenance (BasicMem T)) (@Memory.provDecEq (BasicMem T) _)) ty bytes) =
      .ret (some v) := by
  rw [std_basicProv_beq_eq (T := T)]
  exact h

/-- Transmute a thin raw pointer local between any two thin raw pointer types into an uninitialized local. -/
theorem std_live_wp_assign_transmute_rawPtr_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (old_ptr_ty new_ptr_ty : PtrType)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr old_ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr new_ptr_ty).Wf T env.prog) (hwf_src : (Ty.Ptr old_ptr_ty).Wf T env.prog)
    (hold_mk : old_ptr_ty.metaKind = .None) (hold_safe : old_ptr_ty.safePointee = none)
    (hnew_mk : new_ptr_ty.metaKind = .None) (hnew_safe : new_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn) (hnot_fn : new_ptr_ty ≠ .FnPtr)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    let v : MrValue := .Ptr (thin_ptr.widen none)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr old_ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr old_ptr_ty) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro v
  have hno_src : (Ty.Ptr old_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hold_safe]
  have hno_dst : (Ty.Ptr new_ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hnew_safe]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr new_ptr_ty) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_unOp_cast_transmute_rawPtr (threadWP env TermPost) NoErrPost tid)
    _ _ new_ptr_ty (.Load (.Local src)) hnew_mk hnew_safe hnot_vt hnot_fn
  iintro ⟨⟨⟨Hdst, Hsrc⟩, Hk⟩, _⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr old_ptr_ty)
    src_ptr dq v (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  iexists old_ptr_ty, thin_ptr
  isplitr; · ipureintro; exact ⟨rfl, rfl, hold_mk, haddr⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr
  · unfold val_valid ptr_valid
    isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; rw [hnew_mk]; dsimp only [PtrType.metaKind, ThinPointer.widen]
    rw [hnew_safe]
    cases new_ptr_ty with
    | VTablePtr tn => exact absurd rfl (hnot_vt tn)
    | FnPtr => exact absurd rfl hnot_fn
    | _ => itrivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

private theorem std_live_wp_assign_transmute_local_core {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (src_ty dst_ty : Ty) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (v_src v_dst : MrValue) (al_old al_new : Align) (sz : Size)
    (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some dst_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some src_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : dst_ty.Wf T env.prog) (hwf_src : src_ty.Wf T env.prog)
    (hno_src : src_ty.hasNoSafePtrs = true) (hno_dst : dst_ty.hasNoSafePtrs = true)
    (hlay_old : src_ty.layout T = .ret (.Sized sz al_old)) (hlay_new : dst_ty.layout T = .ret (.Sized sz al_new))
    (henc_old : Ty.encode T src_ty v_src = .ret bs)
    (hdec_new : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd dst_ty bs) = .ret (some v_dst))
    (hval_new : (emp : IProp GF) ⊢ val_valid T env v_dst dst_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) dst_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v_src src_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_dst dst_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v_src src_ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.Transmute dst_ty)) (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst dst_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src src_ty src_ptr dq v_src
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  apply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid) _ _ dst_ty (.Load (.Local src)) hno_dst
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  iexists al_old, al_new, sz, bs, v_dst
  isplitr; · ipureintro; exact ⟨hlay_old, hlay_new, henc_old, std_ty_decode_basicProv_to_mem dst_ty bs _ hdec_new⟩
  isplitr; · iapply hval_new; itrivial
  iintro _; isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hval_new; itrivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Transmute a thin raw pointer local (`*const ()` / `*mut ()`) to `u64` (`usize`) address. -/
theorem std_live_wp_assign_transmute_rawPtr_to_u64_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some u64Ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_u64 : u64Ty.Wf T env.prog) (hwf_src : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmk : ptr_ty.metaKind = .None) (hsafe : ptr_ty.safePointee = none)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) :
    let v : MrValue := .Ptr (thin_ptr.widen none)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) u64Ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int thin_ptr.addr) u64Ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro v; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
  have hwp : ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hmk]; rfl
  have hdec_ptr := decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_int : OptionT.run (decodeIntBytes T u64IntTy bs) = .ret (some thin_ptr.addr) := by
    simpa [u64IntTy, hptrSize] using (decodePtr_decodeIntBytes T bs thin_ptr hdec_ptr).2
  have hdec_u64 : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd u64Ty bs) = .ret (some (.Int thin_ptr.addr)) := by
    unfold u64Ty Ty.decode; simp only [OptionT.run_bind, hdec_int, Pure.pure, Option.elimM]; rfl
  refine std_live_wp_assign_transmute_local_core hwide env TermPost tid exits callers fr up blk
    dst src (.Ptr ptr_ty) u64Ty dst_ptr src_ptr dq v (.Int thin_ptr.addr) (Target.ptrAlign T)
    (min ⟨3⟩ (Target.intMaxAlign T)) (Target.ptrSize T) bs hblk hne hstmt hfdst hdst hfsrc hsrc
    hwf_u64 hwf_src (by simp [Ty.hasNoSafePtrs, hsafe]) (by simp [u64Ty, Ty.hasNoSafePtrs])
    (by simp [Ty.layout, hmk]; rfl)
    (by unfold u64Ty Ty.layout IntType.align
        simp only [show Align.fromBytes u64IntTy.size.bytes = some ⟨3⟩ from rfl, Option.unwrapM, pure_bind]; rw [hptrSize]; rfl)
    (by unfold Ty.encode; simp only [v, hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw)
    hdec_u64 (by iintro _; unfold val_valid; ipureintro; simpa [u64IntTy, hptrSize, IntType.canRepresent] using haddr)

/-- Transmute a non-null thin raw pointer local (`*mut T` / `*const T`) into `stdNonNullThinTy`. -/
theorem std_live_wp_assign_transmute_rawPtr_to_nonNull_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute stdNonNullThinTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some stdNonNullThinTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : stdNonNullThinTy.Wf T env.prog) (hwf_src : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hmk : ptr_ty.metaKind = .None) (hsafe : ptr_ty.safePointee = none)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hnz : thin_ptr.addr ≠ 0) :
    let v : MrValue := .Ptr (thin_ptr.widen none)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdNonNullThinTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v stdNonNullThinTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v (.Ptr ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro v; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
  have hwp : ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hmk]; rfl
  have hdec_ptr := decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_raw : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr (.Raw .None)) bs) = .ret (some v) := by
    unfold Ty.decode; have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl
    simp only [OptionT.run_bind, hwp0]
    change OptionT.run (do let ptr ← decodePtr T bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  have hdec_nn : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd stdNonNullThinTy bs) = .ret (some v) := by
    have hnz_b : ((thin_ptr.widen none).thin_pointer.addr == 0) = false := beq_false_of_ne (by simpa [ThinPointer.widen] using hnz)
    unfold stdNonNullThinTy; rw [Ty.decode]; simp only [OptionT.run_bind, hdec_raw, Option.elimM]; dsimp only [v]
    simp only [Bind.bind, Specr.ITree.bind, Option.elim, OptionT.run, OptionT.pure, Pure.pure, Specr.ITree.pure, hnz_b, Bool.false_eq_true, ↓reduceIte]; rfl
  refine std_live_wp_assign_transmute_local_core hwide env TermPost tid exits callers fr up blk
    dst src (.Ptr ptr_ty) stdNonNullThinTy dst_ptr src_ptr dq v v (Target.ptrAlign T)
    (Target.ptrAlign T) (Target.ptrSize T) bs hblk hne hstmt hfdst hdst hfsrc hsrc
    hwf_dst hwf_src (by simp [Ty.hasNoSafePtrs, hsafe]) stdNonNullThinTy_hasNoSafePtrs
    (by simp [Ty.layout, hmk]; rfl) rfl
    (by unfold Ty.encode; simp only [v, hwp, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw)
    hdec_nn ?_
  iintro _; unfold val_valid; isplitr
  · unfold val_valid ptr_valid; isplitr; · ipureintro; exact haddr
    isplitr; · ipureintro; dsimp only [PtrType.metaKind, ThinPointer.widen]
    dsimp only [PtrType.safePointee]; itrivial
  · ipureintro; exact hnz

/-- Transmute `stdNonNullThinTy` local into a thin raw pointer (`*mut T` / `*const T`). -/
theorem std_live_wp_assign_transmute_nonNull_to_rawPtr_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (new_ptr_ty : PtrType) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr new_ptr_ty))) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr new_ptr_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some stdNonNullThinTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr new_ptr_ty).Wf T env.prog) (hwf_src : stdNonNullThinTy.Wf T env.prog)
    (hnew_mk : new_ptr_ty.metaKind = .None) (hnew_safe : new_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, new_ptr_ty ≠ .VTablePtr tn) (hnot_fn : new_ptr_ty ≠ .FnPtr)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (_hnz : thin_ptr.addr ≠ 0) :
    let v : MrValue := .Ptr (thin_ptr.widen none)
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr new_ptr_ty) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v stdNonNullThinTy ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v (.Ptr new_ptr_ty) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v stdNonNullThinTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro v; obtain ⟨bs_u8, _, henc_raw, _⟩ := encodePtr_eq_ret T thin_ptr haddr
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b (thin_ptr.provenance.map fun p => ⟨p, i⟩)
  have hdec_ptr := decodePtr_encodePtr_ret T thin_ptr bs ((runPanic_eq_ok_iff _ _).mpr henc_raw)
  have hdec_new : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Ptr new_ptr_ty) bs) = .ret (some v) := by
    unfold Ty.decode; have hwp : new_ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hnew_mk]; rfl
    simp only [OptionT.run_bind, hwp]
    change OptionT.run (do let ptr ← decodePtr T bs; return Value.Ptr (ptr.widen none)) = _
    simp only [OptionT.run_bind, hdec_ptr, Pure.pure, Option.elimM]; rfl
  refine std_live_wp_assign_transmute_local_core hwide env TermPost tid exits callers fr up blk
    dst src stdNonNullThinTy (.Ptr new_ptr_ty) dst_ptr src_ptr dq v v (Target.ptrAlign T)
    (Target.ptrAlign T) (Target.ptrSize T) bs hblk hne hstmt hfdst hdst hfsrc hsrc
    hwf_dst hwf_src stdNonNullThinTy_hasNoSafePtrs (by simp [Ty.hasNoSafePtrs, hnew_safe])
    rfl (by simp [Ty.layout, hnew_mk]; rfl)
    (by unfold stdNonNullThinTy; rw [Ty.encode]; unfold Ty.encode
        have hwp0 : (PtrType.Raw .None).asWidePair T = .ret none := rfl
        simp only [v, hwp0, ThinPointer.widen, Option.isNone_none, assertM, ↓reduceIte, pure_bind]; exact henc_raw)
    hdec_new ?_
  iintro _; unfold val_valid ptr_valid; isplitr; · ipureintro; exact haddr
  isplitr; · ipureintro; rw [hnew_mk]; dsimp only [PtrType.metaKind, ThinPointer.widen]
  rw [hnew_safe]; cases new_ptr_ty with
  | VTablePtr tn => exact absurd rfl (hnot_vt tn)
  | FnPtr => exact absurd rfl hnot_fn
  | _ => itrivial

/-- Extract the thin pointer from a wide/slice pointer local (`dst = GetThinPointer (Load src)`). -/
theorem std_live_wp_assign_getThinPointer_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (ptr_ty : PtrType) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (p : Pointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp .GetThinPointer (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .None))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Ptr ptr_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr (.Raw .None)).Wf T env.prog) (hwf_src : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hsafe : ptr_ty.safePointee = none) (hinb : SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .None)) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Ptr p) (.Ptr ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr { p with metadata := none }) (.Ptr (.Raw .None)) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Ptr p) (.Ptr ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_src : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp .GetThinPointer (.Load (.Local src))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Ptr (.Raw .None)) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Ptr ptr_ty)
    src_ptr dq (.Ptr p) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  apply (iwp_evalValue_unOp_getThinPointer (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  iexists p, ptr_ty; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · (unfold val_valid ptr_valid; isplitr; · ipureintro; exact hinb
              isplitr; · ipureintro; dsimp only [PtrType.metaKind]
              dsimp only [PtrType.safePointee]; itrivial)
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Construct a 1-field tuple from a `noSafePtrs` local into an uninitialized local. -/
theorem std_live_wp_assign_tuple1_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (tup_ty f_ty : Ty) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local src)] tup_ty)))
    (hfdst : fr.func.locals.get dst = some tup_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some f_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_tup : tup_ty.Wf T env.prog) (hwf_f : f_ty.Wf T env.prog) (hno : f_ty.hasNoSafePtrs = true)
    (hval_tup : val_valid T env v f_ty ⊢@{IProp GF} val_valid T env (.Tuple [v]) tup_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tup_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v f_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v]) tup_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v f_ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local src)] tup_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst tup_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq v f_ty $$ Hsrc with ⟨Hsrc, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src f_ty src_ptr dq v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_f hno $$ Hsrc
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, Hk⟩, _⟩, #Hv0⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %res3 %hres3; rcases hres3 with rfl
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_tup⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hval_tup; iexact Hv0
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Construct a 2-field tuple from two `noSafePtrs` locals into an uninitialized local. -/
theorem std_live_wp_assign_tuple2_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst s1 s2 : LocalName) (tup_ty ty1 ty2 : Ty) (dst_ptr p1 p2 : ThinPointer (BasicProvenance Unit))
    (dq1 dq2 : DFrac) (v1 v2 : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Tuple [.Load (.Local s1), .Load (.Local s2)] tup_ty)))
    (hfdst : fr.func.locals.get dst = some tup_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfs1 : fr.func.locals.get s1 = some ty1) (hs1 : fr.locals.get s1 = some p1)
    (hfs2 : fr.func.locals.get s2 = some ty2) (hs2 : fr.locals.get s2 = some p2)
    (hwf_tup : tup_ty.Wf T env.prog) (hwf1 : ty1.Wf T env.prog) (hwf2 : ty2.Wf T env.prog)
    (hno1 : ty1.hasNoSafePtrs = true) (hno2 : ty2.hasNoSafePtrs = true)
    (hval_tup : val_valid T env v1 ty1 ∗ val_valid T env v2 ty2 ⊢@{IProp GF} val_valid T env (.Tuple [v1, v2]) tup_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) tup_ty ∗
      live_place_pts T env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Tuple [v1, v2]) tup_ty -∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 -∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Tuple [.Load (.Local s1), .Load (.Local s2)] tup_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hs1, Hs2, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst tup_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := p1.widen none, aligned := true } dq1 v1 ty1 $$ Hs1 with ⟨Hs1, #Hv1⟩
  icases live_place_pts_extract_val_valid env { ptr := p2.widen none, aligned := true } dq2 v2 ty2 $$ Hs2 with ⟨Hs2, #Hv2⟩
  ihave Hld1 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s1 ty1 p1 dq1 v1
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfs1 hs1 hwf1 hno1 $$ Hs1
  ihave Hld2 := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr s2 ty2 p2 dq2 v2
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfs2 hs2 hwf2 hno2 $$ Hs2
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, _⟩, #Hv1a⟩, #Hv2a⟩, Hld1⟩, Hld2⟩
  iapply IrisITree.wpi_wand $$ Hld1; iintro %res2 ⟨%hres2, Hs1'⟩; subst hres2; dsimp only
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨⟨⟨Hdst, Hk⟩, _⟩, #Hv1b⟩, #Hv2b⟩, Hld2⟩, Hs1'⟩
  iapply IrisITree.wpi_wand $$ Hld2; iintro %res3 ⟨%hres3, Hs2'⟩; subst hres3; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %res4 %hres4; rcases hres4 with rfl; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_tup⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr
  · iapply hval_tup
    isplitr
    · iexact Hv1b
    · iexact Hv2b
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hs1' Hs2'

/-- Construct an enum variant wrapping a 1-field tuple from a `noSafePtrs` local (`dst = Variant discr (Tuple [Load src]) enumTy`). -/
theorem std_live_wp_assign_variant_tuple1_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (discr : Int) (enum_ty tup_ty f_ty : Ty)
    (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (v : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Variant discr (.Tuple [.Load (.Local src)] tup_ty) enum_ty)))
    (hfdst : fr.func.locals.get dst = some enum_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some f_ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_enum : enum_ty.Wf T env.prog) (hwf_f : f_ty.Wf T env.prog) (hno : f_ty.hasNoSafePtrs = true)
    (hval_var : val_valid T env v f_ty ⊢@{IProp GF} val_valid T env (.Variant discr (.Tuple [v])) enum_ty) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) enum_ty ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v f_ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Variant discr (.Tuple [v])) enum_ty -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v f_ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Variant discr (.Tuple [.Load (.Local src)] tup_ty) enum_ty) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst enum_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases live_place_pts_extract_val_valid env { ptr := src_ptr.widen none, aligned := true } dq v f_ty $$ Hsrc with ⟨Hsrc, #Hv⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src f_ty src_ptr dq v
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_f hno $$ Hsrc
  apply (iwp_evalValue_variant (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, Hk⟩, _⟩, #Hv0⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %res3 %hres3; rcases hres3 with rfl
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_enum⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply hval_var; iexact Hv0
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Step `dst = BinOp (.Rel op) (.Load (.Local src)) (.Constant (.Int 0) int_ty)` into an uninitialized `Bool` local. -/
theorem std_live_wp_assign_relop_int_zero_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (op : RelOp) (int_ty : IntType) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (x : Int) (b : Bool)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.BinOp (.Rel op) (.Load (.Local src)) (.Constant (.Int 0) (.Int int_ty)))))
    (hfdst : fr.func.locals.get dst = some .Bool) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some (.Int int_ty)) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_bool : Ty.Bool.Wf T env.prog) (hwf_int : (Ty.Int int_ty).Wf T env.prog) (_hrep0 : int_ty.canRepresent 0 = true)
    (hrel : @GlobalEnv.evalRelOp (BasicProvenance Unit) op (compare x 0) = (.Bool b, .Bool)) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int x) (.Int int_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int x) (.Int int_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.BinOp (.Rel op) (.Load (.Local src)) (.Constant (.Int 0) (.Int int_ty))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst .Bool dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src (.Int int_ty)
    src_ptr dq (.Int x) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_int hno_int $$ Hsrc
  apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env 0 (.Int int_ty)
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %res3 %hres3; subst hres3; dsimp only
  iexists int_ty, x, 0
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  rw [hrel]
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_bool⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; trivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Read a `noSafePtrs` field from a shared/mut-referenced tuple local (`dst = Load (Field (Deref (Load r) tupTy) field)`). -/
theorem std_live_wp_assign_field_load_deref_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst r : LocalName) (ptr_ty : PtrType) (pointee : PointeeInfo) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (field : Nat) (foff : Offset) (field_ty : Ty) (totalSz fieldSz : Size) (totalAl fieldAl : Align)
    (dst_ptr r_ptr : ThinPointer (BasicProvenance Unit)) (p_ptr : Pointer (BasicProvenance Unit))
    (dq_r dq_p : DFrac) (vals : List MrValue) (v_f : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Load (.Field (.Deref (.Load (.Local r)) (.Tuple sized_fields headLay none)) (Int.ofNat field)))))
    (hfdst : fr.func.locals.get dst = some field_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfr : fr.func.locals.get r = some (.Ptr ptr_ty)) (hr : fr.locals.get r = some r_ptr)
    (hwf_r : (Ty.Ptr ptr_ty).Wf T env.prog) (hwf_tup : (Ty.Tuple sized_fields headLay none).Wf T env.prog)
    (hwf_fld : field_ty.Wf T env.prog) (hno_fld : field_ty.hasNoSafePtrs = true)
    (hsafe : ptr_ty.safePointee = some pointee) (hmeta : p_ptr.metadata = none)
    (hlay_tot : (Ty.Tuple sized_fields headLay none).layout? T = some (.Sized totalSz totalAl))
    (hsz_pt : env.computeSize pointee.layout p_ptr.metadata = .ret totalSz)
    (hal_pt : env.computeAlign pointee.layout p_ptr.metadata = .ret totalAl)
    (haligned_root : totalAl.isAligned p_ptr.thin_pointer.addr = true)
    (hfield : sized_fields[field]? = some (foff, field_ty)) (hval_get : vals[field]? = some v_f)
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ totalSz.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (p_ptr.thin_pointer.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned_flds : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p_ptr.thin_pointer.addr + f.1.bytes) = true) :
    let p : MrPlace := { ptr := p_ptr, aligned := true }; let tupTy := Ty.Tuple sized_fields headLay none
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) field_ty ∗
      live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) ∗
      live_place_pts T env p dq_p (.Tuple vals) tupTy ∗ live_place_inbounds T p totalSz ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_f field_ty -∗
        live_place_pts T env { ptr := r_ptr.widen none, aligned := true } dq_r (.Ptr p_ptr) (.Ptr ptr_ty) -∗
        live_place_pts T env p dq_p (.Tuple vals) tupTy -∗ live_place_inbounds T p totalSz -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro p tupTy
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst)
    (.Load (.Field (.Deref (.Load (.Local r)) tupTy) (Int.ofNat field))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hr, Hp, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst field_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld_r := iwp_evalValue_load_local_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr r (.Ptr ptr_ty) r_ptr dq_r
    (.Ptr p_ptr) iprop(live_place_pts T env p dq_p (.Tuple vals) tupTy ∗ live_place_inbounds T p totalSz)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfr hr hwf_r
    (live_checkValueDeref_ptr_sized (threadWP env TermPost) NoErrPost tid env p dq_p (.Tuple vals) tupTy ptr_ty
      pointee totalSz totalAl hsafe hsz_pt hlay_tot) $$ [Hr Hp]
  · iframe Hr Hp Hinb
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_deref_safe_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, #Hinb0⟩, Hk⟩, _⟩, Hld_r⟩
  iapply IrisITree.wpi_wand $$ Hld_r; iintro %res_r ⟨%hres_r, Hr', ⟨Hp', #Hinb'⟩⟩; subst hres_r; dsimp only
  have hty_lay := Ty.layout_eq_ret_of_layout? T tupTy (.Sized totalSz totalAl) hlay_tot
  have hfld_lay := Ty.layout_eq_ret_of_layout? T field_ty (.Sized fieldSz fieldAl) hlay_fld
  have hal_zero : env.computeAlign (.Sized totalSz totalAl) p_ptr.metadata = .ret totalAl := by rw [hmeta]; simp [GlobalEnv.computeAlign]; rfl
  iexists p_ptr, ptr_ty, pointee, totalAl, totalSz, (.Sized totalSz totalAl), totalAl, dq_p, (.Tuple vals), tupTy, totalAl
  isplitr; · ipureintro; exact ⟨rfl, rfl, hsafe, hal_pt, haligned_root, hsz_pt, hty_lay, hal_zero, hlay_tot⟩
  simp only [haligned_root]; isplitl [Hp']; · iexact Hp'
  isplitr; · iexact Hinb'
  iintro Hp''
  have hidx_m : SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (foff, field_ty) := by simp [SpecList.indexAtM, hfield]; rfl
  have hlen_lt : (Int.ofNat field : Int) < SpecList.len sized_fields := by have ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hfield; simp [SpecList.len]; exact hlt'
  have hsz_zero : env.computeSize (.Sized totalSz totalAl) p.ptr.metadata = .ret totalSz := by simp [GlobalEnv.computeSize, p, hmeta]; rfl
  have hacc_off := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env p dq_p (.Tuple vals) tupTy totalSz totalAl Size.ZERO foff hlay_tot (by simp [Size.ZERO]; exact hle)
  have hplace_zero : (placeOffset p Size.ZERO).ptr.thin_pointer = p.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]
  rw [hplace_zero] at hacc_off; icases hacc_off $$ [Hp'' Hinb'] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hp'' Hinb'
  iexists sized_fields, headLay, none, foff, field_ty, (.Sized totalSz totalAl), totalSz, (.Sized fieldSz fieldAl), dq_a
  isplitr; · ipureintro; refine ⟨rfl, Int.natCast_nonneg field, hlen_lt, hidx_m, hty_lay, hsz_zero, hle, hfld_lay, hinb_off, hinb_addr⟩
  isplitl [Halive]; · iexact Halive
  iintro Halive'; simp only [show (!(LayoutStrategy.Sized fieldSz fieldAl).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hp''' := Hclose_off $$ Hraw Halive'
  icases (live_place_pts_tuple_field_acc_read (GF := GF) env p dq_p vals sized_fields headLay field foff field_ty hwf_tup haligned_flds hfield) $$ Hp''' with ⟨%vi, %hvi, Hfld, Hclose_fld⟩
  have hveq : vi = v_f := by rw [hval_get] at hvi; cases hvi; rfl
  subst hveq
  have hfld_place_eq : ({ p with ptr := (ThinPointer.widen { addr := p.ptr.thin_pointer.addr + foff.bytes, provenance := p.ptr.thin_pointer.provenance } none) } : MrPlace) = placeOffset p foff := by simp [placeOffset, p, ThinPointer.widen]
  rw [hfld_place_eq]; icases live_place_pts_extract_val_valid env (placeOffset p foff) dq_p vi field_ty $$ Hfld with ⟨Hfld, #Hv⟩
  iexists dq_p, vi; isplitr; · ipureintro; exact ⟨hwf_fld, hno_fld⟩
  isplitl [Hfld]; · iexact Hfld
  iintro Hfld'; ihave Hp_back := Hclose_fld $$ Hfld'
  isplitr; · ipureintro; exact ⟨trivial, hwide, hwf_fld⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, trivial⟩
  iapply Hk $$ Hdst' Hr' Hp_back Hinb'

/-- Cast `GetDiscriminant (.Local e)` via `IntToInt dstIntTy` into an uninitialized integer local. -/
theorem std_live_wp_assign_intToInt_getDiscriminant_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst e : LocalName) (variants : SpecMap Int Variant) (discr_ty dst_int_ty : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (dst_ptr e_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (d : Int) (data : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local e)))))
    (hfdst : fr.func.locals.get dst = some (.Int dst_int_ty)) (hdst : fr.locals.get dst = some dst_ptr)
    (hfe : fr.func.locals.get e = some (.Enum variants discr_ty disc size align)) (he : fr.locals.get e = some e_ptr)
    (hwf_dst : (Ty.Int dst_int_ty).Wf T env.prog) (hwf_e : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hrep : dst_int_ty.canRepresent (dst_int_ty.bringInBounds d) = true)
    (hsz_s : SpecInt.inBounds size.bytes .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds e_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (hend_u : SpecInt.inBounds (e_ptr.addr + size.bytes) .Unsigned (Target.ptrSize T) = true) :
    let ep : MrPlace := { ptr := e_ptr.widen none, aligned := true }; let ety := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int dst_int_ty) ∗
      live_place_pts T env ep dq (.Variant d data) ety ∗ live_place_inbounds T ep size ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (dst_int_ty.bringInBounds d)) (.Int dst_int_ty) -∗
        live_place_pts T env ep dq (.Variant d data) ety -∗ live_place_inbounds T ep size -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro ep ety
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.Cast (.IntToInt dst_int_ty)) (.GetDiscriminant (.Local e))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, He, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int dst_int_ty) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_unOp_cast_intToInt (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_getDiscriminant_live (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, He⟩, #Hinb0⟩, Hk⟩, _⟩
  ihave Hpl_e := wpi_evalPlace_local_pure env TermPost tid callers fr up e ety e_ptr hfe he
  iapply IrisITree.wpi_wand $$ Hpl_e; iintro %res2 %hres2; subst hres2; dsimp only
  iexists variants, discr_ty, disc, size, align, dq, d, data
  isplitr; · ipureintro; exact ⟨rfl, hwf_e, hsz_s, haddr_u, hend_u⟩
  isplitl [He]; · iexact He
  isplitr; · iexact Hinb0
  iintro He'; iexists d; isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; exact hrep
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' He' Hinb0

/-- Read a `noSafePtrs` field of a downcasted local enum (`dst = Load (Field (Downcast (Local e) d) field)`). -/
theorem std_live_wp_assign_field_load_downcast_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst e : LocalName) (d : Int) (variants : SpecMap Int Variant) (discr_ty : IntType) (disc : Discriminator)
    (size : Size) (align : Align) (var : Variant) (sized_fields : List (Offset × Ty)) (headLay : TupleHeadLayout)
    (field : Nat) (foff : Offset) (field_ty : Ty) (fieldSz : Size) (fieldAl : Align)
    (dst_ptr e_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (vals : List MrValue) (v_f : MrValue)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Field (.Downcast (.Local e) d) (Int.ofNat field)))))
    (hfdst : fr.func.locals.get dst = some field_ty) (hdst : fr.locals.get dst = some dst_ptr)
    (hfe : fr.func.locals.get e = some (.Enum variants discr_ty disc size align)) (he : fr.locals.get e = some e_ptr)
    (hwf_e : (Ty.Enum variants discr_ty disc size align).Wf T env.prog)
    (hwf_fld : field_ty.Wf T env.prog) (hno_fld : field_ty.hasNoSafePtrs = true)
    (hget : variants.get d = some var) (hempty : var.tagger.entries = [])
    (hvty : var.ty = .Tuple sized_fields headLay none)
    (hfield : sized_fields[field]? = some (foff, field_ty)) (hval_get : vals[field]? = some v_f)
    (hlay_fld : field_ty.layout? T = some (.Sized fieldSz fieldAl)) (hle : foff.raw ≤ size.raw)
    (hinb_off : SpecInt.inBounds foff.bytes .Signed (Target.ptrSize T) = true)
    (hinb_addr : SpecInt.inBounds (e_ptr.addr + foff.bytes) .Unsigned (Target.ptrSize T) = true)
    (haligned_flds : ∀ f ∈ sized_fields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (e_ptr.addr + f.1.bytes) = true) :
    let ep : MrPlace := { ptr := e_ptr.widen none, aligned := true }; let ety := Ty.Enum variants discr_ty disc size align
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) field_ty ∗
      live_place_pts T env ep dq (.Variant d (.Tuple vals)) ety ∗ live_place_inbounds T ep size ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v_f field_ty -∗
        live_place_pts T env ep dq (.Variant d (.Tuple vals)) ety -∗ live_place_inbounds T ep size -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro ep ety
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.Load (.Field (.Downcast (.Local e) d) (Int.ofNat field))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, He, #Hinb, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst field_ty dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  apply (iwp_evalValue_load_noSafePtrs_live (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalPlace_downcast_wf (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨⟨Hdst, He⟩, #Hinb0⟩, Hk⟩, _⟩
  ihave Hpl_e := wpi_evalPlace_local_pure env TermPost tid callers fr up e ety e_ptr hfe he
  iapply IrisITree.wpi_wand $$ Hpl_e; iintro %res2 %hres2; subst hres2; dsimp only
  iexists variants, discr_ty, disc, size, align, var; isplitr; · ipureintro; exact ⟨rfl, hwf_e, hget⟩
  iintro %var_al ⟨%hwf_var, %hlay_var, %_, %_⟩
  icases live_place_pts_enum_downcast_read_no_tagger env ep dq d (.Tuple vals) variants discr_ty disc size align var hwf_e hget hempty $$ He with ⟨Hv_pts, Hclose_e⟩
  have hacc_off := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env ep dq (.Tuple vals) var.ty size var_al Size.ZERO foff hlay_var (by simp [Size.ZERO]; exact hle)
  have hplace_zero : (placeOffset ep Size.ZERO).ptr.thin_pointer = ep.ptr.thin_pointer := by simp [placeOffset, Size.ZERO, Size.bytes, ep, ThinPointer.widen]
  rw [hplace_zero] at hacc_off; icases hacc_off $$ [Hv_pts] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hv_pts Hinb0
  have hidx_m : SpecList.indexAtM sized_fields (Int.ofNat field) = .ret (foff, field_ty) := by simp [SpecList.indexAtM, hfield]; rfl
  have hlen_lt : (Int.ofNat field : Int) < SpecList.len sized_fields := by have ⟨hlt', _⟩ := List.getElem?_eq_some_iff.mp hfield; simp [SpecList.len]; exact hlt'
  have hsz_zero : env.computeSize (.Sized size var_al) ep.ptr.metadata = .ret size := by simp [GlobalEnv.computeSize, ep, ThinPointer.widen]; rfl
  have hvar_lay := Ty.layout_eq_ret_of_layout? T (Ty.Tuple sized_fields headLay none) (.Sized size var_al) (hvty ▸ hlay_var)
  have hfld_lay := Ty.layout_eq_ret_of_layout? T field_ty (.Sized fieldSz fieldAl) hlay_fld
  iexists sized_fields, headLay, none, foff, field_ty, (.Sized size var_al), size, (.Sized fieldSz fieldAl), dq_a
  isplitr; · ipureintro; refine ⟨hvty, Int.natCast_nonneg field, hlen_lt, hidx_m, hvty ▸ hvar_lay, hsz_zero, hle, hfld_lay, hinb_off, hinb_addr⟩
  isplitl [Halive]; · iexact Halive
  iintro Halive'; simp only [show (!(LayoutStrategy.Sized fieldSz fieldAl).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hv_pts' := Hclose_off $$ Hraw Halive'
  have hacc := live_place_pts_tuple_field_acc_read (GF := GF) env ep dq vals sized_fields headLay field foff field_ty (hvty ▸ hwf_var) haligned_flds hfield
  rw [← hvty] at hacc; icases hacc $$ Hv_pts' with ⟨%vi, %hvi, Hfld, Hclose_fld⟩
  have hveq : vi = v_f := by rw [hval_get] at hvi; cases hvi; rfl
  subst hveq
  have hfld_place_eq : ({ ep with ptr := (ThinPointer.widen { addr := ep.ptr.thin_pointer.addr + foff.bytes, provenance := ep.ptr.thin_pointer.provenance } none) } : MrPlace) = placeOffset ep foff := by simp [placeOffset, ep, ThinPointer.widen]
  rw [hfld_place_eq]; icases live_place_pts_extract_val_valid env (placeOffset ep foff) dq vi field_ty $$ Hfld with ⟨Hfld, #Hv⟩
  iexists dq, vi; isplitr; · ipureintro; exact ⟨hwf_fld, hno_fld⟩
  isplitl [Hfld]; · iexact Hfld
  iintro Hfld'; ihave Hv_pts'' := Hclose_fld $$ Hfld'; ihave He_back := Hclose_e $$ Hv_pts''
  isplitr; · ipureintro; exact ⟨trivial, hwide, hwf_fld⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iexact Hv
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, trivial⟩
  iapply Hk $$ Hdst' He_back Hinb0

/-- Evaluating `UnOp.GetMetadata` on a thin pointer (`metaKind = .None`) returns `(unitValue, unitTy)`. -/
theorem std_iwp_evalValue_getMetadata_none {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {Ms : CoPset} (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T)) (operand : ValueExpr)
    (Φ : (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) (P : IProp GF)
    (hop : P ⊢ WPi (embedLangStep tid (self.evalValueLang env operand).run) @> langH T SpawnOblig NoErrPost; Ms
      {{ fun ((v, ty), th1) => iprop(∃ ptr ptr_ty, ⌜v = .Ptr ptr ∧ ty = .Ptr ptr_ty ∧ ptr_ty.metaKind = .None ∧ ptr.metadata = none⌝ ∗ Φ ((unitValue, unitTy), th1)) }}) :
    P ⊢ WPi (embedLangStep tid (self.evalValueLang env (.UnOp .GetMetadata operand)).run) @> langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  iintro HP; unfold Thread.evalValueLang; iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  ihave H1 := hop $$ HP; iapply wpi_wand $$ H1; iintro %res1 ⟨%ptr, %ptr_ty, ⟨%hv, %hty, %hmk, %hmeta⟩, HΦ⟩
  rcases res1 with ⟨⟨v, ty⟩, th1⟩; subst hv hty
  have hev : env.evalUnOpLang .GetMetadata (.Ptr ptr, .Ptr ptr_ty) = pure (unitValue, unitTy) := by
    unfold GlobalEnv.evalUnOpLang; dsimp only
    have h1 : (liftM (ptr_ty.metaKind.encodeAsValue ptr.metadata) : LangStepM (BasicMem T) (Value (BasicProvenance Unit))) = pure unitValue := by
      change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hmk, hmeta]; rfl
    have h2 : ptr_ty.metaKind.ty (Memory.T (BasicMem T)) = unitTy := by rw [hmk]; rfl
    have hck_lift : (liftM (ResultPanicM.unwrapM (env.checkValue unitValue unitTy)) : LangStepM (BasicMem T) Unit) = pure () := by
      simp [ResultPanicM.unwrapM, ResultM.unwrapM, GlobalEnv.checkValue, GlobalEnv.checkTupleFields, ensureElseUb, unitValue, unitTy, assertM, SpecList.len]
    rw [h1, pure_bind, h2, hck_lift, pure_bind]
  dsimp only; rw [hev, pure_bind, embedLangStep_pure]; iapply wpi_pure; iexact HΦ

/-- Compute size of a sized type `elemTy` from a thin raw pointer local (`dst = ComputeSize elemTy (GetMetadata (Load p))`). -/
theorem std_live_wp_assign_computeSize_getMetadata_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst p : LocalName) (elemTy : Ty) (ptr_ty : PtrType) (sz : Size) (al : Align)
    (dst_ptr p_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (target_ptr : Pointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.ComputeSize elemTy) (.UnOp .GetMetadata (.Load (.Local p))))))
    (hfdst : fr.func.locals.get dst = some (.Int (IntType.usizeTy T))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfp : fr.func.locals.get p = some (.Ptr ptr_ty)) (hp : fr.locals.get p = some p_ptr)
    (hwf_dst : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (hwf_p : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hsafe : ptr_ty.safePointee = none) (hmk : ptr_ty.metaKind = .None) (hmeta : target_ptr.metadata = none)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hrep : (IntType.usizeTy T).canRepresent sz.bytes = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int sz.bytes) (.Int (IntType.usizeTy T)) -∗
        live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_p : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.ComputeSize elemTy) (.UnOp .GetMetadata (.Load (.Local p)))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hp, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int (IntType.usizeTy T)) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr p (.Ptr ptr_ty) p_ptr dq (.Ptr target_ptr) (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p hno_p $$ Hp
  apply (iwp_evalValue_unOp_computeSize_sized (threadWP env TermPost) NoErrPost tid)
  apply (std_iwp_evalValue_getMetadata_none (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hp'⟩; subst hres2; dsimp only
  iexists target_ptr, ptr_ty; isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, hmeta⟩
  iexists sz, al; isplitr; · ipureintro; exact ⟨rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; exact hrep
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hp'

/-- Compute alignment of a sized type `elemTy` from a thin raw pointer local (`dst = ComputeAlign elemTy (GetMetadata (Load p))`). -/
theorem std_live_wp_assign_computeAlign_getMetadata_local_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst p : LocalName) (elemTy : Ty) (ptr_ty : PtrType) (sz : Size) (al : Align)
    (dst_ptr p_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (target_ptr : Pointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.ComputeAlign elemTy) (.UnOp .GetMetadata (.Load (.Local p))))))
    (hfdst : fr.func.locals.get dst = some (.Int (IntType.usizeTy T))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfp : fr.func.locals.get p = some (.Ptr ptr_ty)) (hp : fr.locals.get p = some p_ptr)
    (hwf_dst : (Ty.Int (IntType.usizeTy T)).Wf T env.prog) (hwf_p : (Ty.Ptr ptr_ty).Wf T env.prog)
    (hsafe : ptr_ty.safePointee = none) (hmk : ptr_ty.metaKind = .None) (hmeta : target_ptr.metadata = none)
    (hlay : elemTy.layout? T = some (.Sized sz al)) (hrep : (IntType.usizeTy T).canRepresent al.bytes = true) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int (IntType.usizeTy T)) ∗
      live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Int al.bytes) (.Int (IntType.usizeTy T)) -∗
        live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_p : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk (.Local dst) (.UnOp (.ComputeAlign elemTy) (.UnOp .GetMetadata (.Load (.Local p)))) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hp, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst (.Int (IntType.usizeTy T)) dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr p (.Ptr ptr_ty) p_ptr dq (.Ptr target_ptr) (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p hno_p $$ Hp
  apply (iwp_evalValue_unOp_computeAlign_sized (threadWP env TermPost) NoErrPost tid)
  apply (std_iwp_evalValue_getMetadata_none (threadWP env TermPost) NoErrPost tid)
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hp'⟩; subst hres2; dsimp only
  iexists target_ptr, ptr_ty; isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, hmeta⟩
  iexists sz, al; isplitr; · ipureintro; exact ⟨rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay⟩
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · unfold val_valid; ipureintro; exact hrep
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hp'

/-- Evaluate `ComputeSize elemTy (GetMetadata (Load p)) <= stdIsizeMax` to `.Bool true` for sized types `sz.bytes <= stdIsizeMax`. -/
theorem std_iwp_evalValue_computeSize_getMetadata_le_isizeMax {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (p : LocalName) (elemTy : Ty) (ptr_ty : PtrType)
    (sz : Size) (al : Align) (p_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (target_ptr : Pointer (BasicProvenance Unit))
    (hfp : fr.func.locals.get p = some (.Ptr ptr_ty)) (hp : fr.locals.get p = some p_ptr)
    (hwf_p : (Ty.Ptr ptr_ty).Wf T env.prog) (hsafe : ptr_ty.safePointee = none) (hmk : ptr_ty.metaKind = .None)
    (hmeta : target_ptr.metadata = none) (hlay : elemTy.layout? T = some (.Sized sz al))
    (hsz_le : sz.bytes ≤ stdIsizeMax) (_hrep_max : (IntType.usizeTy T).canRepresent stdIsizeMax = true) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let cond : ValueExpr := .BinOp (.Rel .Le) (.UnOp (.ComputeSize elemTy) (.UnOp .GetMetadata (.Load (.Local p)))) (.Constant (.Int stdIsizeMax) (.Int (IntType.usizeTy T)))
    live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty) ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env cond)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ res,
        iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ live_place_pts T env { ptr := p_ptr.widen none, aligned := true } dq (.Ptr target_ptr) (.Ptr ptr_ty)) }} := by
  intro th cond; have hno_p : (Ty.Ptr ptr_ty).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, hsafe]
  iintro Hp; ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    th env fr p (.Ptr ptr_ty) p_ptr dq (.Ptr target_ptr) (Thread.curFrame_append_singleton callers fr .Enabled up) hfp hp hwf_p hno_p $$ Hp
  apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_unOp_computeSize_sized (threadWP env TermPost) NoErrPost tid)
  apply (std_iwp_evalValue_getMetadata_none (threadWP env TermPost) NoErrPost tid)
  iintro Hld; iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hp'⟩; subst hres1; dsimp only
  iexists target_ptr, ptr_ty; isplitr; · ipureintro; exact ⟨rfl, rfl, hmk, hmeta⟩
  iexists sz, al; isplitr; · ipureintro; exact ⟨rfl, Ty.layout_eq_ret_of_layout? T elemTy (.Sized sz al) hlay⟩
  ihave Hc := iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env stdIsizeMax (.Int (IntType.usizeTy T))
  iapply IrisITree.wpi_wand $$ [Hc]; · iapply Hc; itrivial
  iintro %res2 %hres2; subst hres2; dsimp only
  iexists (IntType.usizeTy T), sz.bytes, stdIsizeMax; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  have hle_b : (compare sz.bytes stdIsizeMax != .gt) = true := by
    cases hc : compare sz.bytes stdIsizeMax with | gt => have := Int.compare_eq_gt.mp hc; omega | lt | eq => rfl
  rw [show @GlobalEnv.evalRelOp (Memory.Provenance (BasicMem T)) .Le (compare sz.bytes stdIsizeMax) = (.Bool true, .Bool) by simp [GlobalEnv.evalRelOp, hle_b]]
  isplitr; · ipureintro; rfl
  iexact Hp'

private theorem panic_ret_bind {α β : Type} (x : α) (f : α → PanicM β) :
    (ITree.ret x).bind f = f x := rfl

private theorem panic_bind_ret {α β : Type} (x : α) (f : α → PanicM β) :
    (ITree.ret x >>= f) = f x := rfl

private theorem std_opt_bind_some {α β : Type}
    (x : OptionM PanicSig α) (a : α) (f : α → OptionM PanicSig β) (hx : OptionT.run x = .ret (some a)) :
    OptionT.run (x >>= f) = OptionT.run (f a) := by
  rw [OptionT.run_bind, hx]; rfl

private theorem std_opt_lift_ret {α : Type} (x : PanicM α) (a : α) (hx : x = .ret a) :
    OptionT.run (liftM x : OptionM PanicSig α) = .ret (some a) := by
  change x >>= (fun v => .ret (some v)) = _
  rw [hx]; rfl

private theorem std_replicate_uninit_write_eq {Prov : Type} (bs : SpecList (AbstractByte Prov))
    (hlen : bs.length = 8) :
    SpecList.writeSubsliceAtIndexM (List.replicate 8 (AbstractByte.Uninit : AbstractByte Prov)) 0 bs =
      .ret bs := by
  unfold SpecList.writeSubsliceAtIndexM
  simp [hlen, assertM]
  rfl

private theorem std_subslice_8_eq {Prov : Type} (bs : SpecList (AbstractByte Prov))
    (hlen : bs.length = 8) :
    SpecList.subsliceWithLengthM bs (⟨0⟩ : Offset).bytes (Size.fromBytesConst 8).bytes = .ret bs := by
  unfold SpecList.subsliceWithLengthM Size.bytes Size.fromBytesConst
  simp [hlen, assertM]
  exact congrArg ITree.ret (List.take_of_length_le (by omega))

theorem stdAlignEnumTy_encode_eq_u64 (T : Type) [Target T] {d : Int} (hd : IsValidStdAlign d) :
    (Ty.encode T stdAlignEnumTy (stdAlignEnumVal d) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = Ty.encode T u64Ty (.Int d) := by
  rcases hd with ⟨k, hk, rfl⟩
  have hget := stdAlignEnumEntries_get_pow2 k hk
  obtain ⟨bs_u8, _, henc_int, hlen_bs⟩ := encodeIntBytes_eq_ret T u64IntTy (Int.ofNat (2 ^ k)) (Prov := BasicProvenance Unit) (isValidStdAlign_pow2_pos ⟨k, hk, rfl⟩).2
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have hlen8 : bs.length = 8 := by simp [bs, hlen_bs, Size.bytesNat, Size.fromBytesConst]
  rw [show (Ty.encode T u64Ty (.Int (Int.ofNat (2 ^ k))) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = .ret bs by unfold u64Ty; rw [Ty.encode]; exact henc_int]
  have henc_unit : (Ty.encode T (.Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none) (.Tuple []) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) =
      .ret (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) := by unfold Ty.encode Ty.encodeTupleFields; simp [Size.bytesNat]; rfl
  unfold stdAlignEnumTy stdAlignEnumVal; rw [Ty.encode]; dsimp only; rw [hget]; dsimp only; rw [henc_unit]
  simp only [Bind.bind, Specr.ITree.bind]; dsimp only [encodeDiscriminant, SpecMap.entries]; rw [StateT.run_bind]; simp only [forIn]; rw [List.forIn'_cons]; dsimp only
  rw [StateT.run_bind, StateT.run_bind]
  have h1 : StateT.run ((liftM (encodeIntBytes T u64IntTy (Int.ofNat (2 ^ k))) : StateT (SpecList (AbstractByte (BasicProvenance Unit))) PanicM _))
      (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) = .ret (bs, List.replicate 8 AbstractByte.Uninit) := by
    change (encodeIntBytes T u64IntTy (Int.ofNat (2 ^ k))).bind (fun a => .ret (a, _)) = _; rw [henc_int]; rfl
  rw [h1, panic_bind_ret]; dsimp only; rw [show ({ raw := 0 } : Offset).bytes = (0 : Int) from rfl]
  have hw_step : (StateT.run (do (get : StateT _ PanicM _).bind fun cur => (liftM (SpecList.writeSubsliceAtIndexM cur 0 bs) : StateT _ PanicM _).bind fun next => set next; Pure.pure (ForInStep.yield PUnit.unit))
      (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit)))) = ITree.ret (ForInStep.yield PUnit.unit, bs) := by
    rw [StateT.run_bind]; change (StateT.run (get >>= fun cur => (liftM (SpecList.writeSubsliceAtIndexM cur 0 bs) : StateT _ PanicM _) >>= fun next => set next) _) >>= _ = _
    rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only; rw [StateT.run_bind]
    have hl : StateT.run (liftM (SpecList.writeSubsliceAtIndexM (List.replicate 8 (AbstractByte.Uninit : AbstractByte (BasicProvenance Unit))) 0 bs) :
        StateT (SpecList (AbstractByte (BasicProvenance Unit))) PanicM _) (List.replicate 8 AbstractByte.Uninit) = .ret (bs, List.replicate 8 AbstractByte.Uninit) := by
      change (SpecList.writeSubsliceAtIndexM _ 0 bs).bind (fun a => .ret (a, _)) = _; rw [std_replicate_uninit_write_eq bs hlen8]; rfl
    rw [hl, panic_bind_ret]; dsimp only; rw [StateT.run_set, pure_bind, StateT.run_pure]; rfl
  erw [hw_step]; rw [panic_bind_ret]; dsimp only; rw [List.forIn'_nil, StateT.run_pure, pure_bind, StateT.run_pure]; rfl

theorem stdAlignTy_encode_eq_u64 (T : Type) [Target T] {d : Int} (hd : IsValidStdAlign d) :
    (Ty.encode T stdAlignTy (stdAlignVal d) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = Ty.encode T u64Ty (.Int d) := by
  obtain ⟨bs_u8, _, henc_int, hlen_bs⟩ := encodeIntBytes_eq_ret T u64IntTy d (Prov := BasicProvenance Unit) (isValidStdAlign_pow2_pos hd).2
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have hlen8 : bs.length = 8 := by simp [bs, hlen_bs, Size.bytesNat, Size.fromBytesConst]
  have henc_enum : (Ty.encode T stdAlignEnumTy (stdAlignEnumVal d) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = .ret bs := by
    rw [stdAlignEnumTy_encode_eq_u64 T hd]; unfold u64Ty; rw [Ty.encode]; exact henc_int
  rw [show (Ty.encode T u64Ty (.Int d) : PanicM (SpecList (AbstractByte (BasicProvenance Unit)))) = .ret bs by unfold u64Ty; rw [Ty.encode]; exact henc_int]
  unfold stdAlignTy stdAlignVal; rw [Ty.encode]; dsimp only; unfold Ty.encodeTupleFields; rw [henc_enum]
  simp only [assertM, Option.isNone_none, ↓reduceIte, TupleHeadLayout.headSizeAndAlign, Size.alignTo, Size.bytesNat, Align.bytesNat,
    show (SpecList.len [stdAlignEnumVal d] == SpecList.len [((⟨0⟩ : Offset), stdAlignEnumTy)]) = true from rfl]
  rw [show (8 + 2 ^ 3 - 1) / 2 ^ 3 * 2 ^ 3 = 8 from rfl, show ({ raw := 0 } : Offset).bytes = (0 : Int) from rfl, panic_bind_ret, std_replicate_uninit_write_eq bs hlen8]
  change (ITree.bind (ITree.ret ()) fun _ => ITree.bind (ITree.ret ()) fun _ => ITree.bind (ITree.ret bs) fun bytes' => Ty.encodeTupleFields T [] [] bytes') = ITree.ret bs
  rw [panic_ret_bind, panic_ret_bind, panic_ret_bind]; unfold Ty.encodeTupleFields; rfl

theorem stdAlignEnumDiscrEntries_find_pow2 (k : Nat) (hk : k < 64) :
    stdAlignEnumDiscrEntries.find? (fun ((start, «end»), _) => start ≤ Int.ofNat (2 ^ k) && Int.ofNat (2 ^ k) < «end») =
      some ((Int.ofNat (2 ^ k), Int.ofNat (2 ^ k) + 1), Discriminator.Known (Int.ofNat (2 ^ k))) := by
  have hind : ∀ l : List Nat, l.Nodup → k ∈ l →
      (l.map fun m => ((Int.ofNat (2 ^ m), Int.ofNat (2 ^ m) + 1), Discriminator.Known (Int.ofNat (2 ^ m)))).find?
        (fun ((start, «end»), _) => start ≤ Int.ofNat (2 ^ k) && Int.ofNat (2 ^ k) < «end») =
        some ((Int.ofNat (2 ^ k), Int.ofNat (2 ^ k) + 1), Discriminator.Known (Int.ofNat (2 ^ k))) := by
    intro l hnd hm; induction l with | nil => cases hm | cons m rest ih =>
      simp only [List.map_cons, List.find?_cons]; have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with rfl | hrest
      · rw [show (decide (Int.ofNat (2 ^ k) ≤ Int.ofNat (2 ^ k)) && decide (Int.ofNat (2 ^ k) < Int.ofNat (2 ^ k) + 1)) = true by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨Int.le_refl _, Int.lt_succ _⟩]
      · have hpow_ne : Int.ofNat (2 ^ m) ≠ Int.ofNat (2 ^ k) := by
          intro heq; have heq_nat := Int.ofNat.inj heq
          rcases Nat.lt_trichotomy m k with hlt | rfl | hgt
          · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt) heq_nat
          · exact absurd heq_nat (by exact fun heq => hnd'.1 (by rw [← Nat.pow_right_inj (by decide : 1 < 2) |>.mp heq]; exact hrest))
          · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt) heq_nat
        have hfalse : (decide (Int.ofNat (2 ^ m) ≤ Int.ofNat (2 ^ k)) && decide (Int.ofNat (2 ^ k) < Int.ofNat (2 ^ m) + 1)) = false := by
          by_cases h1 : Int.ofNat (2 ^ m) ≤ Int.ofNat (2 ^ k)
          · by_cases h2 : Int.ofNat (2 ^ k) < Int.ofNat (2 ^ m) + 1
            · exact absurd (Int.le_antisymm (Int.lt_add_one_iff.mp h2) h1).symm hpow_ne
            · rw [decide_eq_false h2, Bool.and_false]
          · rw [decide_eq_false h1, Bool.false_and]
        rw [hfalse]; exact ih hnd'.2 hrest
  exact hind (List.range 64) List.nodup_range (List.mem_range.mpr hk)

theorem stdAlignEnumTy_decode_u64_bytes (T : Type) [Target T] (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    {d : Int} (hd : IsValidStdAlign d) (hlen : bs.length = 8)
    (hdec_int : OptionT.run (decodeIntBytes T u64IntTy bs) = .ret (some d)) :
    OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd stdAlignEnumTy bs) = .ret (some (stdAlignEnumVal d)) := by
  rcases hd with ⟨k, hk, rfl⟩
  have hget := stdAlignEnumEntries_get_pow2 k hk; have hfind := stdAlignEnumDiscrEntries_find_pow2 k hk; have hsub := std_subslice_8_eq bs hlen
  have hdisc : decodeDiscriminant T (fun offset sz => SpecList.subsliceWithLengthM bs offset.bytes sz.bytes)
      (.Branch ⟨0⟩ u64IntTy .Invalid ⟨stdAlignEnumDiscrEntries⟩) = .ret (some (Int.ofNat (2 ^ k))) := by
    rw [decodeDiscriminant]; dsimp only
    change (SpecList.subsliceWithLengthM bs (⟨0⟩ : Offset).bytes (Size.fromBytesConst 8).bytes >>= _) = _; rw [hsub, panic_bind_ret]
    have hrun : (liftM (OptionT.run (decodeIntBytes T u64IntTy bs)) : PanicM (Option Int)) = .ret (some (Int.ofNat (2 ^ k))) := by rw [hdec_int]; rfl
    rw [hrun, panic_bind_ret]; dsimp only; rw [show List.find? (fun x => decide (x.1.1 ≤ Int.ofNat (2 ^ k)) && decide (Int.ofNat (2 ^ k) < x.1.2))
        stdAlignEnumDiscrEntries = some ((Int.ofNat (2 ^ k), Int.ofNat (2 ^ k) + 1), Discriminator.Known (Int.ofNat (2 ^ k))) from hfind]
    dsimp only; rw [decodeDiscriminant]; rfl
  have hunit_dec : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd (.Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none) bs) = .ret (some (.Tuple [])) := by
    rw [Ty.decode_tuple_iff]; exact ⟨hlen, [], rfl, by unfold Ty.decodeTupleFields; rfl⟩
  unfold stdAlignEnumTy stdAlignEnumVal; rw [Ty.decode]
  simp only [show (SpecList.len bs != ({ raw := 8 } : Size).bytes) = false by simp [SpecList.len, Size.bytes, hlen], Bool.false_eq_true, ↓reduceIte]
  rw [std_opt_bind_some _ (some (Int.ofNat (2 ^ k))) _ (std_opt_lift_ret _ _ hdisc)]
  change OptionT.run ((OptionT.mk (ITree.ret (some (Int.ofNat (2 ^ k))) : PanicM (Option Int)) : OptionM PanicSig Int) >>= _) = _; rw [OptionT.run_bind]
  change (Option.elimM (ITree.ret (some (Int.ofNat (2 ^ k))) : PanicM _) (Pure.pure none : PanicM _) _) = _
  rw [show (Option.elimM (ITree.ret (some (Int.ofNat (2 ^ k))) : PanicM _) (Pure.pure none : PanicM _) = fun f => f (Int.ofNat (2 ^ k))) from by funext f; rfl]
  dsimp only; rw [hget]; dsimp only; rw [std_opt_bind_some _ (.Tuple []) _ hunit_dec]; rfl

theorem stdAlignTy_decode_u64_bytes (T : Type) [Target T] (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    {d : Int} (hd : IsValidStdAlign d) (hlen : bs.length = 8)
    (hdec_int : OptionT.run (decodeIntBytes T u64IntTy bs) = .ret (some d)) :
    OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd stdAlignTy bs) = .ret (some (stdAlignVal d)) := by
  have henum := stdAlignEnumTy_decode_u64_bytes T bs hd hlen hdec_int; have hsub := std_subslice_8_eq bs hlen
  unfold stdAlignTy stdAlignVal; rw [Ty.decode_tuple_iff]; refine ⟨hlen, [stdAlignEnumVal d], rfl, ?_⟩
  unfold Ty.decodeTupleFields
  rw [std_opt_bind_some _ (.Sized ⟨8⟩ ⟨3⟩) _ (std_opt_lift_ret _ _ (rfl : stdAlignEnumTy.layout T = .ret (.Sized ⟨8⟩ ⟨3⟩)))]
  rw [std_opt_bind_some _ ⟨8⟩ _ (std_opt_lift_ret _ _ (by rfl))]
  rw [std_opt_bind_some _ bs _ (std_opt_lift_ret _ _ (by simpa [Size.fromBytesConst] using hsub))]
  rw [std_opt_bind_some _ (stdAlignEnumVal d) _ henum, std_opt_bind_some _ [] _ (by unfold Ty.decodeTupleFields; rfl)]; rfl

/-- Construct `stdAlignTy` from `u64` via `Tuple [Transmute stdAlignEnumTy (Load src)] stdAlignTy` (used by `alignment::new_unchecked`). -/
theorem std_live_wp_assign_tuple_transmute_u64_to_alignEnum_uninit
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (d : Int) (hd : IsValidStdAlign d)
    (_hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt =
      .ret (.Assign (.Local dst) (.Tuple [.UnOp (.Cast (.Transmute stdAlignEnumTy)) (.Load (.Local src))] stdAlignTy)))
    (hfdst : fr.func.locals.get dst = some stdAlignTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some u64Ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : stdAlignTy.Wf T env.prog) (hwf_src : u64Ty.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdAlignTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int d) u64Ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (stdAlignVal d) stdAlignTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int d) u64Ty -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_src : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hno_enum : stdAlignEnumTy.hasNoSafePtrs = true := stdAlignEnumTy_hasNoSafePtrs
  have hrep : u64IntTy.canRepresent d = true := (isValidStdAlign_pow2_pos hd).2
  refine live_wp_assign_place_uninit env TermPost tid exits callers fr up blk
    (.Local dst) (.Tuple [.UnOp (.Cast (.Transmute stdAlignEnumTy)) (.Load (.Local src))] stdAlignTy) _ hblk hne hstmt ?_
  iintro ⟨Hdst, Hsrc, Hk⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up dst stdAlignTy dst_ptr hfdst hdst
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr src u64Ty
    src_ptr dq (.Int d) (Thread.curFrame_append_singleton callers fr .Enabled up) hfsrc hsrc hwf_src hno_src $$ Hsrc
  apply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValueList_cons (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid)
    _ _ stdAlignEnumTy (.Load (.Local src)) hno_enum
  iintro ⟨⟨⟨Hdst, Hk⟩, _⟩, Hld⟩
  iapply IrisITree.wpi_wand $$ Hld; iintro %res2 ⟨%hres2, Hsrc'⟩; subst hres2; dsimp only
  obtain ⟨bs_u8, _, henc_int, hlen_bs⟩ :=
    encodeIntBytes_eq_ret T u64IntTy d (Prov := BasicProvenance Unit) hrep
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) :=
    bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have hlen8 : bs.length = 8 := by simp [bs, hlen_bs, Size.bytesNat, Size.fromBytesConst]
  have h_al8 : Align.fromBytes u64IntTy.size.bytes = some ⟨3⟩ := rfl
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hlay_old : u64Ty.layout T = .ret (.Sized ⟨8⟩ u64Al) := by
    unfold u64Ty Ty.layout IntType.align; simp only [h_al8, Option.unwrapM, pure_bind]; rfl
  have hlay_new : stdAlignEnumTy.layout T = .ret (.Sized ⟨8⟩ ⟨3⟩) := rfl
  have henc_old : Ty.encode T u64Ty (.Int d) = .ret bs := by unfold u64Ty; rw [Ty.encode]; exact henc_int
  have hdec_int : OptionT.run (decodeIntBytes T u64IntTy bs) = .ret (some d) :=
    decodeIntBytes_encodeIntBytes_ret T u64IntTy d bs ((runPanic_eq_ok_iff _ _).mpr henc_int)
  have hdec_enum : OptionT.run (@Ty.decode T _ (BasicProvenance Unit) instBEqProd stdAlignEnumTy bs) =
      .ret (some (stdAlignEnumVal d)) :=
    stdAlignEnumTy_decode_u64_bytes T bs hd hlen8 hdec_int
  have hval_enum : (emp : IProp GF) ⊢ val_valid T env (stdAlignEnumVal d) stdAlignEnumTy := by
    rcases hd with ⟨k, hk, rfl⟩
    have hget := stdAlignEnumEntries_get_pow2 k hk
    iintro _; unfold val_valid stdAlignEnumVal stdAlignEnumTy; dsimp only; rw [hget]
    unfold val_valid tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩
  iexists u64Al, ⟨3⟩, ⟨8⟩, bs, (stdAlignEnumVal d)
  isplitr
  · ipureintro; exact ⟨hlay_old, hlay_new, henc_old, std_ty_decode_basicProv_to_mem stdAlignEnumTy bs _ hdec_enum⟩
  isplitr; · iapply hval_enum; itrivial
  iintro _
  ihave Hnil := iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env
  iapply IrisITree.wpi_wand $$ [Hnil]; · iapply Hnil; itrivial
  iintro %res3 %hres3; rcases hres3 with rfl; dsimp only
  have hval_eq : (Value.Tuple [stdAlignEnumVal d] : MrValue) = stdAlignVal d := rfl
  rw [hval_eq]
  isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_dst⟩
  isplitl [Hdst]; · iexact Hdst
  isplitr; · iapply (stdAlignTy_val_valid (GF := GF) env hd); itrivial
  iintro Hdst'; iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iapply Hk $$ Hdst' Hsrc'

/-- Transmute `u64` (`usize`) alignment power of 2 directly to `stdAlignTy` (`dst = Transmute stdAlignTy (Load src)`). -/
theorem std_live_wp_assign_transmute_u64_to_align_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (dst_ptr src_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (d : Int) (hd : IsValidStdAlign d)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute stdAlignTy)) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some stdAlignTy) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some u64Ty) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : stdAlignTy.Wf T env.prog) (hwf_src : u64Ty.Wf T env.prog) :
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) stdAlignTy ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int d) u64Ty ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (stdAlignVal d) stdAlignTy -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq (.Int d) u64Ty -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨bs_u8, _, henc_int, hlen_bs⟩ := encodeIntBytes_eq_ret T u64IntTy d (Prov := BasicProvenance Unit) (isValidStdAlign_pow2_pos hd).2
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  have hlen8 : bs.length = 8 := by simp [bs, hlen_bs, Size.bytesNat, Size.fromBytesConst]
  have hdec_int : OptionT.run (decodeIntBytes T u64IntTy bs) = .ret (some d) := decodeIntBytes_encodeIntBytes_ret T u64IntTy d bs ((runPanic_eq_ok_iff _ _).mpr henc_int)
  refine std_live_wp_assign_transmute_local_core hwide env TermPost tid exits callers fr up blk
    dst src u64Ty stdAlignTy dst_ptr src_ptr dq (.Int d) (stdAlignVal d) (min ⟨3⟩ (Target.intMaxAlign T)) ⟨3⟩ ⟨8⟩ bs
    hblk hne hstmt hfdst hdst hfsrc hsrc hwf_dst hwf_src (by simp [u64Ty, Ty.hasNoSafePtrs]) stdAlignTy_hasNoSafePtrs
    (by unfold u64Ty Ty.layout IntType.align; simp only [show Align.fromBytes u64IntTy.size.bytes = some ⟨3⟩ from rfl, Option.unwrapM, pure_bind]; rfl)
    rfl (by unfold u64Ty; rw [Ty.encode]; exact henc_int) (stdAlignTy_decode_u64_bytes T bs hd hlen8 hdec_int) (stdAlignTy_val_valid (GF := GF) env hd)

/-- Evaluate `UnOp.Cast (.Transmute u64Ty) (.Load (.Local alLoc))` where `alLoc : stdAlignTy` holds `stdAlignVal d`. -/
theorem std_iwp_evalValue_transmute_align_to_u64 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (alLoc : LocalName) (al_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (d : Int) (hd : IsValidStdAlign d)
    (hfal : fr.func.locals.get alLoc = some stdAlignTy) (hal : fr.locals.get alLoc = some al_ptr) (hwf_al : stdAlignTy.Wf T env.prog) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    live_place_pts T env { ptr := al_ptr.widen none, aligned := true } dq (stdAlignVal d) stdAlignTy ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc))))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Int d, u64Ty), th)⌝ ∗ live_place_pts T env { ptr := al_ptr.widen none, aligned := true } dq (stdAlignVal d) stdAlignTy) }} := by
  intro th; have hrep : u64IntTy.canRepresent d = true := (isValidStdAlign_pow2_pos hd).2; iintro Hal
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid th env fr alLoc stdAlignTy al_ptr dq (stdAlignVal d)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfal hal hwf_al stdAlignTy_hasNoSafePtrs $$ Hal
  apply (iwp_evalValue_unOp_cast_transmute_noSafePtrs (threadWP env TermPost) NoErrPost tid) _ _ u64Ty (.Load (.Local alLoc)) (by simp [u64Ty, Ty.hasNoSafePtrs])
  iintro Hld; iapply IrisITree.wpi_wand $$ Hld; iintro %res1 ⟨%hres1, Hal'⟩; subst hres1; dsimp only
  obtain ⟨bs_u8, _, henc_int, _⟩ := encodeIntBytes_eq_ret T u64IntTy d (Prov := BasicProvenance Unit) hrep
  let bs : SpecList (AbstractByte (BasicProvenance Unit)) := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte (BasicProvenance Unit)))
  let u64Al : Align := min ⟨3⟩ (Target.intMaxAlign T)
  have hdec_int := decodeIntBytes_encodeIntBytes_ret T u64IntTy d bs ((runPanic_eq_ok_iff _ _).mpr henc_int)
  iexists ⟨3⟩, u64Al, ⟨8⟩, bs, (.Int d)
  isplitr; · ipureintro; exact ⟨rfl, by unfold u64Ty Ty.layout IntType.align; simp only [show Align.fromBytes u64IntTy.size.bytes = some ⟨3⟩ from rfl, Option.unwrapM, pure_bind]; rfl,
    by rw [stdAlignTy_encode_eq_u64 T hd]; unfold u64Ty; rw [Ty.encode]; exact henc_int,
    std_ty_decode_basicProv_to_mem u64Ty bs _ (by unfold u64Ty Ty.decode; simp only [OptionT.run_bind, hdec_int, Pure.pure, Option.elimM]; rfl)⟩
  isplitr; · unfold val_valid; ipureintro; exact hrep
  iintro _; isplitr; · ipureintro; rfl
  iexact Hal'

/-- Exact `&&`-combinator encoding used by `__rust_alloc` / `__rust_dealloc` `.Assume` expressions. -/
def stdAllocAssumeBitAnd (e1 e2 : ValueExpr) : ValueExpr :=
  .UnOp (.Cast (.Transmute .Bool))
    (.BinOp (.Int .BitAnd)
      (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, ⟨1⟩⟩))) e1)
      (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, ⟨1⟩⟩))) e2))

/-- Exact `Assume` condition emitted by Charon `0.1.340` inside `__rust_alloc` and `__rust_dealloc`. -/
def stdAllocAssumeExpr (szLoc alLoc : LocalName) : ValueExpr :=
  let alU64 : ValueExpr := .UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc))
  let c1 : ValueExpr := .BinOp (.Rel .Gt) (.Load (.Local szLoc)) (.Constant (.Int 0) u64Ty)
  let c2 : ValueExpr := .BinOp (.Rel .Ne) alU64 (.Constant (.Int 0) u64Ty)
  let c3 : ValueExpr := .BinOp (.Rel .Eq)
    (.BinOp (.Int .BitAnd) alU64 (.BinOp (.Int .Sub) alU64 (.Constant (.Int 1) u64Ty)))
    (.Constant (.Int 0) u64Ty)
  let c4 : ValueExpr := .BinOp (.Rel .Le) alU64 (.Constant (.Int stdIsizeMax) u64Ty)
  let c5 : ValueExpr := .BinOp (.Rel .Le) (.Load (.Local szLoc))
    (.BinOp (.Int .Sub) (.Constant (.Int stdIsizeMax) u64Ty)
      (.BinOp (.Int .Sub) alU64 (.Constant (.Int 1) u64Ty)))
  stdAllocAssumeBitAnd (stdAllocAssumeBitAnd (stdAllocAssumeBitAnd (stdAllocAssumeBitAnd c1 c2) c3) c4) c5

private theorem std_iwp_evalValue_allocAssumeBitAnd {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (th : Thread (BasicMem T)) (e1 e2 : ValueExpr) (P Q1 Q2 : IProp GF)
    (he1 : P ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env e1)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Q1) }})
    (he2 : Q1 ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env e2)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Q2) }}) :
    P ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (stdAllocAssumeBitAnd e1 e2))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Q2) }} := by
  iintro HP; ihave H1 := he1 $$ HP; unfold stdAllocAssumeBitAnd
  apply (iwp_evalValue_unOp_cast_transmute_u8_to_bool (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid)
  apply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid)
  iintro H1; iapply IrisITree.wpi_wand $$ H1; iintro %res1 ⟨%hres1, HQ1⟩; subst hres1; dsimp only
  iexists true; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  apply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 (threadWP env TermPost) NoErrPost tid)
  iintro HQ1; ihave H2 := he2 $$ HQ1; iapply IrisITree.wpi_wand $$ H2; iintro %res2 ⟨%hres2, HQ2⟩; subst hres2; dsimp only
  iexists true; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexists 1, 1, 1, ⟨.Unsigned, Size.fromBytesConst 1⟩
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, by simp [GlobalEnv.evalIntBinOp, SpecInt.bitAnd]; rfl⟩
  iexists true; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  isplitr; · ipureintro; rfl
  iexact HQ2

private theorem std_nat_and_pow2_sub_one_mod (k w : Nat) : Nat.land (2 ^ k % 2 ^ w) ((2 ^ k - 1) % 2 ^ w) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ k % 2 ^ w) &&& ((2 ^ k - 1) % 2 ^ w)).testBit i = Nat.testBit 0 i
  rw [Nat.testBit_and, Nat.zero_testBit]; simp only [Nat.testBit_mod_two_pow]
  by_cases hw : i < w
  · simp only [hw, decide_true, Bool.true_and]
    by_cases hi : i = k
    · subst hi; rw [Nat.testBit_lt_two_pow (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos), Bool.and_false]
    · rw [Nat.testBit_two_pow, decide_eq_false (fun h => hi h.symm), Bool.false_and]
  · simp [hw]

private theorem std_bitAnd_pow2_sub_one (k : Nat) : SpecInt.bitAnd (Int.ofNat (2 ^ k)) (Int.ofNat (2 ^ k) - 1) = 0 := by
  rw [show Int.ofNat (2 ^ k) - 1 = Int.ofNat (2 ^ k - 1) from (Int.ofNat_sub Nat.one_le_two_pow).symm, SpecInt.bitAnd]; simp
  change Int.ofNat (Nat.land (2 ^ k % 2 ^ _) ((2 ^ k - 1) % 2 ^ _)) = 0; rw [std_nat_and_pow2_sub_one_mod]; rfl

private theorem std_iwp_evalValue_transmute_align_const_rel {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (alLoc : LocalName) (al_ptr : ThinPointer (BasicProvenance Unit))
    (dq : DFrac) (op : RelOp) (d c : Int) (hd : IsValidStdAlign d)
    (hfal : fr.func.locals.get alLoc = some stdAlignTy) (hal : fr.locals.get alLoc = some al_ptr) (hwf_al : stdAlignTy.Wf T env.prog)
    (heval : (GlobalEnv.evalRelOp op (compare d c) : MrValue × Ty) = (.Bool true, .Bool)) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let Pal : IProp GF := live_place_pts T env { ptr := al_ptr.widen none, aligned := true } dq (stdAlignVal d) stdAlignTy
    Pal ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env
        (.BinOp (.Rel op) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc))) (.Constant (.Int c) u64Ty)))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Pal) }} := by
  intro th Pal; apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid); iintro Hal
  ihave Htr := std_iwp_evalValue_transmute_align_to_u64 env TermPost tid callers fr up alLoc al_ptr dq d hd hfal hal hwf_al $$ Hal
  iapply IrisITree.wpi_wand $$ Htr; iintro %r1 ⟨%hr1, Hal'⟩; subst hr1; dsimp only
  iapply IrisITree.wpi_wand; · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env c u64Ty); itrivial
  iintro %r2 %hr2; subst hr2; dsimp only
  iexists u64IntTy, d, c; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
  isplitr; · (ipureintro; simp [heval])
  iexact Hal'

/-- Evaluate `stdAllocAssumeExpr szLoc alLoc` to `(.Bool true, .Bool)` when `(sz, d)` is a valid non-zero allocation layout. -/
theorem std_iwp_evalValue_allocAssumeExpr
    {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (szLoc alLoc : LocalName) (sz_ptr al_ptr : ThinPointer (BasicProvenance Unit))
    (dq1 dq2 : DFrac) (sz d : Int)
    (hfsz : fr.func.locals.get szLoc = some u64Ty) (hsz_l : fr.locals.get szLoc = some sz_ptr)
    (hfal : fr.func.locals.get alLoc = some stdAlignTy) (hal_l : fr.locals.get alLoc = some al_ptr)
    (hwf_u64 : u64Ty.Wf T env.prog) (hwf_al : stdAlignTy.Wf T env.prog)
    (hsz_pos : 0 < sz) (hd : IsValidStdAlign d)
    (hd_max : d ≤ stdIsizeMax) (hsz_max : sz ≤ stdIsizeMax - (d - 1)) :
    let th : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    let Psz : IProp GF := live_place_pts T env { ptr := sz_ptr.widen none, aligned := true } dq1 (.Int sz) u64Ty
    let Pal : IProp GF := live_place_pts T env { ptr := al_ptr.widen none, aligned := true } dq2 (stdAlignVal d) stdAlignTy
    iprop(Psz ∗ Pal) ⊢
      WPi embedLangStep tid (ExceptT.run (th.evalValueLang env (stdAllocAssumeExpr szLoc alLoc))) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Psz ∗ Pal) }} := by
  intro th Psz Pal
  have hno_u64 : u64Ty.hasNoSafePtrs = true := by simp [u64Ty, Ty.hasNoSafePtrs]
  have hd_pos : 0 < d := (isValidStdAlign_pow2_pos hd).1
  have hrep_d : u64IntTy.canRepresent d = true := (isValidStdAlign_pow2_pos hd).2
  have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  have hrep_d1 : u64IntTy.canRepresent (d - 1) = true := by rw [u64_canRepresent_iff] at *; omega
  have hrep_sub_max : u64IntTy.canRepresent (stdIsizeMax - (d - 1)) = true := by
    rw [u64_canRepresent_iff] at *; unfold stdIsizeMax at *; rw [h264]; omega
  have hbib_d1 : u64IntTy.bringInBounds (d - 1) = d - 1 := by
    rw [u64_canRepresent_iff] at hrep_d1
    change (d - 1) % Int.ofNat (2 ^ (8 * 8)) = d - 1
    exact Int.emod_eq_of_lt hrep_d1.1 hrep_d1.2
  have hbib_sub : u64IntTy.bringInBounds (stdIsizeMax - (d - 1)) = stdIsizeMax - (d - 1) := by
    rw [u64_canRepresent_iff] at hrep_sub_max
    change (stdIsizeMax - (d - 1)) % Int.ofNat (2 ^ (8 * 8)) = stdIsizeMax - (d - 1)
    exact Int.emod_eq_of_lt hrep_sub_max.1 hrep_sub_max.2
  have hc1 : Psz ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env
      (.BinOp (.Rel .Gt) (.Load (.Local szLoc)) (.Constant (.Int 0) u64Ty)))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Psz) }} := by
    apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
    iintro Hsz
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      th env fr szLoc u64Ty sz_ptr dq1 (.Int sz)
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsz hsz_l hwf_u64 hno_u64 $$ Hsz
    iapply IrisITree.wpi_wand $$ Hld; iintro %r1 ⟨%hr1, Hsz'⟩; subst hr1; dsimp only
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env 0 u64Ty); itrivial
    iintro %r2 %hr2; subst hr2; dsimp only
    iexists u64IntTy, sz, 0; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    simp [GlobalEnv.evalRelOp, Int.compare_eq_gt.mpr hsz_pos]; isplitr; · (ipureintro; trivial)
    iexact Hsz'
  have hc2 := std_iwp_evalValue_transmute_align_const_rel env TermPost tid callers fr up alLoc al_ptr dq2
    .Ne d 0 hd hfal hal_l hwf_al (by simp [GlobalEnv.evalRelOp, Int.compare_eq_gt.mpr hd_pos])
  have hc4 := std_iwp_evalValue_transmute_align_const_rel env TermPost tid callers fr up alLoc al_ptr dq2
    .Le d stdIsizeMax hd hfal hal_l hwf_al (by
      have hle_b : (compare d stdIsizeMax != .gt) = true := by
        cases hc : compare d stdIsizeMax with
        | gt => have : d > stdIsizeMax := Int.compare_eq_gt.mp hc; omega
        | lt | eq => rfl
      simp [GlobalEnv.evalRelOp, hle_b])
  have hc3 : Pal ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env
      (.BinOp (.Rel .Eq)
        (.BinOp (.Int .BitAnd) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc)))
          (.BinOp (.Int .Sub) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc))) (.Constant (.Int 1) u64Ty)))
        (.Constant (.Int 0) u64Ty)))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Pal) }} := by
    apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
    apply (iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid)
    iintro Hal
    ihave Htr1 := std_iwp_evalValue_transmute_align_to_u64 env TermPost tid callers fr up alLoc al_ptr dq2 d hd hfal hal_l hwf_al $$ Hal
    iapply IrisITree.wpi_wand $$ Htr1; iintro %r1 ⟨%hr1, Hal1⟩; subst hr1; dsimp only
    apply (iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid)
    iintro Hal1
    ihave Htr2 := std_iwp_evalValue_transmute_align_to_u64 env TermPost tid callers fr up alLoc al_ptr dq2 d hd hfal hal_l hwf_al $$ Hal1
    iapply IrisITree.wpi_wand $$ Htr2; iintro %r2 ⟨%hr2, Hal2⟩; subst hr2; dsimp only
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env 1 u64Ty); itrivial
    iintro %r3 %hr3; subst hr3; dsimp only
    iexists d, 1, (d - 1), u64IntTy
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hbib_d1]
    have hland0 : SpecInt.bitAnd d (d - 1) = 0 := by rcases hd with ⟨k, _, rfl⟩; exact std_bitAnd_pow2_sub_one k
    iexists d, (d - 1), 0, u64IntTy
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, by simp [GlobalEnv.evalIntBinOp, hland0]; rfl⟩
    rw [show u64IntTy.bringInBounds 0 = 0 from by decide]
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env 0 u64Ty); itrivial
    iintro %r4 %hr4; subst hr4; dsimp only
    iexists u64IntTy, 0, 0; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    simp [GlobalEnv.evalRelOp]; isplitr; · (ipureintro; trivial)
    iexact Hal2
  have hc5 : iprop(Psz ∗ Pal) ⊢ WPi embedLangStep tid (ExceptT.run (th.evalValueLang env
      (.BinOp (.Rel .Le) (.Load (.Local szLoc))
        (.BinOp (.Int .Sub) (.Constant (.Int stdIsizeMax) u64Ty)
          (.BinOp (.Int .Sub) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local alLoc))) (.Constant (.Int 1) u64Ty)))))) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤{{ res, iprop(⌜res = ((.Bool true, .Bool), th)⌝ ∗ Psz ∗ Pal) }} := by
    apply (iwp_evalValue_binOp_rel_int (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hsz, Hal⟩
    ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
      th env fr szLoc u64Ty sz_ptr dq1 (.Int sz)
      (Thread.curFrame_append_singleton callers fr .Enabled up) hfsz hsz_l hwf_u64 hno_u64 $$ Hsz
    iapply IrisITree.wpi_wand $$ Hld; iintro %r1 ⟨%hr1, Hsz'⟩; subst hr1; dsimp only
    apply (iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hal, Hsz'⟩
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env stdIsizeMax u64Ty); itrivial
    iintro %r2 %hr2; subst hr2; dsimp only
    apply (iwp_evalValue_binOp_int (threadWP env TermPost) NoErrPost tid)
    iintro ⟨Hal, Hsz'⟩
    ihave Htr := std_iwp_evalValue_transmute_align_to_u64 env TermPost tid callers fr up alLoc al_ptr dq2 d hd hfal hal_l hwf_al $$ Hal
    iapply IrisITree.wpi_wand $$ Htr; iintro %r3 ⟨%hr3, Hal'⟩; subst hr3; dsimp only
    iapply IrisITree.wpi_wand
    · iapply (iwp_evalValue_constant_int (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env 1 u64Ty); itrivial
    iintro %r4 %hr4; subst hr4; dsimp only
    iexists d, 1, (d - 1), u64IntTy; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hbib_d1]
    iexists stdIsizeMax, (d - 1), (stdIsizeMax - (d - 1)), u64IntTy; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    rw [hbib_sub]
    iexists u64IntTy, sz, (stdIsizeMax - (d - 1)); isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    have hle_b : (compare sz (stdIsizeMax - (d - 1)) != .gt) = true := by
      cases hc : compare sz (stdIsizeMax - (d - 1)) with
      | gt => have : sz > stdIsizeMax - (d - 1) := Int.compare_eq_gt.mp hc; omega
      | lt | eq => rfl
    simp [GlobalEnv.evalRelOp, hle_b]; isplitr; · (ipureintro; trivial)
    iframe Hsz' Hal'
  unfold stdAllocAssumeExpr
  refine std_iwp_evalValue_allocAssumeBitAnd env TermPost tid th _ _ iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) ?_ hc5
  refine std_iwp_evalValue_allocAssumeBitAnd env TermPost tid th _ _ iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) ?_ ?_
  · refine std_iwp_evalValue_allocAssumeBitAnd env TermPost tid th _ _ iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) ?_ ?_
    · refine std_iwp_evalValue_allocAssumeBitAnd env TermPost tid th _ _ iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) iprop(Psz ∗ Pal) ?_ ?_
      · iintro ⟨Hsz, Hal⟩; ihave H1 := hc1 $$ Hsz
        iapply IrisITree.wpi_wand $$ H1; iintro %r ⟨%hr, Hsz'⟩
        isplitr; · (ipureintro; exact hr)
        iframe Hsz' Hal
      · iintro ⟨Hsz, Hal⟩; ihave H2 := hc2 $$ Hal
        iapply IrisITree.wpi_wand $$ H2; iintro %r ⟨%hr, Hal'⟩
        isplitr; · (ipureintro; exact hr)
        iframe Hsz Hal'
    · iintro ⟨Hsz, Hal⟩; ihave H3 := hc3 $$ Hal
      iapply IrisITree.wpi_wand $$ H3; iintro %r ⟨%hr, Hal'⟩
      isplitr; · (ipureintro; exact hr)
      iframe Hsz Hal'
  · iintro ⟨Hsz, Hal⟩; ihave H4 := hc4 $$ Hal
    iapply IrisITree.wpi_wand $$ H4; iintro %r ⟨%hr, Hal'⟩
    isplitr; · (ipureintro; exact hr)
    iframe Hsz Hal'

/-- Extract unsigned `SpecInt.inBounds` for the thin address from `val_valid` of any pointer type. -/
theorem std_val_valid_ptr_inBounds {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Pointer (BasicProvenance Unit)) (ptr_ty : PtrType) :
    val_valid T env (.Ptr p) (.Ptr ptr_ty) ⊢@{IProp GF} ⌜SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝ := by
  unfold val_valid ptr_valid; iintro ⟨%h, _⟩; ipureintro; exact h

/-- Step `Statement.PlaceMention (.Local loc)` cleanly without touching points-to facts. -/
theorem std_live_wp_placeMention_local {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (loc : LocalName) (ty : Ty) (ptr : ThinPointer (BasicProvenance Unit))
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.PlaceMention (.Local loc)))
    (hfty : fr.func.locals.get loc = some ty) (hloc : fr.locals.get loc = some ptr) :
    ▷ cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  refine cfg_region_wp_stmt env TermPost tid exits callers fr up blk (.PlaceMention (.Local loc)) hblk hne hstmt _ ?_
  refine iwp_evalStatement_placeMention (threadWP env TermPost) NoErrPost tid _ env (.Local loc) _
    (cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up }) ?_
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up loc ty ptr hfty hloc
  iintro Hcont; iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  iexists callers, fr; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexact Hcont

/-- Evaluate an `.InPlace (.Field (.Local loc) 0)` call argument on a single-field tuple local,
    consuming its initialized tuple points-to and returning `live_place_pts_uninit` of the whole tuple. -/
theorem evalArgsWP_inPlace_field0_tuple1_noSafePtrs {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (loc : LocalName) (rest : SpecList ArgumentExpr) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (field_ty : Ty) (headLay : TupleHeadLayout) (loc_ptr : ThinPointer (BasicProvenance Unit)) (id : AllocId)
    (tupSz fldSz : Size) (tupAl fldAl : Align) (v : MrValue)
    (hfty : fr.func.locals.get loc = some (.Tuple [(⟨0⟩, field_ty)] headLay none)) (hget : fr.locals.get loc = some loc_ptr)
    (hprov : loc_ptr.provenance = some (id, ())) (hwf_tup : (Ty.Tuple [(⟨0⟩, field_ty)] headLay none).Wf T env.prog)
    (hwf_fld : field_ty.Wf T env.prog) (hno : field_ty.hasNoSafePtrs = true)
    (hlay_tup : (Ty.Tuple [(⟨0⟩, field_ty)] headLay none).layout? T = some (.Sized tupSz tupAl))
    (hlay_fld : field_ty.layout? T = some (.Sized fldSz fldAl)) (hal_fld : fldAl.isAligned loc_ptr.addr = true)
    (hs_off : SpecInt.inBounds (0 : Int) .Signed (Target.ptrSize T) = true)
    (haddr_u : SpecInt.inBounds loc_ptr.addr .Unsigned (Target.ptrSize T) = true)
    (Φ : SpecList (MrValue × Ty) × Thread (BasicMem T) → IProp GF) :
    let tupTy : Ty := .Tuple [(⟨0⟩, field_ty)] headLay none
    let p : MrPlace := { ptr := loc_ptr.widen none, aligned := true }
    stackSlotTok T id .Stack loc_ptr.addr tupSz tupAl ∗ live_place_pts T env p (.own 1) (.Tuple [v]) tupTy ∗
      (stackSlotTok T id .Stack loc_ptr.addr tupSz tupAl -∗ live_place_pts_uninit T env p (.own 1) tupTy -∗
        val_valid T env v field_ty -∗ evalArgsWP (threadWP env TermPost) tid env rest { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } (fun (vs, th') => Φ ((v, field_ty) :: vs, th'))) ⊢
      evalArgsWP (threadWP env TermPost) tid env (.InPlace (.Field (.Local loc) 0) :: rest) { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } Φ := by
  intro tupTy p
  have haligned : ∀ f ∈ ([(⟨0⟩, field_ty)] : List (Offset × Ty)), ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) → fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
    rintro ⟨o, ft⟩ hmem fsz fal hfl; simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨rfl, rfl⟩
    rw [hlay_fld] at hfl; obtain ⟨rfl, rfl⟩ := LayoutStrategy.Sized.inj (Option.some.inj hfl); simpa [p, ThinPointer.widen, Size.bytes] using hal_fld
  have htok_inb : stackSlotTok T id .Stack loc_ptr.addr tupSz tupAl ⊢@{IProp GF} stackSlotTok T id .Stack loc_ptr.addr tupSz tupAl ∗ live_place_inbounds T p tupSz := by
    unfold stackSlotTok; iintro ⟨#Hi, Hal⟩; isplitl [Hal]; · iframe Hi Hal
    have hp_eq : p = ⟨⟨⟨loc_ptr.addr, some (id, ())⟩, .none⟩, true⟩ := by rcases loc_ptr with ⟨addr, prov⟩; simp only at hprov; subst prov; rfl
    rw [hp_eq]; iapply live_place_inbounds_of_whole_alloc; iexact Hi
  dsimp only [evalArgsWP]
  refine iwp_evalArgumentLang_inPlace_noSafePtrs_live (threadWP env TermPost) NoErrPost tid { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env (.Field (.Local loc) 0) _ _ ?_
  apply (iwp_evalPlace_field (threadWP env TermPost) NoErrPost tid); iintro ⟨Htok, Hpts, Hcont⟩
  ihave Hpl := wpi_evalPlace_local_pure env TermPost tid callers fr up loc tupTy loc_ptr hfty hget
  iapply IrisITree.wpi_wand $$ Hpl; iintro %res %hres; subst hres; dsimp only
  icases htok_inb $$ Htok with ⟨Htok', #Hinb⟩
  have hacc_off := live_place_pts_to_ptr_inbounds_offset_acc (GF := GF) env p (.own 1) (.Tuple [v]) tupTy tupSz tupAl Size.ZERO ⟨0⟩ hlay_tup (by simp [Size.ZERO])
  rw [show (placeOffset p Size.ZERO).ptr.thin_pointer = p.ptr.thin_pointer by simp [placeOffset, Size.ZERO, Size.bytes, ThinPointer.widen]] at hacc_off
  icases hacc_off $$ [Hpts Hinb] with ⟨%dq_a, Hraw, Halive, Hclose_off⟩; · iframe Hpts Hinb
  have hty_lay := Ty.layout_eq_ret_of_layout? T tupTy (.Sized tupSz tupAl) hlay_tup
  have hfld_lay := Ty.layout_eq_ret_of_layout? T field_ty (.Sized fldSz fldAl) hlay_fld
  have hsz_z : env.computeSize (.Sized tupSz tupAl) p.ptr.metadata = .ret tupSz := by simp [GlobalEnv.computeSize, p]; rfl
  iexists [(⟨0⟩, field_ty)], headLay, none, ⟨0⟩, field_ty, (.Sized tupSz tupAl), tupSz, (.Sized fldSz fldAl), dq_a
  isplitr; · ipureintro; exact ⟨rfl, by decide, by simp [SpecList.len], rfl, hty_lay, hsz_z, (Nat.zero_le _ : ({ raw := 0 } : Offset) ≤ tupSz), hfld_lay, hs_off, by simpa [p, ThinPointer.widen, Size.bytes] using haddr_u⟩
  isplitl [Halive]; · iexact Halive
  iintro Halive'; simp only [show (!(LayoutStrategy.Sized fldSz fldAl).isSized) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  ihave Hpts' := Hclose_off $$ Hraw Halive'
  icases (live_place_pts_tuple_split env p (.own 1) [v] [(⟨0⟩, field_ty)] headLay hwf_tup haligned).mp $$ Hpts' with ⟨%id', %off', #Hm, _, Hfields, Hgaps⟩
  icases (BigSepL2.bigSepL2_lookup_acc (i := 0) (by rfl) (by rfl)) $$ Hfields with ⟨Hfld, _⟩
  rw [show (⟨ThinPointer.widen { addr := (loc_ptr.widen none).thin_pointer.addr + ({ raw := 0 } : Offset).bytes, provenance := (loc_ptr.widen none).thin_pointer.provenance } none, true⟩ : MrPlace) = p by simp [p, ThinPointer.widen, Size.bytes]]
  have hp_off_eq : placeOffset p ⟨0⟩ = p := by simp [placeOffset, p, ThinPointer.widen, Size.bytes]
  iexists v; isplitr; · ipureintro; exact ⟨hwf_fld, hno⟩
  isplitl [Hfld]; · (dsimp only; rw [hp_off_eq]; iexact Hfld)
  iintro ⟨Hun_fld, Hv⟩
  ihave Hun_tup := (live_place_pts_uninit_tuple_split env p (.own 1) [(⟨0⟩, field_ty)] headLay hwf_tup haligned).mpr $$ [Hun_fld Hgaps]
  · iexists id', off'; isplitr; · iexact Hm
    isplitl [Hun_fld]
    · iapply BigSepL.bigSepL_cons.mpr
      isplitl [Hun_fld]; · (dsimp only; rw [hp_off_eq]; iexact Hun_fld)
      iapply BigSepL.bigSepL_nil.mpr; itrivial
    · iexact Hgaps
  iapply Hcont $$ Htok' Hun_tup Hv

end CoreWPHelpers

/-! ## Section 1: UB & Raw-Pointer Helpers -/

section StdUBPtr

private abbrev ln (n : UInt32) : LocalName := ⟨⟨n⟩⟩
private abbrev bn (n : UInt32) : BbName := ⟨⟨n⟩⟩
private abbrev stdThinRawTy : Ty := .Ptr (.Raw .None)
private abbrev stdFnPtrTy : Ty := .Ptr .FnPtr
private abbrev stdU8Ty : Ty := .Int ⟨.Unsigned, Size.fromBytesConst 1⟩
private abbrev stdPtrTup1Ty : Ty := .Tuple [(⟨0⟩, stdThinRawTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
private abbrev stdNnTup1Ty : Ty := .Tuple [(⟨0⟩, stdNonNullThinTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none
private abbrev stdUnitTup1Ty : Ty := .Tuple [(⟨0⟩, unitTy)] ⟨⟨8⟩, ⟨3⟩, none⟩ none

/-- Step `Terminator.Switch (.Load (.Local scrut)) cases fallback` for an integer scrutinee. -/
theorem std_live_wp_switch_int {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (scrut : LocalName) (it : IntType) (scrut_ptr : ThinPointer (BasicProvenance Unit))
    (cases : SpecMap Int BbName) (fallback target : BbName) (dq : DFrac) (d : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Switch (.Load (.Local scrut)) cases fallback)
    (htgt : (cases.get d).getD fallback = target)
    (hfty : fr.func.locals.get scrut = some (.Int it)) (hloc : fr.locals.get scrut = some scrut_ptr)
    (hwf : (Ty.Int it).Wf T env.prog) :
    ▷ (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int d) (.Int it) ∗
        (live_place_pts T env { ptr := scrut_ptr.widen none, aligned := true } dq (.Int d) (.Int it) -∗
          cfg_region_wp env TermPost tid exits { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno : (Ty.Int it).hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs]
  refine cfg_region_wp_switch env TermPost tid exits callers fr up blk (.Load (.Local scrut)) cases fallback hblk heq hterm _ ?_
  iintro ⟨Hs, Hk⟩
  ihave Hld := iwp_evalValue_load_local_noSafePtrs_live (threadWP env TermPost) NoErrPost tid
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } env fr scrut (.Int it) scrut_ptr dq (.Int d)
    (Thread.curFrame_append_singleton callers fr .Enabled up) hfty hloc hwf hno $$ Hs
  iapply IrisITree.wpi_wand $$ Hld; iintro %res ⟨%hres, Hs'⟩; subst hres; dsimp only
  iexists d, { stack := callers ++ [fr.jumpToBlock target], state := .Enabled, unwind_payloads := up }
  isplitr; · ipureintro; refine ⟨rfl, ?_, rfl⟩; rw [htgt]; exact Thread.jumpToBlock_append_singleton callers fr .Enabled up target
  iapply Hk $$ Hs'

/-- Transmute `stdNonNullSliceTy` local into `.Ptr (.Raw .ElementCount)`. -/
theorem std_live_wp_assign_transmute_nonNullSlice_to_rawSlice_uninit {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (dst src : LocalName) (dst_ptr src_ptr thin_ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (cnt : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.UnOp (.Cast (.Transmute (.Ptr (.Raw .ElementCount)))) (.Load (.Local src)))))
    (hfdst : fr.func.locals.get dst = some (.Ptr (.Raw .ElementCount))) (hdst : fr.locals.get dst = some dst_ptr)
    (hfsrc : fr.func.locals.get src = some stdNonNullSliceTy) (hsrc : fr.locals.get src = some src_ptr)
    (hwf_dst : (Ty.Ptr (.Raw .ElementCount)).Wf T env.prog) (hwf_src : stdNonNullSliceTy.Wf T env.prog)
    (haddr : SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true) (hcnt : (IntType.usizeTy T).canRepresent cnt = true) :
    let v : MrValue := .Ptr (thin_ptr.widen (some (.ElementCount cnt)))
    ▷ (live_place_pts_uninit T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) (.Ptr (.Raw .ElementCount)) ∗
      live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v stdNonNullSliceTy ∗
      (live_place_pts T env { ptr := dst_ptr.widen none, aligned := true } (.own 1) v (.Ptr (.Raw .ElementCount)) -∗
        live_place_pts T env { ptr := src_ptr.widen none, aligned := true } dq v stdNonNullSliceTy -∗
        cfg_region_wp env TermPost tid exits { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  intro v
  have hvv : ValueValid T env.prog v (.Ptr (.Raw .ElementCount)) := by unfold ValueValid; exact ⟨haddr, hcnt, trivial⟩
  obtain ⟨bs, henc⟩ := ty_encode_exists T hwide env.prog (.Ptr (.Raw .ElementCount)) v hwf_dst hvv
  have hdec' := Ty.decode_encode_roundtrip_ret env.prog (.Ptr (.Raw .ElementCount)) v bs hwf_dst hvv (by rw [henc]; rfl)
  have hmul2 : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    unfold Size.mulM Size.fromBytes
    have hnn : ¬ ((Target.ptrSize T).bytes * 2 < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]; congr 1
  have hlay : (Ty.Ptr (.Raw .ElementCount)).layout T = .ret (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
    unfold Ty.layout; rw [ite_eq_right (by intro h; cases h)]; change Specr.ITree.bind ((Target.ptrSize T).mulM 2) _ = _; rw [hmul2]; rfl
  refine std_live_wp_assign_transmute_local_core hwide env TermPost tid exits callers fr up blk
    dst src stdNonNullSliceTy (.Ptr (.Raw .ElementCount)) dst_ptr src_ptr dq v v (Target.ptrAlign T)
    (Target.ptrAlign T) ((Target.ptrSize T).mulNat 2) bs hblk hne hstmt hfdst hdst hfsrc hsrc
    hwf_dst hwf_src stdNonNullSliceTy_hasNoSafePtrs (by simp [Ty.hasNoSafePtrs, PtrType.safePointee])
    (by unfold stdNonNullSliceTy Ty.layout; exact hlay) hlay (by unfold stdNonNullSliceTy Ty.encode; exact henc) hdec' ?_
  iintro _; unfold val_valid ptr_valid; isplitr; · ipureintro; exact haddr
  isplitr; · ipureintro; exact hcnt
  dsimp only [PtrType.safePointee]; itrivial

private theorem std_enter_fn_0 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (bound : LocalName)
    (ret_ty : Ty) (ret_sz : Size) (ret_al : Align) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hargs_nil : func.args = []) (hret_ty : func.locals.get func.ret = some ret_ty)
    (hret_lt : compare func.ret bound = .lt) (hlay_ret : ret_ty.layout? T = some (.Sized ret_sz ret_al))
    (Hstep : ∀ tid callers caller_fr nb ub caller_ret_ptr up (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr : ThinPointer (BasicProvenance Unit)) (id0 : AllocId),
      let fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := func.start, next_stmt := 0, extra := () }
      LiveLocals bound fr_locals [(func.ret, ret_ptr)] → ret_ptr.provenance = some (id0, ()) →
      Pre [] ∗ stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg; intro fr_locals ret_ptr arg_ptrs args callee_ret_ty hret' hperm hlen1 hlen2 _ callee_fr
  rw [hret_ty] at hret'; cases hret'
  rcases args with _ | _ <;> simp [hargs_nil] at hlen1
  rcases arg_ptrs with _ | _ <;> simp at hlen2
  iintro ⟨Hpre, Hret, _, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack env callee_fr ret_ptr ret_ty ret_sz ret_al hlay_ret $$ Hret with ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  have hperm0 : List.Perm fr_locals.entries [(func.ret, ret_ptr)] := by simpa [hargs_nil] using hperm
  have hlive : LiveLocals bound fr_locals [(func.ret, ret_ptr)] :=
    ⟨specMapSortedAbove_of_all_lt bound fr_locals (fun p hp => by have hp' := hperm0.mem_iff.mp hp; simp only [List.mem_singleton] at hp'; subst hp'; exact hret_lt),
     hperm0, by simp, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hloc0⟩
  iapply (Hstep tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 hlive hprov0); iframe Hpre Htok0 Hun0 Hdst Hcont

private theorem std_enter_fn_1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (bound a1 : LocalName)
    (ret_ty arg1_ty : Ty) (ret_sz arg1_sz : Size) (ret_al arg1_al : Align)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hargs : func.args = [a1]) (hret_ty : func.locals.get func.ret = some ret_ty) (ha1_ty : func.locals.get a1 = some arg1_ty)
    (hret_lt : compare func.ret bound = .lt) (ha1_lt : compare a1 bound = .lt) (hne01 : func.ret ≠ a1)
    (hlay_ret : ret_ty.layout? T = some (.Sized ret_sz ret_al)) (hlay_a1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (Hstep : ∀ tid callers caller_fr nb ub caller_ret_ptr up (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 : ThinPointer (BasicProvenance Unit)) (id0 id1 : AllocId) (v1 : MrValue) (ty1 : Ty),
      let fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := func.start, next_stmt := 0, extra := () }
      LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) → checkAbiCompatibility ty1 arg1_ty = .ret true →
      0 < p1.addr → arg1_al.isAligned p1.addr = true → SpecInt.inBounds (p1.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      Pre [(v1, ty1)] ∗ stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg; intro fr_locals ret_ptr arg_ptrs args callee_ret_ty hret' hperm hlen1 hlen2 _ callee_fr
  rw [hret_ty] at hret'; cases hret'
  rcases args with _ | ⟨⟨v1, ty1⟩, _ | _⟩ <;> simp [hargs] at hlen1
  rcases arg_ptrs with _ | ⟨p1, _ | _⟩ <;> simp at hlen2
  iintro ⟨Hpre, Hret, Hargs, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack env callee_fr ret_ptr ret_ty ret_sz ret_al hlay_ret $$ Hret with ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons env callee_fr func.args a1 [] hargs p1 [] (v1, ty1) [] $$ Hargs with ⟨Ha1, _⟩
  icases live_frame_arg_pts_unpack env callee_fr a1 p1 v1 ty1 arg1_ty arg1_sz arg1_al ha1_ty hlay_a1 $$ Ha1 with
    ⟨%id1, %⟨hloc1, hcomp1, hprov1, hp1_pos, hp1_al, hp1_inb⟩, Htok1, Hp1⟩
  have hperm1 : List.Perm fr_locals.entries [(func.ret, ret_ptr), (a1, p1)] := by simpa [hargs] using hperm
  have hlive : LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1)] :=
    ⟨specMapSortedAbove_of_all_lt bound fr_locals (fun p hp => by have hp' := hperm1.mem_iff.mp hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl <;> assumption),
     hperm1, by simp [hne01], fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> assumption⟩
  iapply (Hstep tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1 hlive hprov0 hprov1 hcomp1 hp1_pos hp1_al hp1_inb)
  iframe Hpre Htok0 Hun0 Htok1 Hp1 Hdst Hcont

private theorem std_enter_fn_2 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (bound a1 a2 : LocalName)
    (ret_ty arg1_ty arg2_ty : Ty) (ret_sz arg1_sz arg2_sz : Size) (ret_al arg1_al arg2_al : Align)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hargs : func.args = [a1, a2]) (hret_ty : func.locals.get func.ret = some ret_ty)
    (ha1_ty : func.locals.get a1 = some arg1_ty) (ha2_ty : func.locals.get a2 = some arg2_ty)
    (hret_lt : compare func.ret bound = .lt) (ha1_lt : compare a1 bound = .lt) (ha2_lt : compare a2 bound = .lt)
    (hne01 : func.ret ≠ a1) (hne02 : func.ret ≠ a2) (hne12 : a1 ≠ a2)
    (hlay_ret : ret_ty.layout? T = some (.Sized ret_sz ret_al)) (hlay_a1 : arg1_ty.layout? T = some (.Sized arg1_sz arg1_al))
    (hlay_a2 : arg2_ty.layout? T = some (.Sized arg2_sz arg2_al))
    (Hstep : ∀ tid callers caller_fr nb ub caller_ret_ptr up (fr_locals : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
      (ret_ptr p1 p2 : ThinPointer (BasicProvenance Unit)) (id0 id1 id2 : AllocId) (v1 v2 : MrValue) (ty1 ty2 : Ty),
      let fr : StackFrame (BasicMem T) :=
        { func := func, locals := fr_locals, stack_pop_action := .BackToCaller (some nb) ub caller_ret_ptr, next_block := func.start, next_stmt := 0, extra := () }
      LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1), (a2, p2)] →
      ret_ptr.provenance = some (id0, ()) → p1.provenance = some (id1, ()) → p2.provenance = some (id2, ()) →
      checkAbiCompatibility ty1 arg1_ty = .ret true → checkAbiCompatibility ty2 arg2_ty = .ret true →
      0 < p1.addr → arg1_al.isAligned p1.addr = true → SpecInt.inBounds (p1.addr + arg1_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      0 < p2.addr → arg2_al.isAligned p2.addr = true → SpecInt.inBounds (p2.addr + arg2_sz.bytes) .Unsigned (Target.ptrSize T) = true →
      Pre [(v1, ty1), (v2, ty2)] ∗ stackSlotTok T id0 .Stack ret_ptr.addr ret_sz ret_al ∗
        live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        stackSlotTok T id1 .Stack p1.addr arg1_sz arg1_al ∗ live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        stackSlotTok T id2 .Stack p2.addr arg2_sz arg2_al ∗ live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_ty ∗
        (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
          Post ret_val -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗ threadWP env TermPost tid caller_th') ⊢
        cfg_region_wp env TermPost tid (fun _ _ => iprop(False)) { stack := (callers ++ [caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := up }) :
    ⊢@{IProp GF} live_fn_spec env TermPost func Pre Post := by
  unfold live_fn_spec; imodintro; iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iapply live_fn_wp_enter_cfg; intro fr_locals ret_ptr arg_ptrs args callee_ret_ty hret' hperm hlen1 hlen2 _ callee_fr
  rw [hret_ty] at hret'; cases hret'
  rcases args with _ | ⟨⟨v1, ty1⟩, _ | ⟨⟨v2, ty2⟩, _ | _⟩⟩ <;> simp [hargs] at hlen1
  rcases arg_ptrs with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hlen2
  iintro ⟨Hpre, Hret, Hargs, Hdst, Hcont⟩
  icases live_frame_ret_pts_unpack env callee_fr ret_ptr ret_ty ret_sz ret_al hlay_ret $$ Hret with ⟨%id0, %⟨hloc0, hprov0, _⟩, Htok0, Hun0⟩
  icases live_frame_args_pts_cons env callee_fr func.args a1 [a2] hargs p1 [p2] (v1, ty1) [(v2, ty2)] $$ Hargs with ⟨Ha1, Hargs2⟩
  icases live_frame_args_pts_cons env callee_fr [a2] a2 [] rfl p2 [] (v2, ty2) [] $$ Hargs2 with ⟨Ha2, _⟩
  icases live_frame_arg_pts_unpack env callee_fr a1 p1 v1 ty1 arg1_ty arg1_sz arg1_al ha1_ty hlay_a1 $$ Ha1 with ⟨%id1, %⟨hloc1, hcomp1, hprov1, hp1_pos, hp1_al, hp1_inb⟩, Htok1, Hp1⟩
  icases live_frame_arg_pts_unpack env callee_fr a2 p2 v2 ty2 arg2_ty arg2_sz arg2_al ha2_ty hlay_a2 $$ Ha2 with ⟨%id2, %⟨hloc2, hcomp2, hprov2, hp2_pos, hp2_al, hp2_inb⟩, Htok2, Hp2⟩
  have hperm2 : List.Perm fr_locals.entries [(func.ret, ret_ptr), (a1, p1), (a2, p2)] := by simpa [hargs] using hperm
  have hlive : LiveLocals bound fr_locals [(func.ret, ret_ptr), (a1, p1), (a2, p2)] :=
    ⟨specMapSortedAbove_of_all_lt bound fr_locals (fun p hp => by have hp' := hperm2.mem_iff.mp hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl | rfl | rfl <;> assumption),
     hperm2, by simp [hne01, hne02, hne12], fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> assumption⟩
  iapply (Hstep tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 p2 id0 id1 id2 v1 v2 ty1 ty2 hlive hprov0 hprov1 hprov2 hcomp1 hcomp2 hp1_pos hp1_al hp1_inb hp2_pos hp2_al hp2_inb)
  iframe Hpre Htok0 Hun0 Htok1 Hp1 Htok2 Hp2 Hdst Hcont

private theorem std_abi_self_bool : checkAbiCompatibility .Bool .Bool = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
private theorem std_abi_self_u64 : checkAbiCompatibility u64Ty u64Ty = .ret true := checkAbiCompatibility_u64
private theorem std_abi_self_unit : checkAbiCompatibility unitTy unitTy = .ret true := checkAbiCompatibility_unit
private theorem std_abi_self_rawPtr (mk : PointerMetaKind) (hmk : mk = .None ∨ mk = .ElementCount) :
    checkAbiCompatibility (.Ptr (.Raw mk)) (.Ptr (.Raw mk)) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; rcases hmk with rfl | rfl <;> rfl
private theorem std_abi_self_nonNull (mk : PointerMetaKind) (hmk : mk = .None ∨ mk = .ElementCount) :
    checkAbiCompatibility (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)
      (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only; rw [checkAbiCompatibility.eq_def]; exact std_abi_self_rawPtr mk hmk

private theorem std_checkVariantsAbi_refl_all (sub full : List (Int × Variant))
    (hsub : ∀ p ∈ sub, full.find? (fun (ek, _) => compare ek p.1 == .eq) = some p ∧
      checkAbiCompatibility p.2.ty p.2.ty = .ret true ∧ (p.2.tagger == p.2.tagger) = true) :
    checkVariantsAbi sub full = .ret true := by
  induction sub with
  | nil => rw [checkVariantsAbi.eq_def]; rfl
  | cons p rest ih =>
    rcases p with ⟨disc, ⟨vty, tagger⟩⟩
    obtain ⟨hfind, hty, htag⟩ := hsub (disc, ⟨vty, tagger⟩) (by simp)
    rw [checkVariantsAbi.eq_def]; dsimp only; rw [hfind]; dsimp only
    change Specr.ITree.bind (checkAbiCompatibility vty vty) _ = _; rw [hty]
    change (if !(true && (tagger == tagger)) = true then Pure.pure false else checkVariantsAbi rest full) = _
    rw [htag]; exact ih (fun q hq => hsub q (by simp [hq]))

private theorem std_abi_self_emptyTuple :
    checkAbiCompatibility (.Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none) (.Tuple [] ⟨⟨8⟩, ⟨3⟩, none⟩ none) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only
  change (assertM true _ >>= fun _ => if (0 != 0) = true then Pure.pure false else checkFieldsAbi [] [] >>= fun ok => Pure.pure (ok && true && true)) = _
  rw [checkFieldsAbi.eq_def]; rfl

private theorem std_abi_self_alignEnum : checkAbiCompatibility stdAlignEnumTy stdAlignEnumTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only [stdAlignEnumTy]
  have hfind : ∀ k ∈ stdAlignEnumEntries,
      stdAlignEnumEntries.find? (fun (ek, _) => compare ek k.1 == .eq) = some k ∧
        checkAbiCompatibility k.2.ty k.2.ty = .ret true ∧ (k.2.tagger == k.2.tagger) = true := by
    intro ⟨d, v⟩ hd; simp only [stdAlignEnumEntries, List.mem_map] at hd; obtain ⟨n, hn, hdv⟩ := hd; cases hdv
    have hget := stdAlignEnumEntries_get_pow2 n (List.mem_range.mp hn)
    refine ⟨?_, std_abi_self_emptyTuple, ?_⟩
    · unfold SpecMap.get at hget; cases hf : stdAlignEnumEntries.find? (fun p => compare p.1 (Int.ofNat (2 ^ n)) == .eq) with
      | none => rw [hf] at hget; cases hget
      | some q =>
        rw [hf] at hget; injection hget with hq2
        exact congrArg some (Prod.ext (Int.compare_eq_eq.mp (by have hp := List.find?_some hf; simpa using hp)) hq2)
    · change List.beq ([(⟨0⟩, (u64IntTy, Int.ofNat (2 ^ n)))] : List (Offset × IntType × Int)) [(⟨0⟩, (u64IntTy, Int.ofNat (2 ^ n)))] = true
      rw [List.beq]; dsimp only [BEq.beq, List.beq, instBEqProd]; simp only [_root_.decide_true, Bool.and_true]; rfl
  rw [show (stdAlignEnumEntries.length != stdAlignEnumEntries.length) = false from bne_self_eq_false _, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  change Specr.ITree.bind (checkVariantsAbi stdAlignEnumEntries stdAlignEnumEntries) _ = _
  rw [std_checkVariantsAbi_refl_all _ _ hfind]; rfl

private theorem std_abi_self_align : checkAbiCompatibility stdAlignTy stdAlignTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only [stdAlignTy]
  change Specr.ITree.bind (checkFieldsAbi [(⟨0⟩, stdAlignEnumTy)] [(⟨0⟩, stdAlignEnumTy)]) _ = _
  rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else checkAbiCompatibility stdAlignEnumTy stdAlignEnumTy >>= fun ok => if !ok = true then Pure.pure false else checkFieldsAbi [] []) >>= _ = _
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_alignEnum]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

private theorem std_abi_self_layout : checkAbiCompatibility stdLayoutTy stdLayoutTy = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only [stdLayoutTy]
  change Specr.ITree.bind (checkFieldsAbi [(⟨8⟩, u64Ty), (⟨0⟩, stdAlignTy)] [(⟨8⟩, u64Ty), (⟨0⟩, stdAlignTy)]) _ = _
  rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else checkAbiCompatibility u64Ty u64Ty >>= fun ok => if !ok = true then Pure.pure false else checkFieldsAbi [(⟨0⟩, stdAlignTy)] [(⟨0⟩, stdAlignTy)]) >>= _ = _
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_u64]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else checkAbiCompatibility stdAlignTy stdAlignTy >>= fun ok => if !ok = true then Pure.pure false else checkFieldsAbi [] []) >>= _ = _
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), std_abi_self_align]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

private theorem std_abi_self_ref_layout : checkAbiCompatibility stdLayoutRefTy stdLayoutRefTy = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
private theorem std_abi_self_ref_global : checkAbiCompatibility stdGlobalRefTy stdGlobalRefTy = .ret true := by rw [checkAbiCompatibility.eq_def]; rfl
private theorem std_rawPtr_layout?_elem (T : Type) [Target T] :
    (Ty.Ptr (.Raw .ElementCount)).layout? T = some (.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)) := by
  unfold Ty.layout?; rw [ite_eq_right (by intro h; cases h)]

local macro "std_storage_live" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ($hlive).get_none (by rfl)
  · exact $hsz
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by decide) (by rfl)).2; try dsimp only))

/-- `core::ub_checks::check_language_ub::runtime` canonical MiniRust function. -/
def mkCheckLanguageUbRuntimeFn (iw : Bool := true) : Function :=
  { locals := SpecMap.mk [(ln 0, .Bool), (ln 1, .Bool), (ln 2, .Bool)], args := [], ret := ln 0,
    calling_convention := .Rust, implicit_writes := iw, start := bn 0,
    blocks := SpecMap.mk
      [ (bn 0, ⟨[], .Goto (bn 1), .Regular⟩)
      , (bn 1, ⟨[.StorageLive (ln 1), .Assign (.Local (ln 1)) (.Constant (.Bool true) .Bool)],
          .Switch (.UnOp (.Cast (.Transmute stdU8Ty)) (.Load (.Local (ln 1)))) (SpecMap.mk [(0, bn 3)]) (bn 2), .Regular⟩)
      , (bn 2, ⟨[], .Goto (bn 4), .Regular⟩)
      , (bn 3, ⟨[.StorageLive (ln 2), .Assign (.Local (ln 2)) (.Constant (.Bool false) .Bool), .Assign (.Local (ln 0)) (.Load (.Local (ln 2)))], .Goto (bn 5), .Regular⟩)
      , (bn 4, ⟨[.Assign (.Local (ln 0)) (.Constant (.Bool false) .Bool)], .Goto (bn 5), .Regular⟩)
      , (bn 5, ⟨[.StorageDead (ln 1)], .Return, .Regular⟩) ] }

theorem std_live_fn_spec_checkLanguageUbRuntime {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (iw : Bool) (hfn : func = mkCheckLanguageUbRuntimeFn iw) (hwf_fn : func.Wf T env.prog) :
    ⊢@{IProp GF} live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  subst hfn; refine std_enter_fn_0 env TermPost _ (ln 1) .Bool ⟨1⟩ ⟨0⟩ _ _ rfl rfl rfl rfl ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨_, Htok0, Hun0, Hdst, Hcont⟩
  have hwf_b := std_fn_local_ty_wf hwf_fn (loc := ln 0) rfl
  have hsz1 := ty_wf_layout_sized_validSize T env.prog .Bool ⟨1⟩ ⟨0⟩ hwf_b rfl
  live_goto; std_storage_live hlive ptr1 id1 hprov1 Htok1 Hun1 at (ln 1) with hsz1
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hlive.get (by live_mem)
  · exact hwf_b
  inext; isplitl [Hun1]; · iexact Hun1
  iintro Hp1
  iapply (std_live_wp_switch_bool_transmute env TermPost tid _ _ _ _ _ (ln 1) _ _ _ (.own 1) true
    (R := iprop(stackSlotTok T id0 .Stack ret_ptr.addr ⟨1⟩ ⟨0⟩ ∗
      live_place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      stackSlotTok T id1 .Stack ptr1.addr (Size.fromBytesConst 1) Align.ONE ∗
      live_place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) .Bool ∗
      (∀ ret_val caller_th', ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        ⌜ret_val = .Bool false⌝ -∗ live_place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val .Bool -∗ threadWP env TermPost tid caller_th')))
    rfl rfl rfl rfl (hlive.get (by live_mem)) hwf_b)
  inext; isplitl [Hp1]; · iexact Hp1
  isplitl [Htok0 Hun0 Htok1 Hdst Hcont]; · iframe Htok0 Hun0 Htok1 Hdst Hcont
  iintro Hp1 ⟨Htok0, Hun0, Htok1, Hdst, Hcont⟩; dsimp only [StackFrame.jumpToBlock]; live_goto
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hlive.get (by live_mem)
  · exact hwf_b
  inext; isplitl [Hun0]; · iexact Hun0
  iintro Hpts0; live_goto; live_storage_dead hlive Htok1 Hp1 at (ln 1)
  live_return_fn hwide hlive Htok0 Hpts0 Hdst Hcont
  · simp only [listSep]; isplitr; · iempintro
    ipureintro; trivial


/-! ### Compact Call, Validation & Return Helpers -/

private theorem std_rawPtr_layout?_none (T : Type) [Target T] :
    (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
  unfold Ty.layout?; rw [ite_eq_left (by decide)]

private theorem std_nonNullThin_val_valid_unpack {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (v : MrValue) :
    val_valid T env v stdNonNullThinTy ⊢@{IProp GF}
      ∃ (p : ThinPointer (BasicProvenance Unit)),
        ⌜v = .Ptr (p.widen none) ∧ p.addr ≠ 0⌝ ∗
        val_valid T env (.Ptr (p.widen none)) (.Ptr (.Raw .None)) := by
  have hrw : (val_valid T env v stdNonNullThinTy : IProp GF) =
      iprop(val_valid T env v (.Ptr (.Raw .None)) ∗ ⌜match v, PrimPattern.PatternedPtrNonNull with
        | .Int i, .PatternedInt niches => (List.any niches fun x => decide (x.fst ≤ i) && decide (i < x.snd)) = false
        | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
        | _, _ => False⌝) := by
    conv => lhs; unfold val_valid; dsimp only [stdNonNullThinTy]
    rfl
  rw [hrw]; iintro ⟨Hraw, %hnz⟩
  rcases v with _ | _ | ⟨tp, _ | ⟨cnt⟩ | _⟩ | _ | _ | _ <;> try (exfalso; exact hnz)
  · dsimp only [Pointer.thin_pointer] at hnz
    iexists tp; isplitr; · ipureintro; exact ⟨rfl, hnz⟩
    dsimp only [ThinPointer.widen]; iexact Hraw
  all_goals
    icases (show (val_valid T env (.Ptr ⟨tp, _⟩) (.Ptr (.Raw .None)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf

private theorem std_nonNullSlice_val_valid_unpack {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (v : MrValue) :
    val_valid T env v stdNonNullSliceTy ⊢@{IProp GF}
      ∃ (p : ThinPointer (BasicProvenance Unit)) (c : Int),
        ⌜v = .Ptr (p.widen (some (.ElementCount c))) ∧ p.addr ≠ 0⌝ ∗
        val_valid T env (.Ptr (p.widen (some (.ElementCount c)))) (.Ptr (.Raw .ElementCount)) := by
  have hrw : (val_valid T env v stdNonNullSliceTy : IProp GF) =
      iprop(val_valid T env v (.Ptr (.Raw .ElementCount)) ∗ ⌜match v, PrimPattern.PatternedPtrNonNull with
        | .Int i, .PatternedInt niches => (List.any niches fun x => decide (x.fst ≤ i) && decide (i < x.snd)) = false
        | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
        | _, _ => False⌝) := by
    conv => lhs; unfold val_valid; dsimp only [stdNonNullSliceTy]
    rfl
  rw [hrw]; iintro ⟨Hraw, %hnz⟩
  rcases v with _ | _ | ⟨tp, _ | ⟨cnt⟩ | _⟩ | _ | _ | _ <;> try (exfalso; exact hnz)
  · icases (show (val_valid T env (.Ptr ⟨tp, none⟩) (.Ptr (.Raw .ElementCount)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf
  · dsimp only [Pointer.thin_pointer] at hnz
    iexists tp, cnt; isplitr; · ipureintro; exact ⟨rfl, hnz⟩
    dsimp only [ThinPointer.widen]; iexact Hraw
  · icases (show (val_valid T env (.Ptr ⟨tp, some (.VTablePointer _)⟩) (.Ptr (.Raw .ElementCount)) : IProp GF) ⊢ ⌜False⌝ by
      unfold val_valid ptr_valid; dsimp only; iintro ⟨_, %hm, _⟩; ipureintro; exact hm) $$ Hraw with %hf
    exfalso; exact hf

private theorem std_live_wp_call_0 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention) (retLoc : LocalName)
    (nb : BbName) (ub : Option BbName) (callee : Function) (fnPtr retPtr : ThinPointer (BasicProvenance Unit))
    (ret_ty : Ty) (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [] (.Local retLoc) (some nb) ub)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true) (hargs_nil : callee.args = [])
    (hpre : (emp : IProp GF) ⊢ Pre []) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Hfn, Hk⟩
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post hbb hlen hterm hfty_ret hget_ret
    hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat emp emp [] ?_ (by rw [hargs_nil]; rfl) ?_)
  · iintro _; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr; · ipureintro; trivial
    isplitr; · iapply hpre; ipureintro; trivial
    ipureintro; trivial
  · intro loc cval cty hc; rw [hargs_nil] at hc; simp at hc
  · inext; isplitl [Hret]; · iexact Hret
    isplitr; · ipureintro; trivial
    isplitl [Hfn]; · iexact Hfn
    iintro %rv _ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr

private theorem std_live_wp_call_1 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argLocCal : LocalName) (argVal : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog) (hno_arg : arg_ty.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗
        Pre [(argVal, arg_ty)] ∗
        live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, Hpre, Hfn, Hk⟩
  let Q : IProp GF := live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ Pre [(argVal, arg_ty)])
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal hfty_arg hget_arg hwf_arg hno_arg)
    isplitl [Ha]; · iexact Ha
    iintro Hua #Hva; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hva
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    iexact Hua
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg Hpre]
    · isplitl [Harg]; · iexact Harg
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv Hq Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hq

private theorem std_live_wp_call_1_ptr {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (argLoc retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr argPtr retPtr : ThinPointer (BasicProvenance Unit)) (arg_ty cal_arg_ty ret_ty : Ty)
    (argLocCal : LocalName) (argVal : MrValue) (D : IProp GF)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local argLoc)] (.Local retLoc) (some nb) ub)
    (hfty_arg : caller_fr.func.locals.get argLoc = some arg_ty) (hget_arg : caller_fr.locals.get argLoc = some argPtr)
    (hwf_arg : arg_ty.Wf T env.prog)
    (hd : D ⊢ WPi embedLangStep tid (ExceptT.run (env.checkValueDerefLang argVal arg_ty)) @> langH T (threadWP env TermPost) NoErrPost; ⊤{{ _u, D }})
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [argLocCal]) (hcal_arg : callee.locals.get argLocCal = some cal_arg_ty)
    (harg_compat : checkAbiCompatibility arg_ty cal_arg_ty = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗
        Pre [(argVal, arg_ty)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty -∗ D -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, Harg, HD, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := argPtr.widen none, aligned := true } (.own 1) arg_ty ∗ D)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local argLoc)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := argPtr.widen none, aligned := true } (.own 1) argVal arg_ty ∗ D ∗ Pre [(argVal, arg_ty)])
    Q [(argVal, arg_ty)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha, Hd, Hp⟩
    iapply (evalArgsWP_inPlace_local_ptr env TermPost tid argLoc [] callers caller_fr up arg_ty argPtr argVal D hfty_arg hget_arg hwf_arg hd)
    isplitl [Ha]; · iexact Ha
    isplitl [Hd]; · iexact Hd
    iintro Hua #Hva Hd'; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hva
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    isplitl [Hua]
    · iexact Hua
    · iexact Hd'
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩
    exact ⟨cal_arg_ty, hcal_arg, harg_compat, hwf_arg⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [Harg HD Hpre]
    · isplitl [Harg]; · iexact Harg
      isplitl [HD]; · iexact HD
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hua, Hd'⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hua Hd'

private theorem std_live_wp_call_2 {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (hwide : Target.WidePtrWf T)
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (fnName : FnName) (fnPtrTy : Ty) (conv : CallingConvention)
    (arg1 arg2 retLoc : LocalName) (nb : BbName) (ub : Option BbName) (callee : Function)
    (fnPtr p1 p2 retPtr : ThinPointer (BasicProvenance Unit)) (ty1 ty2 cal_ty1 cal_ty2 ret_ty : Ty)
    (cal1 cal2 : LocalName) (v1 v2 : MrValue)
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (hbb : caller_fr.func.blocks.get caller_fr.next_block = some blk)
    (hlen : (caller_fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Call (.Constant (.FnPointer fnName) fnPtrTy) conv [.InPlace (.Local arg1), .InPlace (.Local arg2)] (.Local retLoc) (some nb) ub)
    (hfty1 : caller_fr.func.locals.get arg1 = some ty1) (hget1 : caller_fr.locals.get arg1 = some p1)
    (hwf1 : ty1.Wf T env.prog) (hno1 : ty1.hasNoSafePtrs = true)
    (hfty2 : caller_fr.func.locals.get arg2 = some ty2) (hget2 : caller_fr.locals.get arg2 = some p2)
    (hwf2 : ty2.Wf T env.prog) (hno2 : ty2.hasNoSafePtrs = true)
    (hfty_ret : caller_fr.func.locals.get retLoc = some ret_ty) (hget_ret : caller_fr.locals.get retLoc = some retPtr)
    (hfn_ptr : env.fn_ptrs.get fnName = some fnPtr) (hfn_from : (env.fnFromPtr (.Ptr (fnPtr.widen none))).run = .ret (.ok callee))
    (hwf_fn : Function.Wf T callee env.prog) (hvsz : Function.localsValidSize T callee = true)
    (hconv : conv = callee.calling_convention) (hcal_ret : callee.locals.get callee.ret = some ret_ty)
    (hret_compat : checkAbiCompatibility ret_ty ret_ty = .ret true)
    (hargs : callee.args = [cal1, cal2]) (hcal1 : callee.locals.get cal1 = some cal_ty1) (hcal2 : callee.locals.get cal2 = some cal_ty2)
    (hcompat1 : checkAbiCompatibility ty1 cal_ty1 = .ret true) (hcompat2 : checkAbiCompatibility ty2 cal_ty2 = .ret true) :
    ▷ (live_place_pts_uninit T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
        live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
        live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗
        Pre [(v1, ty1), (v2, ty2)] ∗ live_fn_spec env TermPost callee Pre Post ∗
        (∀ ret_val, Post ret_val -∗ val_valid T env ret_val ret_ty -∗
          live_place_pts T env { ptr := retPtr.widen none, aligned := true } (.own 1) ret_val ret_ty -∗
          live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 -∗
          live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2 -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨Hret, H1, H2, Hpre, Hfn, Hk⟩
  let Q : IProp GF := iprop(live_place_pts_uninit T env { ptr := p1.widen none, aligned := true } (.own 1) ty1 ∗
    live_place_pts_uninit T env { ptr := p2.widen none, aligned := true } (.own 1) ty2)
  iapply (live_wp_call_frame hwide env TermPost tid exits callers caller_fr up blk fnName fnPtrTy conv
    [.InPlace (.Local arg1), .InPlace (.Local arg2)] retLoc nb ub callee fnPtr retPtr ret_ty ret_ty Pre Post
    hbb hlen hterm hfty_ret hget_ret hfn_ptr hfn_from hwf_fn hvsz hconv hcal_ret rfl hret_compat
    iprop(live_place_pts T env { ptr := p1.widen none, aligned := true } (.own 1) v1 ty1 ∗
      live_place_pts T env { ptr := p2.widen none, aligned := true } (.own 1) v2 ty2 ∗ Pre [(v1, ty1), (v2, ty2)])
    Q [(v1, ty1), (v2, ty2)] ?_ (by rw [hargs]; rfl) ?_)
  · iintro ⟨Ha1, Ha2, Hp⟩
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg1 [.InPlace (.Local arg2)] callers caller_fr up ty1 p1 v1 hfty1 hget1 hwf1 hno1)
    isplitl [Ha1]; · iexact Ha1
    iintro Hu1 #Hv1
    iapply (evalArgsWP_inPlace_local_noSafePtrs env TermPost tid arg2 [] callers caller_fr up ty2 p2 v2 hfty2 hget2 hwf2 hno2)
    isplitl [Ha2]; · iexact Ha2
    iintro Hu2 #Hv2; dsimp only [evalArgsWP, listSep]
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · isplitr; · iexact Hv1
      isplitr; · iexact Hv2
      ipureintro; trivial
    isplitl [Hp]; · iexact Hp
    isplitl [Hu1]
    · iexact Hu1
    · iexact Hu2
  · intro loc cval cty hc; rw [hargs] at hc; simp at hc; rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨cal_ty1, hcal1, hcompat1, hwf1⟩
    · exact ⟨cal_ty2, hcal2, hcompat2, hwf2⟩
  · inext; isplitl [Hret]; · iexact Hret
    isplitl [H1 H2 Hpre]
    · isplitl [H1]; · iexact H1
      isplitl [H2]; · iexact H2
      iexact Hpre
    isplitl [Hfn]; · iexact Hfn
    iintro %rv ⟨Hu1, Hu2⟩ Hp Hr
    icases live_place_pts_extract_val_valid env _ _ rv ret_ty $$ Hr with ⟨Hr, #Hv⟩
    iapply Hk $$ Hp Hv Hr Hu1 Hu2

private theorem std_abi_self_tuple1 (f : Ty) (sz : Size) (al : Align) (hf : checkAbiCompatibility f f = .ret true)
    (hsz : (sz.alignTo al == sz.alignTo al) = true) (hal : (al == al) = true) :
    checkAbiCompatibility (.Tuple [(⟨0⟩, f)] ⟨sz, al, none⟩ none) (.Tuple [(⟨0⟩, f)] ⟨sz, al, none⟩ none) = .ret true := by
  rw [checkAbiCompatibility.eq_def]; dsimp only
  simp only [Option.isNone_none, List.length_cons, List.length_nil, Nat.add_zero, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, TupleHeadLayout.headSizeAndAlign, hsz, hal, Bool.and_true, assertM]
  change (Pure.pure () >>= fun _ => Pure.pure () >>= fun _ => checkFieldsAbi [(⟨0⟩, f)] [(⟨0⟩, f)] >>= fun ok => Pure.pure ok) = _
  dsimp only [Bind.bind, Specr.ITree.bind]; rw [checkFieldsAbi.eq_def]; dsimp only
  change (if false = true then Pure.pure false else checkAbiCompatibility f f >>= fun ok => if !ok = true then Pure.pure false else checkFieldsAbi [] []) >>= _ = _
  rw [ite_eq_right (fun h => absurd h Bool.false_ne_true), hf]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [ite_eq_right (by decide), checkFieldsAbi.eq_def]; rfl

private theorem std_abi_self_enum2 (ty : Ty) (e0 e1 : Int × Variant) (dty : IntType) (disc : Discriminator) (sz : Size) (al : Align)
    (hty : ty = .Enum (SpecMap.mk [e0, e1]) dty disc sz al)
    (h01 : compare e0.1 e1.1 ≠ .eq)
    (ht0 : checkAbiCompatibility e0.2.ty e0.2.ty = .ret true) (ht1 : checkAbiCompatibility e1.2.ty e1.2.ty = .ret true)
    (hg0 : (e0.2.tagger == e0.2.tagger) = true) (hg1 : (e1.2.tagger == e1.2.tagger) = true)
    (hd : (disc == disc) = true) (ht : (dty == dty) = true) (hs : (sz == sz) = true) (ha : (al == al) = true) :
    checkAbiCompatibility ty ty = .ret true := by
  subst hty; rw [checkAbiCompatibility.eq_def]; dsimp only
  have hfind : ∀ p ∈ [e0, e1], [e0, e1].find? (fun (ek, _) => compare ek p.1 == .eq) = some p ∧
      checkAbiCompatibility p.2.ty p.2.ty = .ret true ∧ (p.2.tagger == p.2.tagger) = true := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl
    · refine ⟨by simp [List.find?], ht0, hg0⟩
    · refine ⟨by simp [List.find?, beq_false_of_ne h01], ht1, hg1⟩
  rw [show ([e0, e1].length != [e0, e1].length) = false from bne_self_eq_false _, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
  change Specr.ITree.bind (checkVariantsAbi [e0, e1] [e0, e1]) _ = _
  rw [std_checkVariantsAbi_refl_all _ _ hfind]; dsimp only [Bind.bind, Specr.ITree.bind]
  rw [hd, ht, hs, ha]; rfl

private theorem std_rawThin_inBounds {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : ThinPointer (BasicProvenance Unit)) :
    val_valid T env (.Ptr (p.widen none)) stdThinRawTy ⊢@{IProp GF} ⌜SpecInt.inBounds p.addr .Unsigned (Target.ptrSize T) = true⌝ := by
  unfold val_valid ptr_valid; dsimp only [ThinPointer.widen]; iintro ⟨%h, _⟩; ipureintro; exact h

local macro "std_val_hb" hwide:ident hlive:ident hwf:ident hpts:ident hno:term "at" hb:term "," hl:term : tactic => `(tactic| (
  iapply (live_wp_validate_local_noSafePtrs $hwide)
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { exact ($hlive).get (by live_mem) }; { exact $hwf }; { exact $hno }
  inext; isplitl [$hpts]; { iexact $hpts }
  iintro $hpts:ident))

local macro "std_goto_hb" hb:term : tactic => `(tactic| (
  iapply (live_wp_goto _ _ _ _ _ _ _ _ _ $hb rfl rfl); inext))

local macro "std_sl_hl" hlive:ident ptr:ident id:ident hprov:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term "," hsz:term : tactic => `(tactic| (
  iapply (live_wp_storageLive_fresh (loc := $loc))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { rfl }; { exact ($hlive).get_none (by rfl) }; { exact $hsz }
  inext; iintro %$id %addr %_ $Htok:ident $Hun:ident
  let $ptr:ident : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some ($id, ()) }
  have $hprov : ($ptr).provenance = some ($id, ()) := rfl
  have $hlive := (($hlive).insert_fresh (loc := $loc) $ptr (by decide) (by rfl)).2; try dsimp only))

local macro "std_sd_hb" hlive:ident Htok:ident Hpts:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first | rw [removeLocal_nil] at hlive_raw_sd | rw [removeLocal_cons_of_eq (by rfl)] at hlive_raw_sd | rw [removeLocal_cons_ne (by rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { rfl }; { exact hrem_sd }; { first | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hpts]; { iexact $Hpts }; try dsimp only))

local macro "std_sd_un_hb" hlive:ident Htok:ident Hun:ident "at" loc:term "with" hb:term "," hl:term : tactic => `(tactic| (
  obtain ⟨locals', hrem_sd, hlive_raw_sd⟩ := ($hlive).remove (loc := $loc) (by decide) (by live_mem)
  repeat first | rw [removeLocal_nil] at hlive_raw_sd | rw [removeLocal_cons_of_eq (by rfl)] at hlive_raw_sd | rw [removeLocal_cons_ne (by rfl)] at hlive_raw_sd
  have $hlive := hlive_raw_sd
  iapply (live_wp_storageDead_uninit (loc := $loc) (locals' := locals'))
  { exact $hb }; { rfl }; { rfl }; { exact $hl }; { rfl }; { exact hrem_sd }; { first | assumption | rfl }
  inext; isplitl [$Htok]; { iexact $Htok }; isplitl [$Hun]; { iexact $Hun }; try dsimp only))

local macro "std_load_un_hb" hwide:ident hlive:ident Hun:ident Hsrc:ident Hout:ident "with" hb:term "," hld:term "," hls:term "," hwfs:term "," hnos:term : tactic => `(tactic| (
  iapply (live_wp_assign_load_local_uninit $hwide)
  { exact $hb }; { rfl }; { rfl }; { exact $hld }; { exact $hls }
  { exact ($hlive).get (by live_mem) }; { exact ($hlive).get (by live_mem) }; { exact $hwfs }; { exact $hnos }
  inext; isplitl [$Hun]; { iexact $Hun }; isplitl [$Hsrc]; { iexact $Hsrc }; iintro $Hout:ident $Hsrc:ident))

local macro "std_ret0_hb" hwide:ident hlive:ident Htok0:ident Hp0:ident Hdst:ident Hcont:ident "with" hb:term "," hrl:term "," hlay:term "," hwf0:term "," habi:term : tactic => `(tactic| (
  iapply (live_wp_return_fn_live $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hrl }; { exact ($hlive).get (by live_mem) }
  { dsimp only; apply ($hlive).perm_ret; { live_mem }
    { repeat (first | exact removeLocal_nil _ | (apply removeLocal_step_eq; { rfl }) | (apply removeLocal_step_ne; { rfl })) } }
  { first | assumption | rfl }; { exact $hlay }; { exact $hwf0 }; { exact $habi }
  isplitl [$Htok0]; { iexact $Htok0 }; isplitl [$Hp0]; { iexact $Hp0 }; isplitl [$Hdst]; { iexact $Hdst }; isplitl [$Hcont]; { iexact $Hcont }
  simp only [listSep]; ipureintro; trivial))

local macro "std_ret1_hb" hwide:ident hlive:ident Htok0:ident Hp0:ident Htok1:ident Hp1:ident Hdst:ident Hcont:ident "with" hb:term "," hrl:term "," hlay:term "," hwf0:term "," habi:term "," v1:term "," ty1:term "," hprov1:term : tactic => `(tactic| (
  iapply (live_wp_return_fn_live $hwide)
  { exact $hb }; { rfl }; { rfl }; { rfl }; { exact $hrl }; { exact ($hlive).get (by live_mem) }
  { dsimp only; apply ($hlive).perm_ret; { live_mem }
    { repeat (first | exact removeLocal_nil _ | (apply removeLocal_step_eq; { rfl }) | (apply removeLocal_step_ne; { rfl })) } }
  { first | assumption | rfl }; { exact $hlay }; { exact $hwf0 }; { exact $habi }
  isplitl [$Htok0]; { iexact $Htok0 }; isplitl [$Hp0]; { iexact $Hp0 }; isplitl [$Hdst]; { iexact $Hdst }; isplitl [$Hcont]; { iexact $Hcont }
  simp only [listSep, live_local_slot]; isplitr
  { iexists $v1, $ty1; isplitr; { ipureintro; exact rfl }
    isplitr; { ipureintro; exact $hprov1 }
    isplitl [$Htok1]; { iexact $Htok1 }; iexact $Hp1 }
  ipureintro; trivial))

private theorem std_live_fn_spec_ctx_intro {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (Δ : IProp GF) [Persistent Δ]
    (Pre : SpecList (MrValue × Ty) → IProp GF) (Post : MrValue → IProp GF)
    (Hmain : ⊢ live_fn_spec env TermPost func (fun args => iprop(Δ ∗ Pre args)) Post) :
    Δ ⊢ live_fn_spec env TermPost func Pre Post := by
  iintro #HΔ
  unfold live_fn_spec live_fn_wp
  iintro !> %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hside Hpre Hret Hargs Hdst Hcont
  icases Hmain with "#Hm"
  iapply ("Hm" $! tid callers caller_fr nb ub caller_ret_ptr st up callee_fr ret_ptr arg_ptrs args callee_ret_ty)
  isplitr; { ipureintro; exact hside }
  isplitl [Hpre]; { isplitr; { iexact HΔ }; iexact Hpre }
  isplitl [Hret]; { iexact Hret }
  isplitl [Hargs]; { iexact Hargs }
  isplitl [Hdst]; { iexact Hdst }
  iexact Hcont

/-- `core::ub_checks::check_language_ub` (const-folded branch matching `StdCoreShimsWP`). -/
theorem std_live_fn_spec_checkLanguageUb_const {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 : LocalName) (b0 b1 b2 b3 b4 b5 : BbName)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0) (hret_lt : compare (ln 0) (ln 20) = .lt)
    (ht1_lt : compare t1 (ln 20) = .lt) (hne01 : ln 0 ≠ t1)
    (hf0 : func.locals.get (ln 0) = some .Bool) (hf1 : func.locals.get t1 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[], .Goto b1, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.StorageLive t1, .Assign (.Local t1) (.Constant (.Bool true) .Bool)],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t1))) ⟨[(0, b3)]⟩ b2, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[], .Goto b4, .Regular⟩)
    (hbb4 : func.blocks.get b4 = some ⟨[.Assign (.Local (ln 0)) (.Constant (.Bool false) .Bool)], .Goto b5, .Regular⟩)
    (hbb5 : func.blocks.get b5 = some ⟨[.StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  refine std_enter_fn_0 env TermPost func (ln 20) .Bool (Size.fromBytesConst 1) Align.ONE _ _
    hargs (by rw [hret]; exact hf0) (by rw [hret]; exact hret_lt) hlay_b ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨%hpre, Htok0, Hun0, Hdst, Hcont⟩; subst hpre
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_goto_hb hbb0
  std_sl_hl hlive p1 id1 hprov1 Htok1 Hun1 at t1 with hbb1, hf1, hsz_b
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact hne01
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun1]; { iexact Hun1 }; iintro Hp1
  iapply std_live_wp_switch_bool_transmute
  { exact hbb1 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitr
  { iintro %hfalse _; cases hfalse }
  iintro _ Hp1; std_goto_hb hbb2
  iapply (std_live_wp_assign_const_bool_uninit hwide)
  { exact hbb4 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
  std_goto_hb hbb4
  std_sd_hb hlive Htok1 Hp1 at t1 with hbb5, hf1
  std_ret0_hb hwide hlive Htok0 Hp0 Hdst Hcont with hbb5, hrl0, hlay_b, hwf_b, std_abi_self_bool
  ipureintro; rfl

/-- `core::ub_checks::check_language_ub` calling `check_language_ub::runtime`. -/
theorem std_live_fn_spec_checkLanguageUb {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func rtFn : Function) (rtName : FnName) (t1 : LocalName) (b0 b1 b2 b3 : BbName) (ub0 : Option BbName)
    (rtPtr : ThinPointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = []) (hret : func.ret = ln 0) (hret_lt : compare (ln 0) (ln 20) = .lt)
    (ht1_lt : compare t1 (ln 20) = .lt) (hne01 : ln 0 ≠ t1)
    (hf0 : func.locals.get (ln 0) = some .Bool) (hf1 : func.locals.get t1 = some .Bool)
    (hbb0 : func.blocks.get b0 = some ⟨[.StorageLive t1],
      .Call (.Constant (.FnPointer rtName) stdFnPtrTy) func.calling_convention [] (.Local t1) (some b1) ub0, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨[.Validate (.Local t1) false],
      .Switch (.UnOp (.Cast (.Transmute (.Int u8IntTy))) (.Load (.Local t1))) ⟨[(0, b2)]⟩ b3, .Regular⟩)
    (hbb2 : func.blocks.get b2 = some ⟨[.Assign (.Local (ln 0)) (.Constant (.Bool false) .Bool),
      .StorageDead t1], .Return, .Regular⟩)
    (hrt_ptr : env.fn_ptrs.get rtName = some rtPtr)
    (hrt_from : (env.fnFromPtr (.Ptr (rtPtr.widen none))).run = .ret (.ok rtFn))
    (hrt_wf : Function.Wf T rtFn env.prog) (hrt_vsz : rtFn.localsValidSize T = true)
    (hrt_conv : func.calling_convention = rtFn.calling_convention)
    (hrt_ret : rtFn.locals.get rtFn.ret = some .Bool) (hrt_args : rtFn.args = []) :
    live_fn_spec env TermPost rtFn (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) ⊢
      live_fn_spec env TermPost func (fun args => iprop(⌜args = []⌝)) (fun rv => iprop(⌜rv = .Bool false⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hsz_b := ty_wf_layout_sized_validSize T env.prog .Bool _ _ hwf_b hlay_b
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_0 env TermPost func (ln 20) .Bool (Size.fromBytesConst 1) Align.ONE _ _
    hargs (by rw [hret]; exact hf0) (by rw [hret]; exact hret_lt) hlay_b ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr id0 fr hlive hprov0
  iintro ⟨⟨#Hrt, %hpre⟩, Htok0, Hun0, Hdst, Hcont⟩; subst hpre
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_sl_hl hlive p1 id1 hprov1 Htok1 Hun1 at t1 with hbb0, hf1, hsz_b
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; exact hne01
  iapply (std_live_wp_call_0 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ rtName stdFnPtrTy
    func.calling_convention t1 b1 ub0 rtFn rtPtr p1 .Bool _ _
    hbb0 rfl rfl hf1 (hlive.get (by live_mem)) hrt_ptr hrt_from hrt_wf hrt_vsz hrt_conv hrt_ret
    std_abi_self_bool hrt_args (fun _ => by ipureintro; rfl))
  inext; isplitl [Hun1]; { iexact Hun1 }; isplitr; { iexact Hrt }
  iintro %rv %hrv #Hv1 Hp1; subst hrv
  std_val_hb hwide hlive hwf_b Hp1 (by rfl) at hbb1, hf1
  iapply std_live_wp_switch_bool_transmute
  { exact hbb1 }; { rfl }; { rfl }; { exact hf1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
  inext; isplitl [Hp1]; { iexact Hp1 }; isplitr
  { iintro _ Hp1
    iapply (std_live_wp_assign_const_bool_uninit hwide)
    { exact hbb2 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }; { exact hwf_b }
    inext; isplitl [Hun0]; { iexact Hun0 }; iintro Hp0
    std_sd_hb hlive Htok1 Hp1 at t1 with hbb2, hf1
    std_ret0_hb hwide hlive Htok0 Hp0 Hdst Hcont with hbb2, hrl0, hlay_b, hwf_b, std_abi_self_bool
    ipureintro; rfl }
  iintro %hfalse _; cases hfalse

/-- `mut_ptr::cast` / `mut_ptr::cast_const` / `const_ptr::cast` (thin raw pointer 2-tmp transmute). -/
theorem std_live_fn_spec_rawPtrCast {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 t2 : LocalName) (b0 : BbName)
    (src_ptr_ty dst_ptr_ty : PtrType) (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hsrc_mk : src_ptr_ty.metaKind = .None) (hsrc_safe : src_ptr_ty.safePointee = none)
    (hdst_mk : dst_ptr_ty.metaKind = .None) (hdst_safe : dst_ptr_ty.safePointee = none)
    (hnot_vt : ∀ tn, dst_ptr_ty ≠ .VTablePtr tn) (hnot_fn : dst_ptr_ty ≠ .FnPtr)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hret_lt : compare (ln 0) (ln 20) = .lt) (ha1_lt : compare (ln 1) (ln 20) = .lt)
    (ht1_lt : compare t1 (ln 20) = .lt) (ht2_lt : compare t2 (ln 20) = .lt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some (.Ptr dst_ptr_ty))
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr dst_ptr_ty))
    (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1))),
       .Assign (.Local t1) (.UnOp (.Cast (.Transmute (.Ptr dst_ptr_ty))) (.Load (.Local t2))),
       .Assign (.Local (ln 0)) (.Load (.Local t1)),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen none)⌝)) := by
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_dst : (Ty.Ptr dst_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsrc_safe]
  have hno_dst : (Ty.Ptr dst_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hdst_safe]
  have hlay_src : (Ty.Ptr src_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hsrc_mk]; rfl
  have hlay_dst : (Ty.Ptr dst_ptr_ty).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
    unfold Ty.layout?; rw [hdst_mk]; rfl
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src
  have hsz_dst := ty_wf_layout_sized_validSize T env.prog (.Ptr dst_ptr_ty) _ _ hwf_dst hlay_dst
  have hcompat_src : checkAbiCompatibility (.Ptr src_ptr_ty) (.Ptr src_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp only [hsrc_mk, hsrc_safe, beq_self_eq_true, Option.isNone_none, Bool.and_true]; rfl
  have hcompat_dst : checkAbiCompatibility (.Ptr dst_ptr_ty) (.Ptr dst_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp only [hdst_mk, hdst_safe, beq_self_eq_true, Option.isNone_none, Bool.and_true]; rfl
  refine std_enter_fn_1 env TermPost func (ln 20) (ln 1) (.Ptr dst_ptr_ty) (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; exact hret_lt) ha1_lt (by rw [hret]; decide)
    hlay_dst hlay_src ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some (.Ptr dst_ptr_ty) := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_dst
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl; { exact hne0t1 }; { exact hne1t1 }
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_src
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl; { exact hnet12.symm }; { exact hne0t2 }; { exact hne1t2 }
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_src, hno_src
  iapply (std_live_wp_assign_transmute_rawPtr_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hft2 }; { exact hlive.get (by live_mem) }
  { exact hwf_dst }; { exact hwf_src }; { exact hsrc_mk }; { exact hsrc_safe }; { exact hdst_mk }; { exact hdst_safe }
  { exact hnot_vt }; { exact hnot_fn }; { exact hinb }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2
  std_load_un_hb hwide hlive Hun0 Hpt1 Hp0 with hbb0, hf0, hft1, hwf_dst, hno_dst
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb0, hft2
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb0, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hrl0, hlay_dst, hwf_dst, hcompat_dst,
    (Value.Ptr (thin_ptr.widen none)), (.Ptr src_ptr_ty), hprov1
  ipureintro; rfl

/-- `NonNull::as_ptr` (handles both thin `.None` and slice `.ElementCount` `NonNull<T>`). -/
theorem std_live_fn_spec_nonNullAsPtr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (tmp : LocalName) (b0 : BbName) (mk : PointerMetaKind)
    (thin_ptr : ThinPointer (BasicProvenance Unit)) (ptrMeta : Option (PointerMeta (BasicProvenance Unit)))
    (hmk : mk = .None ∨ mk = .ElementCount)
    (hmeta : match mk with
      | .None => ptrMeta = none
      | .ElementCount => ∃ c, ptrMeta = some (.ElementCount c) ∧ (IntType.usizeTy T).canRepresent c = true
      | .VTablePointer _ => False)
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hret_lt : compare (ln 0) (ln 20) = .lt) (ha1_lt : compare (ln 1) (ln 20) = .lt)
    (htmp_lt : compare tmp (ln 20) = .lt) (hne0t : ln 0 ≠ tmp) (hne1t : ln 1 ≠ tmp)
    (hf0 : func.locals.get (ln 0) = some (.Ptr (.Raw mk)))
    (hf1 : func.locals.get (ln 1) = some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))
    (hftmp : func.locals.get tmp = some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive tmp,
       .Assign (.Local tmp) (.Load (.Local (ln 1))),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute (.Ptr (.Raw mk)))) (.Load (.Local tmp))),
       .StorageDead tmp], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen ptrMeta),
            .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true ∧ thin_ptr.addr ≠ 0⌝))
        (fun rv => iprop(⌜rv = .Ptr (thin_ptr.widen ptrMeta)⌝)) := by
  let nnTy : Ty := .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
  have hwf_nn : nnTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_raw : (Ty.Ptr (.Raw mk)).Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hno_nn : nnTy.hasNoSafePtrs = true := by simp [nnTy, Ty.hasNoSafePtrs, PtrType.safePointee]
  obtain ⟨rsz, ral, hlay_nn, hlay_raw⟩ : ∃ rsz ral,
      nnTy.layout? T = some (.Sized rsz ral) ∧ (Ty.Ptr (.Raw mk)).layout? T = some (.Sized rsz ral) := by
    rcases hmk with rfl | rfl
    { exact ⟨Target.ptrSize T, Target.ptrAlign T, rfl, std_rawPtr_layout?_none T⟩ }
    { exact ⟨(Target.ptrSize T).mulNat 2, Target.ptrAlign T, rfl, std_rawPtr_layout?_elem T⟩ }
  have hsz_nn := ty_wf_layout_sized_validSize T env.prog nnTy rsz ral hwf_nn hlay_nn
  refine std_enter_fn_1 env TermPost func (ln 20) (ln 1) (.Ptr (.Raw mk)) nnTy rsz rsz ral ral _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; exact hret_lt) ha1_lt (by rw [hret]; decide)
    hlay_raw hlay_nn ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb, hnz⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some (.Ptr (.Raw mk)) := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_nn Hp1 hno_nn at hbb0, hf1
  std_sl_hl hlive ptmp idt hprov_t Htok_t Hun_t at tmp with hbb0, hftmp, hsz_nn
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl; { exact hne0t }; { exact hne1t }
  std_load_un_hb hwide hlive Hun_t Hp1 Hptmp with hbb0, hftmp, hf1, hwf_nn, hno_nn
  rcases hmk with rfl | rfl
  · dsimp only at hmeta; subst hmeta
    iapply (std_live_wp_assign_transmute_nonNull_to_rawPtr_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_nn }
    { rfl }; { rfl }; { intro tn; simp }; { simp }; { exact hinb }; { exact hnz }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hp0 Hptmp
    std_sd_hb hlive Htok_t Hptmp at tmp with hbb0, hftmp
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hrl0, hlay_raw, hwf_raw,
      std_abi_self_rawPtr .None (Or.inl rfl), (Value.Ptr (thin_ptr.widen none)), nnTy, hprov1
    ipureintro; rfl
  · rcases hmeta with ⟨cnt, rfl, hcnt⟩
    iapply (std_live_wp_assign_transmute_nonNullSlice_to_rawSlice_uninit hwide)
    { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
    { exact hftmp }; { exact hlive.get (by live_mem) }; { exact hwf_raw }; { exact hwf_nn }
    { exact hinb }; { exact hcnt }
    inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hptmp]; { iexact Hptmp }; iintro Hp0 Hptmp
    std_sd_hb hlive Htok_t Hptmp at tmp with hbb0, hftmp
    std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hrl0, hlay_raw, hwf_raw,
      std_abi_self_rawPtr .ElementCount (Or.inr rfl), (Value.Ptr (thin_ptr.widen (some (.ElementCount cnt)))), nnTy, hprov1
    ipureintro; rfl

/-- `core::ptr::const_ptr::<impl *const T>::addr` (`ptr -> *const () -> usize`). -/
theorem std_live_fn_spec_constPtrAddr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    (hptrSize : Target.ptrSize T = Size.fromBytesConst 8)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (t1 t2 : LocalName) (b0 : BbName) (src_ptr_ty : PtrType)
    (p : Pointer (BasicProvenance Unit))
    (hsafe : src_ptr_ty.safePointee = none)
    (hlay_src : ∃ sz, (Ty.Ptr src_ptr_ty).layout? T = some (.Sized sz (Target.ptrAlign T)))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hret_lt : compare (ln 0) (ln 20) = .lt) (ha1_lt : compare (ln 1) (ln 20) = .lt)
    (ht1_lt : compare t1 (ln 20) = .lt) (ht2_lt : compare t2 (ln 20) = .lt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some u64Ty)
    (hf1 : func.locals.get (ln 1) = some (.Ptr src_ptr_ty))
    (hft1 : func.locals.get t1 = some (.Ptr (.Raw .None)))
    (hft2 : func.locals.get t2 = some (.Ptr src_ptr_ty))
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1))),
       .Assign (.Local t1) (.UnOp .GetThinPointer (.Load (.Local t2))),
       .Assign (.Local (ln 0)) (.UnOp (.Cast (.Transmute u64Ty)) (.Load (.Local t1))),
       .StorageDead t2, .StorageDead t1], .Return, .Regular⟩) :
    ⊢ live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr p, .Ptr src_ptr_ty)] ∧
          SpecInt.inBounds p.thin_pointer.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Int p.thin_pointer.addr⌝)) := by
  have hwf_u64 : u64Ty.Wf T env.prog := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_src : (Ty.Ptr src_ptr_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_thin : (Ty.Ptr (.Raw .None)).Wf T env.prog := (Function.wf_locals_get hwf_fn hft1).1
  have hno_src : (Ty.Ptr src_ptr_ty).hasNoSafePtrs = true := by simp only [Ty.hasNoSafePtrs, hsafe]
  rcases hlay_src with ⟨ssz, hlay_src'⟩
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
  have hlay_thin : (Ty.Ptr (.Raw .None)).layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hsz_src := ty_wf_layout_sized_validSize T env.prog (.Ptr src_ptr_ty) _ _ hwf_src hlay_src'
  have hsz_thin := ty_wf_layout_sized_validSize T env.prog (.Ptr (.Raw .None)) _ _ hwf_thin hlay_thin
  have hcompat_src : checkAbiCompatibility (.Ptr src_ptr_ty) (.Ptr src_ptr_ty) = .ret true := by
    rw [checkAbiCompatibility.eq_def]; simp only [hsafe, beq_self_eq_true, Option.isNone_none, Bool.and_true]; rfl
  refine std_enter_fn_1 env TermPost func (ln 20) (ln 1) u64Ty (.Ptr src_ptr_ty) _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; exact hret_lt) ha1_lt (by rw [hret]; decide)
    hlay_u64 hlay_src' ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨%hpre, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some u64Ty := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_src Hp1 hno_src at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_thin
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl; { exact hne0t1 }; { exact hne1t1 }
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_src
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl; { exact hnet12.symm }; { exact hne0t2 }; { exact hne1t2 }
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_src, hno_src
  iapply (std_live_wp_assign_getThinPointer_uninit hwide)
  { exact hbb0 }; { rfl }; { rfl }; { exact hft1 }; { exact hlive.get (by live_mem) }
  { exact hft2 }; { exact hlive.get (by live_mem) }; { exact hwf_thin }; { exact hwf_src }; { exact hsafe }; { exact hinb }
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }; iintro Hpt1 Hpt2
  iapply (std_live_wp_assign_transmute_rawPtr_to_u64_uninit hwide hptrSize)
  { exact hbb0 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hwf_u64 }; { exact hwf_thin }; { rfl }; { rfl }; { exact hinb }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hp0 Hpt1
  std_sd_hb hlive Htok_t2 Hpt2 at t2 with hbb0, hft2
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb0, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb0, hrl0, hlay_u64, hwf_u64, std_abi_self_u64,
    (Value.Ptr p), (.Ptr src_ptr_ty), hprov1
  ipureintro; rfl

/-- `core::ptr::const_ptr::is_null::runtime` calling `const_ptr::addr`. -/
theorem std_live_fn_spec_constPtrIsNullRuntime {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF]
    [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func addrFn : Function) (addrName : FnName) (t1 t2 : LocalName) (b0 b1 : BbName) (ub0 : Option BbName)
    (addrPtr : ThinPointer (BasicProvenance Unit))
    (thin_ptr : ThinPointer (BasicProvenance Unit))
    (hwf_fn : Function.Wf T func env.prog) (hstart : func.start = b0)
    (hargs : func.args = [ln 1]) (hret : func.ret = ln 0)
    (hret_lt : compare (ln 0) (ln 20) = .lt) (ha1_lt : compare (ln 1) (ln 20) = .lt)
    (ht1_lt : compare t1 (ln 20) = .lt) (ht2_lt : compare t2 (ln 20) = .lt)
    (hne0t1 : ln 0 ≠ t1) (hne1t1 : ln 1 ≠ t1)
    (hne0t2 : ln 0 ≠ t2) (hne1t2 : ln 1 ≠ t2) (hnet12 : t1 ≠ t2)
    (hf0 : func.locals.get (ln 0) = some .Bool)
    (hf1 : func.locals.get (ln 1) = some stdThinRawTy)
    (hft1 : func.locals.get t1 = some u64Ty)
    (hft2 : func.locals.get t2 = some stdThinRawTy)
    (hbb0 : func.blocks.get b0 = some ⟨
      [.Validate (.Local (ln 1)) true, .StorageLive t1, .StorageLive t2,
       .Assign (.Local t2) (.Load (.Local (ln 1)))],
      .Call (.Constant (.FnPointer addrName) stdFnPtrTy) func.calling_convention
        [.InPlace (.Local t2)] (.Local t1) (some b1) ub0, .Regular⟩)
    (hbb1 : func.blocks.get b1 = some ⟨
      [.Validate (.Local t1) false, .StorageDead t2,
       .Assign (.Local (ln 0)) (.BinOp (.Rel .Eq) (.Load (.Local t1)) (.Constant (.Int 0) u64Ty)),
       .StorageDead t1], .Return, .Regular⟩)
    (haddr_ptr : env.fn_ptrs.get addrName = some addrPtr)
    (haddr_from : (env.fnFromPtr (.Ptr (addrPtr.widen none))).run = .ret (.ok addrFn))
    (haddr_wf : Function.Wf T addrFn env.prog) (haddr_vsz : addrFn.localsValidSize T = true)
    (haddr_conv : func.calling_convention = addrFn.calling_convention)
    (haddr_ret : addrFn.locals.get addrFn.ret = some u64Ty)
    (haddr_args : addrFn.args = [ln 1]) (haddr_a1 : addrFn.locals.get (ln 1) = some stdThinRawTy) :
    live_fn_spec env TermPost addrFn
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Int thin_ptr.addr⌝)) ⊢
      live_fn_spec env TermPost func
        (fun args => iprop(⌜args = [(.Ptr (thin_ptr.widen none), stdThinRawTy)] ∧
          SpecInt.inBounds thin_ptr.addr .Unsigned (Target.ptrSize T) = true⌝))
        (fun rv => iprop(⌜rv = .Bool (decide (thin_ptr.addr = 0))⌝)) := by
  have hwf_b : Ty.Wf T env.prog .Bool := (Function.wf_locals_get hwf_fn hf0).1
  have hwf_raw : stdThinRawTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hf1).1
  have hwf_u64 : Ty.Wf T env.prog u64Ty := (Function.wf_locals_get hwf_fn hft1).1
  have hno_raw : stdThinRawTy.hasNoSafePtrs = true := by simp [Ty.hasNoSafePtrs, PtrType.safePointee]
  have hlay_b : Ty.layout? T .Bool = some (.Sized (Size.fromBytesConst 1) Align.ONE) := rfl
  have hlay_raw : stdThinRawTy.layout? T = some (.Sized (Target.ptrSize T) (Target.ptrAlign T)) :=
    std_rawPtr_layout?_none T
  have hlay_u64 : u64Ty.layout? T = some (.Sized ⟨8⟩ ⟨3⟩) := rfl
  have hsz_raw := ty_wf_layout_sized_validSize T env.prog stdThinRawTy _ _ hwf_raw hlay_raw
  have hsz_u64 := ty_wf_layout_sized_validSize T env.prog u64Ty _ _ hwf_u64 hlay_u64
  have hrep0 : u64IntTy.canRepresent 0 = true := by decide
  apply std_live_fn_spec_ctx_intro
  refine std_enter_fn_1 env TermPost func (ln 20) (ln 1) .Bool stdThinRawTy _ _ _ _ _ _
    hargs (by rw [hret]; exact hf0) hf1 (by rw [hret]; exact hret_lt) ha1_lt (by rw [hret]; decide)
    hlay_b hlay_raw ?_
  intro tid callers caller_fr nb ub caller_ret_ptr up fr_locals ret_ptr p1 id0 id1 v1 ty1
    fr hlive hprov0 hprov1 _ _ _ _
  iintro ⟨⟨#Haddr, %hpre⟩, Htok0, Hun0, Htok1, Hp1, Hdst, Hcont⟩
  rcases hpre with ⟨harg, hinb⟩
  simp only [List.cons.injEq, Prod.mk.injEq, _root_.and_true] at harg
  rcases harg with ⟨rfl, rfl⟩
  dsimp only [fr]; rw [hstart]
  rw [hret] at hlive
  have hrl0 : func.locals.get func.ret = some .Bool := by rw [hret]; exact hf0
  std_val_hb hwide hlive hwf_raw Hp1 hno_raw at hbb0, hf1
  std_sl_hl hlive pt1 idt1 hprov_t1 Htok_t1 Hun_t1 at t1 with hbb0, hft1, hsz_u64
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl; { exact hne0t1 }; { exact hne1t1 }
  std_sl_hl hlive pt2 idt2 hprov_t2 Htok_t2 Hun_t2 at t2 with hbb0, hft2, hsz_raw
  · intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl; { exact hnet12.symm }; { exact hne0t2 }; { exact hne1t2 }
  std_load_un_hb hwide hlive Hun_t2 Hp1 Hpt2 with hbb0, hft2, hf1, hwf_raw, hno_raw
  iapply (std_live_wp_call_1 hwide env TermPost tid _ (callers ++ [caller_fr]) _ up _ addrName stdFnPtrTy
    func.calling_convention t2 t1 b1 ub0 addrFn addrPtr pt2 pt1 stdThinRawTy stdThinRawTy u64Ty (ln 1) _ _ _
    hbb0 rfl rfl hft2 (hlive.get (by live_mem)) hwf_raw hno_raw hft1 (hlive.get (by live_mem))
    haddr_ptr haddr_from haddr_wf haddr_vsz haddr_conv haddr_ret std_abi_self_u64 haddr_args haddr_a1
    (std_abi_self_rawPtr .None (Or.inl rfl)))
  inext; isplitl [Hun_t1]; { iexact Hun_t1 }; isplitl [Hpt2]; { iexact Hpt2 }
  isplitr; { ipureintro; exact ⟨rfl, hinb⟩ }; isplitr; { iexact Haddr }
  iintro %rv %hrv #Hvt1 Hpt1 Hpt2_un; subst hrv
  std_val_hb hwide hlive hwf_u64 Hpt1 (by rfl) at hbb1, hft1
  std_sd_un_hb hlive Htok_t2 Hpt2_un at t2 with hbb1, hft2
  have hrel : GlobalEnv.evalRelOp .Eq (compare thin_ptr.addr 0) =
      (.Bool (decide (thin_ptr.addr = 0)), .Bool) := by
    by_cases h0 : thin_ptr.addr = 0
    { simp [h0, GlobalEnv.evalRelOp] }
    { have hne : compare thin_ptr.addr 0 ≠ .eq := by
        intro hc; exact h0 (Int.compare_eq_eq.mp hc)
      cases hcmp : compare thin_ptr.addr 0 <;> simp_all [GlobalEnv.evalRelOp] }
  iapply (std_live_wp_assign_relop_int_zero_uninit hwide)
  { exact hbb1 }; { rfl }; { rfl }; { exact hf0 }; { exact hlive.get (by live_mem) }
  { exact hft1 }; { exact hlive.get (by live_mem) }; { exact hwf_b }; { exact hwf_u64 }; { exact hrep0 }; { exact hrel }
  inext; isplitl [Hun0]; { iexact Hun0 }; isplitl [Hpt1]; { iexact Hpt1 }; iintro Hp0 Hpt1
  std_sd_hb hlive Htok_t1 Hpt1 at t1 with hbb1, hft1
  std_ret1_hb hwide hlive Htok0 Hp0 Htok1 Hp1 Hdst Hcont with hbb1, hrl0, hlay_b, hwf_b, std_abi_self_bool,
    (Value.Ptr (thin_ptr.widen none)), stdThinRawTy, hprov1
  ipureintro; rfl


