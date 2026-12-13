import LLBC.Syntax
import Proofs.MiniRust.Iris.ITreeBase

/-!
# Target-Parametric Bounded Machine Scalars (`Aeneas.Std.ScalarDefs`)

`mathlib`-free Layer-1 bounded machine scalar types (`UScalar`, `IScalar`), 64-bit (`X86_64`)
canonical type aliases (`U8`..`Usize`, `I8`..`Isize`), error/result carrier
(`ScalarError`, `ScalarResult`, `liftScalarResult` into `MiniRust.Iris.termE`), and frozen
checked / wrapping / overflowing / unchecked arithmetic signatures aligned with
`MiniRust.LLBC.{UIntTy, IntTy, IntegerTy, OverflowMode}` and `Aeneas.Std`.
-/

namespace Aeneas.Std

open MiniRust.LLBC

/-! ## 1. Bit-Widths Aligned with `MiniRust.LLBC` -/

/-- Bit-width of an unsigned Rust integer type parameterized by pointer width `ptrBits`. -/
@[reducible] def UIntTy.numBits (ptrBits : Nat) : MiniRust.LLBC.UIntTy → Nat
  | .U8 => 8 | .U16 => 16 | .U32 => 32 | .U64 => 64 | .U128 => 128 | .Usize => ptrBits

/-- Bit-width of a signed Rust integer type parameterized by pointer width `ptrBits`. -/
@[reducible] def IntTy.numBits (ptrBits : Nat) : MiniRust.LLBC.IntTy → Nat
  | .I8 => 8 | .I16 => 16 | .I32 => 32 | .I64 => 64 | .I128 => 128 | .Isize => ptrBits

/-- Bit-width of a Rust integer type parameterized by pointer width `ptrBits`. -/
@[reducible] def IntegerTy.numBits (ptrBits : Nat) : MiniRust.LLBC.IntegerTy → Nat
  | .Signed ty => IntTy.numBits ptrBits ty
  | .Unsigned ty => UIntTy.numBits ptrBits ty

@[simp] theorem UIntTy.numBits_U8 (ptrBits : Nat) : UIntTy.numBits ptrBits .U8 = 8 := rfl
@[simp] theorem UIntTy.numBits_U16 (ptrBits : Nat) : UIntTy.numBits ptrBits .U16 = 16 := rfl
@[simp] theorem UIntTy.numBits_U32 (ptrBits : Nat) : UIntTy.numBits ptrBits .U32 = 32 := rfl
@[simp] theorem UIntTy.numBits_U64 (ptrBits : Nat) : UIntTy.numBits ptrBits .U64 = 64 := rfl
@[simp] theorem UIntTy.numBits_U128 (ptrBits : Nat) : UIntTy.numBits ptrBits .U128 = 128 := rfl
@[simp] theorem UIntTy.numBits_Usize (ptrBits : Nat) : UIntTy.numBits ptrBits .Usize = ptrBits := rfl

@[simp] theorem IntTy.numBits_I8 (ptrBits : Nat) : IntTy.numBits ptrBits .I8 = 8 := rfl
@[simp] theorem IntTy.numBits_I16 (ptrBits : Nat) : IntTy.numBits ptrBits .I16 = 16 := rfl
@[simp] theorem IntTy.numBits_I32 (ptrBits : Nat) : IntTy.numBits ptrBits .I32 = 32 := rfl
@[simp] theorem IntTy.numBits_I64 (ptrBits : Nat) : IntTy.numBits ptrBits .I64 = 64 := rfl
@[simp] theorem IntTy.numBits_I128 (ptrBits : Nat) : IntTy.numBits ptrBits .I128 = 128 := rfl
@[simp] theorem IntTy.numBits_Isize (ptrBits : Nat) : IntTy.numBits ptrBits .Isize = ptrBits := rfl

@[simp] theorem IntegerTy.numBits_Signed (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) :
    IntegerTy.numBits ptrBits (.Signed ty) = IntTy.numBits ptrBits ty := rfl
@[simp] theorem IntegerTy.numBits_Unsigned (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) :
    IntegerTy.numBits ptrBits (.Unsigned ty) = UIntTy.numBits ptrBits ty := rfl

theorem UIntTy.numBits_pos {ptrBits : Nat} (h : 0 < ptrBits) (ty : MiniRust.LLBC.UIntTy) :
    0 < UIntTy.numBits ptrBits ty := by
  cases ty <;> first | exact h | simp [UIntTy.numBits]

theorem IntTy.numBits_pos {ptrBits : Nat} (h : 0 < ptrBits) (ty : MiniRust.LLBC.IntTy) :
    0 < IntTy.numBits ptrBits ty := by
  cases ty <;> first | exact h | simp [IntTy.numBits]

theorem IntegerTy.numBits_pos {ptrBits : Nat} (h : 0 < ptrBits) (ty : MiniRust.LLBC.IntegerTy) :
    0 < IntegerTy.numBits ptrBits ty := by
  cases ty with
  | Signed ity => exact IntTy.numBits_pos h ity
  | Unsigned uty => exact UIntTy.numBits_pos h uty

@[simp] theorem UIntTy.numBits_64_pos (ty : MiniRust.LLBC.UIntTy) : 0 < UIntTy.numBits 64 ty :=
  UIntTy.numBits_pos (by decide) ty
@[simp] theorem IntTy.numBits_64_pos (ty : MiniRust.LLBC.IntTy) : 0 < IntTy.numBits 64 ty :=
  IntTy.numBits_pos (by decide) ty

theorem IntegerTy.numBits_eq_byteSize_mul_eight (ptrSize : Nat) (ty : MiniRust.LLBC.IntegerTy) :
    IntegerTy.numBits (ptrSize * 8) ty = ty.byteSize ptrSize * 8 := by
  cases ty with
  | Signed ity => cases ity <;> rfl
  | Unsigned uty => cases uty <;> rfl

/-! ## 2. `BitVec`-Backed `UScalar` and `IScalar` Structures -/

/-- Unsigned machine integer backed by a `BitVec` of width `UIntTy.numBits ptrBits ty`. -/
structure UScalar (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) where
  bv : BitVec (UIntTy.numBits ptrBits ty)
  deriving Repr, DecidableEq

/-- Signed machine integer backed by a `BitVec` of width `IntTy.numBits ptrBits ty`. -/
structure IScalar (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) where
  bv : BitVec (IntTy.numBits ptrBits ty)
  deriving Repr, DecidableEq

/-- Mathematical natural-number value of a `UScalar`. -/
def UScalar.toNat {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) : Nat :=
  u.bv.toNat

/-- Mathematical integer value of a `UScalar` (`u.bv.toNat : Int`). -/
def UScalar.val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) : Int :=
  Int.ofNat u.bv.toNat

/-- Mathematical integer value of an `IScalar` (`i.bv.toInt`). -/
def IScalar.val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) : Int :=
  i.bv.toInt

/-- Non-negative `Nat` truncation of an `IScalar` (`i.val.toNat`). -/
def IScalar.toNat {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) : Nat :=
  i.val.toNat

theorem UScalar.val_eq_toNat {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) :
    u.val = Int.ofNat u.toNat := rfl
@[simp] theorem UScalar.bv_toNat {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (u : UScalar ptrBits ty) : Int.ofNat u.bv.toNat = u.val := rfl
@[simp] theorem IScalar.bv_toInt {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (i : IScalar ptrBits ty) : i.bv.toInt = i.val := rfl

instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Inhabited (UScalar ptrBits ty) := ⟨⟨0⟩⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Inhabited (IScalar ptrBits ty) := ⟨⟨0⟩⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : ToString (UScalar ptrBits ty) := ⟨fun x => toString x.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : ToString (IScalar ptrBits ty) := ⟨fun x => toString x.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : BEq (UScalar ptrBits ty) := ⟨fun a b => a.bv == b.bv⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : BEq (IScalar ptrBits ty) := ⟨fun a b => a.bv == b.bv⟩

instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : LawfulBEq (UScalar ptrBits ty) where
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg UScalar.mk (beq_iff_eq.mp h)
  rfl {a} := by cases a; simp [BEq.beq]

instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : LawfulBEq (IScalar ptrBits ty) where
  eq_of_beq {a b} h := by cases a; cases b; exact congrArg IScalar.mk (beq_iff_eq.mp h)
  rfl {a} := by cases a; simp [BEq.beq]

instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : LT (UScalar ptrBits ty) := ⟨fun a b => a.val < b.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : LE (UScalar ptrBits ty) := ⟨fun a b => a.val ≤ b.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : LT (IScalar ptrBits ty) := ⟨fun a b => a.val < b.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : LE (IScalar ptrBits ty) := ⟨fun a b => a.val ≤ b.val⟩
instance {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.val < b.val))
instance {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val ≤ b.val))
instance {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.val < b.val))
instance {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val ≤ b.val))
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Ord (UScalar ptrBits ty) := ⟨fun a b => compare a.val b.val⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Ord (IScalar ptrBits ty) := ⟨fun a b => compare a.val b.val⟩

@[ext] theorem UScalar.ext {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} {a b : UScalar ptrBits ty} (h : a.bv = b.bv) :
    a = b := by cases a; cases b; cases h; rfl
@[ext] theorem IScalar.ext {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} {a b : IScalar ptrBits ty} (h : a.bv = b.bv) :
    a = b := by cases a; cases b; cases h; rfl

theorem UScalar.eq_iff_bv_eq {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a = b ↔ a.bv = b.bv := ⟨fun h => h ▸ rfl, UScalar.ext⟩
theorem IScalar.eq_iff_bv_eq {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a = b ↔ a.bv = b.bv := ⟨fun h => h ▸ rfl, IScalar.ext⟩
theorem UScalar.eq_iff_val_eq {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.ext (BitVec.eq_of_toNat_eq (Int.ofNat.inj h))⟩
theorem IScalar.eq_iff_val_eq {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => IScalar.ext (BitVec.eq_of_toInt_eq h)⟩

@[simp] theorem UScalar.lt_iff {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a < b ↔ a.val < b.val := Iff.rfl
@[simp] theorem UScalar.le_iff {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[simp] theorem IScalar.lt_iff {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a < b ↔ a.val < b.val := Iff.rfl
@[simp] theorem IScalar.le_iff {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-! ### Bounds, Sizes, Representation Predicates, and Smart Constructors -/

def UScalar.min (_ptrBits : Nat) (_ty : MiniRust.LLBC.UIntTy) : Int := 0
def UScalar.max (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Int := (2 : Int) ^ UIntTy.numBits ptrBits ty - 1
def UScalar.maxNat (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Nat := 2 ^ UIntTy.numBits ptrBits ty - 1
def UScalar.size (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Int := (2 : Int) ^ UIntTy.numBits ptrBits ty
def IScalar.min (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Int := -((2 : Int) ^ (IntTy.numBits ptrBits ty - 1))
def IScalar.max (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Int := (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) - 1
def IScalar.size (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Int := (2 : Int) ^ IntTy.numBits ptrBits ty

theorem UScalar.val_nonneg {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) : 0 ≤ u.val :=
  Int.natCast_nonneg u.bv.toNat
theorem UScalar.toNat_lt {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) :
    u.toNat < 2 ^ UIntTy.numBits ptrBits ty := u.bv.isLt
theorem UScalar.val_lt {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) :
    u.val < (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  simpa [UScalar.val] using Int.ofNat_lt.mpr u.bv.isLt
theorem UScalar.hBounds {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) :
    0 ≤ u.val ∧ u.val < (2 : Int) ^ UIntTy.numBits ptrBits ty := ⟨u.val_nonneg, u.val_lt⟩
theorem UScalar.val_le_max {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (u : UScalar ptrBits ty) :
    0 ≤ u.val ∧ u.val ≤ UScalar.max ptrBits ty := by
  have h := u.hBounds; simp only [UScalar.max]; omega

private theorem bitVec_toInt_bounds (w : Nat) (x : BitVec w) :
    -((2 : Int) ^ (w - 1)) ≤ x.toInt ∧ x.toInt < (2 : Int) ^ (w - 1) := by
  cases w with
  | zero => have hx : x = 0#0 := Subsingleton.elim x 0#0; simp [hx]
  | succ k =>
    have hle := BitVec.le_toInt (x := x); have hlt := BitVec.toInt_lt (x := x)
    simp only [Nat.add_one_sub_one] at hle hlt ⊢; exact ⟨hle, hlt⟩

theorem IScalar.hBounds {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) :
    -((2 : Int) ^ (IntTy.numBits ptrBits ty - 1)) ≤ i.val ∧ i.val < (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) :=
  bitVec_toInt_bounds (IntTy.numBits ptrBits ty) i.bv
theorem IScalar.min_le_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) :
    IScalar.min ptrBits ty ≤ i.val := i.hBounds.1
theorem IScalar.val_lt {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) :
    i.val < (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := i.hBounds.2
theorem IScalar.val_le_max {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) :
    i.val ≤ IScalar.max ptrBits ty := by
  have h := i.hBounds.2; simp only [IScalar.max]; omega
theorem IScalar.bounds {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (i : IScalar ptrBits ty) :
    IScalar.min ptrBits ty ≤ i.val ∧ i.val ≤ IScalar.max ptrBits ty := ⟨i.min_le_val, i.val_le_max⟩
theorem IScalar.min_lt_max (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) :
    IScalar.min ptrBits ty < IScalar.max ptrBits ty := by
  simp only [IScalar.min, IScalar.max]
  have hp : (1 : Int) ≤ (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := by
    exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  omega

/-- Decidable check whether `x : Int` is representable by `UScalar ptrBits ty`. -/
def UScalar.canRepresent (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (x : Int) : Bool :=
  decide (0 ≤ x ∧ x ≤ UScalar.max ptrBits ty)

/-- Decidable check whether `x : Int` is representable by `IScalar ptrBits ty`. -/
def IScalar.canRepresent (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (x : Int) : Bool :=
  decide (0 < IntTy.numBits ptrBits ty ∧ IScalar.min ptrBits ty ≤ x ∧ x ≤ IScalar.max ptrBits ty)

theorem UScalar.canRepresent_iff (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (x : Int) :
    UScalar.canRepresent ptrBits ty x = true ↔ 0 ≤ x ∧ x ≤ UScalar.max ptrBits ty := by
  simp [UScalar.canRepresent]

theorem UScalar.canRepresent_iff_lt (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (x : Int) :
    UScalar.canRepresent ptrBits ty x = true ↔
      0 ≤ x ∧ x < (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  rw [UScalar.canRepresent_iff, UScalar.max]
  constructor <;> intro h <;> omega

theorem IScalar.canRepresent_iff (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (x : Int) :
    IScalar.canRepresent ptrBits ty x = true ↔
      0 < IntTy.numBits ptrBits ty ∧ IScalar.min ptrBits ty ≤ x ∧ x ≤ IScalar.max ptrBits ty := by
  simp [IScalar.canRepresent]

theorem IScalar.canRepresent_iff_of_pos {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (x : Int) :
    IScalar.canRepresent ptrBits ty x = true ↔
      IScalar.min ptrBits ty ≤ x ∧ x ≤ IScalar.max ptrBits ty := by
  simp [IScalar.canRepresent, hw]

theorem UScalar.canRepresent_val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (u : UScalar ptrBits ty) : UScalar.canRepresent ptrBits ty u.val = true :=
  (UScalar.canRepresent_iff ptrBits ty u.val).mpr u.val_le_max

theorem IScalar.canRepresent_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (i : IScalar ptrBits ty) :
    IScalar.canRepresent ptrBits ty i.val = true :=
  (IScalar.canRepresent_iff_of_pos hw i.val).mpr i.bounds

/-- Construct a `UScalar ptrBits ty` from a bounded proof `n < 2 ^ numBits`. -/
def UScalar.ofNatCore {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (n : Nat) (h : n < 2 ^ UIntTy.numBits ptrBits ty) : UScalar ptrBits ty :=
  ⟨⟨n, h⟩⟩

@[simp] theorem UScalar.ofNatCore_val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (n : Nat) (h : n < 2 ^ UIntTy.numBits ptrBits ty) :
    (UScalar.ofNatCore n h).val = Int.ofNat n := rfl

/-- Construct a `UScalar ptrBits ty` from `n : Nat` if representable. -/
def UScalar.ofNat? (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (n : Nat) :
    Option (UScalar ptrBits ty) :=
  if h : n < 2 ^ UIntTy.numBits ptrBits ty then some (UScalar.ofNatCore n h) else none

/-- Construct a `UScalar ptrBits ty` from `x : Int` if representable. -/
def UScalar.ofInt? (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (x : Int) :
    Option (UScalar ptrBits ty) :=
  if UScalar.canRepresent ptrBits ty x then
    some ⟨BitVec.ofNat (UIntTy.numBits ptrBits ty) x.toNat⟩
  else none

/-- Construct an `IScalar ptrBits ty` from `x : Int` if representable. -/
def IScalar.ofInt? (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (x : Int) :
    Option (IScalar ptrBits ty) :=
  if IScalar.canRepresent ptrBits ty x then
    some ⟨BitVec.ofInt (IntTy.numBits ptrBits ty) x⟩
  else none

/-- Construct an `IScalar ptrBits ty` from `n : Nat` if representable. -/
def IScalar.ofNat? (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (n : Nat) :
    Option (IScalar ptrBits ty) :=
  IScalar.ofInt? ptrBits ty (Int.ofNat n)

theorem UScalar.ofNat?_eq_some_iff {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (n : Nat) (u : UScalar ptrBits ty) :
    UScalar.ofNat? ptrBits ty n = some u ↔
      n < 2 ^ UIntTy.numBits ptrBits ty ∧ u.toNat = n := by
  unfold UScalar.ofNat?
  split
  · rename_i h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨h, rfl⟩
    · rintro ⟨_, hval⟩; exact UScalar.ext (BitVec.eq_of_toNat_eq hval.symm)
  · rename_i h; simp [h]

theorem UScalar.ofNat?_val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    {n : Nat} {u : UScalar ptrBits ty}
    (h : UScalar.ofNat? ptrBits ty n = some u) : u.val = Int.ofNat n := by
  obtain ⟨_, hnat⟩ := (UScalar.ofNat?_eq_some_iff n u).mp h
  simpa [UScalar.val_eq_toNat] using congrArg Int.ofNat hnat

private theorem int_ofNat_pow_two (w : Nat) : Int.ofNat (2 ^ w) = (2 : Int) ^ w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ]
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at ih ⊢
    rw [ih, Int.pow_succ]
    rfl

theorem UScalar.ofInt?_eq_some_iff {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (x : Int) (u : UScalar ptrBits ty) :
    UScalar.ofInt? ptrBits ty x = some u ↔
      UScalar.canRepresent ptrBits ty x = true ∧ u.val = x := by
  unfold UScalar.ofInt?
  cases hrep : UScalar.canRepresent ptrBits ty x
  · simp
  · simp only [↓reduceIte, Option.some.injEq]
    have hbounds := (UScalar.canRepresent_iff_lt ptrBits ty x).mp hrep
    have hxnat : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hbounds.1
    have hlt : x.toNat < 2 ^ UIntTy.numBits ptrBits ty := by
      have h2 : Int.ofNat x.toNat < Int.ofNat (2 ^ UIntTy.numBits ptrBits ty) := by
        rw [hxnat, int_ofNat_pow_two]
        exact hbounds.2
      exact Int.ofNat_lt.mp h2
    have hval :
        (⟨BitVec.ofNat (UIntTy.numBits ptrBits ty) x.toNat⟩ : UScalar ptrBits ty).val = x := by
      simp only [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hxnat]
    constructor
    · intro heq; subst heq; exact ⟨trivial, hval⟩
    · intro ⟨_, hu⟩; exact (UScalar.eq_iff_val_eq _ _).mpr (hval.trans hu.symm)

theorem UScalar.ofInt?_val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    {x : Int} {u : UScalar ptrBits ty}
    (h : UScalar.ofInt? ptrBits ty x = some u) : u.val = x :=
  ((UScalar.ofInt?_eq_some_iff x u).mp h).2

private theorem bitVec_toInt_ofInt_eq {w : Nat} (hw : 0 < w) {x : Int}
    (hlo : -((2 : Int) ^ (w - 1)) ≤ x) (hhi : x < (2 : Int) ^ (w - 1)) :
    (BitVec.ofInt w x).toInt = x := by
  have hw_eq : w = (w - 1) + 1 := by omega
  have hpow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    conv => lhs; rw [hw_eq]
    rw [Int.pow_succ, Int.mul_comm]
  have hpow_pos : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
  have hhalf : ((2 : Int) ^ w + 1) / 2 = (2 : Int) ^ (w - 1) := by rw [hpow]; omega
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  change (if x % Int.ofNat (2 ^ w) < (Int.ofNat (2 ^ w) + 1) / 2 then
      x % Int.ofNat (2 ^ w) else x % Int.ofNat (2 ^ w) - Int.ofNat (2 ^ w)) = x
  rw [int_ofNat_pow_two]
  by_cases hnonneg : 0 ≤ x
  · have hmod_eq : x % (2 : Int) ^ w = x := Int.emod_eq_of_lt hnonneg (by omega)
    rw [hmod_eq, hhalf]
    have hnot : ¬ (2 : Int) ^ (w - 1) ≤ x := by omega
    simp [hnot]
  · have hx_add : 0 ≤ x + (2 : Int) ^ w := by omega
    have hx_add_lt : x + (2 : Int) ^ w < (2 : Int) ^ w := by omega
    have hmod_eq : x % (2 : Int) ^ w = x + (2 : Int) ^ w := by
      rw [← Int.add_emod_right x ((2 : Int) ^ w), Int.emod_eq_of_lt hx_add hx_add_lt]
    rw [hmod_eq, hhalf]
    split <;> omega

theorem IScalar.ofInt?_eq_some_iff {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (x : Int) (i : IScalar ptrBits ty) :
    IScalar.ofInt? ptrBits ty x = some i ↔
      IScalar.canRepresent ptrBits ty x = true ∧ i.val = x := by
  unfold IScalar.ofInt?
  cases hrep : IScalar.canRepresent ptrBits ty x
  · simp
  · simp only [↓reduceIte, Option.some.injEq]
    obtain ⟨hw, hmin, hmax⟩ := (IScalar.canRepresent_iff ptrBits ty x).mp hrep
    have hlt : x < (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := by
      simp only [IScalar.max] at hmax; omega
    have hval : (⟨BitVec.ofInt (IntTy.numBits ptrBits ty) x⟩ : IScalar ptrBits ty).val = x := by
      simpa [IScalar.val] using bitVec_toInt_ofInt_eq hw hmin hlt
    constructor
    · intro heq; subst heq; exact ⟨trivial, hval⟩
    · intro ⟨_, hi⟩; exact (IScalar.eq_iff_val_eq _ _).mpr (hval.trans hi.symm)

/-- Construct an `IScalar ptrBits ty` from a bounded proof `min ≤ x ∧ x ≤ max` (requires `0 < w`). -/
def IScalar.ofIntCore {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (x : Int) (_hw : 0 < IntTy.numBits ptrBits ty)
    (_h : IScalar.min ptrBits ty ≤ x ∧ x ≤ IScalar.max ptrBits ty) : IScalar ptrBits ty :=
  ⟨BitVec.ofInt (IntTy.numBits ptrBits ty) x⟩

@[simp] theorem IScalar.ofIntCore_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (x : Int) (hw : 0 < IntTy.numBits ptrBits ty)
    (h : IScalar.min ptrBits ty ≤ x ∧ x ≤ IScalar.max ptrBits ty) :
    (IScalar.ofIntCore x hw h).val = x := by
  have hlt : x < (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := by
    simp only [IScalar.max] at h; omega
  simpa [IScalar.ofIntCore, IScalar.val] using bitVec_toInt_ofInt_eq hw h.1 hlt

theorem IScalar.ofInt?_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    {x : Int} {i : IScalar ptrBits ty} (h : IScalar.ofInt? ptrBits ty x = some i) : i.val = x :=
  ((IScalar.ofInt?_eq_some_iff x i).mp h).2

theorem IScalar.ofNat?_eq_some_iff {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (n : Nat) (i : IScalar ptrBits ty) :
    IScalar.ofNat? ptrBits ty n = some i ↔
      IScalar.canRepresent ptrBits ty (Int.ofNat n) = true ∧ i.val = Int.ofNat n :=
  IScalar.ofInt?_eq_some_iff (Int.ofNat n) i

theorem IScalar.ofNat?_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    {n : Nat} {i : IScalar ptrBits ty} (h : IScalar.ofNat? ptrBits ty n = some i) : i.val = Int.ofNat n :=
  IScalar.ofInt?_val h

def UScalar.zero {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} : UScalar ptrBits ty := ⟨0⟩
def UScalar.one {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} : UScalar ptrBits ty := ⟨1⟩
def IScalar.zero {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} : IScalar ptrBits ty := ⟨0⟩
def IScalar.one {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} : IScalar ptrBits ty := ⟨1⟩
def IScalar.minVal (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : IScalar ptrBits ty :=
  ⟨BitVec.intMin (IntTy.numBits ptrBits ty)⟩
def IScalar.maxVal (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : IScalar ptrBits ty :=
  ⟨BitVec.intMax (IntTy.numBits ptrBits ty)⟩
def UScalar.maxVal (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : UScalar ptrBits ty :=
  ⟨BitVec.allOnes (UIntTy.numBits ptrBits ty)⟩

@[simp] theorem UScalar.zero_val {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} :
    (UScalar.zero (ptrBits := ptrBits) (ty := ty)).val = 0 := by simp [UScalar.zero, UScalar.val]
@[simp] theorem IScalar.zero_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} :
    (IScalar.zero (ptrBits := ptrBits) (ty := ty)).val = 0 := by simp [IScalar.zero, IScalar.val]

/-! ## 3. Canonical 64-Bit Type Aliases (`X86_64`) -/

abbrev U8    := UScalar 64 .U8
abbrev U16   := UScalar 64 .U16
abbrev U32   := UScalar 64 .U32
abbrev U64   := UScalar 64 .U64
abbrev U128  := UScalar 64 .U128
abbrev Usize := UScalar 64 .Usize

abbrev I8    := IScalar 64 .I8
abbrev I16   := IScalar 64 .I16
abbrev I32   := IScalar 64 .I32
abbrev I64   := IScalar 64 .I64
abbrev I128  := IScalar 64 .I128
abbrev Isize := IScalar 64 .Isize

@[simp] theorem U8.max_eq : UScalar.max 64 .U8 = 255 := by decide
@[simp] theorem U16.max_eq : UScalar.max 64 .U16 = 65535 := by decide
@[simp] theorem U32.max_eq : UScalar.max 64 .U32 = 4294967295 := by decide
@[simp] theorem U64.max_eq : UScalar.max 64 .U64 = 18446744073709551615 := by decide
@[simp] theorem U128.max_eq : UScalar.max 64 .U128 = 340282366920938463463374607431768211455 := by
  rw [UScalar.max]; simp [UIntTy.numBits]
@[simp] theorem Usize.max_eq : UScalar.max 64 .Usize = 18446744073709551615 := by decide

@[simp] theorem I8.min_eq : IScalar.min 64 .I8 = -128 := by decide
@[simp] theorem I8.max_eq : IScalar.max 64 .I8 = 127 := by decide
@[simp] theorem I16.min_eq : IScalar.min 64 .I16 = -32768 := by decide
@[simp] theorem I16.max_eq : IScalar.max 64 .I16 = 32767 := by decide
@[simp] theorem I32.min_eq : IScalar.min 64 .I32 = -2147483648 := by decide
@[simp] theorem I32.max_eq : IScalar.max 64 .I32 = 2147483647 := by decide
@[simp] theorem I64.min_eq : IScalar.min 64 .I64 = -9223372036854775808 := by decide
@[simp] theorem I64.max_eq : IScalar.max 64 .I64 = 9223372036854775807 := by decide
@[simp] theorem I128.min_eq : IScalar.min 64 .I128 = -170141183460469231731687303715884105728 := by
  rw [IScalar.min]; simp [IntTy.numBits]
@[simp] theorem I128.max_eq : IScalar.max 64 .I128 = 170141183460469231731687303715884105727 := by
  rw [IScalar.max]; simp [IntTy.numBits]
@[simp] theorem Isize.min_eq : IScalar.min 64 .Isize = -9223372036854775808 := by decide
@[simp] theorem Isize.max_eq : IScalar.max 64 .Isize = 9223372036854775807 := by decide

/-! ## 4. `ScalarError`, `ScalarResult`, and `liftScalarResult` -/

/-- Errors produced by bounded machine-scalar operations. -/
inductive ScalarError where
  | integerOverflow
  | divisionByZero
  | outOfBounds
  | panic
  | undef
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Pure error-monad result for bounded machine-scalar operations. -/
abbrev ScalarResult (α : Type) := Except ScalarError α

/-- Convert an `Option` to `ScalarResult` using error `e` on `none`. -/
def ScalarResult.ofOption {α : Type} (e : ScalarError) : Option α → ScalarResult α
  | some a => .ok a
  | none => .error e

/-- Downgrade any `ScalarError` into `.undef` (for `OverflowMode.UB` operations). -/
def ScalarResult.toUb {α : Type} : ScalarResult α → ScalarResult α
  | .ok a => .ok a
  | .error _ => .error .undef

/-- Lift a `ScalarResult α` into any coinductive `ITree` containing `MiniRust.Iris.termE`.
    `.undef` lifts to UB (`TermE.term (.Ub "Aeneas undef")`), while panicking errors lift
    to `TermE.term .Abort` (`D6`). -/
def liftScalarResult {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E] {α : Type} :
    ScalarResult α → _root_.ITree.ITree E α
  | .ok a => pure a
  | .error .undef => MiniRust.Iris.TermE.term (.Ub "Aeneas undef")
  | .error .integerOverflow
  | .error .divisionByZero
  | .error .outOfBounds
  | .error .panic => MiniRust.Iris.TermE.term .Abort

@[simp] theorem liftScalarResult_ok {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E]
    {α : Type} (a : α) :
    (liftScalarResult (.ok a) : _root_.ITree.ITree E α) = pure a := rfl
@[simp] theorem liftScalarResult_undef {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E]
    {α : Type} :
    (liftScalarResult (.error .undef) : _root_.ITree.ITree E α) =
      MiniRust.Iris.TermE.term (.Ub "Aeneas undef") := rfl
@[simp] theorem liftScalarResult_integerOverflow {E : _root_.ITree.Effect.{0}}
    [MiniRust.Iris.termE -< E] {α : Type} :
    (liftScalarResult (.error .integerOverflow) : _root_.ITree.ITree E α) =
      MiniRust.Iris.TermE.term .Abort := rfl
@[simp] theorem liftScalarResult_divisionByZero {E : _root_.ITree.Effect.{0}}
    [MiniRust.Iris.termE -< E] {α : Type} :
    (liftScalarResult (.error .divisionByZero) : _root_.ITree.ITree E α) =
      MiniRust.Iris.TermE.term .Abort := rfl
@[simp] theorem liftScalarResult_outOfBounds {E : _root_.ITree.Effect.{0}}
    [MiniRust.Iris.termE -< E] {α : Type} :
    (liftScalarResult (.error .outOfBounds) : _root_.ITree.ITree E α) =
      MiniRust.Iris.TermE.term .Abort := rfl
@[simp] theorem liftScalarResult_panic {E : _root_.ITree.Effect.{0}}
    [MiniRust.Iris.termE -< E] {α : Type} :
    (liftScalarResult (.error .panic) : _root_.ITree.ITree E α) =
      MiniRust.Iris.TermE.term .Abort := rfl

theorem liftScalarResult_bind {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E]
    {α β : Type} (r : ScalarResult α) (k : α → ScalarResult β) :
    (liftScalarResult (r >>= k) : _root_.ITree.ITree E β) =
      liftScalarResult r >>= fun a => liftScalarResult (k a) := by
  cases r with
  | ok a =>
    change liftScalarResult (k a) = (pure a : _root_.ITree.ITree E α) >>= fun a => liftScalarResult (k a)
    exact (LawfulMonad.pure_bind a (fun a => liftScalarResult (k a))).symm
  | error e =>
    cases e <;>
      first
      | exact (MiniRust.Iris.TermE.term_bind (.Ub "Aeneas undef") _).symm
      | exact (MiniRust.Iris.TermE.term_bind .Abort _).symm

/-! ## 5. Checked, Wrapping, Overflowing, Unchecked, and Mode-Dispatched Arithmetic -/

section UnsignedOps

variable {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}

def UScalar.add (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (UScalar.ofInt? ptrBits ty (lhs.val + rhs.val))
def UScalar.sub (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (UScalar.ofInt? ptrBits ty (lhs.val - rhs.val))
def UScalar.mul (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (UScalar.ofInt? ptrBits ty (lhs.val * rhs.val))
def UScalar.div (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  if rhs.val == 0 then .error .divisionByZero else .ok ⟨BitVec.udiv lhs.bv rhs.bv⟩
def UScalar.rem (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  if rhs.val == 0 then .error .divisionByZero else .ok ⟨BitVec.umod lhs.bv rhs.bv⟩
def UScalar.neg (x : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  if x.val == 0 then .ok x else .error .integerOverflow
def UScalar.shl (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) :=
  if rhs < UIntTy.numBits ptrBits ty then .ok ⟨lhs.bv.shiftLeft rhs⟩ else .error .integerOverflow
def UScalar.shlInt (lhs : UScalar ptrBits ty) (rhs : Int) : ScalarResult (UScalar ptrBits ty) :=
  if 0 ≤ rhs && rhs < Int.ofNat (UIntTy.numBits ptrBits ty) then
    .ok ⟨lhs.bv.shiftLeft rhs.toNat⟩
  else .error .integerOverflow
def UScalar.shr (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) :=
  if rhs < UIntTy.numBits ptrBits ty then .ok ⟨lhs.bv.ushiftRight rhs⟩ else .error .integerOverflow
def UScalar.shrInt (lhs : UScalar ptrBits ty) (rhs : Int) : ScalarResult (UScalar ptrBits ty) :=
  if 0 ≤ rhs && rhs < Int.ofNat (UIntTy.numBits ptrBits ty) then
    .ok ⟨lhs.bv.ushiftRight rhs.toNat⟩
  else .error .integerOverflow

def UScalar.addWrap (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv + rhs.bv⟩
def UScalar.subWrap (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv - rhs.bv⟩
def UScalar.mulWrap (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv * rhs.bv⟩
def UScalar.negWrap (x : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨-x.bv⟩

/-- Wrapping unsigned division (`OverflowMode.Wrap` / `Div .Wrap`): returns `.error .undef`
    (lifting to `TermE.term (.Ub ...)`) on `rhs == 0` (`P1-8`). -/
def UScalar.divWrap (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  if rhs.val == 0 then .error .undef else .ok ⟨BitVec.udiv lhs.bv rhs.bv⟩

/-- Wrapping unsigned remainder (`OverflowMode.Wrap` / `Rem .Wrap`): returns `.error .undef`
    (lifting to `TermE.term (.Ub ...)`) on `rhs == 0` (`P1-8`). -/
def UScalar.remWrap (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  if rhs.val == 0 then .error .undef else .ok ⟨BitVec.umod lhs.bv rhs.bv⟩

def UScalar.shlWrap (lhs : UScalar ptrBits ty) (rhs : Nat) : UScalar ptrBits ty :=
  ⟨lhs.bv.shiftLeft (rhs % UIntTy.numBits ptrBits ty)⟩
def UScalar.shlWrapInt (lhs : UScalar ptrBits ty) (rhs : Int) : UScalar ptrBits ty :=
  let w := UIntTy.numBits ptrBits ty
  if w == 0 then lhs else ⟨lhs.bv.shiftLeft (Int.emod rhs (Int.ofNat w)).toNat⟩
def UScalar.shrWrap (lhs : UScalar ptrBits ty) (rhs : Nat) : UScalar ptrBits ty :=
  ⟨lhs.bv.ushiftRight (rhs % UIntTy.numBits ptrBits ty)⟩
def UScalar.shrWrapInt (lhs : UScalar ptrBits ty) (rhs : Int) : UScalar ptrBits ty :=
  let w := UIntTy.numBits ptrBits ty
  if w == 0 then lhs else ⟨lhs.bv.ushiftRight (Int.emod rhs (Int.ofNat w)).toNat⟩

def UScalar.overflowingAdd (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty × Bool :=
  (⟨lhs.bv + rhs.bv⟩, BitVec.uaddOverflow lhs.bv rhs.bv)
def UScalar.overflowingSub (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty × Bool :=
  (⟨lhs.bv - rhs.bv⟩, BitVec.usubOverflow lhs.bv rhs.bv)
def UScalar.overflowingMul (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty × Bool :=
  (⟨lhs.bv * rhs.bv⟩, BitVec.umulOverflow lhs.bv rhs.bv)
def UScalar.overflowingNeg (x : UScalar ptrBits ty) : UScalar ptrBits ty × Bool :=
  (⟨-x.bv⟩, x.val != 0)
def UScalar.overflowingDiv (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty × Bool) :=
  if rhs.val == 0 then .error .divisionByZero else .ok (⟨BitVec.udiv lhs.bv rhs.bv⟩, false)
def UScalar.overflowingRem (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty × Bool) :=
  if rhs.val == 0 then .error .divisionByZero else .ok (⟨BitVec.umod lhs.bv rhs.bv⟩, false)
def UScalar.overflowingShl (lhs : UScalar ptrBits ty) (rhs : Nat) : UScalar ptrBits ty × Bool :=
  (lhs.shlWrap rhs, !(rhs < UIntTy.numBits ptrBits ty))
def UScalar.overflowingShr (lhs : UScalar ptrBits ty) (rhs : Nat) : UScalar ptrBits ty × Bool :=
  (lhs.shrWrap rhs, !(rhs < UIntTy.numBits ptrBits ty))

def UScalar.addUnchecked (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  (UScalar.add lhs rhs).toUb
def UScalar.subUnchecked (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  (UScalar.sub lhs rhs).toUb
def UScalar.mulUnchecked (lhs rhs : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  (UScalar.mul lhs rhs).toUb
def UScalar.negUnchecked (x : UScalar ptrBits ty) : ScalarResult (UScalar ptrBits ty) :=
  (UScalar.neg x).toUb
def UScalar.shlUnchecked (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) := (UScalar.shl lhs rhs).toUb
def UScalar.shlUncheckedInt (lhs : UScalar ptrBits ty) (rhs : Int) : ScalarResult (UScalar ptrBits ty) := (UScalar.shlInt lhs rhs).toUb
def UScalar.shrUnchecked (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) := (UScalar.shr lhs rhs).toUb
def UScalar.shrUncheckedInt (lhs : UScalar ptrBits ty) (rhs : Int) : ScalarResult (UScalar ptrBits ty) := (UScalar.shrInt lhs rhs).toUb

def UScalar.checkedAdd (lhs rhs : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.add lhs rhs).toOption
def UScalar.checkedSub (lhs rhs : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.sub lhs rhs).toOption
def UScalar.checkedMul (lhs rhs : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.mul lhs rhs).toOption
def UScalar.checkedDiv (lhs rhs : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.div lhs rhs).toOption
def UScalar.checkedRem (lhs rhs : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.rem lhs rhs).toOption
def UScalar.checkedNeg (x : UScalar ptrBits ty) : Option (UScalar ptrBits ty) := (UScalar.neg x).toOption
def UScalar.checkedShl (lhs : UScalar ptrBits ty) (rhs : Nat) : Option (UScalar ptrBits ty) := (UScalar.shl lhs rhs).toOption
def UScalar.checkedShr (lhs : UScalar ptrBits ty) (rhs : Nat) : Option (UScalar ptrBits ty) := (UScalar.shr lhs rhs).toOption

def UScalar.addMode (mode : OverflowMode) (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.addWrap lhs rhs) | .Panic => UScalar.add lhs rhs | .UB => UScalar.addUnchecked lhs rhs
def UScalar.subMode (mode : OverflowMode) (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.subWrap lhs rhs) | .Panic => UScalar.sub lhs rhs | .UB => UScalar.subUnchecked lhs rhs
def UScalar.mulMode (mode : OverflowMode) (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.mulWrap lhs rhs) | .Panic => UScalar.mul lhs rhs | .UB => UScalar.mulUnchecked lhs rhs
def UScalar.divMode (mode : OverflowMode) (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap | .UB => UScalar.divWrap lhs rhs | .Panic => UScalar.div lhs rhs
def UScalar.remMode (mode : OverflowMode) (lhs rhs : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap | .UB => UScalar.remWrap lhs rhs | .Panic => UScalar.rem lhs rhs
def UScalar.negMode (mode : OverflowMode) (x : UScalar ptrBits ty) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.negWrap x) | .Panic => UScalar.neg x | .UB => UScalar.negUnchecked x
def UScalar.shlMode (mode : OverflowMode) (lhs : UScalar ptrBits ty) (rhs : Int) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.shlWrapInt lhs rhs) | .Panic => UScalar.shlInt lhs rhs | .UB => UScalar.shlUncheckedInt lhs rhs
def UScalar.shrMode (mode : OverflowMode) (lhs : UScalar ptrBits ty) (rhs : Int) :
    ScalarResult (UScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (UScalar.shrWrapInt lhs rhs) | .Panic => UScalar.shrInt lhs rhs | .UB => UScalar.shrUncheckedInt lhs rhs

def UScalar.bitAnd (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv &&& rhs.bv⟩
def UScalar.bitOr (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv ||| rhs.bv⟩
def UScalar.bitXor (lhs rhs : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨lhs.bv ^^^ rhs.bv⟩
def UScalar.bitNot (x : UScalar ptrBits ty) : UScalar ptrBits ty := ⟨~~~x.bv⟩

instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : HAnd (UScalar ptrBits ty) (UScalar ptrBits ty) (UScalar ptrBits ty) := ⟨UScalar.bitAnd⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : HOr (UScalar ptrBits ty) (UScalar ptrBits ty) (UScalar ptrBits ty) := ⟨UScalar.bitOr⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : HXor (UScalar ptrBits ty) (UScalar ptrBits ty) (UScalar ptrBits ty) := ⟨UScalar.bitXor⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) : Complement (UScalar ptrBits ty) := ⟨UScalar.bitNot⟩

/-- Three-way comparison returning `-1`, `0`, or `1` (matching `BinOp.Cmp`). -/
def UScalar.cmp (lhs rhs : UScalar ptrBits ty) : Int :=
  match compare lhs.val rhs.val with | .lt => -1 | .eq => 0 | .gt => 1

/-- Wrapping integer cast from `UScalar` to `UScalar`. -/
def UScalar.castU (dst : MiniRust.LLBC.UIntTy) (x : UScalar ptrBits ty) : UScalar ptrBits dst :=
  ⟨x.bv.setWidth (UIntTy.numBits ptrBits dst)⟩

/-- Wrapping integer cast from `UScalar` to `IScalar`. -/
def UScalar.castI (dst : MiniRust.LLBC.IntTy) (x : UScalar ptrBits ty) : IScalar ptrBits dst :=
  ⟨x.bv.setWidth (IntTy.numBits ptrBits dst)⟩

end UnsignedOps

section SignedOps

variable {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}

def IScalar.add (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (IScalar.ofInt? ptrBits ty (lhs.val + rhs.val))
def IScalar.sub (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (IScalar.ofInt? ptrBits ty (lhs.val - rhs.val))
def IScalar.mul (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  ScalarResult.ofOption .integerOverflow (IScalar.ofInt? ptrBits ty (lhs.val * rhs.val))
def IScalar.div (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  if rhs.val == 0 then .error .divisionByZero
  else if lhs.val == IScalar.min ptrBits ty && rhs.val == -1 then .error .integerOverflow
  else .ok ⟨BitVec.sdiv lhs.bv rhs.bv⟩
def IScalar.rem (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  if rhs.val == 0 then .error .divisionByZero
  else if lhs.val == IScalar.min ptrBits ty && rhs.val == -1 then .error .integerOverflow
  else .ok ⟨BitVec.srem lhs.bv rhs.bv⟩
def IScalar.neg (x : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  if x.val == IScalar.min ptrBits ty then .error .integerOverflow else .ok ⟨-x.bv⟩
def IScalar.shl (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) :=
  if rhs < IntTy.numBits ptrBits ty then .ok ⟨lhs.bv.shiftLeft rhs⟩ else .error .integerOverflow
def IScalar.shlInt (lhs : IScalar ptrBits ty) (rhs : Int) : ScalarResult (IScalar ptrBits ty) :=
  if 0 ≤ rhs && rhs < Int.ofNat (IntTy.numBits ptrBits ty) then
    .ok ⟨lhs.bv.shiftLeft rhs.toNat⟩
  else .error .integerOverflow
def IScalar.shr (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) :=
  if rhs < IntTy.numBits ptrBits ty then .ok ⟨lhs.bv.sshiftRight rhs⟩ else .error .integerOverflow
def IScalar.shrInt (lhs : IScalar ptrBits ty) (rhs : Int) : ScalarResult (IScalar ptrBits ty) :=
  if 0 ≤ rhs && rhs < Int.ofNat (IntTy.numBits ptrBits ty) then
    .ok ⟨lhs.bv.sshiftRight rhs.toNat⟩
  else .error .integerOverflow

def IScalar.addWrap (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv + rhs.bv⟩
def IScalar.subWrap (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv - rhs.bv⟩
def IScalar.mulWrap (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv * rhs.bv⟩
def IScalar.negWrap (x : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨-x.bv⟩

/-- Wrapping signed division (`OverflowMode.Wrap` / `Div .Wrap`): returns `.error .undef`
    (lifting to `TermE.term (.Ub ...)`) on `rhs == 0` or `lhs == MIN ∧ rhs == -1` (`P1-8`). -/
def IScalar.divWrap (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  if rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) then .error .undef
  else .ok ⟨BitVec.sdiv lhs.bv rhs.bv⟩

/-- Wrapping signed remainder (`OverflowMode.Wrap` / `Rem .Wrap`): returns `.error .undef`
    (lifting to `TermE.term (.Ub ...)`) on `rhs == 0` or `lhs == MIN ∧ rhs == -1` (`P1-8`). -/
def IScalar.remWrap (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  if rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) then .error .undef
  else .ok ⟨BitVec.srem lhs.bv rhs.bv⟩

def IScalar.shlWrap (lhs : IScalar ptrBits ty) (rhs : Nat) : IScalar ptrBits ty :=
  ⟨lhs.bv.shiftLeft (rhs % IntTy.numBits ptrBits ty)⟩
def IScalar.shlWrapInt (lhs : IScalar ptrBits ty) (rhs : Int) : IScalar ptrBits ty :=
  let w := IntTy.numBits ptrBits ty
  if w == 0 then lhs else ⟨lhs.bv.shiftLeft (Int.emod rhs (Int.ofNat w)).toNat⟩
def IScalar.shrWrap (lhs : IScalar ptrBits ty) (rhs : Nat) : IScalar ptrBits ty :=
  ⟨lhs.bv.sshiftRight (rhs % IntTy.numBits ptrBits ty)⟩
def IScalar.shrWrapInt (lhs : IScalar ptrBits ty) (rhs : Int) : IScalar ptrBits ty :=
  let w := IntTy.numBits ptrBits ty
  if w == 0 then lhs else ⟨lhs.bv.sshiftRight (Int.emod rhs (Int.ofNat w)).toNat⟩

def IScalar.overflowingAdd (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty × Bool :=
  (⟨lhs.bv + rhs.bv⟩, BitVec.saddOverflow lhs.bv rhs.bv)
def IScalar.overflowingSub (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty × Bool :=
  (⟨lhs.bv - rhs.bv⟩, BitVec.ssubOverflow lhs.bv rhs.bv)
def IScalar.overflowingMul (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty × Bool :=
  (⟨lhs.bv * rhs.bv⟩, BitVec.smulOverflow lhs.bv rhs.bv)
def IScalar.overflowingNeg (x : IScalar ptrBits ty) : IScalar ptrBits ty × Bool :=
  (⟨-x.bv⟩, x.val == IScalar.min ptrBits ty)
def IScalar.overflowingDiv (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty × Bool) :=
  if rhs.val == 0 then .error .divisionByZero
  else .ok (⟨BitVec.sdiv lhs.bv rhs.bv⟩, BitVec.sdivOverflow lhs.bv rhs.bv)
def IScalar.overflowingRem (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty × Bool) :=
  if rhs.val == 0 then .error .divisionByZero
  else .ok (⟨BitVec.srem lhs.bv rhs.bv⟩, lhs.val == IScalar.min ptrBits ty && rhs.val == -1)
def IScalar.overflowingShl (lhs : IScalar ptrBits ty) (rhs : Nat) : IScalar ptrBits ty × Bool :=
  (lhs.shlWrap rhs, !(rhs < IntTy.numBits ptrBits ty))
def IScalar.overflowingShr (lhs : IScalar ptrBits ty) (rhs : Nat) : IScalar ptrBits ty × Bool :=
  (lhs.shrWrap rhs, !(rhs < IntTy.numBits ptrBits ty))

def IScalar.addUnchecked (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  (IScalar.add lhs rhs).toUb
def IScalar.subUnchecked (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  (IScalar.sub lhs rhs).toUb
def IScalar.mulUnchecked (lhs rhs : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  (IScalar.mul lhs rhs).toUb
def IScalar.negUnchecked (x : IScalar ptrBits ty) : ScalarResult (IScalar ptrBits ty) :=
  (IScalar.neg x).toUb
def IScalar.shlUnchecked (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) := (IScalar.shl lhs rhs).toUb
def IScalar.shlUncheckedInt (lhs : IScalar ptrBits ty) (rhs : Int) : ScalarResult (IScalar ptrBits ty) := (IScalar.shlInt lhs rhs).toUb
def IScalar.shrUnchecked (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) := (IScalar.shr lhs rhs).toUb
def IScalar.shrUncheckedInt (lhs : IScalar ptrBits ty) (rhs : Int) : ScalarResult (IScalar ptrBits ty) := (IScalar.shrInt lhs rhs).toUb

def IScalar.checkedAdd (lhs rhs : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.add lhs rhs).toOption
def IScalar.checkedSub (lhs rhs : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.sub lhs rhs).toOption
def IScalar.checkedMul (lhs rhs : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.mul lhs rhs).toOption
def IScalar.checkedDiv (lhs rhs : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.div lhs rhs).toOption
def IScalar.checkedRem (lhs rhs : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.rem lhs rhs).toOption
def IScalar.checkedNeg (x : IScalar ptrBits ty) : Option (IScalar ptrBits ty) := (IScalar.neg x).toOption
def IScalar.checkedShl (lhs : IScalar ptrBits ty) (rhs : Nat) : Option (IScalar ptrBits ty) := (IScalar.shl lhs rhs).toOption
def IScalar.checkedShr (lhs : IScalar ptrBits ty) (rhs : Nat) : Option (IScalar ptrBits ty) := (IScalar.shr lhs rhs).toOption

def IScalar.addMode (mode : OverflowMode) (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.addWrap lhs rhs) | .Panic => IScalar.add lhs rhs | .UB => IScalar.addUnchecked lhs rhs
def IScalar.subMode (mode : OverflowMode) (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.subWrap lhs rhs) | .Panic => IScalar.sub lhs rhs | .UB => IScalar.subUnchecked lhs rhs
def IScalar.mulMode (mode : OverflowMode) (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.mulWrap lhs rhs) | .Panic => IScalar.mul lhs rhs | .UB => IScalar.mulUnchecked lhs rhs
def IScalar.divMode (mode : OverflowMode) (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap | .UB => IScalar.divWrap lhs rhs | .Panic => IScalar.div lhs rhs
def IScalar.remMode (mode : OverflowMode) (lhs rhs : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap | .UB => IScalar.remWrap lhs rhs | .Panic => IScalar.rem lhs rhs
def IScalar.negMode (mode : OverflowMode) (x : IScalar ptrBits ty) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.negWrap x) | .Panic => IScalar.neg x | .UB => IScalar.negUnchecked x
def IScalar.shlMode (mode : OverflowMode) (lhs : IScalar ptrBits ty) (rhs : Int) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.shlWrapInt lhs rhs) | .Panic => IScalar.shlInt lhs rhs | .UB => IScalar.shlUncheckedInt lhs rhs
def IScalar.shrMode (mode : OverflowMode) (lhs : IScalar ptrBits ty) (rhs : Int) :
    ScalarResult (IScalar ptrBits ty) :=
  match mode with | .Wrap => .ok (IScalar.shrWrapInt lhs rhs) | .Panic => IScalar.shrInt lhs rhs | .UB => IScalar.shrUncheckedInt lhs rhs

def IScalar.bitAnd (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv &&& rhs.bv⟩
def IScalar.bitOr (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv ||| rhs.bv⟩
def IScalar.bitXor (lhs rhs : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨lhs.bv ^^^ rhs.bv⟩
def IScalar.bitNot (x : IScalar ptrBits ty) : IScalar ptrBits ty := ⟨~~~x.bv⟩

instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : HAnd (IScalar ptrBits ty) (IScalar ptrBits ty) (IScalar ptrBits ty) := ⟨IScalar.bitAnd⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : HOr (IScalar ptrBits ty) (IScalar ptrBits ty) (IScalar ptrBits ty) := ⟨IScalar.bitOr⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : HXor (IScalar ptrBits ty) (IScalar ptrBits ty) (IScalar ptrBits ty) := ⟨IScalar.bitXor⟩
instance (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) : Complement (IScalar ptrBits ty) := ⟨IScalar.bitNot⟩

/-- Three-way comparison returning `-1`, `0`, or `1` (matching `BinOp.Cmp`). -/
def IScalar.cmp (lhs rhs : IScalar ptrBits ty) : Int :=
  match compare lhs.val rhs.val with | .lt => -1 | .eq => 0 | .gt => 1

/-- Wrapping integer cast from `IScalar` to `UScalar` (sign-extending when widening). -/
def IScalar.castU (dst : MiniRust.LLBC.UIntTy) (x : IScalar ptrBits ty) : UScalar ptrBits dst :=
  ⟨x.bv.signExtend (UIntTy.numBits ptrBits dst)⟩

/-- Wrapping integer cast from `IScalar` to `IScalar` (sign-extending when widening). -/
def IScalar.castI (dst : MiniRust.LLBC.IntTy) (x : IScalar ptrBits ty) : IScalar ptrBits dst :=
  ⟨x.bv.signExtend (IntTy.numBits ptrBits dst)⟩

end SignedOps

/-! ## 6. Core `divWrap` / `remWrap` & Checked Division/Remainder Lemmas (`P1-8`) -/

@[simp] theorem UScalar.divWrap_zero {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    UScalar.divWrap lhs rhs = .error .undef := by simp [UScalar.divWrap, h]
@[simp] theorem UScalar.remWrap_zero {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    UScalar.remWrap lhs rhs = .error .undef := by simp [UScalar.remWrap, h]
@[simp] theorem IScalar.divWrap_zero {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    IScalar.divWrap lhs rhs = .error .undef := by simp [IScalar.divWrap, h]
@[simp] theorem IScalar.remWrap_zero {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    IScalar.remWrap lhs rhs = .error .undef := by simp [IScalar.remWrap, h]
@[simp] theorem IScalar.divWrap_min_negOne {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    IScalar.divWrap lhs rhs = .error .undef := by simp [IScalar.divWrap, hl, hr]
@[simp] theorem IScalar.remWrap_min_negOne {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    IScalar.remWrap lhs rhs = .error .undef := by simp [IScalar.remWrap, hl, hr]

@[simp] theorem UScalar.div_zero {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    UScalar.div lhs rhs = .error .divisionByZero := by simp [UScalar.div, h]
@[simp] theorem UScalar.rem_zero {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy}
    (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    UScalar.rem lhs rhs = .error .divisionByZero := by simp [UScalar.rem, h]
@[simp] theorem IScalar.div_zero {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    IScalar.div lhs rhs = .error .divisionByZero := by simp [IScalar.div, h]
@[simp] theorem IScalar.rem_zero {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    IScalar.rem lhs rhs = .error .divisionByZero := by simp [IScalar.rem, h]
@[simp] theorem IScalar.div_min_negOne {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    IScalar.div lhs rhs = .error .integerOverflow := by simp [IScalar.div, hl, hr]
@[simp] theorem IScalar.rem_min_negOne {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (lhs rhs : IScalar ptrBits ty) (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    IScalar.rem lhs rhs = .error .integerOverflow := by simp [IScalar.rem, hl, hr]

end Aeneas.Std
