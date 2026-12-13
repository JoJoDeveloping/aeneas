import Proofs.Aeneas.Std.ScalarDefs
import Proofs.Aeneas.ITree.Effects

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Machine Scalar Operations, Casts, and LLBC/MiniRust Evaluator (`Aeneas.Std.ScalarOps`)

Extends `Proofs.Aeneas.Std.ScalarDefs` with full machine scalar operations, casts,
`ITree`-lifted helpers, and soundness/agreement theorems matching MiniRust and Charon LLBC:

1. **`BitVec`, `SpecInt`, & `MiniRust.IntType` Bridge Helpers**: conversions from
   `UIntTy`/`IntTy`/`IntegerTy` to `MiniRust.IntType`, `SpecInt.bringInBounds`
   characterizations, and `BitVec` overflow biconditionals.
2. **Bitwise, Comparison, Negation, and Saturating Operations**:
   - `and`/`or`/`xor`/`not`, `.bv`/`.toNat`/`.val`/`SpecInt.bitNot` lemmas, algebraic laws.
   - `eq`/`ne`/`lt`/`le`/`gt`/`ge`/`cmpOrd`/`cmp` characterizations.
   - `neg`/`negWrap`/`negUnchecked`/`negMode` across `OverflowMode.{Wrap, Panic, UB}`.
   - `addSat`/`subSat` on `UScalar` and `IScalar` with clamping `.val` theorems.
3. **Arithmetic & Shift Characterization Theorems**:
   - Exact `.val` / `.toNat` / error-iff theorems for `add`/`sub`/`mul`/`div`/`rem`
     across `Wrap`, `Panic`, `UB`, and `overflowing*`.
   - `shl`/`shr` across `OverflowMode.{Wrap, Panic, UB}` (checked panics on `shift ≥ numBits`,
     wrapping masks `shift % numBits`, unchecked returns `.error .undef` on `shift ≥ numBits`),
     including `shlModeNat`/`shrModeNat`.
4. **Casts Matching Rust `as` Semantics**:
   - `UScalar ↔ UScalar`, `UScalar ↔ IScalar`, `IScalar ↔ IScalar` (`BitVec.setWidth` /
     `BitVec.signExtend`) with `.bv` / `.val` / widening characterizations.
   - `Bool → UScalar/IScalar` (`Bool.toUScalar`, `Bool.toIScalar`, `Bool.toU8`..`Bool.toIsize`).
   - `Char ↔ U32/U8` (`Char.toUScalar`, `Char.toIScalar`, `Char.toU32`, `Char.toU8`,
     `UScalar.u8ToChar`, `U8.toChar`, `U32.toChar?`, `U32.toCharUnchecked`) with roundtrips.
5. **`ITree`-Lifted Helpers (`liftScalarResult`)**:
   - Bridges to `Aeneas.ITree.panic` and `Aeneas.ITree.ub`, `liftScalarResult_map`,
     and lifted `evalIntBinOpITree` / `evalIntUnOpITree`.
6. **Unified Charon `BinOp` / `UnOp` Evaluator (`evalIntBinOp`, `evalIntUnOp`)**:
   - `IntScalar`, `ScalarVal`, `castScalarVal`, `evalRelBinOp`, `evalIntBinOp`, `evalIntUnOp`
     aligned 1-to-1 with `MiniRust.LLBC.BinOp`, `UnOp`, and `OverflowMode`.
   - Exact `.val` agreement theorems, `divWrap`/`remWrap` `.error .undef` iff theorems,
     and 1-to-1 bridges to `MiniRust.GlobalEnv`.
-/

namespace Aeneas.Std

open MiniRust.LLBC

/-! ## 1. `BitVec`, `SpecInt`, and `MiniRust.IntType` Bridge Helpers -/

section BitVecSpecIntBridge

/-- Convert `MiniRust.LLBC.UIntTy` to `MiniRust.IntType` parameterized by `ptrSize` bytes. -/
@[reducible] def UIntTy.toMiniTy (ptrSize : Nat) (ty : MiniRust.LLBC.UIntTy) : MiniRust.IntType :=
  ⟨.Unsigned, ⟨(IntegerTy.Unsigned ty).byteSize ptrSize⟩⟩

/-- Convert `MiniRust.LLBC.IntTy` to `MiniRust.IntType` parameterized by `ptrSize` bytes. -/
@[reducible] def IntTy.toMiniTy (ptrSize : Nat) (ty : MiniRust.LLBC.IntTy) : MiniRust.IntType :=
  ⟨.Signed, ⟨(IntegerTy.Signed ty).byteSize ptrSize⟩⟩

/-- Convert `MiniRust.LLBC.IntegerTy` to `MiniRust.IntType` parameterized by `ptrSize` bytes. -/
@[reducible] def IntegerTy.toMiniTy (ptrSize : Nat) : MiniRust.LLBC.IntegerTy → MiniRust.IntType
  | .Signed ty => IntTy.toMiniTy ptrSize ty
  | .Unsigned ty => UIntTy.toMiniTy ptrSize ty

@[simp] theorem UIntTy.toMiniTy_bits (ptrSize : Nat) (ty : MiniRust.LLBC.UIntTy) :
    (UIntTy.toMiniTy ptrSize ty).size.bits = Int.ofNat (UIntTy.numBits (ptrSize * 8) ty) := by
  cases ty <;> rfl

@[simp] theorem IntTy.toMiniTy_bits (ptrSize : Nat) (ty : MiniRust.LLBC.IntTy) :
    (IntTy.toMiniTy ptrSize ty).size.bits = Int.ofNat (IntTy.numBits (ptrSize * 8) ty) := by
  cases ty <;> rfl

@[simp] theorem UIntTy.toMiniTy_size_raw_mul_eight (ptrSize : Nat) (ty : MiniRust.LLBC.UIntTy) :
    (UIntTy.toMiniTy ptrSize ty).size.raw * 8 = UIntTy.numBits (ptrSize * 8) ty := by
  cases ty <;> rfl

@[simp] theorem IntTy.toMiniTy_size_raw_mul_eight (ptrSize : Nat) (ty : MiniRust.LLBC.IntTy) :
    (IntTy.toMiniTy ptrSize ty).size.raw * 8 = IntTy.numBits (ptrSize * 8) ty := by
  cases ty <;> rfl

theorem UIntTy.toMiniTy_size_pos {ptrSize : Nat} (h : 0 < ptrSize) (ty : MiniRust.LLBC.UIntTy) :
    0 < (UIntTy.toMiniTy ptrSize ty).size.raw := by
  cases ty
  · exact h
  all_goals (dsimp [UIntTy.toMiniTy, IntegerTy.byteSize]; decide)

theorem IntTy.toMiniTy_size_pos {ptrSize : Nat} (h : 0 < ptrSize) (ty : MiniRust.LLBC.IntTy) :
    0 < (IntTy.toMiniTy ptrSize ty).size.raw := by
  cases ty
  · exact h
  all_goals (dsimp [IntTy.toMiniTy, IntegerTy.byteSize]; decide)

theorem int_ofNat_two_pow (w : Nat) : Int.ofNat (2 ^ w) = (2 : Int) ^ w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.ofNat_eq_natCast, Int.natCast_mul, ← Int.ofNat_eq_natCast, ih,
      Int.pow_succ]
    rfl

theorem two_pow_pos_int (w : Nat) : (0 : Int) < (2 : Int) ^ w :=
  Int.pow_pos (by decide)

theorem specInt_bringInBounds_unsigned_eq (w : Nat) (hw : 0 < w) (x : Int) :
    Specr.SpecInt.bringInBounds x .Unsigned ⟨w⟩ = x % (2 : Int) ^ (w * 8) := by
  have hnz : (⟨w⟩ : Specr.Size).isZero = false := by
    simp [Specr.Size.isZero, Nat.ne_of_gt hw]
  unfold Specr.SpecInt.bringInBounds
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, int_ofNat_two_pow]
  rfl

theorem specInt_bringInBounds_signed_eq (w : Nat) (hw : 0 < w) (x : Int) :
    Specr.SpecInt.bringInBounds x .Signed ⟨w⟩ = (BitVec.ofInt (w * 8) x).toInt := by
  have hnz : (⟨w⟩ : Specr.Size).isZero = false := by
    simp [Specr.Size.isZero, Nat.ne_of_gt hw]
  have hpow : (2 : Int) ^ (w * 8) = 2 * (2 : Int) ^ (w * 8 - 1) := by
    conv => lhs; rw [show w * 8 = (w * 8 - 1) + 1 by omega]
    rw [Int.pow_succ, Int.mul_comm]
  have hhalf : ((2 : Int) ^ (w * 8) + 1) / 2 = (2 : Int) ^ (w * 8 - 1) := by
    rw [hpow]; omega
  unfold Specr.SpecInt.bringInBounds
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  change (if Int.emod x (Int.ofNat (2 ^ (w * 8))) ≥ Int.ofNat (2 ^ (w * 8 - 1)) then
      Int.emod x (Int.ofNat (2 ^ (w * 8))) - Int.ofNat (2 ^ (w * 8))
    else Int.emod x (Int.ofNat (2 ^ (w * 8)))) =
    (if x % Int.ofNat (2 ^ (w * 8)) < (Int.ofNat (2 ^ (w * 8)) + 1) / 2 then
      x % Int.ofNat (2 ^ (w * 8))
    else x % Int.ofNat (2 ^ (w * 8)) - Int.ofNat (2 ^ (w * 8)))
  rw [int_ofNat_two_pow, int_ofNat_two_pow, show Int.emod x ((2 : Int) ^ (w * 8)) =
    x % (2 : Int) ^ (w * 8) from rfl, hhalf]
  split <;> split <;> omega

theorem UIntTy.canRepresent_eq_toMiniTy {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.UIntTy) (x : Int) :
    UScalar.canRepresent (ptrSize * 8) ty x = (UIntTy.toMiniTy ptrSize ty).canRepresent x := by
  have hsz := UIntTy.toMiniTy_size_pos hp ty
  have hnz : (UIntTy.toMiniTy ptrSize ty).size.isZero = false := by
    simp [Specr.Size.isZero, Nat.ne_of_gt hsz]
  have hmpos : (0 : Int) < (2 : Int) ^ UIntTy.numBits (ptrSize * 8) ty := two_pow_pos_int _
  apply Bool.eq_iff_iff.mpr
  rw [UScalar.canRepresent_iff_lt]
  unfold MiniRust.IntType.canRepresent Specr.SpecInt.inBounds
  simp only [hnz, Bool.not_false, Bool.true_and, beq_iff_eq]
  rw [specInt_bringInBounds_unsigned_eq _ hsz, UIntTy.toMiniTy_size_raw_mul_eight]
  constructor
  · intro ⟨hlo, hhi⟩; exact (Int.emod_eq_of_lt hlo hhi).symm
  · intro heq; rw [heq]; exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hmpos⟩

theorem IntTy.canRepresent_eq_toMiniTy {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntTy) (x : Int) :
    IScalar.canRepresent (ptrSize * 8) ty x = (IntTy.toMiniTy ptrSize ty).canRepresent x := by
  have hsz := IntTy.toMiniTy_size_pos hp ty
  have hbw : 0 < IntTy.numBits (ptrSize * 8) ty := IntTy.numBits_pos (by omega) ty
  have hnz : (IntTy.toMiniTy ptrSize ty).size.isZero = false := by
    simp [Specr.Size.isZero, Nat.ne_of_gt hsz]
  apply Bool.eq_iff_iff.mpr
  rw [IScalar.canRepresent_iff_of_pos hbw]
  unfold MiniRust.IntType.canRepresent Specr.SpecInt.inBounds
  simp only [hnz, Bool.not_false, Bool.true_and, beq_iff_eq]
  rw [specInt_bringInBounds_signed_eq _ hsz, IntTy.toMiniTy_size_raw_mul_eight]
  constructor
  · intro ⟨hlo, hhi⟩
    exact (IScalar.ofIntCore_val (ptrBits := ptrSize * 8) (ty := ty) x hbw ⟨hlo, hhi⟩).symm
  · intro heq
    have hbv := (⟨BitVec.ofInt (IntTy.numBits (ptrSize * 8) ty) x⟩ :
      IScalar (ptrSize * 8) ty).bounds
    change IScalar.min (ptrSize * 8) ty ≤ (BitVec.ofInt _ x).toInt ∧
      (BitVec.ofInt _ x).toInt ≤ IScalar.max (ptrSize * 8) ty at hbv
    rw [← heq] at hbv
    exact hbv

theorem UScalar.minVal_val (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) :
    (UScalar.zero (ptrBits := ptrBits) (ty := ty)).val = UScalar.min ptrBits ty := rfl

theorem UScalar.maxVal_toNat (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) :
    (UScalar.maxVal ptrBits ty).toNat = 2 ^ UIntTy.numBits ptrBits ty - 1 := by
  simp [UScalar.maxVal, UScalar.toNat, BitVec.toNat_allOnes]

theorem UScalar.maxVal_val (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) :
    (UScalar.maxVal ptrBits ty).val = UScalar.max ptrBits ty := by
  simp only [UScalar.val, UScalar.maxVal, BitVec.toNat_allOnes, UScalar.max]
  have h1 : 1 ≤ 2 ^ UIntTy.numBits ptrBits ty := Nat.one_le_pow _ 2 (by decide)
  rw [Int.ofNat_eq_natCast, Int.natCast_sub h1, ← Int.ofNat_eq_natCast, int_ofNat_two_pow]
  rfl

theorem IScalar.minVal_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) :
    (IScalar.minVal ptrBits ty).val = IScalar.min ptrBits ty := by
  simp only [IScalar.val, IScalar.minVal, IScalar.min, BitVec.toInt_intMin_of_pos hw]

theorem IScalar.maxVal_val {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy}
    (_hw : 0 < IntTy.numBits ptrBits ty) :
    (IScalar.maxVal ptrBits ty).val = IScalar.max ptrBits ty := by
  simp only [IScalar.val, IScalar.maxVal, IScalar.max, BitVec.toInt_intMax]

theorem bitVec_uaddOverflow_iff {w : Nat} (a b : BitVec w) :
    BitVec.uaddOverflow a b = true ↔ 2 ^ w ≤ a.toNat + b.toNat := by
  unfold BitVec.uaddOverflow; simp

theorem bitVec_usubOverflow_iff {w : Nat} (a b : BitVec w) :
    BitVec.usubOverflow a b = true ↔ a.toNat < b.toNat := by
  unfold BitVec.usubOverflow; simp

theorem bitVec_umulOverflow_iff {w : Nat} (a b : BitVec w) :
    BitVec.umulOverflow a b = true ↔ 2 ^ w ≤ a.toNat * b.toNat := by
  unfold BitVec.umulOverflow; simp

theorem bitVec_saddOverflow_iff {w : Nat} (_hw : 0 < w) (a b : BitVec w) :
    BitVec.saddOverflow a b = true ↔
      ¬ (-((2 : Int) ^ (w - 1)) ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt < (2 : Int) ^ (w - 1)) := by
  unfold BitVec.saddOverflow
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  push_cast
  omega

theorem bitVec_ssubOverflow_iff {w : Nat} (_hw : 0 < w) (a b : BitVec w) :
    BitVec.ssubOverflow a b = true ↔
      ¬ (-((2 : Int) ^ (w - 1)) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < (2 : Int) ^ (w - 1)) := by
  unfold BitVec.ssubOverflow
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  push_cast
  omega

theorem bitVec_smulOverflow_iff {w : Nat} (_hw : 0 < w) (a b : BitVec w) :
    BitVec.smulOverflow a b = true ↔
      ¬ (-((2 : Int) ^ (w - 1)) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < (2 : Int) ^ (w - 1)) := by
  unfold BitVec.smulOverflow
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  push_cast
  omega

private theorem bitVec_toInt_negOne {w : Nat} (hw : 0 < w) :
    (-1#w : BitVec w).toInt = -1 := by
  by_cases hw1 : w = 1
  · subst hw1; decide
  · have hpow : (2 : Int) ^ w ≥ 4 := by
      have h2 : (2 : Int) ^ 2 ≤ (2 : Int) ^ w := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [BitVec.toInt_neg, BitVec.toInt_one (by omega), Int.bmod_def]
    push_cast
    have heq : (-1 : Int) % (2 : Int) ^ w = (2 : Int) ^ w - 1 := by
      rw [← Int.add_emod_right (-1) ((2 : Int) ^ w),
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [heq]
    split <;> omega

theorem bitVec_sdivOverflow_iff {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    BitVec.sdivOverflow a b = true ↔
      a.toInt = -((2 : Int) ^ (w - 1)) ∧ b.toInt = -1 := by
  rw [BitVec.sdivOverflow_eq, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  simp only [hw, true_and]
  constructor
  · rintro ⟨ha, hb⟩
    rw [ha, hb, BitVec.toInt_intMin_of_pos hw, BitVec.toInt_allOnes]
    simp [Nat.ne_of_gt hw]
  · rintro ⟨ha, hb⟩
    constructor
    · apply BitVec.eq_of_toInt_eq
      rw [ha, BitVec.toInt_intMin_of_pos hw]
    · apply BitVec.eq_of_toInt_eq
      rw [hb, BitVec.toInt_allOnes]
      simp [Nat.ne_of_gt hw]

end BitVecSpecIntBridge

/-! ## 2. Bitwise, Comparison, Negation, and Saturating Operations -/

section BitwiseCompNegSatOps

variable {ptrBits : Nat}

@[reducible] def UScalar.and {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar ptrBits ty := UScalar.bitAnd lhs rhs
@[reducible] def UScalar.or {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar ptrBits ty := UScalar.bitOr lhs rhs
@[reducible] def UScalar.xor {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar ptrBits ty := UScalar.bitXor lhs rhs
@[reducible] def UScalar.not {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    UScalar ptrBits ty := UScalar.bitNot x

@[reducible] def IScalar.and {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar ptrBits ty := IScalar.bitAnd lhs rhs
@[reducible] def IScalar.or {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar ptrBits ty := IScalar.bitOr lhs rhs
@[reducible] def IScalar.xor {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar ptrBits ty := IScalar.bitXor lhs rhs
@[reducible] def IScalar.not {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    IScalar ptrBits ty := IScalar.bitNot x

@[simp] theorem UScalar.bitAnd_bv {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a &&& b).bv = a.bv &&& b.bv := rfl
@[simp] theorem UScalar.bitOr_bv {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ||| b).bv = a.bv ||| b.bv := rfl
@[simp] theorem UScalar.bitXor_bv {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ^^^ b).bv = a.bv ^^^ b.bv := rfl
@[simp] theorem UScalar.bitNot_bv {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    (~~~a).bv = ~~~a.bv := rfl

@[simp] theorem IScalar.bitAnd_bv {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    (a &&& b).bv = a.bv &&& b.bv := rfl
@[simp] theorem IScalar.bitOr_bv {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    (a ||| b).bv = a.bv ||| b.bv := rfl
@[simp] theorem IScalar.bitXor_bv {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    (a ^^^ b).bv = a.bv ^^^ b.bv := rfl
@[simp] theorem IScalar.bitNot_bv {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    (~~~a).bv = ~~~a.bv := rfl

@[simp] theorem UScalar.bitAnd_toNat {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a &&& b).toNat = a.toNat &&& b.toNat := by simp [UScalar.toNat, BitVec.toNat_and]
@[simp] theorem UScalar.bitOr_toNat {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ||| b).toNat = a.toNat ||| b.toNat := by simp [UScalar.toNat, BitVec.toNat_or]
@[simp] theorem UScalar.bitXor_toNat {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ^^^ b).toNat = a.toNat ^^^ b.toNat := by simp [UScalar.toNat, BitVec.toNat_xor]
theorem UScalar.bitNot_toNat {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    (~~~a).toNat = 2 ^ UIntTy.numBits ptrBits ty - 1 - a.toNat := by
  simp [UScalar.toNat, BitVec.toNat_not]

theorem UScalar.bitAnd_val {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a &&& b).val = Int.ofNat (a.toNat &&& b.toNat) := by simp [UScalar.val_eq_toNat]
theorem UScalar.bitOr_val {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ||| b).val = Int.ofNat (a.toNat ||| b.toNat) := by simp [UScalar.val_eq_toNat]
theorem UScalar.bitXor_val {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    (a ^^^ b).val = Int.ofNat (a.toNat ^^^ b.toNat) := by simp [UScalar.val_eq_toNat]
theorem UScalar.bitNot_val {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    (~~~a).val = UScalar.max ptrBits ty - a.val := by
  rw [UScalar.val_eq_toNat, UScalar.bitNot_toNat, UScalar.val_eq_toNat, UScalar.max]
  have hlt := a.toNat_lt
  have h1 : 1 ≤ 2 ^ UIntTy.numBits ptrBits ty := Nat.one_le_pow _ 2 (by decide)
  rw [Int.ofNat_eq_natCast, Int.natCast_sub (by omega), Int.natCast_sub h1,
    ← Int.ofNat_eq_natCast, ← Int.ofNat_eq_natCast, int_ofNat_two_pow]
  rfl

theorem IScalar.bitNot_val {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (a : IScalar ptrBits ty) :
    (~~~a).val = -a.val - 1 := by
  have hlt := a.bv.isLt
  have h1 : 1 ≤ 2 ^ IntTy.numBits ptrBits ty := Nat.one_le_pow _ 2 (by decide)
  have hpow : (2 : Int) ^ IntTy.numBits ptrBits ty =
      2 * (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := by
    conv => lhs; rw [show IntTy.numBits ptrBits ty = (IntTy.numBits ptrBits ty - 1) + 1 by omega]
    rw [Int.pow_succ, Int.mul_comm]
  have hhalf : ((2 : Int) ^ IntTy.numBits ptrBits ty + 1) / 2 =
      (2 : Int) ^ (IntTy.numBits ptrBits ty - 1) := by rw [hpow]; omega
  simp only [IScalar.val, IScalar.bitNot_bv, BitVec.toInt_not]
  rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def, Int.bmod_def]
  push_cast
  have hmod1 : (↑a.bv.toNat : Int) % (2 : Int) ^ IntTy.numBits ptrBits ty = ↑a.bv.toNat :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  have hsub_nn : (0 : Int) ≤ (2 : Int) ^ IntTy.numBits ptrBits ty - 1 - ↑a.bv.toNat := by
    have : (↑a.bv.toNat : Int) ≤ (2 : Int) ^ IntTy.numBits ptrBits ty - 1 := by
      have : a.bv.toNat ≤ 2 ^ IntTy.numBits ptrBits ty - 1 := by omega
      exact_mod_cast this
    omega
  have hsub_lt : (2 : Int) ^ IntTy.numBits ptrBits ty - 1 - ↑a.bv.toNat <
      (2 : Int) ^ IntTy.numBits ptrBits ty := by
    have : (0 : Int) ≤ ↑a.bv.toNat := Int.natCast_nonneg _; omega
  have hmod2 : ((2 : Int) ^ IntTy.numBits ptrBits ty - 1 - ↑a.bv.toNat) %
      (2 : Int) ^ IntTy.numBits ptrBits ty =
      (2 : Int) ^ IntTy.numBits ptrBits ty - 1 - ↑a.bv.toNat :=
    Int.emod_eq_of_lt hsub_nn hsub_lt
  rw [hmod1, hmod2, hhalf]
  split <;> split <;> omega

theorem IScalar.bitNot_val_eq_specInt {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (a : IScalar ptrBits ty) :
    (~~~a).val = Specr.SpecInt.bitNot a.val := by
  rw [IScalar.bitNot_val hw]; rfl

theorem UScalar.bitAnd_comm {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a &&& b = b &&& a := UScalar.ext (BitVec.and_comm a.bv b.bv)
theorem UScalar.bitOr_comm {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a ||| b = b ||| a := UScalar.ext (BitVec.or_comm a.bv b.bv)
theorem UScalar.bitXor_comm {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    a ^^^ b = b ^^^ a := UScalar.ext (BitVec.xor_comm a.bv b.bv)
theorem UScalar.bitAnd_assoc {ty : MiniRust.LLBC.UIntTy} (a b c : UScalar ptrBits ty) :
    (a &&& b) &&& c = a &&& (b &&& c) := UScalar.ext (BitVec.and_assoc a.bv b.bv c.bv)
theorem UScalar.bitOr_assoc {ty : MiniRust.LLBC.UIntTy} (a b c : UScalar ptrBits ty) :
    (a ||| b) ||| c = a ||| (b ||| c) := UScalar.ext (BitVec.or_assoc a.bv b.bv c.bv)
theorem UScalar.bitXor_assoc {ty : MiniRust.LLBC.UIntTy} (a b c : UScalar ptrBits ty) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := UScalar.ext (BitVec.xor_assoc a.bv b.bv c.bv)
@[simp] theorem UScalar.bitNot_bitNot {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    ~~~(~~~a) = a := UScalar.ext BitVec.not_not
@[simp] theorem UScalar.bitAnd_zero {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a &&& (UScalar.zero (ptrBits := ptrBits) (ty := ty)) = UScalar.zero := UScalar.ext BitVec.and_zero
@[simp] theorem UScalar.bitOr_zero {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a ||| (UScalar.zero (ptrBits := ptrBits) (ty := ty)) = a := UScalar.ext BitVec.or_zero
@[simp] theorem UScalar.bitXor_zero {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a ^^^ (UScalar.zero (ptrBits := ptrBits) (ty := ty)) = a := UScalar.ext BitVec.xor_zero
@[simp] theorem UScalar.bitXor_self {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a ^^^ a = UScalar.zero := UScalar.ext BitVec.xor_self
@[simp] theorem UScalar.bitAnd_self {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a &&& a = a := UScalar.ext BitVec.and_self
@[simp] theorem UScalar.bitOr_self {ty : MiniRust.LLBC.UIntTy} (a : UScalar ptrBits ty) :
    a ||| a = a := UScalar.ext BitVec.or_self

theorem IScalar.bitAnd_comm {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a &&& b = b &&& a := IScalar.ext (BitVec.and_comm a.bv b.bv)
theorem IScalar.bitOr_comm {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a ||| b = b ||| a := IScalar.ext (BitVec.or_comm a.bv b.bv)
theorem IScalar.bitXor_comm {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    a ^^^ b = b ^^^ a := IScalar.ext (BitVec.xor_comm a.bv b.bv)
theorem IScalar.bitAnd_assoc {ty : MiniRust.LLBC.IntTy} (a b c : IScalar ptrBits ty) :
    (a &&& b) &&& c = a &&& (b &&& c) := IScalar.ext (BitVec.and_assoc a.bv b.bv c.bv)
theorem IScalar.bitOr_assoc {ty : MiniRust.LLBC.IntTy} (a b c : IScalar ptrBits ty) :
    (a ||| b) ||| c = a ||| (b ||| c) := IScalar.ext (BitVec.or_assoc a.bv b.bv c.bv)
theorem IScalar.bitXor_assoc {ty : MiniRust.LLBC.IntTy} (a b c : IScalar ptrBits ty) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := IScalar.ext (BitVec.xor_assoc a.bv b.bv c.bv)
@[simp] theorem IScalar.bitNot_bitNot {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    ~~~(~~~a) = a := IScalar.ext BitVec.not_not
@[simp] theorem IScalar.bitAnd_zero {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a &&& (IScalar.zero (ptrBits := ptrBits) (ty := ty)) = IScalar.zero := IScalar.ext BitVec.and_zero
@[simp] theorem IScalar.bitOr_zero {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a ||| (IScalar.zero (ptrBits := ptrBits) (ty := ty)) = a := IScalar.ext BitVec.or_zero
@[simp] theorem IScalar.bitXor_zero {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a ^^^ (IScalar.zero (ptrBits := ptrBits) (ty := ty)) = a := IScalar.ext BitVec.xor_zero
@[simp] theorem IScalar.bitXor_self {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a ^^^ a = IScalar.zero := IScalar.ext BitVec.xor_self
@[simp] theorem IScalar.bitAnd_self {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a &&& a = a := IScalar.ext BitVec.and_self
@[simp] theorem IScalar.bitOr_self {ty : MiniRust.LLBC.IntTy} (a : IScalar ptrBits ty) :
    a ||| a = a := IScalar.ext BitVec.or_self

/-! ### Comparison & Ordering (`eq`, `ne`, `lt`, `le`, `gt`, `ge`, `cmp`, `cmpOrd`) -/

def UScalar.eq {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := lhs == rhs
def UScalar.ne {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := lhs != rhs
def UScalar.lt {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := decide (lhs < rhs)
def UScalar.le {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := decide (lhs ≤ rhs)
def UScalar.gt {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := decide (rhs < lhs)
def UScalar.ge {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Bool := decide (rhs ≤ lhs)
def UScalar.cmpOrd {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) : Ordering :=
  compare lhs.val rhs.val

def IScalar.eq {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := lhs == rhs
def IScalar.ne {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := lhs != rhs
def IScalar.lt {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := decide (lhs < rhs)
def IScalar.le {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := decide (lhs ≤ rhs)
def IScalar.gt {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := decide (rhs < lhs)
def IScalar.ge {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Bool := decide (rhs ≤ lhs)
def IScalar.cmpOrd {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) : Ordering :=
  compare lhs.val rhs.val

@[simp] theorem UScalar.eq_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.eq a b = true ↔ a.val = b.val := by simp [UScalar.eq, UScalar.eq_iff_val_eq]
@[simp] theorem UScalar.ne_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.ne a b = true ↔ a.val ≠ b.val := by simp [UScalar.ne, UScalar.eq_iff_val_eq]
@[simp] theorem UScalar.lt_bool_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.lt a b = true ↔ a.val < b.val := by simp [UScalar.lt]
@[simp] theorem UScalar.le_bool_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.le a b = true ↔ a.val ≤ b.val := by simp [UScalar.le]
@[simp] theorem UScalar.gt_bool_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.gt a b = true ↔ b.val < a.val := by simp [UScalar.gt]
@[simp] theorem UScalar.ge_bool_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.ge a b = true ↔ b.val ≤ a.val := by simp [UScalar.ge]

@[simp] theorem IScalar.eq_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.eq a b = true ↔ a.val = b.val := by simp [IScalar.eq, IScalar.eq_iff_val_eq]
@[simp] theorem IScalar.ne_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.ne a b = true ↔ a.val ≠ b.val := by simp [IScalar.ne, IScalar.eq_iff_val_eq]
@[simp] theorem IScalar.lt_bool_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.lt a b = true ↔ a.val < b.val := by simp [IScalar.lt]
@[simp] theorem IScalar.le_bool_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.le a b = true ↔ a.val ≤ b.val := by simp [IScalar.le]
@[simp] theorem IScalar.gt_bool_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.gt a b = true ↔ b.val < a.val := by simp [IScalar.gt]
@[simp] theorem IScalar.ge_bool_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.ge a b = true ↔ b.val ≤ a.val := by simp [IScalar.ge]

private theorem int_compare_eq_lt_iff (a b : Int) : compare a b = .lt ↔ a < b := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .lt ↔ a < b
  split
  · simp_all
  · split <;> simp_all

private theorem int_compare_eq_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .eq ↔ a = b
  split
  · rename_i h; constructor <;> intro h1
    · cases h1
    · omega
  · split <;> simp_all

private theorem int_compare_eq_gt_iff (a b : Int) : compare a b = .gt ↔ b < a := by
  change (if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt) = .gt ↔ b < a
  split
  · rename_i h; constructor <;> intro h1
    · cases h1
    · omega
  · split; all_goals (simp_all; try omega)

theorem UScalar.cmp_eq_neg_one_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.cmp a b = -1 ↔ a < b := by
  unfold UScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · simp [(int_compare_eq_lt_iff a.val b.val).mp h]
  · simp [show ¬ a < b by have := (int_compare_eq_eq_iff a.val b.val).mp h; simp [this]]
  · simp [show ¬ a < b by have := (int_compare_eq_gt_iff a.val b.val).mp h; simp; omega]

theorem UScalar.cmp_eq_zero_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.cmp a b = 0 ↔ a = b := by
  rw [UScalar.eq_iff_val_eq]; unfold UScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · have := (int_compare_eq_lt_iff a.val b.val).mp h; simp [show a.val ≠ b.val by omega]
  · simp [(int_compare_eq_eq_iff a.val b.val).mp h]
  · have := (int_compare_eq_gt_iff a.val b.val).mp h; simp [show a.val ≠ b.val by omega]

theorem UScalar.cmp_eq_one_iff {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    UScalar.cmp a b = 1 ↔ b < a := by
  unfold UScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · have := (int_compare_eq_lt_iff a.val b.val).mp h; simp [show ¬ b < a by simp; omega]
  · have := (int_compare_eq_eq_iff a.val b.val).mp h; simp [show ¬ b < a by simp [this]]
  · simp [(int_compare_eq_gt_iff a.val b.val).mp h]

theorem UScalar.cmp_bounds {ty : MiniRust.LLBC.UIntTy} (a b : UScalar ptrBits ty) :
    -1 ≤ UScalar.cmp a b ∧ UScalar.cmp a b ≤ 1 := by
  unfold UScalar.cmp
  rcases compare a.val b.val with _ | _ | _ <;> decide

theorem IScalar.cmp_eq_neg_one_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.cmp a b = -1 ↔ a < b := by
  unfold IScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · simp [(int_compare_eq_lt_iff a.val b.val).mp h]
  · simp [show ¬ a < b by have := (int_compare_eq_eq_iff a.val b.val).mp h; simp [this]]
  · simp [show ¬ a < b by have := (int_compare_eq_gt_iff a.val b.val).mp h; simp; omega]

theorem IScalar.cmp_eq_zero_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.cmp a b = 0 ↔ a = b := by
  rw [IScalar.eq_iff_val_eq]; unfold IScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · have := (int_compare_eq_lt_iff a.val b.val).mp h; simp [show a.val ≠ b.val by omega]
  · simp [(int_compare_eq_eq_iff a.val b.val).mp h]
  · have := (int_compare_eq_gt_iff a.val b.val).mp h; simp [show a.val ≠ b.val by omega]

theorem IScalar.cmp_eq_one_iff {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    IScalar.cmp a b = 1 ↔ b < a := by
  unfold IScalar.cmp
  rcases h : compare a.val b.val with _ | _ | _
  · have := (int_compare_eq_lt_iff a.val b.val).mp h; simp [show ¬ b < a by simp; omega]
  · have := (int_compare_eq_eq_iff a.val b.val).mp h; simp [show ¬ b < a by simp [this]]
  · simp [(int_compare_eq_gt_iff a.val b.val).mp h]

theorem IScalar.cmp_bounds {ty : MiniRust.LLBC.IntTy} (a b : IScalar ptrBits ty) :
    -1 ≤ IScalar.cmp a b ∧ IScalar.cmp a b ≤ 1 := by
  unfold IScalar.cmp
  rcases compare a.val b.val with _ | _ | _ <;> decide

/-! ### Negation (`neg`, `negWrap`, `negUnchecked`, `negMode`) -/

theorem UScalar.neg_zero {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) (h : x.val = 0) :
    UScalar.neg x = .ok x := by simp [UScalar.neg, h]

theorem UScalar.neg_nonzero {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) (h : x.val ≠ 0) :
    UScalar.neg x = .error .integerOverflow := by simp [UScalar.neg, h]

theorem UScalar.neg_ok_iff {ty : MiniRust.LLBC.UIntTy} (x y : UScalar ptrBits ty) :
    UScalar.neg x = .ok y ↔ x.val = 0 ∧ y = x := by
  unfold UScalar.neg
  by_cases h : x.val = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, true_and]; exact eq_comm
  · have hbf : (x.val == 0) = false := beq_false_of_ne h
    rw [hbf]; simp [h]

theorem UScalar.negUnchecked_ok_iff {ty : MiniRust.LLBC.UIntTy} (x y : UScalar ptrBits ty) :
    UScalar.negUnchecked x = .ok y ↔ x.val = 0 ∧ y = x := by
  unfold UScalar.negUnchecked UScalar.neg ScalarResult.toUb
  by_cases h : x.val = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, true_and]; exact eq_comm
  · have hbf : (x.val == 0) = false := beq_false_of_ne h
    rw [hbf]; simp [h]

theorem UScalar.negUnchecked_nonzero {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty)
    (h : x.val ≠ 0) : UScalar.negUnchecked x = .error .undef := by
  simp [UScalar.negUnchecked, UScalar.neg, ScalarResult.toUb, h]

theorem UScalar.negWrap_val {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    (UScalar.negWrap x).val = if x.val = 0 then 0 else (2 : Int) ^ UIntTy.numBits ptrBits ty - x.val := by
  have hlt : x.bv.toNat < 2 ^ UIntTy.numBits ptrBits ty := x.toNat_lt
  by_cases hz : x.bv.toNat = 0
  · have hxz : x.val = 0 := by rw [UScalar.val, hz]; rfl
    simp only [hxz, ↓reduceIte]
    simp [UScalar.negWrap, UScalar.val, BitVec.toNat_neg, hz]
  · have hxz : x.val ≠ 0 := by rw [UScalar.val]; exact Int.ofNat_ne_zero.mpr hz
    simp only [hxz, ↓reduceIte]
    have hmod : (2 ^ UIntTy.numBits ptrBits ty - x.bv.toNat) % 2 ^ UIntTy.numBits ptrBits ty =
        2 ^ UIntTy.numBits ptrBits ty - x.bv.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [UScalar.negWrap, UScalar.val, BitVec.toNat_neg]
    rw [hmod, Int.ofNat_eq_natCast, Int.natCast_sub (by omega),
      ← Int.ofNat_eq_natCast, int_ofNat_two_pow]
    rfl

theorem UScalar.negMode_wrap {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    UScalar.negMode .Wrap x = .ok (UScalar.negWrap x) := rfl
theorem UScalar.negMode_panic {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    UScalar.negMode .Panic x = UScalar.neg x := rfl
theorem UScalar.negMode_ub {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    UScalar.negMode .UB x = UScalar.negUnchecked x := rfl

theorem IScalar.neg_min {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty)
    (h : x.val = IScalar.min ptrBits ty) :
    IScalar.neg x = .error .integerOverflow := by simp [IScalar.neg, h]

theorem IScalar.negUnchecked_min {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty)
    (h : x.val = IScalar.min ptrBits ty) :
    IScalar.negUnchecked x = .error .undef := by
  simp [IScalar.negUnchecked, IScalar.neg, ScalarResult.toUb, h]

private theorem iscalar_ne_intMin_bv {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {x : IScalar ptrBits ty}
    (hm : x.val ≠ IScalar.min ptrBits ty) :
    x.bv ≠ BitVec.intMin (IntTy.numBits ptrBits ty) := by
  intro heq; apply hm
  rw [IScalar.val, heq, BitVec.toInt_intMin_of_pos hw, IScalar.min]

theorem IScalar.neg_val_of_ne_min {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {x y : IScalar ptrBits ty}
    (h : IScalar.neg x = .ok y) :
    x.val ≠ IScalar.min ptrBits ty ∧ y.val = -x.val := by
  unfold IScalar.neg at h
  by_cases hm : x.val = IScalar.min ptrBits ty
  · simp only [hm, beq_self_eq_true, ↓reduceIte, reduceCtorEq] at h
  · have hbf : (x.val == IScalar.min ptrBits ty) = false := beq_false_of_ne hm
    rw [hbf] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    refine ⟨hm, ?_⟩
    rw [IScalar.val, IScalar.val, BitVec.toInt_neg_of_ne_intMin (iscalar_ne_intMin_bv hw hm)]

theorem IScalar.neg_ok_iff {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    (x y : IScalar ptrBits ty) :
    IScalar.neg x = .ok y ↔ x.val ≠ IScalar.min ptrBits ty ∧ y.val = -x.val := by
  constructor
  · exact IScalar.neg_val_of_ne_min hw
  · rintro ⟨hne, hval⟩
    unfold IScalar.neg
    have hbf : (x.val == IScalar.min ptrBits ty) = false := beq_false_of_ne hne
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    apply (IScalar.eq_iff_val_eq _ _).mpr
    change (-x.bv).toInt = y.val
    rw [BitVec.toInt_neg_of_ne_intMin (iscalar_ne_intMin_bv hw hne), hval]
    rfl

theorem IScalar.negWrap_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    (x : IScalar ptrBits ty) :
    (IScalar.negWrap x).val =
      if x.val = IScalar.min ptrBits ty then IScalar.min ptrBits ty else -x.val := by
  by_cases hm : x.val = IScalar.min ptrBits ty
  · have hbv : x.bv = BitVec.intMin (IntTy.numBits ptrBits ty) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_intMin_of_pos hw]
      rw [IScalar.val, IScalar.min] at hm
      rw [hm]
    simp only [hm, ↓reduceIte]
    rw [IScalar.negWrap, IScalar.val, hbv, BitVec.neg_intMin, BitVec.toInt_intMin_of_pos hw, IScalar.min]
  · simp only [hm, ↓reduceIte]
    rw [IScalar.negWrap, IScalar.val, BitVec.toInt_neg_of_ne_intMin (iscalar_ne_intMin_bv hw hm), IScalar.val]

theorem IScalar.negUnchecked_ok_iff {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (x y : IScalar ptrBits ty) :
    IScalar.negUnchecked x = .ok y ↔ x.val ≠ IScalar.min ptrBits ty ∧ y.val = -x.val := by
  unfold IScalar.negUnchecked ScalarResult.toUb
  cases h : IScalar.neg x with
  | ok z =>
    have hz := (IScalar.neg_ok_iff hw x z).mp h
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact hz
    · rintro ⟨_, hy⟩; exact (IScalar.eq_iff_val_eq _ _).mpr (hz.2.trans hy.symm)
  | error e =>
    constructor
    · intro hbad; cases hbad
    · intro ⟨hne, _⟩
      unfold IScalar.neg at h
      by_cases hm : x.val = IScalar.min ptrBits ty
      · exact absurd hm hne
      have hbf : (x.val == IScalar.min ptrBits ty) = false := beq_false_of_ne hm
      rw [hbf] at h; simp at h

theorem IScalar.negMode_wrap {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    IScalar.negMode .Wrap x = .ok (IScalar.negWrap x) := rfl
theorem IScalar.negMode_panic {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    IScalar.negMode .Panic x = IScalar.neg x := rfl
theorem IScalar.negMode_ub {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    IScalar.negMode .UB x = IScalar.negUnchecked x := rfl

/-! ### Saturating Arithmetic (`addSat`, `subSat`) -/

/-- Saturating unsigned addition: clamps at `UScalar.maxVal`. -/
def UScalar.addSat {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar ptrBits ty :=
  if BitVec.uaddOverflow lhs.bv rhs.bv then UScalar.maxVal ptrBits ty
  else ⟨lhs.bv + rhs.bv⟩

/-- Saturating unsigned subtraction: clamps at `0`. -/
def UScalar.subSat {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar ptrBits ty :=
  if lhs.bv < rhs.bv then UScalar.zero else ⟨lhs.bv - rhs.bv⟩

/-- Saturating signed addition: clamps to `[IScalar.min, IScalar.max]`. -/
def IScalar.addSat {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar ptrBits ty :=
  if lhs.val + rhs.val < IScalar.min ptrBits ty then IScalar.minVal ptrBits ty
  else if IScalar.max ptrBits ty < lhs.val + rhs.val then IScalar.maxVal ptrBits ty
  else ⟨BitVec.ofInt (IntTy.numBits ptrBits ty) (lhs.val + rhs.val)⟩

/-- Saturating signed subtraction: clamps to `[IScalar.min, IScalar.max]`. -/
def IScalar.subSat {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar ptrBits ty :=
  if lhs.val - rhs.val < IScalar.min ptrBits ty then IScalar.minVal ptrBits ty
  else if IScalar.max ptrBits ty < lhs.val - rhs.val then IScalar.maxVal ptrBits ty
  else ⟨BitVec.ofInt (IntTy.numBits ptrBits ty) (lhs.val - rhs.val)⟩

theorem UScalar.addSat_val {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    (UScalar.addSat lhs rhs).val = Min.min (lhs.val + rhs.val) (UScalar.max ptrBits ty) := by
  unfold UScalar.addSat
  by_cases hov : BitVec.uaddOverflow lhs.bv rhs.bv = true
  · simp only [hov, ↓reduceIte, UScalar.maxVal_val]
    rw [bitVec_uaddOverflow_iff] at hov
    have hsum : UScalar.max ptrBits ty ≤ lhs.val + rhs.val := by
      simp only [UScalar.max, UScalar.val]
      have hcast : (2 : Int) ^ UIntTy.numBits ptrBits ty ≤
          Int.ofNat lhs.bv.toNat + Int.ofNat rhs.bv.toNat := by
        rw [← int_ofNat_two_pow]; exact Int.ofNat_le.mpr hov
      omega
    omega
  · have hno : BitVec.uaddOverflow lhs.bv rhs.bv = false := Bool.eq_false_iff.mpr hov
    simp only [hno, Bool.false_eq_true, ↓reduceIte, UScalar.val]
    have hlt : lhs.bv.toNat + rhs.bv.toNat < 2 ^ UIntTy.numBits ptrBits ty := by
      have : ¬ (2 ^ UIntTy.numBits ptrBits ty ≤ lhs.bv.toNat + rhs.bv.toNat) := by
        rw [← bitVec_uaddOverflow_iff]; simp [hno]
      omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    have hsum : Int.ofNat (lhs.bv.toNat + rhs.bv.toNat) = lhs.val + rhs.val := by
      simp only [UScalar.val, Int.ofNat_eq_natCast, Int.natCast_add]
    have hle : lhs.val + rhs.val ≤ UScalar.max ptrBits ty := by
      rw [← hsum]; simp only [UScalar.max]
      have hlt' : Int.ofNat (lhs.bv.toNat + rhs.bv.toNat) < (2 : Int) ^ UIntTy.numBits ptrBits ty := by
        rw [← int_ofNat_two_pow]; exact Int.ofNat_lt.mpr hlt
      omega
    rw [hsum]
    exact (Int.min_eq_left hle).symm

theorem UScalar.addSat_of_le {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : lhs.val + rhs.val ≤ UScalar.max ptrBits ty) :
    (UScalar.addSat lhs rhs).val = lhs.val + rhs.val := by
  rw [UScalar.addSat_val]; omega

theorem UScalar.addSat_of_gt {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : UScalar.max ptrBits ty ≤ lhs.val + rhs.val) :
    UScalar.addSat lhs rhs = UScalar.maxVal ptrBits ty := by
  apply (UScalar.eq_iff_val_eq _ _).mpr
  rw [UScalar.addSat_val, UScalar.maxVal_val]; omega

theorem UScalar.subSat_val {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    (UScalar.subSat lhs rhs).val = Max.max 0 (lhs.val - rhs.val) := by
  unfold UScalar.subSat
  by_cases hlt : lhs.bv < rhs.bv
  · simp only [hlt, ↓reduceIte, UScalar.zero_val]
    have hbv : lhs.bv.toNat < rhs.bv.toNat := BitVec.lt_def.mp hlt
    have hv : lhs.val < rhs.val := by simp [UScalar.val]; omega
    omega
  · simp only [hlt, ↓reduceIte, UScalar.val]
    have hge : rhs.bv.toNat ≤ lhs.bv.toNat := by
      have : ¬ (lhs.bv.toNat < rhs.bv.toNat) := fun h => hlt (BitVec.lt_def.mpr h)
      omega
    rw [BitVec.toNat_sub_of_le hge, Int.ofNat_eq_natCast, Int.natCast_sub hge]
    have hlo : (↑lhs.bv.toNat : Int) - ↑rhs.bv.toNat = lhs.val - rhs.val := by
      simp [UScalar.val]
    rw [hlo]
    have hv : rhs.val ≤ lhs.val := by
      simp only [UScalar.val, Int.ofNat_eq_natCast]
      exact Int.ofNat_le.mpr hge
    exact (Int.max_eq_right (Int.sub_nonneg.mpr hv)).symm

theorem UScalar.subSat_of_le {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : rhs.val ≤ lhs.val) :
    (UScalar.subSat lhs rhs).val = lhs.val - rhs.val := by
  rw [UScalar.subSat_val]; omega

theorem UScalar.subSat_of_lt {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : lhs.val ≤ rhs.val) :
    UScalar.subSat lhs rhs = UScalar.zero := by
  apply (UScalar.eq_iff_val_eq _ _).mpr
  rw [UScalar.subSat_val, UScalar.zero_val]; omega

theorem IScalar.addSat_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    (lhs rhs : IScalar ptrBits ty) :
    (IScalar.addSat lhs rhs).val =
      Max.max (IScalar.min ptrBits ty) (Min.min (IScalar.max ptrBits ty) (lhs.val + rhs.val)) := by
  have hminmax := IScalar.min_lt_max ptrBits ty
  unfold IScalar.addSat
  by_cases hlo : lhs.val + rhs.val < IScalar.min ptrBits ty
  · simp only [hlo, ↓reduceIte, IScalar.minVal_val hw]; omega
  · by_cases hhi : IScalar.max ptrBits ty < lhs.val + rhs.val
    · simp only [hlo, hhi, ↓reduceIte, IScalar.maxVal_val hw]; omega
    · simp only [hlo, hhi, ↓reduceIte]
      change (IScalar.ofIntCore (lhs.val + rhs.val) hw ⟨by omega, by omega⟩).val = _
      rw [IScalar.ofIntCore_val]; omega

theorem IScalar.addSat_of_inBounds {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs : IScalar ptrBits ty}
    (h : IScalar.min ptrBits ty ≤ lhs.val + rhs.val ∧ lhs.val + rhs.val ≤ IScalar.max ptrBits ty) :
    (IScalar.addSat lhs rhs).val = lhs.val + rhs.val := by
  rw [IScalar.addSat_val hw]; omega

theorem IScalar.subSat_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    (lhs rhs : IScalar ptrBits ty) :
    (IScalar.subSat lhs rhs).val =
      Max.max (IScalar.min ptrBits ty) (Min.min (IScalar.max ptrBits ty) (lhs.val - rhs.val)) := by
  have hminmax := IScalar.min_lt_max ptrBits ty
  unfold IScalar.subSat
  by_cases hlo : lhs.val - rhs.val < IScalar.min ptrBits ty
  · simp only [hlo, ↓reduceIte, IScalar.minVal_val hw]; omega
  · by_cases hhi : IScalar.max ptrBits ty < lhs.val - rhs.val
    · simp only [hlo, hhi, ↓reduceIte, IScalar.maxVal_val hw]; omega
    · simp only [hlo, hhi, ↓reduceIte]
      change (IScalar.ofIntCore (lhs.val - rhs.val) hw ⟨by omega, by omega⟩).val = _
      rw [IScalar.ofIntCore_val]; omega

theorem IScalar.subSat_of_inBounds {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs : IScalar ptrBits ty}
    (h : IScalar.min ptrBits ty ≤ lhs.val - rhs.val ∧ lhs.val - rhs.val ≤ IScalar.max ptrBits ty) :
    (IScalar.subSat lhs rhs).val = lhs.val - rhs.val := by
  rw [IScalar.subSat_val hw]; omega

end BitwiseCompNegSatOps

/-! ## 3. Arithmetic and Shift Characterization Theorems (All `OverflowMode`s) -/

section ArithAndShiftTheorems

variable {ptrBits : Nat}

private theorem uscalar_ofOption_ofInt_iff {ty : MiniRust.LLBC.UIntTy} (x : Int)
    (e : ScalarError) (z : UScalar ptrBits ty) :
    ScalarResult.ofOption e (UScalar.ofInt? ptrBits ty x) = .ok z ↔
      UScalar.canRepresent ptrBits ty x = true ∧ z.val = x := by
  unfold ScalarResult.ofOption
  cases h : UScalar.ofInt? ptrBits ty x with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hrep
    unfold UScalar.ofInt? at h; rw [hrep] at h; simp at h
  | some u =>
    have hu := (UScalar.ofInt?_eq_some_iff x u).mp h
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact hu
    · rintro ⟨_, hz⟩; exact (UScalar.eq_iff_val_eq _ _).mpr (hu.2.trans hz.symm)

private theorem iscalar_ofOption_ofInt_iff {ty : MiniRust.LLBC.IntTy} (x : Int)
    (e : ScalarError) (z : IScalar ptrBits ty) :
    ScalarResult.ofOption e (IScalar.ofInt? ptrBits ty x) = .ok z ↔
      IScalar.canRepresent ptrBits ty x = true ∧ z.val = x := by
  unfold ScalarResult.ofOption
  cases h : IScalar.ofInt? ptrBits ty x with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hrep
    unfold IScalar.ofInt? at h; rw [hrep] at h; simp at h
  | some u =>
    have hu := (IScalar.ofInt?_eq_some_iff x u).mp h
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact hu
    · rintro ⟨_, hz⟩; exact (IScalar.eq_iff_val_eq _ _).mpr (hu.2.trans hz.symm)

theorem UScalar.add_eq_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.add lhs rhs = .ok z ↔
      UScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = true ∧ z.val = lhs.val + rhs.val :=
  uscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem UScalar.sub_eq_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.sub lhs rhs = .ok z ↔
      UScalar.canRepresent ptrBits ty (lhs.val - rhs.val) = true ∧ z.val = lhs.val - rhs.val :=
  uscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem UScalar.mul_eq_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.mul lhs rhs = .ok z ↔
      UScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = true ∧ z.val = lhs.val * rhs.val :=
  uscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem UScalar.add_val {ty : MiniRust.LLBC.UIntTy} {lhs rhs z : UScalar ptrBits ty}
    (h : UScalar.add lhs rhs = .ok z) : z.val = lhs.val + rhs.val :=
  ((UScalar.add_eq_ok_iff lhs rhs z).mp h).2
theorem UScalar.sub_val {ty : MiniRust.LLBC.UIntTy} {lhs rhs z : UScalar ptrBits ty}
    (h : UScalar.sub lhs rhs = .ok z) : z.val = lhs.val - rhs.val :=
  ((UScalar.sub_eq_ok_iff lhs rhs z).mp h).2
theorem UScalar.mul_val {ty : MiniRust.LLBC.UIntTy} {lhs rhs z : UScalar ptrBits ty}
    (h : UScalar.mul lhs rhs = .ok z) : z.val = lhs.val * rhs.val :=
  ((UScalar.mul_eq_ok_iff lhs rhs z).mp h).2

theorem UScalar.addWrap_val {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    (UScalar.addWrap lhs rhs).val = (lhs.val + rhs.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  simp only [UScalar.addWrap, UScalar.val, BitVec.toNat_add]
  push_cast; rfl

theorem UScalar.subWrap_val {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    (UScalar.subWrap lhs rhs).val = (lhs.val - rhs.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  simp only [UScalar.subWrap, UScalar.val, BitVec.toNat_sub]
  have hr : rhs.bv.toNat ≤ 2 ^ UIntTy.numBits ptrBits ty := Nat.le_of_lt rhs.toNat_lt
  rw [Int.ofNat_eq_natCast, Int.natCast_emod, Int.natCast_add, Int.natCast_sub hr]
  push_cast
  have hsub : ((2 : Int) ^ UIntTy.numBits ptrBits ty - ↑rhs.bv.toNat + ↑lhs.bv.toNat) =
      (↑lhs.bv.toNat - ↑rhs.bv.toNat) + (2 : Int) ^ UIntTy.numBits ptrBits ty := by omega
  rw [hsub, Int.add_emod_right]
  rfl

theorem UScalar.mulWrap_val {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    (UScalar.mulWrap lhs rhs).val = (lhs.val * rhs.val) % (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  simp only [UScalar.mulWrap, UScalar.val, BitVec.toNat_mul]
  push_cast; rfl

theorem UScalar.addWrap_val_of_inBounds {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = true) :
    (UScalar.addWrap lhs rhs).val = lhs.val + rhs.val := by
  obtain ⟨h0, hlt⟩ := (UScalar.canRepresent_iff_lt ptrBits ty _).mp h
  rw [UScalar.addWrap_val, Int.emod_eq_of_lt h0 hlt]

theorem UScalar.subWrap_val_of_le {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : rhs.val ≤ lhs.val) :
    (UScalar.subWrap lhs rhs).val = lhs.val - rhs.val := by
  have hlt := lhs.val_lt; have hr0 := rhs.val_nonneg
  rw [UScalar.subWrap_val, Int.emod_eq_of_lt (by omega) (by omega)]

theorem UScalar.mulWrap_val_of_inBounds {ty : MiniRust.LLBC.UIntTy} {lhs rhs : UScalar ptrBits ty}
    (h : UScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = true) :
    (UScalar.mulWrap lhs rhs).val = lhs.val * rhs.val := by
  obtain ⟨h0, hlt⟩ := (UScalar.canRepresent_iff_lt ptrBits ty _).mp h
  rw [UScalar.mulWrap_val, Int.emod_eq_of_lt h0 hlt]

theorem UScalar.addUnchecked_eq_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.addUnchecked lhs rhs = .ok z ↔
      UScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = true ∧ z.val = lhs.val + rhs.val := by
  unfold UScalar.addUnchecked ScalarResult.toUb
  cases h : UScalar.add lhs rhs with
  | ok u =>
    have hu := (UScalar.add_eq_ok_iff lhs rhs u).mp h
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact hu
    · rintro ⟨_, hz⟩; exact (UScalar.eq_iff_val_eq _ _).mpr (hu.2.trans hz.symm)
  | error _ =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hrep
    have hnone : UScalar.ofInt? ptrBits ty (lhs.val + rhs.val) = none := by
      unfold UScalar.add ScalarResult.ofOption at h
      cases ho : UScalar.ofInt? ptrBits ty (lhs.val + rhs.val) <;> simp [ho] at h
      rfl
    unfold UScalar.ofInt? at hnone; rw [hrep] at hnone; simp at hnone

theorem UScalar.addUnchecked_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.addUnchecked lhs rhs = .error .undef ↔
      UScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = false := by
  unfold UScalar.addUnchecked UScalar.add ScalarResult.toUb ScalarResult.ofOption UScalar.ofInt?
  cases UScalar.canRepresent ptrBits ty (lhs.val + rhs.val) <;> simp

theorem UScalar.subUnchecked_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.subUnchecked lhs rhs = .error .undef ↔
      UScalar.canRepresent ptrBits ty (lhs.val - rhs.val) = false := by
  unfold UScalar.subUnchecked UScalar.sub ScalarResult.toUb ScalarResult.ofOption UScalar.ofInt?
  cases UScalar.canRepresent ptrBits ty (lhs.val - rhs.val) <;> simp

theorem UScalar.mulUnchecked_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.mulUnchecked lhs rhs = .error .undef ↔
      UScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = false := by
  unfold UScalar.mulUnchecked UScalar.mul ScalarResult.toUb ScalarResult.ofOption UScalar.ofInt?
  cases UScalar.canRepresent ptrBits ty (lhs.val * rhs.val) <;> simp

theorem UScalar.div_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.div lhs rhs = .ok z ↔ rhs.val ≠ 0 ∧ z.toNat = lhs.toNat / rhs.toNat := by
  unfold UScalar.div
  by_cases hz : rhs.val = 0
  · simp [hz]
  · have hbf : (rhs.val == 0) = false := beq_false_of_ne hz
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, UScalar.eq_iff_bv_eq]
    constructor
    · intro hbv
      refine ⟨hz, ?_⟩
      unfold UScalar.toNat
      rw [← hbv]
      change (lhs.bv / rhs.bv).toNat = lhs.bv.toNat / rhs.bv.toNat
      rw [BitVec.toNat_udiv]
    · rintro ⟨_, h⟩
      apply BitVec.eq_of_toNat_eq
      exact BitVec.toNat_udiv.trans h.symm

theorem UScalar.div_val {ty : MiniRust.LLBC.UIntTy} {lhs rhs z : UScalar ptrBits ty}
    (h : UScalar.div lhs rhs = .ok z) : z.val = Int.tdiv lhs.val rhs.val := by
  obtain ⟨_, hnat⟩ := (UScalar.div_ok_iff lhs rhs z).mp h
  rw [UScalar.val_eq_toNat, hnat, UScalar.val_eq_toNat, UScalar.val_eq_toNat]
  rw [Int.ofNat_eq_natCast, Int.natCast_ediv]
  exact (Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)).symm

theorem UScalar.rem_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.rem lhs rhs = .ok z ↔ rhs.val ≠ 0 ∧ z.toNat = lhs.toNat % rhs.toNat := by
  unfold UScalar.rem
  by_cases hz : rhs.val = 0
  · simp [hz]
  · have hbf : (rhs.val == 0) = false := beq_false_of_ne hz
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, UScalar.eq_iff_bv_eq]
    constructor
    · intro hbv
      refine ⟨hz, ?_⟩
      unfold UScalar.toNat
      rw [← hbv]
      change (lhs.bv % rhs.bv).toNat = lhs.bv.toNat % rhs.bv.toNat
      rw [BitVec.toNat_umod]
    · rintro ⟨_, h⟩
      apply BitVec.eq_of_toNat_eq
      exact BitVec.toNat_umod.trans h.symm

theorem UScalar.rem_val {ty : MiniRust.LLBC.UIntTy} {lhs rhs z : UScalar ptrBits ty}
    (h : UScalar.rem lhs rhs = .ok z) : z.val = Int.tmod lhs.val rhs.val := by
  obtain ⟨_, hnat⟩ := (UScalar.rem_ok_iff lhs rhs z).mp h
  rw [UScalar.val_eq_toNat, hnat, UScalar.val_eq_toNat, UScalar.val_eq_toNat]
  rw [Int.ofNat_eq_natCast, Int.natCast_emod]
  exact (Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)).symm

theorem UScalar.divWrap_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.divWrap lhs rhs = .error .undef ↔ rhs.val = 0 := by
  unfold UScalar.divWrap; by_cases hz : rhs.val = 0 <;> simp [hz]

theorem UScalar.remWrap_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.remWrap lhs rhs = .error .undef ↔ rhs.val = 0 := by
  unfold UScalar.remWrap; by_cases hz : rhs.val = 0 <;> simp [hz]

theorem UScalar.divWrap_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.divWrap lhs rhs = .ok z ↔ rhs.val ≠ 0 ∧ z.val = Int.tdiv lhs.val rhs.val := by
  unfold UScalar.divWrap
  by_cases hz : rhs.val = 0
  · simp [hz]
  · have hbf : (rhs.val == 0) = false := beq_false_of_ne hz
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨hz, UScalar.div_val (lhs := lhs) (rhs := rhs) (by simp [UScalar.div, hz])⟩
    · rintro ⟨_, hval⟩
      apply (UScalar.eq_iff_val_eq _ _).mpr
      have hdiv : UScalar.div lhs rhs = .ok ⟨lhs.bv.udiv rhs.bv⟩ := by simp [UScalar.div, hz]
      exact (UScalar.div_val hdiv).trans hval.symm

theorem UScalar.remWrap_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs rhs z : UScalar ptrBits ty) :
    UScalar.remWrap lhs rhs = .ok z ↔ rhs.val ≠ 0 ∧ z.val = Int.tmod lhs.val rhs.val := by
  unfold UScalar.remWrap
  by_cases hz : rhs.val = 0
  · simp [hz]
  · have hbf : (rhs.val == 0) = false := beq_false_of_ne hz
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
    constructor
    · rintro rfl
      exact ⟨hz, UScalar.rem_val (lhs := lhs) (rhs := rhs) (by simp [UScalar.rem, hz])⟩
    · rintro ⟨_, hval⟩
      apply (UScalar.eq_iff_val_eq _ _).mpr
      have hrem : UScalar.rem lhs rhs = .ok ⟨lhs.bv.umod rhs.bv⟩ := by simp [UScalar.rem, hz]
      exact (UScalar.rem_val hrem).trans hval.symm

theorem UScalar.overflowingAdd_eq {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.overflowingAdd lhs rhs =
      (UScalar.addWrap lhs rhs, !UScalar.canRepresent ptrBits ty (lhs.val + rhs.val)) := by
  unfold UScalar.overflowingAdd UScalar.addWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_uaddOverflow_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (UScalar.canRepresent_iff_lt ptrBits ty _)]
  have hsum : Int.ofNat (lhs.bv.toNat + rhs.bv.toNat) = lhs.val + rhs.val := by
    simp only [UScalar.val, Int.ofNat_eq_natCast, Int.natCast_add]
  have hlt : (2 ^ UIntTy.numBits ptrBits ty ≤ lhs.bv.toNat + rhs.bv.toNat) ↔
      (2 : Int) ^ UIntTy.numBits ptrBits ty ≤ lhs.val + rhs.val := by
    rw [← hsum, ← int_ofNat_two_pow]; exact Int.ofNat_le.symm
  rw [hlt]
  have h0 : 0 ≤ lhs.val + rhs.val := Int.add_nonneg lhs.val_nonneg rhs.val_nonneg
  omega

theorem UScalar.overflowingSub_eq {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.overflowingSub lhs rhs =
      (UScalar.subWrap lhs rhs, !UScalar.canRepresent ptrBits ty (lhs.val - rhs.val)) := by
  unfold UScalar.overflowingSub UScalar.subWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_usubOverflow_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (UScalar.canRepresent_iff_lt ptrBits ty _)]
  have hl := lhs.val_lt; have hr := rhs.val_nonneg
  simp only [UScalar.val, Int.ofNat_eq_natCast] at hl hr ⊢; omega

theorem UScalar.overflowingMul_eq {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.overflowingMul lhs rhs =
      (UScalar.mulWrap lhs rhs, !UScalar.canRepresent ptrBits ty (lhs.val * rhs.val)) := by
  unfold UScalar.overflowingMul UScalar.mulWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_umulOverflow_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (UScalar.canRepresent_iff_lt ptrBits ty _)]
  have hprod : Int.ofNat (lhs.bv.toNat * rhs.bv.toNat) = lhs.val * rhs.val := by
    simp only [UScalar.val, Int.ofNat_eq_natCast, Int.natCast_mul]
  have hlt : (2 ^ UIntTy.numBits ptrBits ty ≤ lhs.bv.toNat * rhs.bv.toNat) ↔
      (2 : Int) ^ UIntTy.numBits ptrBits ty ≤ lhs.val * rhs.val := by
    rw [← hprod, ← int_ofNat_two_pow]; exact Int.ofNat_le.symm
  rw [hlt]
  have h0 : 0 ≤ lhs.val * rhs.val := Int.mul_nonneg lhs.val_nonneg rhs.val_nonneg
  omega

/-! ### Signed Arithmetic (`add`, `sub`, `mul`, `div`, `rem`) -/

theorem IScalar.add_eq_ok_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs z : IScalar ptrBits ty) :
    IScalar.add lhs rhs = .ok z ↔
      IScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = true ∧ z.val = lhs.val + rhs.val :=
  iscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem IScalar.sub_eq_ok_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs z : IScalar ptrBits ty) :
    IScalar.sub lhs rhs = .ok z ↔
      IScalar.canRepresent ptrBits ty (lhs.val - rhs.val) = true ∧ z.val = lhs.val - rhs.val :=
  iscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem IScalar.mul_eq_ok_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs z : IScalar ptrBits ty) :
    IScalar.mul lhs rhs = .ok z ↔
      IScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = true ∧ z.val = lhs.val * rhs.val :=
  iscalar_ofOption_ofInt_iff _ .integerOverflow z

theorem IScalar.add_val {ty : MiniRust.LLBC.IntTy} {lhs rhs z : IScalar ptrBits ty}
    (h : IScalar.add lhs rhs = .ok z) : z.val = lhs.val + rhs.val :=
  ((IScalar.add_eq_ok_iff lhs rhs z).mp h).2
theorem IScalar.sub_val {ty : MiniRust.LLBC.IntTy} {lhs rhs z : IScalar ptrBits ty}
    (h : IScalar.sub lhs rhs = .ok z) : z.val = lhs.val - rhs.val :=
  ((IScalar.sub_eq_ok_iff lhs rhs z).mp h).2
theorem IScalar.mul_val {ty : MiniRust.LLBC.IntTy} {lhs rhs z : IScalar ptrBits ty}
    (h : IScalar.mul lhs rhs = .ok z) : z.val = lhs.val * rhs.val :=
  ((IScalar.mul_eq_ok_iff lhs rhs z).mp h).2

theorem IScalar.addWrap_val {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    (IScalar.addWrap lhs rhs).val =
      (lhs.val + rhs.val).bmod (2 ^ IntTy.numBits ptrBits ty) := by
  rw [IScalar.addWrap, IScalar.val, BitVec.toInt_add]; rfl
theorem IScalar.subWrap_val {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    (IScalar.subWrap lhs rhs).val =
      (lhs.val - rhs.val).bmod (2 ^ IntTy.numBits ptrBits ty) := by
  rw [IScalar.subWrap, IScalar.val, BitVec.toInt_sub]; rfl
theorem IScalar.mulWrap_val {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    (IScalar.mulWrap lhs rhs).val =
      (lhs.val * rhs.val).bmod (2 ^ IntTy.numBits ptrBits ty) := by
  rw [IScalar.mulWrap, IScalar.val, BitVec.toInt_mul]; rfl

theorem IScalar.addWrap_val_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {lhs rhs : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = true) :
    (IScalar.addWrap lhs rhs).val = lhs.val + rhs.val := by
  obtain ⟨_, hmin, hmax⟩ := (IScalar.canRepresent_iff ptrBits ty _).mp h
  have hnov : ¬ BitVec.saddOverflow lhs.bv rhs.bv = true := by
    rw [bitVec_saddOverflow_iff hw]
    simp only [IScalar.min, IScalar.max] at hmin hmax
    rw [IScalar.val, IScalar.val] at hmin hmax
    exact fun hbad => hbad ⟨hmin, by omega⟩
  rw [IScalar.addWrap, IScalar.val, BitVec.toInt_add_of_not_saddOverflow hnov]; rfl

theorem IScalar.subWrap_val_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {lhs rhs : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (lhs.val - rhs.val) = true) :
    (IScalar.subWrap lhs rhs).val = lhs.val - rhs.val := by
  obtain ⟨_, hmin, hmax⟩ := (IScalar.canRepresent_iff ptrBits ty _).mp h
  have hnov : ¬ BitVec.ssubOverflow lhs.bv rhs.bv = true := by
    rw [bitVec_ssubOverflow_iff hw]
    simp only [IScalar.min, IScalar.max] at hmin hmax
    rw [IScalar.val, IScalar.val] at hmin hmax
    exact fun hbad => hbad ⟨hmin, by omega⟩
  rw [IScalar.subWrap, IScalar.val, BitVec.toInt_sub_of_not_ssubOverflow hnov]; rfl

theorem IScalar.mulWrap_val_of_inBounds {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) {lhs rhs : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = true) :
    (IScalar.mulWrap lhs rhs).val = lhs.val * rhs.val := by
  obtain ⟨_, hmin, hmax⟩ := (IScalar.canRepresent_iff ptrBits ty _).mp h
  have hnov : ¬ BitVec.smulOverflow lhs.bv rhs.bv = true := by
    rw [bitVec_smulOverflow_iff hw]
    simp only [IScalar.min, IScalar.max] at hmin hmax
    rw [IScalar.val, IScalar.val] at hmin hmax
    exact fun hbad => hbad ⟨hmin, by omega⟩
  rw [IScalar.mulWrap, IScalar.val, BitVec.toInt_mul_of_not_smulOverflow hnov]; rfl

theorem IScalar.addUnchecked_err_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.addUnchecked lhs rhs = .error .undef ↔
      IScalar.canRepresent ptrBits ty (lhs.val + rhs.val) = false := by
  unfold IScalar.addUnchecked IScalar.add ScalarResult.toUb ScalarResult.ofOption IScalar.ofInt?
  cases IScalar.canRepresent ptrBits ty (lhs.val + rhs.val) <;> simp

theorem IScalar.subUnchecked_err_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.subUnchecked lhs rhs = .error .undef ↔
      IScalar.canRepresent ptrBits ty (lhs.val - rhs.val) = false := by
  unfold IScalar.subUnchecked IScalar.sub ScalarResult.toUb ScalarResult.ofOption IScalar.ofInt?
  cases IScalar.canRepresent ptrBits ty (lhs.val - rhs.val) <;> simp

theorem IScalar.mulUnchecked_err_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.mulUnchecked lhs rhs = .error .undef ↔
      IScalar.canRepresent ptrBits ty (lhs.val * rhs.val) = false := by
  unfold IScalar.mulUnchecked IScalar.mul ScalarResult.toUb ScalarResult.ofOption IScalar.ofInt?
  cases IScalar.canRepresent ptrBits ty (lhs.val * rhs.val) <;> simp

theorem IScalar.divWrap_err_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.divWrap lhs rhs = .error .undef ↔
      rhs.val = 0 ∨ (lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) := by
  unfold IScalar.divWrap
  by_cases hz : rhs.val = 0
  · simp [hz]
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov]
    · have hcond : (rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1)) = false := by
        rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
          beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · exact ⟨hz, Or.inr fun hr => hov ⟨hl, hr⟩⟩
        · exact ⟨hz, Or.inl hl⟩
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_or]
      exact ⟨hz, hov⟩

theorem IScalar.remWrap_err_iff {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.remWrap lhs rhs = .error .undef ↔
      rhs.val = 0 ∨ (lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) := by
  unfold IScalar.remWrap
  by_cases hz : rhs.val = 0
  · simp [hz]
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov]
    · have hcond : (rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1)) = false := by
        rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
          beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · exact ⟨hz, Or.inr fun hr => hov ⟨hl, hr⟩⟩
        · exact ⟨hz, Or.inl hl⟩
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_or]
      exact ⟨hz, hov⟩

theorem IScalar.div_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs z : IScalar ptrBits ty} (h : IScalar.div lhs rhs = .ok z) :
    rhs.val ≠ 0 ∧ ¬(lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) ∧
      z.val = Int.tdiv lhs.val rhs.val := by
  unfold IScalar.div at h
  by_cases hz : rhs.val = 0
  · simp [hz] at h
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov] at h
    · have hcond1 : (rhs.val == 0) = false := beq_false_of_ne hz
      have hcond2 : (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · right; exact fun hr => hov ⟨hl, hr⟩
        · left; exact hl
      rw [hcond1, hcond2] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hne_bv : lhs.bv ≠ BitVec.intMin (IntTy.numBits ptrBits ty) ∨ rhs.bv ≠ -1 := by
        by_cases h1 : lhs.bv = BitVec.intMin (IntTy.numBits ptrBits ty)
        · right; intro h2; apply hov
          refine ⟨?_, ?_⟩
          · rw [IScalar.val, h1, BitVec.toInt_intMin_of_pos hw, IScalar.min]
          · rw [IScalar.val, h2]; exact bitVec_toInt_negOne hw
        · left; exact h1
      refine ⟨hz, hov, ?_⟩
      rw [IScalar.val, IScalar.val, IScalar.val]
      exact BitVec.toInt_sdiv_of_ne_or_ne (a := lhs.bv) (b := rhs.bv) hne_bv

theorem IScalar.rem_val {ty : MiniRust.LLBC.IntTy} (_hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs z : IScalar ptrBits ty} (h : IScalar.rem lhs rhs = .ok z) :
    rhs.val ≠ 0 ∧ ¬(lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) ∧
      z.val = Int.tmod lhs.val rhs.val := by
  unfold IScalar.rem at h
  by_cases hz : rhs.val = 0
  · simp [hz] at h
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov] at h
    · have hcond1 : (rhs.val == 0) = false := beq_false_of_ne hz
      have hcond2 : (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · right; exact fun hr => hov ⟨hl, hr⟩
        · left; exact hl
      rw [hcond1, hcond2] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨hz, hov, ?_⟩
      rw [IScalar.val, IScalar.val, IScalar.val]
      exact BitVec.toInt_srem lhs.bv rhs.bv

theorem IScalar.divWrap_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs z : IScalar ptrBits ty} (h : IScalar.divWrap lhs rhs = .ok z) :
    rhs.val ≠ 0 ∧ ¬(lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) ∧
      z.val = Int.tdiv lhs.val rhs.val := by
  unfold IScalar.divWrap at h
  by_cases hz : rhs.val = 0
  · simp [hz] at h
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov] at h
    · have hcond : (rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1)) = false := by
        rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
          beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · exact ⟨hz, Or.inr fun hr => hov ⟨hl, hr⟩⟩
        · exact ⟨hz, Or.inl hl⟩
      rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hdiv : IScalar.div lhs rhs = .ok ⟨lhs.bv.sdiv rhs.bv⟩ := by
        unfold IScalar.div
        have h1 : (rhs.val == 0) = false := beq_false_of_ne hz
        have h2 : (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          by_cases hl : lhs.val = IScalar.min ptrBits ty
          · right; exact fun hr => hov ⟨hl, hr⟩
          · left; exact hl
        rw [h1, h2]; rfl
      exact IScalar.div_val hw hdiv

theorem IScalar.remWrap_val {ty : MiniRust.LLBC.IntTy} (hw : 0 < IntTy.numBits ptrBits ty)
    {lhs rhs z : IScalar ptrBits ty} (h : IScalar.remWrap lhs rhs = .ok z) :
    rhs.val ≠ 0 ∧ ¬(lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1) ∧
      z.val = Int.tmod lhs.val rhs.val := by
  unfold IScalar.remWrap at h
  by_cases hz : rhs.val = 0
  · simp [hz] at h
  · by_cases hov : lhs.val = IScalar.min ptrBits ty ∧ rhs.val = -1
    · simp [hov] at h
    · have hcond : (rhs.val == 0 || (lhs.val == IScalar.min ptrBits ty && rhs.val == -1)) = false := by
        rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne,
          beq_eq_false_iff_ne]
        by_cases hl : lhs.val = IScalar.min ptrBits ty
        · exact ⟨hz, Or.inr fun hr => hov ⟨hl, hr⟩⟩
        · exact ⟨hz, Or.inl hl⟩
      rw [hcond] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hrem : IScalar.rem lhs rhs = .ok ⟨lhs.bv.srem rhs.bv⟩ := by
        unfold IScalar.rem
        have h1 : (rhs.val == 0) = false := beq_false_of_ne hz
        have h2 : (lhs.val == IScalar.min ptrBits ty && rhs.val == -1) = false := by
          rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
          by_cases hl : lhs.val = IScalar.min ptrBits ty
          · right; exact fun hr => hov ⟨hl, hr⟩
          · left; exact hl
        rw [h1, h2]; rfl
      exact IScalar.rem_val hw hrem

theorem IScalar.overflowingAdd_eq {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (lhs rhs : IScalar ptrBits ty) :
    IScalar.overflowingAdd lhs rhs =
      (IScalar.addWrap lhs rhs, !IScalar.canRepresent ptrBits ty (lhs.val + rhs.val)) := by
  unfold IScalar.overflowingAdd IScalar.addWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_saddOverflow_iff hw, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (IScalar.canRepresent_iff_of_pos hw _)]
  simp only [IScalar.min, IScalar.max, IScalar.val]; omega

theorem IScalar.overflowingSub_eq {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (lhs rhs : IScalar ptrBits ty) :
    IScalar.overflowingSub lhs rhs =
      (IScalar.subWrap lhs rhs, !IScalar.canRepresent ptrBits ty (lhs.val - rhs.val)) := by
  unfold IScalar.overflowingSub IScalar.subWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_ssubOverflow_iff hw, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (IScalar.canRepresent_iff_of_pos hw _)]
  simp only [IScalar.min, IScalar.max, IScalar.val]; omega

theorem IScalar.overflowingMul_eq {ty : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits ty) (lhs rhs : IScalar ptrBits ty) :
    IScalar.overflowingMul lhs rhs =
      (IScalar.mulWrap lhs rhs, !IScalar.canRepresent ptrBits ty (lhs.val * rhs.val)) := by
  unfold IScalar.overflowingMul IScalar.mulWrap
  congr 1; apply Bool.eq_iff_iff.mpr
  rw [bitVec_smulOverflow_iff hw, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    not_congr (IScalar.canRepresent_iff_of_pos hw _)]
  simp only [IScalar.min, IScalar.max, IScalar.val]; omega

/-! ### Shifts Across All `OverflowMode`s -/

/-- Mode-dispatched unsigned left shift with `Nat` shift count. -/
def UScalar.shlModeNat {ty : MiniRust.LLBC.UIntTy} (mode : OverflowMode)
    (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) :=
  match mode with
  | .Wrap => .ok (UScalar.shlWrap lhs rhs) | .Panic => UScalar.shl lhs rhs | .UB => UScalar.shlUnchecked lhs rhs

/-- Mode-dispatched unsigned right shift with `Nat` shift count. -/
def UScalar.shrModeNat {ty : MiniRust.LLBC.UIntTy} (mode : OverflowMode)
    (lhs : UScalar ptrBits ty) (rhs : Nat) : ScalarResult (UScalar ptrBits ty) :=
  match mode with
  | .Wrap => .ok (UScalar.shrWrap lhs rhs) | .Panic => UScalar.shr lhs rhs | .UB => UScalar.shrUnchecked lhs rhs

/-- Mode-dispatched signed left shift with `Nat` shift count. -/
def IScalar.shlModeNat {ty : MiniRust.LLBC.IntTy} (mode : OverflowMode)
    (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) :=
  match mode with
  | .Wrap => .ok (IScalar.shlWrap lhs rhs) | .Panic => IScalar.shl lhs rhs | .UB => IScalar.shlUnchecked lhs rhs

/-- Mode-dispatched signed right shift with `Nat` shift count. -/
def IScalar.shrModeNat {ty : MiniRust.LLBC.IntTy} (mode : OverflowMode)
    (lhs : IScalar ptrBits ty) (rhs : Nat) : ScalarResult (IScalar ptrBits ty) :=
  match mode with
  | .Wrap => .ok (IScalar.shrWrap lhs rhs) | .Panic => IScalar.shr lhs rhs | .UB => IScalar.shrUnchecked lhs rhs

theorem UScalar.shl_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shl lhs rhs = .error .integerOverflow ↔ UIntTy.numBits ptrBits ty ≤ rhs := by
  unfold UScalar.shl; by_cases h : rhs < UIntTy.numBits ptrBits ty <;> simp [h, Nat.le_of_not_lt]

theorem UScalar.shl_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs z : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shl lhs rhs = .ok z ↔ rhs < UIntTy.numBits ptrBits ty ∧ z.bv = lhs.bv.shiftLeft rhs := by
  unfold UScalar.shl
  by_cases h : rhs < UIntTy.numBits ptrBits ty
  · simp [h, UScalar.eq_iff_bv_eq, eq_comm]
  · simp [h]

theorem UScalar.shl_toNat {ty : MiniRust.LLBC.UIntTy} {lhs z : UScalar ptrBits ty} {rhs : Nat}
    (h : UScalar.shl lhs rhs = .ok z) :
    z.toNat = (lhs.toNat * 2 ^ rhs) % 2 ^ UIntTy.numBits ptrBits ty := by
  obtain ⟨_, hbv⟩ := (UScalar.shl_ok_iff lhs z rhs).mp h
  simp [UScalar.toNat, hbv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem UScalar.shlWrap_toNat {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    (UScalar.shlWrap lhs rhs).toNat =
      (lhs.toNat * 2 ^ (rhs % UIntTy.numBits ptrBits ty)) % 2 ^ UIntTy.numBits ptrBits ty := by
  simp [UScalar.shlWrap, UScalar.toNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem UScalar.shlWrap_val {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    (UScalar.shlWrap lhs rhs).val =
      (lhs.val * (2 : Int) ^ (rhs % UIntTy.numBits ptrBits ty)) % (2 : Int) ^ UIntTy.numBits ptrBits ty := by
  rw [UScalar.val_eq_toNat, UScalar.shlWrap_toNat]; push_cast; rfl

theorem UScalar.shlUnchecked_err_iff {ty : MiniRust.LLBC.UIntTy}
    (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shlUnchecked lhs rhs = .error .undef ↔ UIntTy.numBits ptrBits ty ≤ rhs := by
  unfold UScalar.shlUnchecked UScalar.shl ScalarResult.toUb
  by_cases h : rhs < UIntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem UScalar.shlUncheckedInt_err_iff {ty : MiniRust.LLBC.UIntTy}
    (lhs : UScalar ptrBits ty) (rhs : Int) :
    UScalar.shlUncheckedInt lhs rhs = .error .undef ↔
      rhs < 0 ∨ Int.ofNat (UIntTy.numBits ptrBits ty) ≤ rhs := by
  unfold UScalar.shlUncheckedInt UScalar.shlInt ScalarResult.toUb
  by_cases h : 0 ≤ rhs ∧ rhs < Int.ofNat (UIntTy.numBits ptrBits ty)
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨Int.not_lt.mpr h.1, Int.not_le.mpr h.2⟩
  · have hcond : (decide (0 ≤ rhs) && decide (rhs < Int.ofNat (UIntTy.numBits ptrBits ty))) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h0 : 0 ≤ rhs
      · right; exact fun h1 => h ⟨h0, h1⟩
      · left; exact h0
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    by_cases h0 : rhs < 0
    · left; exact h0
    · right; have hge : 0 ≤ rhs := by omega
      exact Int.not_lt.mp fun hlt => h ⟨hge, hlt⟩

theorem UScalar.shr_err_iff {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shr lhs rhs = .error .integerOverflow ↔ UIntTy.numBits ptrBits ty ≤ rhs := by
  unfold UScalar.shr
  by_cases h : rhs < UIntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem UScalar.shr_ok_iff {ty : MiniRust.LLBC.UIntTy} (lhs z : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shr lhs rhs = .ok z ↔ rhs < UIntTy.numBits ptrBits ty ∧ z.bv = lhs.bv.ushiftRight rhs := by
  unfold UScalar.shr
  by_cases h : rhs < UIntTy.numBits ptrBits ty
  · simp [h, UScalar.eq_iff_bv_eq, eq_comm]
  · simp [h]

theorem UScalar.shr_toNat {ty : MiniRust.LLBC.UIntTy} {lhs z : UScalar ptrBits ty} {rhs : Nat}
    (h : UScalar.shr lhs rhs = .ok z) : z.toNat = lhs.toNat / 2 ^ rhs := by
  obtain ⟨_, hbv⟩ := (UScalar.shr_ok_iff lhs z rhs).mp h
  simp [UScalar.toNat, hbv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem UScalar.shrWrap_toNat {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    (UScalar.shrWrap lhs rhs).toNat = lhs.toNat / 2 ^ (rhs % UIntTy.numBits ptrBits ty) := by
  simp [UScalar.shrWrap, UScalar.toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem UScalar.shrWrap_val {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    (UScalar.shrWrap lhs rhs).val =
      Int.fdiv lhs.val ((2 : Int) ^ (rhs % UIntTy.numBits ptrBits ty)) := by
  rw [UScalar.val_eq_toNat, UScalar.shrWrap_toNat, Int.ofNat_eq_natCast, Int.natCast_ediv,
    Int.fdiv_eq_ediv]
  have hle : (0 : Int) ≤ (2 : Int) ^ (rhs % UIntTy.numBits ptrBits ty) :=
    Int.le_of_lt (two_pow_pos_int _)
  push_cast
  simp [hle, UScalar.val, UScalar.toNat]

theorem UScalar.shrUnchecked_err_iff {ty : MiniRust.LLBC.UIntTy}
    (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shrUnchecked lhs rhs = .error .undef ↔ UIntTy.numBits ptrBits ty ≤ rhs := by
  unfold UScalar.shrUnchecked UScalar.shr ScalarResult.toUb
  by_cases h : rhs < UIntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem UScalar.shrUncheckedInt_err_iff {ty : MiniRust.LLBC.UIntTy}
    (lhs : UScalar ptrBits ty) (rhs : Int) :
    UScalar.shrUncheckedInt lhs rhs = .error .undef ↔
      rhs < 0 ∨ Int.ofNat (UIntTy.numBits ptrBits ty) ≤ rhs := by
  unfold UScalar.shrUncheckedInt UScalar.shrInt ScalarResult.toUb
  by_cases h : 0 ≤ rhs ∧ rhs < Int.ofNat (UIntTy.numBits ptrBits ty)
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨Int.not_lt.mpr h.1, Int.not_le.mpr h.2⟩
  · have hcond : (decide (0 ≤ rhs) && decide (rhs < Int.ofNat (UIntTy.numBits ptrBits ty))) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h0 : 0 ≤ rhs
      · right; exact fun h1 => h ⟨h0, h1⟩
      · left; exact h0
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    by_cases h0 : rhs < 0
    · left; exact h0
    · right; have hge : 0 ≤ rhs := by omega
      exact Int.not_lt.mp fun hlt => h ⟨hge, hlt⟩

theorem IScalar.shl_err_iff {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shl lhs rhs = .error .integerOverflow ↔ IntTy.numBits ptrBits ty ≤ rhs := by
  unfold IScalar.shl
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem IScalar.shl_ok_iff {ty : MiniRust.LLBC.IntTy} (lhs z : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shl lhs rhs = .ok z ↔ rhs < IntTy.numBits ptrBits ty ∧ z.bv = lhs.bv.shiftLeft rhs := by
  unfold IScalar.shl
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h, IScalar.eq_iff_bv_eq, eq_comm]
  · simp [h]

theorem IScalar.shl_val {ty : MiniRust.LLBC.IntTy} {lhs z : IScalar ptrBits ty} {rhs : Nat}
    (h : IScalar.shl lhs rhs = .ok z) :
    z.val = (lhs.val * (2 : Int) ^ rhs).bmod (2 ^ IntTy.numBits ptrBits ty) := by
  obtain ⟨_, hbv⟩ := (IScalar.shl_ok_iff lhs z rhs).mp h
  rw [IScalar.val, hbv, show lhs.bv.shiftLeft rhs = lhs.bv <<< rhs from rfl,
    BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq, IScalar.val]

theorem IScalar.shlWrap_val {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    (IScalar.shlWrap lhs rhs).val =
      (lhs.val * (2 : Int) ^ (rhs % IntTy.numBits ptrBits ty)).bmod (2 ^ IntTy.numBits ptrBits ty) := by
  rw [IScalar.shlWrap, IScalar.val,
    show lhs.bv.shiftLeft (rhs % IntTy.numBits ptrBits ty) =
      lhs.bv <<< (rhs % IntTy.numBits ptrBits ty) from rfl,
    BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod, Int.shiftLeft_eq, IScalar.val]

theorem IScalar.shlUnchecked_err_iff {ty : MiniRust.LLBC.IntTy}
    (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shlUnchecked lhs rhs = .error .undef ↔ IntTy.numBits ptrBits ty ≤ rhs := by
  unfold IScalar.shlUnchecked IScalar.shl ScalarResult.toUb
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem IScalar.shlUncheckedInt_err_iff {ty : MiniRust.LLBC.IntTy}
    (lhs : IScalar ptrBits ty) (rhs : Int) :
    IScalar.shlUncheckedInt lhs rhs = .error .undef ↔
      rhs < 0 ∨ Int.ofNat (IntTy.numBits ptrBits ty) ≤ rhs := by
  unfold IScalar.shlUncheckedInt IScalar.shlInt ScalarResult.toUb
  by_cases h : 0 ≤ rhs ∧ rhs < Int.ofNat (IntTy.numBits ptrBits ty)
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨Int.not_lt.mpr h.1, Int.not_le.mpr h.2⟩
  · have hcond : (decide (0 ≤ rhs) && decide (rhs < Int.ofNat (IntTy.numBits ptrBits ty))) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h0 : 0 ≤ rhs
      · right; exact fun h1 => h ⟨h0, h1⟩
      · left; exact h0
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    by_cases h0 : rhs < 0
    · left; exact h0
    · right; have hge : 0 ≤ rhs := by omega
      exact Int.not_lt.mp fun hlt => h ⟨hge, hlt⟩

theorem IScalar.shr_err_iff {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shr lhs rhs = .error .integerOverflow ↔ IntTy.numBits ptrBits ty ≤ rhs := by
  unfold IScalar.shr
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem IScalar.shr_ok_iff {ty : MiniRust.LLBC.IntTy} (lhs z : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shr lhs rhs = .ok z ↔ rhs < IntTy.numBits ptrBits ty ∧ z.bv = lhs.bv.sshiftRight rhs := by
  unfold IScalar.shr
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h, IScalar.eq_iff_bv_eq, eq_comm]
  · simp [h]

theorem IScalar.shr_val {ty : MiniRust.LLBC.IntTy} {lhs z : IScalar ptrBits ty} {rhs : Nat}
    (h : IScalar.shr lhs rhs = .ok z) :
    z.val = Int.fdiv lhs.val ((2 : Int) ^ rhs) := by
  obtain ⟨_, hbv⟩ := (IScalar.shr_ok_iff lhs z rhs).mp h
  rw [IScalar.val, hbv, BitVec.toInt_sshiftRight, IScalar.val, Int.shiftRight_eq_div_pow,
    Int.fdiv_eq_ediv]
  have hle : (0 : Int) ≤ (2 : Int) ^ rhs := Int.le_of_lt (two_pow_pos_int rhs)
  simp [hle]

theorem IScalar.shrWrap_val {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    (IScalar.shrWrap lhs rhs).val =
      Int.fdiv lhs.val ((2 : Int) ^ (rhs % IntTy.numBits ptrBits ty)) := by
  rw [IScalar.shrWrap, IScalar.val, BitVec.toInt_sshiftRight, IScalar.val, Int.shiftRight_eq_div_pow,
    Int.fdiv_eq_ediv]
  have hle : (0 : Int) ≤ (2 : Int) ^ (rhs % IntTy.numBits ptrBits ty) :=
    Int.le_of_lt (two_pow_pos_int _)
  simp [hle]

theorem IScalar.shrUnchecked_err_iff {ty : MiniRust.LLBC.IntTy}
    (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shrUnchecked lhs rhs = .error .undef ↔ IntTy.numBits ptrBits ty ≤ rhs := by
  unfold IScalar.shrUnchecked IScalar.shr ScalarResult.toUb
  by_cases h : rhs < IntTy.numBits ptrBits ty
  · simp [h]
  · simp [h]; omega

theorem IScalar.shrUncheckedInt_err_iff {ty : MiniRust.LLBC.IntTy}
    (lhs : IScalar ptrBits ty) (rhs : Int) :
    IScalar.shrUncheckedInt lhs rhs = .error .undef ↔
      rhs < 0 ∨ Int.ofNat (IntTy.numBits ptrBits ty) ≤ rhs := by
  unfold IScalar.shrUncheckedInt IScalar.shrInt ScalarResult.toUb
  by_cases h : 0 ≤ rhs ∧ rhs < Int.ofNat (IntTy.numBits ptrBits ty)
  · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨Int.not_lt.mpr h.1, Int.not_le.mpr h.2⟩
  · have hcond : (decide (0 ≤ rhs) && decide (rhs < Int.ofNat (IntTy.numBits ptrBits ty))) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
      by_cases h0 : 0 ≤ rhs
      · right; exact fun h1 => h ⟨h0, h1⟩
      · left; exact h0
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    by_cases h0 : rhs < 0
    · left; exact h0
    · right; have hge : 0 ≤ rhs := by omega
      exact Int.not_lt.mp fun hlt => h ⟨hge, hlt⟩

end ArithAndShiftTheorems

/-! ## 4. Casts Matching Rust `as` Semantics (`Int ↔ Int`, `Bool → Int`, `Char ↔ U32/U8`) -/

section Casts

variable {ptrBits : Nat}

@[simp] theorem UScalar.castU_bv {src : MiniRust.LLBC.UIntTy} (dst : MiniRust.LLBC.UIntTy)
    (x : UScalar ptrBits src) :
    (x.castU dst).bv = x.bv.setWidth (UIntTy.numBits ptrBits dst) := rfl

@[simp] theorem UScalar.castI_bv {src : MiniRust.LLBC.UIntTy} (dst : MiniRust.LLBC.IntTy)
    (x : UScalar ptrBits src) :
    (x.castI dst).bv = x.bv.setWidth (IntTy.numBits ptrBits dst) := rfl

@[simp] theorem IScalar.castU_bv {src : MiniRust.LLBC.IntTy} (dst : MiniRust.LLBC.UIntTy)
    (x : IScalar ptrBits src) :
    (x.castU dst).bv = x.bv.signExtend (UIntTy.numBits ptrBits dst) := rfl

@[simp] theorem IScalar.castI_bv {src : MiniRust.LLBC.IntTy} (dst : MiniRust.LLBC.IntTy)
    (x : IScalar ptrBits src) :
    (x.castI dst).bv = x.bv.signExtend (IntTy.numBits ptrBits dst) := rfl

@[simp] theorem UScalar.castU_self {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    x.castU ty = x := by apply UScalar.ext; simp [UScalar.castU]

@[simp] theorem IScalar.castI_self {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    x.castI ty = x := by apply IScalar.ext; simp [IScalar.castI]

theorem UScalar.castU_toNat {src : MiniRust.LLBC.UIntTy} (dst : MiniRust.LLBC.UIntTy)
    (x : UScalar ptrBits src) :
    (x.castU dst).toNat = x.toNat % 2 ^ UIntTy.numBits ptrBits dst := by
  simp [UScalar.toNat, BitVec.toNat_setWidth]

theorem UScalar.castU_val {src : MiniRust.LLBC.UIntTy} (dst : MiniRust.LLBC.UIntTy)
    (x : UScalar ptrBits src) :
    (x.castU dst).val = x.val % (2 : Int) ^ UIntTy.numBits ptrBits dst := by
  rw [UScalar.val_eq_toNat, UScalar.castU_toNat]; push_cast; rfl

theorem UScalar.castU_val_of_lt {src : MiniRust.LLBC.UIntTy} {dst : MiniRust.LLBC.UIntTy}
    {x : UScalar ptrBits src} (h : x.val < (2 : Int) ^ UIntTy.numBits ptrBits dst) :
    (x.castU dst).val = x.val := by
  rw [UScalar.castU_val, Int.emod_eq_of_lt x.val_nonneg h]

theorem UScalar.castU_val_of_le {src : MiniRust.LLBC.UIntTy} {dst : MiniRust.LLBC.UIntTy}
    (hle : UIntTy.numBits ptrBits src ≤ UIntTy.numBits ptrBits dst) (x : UScalar ptrBits src) :
    (x.castU dst).val = x.val := by
  apply UScalar.castU_val_of_lt
  have h1 := x.val_lt
  have h2 : (2 : Int) ^ UIntTy.numBits ptrBits src ≤ (2 : Int) ^ UIntTy.numBits ptrBits dst := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) hle
  omega

theorem UScalar.castI_val {src : MiniRust.LLBC.UIntTy} (dst : MiniRust.LLBC.IntTy)
    (x : UScalar ptrBits src) :
    (x.castI dst).val = x.val.bmod (2 ^ IntTy.numBits ptrBits dst) := by
  simp [UScalar.val, IScalar.val, UScalar.castI_bv, BitVec.toInt_setWidth]

theorem UScalar.castI_val_of_lt {src : MiniRust.LLBC.UIntTy} {dst : MiniRust.LLBC.IntTy}
    (hw : 0 < IntTy.numBits ptrBits dst) {x : UScalar ptrBits src}
    (h : x.val < (2 : Int) ^ (IntTy.numBits ptrBits dst - 1)) :
    (x.castI dst).val = x.val := by
  rw [UScalar.castI_val, Int.bmod_def]
  have hpow : (2 : Int) ^ IntTy.numBits ptrBits dst =
      2 * (2 : Int) ^ (IntTy.numBits ptrBits dst - 1) := by
    conv => lhs; rw [show IntTy.numBits ptrBits dst = (IntTy.numBits ptrBits dst - 1) + 1 by omega]
    rw [Int.pow_succ, Int.mul_comm]
  have hhalf : ((2 : Int) ^ IntTy.numBits ptrBits dst + 1) / 2 =
      (2 : Int) ^ (IntTy.numBits ptrBits dst - 1) := by rw [hpow]; omega
  have hpos := two_pow_pos_int (IntTy.numBits ptrBits dst - 1)
  have hmod : x.val % (2 : Int) ^ IntTy.numBits ptrBits dst = x.val :=
    Int.emod_eq_of_lt x.val_nonneg (by omega)
  push_cast
  rw [hmod, hhalf]
  split <;> omega

theorem IScalar.castI_val {src : MiniRust.LLBC.IntTy} (dst : MiniRust.LLBC.IntTy)
    (x : IScalar ptrBits src) :
    (x.castI dst).val =
      if IntTy.numBits ptrBits src ≤ IntTy.numBits ptrBits dst then x.val
      else x.val.bmod (2 ^ IntTy.numBits ptrBits dst) := by
  by_cases hle : IntTy.numBits ptrBits src ≤ IntTy.numBits ptrBits dst
  · simp only [hle, ↓reduceIte, IScalar.val, IScalar.castI_bv]
    exact BitVec.toInt_signExtend_of_le hle
  · simp only [hle, ↓reduceIte, IScalar.val, IScalar.castI_bv]
    have hge : IntTy.numBits ptrBits dst ≤ IntTy.numBits ptrBits src := Nat.le_of_not_ge hle
    rw [BitVec.signExtend_eq_setWidth_of_le _ hge, BitVec.toInt_setWidth]
    change (Int.ofNat x.bv.toNat).bmod (2 ^ IntTy.numBits ptrBits dst) =
      x.bv.toInt.bmod (2 ^ IntTy.numBits ptrBits dst)
    rw [BitVec.toInt_eq_toNat_bmod]
    have hdvd : 2 ^ IntTy.numBits ptrBits dst ∣ 2 ^ IntTy.numBits ptrBits src :=
      Nat.pow_dvd_pow 2 hge
    exact (Int.bmod_bmod_of_dvd hdvd).symm

theorem IScalar.castI_val_of_le {src : MiniRust.LLBC.IntTy} {dst : MiniRust.LLBC.IntTy}
    (hle : IntTy.numBits ptrBits src ≤ IntTy.numBits ptrBits dst) (x : IScalar ptrBits src) :
    (x.castI dst).val = x.val := by
  rw [IScalar.val, IScalar.castI_bv, BitVec.toInt_signExtend_of_le hle]; rfl

theorem IScalar.castU_val {src : MiniRust.LLBC.IntTy} (dst : MiniRust.LLBC.UIntTy)
    (x : IScalar ptrBits src) :
    (x.castU dst).val = (x.bv.signExtend (UIntTy.numBits ptrBits dst)).toNat := by
  simp [UScalar.val, IScalar.castU]

theorem IScalar.castU_val_of_nonneg_lt {src : MiniRust.LLBC.IntTy} {dst : MiniRust.LLBC.UIntTy}
    (hsrc : 0 < IntTy.numBits ptrBits src) {x : IScalar ptrBits src}
    (h0 : 0 ≤ x.val) (hlt : x.val < (2 : Int) ^ UIntTy.numBits ptrBits dst) :
    (x.castU dst).val = x.val := by
  have hmsb : x.bv.msb = false := by
    rw [BitVec.msb_eq_toInt]
    exact decide_eq_false (by rw [IScalar.val] at h0; exact Int.not_lt.mpr h0)
  rw [UScalar.val, IScalar.castU_bv, BitVec.signExtend_eq_setWidth_of_msb_false hmsb,
    BitVec.toNat_setWidth]
  have hpow : 2 ^ IntTy.numBits ptrBits src = 2 * 2 ^ (IntTy.numBits ptrBits src - 1) := by
    conv => lhs; rw [show IntTy.numBits ptrBits src = (IntTy.numBits ptrBits src - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hnonneg : x.bv.toNat < 2 ^ (IntTy.numBits ptrBits src - 1) := by
    rcases Nat.lt_or_ge x.bv.toNat (2 ^ (IntTy.numBits ptrBits src - 1)) with hlt1 | hge1
    · exact hlt1
    · exfalso
      have hneg : x.bv.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hnot : ¬ (2 * x.bv.toNat < 2 ^ IntTy.numBits ptrBits src) := by omega
        simp only [hnot, ↓reduceIte]
        have := x.bv.isLt; omega
      exact Int.not_lt.mpr h0 hneg
  have htoNat : Int.ofNat x.bv.toNat = x.val := by
    rw [IScalar.val, BitVec.toInt_eq_toNat_of_lt (by omega)]; rfl
  have hnat_lt : x.bv.toNat < 2 ^ UIntTy.numBits ptrBits dst := by
    have : Int.ofNat x.bv.toNat < Int.ofNat (2 ^ UIntTy.numBits ptrBits dst) := by
      rw [htoNat, int_ofNat_two_pow]; exact hlt
    exact Int.ofNat_lt.mp this
  rw [Nat.mod_eq_of_lt hnat_lt, htoNat]

/-! ### `Bool → UScalar / IScalar` Casts (`b as uN` / `b as iN`) -/

def Bool.toUScalar (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (b : Bool) : UScalar ptrBits ty :=
  ⟨if b then 1 else 0⟩

def Bool.toIScalar (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (b : Bool) : IScalar ptrBits ty :=
  ⟨if b then 1 else 0⟩

abbrev Bool.toU8 (b : Bool) : U8 := Bool.toUScalar 64 .U8 b
abbrev Bool.toU16 (b : Bool) : U16 := Bool.toUScalar 64 .U16 b
abbrev Bool.toU32 (b : Bool) : U32 := Bool.toUScalar 64 .U32 b
abbrev Bool.toU64 (b : Bool) : U64 := Bool.toUScalar 64 .U64 b
abbrev Bool.toU128 (b : Bool) : U128 := Bool.toUScalar 64 .U128 b
abbrev Bool.toUsize (b : Bool) : Usize := Bool.toUScalar 64 .Usize b

abbrev Bool.toI8 (b : Bool) : I8 := Bool.toIScalar 64 .I8 b
abbrev Bool.toI16 (b : Bool) : I16 := Bool.toIScalar 64 .I16 b
abbrev Bool.toI32 (b : Bool) : I32 := Bool.toIScalar 64 .I32 b
abbrev Bool.toI64 (b : Bool) : I64 := Bool.toIScalar 64 .I64 b
abbrev Bool.toI128 (b : Bool) : I128 := Bool.toIScalar 64 .I128 b
abbrev Bool.toIsize (b : Bool) : Isize := Bool.toIScalar 64 .Isize b

@[simp] theorem Bool.toUScalar_bv (ty : MiniRust.LLBC.UIntTy) (b : Bool) :
    (Bool.toUScalar ptrBits ty b).bv = if b then 1 else 0 := rfl
@[simp] theorem Bool.toIScalar_bv (ty : MiniRust.LLBC.IntTy) (b : Bool) :
    (Bool.toIScalar ptrBits ty b).bv = if b then 1 else 0 := rfl

theorem Bool.toUScalar_toNat {ty : MiniRust.LLBC.UIntTy}
    (hw : 0 < UIntTy.numBits ptrBits ty) (b : Bool) :
    (Bool.toUScalar ptrBits ty b).toNat = if b then 1 else 0 := by
  cases b
  · simp [Bool.toUScalar, UScalar.toNat]
  · simp only [Bool.toUScalar, ↓reduceIte, UScalar.toNat]
    change (1#(UIntTy.numBits ptrBits ty)).toNat = 1
    rw [BitVec.toNat_ofNat]
    have h2 : 1 < 2 ^ UIntTy.numBits ptrBits ty := by
      have : 2 ^ 1 ≤ 2 ^ UIntTy.numBits ptrBits ty := Nat.pow_le_pow_right (by decide) hw
      omega
    exact Nat.mod_eq_of_lt h2

theorem Bool.toUScalar_val {ty : MiniRust.LLBC.UIntTy}
    (hw : 0 < UIntTy.numBits ptrBits ty) (b : Bool) :
    (Bool.toUScalar ptrBits ty b).val = if b then 1 else 0 := by
  rw [UScalar.val_eq_toNat, Bool.toUScalar_toNat hw]; cases b <;> rfl

theorem Bool.toIScalar_val {ty : MiniRust.LLBC.IntTy}
    (hw : 1 < IntTy.numBits ptrBits ty) (b : Bool) :
    (Bool.toIScalar ptrBits ty b).val = if b then 1 else 0 := by
  cases b
  · simp [Bool.toIScalar, IScalar.val]
  · simp only [Bool.toIScalar, ↓reduceIte, IScalar.val]
    change (1#(IntTy.numBits ptrBits ty)).toInt = 1
    rw [BitVec.toInt_one]
    simp [hw]

@[simp] theorem Bool.toU8_val (b : Bool) : (Bool.toU8 b).val = if b then 1 else 0 :=
  Bool.toUScalar_val (by decide) b
@[simp] theorem Bool.toU32_val (b : Bool) : (Bool.toU32 b).val = if b then 1 else 0 :=
  Bool.toUScalar_val (by decide) b
@[simp] theorem Bool.toU64_val (b : Bool) : (Bool.toU64 b).val = if b then 1 else 0 :=
  Bool.toUScalar_val (by decide) b
@[simp] theorem Bool.toUsize_val (b : Bool) : (Bool.toUsize b).val = if b then 1 else 0 :=
  Bool.toUScalar_val (by decide) b
@[simp] theorem Bool.toI8_val (b : Bool) : (Bool.toI8 b).val = if b then 1 else 0 :=
  Bool.toIScalar_val (by decide) b
@[simp] theorem Bool.toI32_val (b : Bool) : (Bool.toI32 b).val = if b then 1 else 0 :=
  Bool.toIScalar_val (by decide) b
@[simp] theorem Bool.toI64_val (b : Bool) : (Bool.toI64 b).val = if b then 1 else 0 :=
  Bool.toIScalar_val (by decide) b
@[simp] theorem Bool.toIsize_val (b : Bool) : (Bool.toIsize b).val = if b then 1 else 0 :=
  Bool.toIScalar_val (by decide) b

/-! ### `Char ↔ U32 / U8` Casts Matching Rust `as` & `char::from_u32` Semantics -/

def Char.toUScalar (ptrBits : Nat) (ty : MiniRust.LLBC.UIntTy) (c : Char) : UScalar ptrBits ty :=
  ⟨BitVec.ofNat (UIntTy.numBits ptrBits ty) c.toNat⟩

def Char.toIScalar (ptrBits : Nat) (ty : MiniRust.LLBC.IntTy) (c : Char) : IScalar ptrBits ty :=
  ⟨BitVec.ofNat (IntTy.numBits ptrBits ty) c.toNat⟩

def Char.toU32 (c : Char) : U32 := Char.toUScalar 64 .U32 c
def Char.toU8 (c : Char) : U8 := Char.toUScalar 64 .U8 c
def UScalar.u8ToChar (x : UScalar ptrBits .U8) : Char := Char.ofNat x.toNat
def U8.toChar (x : U8) : Char := Char.ofNat x.toNat
def U32.toChar? (x : U32) : Option Char :=
  if x.toNat.isValidChar then some (Char.ofNat x.toNat) else none
def U32.toCharUnchecked (x : U32) : ScalarResult Char :=
  ScalarResult.ofOption .undef (U32.toChar? x)

@[simp] theorem Char.toUScalar_bv (ty : MiniRust.LLBC.UIntTy) (c : Char) :
    (Char.toUScalar ptrBits ty c).bv = BitVec.ofNat (UIntTy.numBits ptrBits ty) c.toNat := rfl
@[simp] theorem Char.toIScalar_bv (ty : MiniRust.LLBC.IntTy) (c : Char) :
    (Char.toIScalar ptrBits ty c).bv = BitVec.ofNat (IntTy.numBits ptrBits ty) c.toNat := rfl

theorem Char.toUScalar_toNat (ty : MiniRust.LLBC.UIntTy) (c : Char) :
    (Char.toUScalar ptrBits ty c).toNat = c.toNat % 2 ^ UIntTy.numBits ptrBits ty := by
  simp [Char.toUScalar, UScalar.toNat]

theorem Char.toU32_toNat (c : Char) : (Char.toU32 c).toNat = c.toNat := by
  have hlt : c.toNat < 2 ^ 32 := by
    change c.val.toNat < 2 ^ 32
    rcases c.valid with h1 | ⟨_, h2⟩ <;> omega
  rw [Char.toU32, Char.toUScalar_toNat]
  exact Nat.mod_eq_of_lt hlt

theorem Char.toU32_val (c : Char) : (Char.toU32 c).val = Int.ofNat c.toNat := by
  rw [UScalar.val_eq_toNat, Char.toU32_toNat]

theorem Char.toU8_toNat (c : Char) : (Char.toU8 c).toNat = c.toNat % 256 := by
  rw [Char.toU8, Char.toUScalar_toNat]; rfl

theorem Char.toU8_eq_castU (c : Char) : Char.toU8 c = (Char.toU32 c).castU .U8 := by
  apply UScalar.ext; apply BitVec.eq_of_toNat_eq
  change (Char.toU8 c).toNat = ((Char.toU32 c).castU .U8).toNat
  rw [Char.toU8_toNat, UScalar.castU_toNat, Char.toU32_toNat]; rfl

private theorem char_toNat_ofNat_of_isValidChar {n : Nat} (hv : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  unfold Char.ofNat Char.ofNatAux
  simp only [hv, ↓reduceDIte, Char.toNat]
  rfl

theorem UScalar.u8ToChar_toNat (x : UScalar ptrBits .U8) :
    (UScalar.u8ToChar x).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 8 := x.toNat_lt
  have hval : x.toNat.isValidChar := by unfold Nat.isValidChar; left; omega
  exact char_toNat_ofNat_of_isValidChar hval

theorem U8.toChar_toNat (x : U8) : (U8.toChar x).toNat = x.toNat :=
  UScalar.u8ToChar_toNat x

@[simp] theorem U8.toChar_toU8 (x : U8) : Char.toU8 (U8.toChar x) = x := by
  apply UScalar.ext; apply BitVec.eq_of_toNat_eq
  change (Char.toU8 (U8.toChar x)).toNat = x.toNat
  rw [Char.toU8_toNat, U8.toChar_toNat]
  exact Nat.mod_eq_of_lt x.toNat_lt

private theorem char_ext_toNat {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  apply Char.ext
  exact congrArg UInt32.ofBitVec (BitVec.eq_of_toNat_eq (by exact h))

theorem U32.toChar?_some_iff (x : U32) (c : Char) :
    U32.toChar? x = some c ↔ x.toNat.isValidChar ∧ c.toNat = x.toNat := by
  unfold U32.toChar?
  by_cases hv : x.toNat.isValidChar
  · simp only [hv, ↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨trivial, char_toNat_ofNat_of_isValidChar hv⟩
    · rintro ⟨_, hc⟩
      apply char_ext_toNat
      exact (char_toNat_ofNat_of_isValidChar hv).trans hc.symm
  · simp [hv]

@[simp] theorem Char.toU32_toChar? (c : Char) : U32.toChar? (Char.toU32 c) = some c := by
  rw [U32.toChar?_some_iff, Char.toU32_toNat]; exact ⟨c.valid, rfl⟩

theorem U32.toCharUnchecked_ok_iff (x : U32) (c : Char) :
    U32.toCharUnchecked x = .ok c ↔ x.toNat.isValidChar ∧ c.toNat = x.toNat := by
  unfold U32.toCharUnchecked ScalarResult.ofOption
  cases h : U32.toChar? x with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hv; unfold U32.toChar? at h; simp [hv] at h
  | some c' =>
    have hc := (U32.toChar?_some_iff x c').mp h
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact hc
    · rintro ⟨_, hnat⟩; exact char_ext_toNat (hc.2.trans hnat.symm)

theorem U32.toCharUnchecked_err_iff (x : U32) :
    U32.toCharUnchecked x = .error .undef ↔ ¬ x.toNat.isValidChar := by
  unfold U32.toCharUnchecked ScalarResult.ofOption U32.toChar?
  by_cases hv : x.toNat.isValidChar <;> simp [hv]

@[simp] theorem Char.toU32_toCharUnchecked (c : Char) :
    U32.toCharUnchecked (Char.toU32 c) = .ok c := by
  simp [U32.toCharUnchecked, ScalarResult.ofOption]

end Casts

/-! ## 5. `ITree`-Lifted Helpers (`liftScalarResult`) -/

section ITreeLiftedHelpers

open _root_.ITree (Effect Subeffect ITree)
open _root_.MiniRust.Iris (termE)

theorem liftScalarResult_eq_panic_of_ne_undef {E : Effect.{0}} [termE -< E] {α : Type}
    {e : ScalarError} (hne : e ≠ .undef) :
    (liftScalarResult (.error e) : ITree E α) = Aeneas.ITree.panic := by
  cases e with
  | undef => exact absurd rfl hne
  | integerOverflow => exact liftScalarResult_integerOverflow
  | divisionByZero => exact liftScalarResult_divisionByZero
  | outOfBounds => exact liftScalarResult_outOfBounds
  | panic => exact liftScalarResult_panic

theorem liftScalarResult_eq_ub {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftScalarResult (.error .undef) : ITree E α) = Aeneas.ITree.ub "Aeneas undef" :=
  liftScalarResult_undef

theorem liftScalarResult_ofOption_some {E : Effect.{0}} [termE -< E] {α : Type}
    (e : ScalarError) (a : α) :
    (liftScalarResult (ScalarResult.ofOption e (some a)) : ITree E α) = pure a := rfl

theorem liftScalarResult_ofOption_none_undef {E : Effect.{0}} [termE -< E] {α : Type} :
    (liftScalarResult (ScalarResult.ofOption .undef (none : Option α)) : ITree E α) =
      Aeneas.ITree.ub "Aeneas undef" := rfl

theorem liftScalarResult_ofOption_none_panic {E : Effect.{0}} [termE -< E] {α : Type}
    {e : ScalarError} (hne : e ≠ .undef) :
    (liftScalarResult (ScalarResult.ofOption e (none : Option α)) : ITree E α) =
      Aeneas.ITree.panic :=
  liftScalarResult_eq_panic_of_ne_undef hne

theorem liftScalarResult_toUb_ok {E : Effect.{0}} [termE -< E] {α : Type} (a : α) :
    (liftScalarResult (ScalarResult.toUb (.ok a)) : ITree E α) = pure a := rfl

theorem liftScalarResult_toUb_error {E : Effect.{0}} [termE -< E] {α : Type}
    (e : ScalarError) :
    (liftScalarResult (ScalarResult.toUb (.error e)) : ITree E α) =
      Aeneas.ITree.ub "Aeneas undef" := rfl

theorem liftScalarResult_map {E : Effect.{0}} [termE -< E] {α β : Type}
    (f : α → β) (r : ScalarResult α) :
    (liftScalarResult (f <$> r) : ITree E β) = f <$> liftScalarResult r := by
  cases r with
  | ok a =>
    change liftScalarResult (.ok (f a)) = f <$> (pure a : ITree E α)
    simp [Functor.map, liftScalarResult]
    change (pure (f a) : ITree E β) = (ITree.ret a).bind (ITree.ret ∘ f)
    exact (_root_.ITree.itree_ret_bind a (ITree.ret ∘ f)).symm
  | error e =>
    cases e <;> simp only [Functor.map, Except.map, liftScalarResult]
    · exact (Aeneas.ITree.panic_map f).symm
    · exact (Aeneas.ITree.panic_map f).symm
    · exact (Aeneas.ITree.panic_map f).symm
    · exact (Aeneas.ITree.panic_map f).symm
    · exact (Aeneas.ITree.ub_map "Aeneas undef" f).symm

theorem liftScalarResult_uscalar_divWrap_zero {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    (liftScalarResult (UScalar.divWrap lhs rhs) : ITree E (UScalar ptrBits ty)) =
      Aeneas.ITree.ub "Aeneas undef" := by rw [UScalar.divWrap_zero lhs rhs h]; rfl

theorem liftScalarResult_uscalar_div_zero {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) (h : rhs.val = 0) :
    (liftScalarResult (UScalar.div lhs rhs) : ITree E (UScalar ptrBits ty)) =
      Aeneas.ITree.panic := by rw [UScalar.div_zero lhs rhs h]; rfl

theorem liftScalarResult_iscalar_divWrap_zero {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    (liftScalarResult (IScalar.divWrap lhs rhs) : ITree E (IScalar ptrBits ty)) =
      Aeneas.ITree.ub "Aeneas undef" := by rw [IScalar.divWrap_zero lhs rhs h]; rfl

theorem liftScalarResult_iscalar_divWrap_min_negOne {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty)
    (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    (liftScalarResult (IScalar.divWrap lhs rhs) : ITree E (IScalar ptrBits ty)) =
      Aeneas.ITree.ub "Aeneas undef" := by rw [IScalar.divWrap_min_negOne lhs rhs hl hr]; rfl

theorem liftScalarResult_iscalar_div_zero {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) (h : rhs.val = 0) :
    (liftScalarResult (IScalar.div lhs rhs) : ITree E (IScalar ptrBits ty)) =
      Aeneas.ITree.panic := by rw [IScalar.div_zero lhs rhs h]; rfl

theorem liftScalarResult_iscalar_div_min_negOne {E : Effect.{0}} [termE -< E]
    {ptrBits : Nat} {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty)
    (hl : lhs.val = IScalar.min ptrBits ty) (hr : rhs.val = -1) :
    (liftScalarResult (IScalar.div lhs rhs) : ITree E (IScalar ptrBits ty)) =
      Aeneas.ITree.panic := by rw [IScalar.div_min_negOne lhs rhs hl hr]; rfl

end ITreeLiftedHelpers

/-! ## 6. Unified Charon `BinOp` / `UnOp` Evaluator & MiniRust Agreement Theorems -/

section UnifiedEvaluator

/-- Dependent machine integer carrier indexed by `MiniRust.LLBC.IntegerTy`. -/
abbrev IntScalar (ptrBits : Nat) : MiniRust.LLBC.IntegerTy → Type
  | .Signed ty => IScalar ptrBits ty
  | .Unsigned ty => UScalar ptrBits ty

/-- Mathematical integer value of an `IntScalar`. -/
def IntScalar.val {ptrBits : Nat} : {ty : MiniRust.LLBC.IntegerTy} → IntScalar ptrBits ty → Int
  | .Signed _, i => IScalar.val i
  | .Unsigned _, u => UScalar.val u

/-- Decidable representability predicate for `IntScalar ptrBits ty`. -/
def IntScalar.canRepresent (ptrBits : Nat) : MiniRust.LLBC.IntegerTy → Int → Bool
  | .Signed ty, x => IScalar.canRepresent ptrBits ty x
  | .Unsigned ty, x => UScalar.canRepresent ptrBits ty x

/-- Smart constructor for `IntScalar ptrBits ty` from `Int` when representable. -/
def IntScalar.ofInt? (ptrBits : Nat) :
    (ty : MiniRust.LLBC.IntegerTy) → Int → Option (IntScalar ptrBits ty)
  | .Signed ty, x => IScalar.ofInt? ptrBits ty x
  | .Unsigned ty, x => UScalar.ofInt? ptrBits ty x

/-- Dynamically-typed machine scalar value (matching Charon `ScalarTy` + checked-overflow pairs). -/
inductive ScalarVal (ptrBits : Nat) where
  | unsigned (ty : MiniRust.LLBC.UIntTy) (val : UScalar ptrBits ty)
  | signed (ty : MiniRust.LLBC.IntTy) (val : IScalar ptrBits ty)
  | bool (val : Bool)
  | char (val : Char)
  | intWithOverflow (ty : MiniRust.LLBC.IntegerTy) (val : IntScalar ptrBits ty) (overflow : Bool)

/-- Package an `IntScalar` into `ScalarVal`. -/
def IntScalar.toScalarVal {ptrBits : Nat} :
    {ty : MiniRust.LLBC.IntegerTy} → IntScalar ptrBits ty → ScalarVal ptrBits
  | .Signed ty, i => .signed ty i
  | .Unsigned ty, u => .unsigned ty u

/-- Extract the underlying `MiniRust.LLBC.ScalarTy` of a `ScalarVal`. -/
def ScalarVal.scalarTy? {ptrBits : Nat} : ScalarVal ptrBits → Option MiniRust.LLBC.ScalarTy
  | .unsigned ty _ => some (.Integer (.Unsigned ty))
  | .signed ty _ => some (.Integer (.Signed ty))
  | .bool _ => some .Bool
  | .char _ => some .Char
  | .intWithOverflow _ _ _ => none

/-- Extract the mathematical integer value of an integer `ScalarVal`. -/
def ScalarVal.intVal? {ptrBits : Nat} : ScalarVal ptrBits → Option Int
  | .unsigned _ u => some u.val
  | .signed _ i => some i.val
  | _ => none

/-- Evaluate a relational `MiniRust.LLBC.BinOp` given an `Ordering`. -/
def evalRelBinOp {ptrBits : Nat} (op : MiniRust.LLBC.BinOp) (ord : Ordering) :
    ScalarResult (ScalarVal ptrBits) :=
  match op with
  | .Eq => .ok (.bool (ord == .eq))
  | .Ne => .ok (.bool (ord != .eq))
  | .Lt => .ok (.bool (ord == .lt))
  | .Le => .ok (.bool (ord != .gt))
  | .Gt => .ok (.bool (ord == .gt))
  | .Ge => .ok (.bool (ord != .lt))
  | .Cmp =>
    let v : Int := match ord with | .lt => -1 | .eq => 0 | .gt => 1
    .ok (.signed .I8 ⟨BitVec.ofInt (IntTy.numBits ptrBits .I8) v⟩)
  | _ => .error .panic

/-- Cast a `ScalarVal` to a target `MiniRust.LLBC.ScalarTy` matching Rust `as` semantics. -/
def castScalarVal {ptrBits : Nat} (dst : MiniRust.LLBC.ScalarTy) (x : ScalarVal ptrBits) :
    ScalarResult (ScalarVal ptrBits) :=
  match x, dst with
  | .unsigned _ u, .Integer (.Unsigned dstTy) => .ok (.unsigned dstTy (u.castU dstTy))
  | .unsigned _ u, .Integer (.Signed dstTy) => .ok (.signed dstTy (u.castI dstTy))
  | .signed _ i, .Integer (.Unsigned dstTy) => .ok (.unsigned dstTy (i.castU dstTy))
  | .signed _ i, .Integer (.Signed dstTy) => .ok (.signed dstTy (i.castI dstTy))
  | .bool b, .Integer (.Unsigned dstTy) => .ok (.unsigned dstTy (Bool.toUScalar ptrBits dstTy b))
  | .bool b, .Integer (.Signed dstTy) => .ok (.signed dstTy (Bool.toIScalar ptrBits dstTy b))
  | .char c, .Integer (.Unsigned dstTy) => .ok (.unsigned dstTy (Char.toUScalar ptrBits dstTy c))
  | .char c, .Integer (.Signed dstTy) => .ok (.signed dstTy (Char.toIScalar ptrBits dstTy c))
  | .unsigned .U8 u, .Char => .ok (.char (UScalar.u8ToChar u))
  | .char c, .Char => .ok (.char c)
  | .bool b, .Bool => .ok (.bool b)
  | _, _ => .error .panic

/-- Unified Charon `BinOp` evaluator over `ScalarVal ptrBits`, aligned 1-to-1 with
    `MiniRust.LLBC.BinOp` and `OverflowMode` (`.Panic`, `.UB`, `.Wrap`). -/
def evalIntBinOp {ptrBits : Nat} (op : MiniRust.LLBC.BinOp) (lhs rhs : ScalarVal ptrBits) :
    ScalarResult (ScalarVal ptrBits) :=
  match op with
  | .Shl mode =>
    match rhs.intVal? with
    | none => .error .panic
    | some sh =>
      match lhs with
      | .unsigned ty l => (UScalar.shlMode mode l sh).map (.unsigned ty)
      | .signed ty l => (IScalar.shlMode mode l sh).map (.signed ty)
      | _ => .error .panic
  | .Shr mode =>
    match rhs.intVal? with
    | none => .error .panic
    | some sh =>
      match lhs with
      | .unsigned ty l => (UScalar.shrMode mode l sh).map (.unsigned ty)
      | .signed ty l => (IScalar.shrMode mode l sh).map (.signed ty)
      | _ => .error .panic
  | .Eq | .Ne | .Lt | .Le | .Gt | .Ge | .Cmp =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then evalRelBinOp op (compare l.val (h ▸ r).val) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then evalRelBinOp op (compare l.val (h ▸ r).val) else .error .panic
    | .bool l, .bool r =>
      let ord := match l, r with
        | false, false | true, true => Ordering.eq
        | false, true => Ordering.lt
        | true, false => Ordering.gt
      evalRelBinOp op ord
    | .char l, .char r => evalRelBinOp op (compare l.toNat r.toNat)
    | _, _ => .error .panic
  | .BitAnd =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then .ok (.unsigned ty1 (l &&& (h ▸ r))) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then .ok (.signed ty1 (l &&& (h ▸ r))) else .error .panic
    | .bool l, .bool r => .ok (.bool (l && r))
    | _, _ => .error .panic
  | .BitOr =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then .ok (.unsigned ty1 (l ||| (h ▸ r))) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then .ok (.signed ty1 (l ||| (h ▸ r))) else .error .panic
    | .bool l, .bool r => .ok (.bool (l || r))
    | _, _ => .error .panic
  | .BitXor =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then .ok (.unsigned ty1 (l ^^^ (h ▸ r))) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then .ok (.signed ty1 (l ^^^ (h ▸ r))) else .error .panic
    | .bool l, .bool r => .ok (.bool (xor l r))
    | _, _ => .error .panic
  | .Add mode =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then (UScalar.addMode mode l (h ▸ r)).map (.unsigned ty1) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then (IScalar.addMode mode l (h ▸ r)).map (.signed ty1) else .error .panic
    | _, _ => .error .panic
  | .Sub mode =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then (UScalar.subMode mode l (h ▸ r)).map (.unsigned ty1) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then (IScalar.subMode mode l (h ▸ r)).map (.signed ty1) else .error .panic
    | _, _ => .error .panic
  | .Mul mode =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then (UScalar.mulMode mode l (h ▸ r)).map (.unsigned ty1) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then (IScalar.mulMode mode l (h ▸ r)).map (.signed ty1) else .error .panic
    | _, _ => .error .panic
  | .Div mode =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then (UScalar.divMode mode l (h ▸ r)).map (.unsigned ty1) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then (IScalar.divMode mode l (h ▸ r)).map (.signed ty1) else .error .panic
    | _, _ => .error .panic
  | .Rem mode =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then (UScalar.remMode mode l (h ▸ r)).map (.unsigned ty1) else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then (IScalar.remMode mode l (h ▸ r)).map (.signed ty1) else .error .panic
    | _, _ => .error .panic
  | .AddChecked =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then
        let p := UScalar.overflowingAdd l (h ▸ r)
        .ok (.intWithOverflow (.Unsigned ty1) p.1 p.2)
      else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then
        let p := IScalar.overflowingAdd l (h ▸ r)
        .ok (.intWithOverflow (.Signed ty1) p.1 p.2)
      else .error .panic
    | _, _ => .error .panic
  | .SubChecked =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then
        let p := UScalar.overflowingSub l (h ▸ r)
        .ok (.intWithOverflow (.Unsigned ty1) p.1 p.2)
      else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then
        let p := IScalar.overflowingSub l (h ▸ r)
        .ok (.intWithOverflow (.Signed ty1) p.1 p.2)
      else .error .panic
    | _, _ => .error .panic
  | .MulChecked =>
    match lhs, rhs with
    | .unsigned ty1 l, .unsigned ty2 r =>
      if h : ty1 = ty2 then
        let p := UScalar.overflowingMul l (h ▸ r)
        .ok (.intWithOverflow (.Unsigned ty1) p.1 p.2)
      else .error .panic
    | .signed ty1 l, .signed ty2 r =>
      if h : ty1 = ty2 then
        let p := IScalar.overflowingMul l (h ▸ r)
        .ok (.intWithOverflow (.Signed ty1) p.1 p.2)
      else .error .panic
    | _, _ => .error .panic
  | .Offset => .error .panic

/-- Unified Charon `UnOp` evaluator over `ScalarVal ptrBits`. -/
def evalIntUnOp {ptrBits : Nat} (op : MiniRust.LLBC.UnOp) (x : ScalarVal ptrBits) :
    ScalarResult (ScalarVal ptrBits) :=
  match op with
  | .Not =>
    match x with
    | .unsigned ty u => .ok (.unsigned ty (~~~u))
    | .signed ty i => .ok (.signed ty (~~~i))
    | .bool b => .ok (.bool (!b))
    | _ => .error .panic
  | .Neg mode =>
    match x with
    | .unsigned ty u => (UScalar.negMode mode u).map (.unsigned ty)
    | .signed ty i => (IScalar.negMode mode i).map (.signed ty)
    | _ => .error .panic
  | .Cast (.Scalar dst) => castScalarVal dst x
  | _ => .error .panic

/-- Lift `evalIntBinOp` into `ITree E` via `liftScalarResult`. -/
def evalIntBinOpITree {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E] {ptrBits : Nat}
    (op : MiniRust.LLBC.BinOp) (lhs rhs : ScalarVal ptrBits) :
    _root_.ITree.ITree E (ScalarVal ptrBits) :=
  liftScalarResult (evalIntBinOp op lhs rhs)

/-- Lift `evalIntUnOp` into `ITree E` via `liftScalarResult`. -/
def evalIntUnOpITree {E : _root_.ITree.Effect.{0}} [MiniRust.Iris.termE -< E] {ptrBits : Nat}
    (op : MiniRust.LLBC.UnOp) (x : ScalarVal ptrBits) :
    _root_.ITree.ITree E (ScalarVal ptrBits) :=
  liftScalarResult (evalIntUnOp op x)

section EvaluatorTheorems

variable {ptrBits : Nat}

@[simp] theorem evalIntBinOp_add_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Add mode) (.unsigned ty l) (.unsigned ty r) =
      (UScalar.addMode mode l r).map (.unsigned ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_add_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Add mode) (.signed ty l) (.signed ty r) =
      (IScalar.addMode mode l r).map (.signed ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_sub_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Sub mode) (.unsigned ty l) (.unsigned ty r) =
      (UScalar.subMode mode l r).map (.unsigned ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_sub_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Sub mode) (.signed ty l) (.signed ty r) =
      (IScalar.subMode mode l r).map (.signed ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_mul_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Mul mode) (.unsigned ty l) (.unsigned ty r) =
      (UScalar.mulMode mode l r).map (.unsigned ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_mul_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Mul mode) (.signed ty l) (.signed ty r) =
      (IScalar.mulMode mode l r).map (.signed ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_div_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Div mode) (.unsigned ty l) (.unsigned ty r) =
      (UScalar.divMode mode l r).map (.unsigned ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_div_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Div mode) (.signed ty l) (.signed ty r) =
      (IScalar.divMode mode l r).map (.signed ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_rem_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Rem mode) (.unsigned ty l) (.unsigned ty r) =
      (UScalar.remMode mode l r).map (.unsigned ty) := by simp [evalIntBinOp]

@[simp] theorem evalIntBinOp_rem_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Rem mode) (.signed ty l) (.signed ty r) =
      (IScalar.remMode mode l r).map (.signed ty) := by simp [evalIntBinOp]

theorem evalIntBinOp_add_inBounds_u (mode : OverflowMode) (ty : MiniRust.LLBC.UIntTy)
    {l r : UScalar ptrBits ty} (h : UScalar.canRepresent ptrBits ty (l.val + r.val) = true) :
    ∃ z, evalIntBinOp (.Add mode) (.unsigned ty l) (.unsigned ty r) = .ok (.unsigned ty z) ∧
      z.val = l.val + r.val := by
  rw [evalIntBinOp_add_u]
  cases mode with
  | Wrap => exact ⟨UScalar.addWrap l r, rfl, UScalar.addWrap_val_of_inBounds h⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val + r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hadd : UScalar.add l r = .ok u := by simp [UScalar.add, ScalarResult.ofOption, hu]
    refine ⟨u, ?_, UScalar.add_val hadd⟩
    simp [UScalar.addMode, hadd, Except.map]
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, UScalar.ofInt? ptrBits ty (l.val + r.val) = some u := by
      unfold UScalar.ofInt?; simp [h]
    have hadd : UScalar.addUnchecked l r = .ok u := by
      simp [UScalar.addUnchecked, UScalar.add, ScalarResult.ofOption, ScalarResult.toUb, hu]
    refine ⟨u, ?_, ((UScalar.addUnchecked_eq_ok_iff l r u).mp hadd).2⟩
    simp [UScalar.addMode, hadd, Except.map]

theorem evalIntBinOp_add_inBounds_i (mode : OverflowMode) (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) {l r : IScalar ptrBits ty}
    (h : IScalar.canRepresent ptrBits ty (l.val + r.val) = true) :
    ∃ z, evalIntBinOp (.Add mode) (.signed ty l) (.signed ty r) = .ok (.signed ty z) ∧
      z.val = l.val + r.val := by
  rw [evalIntBinOp_add_i]
  cases mode with
  | Wrap => exact ⟨IScalar.addWrap l r, rfl, IScalar.addWrap_val_of_inBounds hw h⟩
  | Panic =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val + r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hadd : IScalar.add l r = .ok u := by simp [IScalar.add, ScalarResult.ofOption, hu]
    refine ⟨u, ?_, IScalar.add_val hadd⟩
    simp [IScalar.addMode, hadd, Except.map]
  | UB =>
    obtain ⟨u, hu⟩ : ∃ u, IScalar.ofInt? ptrBits ty (l.val + r.val) = some u := by
      unfold IScalar.ofInt?; simp [h]
    have hadd : IScalar.addUnchecked l r = .ok u := by
      simp [IScalar.addUnchecked, IScalar.add, ScalarResult.ofOption, ScalarResult.toUb, hu]
    refine ⟨u, ?_, IScalar.ofInt?_val hu⟩
    simp [IScalar.addMode, hadd, Except.map]

theorem evalIntBinOp_divWrap_undef_iff_u (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Div .Wrap) (.unsigned ty l) (.unsigned ty r) = .error .undef ↔ r.val = 0 := by
  rw [evalIntBinOp_div_u, UScalar.divMode]
  simp only [Except.map]
  cases h : UScalar.divWrap l r with
  | ok _ =>
    simp only [reduceCtorEq, false_iff]
    exact (not_congr (UScalar.divWrap_err_iff l r)).mp (by simp [h])
  | error e =>
    cases e with
    | undef => simpa using (UScalar.divWrap_err_iff l r).mp h
    | _ =>
      simp only [Except.error.injEq, reduceCtorEq, false_iff]
      intro hr; have hbad := (UScalar.divWrap_err_iff l r).mpr hr; rw [hbad] at h; cases h

theorem evalIntBinOp_remWrap_undef_iff_u (ty : MiniRust.LLBC.UIntTy)
    (l r : UScalar ptrBits ty) :
    evalIntBinOp (.Rem .Wrap) (.unsigned ty l) (.unsigned ty r) = .error .undef ↔ r.val = 0 := by
  rw [evalIntBinOp_rem_u, UScalar.remMode]
  simp only [Except.map]
  cases h : UScalar.remWrap l r with
  | ok _ =>
    simp only [reduceCtorEq, false_iff]
    exact (not_congr (UScalar.remWrap_err_iff l r)).mp (by simp [h])
  | error e =>
    cases e with
    | undef => simpa using (UScalar.remWrap_err_iff l r).mp h
    | _ =>
      simp only [Except.error.injEq, reduceCtorEq, false_iff]
      intro hr; have hbad := (UScalar.remWrap_err_iff l r).mpr hr; rw [hbad] at h; cases h

theorem evalIntBinOp_divWrap_undef_iff_i (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Div .Wrap) (.signed ty l) (.signed ty r) = .error .undef ↔
      r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1) := by
  rw [evalIntBinOp_div_i, IScalar.divMode]
  simp only [Except.map]
  cases h : IScalar.divWrap l r with
  | ok _ =>
    simp only [reduceCtorEq, false_iff]
    exact (not_congr (IScalar.divWrap_err_iff l r)).mp (by simp [h])
  | error e =>
    cases e with
    | undef => simpa using (IScalar.divWrap_err_iff l r).mp h
    | _ =>
      simp only [Except.error.injEq, reduceCtorEq, false_iff]
      intro hr; have hbad := (IScalar.divWrap_err_iff l r).mpr hr; rw [hbad] at h; cases h

theorem evalIntBinOp_remWrap_undef_iff_i (ty : MiniRust.LLBC.IntTy)
    (l r : IScalar ptrBits ty) :
    evalIntBinOp (.Rem .Wrap) (.signed ty l) (.signed ty r) = .error .undef ↔
      r.val = 0 ∨ (l.val = IScalar.min ptrBits ty ∧ r.val = -1) := by
  rw [evalIntBinOp_rem_i, IScalar.remMode]
  simp only [Except.map]
  cases h : IScalar.remWrap l r with
  | ok _ =>
    simp only [reduceCtorEq, false_iff]
    exact (not_congr (IScalar.remWrap_err_iff l r)).mp (by simp [h])
  | error e =>
    cases e with
    | undef => simpa using (IScalar.remWrap_err_iff l r).mp h
    | _ =>
      simp only [Except.error.injEq, reduceCtorEq, false_iff]
      intro hr; have hbad := (IScalar.remWrap_err_iff l r).mpr hr; rw [hbad] at h; cases h

theorem evalIntBinOp_addChecked_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .AddChecked (.unsigned ty l) (.unsigned ty r) =
      .ok (.intWithOverflow (.Unsigned ty) (UScalar.addWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val + r.val))) := by
  simp [evalIntBinOp, UScalar.overflowingAdd_eq]

theorem evalIntBinOp_subChecked_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .SubChecked (.unsigned ty l) (.unsigned ty r) =
      .ok (.intWithOverflow (.Unsigned ty) (UScalar.subWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val - r.val))) := by
  simp [evalIntBinOp, UScalar.overflowingSub_eq]

theorem evalIntBinOp_mulChecked_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .MulChecked (.unsigned ty l) (.unsigned ty r) =
      .ok (.intWithOverflow (.Unsigned ty) (UScalar.mulWrap l r)
        (!UScalar.canRepresent ptrBits ty (l.val * r.val))) := by
  simp [evalIntBinOp, UScalar.overflowingMul_eq]

theorem evalIntBinOp_addChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty) :
    evalIntBinOp .AddChecked (.signed ty l) (.signed ty r) =
      .ok (.intWithOverflow (.Signed ty) (IScalar.addWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val + r.val))) := by
  simp [evalIntBinOp, IScalar.overflowingAdd_eq hw]

theorem evalIntBinOp_subChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty) :
    evalIntBinOp .SubChecked (.signed ty l) (.signed ty r) =
      .ok (.intWithOverflow (.Signed ty) (IScalar.subWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val - r.val))) := by
  simp [evalIntBinOp, IScalar.overflowingSub_eq hw]

theorem evalIntBinOp_mulChecked_i (ty : MiniRust.LLBC.IntTy)
    (hw : 0 < IntTy.numBits ptrBits ty) (l r : IScalar ptrBits ty) :
    evalIntBinOp .MulChecked (.signed ty l) (.signed ty r) =
      .ok (.intWithOverflow (.Signed ty) (IScalar.mulWrap l r)
        (!IScalar.canRepresent ptrBits ty (l.val * r.val))) := by
  simp [evalIntBinOp, IScalar.overflowingMul_eq hw]

@[simp] theorem evalIntBinOp_eq_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Eq (.unsigned ty l) (.unsigned ty r) = .ok (.bool (l == r)) := by
  simp only [evalIntBinOp, ↓reduceDIte, evalRelBinOp]
  congr 2; apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, UScalar.eq_iff_val_eq]

@[simp] theorem evalIntBinOp_lt_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Lt (.unsigned ty l) (.unsigned ty r) = .ok (.bool (UScalar.lt l r)) := by
  simp only [evalIntBinOp, ↓reduceDIte, evalRelBinOp, UScalar.lt]
  congr 2; apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, UScalar.lt_iff, int_compare_eq_lt_iff]

@[simp] theorem evalIntBinOp_le_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Le (.unsigned ty l) (.unsigned ty r) = .ok (.bool (UScalar.le l r)) := by
  simp only [evalIntBinOp, ↓reduceDIte, evalRelBinOp, UScalar.le]
  congr 2; apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, UScalar.le_iff, int_compare_eq_gt_iff]

@[simp] theorem evalIntBinOp_gt_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Gt (.unsigned ty l) (.unsigned ty r) = .ok (.bool (UScalar.gt l r)) := by
  simp only [evalIntBinOp, ↓reduceDIte, evalRelBinOp, UScalar.gt]
  congr 2; apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, UScalar.lt_iff, int_compare_eq_gt_iff]

@[simp] theorem evalIntBinOp_ge_u (ty : MiniRust.LLBC.UIntTy) (l r : UScalar ptrBits ty) :
    evalIntBinOp .Ge (.unsigned ty l) (.unsigned ty r) = .ok (.bool (UScalar.ge l r)) := by
  simp only [evalIntBinOp, ↓reduceDIte, evalRelBinOp, UScalar.ge]
  congr 2; apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, UScalar.le_iff, int_compare_eq_lt_iff]

/-! ### 1-to-1 Bridges to `MiniRust.GlobalEnv` (`evalIntBinOp`, `evalIntUnOp`, `evalRelOp`) -/

theorem evalRelBinOp_agrees_with_miniRust (op : MiniRust.LLBC.BinOp)
    (mrel : MiniRust.RelOp)
    (hrel : match op, mrel with
      | .Eq, .Eq | .Ne, .Ne | .Lt, .Lt | .Le, .Le | .Gt, .Gt | .Ge, .Ge | .Cmp, .Cmp => True
      | _, _ => False)
    (ord : Ordering) :
    match evalRelBinOp (ptrBits := 64) op ord,
        MiniRust.GlobalEnv.evalRelOp (Prov := Unit) mrel ord with
    | .ok (.bool b1), (.Bool b2, .Bool) => b1 = b2
    | .ok (.signed .I8 i1), (.Int i2, .Int _) => i1.val = i2
    | _, _ => False := by
  cases op <;> cases mrel <;> simp at hrel
  all_goals try simp [evalRelBinOp, MiniRust.GlobalEnv.evalRelOp]
  cases ord <;> decide

theorem evalIntBinOp_add_wrap_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (l r : IntScalar (ptrSize * 8) ty) :
    ∃ z : IntScalar (ptrSize * 8) ty, ∃ mv : Int,
      evalIntBinOp (.Add .Wrap) (IntScalar.toScalarVal l) (IntScalar.toScalarVal r) =
        .ok (IntScalar.toScalarVal z) ∧
      (MiniRust.GlobalEnv.evalIntBinOp .Add (IntScalar.val l) (IntScalar.val r)
        (IntegerTy.toMiniTy ptrSize ty)).run = .ret (.ok mv) ∧
      IntScalar.val z = (IntegerTy.toMiniTy ptrSize ty).bringInBounds mv := by
  cases ty with
  | Unsigned uty =>
    refine ⟨UScalar.addWrap l r, l.val + r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, UScalar.addMode, IntScalar.toScalarVal, Except.map]
    · have hsz := UIntTy.toMiniTy_size_pos hp uty
      change (UScalar.addWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val + r.val) .Unsigned ⟨(IntegerTy.Unsigned uty).byteSize ptrSize⟩
      rw [specInt_bringInBounds_unsigned_eq _ hsz, UScalar.addWrap_val]
      congr 2; cases uty <;> rfl
  | Signed ity =>
    refine ⟨IScalar.addWrap l r, l.val + r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, IScalar.addMode, IntScalar.toScalarVal, Except.map]
    · have hsz := IntTy.toMiniTy_size_pos hp ity
      change (IScalar.addWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val + r.val) .Signed ⟨(IntegerTy.Signed ity).byteSize ptrSize⟩
      rw [specInt_bringInBounds_signed_eq _ hsz, IScalar.addWrap_val]
      have hmul : (IntegerTy.Signed ity).byteSize ptrSize * 8 = IntTy.numBits (ptrSize * 8) ity := by
        cases ity <;> rfl
      rw [hmul, BitVec.toInt_ofInt]; rfl

theorem evalIntBinOp_sub_wrap_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (l r : IntScalar (ptrSize * 8) ty) :
    ∃ z : IntScalar (ptrSize * 8) ty, ∃ mv : Int,
      evalIntBinOp (.Sub .Wrap) (IntScalar.toScalarVal l) (IntScalar.toScalarVal r) =
        .ok (IntScalar.toScalarVal z) ∧
      (MiniRust.GlobalEnv.evalIntBinOp .Sub (IntScalar.val l) (IntScalar.val r)
        (IntegerTy.toMiniTy ptrSize ty)).run = .ret (.ok mv) ∧
      IntScalar.val z = (IntegerTy.toMiniTy ptrSize ty).bringInBounds mv := by
  cases ty with
  | Unsigned uty =>
    refine ⟨UScalar.subWrap l r, l.val - r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, UScalar.subMode, IntScalar.toScalarVal, Except.map]
    · have hsz := UIntTy.toMiniTy_size_pos hp uty
      change (UScalar.subWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val - r.val) .Unsigned ⟨(IntegerTy.Unsigned uty).byteSize ptrSize⟩
      rw [specInt_bringInBounds_unsigned_eq _ hsz, UScalar.subWrap_val]
      congr 2; cases uty <;> rfl
  | Signed ity =>
    refine ⟨IScalar.subWrap l r, l.val - r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, IScalar.subMode, IntScalar.toScalarVal, Except.map]
    · have hsz := IntTy.toMiniTy_size_pos hp ity
      change (IScalar.subWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val - r.val) .Signed ⟨(IntegerTy.Signed ity).byteSize ptrSize⟩
      rw [specInt_bringInBounds_signed_eq _ hsz, IScalar.subWrap_val]
      have hmul : (IntegerTy.Signed ity).byteSize ptrSize * 8 = IntTy.numBits (ptrSize * 8) ity := by
        cases ity <;> rfl
      rw [hmul, BitVec.toInt_ofInt]; rfl

theorem evalIntBinOp_mul_wrap_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (l r : IntScalar (ptrSize * 8) ty) :
    ∃ z : IntScalar (ptrSize * 8) ty, ∃ mv : Int,
      evalIntBinOp (.Mul .Wrap) (IntScalar.toScalarVal l) (IntScalar.toScalarVal r) =
        .ok (IntScalar.toScalarVal z) ∧
      (MiniRust.GlobalEnv.evalIntBinOp .Mul (IntScalar.val l) (IntScalar.val r)
        (IntegerTy.toMiniTy ptrSize ty)).run = .ret (.ok mv) ∧
      IntScalar.val z = (IntegerTy.toMiniTy ptrSize ty).bringInBounds mv := by
  cases ty with
  | Unsigned uty =>
    refine ⟨UScalar.mulWrap l r, l.val * r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, UScalar.mulMode, IntScalar.toScalarVal, Except.map]
    · have hsz := UIntTy.toMiniTy_size_pos hp uty
      change (UScalar.mulWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val * r.val) .Unsigned ⟨(IntegerTy.Unsigned uty).byteSize ptrSize⟩
      rw [specInt_bringInBounds_unsigned_eq _ hsz, UScalar.mulWrap_val]
      congr 2; cases uty <;> rfl
  | Signed ity =>
    refine ⟨IScalar.mulWrap l r, l.val * r.val, ?_, rfl, ?_⟩
    · simp [evalIntBinOp, IScalar.mulMode, IntScalar.toScalarVal, Except.map]
    · have hsz := IntTy.toMiniTy_size_pos hp ity
      change (IScalar.mulWrap l r).val =
        Specr.SpecInt.bringInBounds (l.val * r.val) .Signed ⟨(IntegerTy.Signed ity).byteSize ptrSize⟩
      rw [specInt_bringInBounds_signed_eq _ hsz, IScalar.mulWrap_val]
      have hmul : (IntegerTy.Signed ity).byteSize ptrSize * 8 = IntTy.numBits (ptrSize * 8) ity := by
        cases ity <;> rfl
      rw [hmul, BitVec.toInt_ofInt]; rfl

private theorem specr_throwUb_bind {α β : Type} (msg : String)
    (f : α → MiniRust.ResultPanicM β) :
    (MiniRust.throwUb (m := MiniRust.ResultPanicM) msg >>= f).run = .ret (.error (.Ub msg)) := rfl

private theorem specr_throwUb_map {α β : Type} (msg : String) (f : α → β) :
    (f <$> (MiniRust.throwUb (m := MiniRust.ResultPanicM) msg : MiniRust.ResultPanicM α)).run =
      .ret (.error (.Ub msg)) := rfl

private theorem resultPanic_pure_run {α : Type} (a : α) :
    (pure a : MiniRust.ResultPanicM α).run = .ret (.ok a) := rfl

theorem evalIntBinOp_div_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (l r : IntScalar (ptrSize * 8) ty) :
    match evalIntBinOp (.Div .Wrap) (IntScalar.toScalarVal l) (IntScalar.toScalarVal r),
        (MiniRust.GlobalEnv.evalIntBinOp .Div (IntScalar.val l) (IntScalar.val r)
          (IntegerTy.toMiniTy ptrSize ty)).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer ty) ∧ z.intVal? = some mv
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  cases ty with
  | Unsigned uty =>
    dsimp only [evalIntBinOp, IntScalar.toScalarVal, IntegerTy.toMiniTy, IntScalar.val]
    simp only [↓reduceDIte, UScalar.divMode]
    by_cases hz : UScalar.val r = 0
    · simp only [UScalar.divWrap_zero l r hz, Except.map, MiniRust.GlobalEnv.evalIntBinOp, hz,
        beq_self_eq_true, ↓reduceIte, specr_throwUb_bind]
    · have hok : UScalar.divWrap l r = .ok ⟨l.bv.udiv r.bv⟩ := by
        unfold UScalar.divWrap; rw [beq_false_of_ne hz]; rfl
      have hdiv : (⟨l.bv.udiv r.bv⟩ : UScalar (ptrSize * 8) uty).val =
          Specr.SpecInt.tdiv (UScalar.val l) (UScalar.val r) := (UScalar.divWrap_ok_iff l r _).mp hok |>.2
      have hcan : (UIntTy.toMiniTy ptrSize uty).canRepresent
          (Specr.SpecInt.tdiv (UScalar.val l) (UScalar.val r)) = true := by
        rw [← UIntTy.canRepresent_eq_toMiniTy hp uty, ← hdiv]; exact UScalar.canRepresent_val _
      unfold MiniRust.GlobalEnv.evalIntBinOp
      simp only [hok, Except.map, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
        hcan, Bool.not_true, resultPanic_pure_run]
      exact ⟨rfl, congrArg some hdiv⟩
  | Signed ity =>
    have hw : 0 < IntTy.numBits (ptrSize * 8) ity := IntTy.numBits_pos (by omega) ity
    dsimp only [evalIntBinOp, IntScalar.toScalarVal, IntegerTy.toMiniTy, IntScalar.val]
    simp only [↓reduceDIte, IScalar.divMode]
    by_cases hz : IScalar.val r = 0
    · simp only [IScalar.divWrap_zero l r hz, Except.map, MiniRust.GlobalEnv.evalIntBinOp, hz,
        beq_self_eq_true, ↓reduceIte, specr_throwUb_bind]
    · by_cases hov : IScalar.val l = IScalar.min (ptrSize * 8) ity ∧ IScalar.val r = -1
      · have hnot_rep : (IntTy.toMiniTy ptrSize ity).canRepresent
            (Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r)) = false := by
          rw [← IntTy.canRepresent_eq_toMiniTy hp ity, Bool.eq_false_iff, ne_eq,
            not_congr (IScalar.canRepresent_iff_of_pos hw _)]
          have htdiv : Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r) =
              (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) := by
            rw [hov.1, hov.2]; change Int.tdiv (-((2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1))) (-1) = _
            rw [Int.tdiv_neg, Int.neg_tdiv, Int.tdiv_one, Int.neg_neg]
          rw [htdiv, IScalar.max]; omega
        simp only [IScalar.divWrap_min_negOne l r hov.1 hov.2, Except.map,
          MiniRust.GlobalEnv.evalIntBinOp, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
          hnot_rep, Bool.not_false]
        trivial
      · have hok : IScalar.divWrap l r = .ok ⟨l.bv.sdiv r.bv⟩ := by
          unfold IScalar.divWrap
          have h1 : (IScalar.val r == 0) = false := beq_false_of_ne hz
          have h2 : (IScalar.val l == IScalar.min (ptrSize * 8) ity && IScalar.val r == -1) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            by_cases hl : IScalar.val l = IScalar.min (ptrSize * 8) ity
            · right; exact fun hr => hov ⟨hl, hr⟩
            · left; exact hl
          rw [h1, h2]; rfl
        have hdiv : (⟨l.bv.sdiv r.bv⟩ : IScalar (ptrSize * 8) ity).val =
            Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r) := (IScalar.divWrap_val hw hok).2.2
        have hcan : (IntTy.toMiniTy ptrSize ity).canRepresent
            (Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r)) = true := by
          rw [← IntTy.canRepresent_eq_toMiniTy hp ity, ← hdiv]; exact IScalar.canRepresent_val hw _
        unfold MiniRust.GlobalEnv.evalIntBinOp
        simp only [hok, Except.map, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
          hcan, Bool.not_true, resultPanic_pure_run]
        exact ⟨rfl, congrArg some hdiv⟩

theorem evalIntBinOp_rem_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (l r : IntScalar (ptrSize * 8) ty) :
    match evalIntBinOp (.Rem .Wrap) (IntScalar.toScalarVal l) (IntScalar.toScalarVal r),
        (MiniRust.GlobalEnv.evalIntBinOp .Rem (IntScalar.val l) (IntScalar.val r)
          (IntegerTy.toMiniTy ptrSize ty)).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer ty) ∧ z.intVal? = some mv
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  cases ty with
  | Unsigned uty =>
    dsimp only [evalIntBinOp, IntScalar.toScalarVal, IntegerTy.toMiniTy, IntScalar.val]
    simp only [↓reduceDIte, UScalar.remMode]
    by_cases hz : UScalar.val r = 0
    · simp only [UScalar.remWrap_zero l r hz, Except.map, MiniRust.GlobalEnv.evalIntBinOp, hz,
        beq_self_eq_true, ↓reduceIte, specr_throwUb_bind]
    · have hok : UScalar.remWrap l r = .ok ⟨l.bv.umod r.bv⟩ := by
        unfold UScalar.remWrap; rw [beq_false_of_ne hz]; rfl
      have hrem : (⟨l.bv.umod r.bv⟩ : UScalar (ptrSize * 8) uty).val =
          Specr.SpecInt.tmod (UScalar.val l) (UScalar.val r) := (UScalar.remWrap_ok_iff l r _).mp hok |>.2
      have hdiv_ok : UScalar.divWrap l r = .ok ⟨l.bv.udiv r.bv⟩ := by
        unfold UScalar.divWrap; rw [beq_false_of_ne hz]; rfl
      have hdiv : (⟨l.bv.udiv r.bv⟩ : UScalar (ptrSize * 8) uty).val =
          Specr.SpecInt.tdiv (UScalar.val l) (UScalar.val r) := (UScalar.divWrap_ok_iff l r _).mp hdiv_ok |>.2
      have hcan : (UIntTy.toMiniTy ptrSize uty).canRepresent
          (Specr.SpecInt.tdiv (UScalar.val l) (UScalar.val r)) = true := by
        rw [← UIntTy.canRepresent_eq_toMiniTy hp uty, ← hdiv]; exact UScalar.canRepresent_val _
      unfold MiniRust.GlobalEnv.evalIntBinOp
      simp only [hok, Except.map, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
        hcan, Bool.not_true, resultPanic_pure_run]
      exact ⟨rfl, congrArg some hrem⟩
  | Signed ity =>
    have hw : 0 < IntTy.numBits (ptrSize * 8) ity := IntTy.numBits_pos (by omega) ity
    dsimp only [evalIntBinOp, IntScalar.toScalarVal, IntegerTy.toMiniTy, IntScalar.val]
    simp only [↓reduceDIte, IScalar.remMode]
    by_cases hz : IScalar.val r = 0
    · simp only [IScalar.remWrap_zero l r hz, Except.map, MiniRust.GlobalEnv.evalIntBinOp, hz,
        beq_self_eq_true, ↓reduceIte, specr_throwUb_bind]
    · by_cases hov : IScalar.val l = IScalar.min (ptrSize * 8) ity ∧ IScalar.val r = -1
      · have hnot_rep : (IntTy.toMiniTy ptrSize ity).canRepresent
            (Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r)) = false := by
          rw [← IntTy.canRepresent_eq_toMiniTy hp ity, Bool.eq_false_iff, ne_eq,
            not_congr (IScalar.canRepresent_iff_of_pos hw _)]
          have htdiv : Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r) =
              (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) := by
            rw [hov.1, hov.2]; change Int.tdiv (-((2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1))) (-1) = _
            rw [Int.tdiv_neg, Int.neg_tdiv, Int.tdiv_one, Int.neg_neg]
          rw [htdiv, IScalar.max]; omega
        simp only [IScalar.remWrap_min_negOne l r hov.1 hov.2, Except.map,
          MiniRust.GlobalEnv.evalIntBinOp, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
          hnot_rep, Bool.not_false]
        trivial
      · have hok : IScalar.remWrap l r = .ok ⟨l.bv.srem r.bv⟩ := by
          unfold IScalar.remWrap
          have h1 : (IScalar.val r == 0) = false := beq_false_of_ne hz
          have h2 : (IScalar.val l == IScalar.min (ptrSize * 8) ity && IScalar.val r == -1) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            by_cases hl : IScalar.val l = IScalar.min (ptrSize * 8) ity
            · right; exact fun hr => hov ⟨hl, hr⟩
            · left; exact hl
          rw [h1, h2]; rfl
        have hrem : (⟨l.bv.srem r.bv⟩ : IScalar (ptrSize * 8) ity).val =
            Specr.SpecInt.tmod (IScalar.val l) (IScalar.val r) := (IScalar.remWrap_val hw hok).2.2
        have hdiv_ok : IScalar.divWrap l r = .ok ⟨l.bv.sdiv r.bv⟩ := by
          unfold IScalar.divWrap
          have h1 : (IScalar.val r == 0) = false := beq_false_of_ne hz
          have h2 : (IScalar.val l == IScalar.min (ptrSize * 8) ity && IScalar.val r == -1) = false := by
            rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            by_cases hl : IScalar.val l = IScalar.min (ptrSize * 8) ity
            · right; exact fun hr => hov ⟨hl, hr⟩
            · left; exact hl
          rw [h1, h2]; rfl
        have hdiv : (⟨l.bv.sdiv r.bv⟩ : IScalar (ptrSize * 8) ity).val =
            Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r) := (IScalar.divWrap_val hw hdiv_ok).2.2
        have hcan : (IntTy.toMiniTy ptrSize ity).canRepresent
            (Specr.SpecInt.tdiv (IScalar.val l) (IScalar.val r)) = true := by
          rw [← IntTy.canRepresent_eq_toMiniTy hp ity, ← hdiv]; exact IScalar.canRepresent_val hw _
        unfold MiniRust.GlobalEnv.evalIntBinOp
        simp only [hok, Except.map, beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte,
          hcan, Bool.not_true, resultPanic_pure_run]
        exact ⟨rfl, congrArg some hrem⟩

theorem evalIntUnOp_neg_wrap_agrees_with_miniRust {ptrSize : Nat} (hp : 0 < ptrSize)
    (ty : MiniRust.LLBC.IntegerTy) (x : IntScalar (ptrSize * 8) ty) :
    ∃ z : IntScalar (ptrSize * 8) ty, ∃ mv : Int,
      evalIntUnOp (.Neg .Wrap) (IntScalar.toScalarVal x) = .ok (IntScalar.toScalarVal z) ∧
      (MiniRust.GlobalEnv.evalIntUnOp .Neg (IntScalar.val x) (IntegerTy.toMiniTy ptrSize ty)).run =
        .ret (.ok mv) ∧
      IntScalar.val z = mv := by
  cases ty with
  | Unsigned uty =>
    dsimp only [IntScalar.val]
    refine ⟨UScalar.negWrap x, (UIntTy.toMiniTy ptrSize uty).bringInBounds (-UScalar.val x), ?_, rfl, ?_⟩
    · simp [evalIntUnOp, UScalar.negMode, IntScalar.toScalarVal, Except.map]
    · have hsz := UIntTy.toMiniTy_size_pos hp uty
      change (UScalar.negWrap x).val =
        Specr.SpecInt.bringInBounds (-UScalar.val x) .Unsigned ⟨(IntegerTy.Unsigned uty).byteSize ptrSize⟩
      rw [specInt_bringInBounds_unsigned_eq _ hsz, UScalar.negWrap_val]
      have hmul : (IntegerTy.Unsigned uty).byteSize ptrSize * 8 = UIntTy.numBits (ptrSize * 8) uty := by
        cases uty <;> rfl
      rw [hmul]
      have hbounds := x.hBounds
      by_cases hz : UScalar.val x = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        rw [← Int.add_emod_right (-UScalar.val x) ((2 : Int) ^ UIntTy.numBits (ptrSize * 8) uty),
          Int.emod_eq_of_lt (by omega) (by omega)]
        omega
  | Signed ity =>
    have hw : 0 < IntTy.numBits (ptrSize * 8) ity := IntTy.numBits_pos (by omega) ity
    dsimp only [IntScalar.val]
    refine ⟨IScalar.negWrap x, (IntTy.toMiniTy ptrSize ity).bringInBounds (-IScalar.val x), ?_, rfl, ?_⟩
    · simp [evalIntUnOp, IScalar.negMode, IntScalar.toScalarVal, Except.map]
    · have hsz := IntTy.toMiniTy_size_pos hp ity
      change (IScalar.negWrap x).val =
        Specr.SpecInt.bringInBounds (-IScalar.val x) .Signed ⟨(IntegerTy.Signed ity).byteSize ptrSize⟩
      rw [specInt_bringInBounds_signed_eq _ hsz, IScalar.negWrap_val hw]
      have hmul : (IntegerTy.Signed ity).byteSize ptrSize * 8 = IntTy.numBits (ptrSize * 8) ity := by
        cases ity <;> rfl
      rw [hmul]
      by_cases hm : IScalar.val x = IScalar.min (ptrSize * 8) ity
      · simp only [hm, ↓reduceIte]
        have heq : BitVec.ofInt (IntTy.numBits (ptrSize * 8) ity) (-IScalar.min (ptrSize * 8) ity) =
            -BitVec.intMin (IntTy.numBits (ptrSize * 8) ity) := by
          apply BitVec.eq_of_toInt_eq
          rw [BitVec.neg_intMin, BitVec.toInt_intMin_of_pos hw, BitVec.toInt_ofInt, Int.bmod_def]
          simp only [IScalar.min]; push_cast
          have hpow : (2 : Int) ^ IntTy.numBits (ptrSize * 8) ity =
              2 * (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) := by
            conv => lhs; rw [show IntTy.numBits (ptrSize * 8) ity = (IntTy.numBits (ptrSize * 8) ity - 1) + 1 by omega]
            rw [Int.pow_succ, Int.mul_comm]
          have hhalf : ((2 : Int) ^ IntTy.numBits (ptrSize * 8) ity + 1) / 2 =
              (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) := by rw [hpow]; omega
          have hmod : (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) %
              (2 : Int) ^ IntTy.numBits (ptrSize * 8) ity =
              (2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1) :=
            Int.emod_eq_of_lt (by have := two_pow_pos_int (IntTy.numBits (ptrSize * 8) ity - 1); omega)
              (by have := two_pow_pos_int (IntTy.numBits (ptrSize * 8) ity - 1); omega)
          change (if (- -(2 : Int) ^ (IntTy.numBits (ptrSize * 8) ity - 1)) % _ < _ then _ else _) = _
          rw [Int.neg_neg, hmod, hhalf]; split <;> omega
        rw [heq, BitVec.neg_intMin, BitVec.toInt_intMin_of_pos hw]
        simp only [IScalar.min]
      · simp only [hm, ↓reduceIte]
        have hbounds := x.bounds
        have hm' : IScalar.val x ≠ IScalar.min (ptrSize * 8) ity := hm
        have hmin : IScalar.min (ptrSize * 8) ity ≤ -IScalar.val x := by
          simp only [IScalar.min, IScalar.max] at hbounds hm' ⊢; omega
        have hmax : -IScalar.val x ≤ IScalar.max (ptrSize * 8) ity := by
          simp only [IScalar.min, IScalar.max] at hbounds hm' ⊢; omega
        exact (IScalar.ofIntCore_val (ptrBits := ptrSize * 8) (ty := ity) (-IScalar.val x) hw ⟨hmin, hmax⟩).symm

end EvaluatorTheorems

end UnifiedEvaluator

end Aeneas.Std
