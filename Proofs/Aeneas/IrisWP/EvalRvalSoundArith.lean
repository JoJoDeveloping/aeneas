/-
  Phase-2 `OwnState` Arithmetic, Scalar Agreement, & `.Pattern` Operand Helpers
  (`Aeneas.IrisWP.EvalRvalSoundArith`, Milestone `M58` Companion).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSoundArith`
  Imported by `Proofs.Aeneas.IrisWP.EvalRvalSoundCore` and `Proofs.Aeneas.IrisWP.EvalRvalSoundRepeat`
  so every staged module stays well below the `3,440`-LoC ceiling (`0` banned tokens, complete kernel-checked proofs).
-/
import Proofs.Aeneas.IrisWP.EvalPlaceAndOpSound
import Proofs.LLBC.AstWP
import Proofs.MiniRust.Meta.RepresentationLemmas
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.ITree.Tactics

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: 64-Bit `Aeneas.Std` ↔ MiniRust Scalar, Cast, & Checked-Overflow Agreement -/

section ScalarAgreementHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

theorem ers_uIntTy_toMiniIntType_eq (h8 : (Target.ptrSize T).bytesNat = 8) (uty : UIntTy) :
    UIntTy.toMiniIntType T uty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty := by
  cases uty with
  | U8 | U16 | U32 | U64 | U128 => rfl
  | Usize => rw [UIntTy.toMiniIntType, _root_.Aeneas.Std.UIntTy.toMiniTy, h8, IntegerTy.toMini]

theorem ers_intTy_toMiniIntType_eq (h8 : (Target.ptrSize T).bytesNat = 8) (ity : IntTy) :
    IntTy.toMiniIntType T ity = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity := by
  cases ity with
  | I8 | I16 | I32 | I64 | I128 => rfl
  | Isize => rw [IntTy.toMiniIntType, _root_.Aeneas.Std.IntTy.toMiniTy, h8, IntegerTy.toMini]

theorem ers_integerTyToMini_eq (it : MiniRust.LLBC.IntegerTy) :
    integerTyToMini 8 it = _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it := by
  cases it with
  | Unsigned u => cases u <;> rfl
  | Signed i => cases i <;> rfl

theorem ers_char_to_u32_valid (c : Char) :
    IntType.U32.canRepresent (Int.ofNat c.toNat) = true ∧
    ([(0xD800, 0xE000), (0x110000, 0x100000000)] : SpecList (Int × Int)).any
      (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false := by
  have hv := c.valid
  unfold Nat.isValidChar at hv
  have hct : c.toNat = c.val.toNat := rfl
  have hlt32_nat : c.toNat < 2 ^ 32 := by rw [hct]; rcases hv with h | ⟨_, h⟩ <;> omega
  have hlt32 : Int.ofNat c.toNat < (2 : Int) ^ 32 := by
    rw [← _root_.Aeneas.Std.int_ofNat_two_pow]; exact Int.ofNat_lt.mpr hlt32_nat
  have hnn : (0 : Int) ≤ Int.ofNat c.toNat := Int.natCast_nonneg _
  constructor
  · unfold IntType.canRepresent IntType.U32 SpecInt.inBounds SpecInt.bringInBounds
    have hraw : (Size.fromBytesConst 4).raw = 4 := rfl
    have hz : (Size.fromBytesConst 4).isZero = false := rfl
    rw [hz, hraw]
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    exact (Int.emod_eq_of_lt hnn (by simpa [← _root_.Aeneas.Std.int_ofNat_two_pow] using hlt32)).symm
  · simp only [List.any, Bool.or_eq_false_iff, Bool.and_eq_false_iff, _root_.and_true,
      decide_eq_false_iff_not]
    have hc_cases : c.toNat < 0xD800 ∨ (0xE000 ≤ c.toNat ∧ c.toNat < 0x110000) := by
      rw [hct]; exact hv
    rcases hc_cases with h | ⟨h1, h2⟩
    · constructor
      · left; exact Int.not_le.mpr (Int.ofNat_lt.mpr h)
      · left; exact Int.not_le.mpr (Int.ofNat_lt.mpr (Nat.lt_trans h (by decide)))
    · constructor
      · right; exact Int.not_lt.mpr (Int.ofNat_le.mpr h1)
      · left; exact Int.not_le.mpr (Int.ofNat_lt.mpr h2)

theorem ers_u8_toChar_valid (u : _root_.Aeneas.Std.U8) :
    IntType.U32.bringInBounds u.val = Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat ∧
    IntType.U32.canRepresent (Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat) = true ∧
    ([(0xD800, 0xE000), (0x110000, 0x100000000)] : SpecList (Int × Int)).any
      (fun (s, e) => s ≤ Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat &&
        Int.ofNat (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat < e) = false := by
  have hlt : u.toNat < 256 := u.toNat_lt
  have hval_c : u.toNat.isValidChar := Or.inl (by omega)
  have htoNat : (_root_.Aeneas.Std.UScalar.u8ToChar u).toNat = u.toNat := by
    unfold _root_.Aeneas.Std.UScalar.u8ToChar Char.ofNat
    split
    · rfl
    · contradiction
  obtain ⟨h1, h2⟩ := ers_char_to_u32_valid (_root_.Aeneas.Std.UScalar.u8ToChar u)
  refine ⟨?_, h1, h2⟩
  rw [htoNat]
  change IntType.U32.bringInBounds (Int.ofNat u.toNat) = Int.ofNat u.toNat
  unfold IntType.bringInBounds IntType.U32 SpecInt.bringInBounds
  have hraw : (Size.fromBytesConst 4).raw = 4 := rfl
  have hz : (Size.fromBytesConst 4).isZero = false := rfl
  rw [hz, hraw]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))

theorem ers_bringInBounds_canRepresent (it : IntType) (hpos : 0 < it.size.bits) (x : Int) :
    it.canRepresent (it.bringInBounds x) = true := by
  unfold IntType.canRepresent IntType.bringInBounds SpecInt.inBounds SpecInt.bringInBounds
  have hbits : it.size.bits = Int.ofNat (it.size.raw * 8) := rfl
  have hraw_pos : 0 < it.size.raw := by
    rw [hbits] at hpos; exact Nat.pos_of_mul_pos_right (Int.ofNat_lt.mp hpos)
  have hz : it.size.isZero = false := by
    unfold Specr.Size.isZero; exact beq_false_of_ne (Nat.ne_of_gt hraw_pos)
  have hw : 0 < it.size.raw * 8 := Nat.mul_pos hraw_pos (by decide)
  rw [hz]
  simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  cases it.signed with
  | Unsigned =>
    exact (Int.emod_emod_of_dvd x (Int.dvd_refl _)).symm
  | Signed =>
    have hpow : (2 : Int) ^ (it.size.raw * 8) = 2 * (2 : Int) ^ (it.size.raw * 8 - 1) := by
      conv => lhs; rw [show it.size.raw * 8 = (it.size.raw * 8 - 1) + 1 by omega]
      rw [Int.pow_succ, Int.mul_comm]
    have hhalf : ((2 : Int) ^ (it.size.raw * 8) + 1) / 2 = (2 : Int) ^ (it.size.raw * 8 - 1) := by
      rw [hpow]; omega
    have hmod_idem : ∀ y : Int, Int.bmod (Int.bmod y (2 ^ (it.size.raw * 8))) (2 ^ (it.size.raw * 8)) =
        Int.bmod y (2 ^ (it.size.raw * 8)) := fun y => by
      have h1 : (BitVec.ofInt (it.size.raw * 8) y).toInt = Int.bmod y (2 ^ (it.size.raw * 8)) :=
        BitVec.toInt_ofInt y
      have h2 : (BitVec.ofInt (it.size.raw * 8) (Int.bmod y (2 ^ (it.size.raw * 8)))).toInt =
          Int.bmod (Int.bmod y (2 ^ (it.size.raw * 8))) (2 ^ (it.size.raw * 8)) :=
        BitVec.toInt_ofInt (Int.bmod y (2 ^ (it.size.raw * 8)))
      have hbv : BitVec.ofInt (it.size.raw * 8) (BitVec.ofInt (it.size.raw * 8) y).toInt =
          BitVec.ofInt (it.size.raw * 8) y := BitVec.ofInt_toInt
      rw [← h1, hbv, h1] at h2
      exact h2.symm
    have hbm_eq : ∀ z : Int,
        (let rem := Int.emod z (Int.ofNat (2 ^ (it.size.raw * 8)))
         if rem ≥ Int.ofNat (2 ^ (it.size.raw * 8 - 1)) then rem - Int.ofNat (2 ^ (it.size.raw * 8)) else rem) =
        Int.bmod z (2 ^ (it.size.raw * 8)) := fun z => by
      dsimp only; rw [Int.bmod_def]
      simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow]
      change (if Int.emod z ((2 : Int) ^ (it.size.raw * 8)) ≥ (2 : Int) ^ (it.size.raw * 8 - 1) then _ else _) =
        (if z % (2 : Int) ^ (it.size.raw * 8) < ((2 : Int) ^ (it.size.raw * 8) + 1) / 2 then _ else _)
      have hmod_r : ∀ a b : Int, Int.emod a b = a % b := fun _ _ => rfl
      rw [hmod_r, hhalf]
      split <;> split <;> omega
    symm
    change (let rem := _; if rem ≥ _ then _ else _) =
      (let rem := Int.emod x (Int.ofNat (2 ^ (it.size.raw * 8)))
       if rem ≥ Int.ofNat (2 ^ (it.size.raw * 8 - 1)) then rem - Int.ofNat (2 ^ (it.size.raw * 8)) else rem)
    rw [hbm_eq, hbm_eq, hmod_idem]

theorem ers_scalarValToCarrier?_toScalarVal {ctx' : PolyTyCtx Eff krate fd}
    {it : MiniRust.LLBC.IntegerTy} (z : _root_.Aeneas.Std.IntScalar 64 it) :
    ∃ a_out : ctx'.carrier (.scalar (.Integer it)),
      _root_.Aeneas.Sym.scalarValToCarrier? ctx' (.Integer it) z.toScalarVal = some a_out ∧
      match it with
      | .Unsigned u => cast (ctx'.carrier_uint u) a_out = z
      | .Signed i => cast (ctx'.carrier_int i) a_out = z := by
  cases it with
  | Unsigned u =>
    exact ⟨cast (ctx'.carrier_uint u).symm z,
      by simp [_root_.Aeneas.Sym.scalarValToCarrier?, _root_.Aeneas.Std.IntScalar.toScalarVal], by simp⟩
  | Signed i =>
    exact ⟨cast (ctx'.carrier_int i).symm z,
      by simp [_root_.Aeneas.Sym.scalarValToCarrier?, _root_.Aeneas.Std.IntScalar.toScalarVal], by simp⟩

theorem ers_evalIntUnOp_not_agrees (h8 : (Target.ptrSize T).bytesNat = 8)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {it : MiniRust.LLBC.IntegerTy} (a_in : sc.ctx.carrier (.scalar (.Integer it)))
    (sv_in : _root_.Aeneas.Std.ScalarVal 64)
    (hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a_in = some sv_in)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
    (hsr : CharonEvalScalarRel sc (.Integer it) a_in mv ty_mr)
    {i : Int} {int_ty : IntType} (hmv : mv = .Int i) (hty : ty_mr = .Int int_ty) :
    ∃ (sv_out : _root_.Aeneas.Std.ScalarVal 64) (a_out : sc.ctx.carrier (.scalar (.Integer it))) (res : Int),
      _root_.Aeneas.Std.evalIntUnOp .Not sv_in = .ok sv_out ∧
      _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer it) sv_out = some a_out ∧
      (GlobalEnv.evalIntUnOp .BitNot i int_ty).run = .ret (.ok res) ∧
      int_ty.canRepresent res = true ∧
      CharonEvalScalarRel sc (.Integer it) a_out (.Int res) (.Int int_ty) := by
  have hp8 : 0 < 8 := by decide
  cases it with
  | Unsigned uty =>
    let x : _root_.Aeneas.Std.UScalar 64 uty := cast (sc.ctx.carrier_uint uty) a_in
    simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
    obtain ⟨hmv', hty'⟩ := hsr
    have hi : i = x.val := by injection (hmv.symm.trans hmv')
    have hint : int_ty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty :=
      (_root_.MiniRust.Ty.Int.inj (hty.symm.trans hty')).trans (ers_uIntTy_toMiniIntType_eq h8 uty)
    subst hi hint
    let z := ~~~x
    have hval_z : z.val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).bringInBounds (-x.val - 1) := by
      have hsz := _root_.Aeneas.Std.UIntTy.toMiniTy_size_pos hp8 uty
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz (-x.val - 1),
          _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight]
      change Int.ofNat (~~~x.bv).toNat = (-Int.ofNat x.toNat - 1) % (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty
      rw [BitVec.toNat_not]
      have hlt : x.toNat < 2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty := x.toNat_lt
      have h1 : 1 ≤ 2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty := Nat.one_le_two_pow
      have hlt_i : (x.toNat : Int) < (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty := by
        exact_mod_cast hlt
      have h_n : ∀ a b : Nat, b ≤ a → Int.ofNat (a - b) = Int.ofNat a - Int.ofNat b := fun a b h => by
        simp only [Int.ofNat_eq_natCast]; omega
      have hsub : Int.ofNat (2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty - 1 - x.toNat) =
          (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty - 1 - Int.ofNat x.toNat := by
        rw [h_n _ _ (by omega), h_n _ _ h1, ← _root_.Aeneas.Std.int_ofNat_two_pow]; rfl
      rw [show x.bv.toNat = x.toNat from rfl, hsub, ← Int.add_emod_right (-Int.ofNat x.toNat - 1) _]
      simp only [Int.ofNat_eq_natCast] at hlt_i ⊢
      have hnn : 0 ≤ -(x.toNat : Int) - 1 + (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty := by omega
      have hhi : -(x.toNat : Int) - 1 + (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty <
          (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty := by omega
      rw [Int.emod_eq_of_lt hnn hhi]; omega
    obtain ⟨a_out, hsc, hcast⟩ := ers_scalarValToCarrier?_toScalarVal (ctx' := sc.ctx) (it := .Unsigned uty) z
    refine ⟨.unsigned uty z, a_out, (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).bringInBounds (-x.val - 1),
      rfl, hsc, rfl, ?_, ?_⟩
    · rw [← hval_z, ← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty]
      exact _root_.Aeneas.Std.UScalar.canRepresent_val z
    · exact ⟨by dsimp at hcast; rw [hcast, hval_z], congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 uty).symm⟩
  | Signed ity =>
    let x : _root_.Aeneas.Std.IScalar 64 ity := cast (sc.ctx.carrier_int ity) a_in
    simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
    obtain ⟨hmv', hty'⟩ := hsr
    have hi : i = x.val := by injection (hmv.symm.trans hmv')
    have hint : int_ty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity :=
      (_root_.MiniRust.Ty.Int.inj (hty.symm.trans hty')).trans (ers_intTy_toMiniIntType_eq h8 ity)
    subst hi hint
    let z := ~~~x
    have hw : 0 < _root_.Aeneas.Std.IntTy.numBits 64 ity := _root_.Aeneas.Std.IntTy.numBits_64_pos ity
    have hnot_toInt : z.val = -x.val - 1 := by
      change (~~~x.bv).toInt = -x.bv.toInt - 1
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_not]
      have hlt : x.bv.toNat < 2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity := x.bv.isLt
      have hpow : 2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity =
          2 * 2 ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity - 1) := by
        conv => lhs; rw [show _root_.Aeneas.Std.IntTy.numBits 64 ity =
          (_root_.Aeneas.Std.IntTy.numBits 64 ity - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_comm]
      split <;> split <;> omega
    have hbib : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).bringInBounds (-x.val - 1) = z.val := by
      have hcan : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent z.val = true := by
        rw [← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity]
        exact _root_.Aeneas.Std.IScalar.canRepresent_val hw z
      unfold IntType.canRepresent SpecInt.inBounds at hcan
      simp only [Bool.and_eq_true, beq_iff_eq] at hcan
      rw [← hnot_toInt]; exact hcan.2.symm
    obtain ⟨a_out, hsc, hcast⟩ := ers_scalarValToCarrier?_toScalarVal (ctx' := sc.ctx) (it := .Signed ity) z
    refine ⟨.signed ity z, a_out, (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).bringInBounds (-x.val - 1),
      rfl, hsc, rfl, ?_, ?_⟩
    · rw [hbib, ← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity]
      exact _root_.Aeneas.Std.IScalar.canRepresent_val hw z
    · exact ⟨by dsimp at hcast; rw [hcast, hbib], congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 ity).symm⟩

theorem ers_evalIntUnOp_neg_ub_agrees_u (_h8 : (Target.ptrSize T).bytesNat = 8) (uty : UIntTy)
    (x : _root_.Aeneas.Std.UScalar 64 uty) :
    let mty := _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty
    match _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.unsigned uty x),
          (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val mty).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer (.Unsigned uty)) ∧ z.intVal? = some mv ∧ mty.bringInBounds mv = mv
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  intro mty
  have hp8 : 0 < 8 := by decide
  have hnn : 0 ≤ x.val := x.val_nonneg
  by_cases hx0 : x.val = 0
  · have hbv0 : x = _root_.Aeneas.Std.UScalar.zero := by
      cases x with | mk bv =>
        congr 1; apply BitVec.eq_of_toNat_eq
        change (bv.toNat : Int) = 0 at hx0; simp [BitVec.toNat_ofNat]; omega
    subst hbv0
    have hz_val : (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := uty)).val = 0 :=
      _root_.Aeneas.Std.UScalar.zero_val
    have hcan0 : mty.canRepresent 0 = true := by
      rw [← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty]
      simpa [hz_val] using _root_.Aeneas.Std.UScalar.canRepresent_val (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := uty))
    have hbib0 : mty.bringInBounds 0 = 0 := by
      have hc := hcan0; unfold IntType.canRepresent SpecInt.inBounds at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2.symm
    have hneg0 : (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := uty)).neg =
        .ok _root_.Aeneas.Std.UScalar.zero := by
      have hz' : ({ bv := 0#(_root_.Aeneas.Std.UIntTy.numBits 64 uty) } : _root_.Aeneas.Std.UScalar 64 uty).val = 0 := hz_val
      simp [_root_.Aeneas.Std.UScalar.neg, _root_.Aeneas.Std.UScalar.zero, hz']
    have hlhs : _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.unsigned uty (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := uty))) =
        .ok (.unsigned uty _root_.Aeneas.Std.UScalar.zero) := by
      simp [_root_.Aeneas.Std.evalIntUnOp, _root_.Aeneas.Std.UScalar.negMode,
        _root_.Aeneas.Std.UScalar.negUnchecked, hneg0, _root_.Aeneas.Std.ScalarResult.toUb]; rfl
    have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked 0 (_root_.Aeneas.Std.UScalar.zero (ptrBits := 64) (ty := uty)).val mty).run =
        .ret (.ok 0) := by
      unfold GlobalEnv.evalIntBinOp; dsimp only; rw [hz_val, Int.sub_zero, hcan0]; rfl
    rw [hlhs, hrhs]
    exact ⟨rfl, by unfold _root_.Aeneas.Std.ScalarVal.intVal?; exact congrArg some hz_val, hbib0⟩
  · have hpos : 0 < x.val := by omega
    have hnc : mty.canRepresent (0 - x.val) = false := by
      rw [← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty, _root_.Aeneas.Std.UScalar.canRepresent]
      simp; omega
    have hne_z : (x.val == 0) = false := beq_false_of_ne hx0
    have hlhs : _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.unsigned uty x) = .error .undef := by
      simp [_root_.Aeneas.Std.evalIntUnOp, _root_.Aeneas.Std.UScalar.negMode,
        _root_.Aeneas.Std.UScalar.negUnchecked, _root_.Aeneas.Std.UScalar.neg, hne_z,
        _root_.Aeneas.Std.ScalarResult.toUb]; rfl
    have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val mty).run =
        .ret (.error (.Ub "overflow in unchecked sub")) := by
      unfold GlobalEnv.evalIntBinOp; dsimp only; rw [hnc]; rfl
    rw [hlhs, hrhs]; trivial

theorem ers_evalIntUnOp_neg_ub_agrees_i (_h8 : (Target.ptrSize T).bytesNat = 8) (ity : IntTy)
    (x : _root_.Aeneas.Std.IScalar 64 ity) :
    let mty := _root_.Aeneas.Std.IntTy.toMiniTy 8 ity
    match _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.signed ity x),
          (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val mty).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer (.Signed ity)) ∧ z.intVal? = some mv ∧ mty.bringInBounds mv = mv
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  intro mty
  have hp8 : 0 < 8 := by decide
  have hw : 0 < _root_.Aeneas.Std.IntTy.numBits 64 ity := _root_.Aeneas.Std.IntTy.numBits_64_pos ity
  by_cases hmin : x.val = _root_.Aeneas.Std.IScalar.min 64 ity
  · have hnc : mty.canRepresent (0 - x.val) = false := by
      rw [← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity, _root_.Aeneas.Std.IScalar.canRepresent]
      rw [show 8 * 8 = 64 by decide, decide_eq_false_iff_not]
      intro ⟨_, _, _⟩; rw [hmin] at *; simp [_root_.Aeneas.Std.IScalar.min, _root_.Aeneas.Std.IScalar.max] at *; omega
    have hlhs : _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.signed ity x) = .error .undef := by
      simp [_root_.Aeneas.Std.evalIntUnOp, _root_.Aeneas.Std.IScalar.negMode,
        _root_.Aeneas.Std.IScalar.negUnchecked, _root_.Aeneas.Std.IScalar.neg, hmin,
        _root_.Aeneas.Std.ScalarResult.toUb]; rfl
    have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val mty).run =
        .ret (.error (.Ub "overflow in unchecked sub")) := by
      unfold GlobalEnv.evalIntBinOp; dsimp only; rw [hnc]; rfl
    rw [hlhs, hrhs]; trivial
  · have hb := x.hBounds
    have hmin_bv : x.bv ≠ BitVec.intMin (_root_.Aeneas.Std.IntTy.numBits 64 ity) := by
      intro heq; apply hmin
      change x.bv.toInt = -2 ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity - 1)
      rw [heq, BitVec.toInt_intMin_of_pos hw]
    have hcan : mty.canRepresent (0 - x.val) = true := by
      rw [← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity, _root_.Aeneas.Std.IScalar.canRepresent]
      rw [show 8 * 8 = 64 by decide, decide_eq_true_eq]
      simp only [_root_.Aeneas.Std.IScalar.min, _root_.Aeneas.Std.IScalar.max] at hmin ⊢
      exact ⟨hw, by omega, by omega⟩
    have hbib : mty.bringInBounds (0 - x.val) = 0 - x.val := by
      have hc := hcan; unfold IntType.canRepresent SpecInt.inBounds at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2.symm
    have hneg_val : (-x.bv).toInt = 0 - x.val := by
      rw [BitVec.toInt_neg_of_ne_intMin hmin_bv]; change -x.val = 0 - x.val; omega
    have hne_m : (x.val == _root_.Aeneas.Std.IScalar.min 64 ity) = false := beq_false_of_ne hmin
    have hneg_val' : ({ bv := -x.bv } : _root_.Aeneas.Std.IScalar 64 ity).val = 0 - x.val := hneg_val
    have hlhs : _root_.Aeneas.Std.evalIntUnOp (.Neg .UB) (.signed ity x) = .ok (.signed ity ⟨-x.bv⟩) := by
      simp [_root_.Aeneas.Std.evalIntUnOp, _root_.Aeneas.Std.IScalar.negMode,
        _root_.Aeneas.Std.IScalar.negUnchecked, _root_.Aeneas.Std.IScalar.neg, hne_m,
        _root_.Aeneas.Std.ScalarResult.toUb]; rfl
    have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked 0 x.val mty).run = .ret (.ok (0 - x.val)) := by
      unfold GlobalEnv.evalIntBinOp; dsimp only; rw [hcan]; rfl
    rw [hlhs, hrhs]
    exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hneg_val'], hbib⟩

theorem ers_evalIntBinOp_arith_ub_agrees (_h8 : (Target.ptrSize T).bytesNat = 8)
    (op : MiniRust.LLBC.BinOp) (iop : IntBinOp)
    (hop : (op, iop) = (.Add .UB, .AddUnchecked) ∨
           (op, iop) = (.Sub .UB, .SubUnchecked) ∨
           (op, iop) = (.Mul .UB, .MulUnchecked))
    (it : MiniRust.LLBC.IntegerTy)
    (l r : _root_.Aeneas.Std.IntScalar 64 it) :
    let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
    match _root_.Aeneas.Std.evalIntBinOp op l.toScalarVal r.toScalarVal,
          (GlobalEnv.evalIntBinOp iop l.val r.val mty).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it) ∧ z.intVal? = some mv ∧ mty.bringInBounds mv = mv
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  intro mty
  have hp8 : 0 < 8 := by decide
  have bib_self : ∀ x, mty.canRepresent x = true → mty.bringInBounds x = x := fun x hx => by
    unfold IntType.canRepresent SpecInt.inBounds at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx; exact hx.2.symm
  have u_ok : ∀ (uty : UIntTy) (n : Int),
      (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent n = true →
      ∃ z : _root_.Aeneas.Std.UScalar 64 uty,
        (_root_.Aeneas.Std.ScalarResult.ofOption .integerOverflow (_root_.Aeneas.Std.UScalar.ofInt? 64 uty n)).toUb = .ok z ∧
        z.val = n := fun uty n hc => by
    have hcu := (_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty n).trans hc
    cases hz : _root_.Aeneas.Std.UScalar.ofInt? 64 uty n with
    | none => simp [_root_.Aeneas.Std.UScalar.ofInt?, hcu] at hz
    | some z =>
      have hzv := ((_root_.Aeneas.Std.UScalar.ofInt?_eq_some_iff n z).mp hz).2
      exact ⟨z, by simp [_root_.Aeneas.Std.ScalarResult.ofOption, _root_.Aeneas.Std.ScalarResult.toUb], hzv⟩
  have i_ok : ∀ (ity : IntTy) (n : Int),
      (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent n = true →
      ∃ z : _root_.Aeneas.Std.IScalar 64 ity,
        (_root_.Aeneas.Std.ScalarResult.ofOption .integerOverflow (_root_.Aeneas.Std.IScalar.ofInt? 64 ity n)).toUb = .ok z ∧
        z.val = n := fun ity n hc => by
    have hci := (_root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity n).trans hc
    cases hz : _root_.Aeneas.Std.IScalar.ofInt? 64 ity n with
    | none => simp [_root_.Aeneas.Std.IScalar.ofInt?, hci] at hz
    | some z =>
      have hzv := ((_root_.Aeneas.Std.IScalar.ofInt?_eq_some_iff n z).mp hz).2
      exact ⟨z, by simp [_root_.Aeneas.Std.ScalarResult.ofOption, _root_.Aeneas.Std.ScalarResult.toUb], hzv⟩
  rcases hop with h | h | h <;> cases h <;> cases it with
  | Unsigned uty =>
    all_goals
      first
      | (by_cases hc : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val + r.val) = true
         · obtain ⟨z, hz, hzv⟩ := u_ok uty (l.val + r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Add .UB) l.toScalarVal r.toScalarVal = .ok (.unsigned uty z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.addMode, _root_.Aeneas.Std.UScalar.addUnchecked,
               _root_.Aeneas.Std.UScalar.add]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.UScalar.ofInt? 64 uty (l.val + r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .AddUnchecked l.val r.val mty).run = .ret (.ok (l.val + r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val + r.val) = false := Bool.eq_false_iff.mpr hc
           have hcu := (_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty (l.val + r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Add .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.addMode, (_root_.Aeneas.Std.UScalar.addUnchecked_err_iff l r).mpr hcu]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .AddUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked add")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)
      | (by_cases hc : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val - r.val) = true
         · obtain ⟨z, hz, hzv⟩ := u_ok uty (l.val - r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Sub .UB) l.toScalarVal r.toScalarVal = .ok (.unsigned uty z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.subMode, _root_.Aeneas.Std.UScalar.subUnchecked,
               _root_.Aeneas.Std.UScalar.sub]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.UScalar.ofInt? 64 uty (l.val - r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked l.val r.val mty).run = .ret (.ok (l.val - r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val - r.val) = false := Bool.eq_false_iff.mpr hc
           have hcu := (_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty (l.val - r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Sub .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.subMode, (_root_.Aeneas.Std.UScalar.subUnchecked_err_iff l r).mpr hcu]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked sub")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)
      | (by_cases hc : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val * r.val) = true
         · obtain ⟨z, hz, hzv⟩ := u_ok uty (l.val * r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Mul .UB) l.toScalarVal r.toScalarVal = .ok (.unsigned uty z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.mulMode, _root_.Aeneas.Std.UScalar.mulUnchecked,
               _root_.Aeneas.Std.UScalar.mul]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.UScalar.ofInt? 64 uty (l.val * r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .MulUnchecked l.val r.val mty).run = .ret (.ok (l.val * r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).canRepresent (l.val * r.val) = false := Bool.eq_false_iff.mpr hc
           have hcu := (_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty (l.val * r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Mul .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.UScalar.mulMode, (_root_.Aeneas.Std.UScalar.mulUnchecked_err_iff l r).mpr hcu]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .MulUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked mul")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)
  | Signed ity =>
    all_goals
      first
      | (by_cases hc : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val + r.val) = true
         · obtain ⟨z, hz, hzv⟩ := i_ok ity (l.val + r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Add .UB) l.toScalarVal r.toScalarVal = .ok (.signed ity z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.addMode, _root_.Aeneas.Std.IScalar.addUnchecked,
               _root_.Aeneas.Std.IScalar.add]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.IScalar.ofInt? 64 ity (l.val + r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .AddUnchecked l.val r.val mty).run = .ret (.ok (l.val + r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val + r.val) = false := Bool.eq_false_iff.mpr hc
           have hci := (_root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity (l.val + r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Add .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.addMode, (_root_.Aeneas.Std.IScalar.addUnchecked_err_iff l r).mpr hci]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .AddUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked add")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)
      | (by_cases hc : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val - r.val) = true
         · obtain ⟨z, hz, hzv⟩ := i_ok ity (l.val - r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Sub .UB) l.toScalarVal r.toScalarVal = .ok (.signed ity z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.subMode, _root_.Aeneas.Std.IScalar.subUnchecked,
               _root_.Aeneas.Std.IScalar.sub]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.IScalar.ofInt? 64 ity (l.val - r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked l.val r.val mty).run = .ret (.ok (l.val - r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val - r.val) = false := Bool.eq_false_iff.mpr hc
           have hci := (_root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity (l.val - r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Sub .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.subMode, (_root_.Aeneas.Std.IScalar.subUnchecked_err_iff l r).mpr hci]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .SubUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked sub")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)
      | (by_cases hc : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val * r.val) = true
         · obtain ⟨z, hz, hzv⟩ := i_ok ity (l.val * r.val) hc
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Mul .UB) l.toScalarVal r.toScalarVal = .ok (.signed ity z) := by
             simp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.mulMode, _root_.Aeneas.Std.IScalar.mulUnchecked,
               _root_.Aeneas.Std.IScalar.mul]
             change Except.map _ (_root_.Aeneas.Std.ScalarResult.ofOption _ (_root_.Aeneas.Std.IScalar.ofInt? 64 ity (l.val * r.val))).toUb = _
             rw [hz]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .MulUnchecked l.val r.val mty).run = .ret (.ok (l.val * r.val)) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hc,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; exact ⟨rfl, by simp [_root_.Aeneas.Std.ScalarVal.intVal?, hzv], bib_self _ hc⟩
         · have hcf : (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).canRepresent (l.val * r.val) = false := Bool.eq_false_iff.mpr hc
           have hci := (_root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity (l.val * r.val)).trans hcf
           have hlhs : _root_.Aeneas.Std.evalIntBinOp (.Mul .UB) l.toScalarVal r.toScalarVal = .error .undef := by
             simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
               _root_.Aeneas.Std.IScalar.mulMode, (_root_.Aeneas.Std.IScalar.mulUnchecked_err_iff l r).mpr hci]; rfl
           have hrhs : (GlobalEnv.evalIntBinOp .MulUnchecked l.val r.val mty).run = .ret (.error (.Ub "overflow in unchecked mul")) := by
             unfold GlobalEnv.evalIntBinOp; dsimp only
             simp only [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl, hcf,
               Bool.not_false, ↓reduceIte]; rfl
           rw [hlhs, hrhs]; trivial)

theorem ers_evalIntBinOp_div_rem_ub_eq_wrap (isDiv : Bool) (l r : _root_.Aeneas.Std.ScalarVal 64) :
    _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div .UB else .Rem .UB) l r =
    _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div .Wrap else .Rem .Wrap) l r := by
  cases isDiv <;> cases l <;> cases r <;>
    simp only [↓reduceIte, Bool.false_eq_true, _root_.Aeneas.Std.evalIntBinOp] <;>
    try rfl
  all_goals
    split
    · next h =>
      subst h
      simp [_root_.Aeneas.Std.UScalar.divMode, _root_.Aeneas.Std.UScalar.remMode,
        _root_.Aeneas.Std.IScalar.divMode, _root_.Aeneas.Std.IScalar.remMode,
        _root_.Aeneas.Std.UScalar.div, _root_.Aeneas.Std.UScalar.rem,
        _root_.Aeneas.Std.IScalar.div, _root_.Aeneas.Std.IScalar.rem,
        _root_.Aeneas.Std.ScalarResult.toUb]
      repeat (first | split | rfl)
    · rfl

theorem ers_castScalarVal_int_agrees (h8 : (Target.ptrSize T).bytesNat = 8)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {s_in : ScalarTy} (dst : IntegerTy)
    (hnotFloat : ∀ f, s_in ≠ .Float f)
    (a_in : sc.ctx.carrier (.scalar s_in)) (sv_in : _root_.Aeneas.Std.ScalarVal 64)
    (hcar : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_in a_in = some sv_in)
    (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (hsr : CharonEvalScalarRel sc s_in a_in mv ty_mr)
    (i_raw : Int)
    (hi_raw : match s_in with
      | .Bool => (mv = .Bool true ∧ i_raw = 1) ∨ (mv = .Bool false ∧ i_raw = 0)
      | .Char => mv = .Int i_raw
      | .Integer _ => mv = .Int i_raw
      | .Float _ => False) :
    let mty_out := integerTyToMini 8 dst
    ∃ (sv_out : _root_.Aeneas.Std.ScalarVal 64) (a_out : sc.ctx.carrier (.scalar (.Integer dst))),
      _root_.Aeneas.Std.evalIntUnOp (.Cast (.Scalar (.Integer dst))) sv_in = .ok sv_out ∧
      _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer dst) sv_out = some a_out ∧
      CharonEvalScalarRel sc (.Integer dst) a_out (.Int (mty_out.bringInBounds i_raw)) (.Int mty_out) := by
  intro mty_out
  have hp8 : 0 < 8 := by decide
  have hm_eq : mty_out = _root_.Aeneas.Std.IntegerTy.toMiniTy 8 dst := ers_integerTyToMini_eq dst
  let castIntVal? : _root_.Aeneas.Std.ScalarVal 64 → Option Int
    | .bool true => some 1 | .bool false => some 0 | .char c => some (Int.ofNat c.toNat)
    | .unsigned _ u => some u.val | .signed _ i => some i.val | _ => none
  have hir : castIntVal? sv_in = some i_raw := by
    cases s_in with
    | Float f => exact absurd rfl (hnotFloat f)
    | Bool =>
      simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
      obtain ⟨hmv, _⟩ := hsr
      rcases hi_raw with ⟨h1, rfl⟩ | ⟨h0, rfl⟩
      · have hb : cast sc.ctx.carrier_bool a_in = true := by injection (hmv.symm.trans h1)
        rw [hb]
      · have hb : cast sc.ctx.carrier_bool a_in = false := by injection (hmv.symm.trans h0)
        rw [hb]
    | Char =>
      simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
      obtain ⟨hmv, _⟩ := hsr
      have hi : i_raw = Int.ofNat (cast sc.ctx.carrier_char a_in).toNat := by
        injection (hi_raw.symm.trans hmv)
      subst hi; rfl
    | Integer it_in =>
      cases it_in with
      | Unsigned u_in =>
        simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
        have hi : i_raw = (cast (sc.ctx.carrier_uint u_in) a_in).val := by
          injection (hi_raw.symm.trans hsr.1)
        subst hi; rfl
      | Signed i_in =>
        simp only [_root_.Aeneas.Sym.carrierToScalarVal?, Option.some.injEq] at hcar; subst hcar
        have hi : i_raw = (cast (sc.ctx.carrier_int i_in) a_in).val := by
          injection (hi_raw.symm.trans hsr.1)
        subst hi; rfl
  cases dst with
  | Unsigned uty_out =>
    have hwu : 0 < _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := _root_.Aeneas.Std.UIntTy.numBits_64_pos uty_out
    have hsz := _root_.Aeneas.Std.UIntTy.toMiniTy_size_pos hp8 uty_out
    have hbm_u : ∀ n : Int, n % (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out = mty_out.bringInBounds n := fun n => by
      rw [hm_eq]; unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz n, _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight]
    have hret_u : ∀ z : _root_.Aeneas.Std.UScalar 64 uty_out,
        _root_.Aeneas.Std.evalIntUnOp (.Cast (.Scalar (.Integer (.Unsigned uty_out)))) sv_in = .ok (.unsigned uty_out z) →
        z.val = mty_out.bringInBounds i_raw →
        ∃ (sv_out : _root_.Aeneas.Std.ScalarVal 64) (a_out : sc.ctx.carrier (.scalar (.Integer (.Unsigned uty_out)))),
          _root_.Aeneas.Std.evalIntUnOp (.Cast (.Scalar (.Integer (.Unsigned uty_out)))) sv_in = .ok sv_out ∧
          _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer (.Unsigned uty_out)) sv_out = some a_out ∧
          CharonEvalScalarRel sc (.Integer (.Unsigned uty_out)) a_out (.Int (mty_out.bringInBounds i_raw)) (.Int mty_out) := by
      intro z hev hz_val
      obtain ⟨a_out, hsc, hc⟩ := ers_scalarValToCarrier?_toScalarVal (ctx' := sc.ctx) (it := .Unsigned uty_out) z
      exact ⟨.unsigned uty_out z, a_out, hev, hsc,
        by dsimp at hc; rw [hc, hz_val],
        by rw [hm_eq]; exact congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 uty_out).symm⟩
    cases sv_in with
    | intWithOverflow _ _ _ => simp [castIntVal?] at hir
    | bool b =>
      cases b
      · simp [castIntVal?] at hir; subst hir
        refine hret_u (_root_.Aeneas.Std.Bool.toUScalar 64 uty_out false) rfl ?_
        rw [_root_.Aeneas.Std.Bool.toUScalar_val hwu false, ← hbm_u]
        have h2 : (0 : Int) < (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
          rw [← _root_.Aeneas.Std.int_ofNat_two_pow]; exact Int.ofNat_lt.mpr (Nat.two_pow_pos _)
        exact (Int.emod_eq_of_lt (by omega) h2).symm
      · simp [castIntVal?] at hir; subst hir
        refine hret_u (_root_.Aeneas.Std.Bool.toUScalar 64 uty_out true) rfl ?_
        rw [_root_.Aeneas.Std.Bool.toUScalar_val hwu true, ← hbm_u]
        have h2 : (1 : Int) < (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
          have hle : (2 : Int) ^ 1 ≤ (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
            rw [← _root_.Aeneas.Std.int_ofNat_two_pow, ← _root_.Aeneas.Std.int_ofNat_two_pow]
            exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hwu)
          omega
        exact (Int.emod_eq_of_lt (by omega) h2).symm
    | char c =>
      simp [castIntVal?] at hir; subst hir
      refine hret_u (_root_.Aeneas.Std.Char.toUScalar 64 uty_out c) rfl ?_
      rw [_root_.Aeneas.Std.UScalar.val_eq_toNat, _root_.Aeneas.Std.Char.toUScalar_toNat, ← hbm_u,
        ← _root_.Aeneas.Std.int_ofNat_two_pow, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_emod]
    | unsigned u_in x =>
      simp [castIntVal?] at hir; subst hir
      refine hret_u (x.castU uty_out) rfl ?_
      rw [_root_.Aeneas.Std.UScalar.castU_val, ← hbm_u]
    | signed i_in x =>
      simp [castIntVal?] at hir; subst hir
      refine hret_u (x.castU uty_out) rfl ?_
      rw [_root_.Aeneas.Std.IScalar.castU_val, ← hbm_u]
      have hbv : (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toInt =
          x.bv.toInt.bmod (2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out) := by
        by_cases hle : _root_.Aeneas.Std.UIntTy.numBits 64 uty_out ≤ _root_.Aeneas.Std.IntTy.numBits 64 i_in
        · rw [BitVec.signExtend_eq_setWidth_of_le _ hle, BitVec.toInt_setWidth]
          change (Int.ofNat x.bv.toNat).bmod (2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out) = _
          rw [BitVec.toInt_eq_toNat_bmod]
          exact (Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 hle)).symm
        · rw [BitVec.toInt_signExtend_of_le (by omega)]
          have hb := x.hBounds
          have hw_in := _root_.Aeneas.Std.IntTy.numBits_64_pos i_in
          have hlt_pow_i : (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 i_in - 1) ≤
              (2 : Int) ^ (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out - 1) := by
            rw [← _root_.Aeneas.Std.int_ofNat_two_pow, ← _root_.Aeneas.Std.int_ofNat_two_pow]
            exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
          change -((2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 i_in - 1)) ≤ x.bv.toInt ∧
              x.bv.toInt < (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 i_in - 1) at hb
          have hbm : x.bv.toInt.bmod (2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out) = x.bv.toInt := by
            rw [Int.bmod_def]
            have hpow : (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out =
                2 * (2 : Int) ^ (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out - 1) := by
              conv => lhs; rw [show _root_.Aeneas.Std.UIntTy.numBits 64 uty_out =
                (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out - 1) + 1 by omega]
              rw [Int.pow_succ, Int.mul_comm]
            have hhalf : ((2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out + 1) / 2 =
                (2 : Int) ^ (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out - 1) := by rw [hpow]; omega
            simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow, hhalf]
            by_cases hn : 0 ≤ x.bv.toInt
            · rw [Int.emod_eq_of_lt hn (by omega)]; split <;> omega
            · rw [← Int.add_emod_right x.bv.toInt _, Int.emod_eq_of_lt (by omega) (by omega)]; split <;> omega
          exact hbm.symm
      have hnat_eq : Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat =
          (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toInt %
            (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
        rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
        simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow]
        have hlt : Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat <
            (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
          rw [← _root_.Aeneas.Std.int_ofNat_two_pow]; exact Int.ofNat_lt.mpr (BitVec.isLt _)
        have hnn : 0 ≤ Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat :=
          Int.natCast_nonneg _
        have hmod : Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat %
            (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out =
            Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat :=
          Int.emod_eq_of_lt hnn hlt
        split <;> rw [← hmod] <;> simp [Int.sub_emod_right]
      have hbm_mod : (x.bv.toInt.bmod (2 ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out)) %
            (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out =
          x.bv.toInt % (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out := by
        rw [Int.bmod_def]
        simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow]
        split
        · rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
        · rw [Int.sub_emod_right, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
      change Int.ofNat (x.bv.signExtend (_root_.Aeneas.Std.UIntTy.numBits 64 uty_out)).toNat =
        x.bv.toInt % (2 : Int) ^ _root_.Aeneas.Std.UIntTy.numBits 64 uty_out
      rw [hnat_eq, hbv, hbm_mod]
  | Signed ity_out =>
    have hw_out := _root_.Aeneas.Std.IntTy.numBits_64_pos ity_out
    have hsz := _root_.Aeneas.Std.IntTy.toMiniTy_size_pos hp8 ity_out
    have hmul : (MiniRust.LLBC.IntegerTy.Signed ity_out).byteSize 8 * 8 =
        _root_.Aeneas.Std.IntTy.numBits 64 ity_out := by cases ity_out <;> rfl
    have hbm_i : ∀ n : Int, n.bmod (2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out) = mty_out.bringInBounds n := fun n => by
      rw [hm_eq]; unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz n, hmul, BitVec.toInt_ofInt]
    have hret_i : ∀ z : _root_.Aeneas.Std.IScalar 64 ity_out,
        _root_.Aeneas.Std.evalIntUnOp (.Cast (.Scalar (.Integer (.Signed ity_out)))) sv_in = .ok (.signed ity_out z) →
        z.val = mty_out.bringInBounds i_raw →
        ∃ (sv_out : _root_.Aeneas.Std.ScalarVal 64) (a_out : sc.ctx.carrier (.scalar (.Integer (.Signed ity_out)))),
          _root_.Aeneas.Std.evalIntUnOp (.Cast (.Scalar (.Integer (.Signed ity_out)))) sv_in = .ok sv_out ∧
          _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer (.Signed ity_out)) sv_out = some a_out ∧
          CharonEvalScalarRel sc (.Integer (.Signed ity_out)) a_out (.Int (mty_out.bringInBounds i_raw)) (.Int mty_out) := by
      intro z hev hz_val
      obtain ⟨a_out, hsc, hc⟩ := ers_scalarValToCarrier?_toScalarVal (ctx' := sc.ctx) (it := .Signed ity_out) z
      exact ⟨.signed ity_out z, a_out, hev, hsc,
        by dsimp at hc; rw [hc, hz_val],
        by rw [hm_eq]; exact congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 ity_out).symm⟩
    cases sv_in with
    | intWithOverflow _ _ _ => simp [castIntVal?] at hir
    | bool b =>
      have hw1 : 1 < _root_.Aeneas.Std.IntTy.numBits 64 ity_out := by cases ity_out <;> decide
      have hpow : (2 : Int) ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out =
          2 * (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by
        conv => lhs; rw [show _root_.Aeneas.Std.IntTy.numBits 64 ity_out =
          (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) + 1 by omega]
        rw [Int.pow_succ, Int.mul_comm]
      have hhalf : ((2 : Int) ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out + 1) / 2 =
          (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by rw [hpow]; omega
      have h2 : (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) ≥ 2 := by
        have hle : (2 : Int) ^ 1 ≤ (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by
          rw [← _root_.Aeneas.Std.int_ofNat_two_pow, ← _root_.Aeneas.Std.int_ofNat_two_pow]
          exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      cases b
      · simp [castIntVal?] at hir; subst hir
        refine hret_i (_root_.Aeneas.Std.Bool.toIScalar 64 ity_out false) rfl ?_
        rw [_root_.Aeneas.Std.Bool.toIScalar_val hw1 false, ← hbm_i, Int.bmod_def]
        simp only [Bool.false_eq_true, ↓reduceIte, ← Int.ofNat_eq_natCast,
          _root_.Aeneas.Std.int_ofNat_two_pow, hhalf, Int.zero_emod]
        rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : 0 < (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1)) h)]
      · simp [castIntVal?] at hir; subst hir
        refine hret_i (_root_.Aeneas.Std.Bool.toIScalar 64 ity_out true) rfl ?_
        rw [_root_.Aeneas.Std.Bool.toIScalar_val hw1 true, ← hbm_i, Int.bmod_def]
        simp only [↓reduceIte, ← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow, hhalf]
        rw [Int.emod_eq_of_lt (by omega) (by omega),
          ite_eq_left_iff.mpr (fun h => absurd (by omega : 1 < (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1)) h)]
    | char c =>
      simp [castIntVal?] at hir; subst hir
      refine hret_i (_root_.Aeneas.Std.Char.toIScalar 64 ity_out c) rfl ?_
      rw [← hbm_i]
      change (BitVec.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity_out) c.toNat).toInt =
        (Int.ofNat c.toNat).bmod (2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out)
      rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat]
      change (↑(c.toNat % 2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out) : Int).bmod _ = _
      rw [Int.natCast_emod, Int.bmod_def, Int.bmod_def]
      simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow]
      rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
    | unsigned u_in x =>
      simp [castIntVal?] at hir; subst hir
      refine hret_i (x.castI ity_out) rfl ?_
      rw [_root_.Aeneas.Std.UScalar.castI_val, ← hbm_i]
    | signed i_in x =>
      simp [castIntVal?] at hir; subst hir
      refine hret_i (x.castI ity_out) rfl ?_
      rw [_root_.Aeneas.Std.IScalar.castI_val, ← hbm_i]
      split
      · next hle =>
        have hw_in := _root_.Aeneas.Std.IntTy.numBits_64_pos i_in
        have hb := x.hBounds
        have hlt_pow_i : (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 i_in - 1) ≤
            (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by
          rw [← _root_.Aeneas.Std.int_ofNat_two_pow, ← _root_.Aeneas.Std.int_ofNat_two_pow]
          exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
        have hpow : (2 : Int) ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out =
            2 * (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by
          conv => lhs; rw [show _root_.Aeneas.Std.IntTy.numBits 64 ity_out =
            (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) + 1 by omega]
          rw [Int.pow_succ, Int.mul_comm]
        have hhalf : ((2 : Int) ^ _root_.Aeneas.Std.IntTy.numBits 64 ity_out + 1) / 2 =
            (2 : Int) ^ (_root_.Aeneas.Std.IntTy.numBits 64 ity_out - 1) := by rw [hpow]; omega
        rw [Int.bmod_def]; simp only [← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow, hhalf]
        by_cases hn : 0 ≤ x.val
        · rw [Int.emod_eq_of_lt hn (by omega)]; split <;> omega
        · rw [← Int.add_emod_right x.val _, Int.emod_eq_of_lt (by omega) (by omega)]; split <;> omega
      · rfl

private theorem ers_except_bind_ok {ε α β : Type _} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error _ => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_scalarResolved_bind_ty_eq (T : Type) [Target T] (ty : _root_.MiniRust.Ty) (inh : Bool := true)
    {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := ers_except_bind_ok hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  rw [hf]
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0; rfl

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_resolvePolyTy_of_int {bundle : PolyBundle} {env : MonoEnv} {id : PolyTyId}
    {it : IntType} {ps : Bool} {mTy : _root_.MiniRust.Ty}
    (hb : bundle.polyTypes[id]? = some (.Int it ps)) (hr : resolvePolyTy? T bundle env id = .ok mTy) :
    mTy = .Int it := by
  have hlt : id < bundle.polyTypes.size := by
    cases h : bundle.polyTypes[id]? with
    | none => rw [h] at hb; cases hb
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hget : getPolyTy? bundle id = .ok (.Int it ps) := by
    unfold getPolyTy?; simp only [hlt, ↓reduceDIte]; rw [(Array.getElem?_eq_some_iff.mp hb).2]; rfl
  unfold resolvePolyTy? at hr
  cases hr0 : resolvePoly? T bundle env id with
  | error _ => simp [hr0, Functor.map, Except.map] at hr
  | ok r0 =>
    simp only [hr0, Functor.map, Except.map, Except.ok.injEq] at hr
    unfold resolvePoly? at hr0
    rw [hget] at hr0
    dsimp only [bind, Except.bind] at hr0
    exact hr.symm.trans (ers_scalarResolved_bind_ty_eq T (.Int it) true hr0)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_resolvePolyTy_of_bool {bundle : PolyBundle} {env : MonoEnv} {id : PolyTyId} {mTy : _root_.MiniRust.Ty}
    (hb : bundle.polyTypes[id]? = some .Bool) (hr : resolvePolyTy? T bundle env id = .ok mTy) :
    mTy = .Bool := by
  have hlt : id < bundle.polyTypes.size := by
    cases h : bundle.polyTypes[id]? with
    | none => rw [h] at hb; cases hb
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hget : getPolyTy? bundle id = .ok .Bool := by
    unfold getPolyTy?; simp only [hlt, ↓reduceDIte]; rw [(Array.getElem?_eq_some_iff.mp hb).2]; rfl
  unfold resolvePolyTy? at hr
  cases hr0 : resolvePoly? T bundle env id with
  | error _ => simp [hr0, Functor.map, Except.map] at hr
  | ok r0 =>
    simp only [hr0, Functor.map, Except.map, Except.ok.injEq] at hr
    unfold resolvePoly? at hr0
    rw [hget] at hr0
    dsimp only [Bind.bind, bind, Except.bind] at hr0
    generalize (_root_.MiniRust.Ty.Bool : _root_.MiniRust.Ty) = ty_b at hr0
    exact hr.symm.trans (ers_scalarResolved_bind_ty_eq T ty_b true hr0)

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_resolvePolyTy_of_char {bundle : PolyBundle} {env : MonoEnv} {id : PolyTyId} {mTy : _root_.MiniRust.Ty}
    (hb : bundle.polyTypes[id]? = some .Char) (hr : resolvePolyTy? T bundle env id = .ok mTy) :
    mTy = IntType.charType := by
  have hlt : id < bundle.polyTypes.size := by
    cases h : bundle.polyTypes[id]? with
    | none => rw [h] at hb; cases hb
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hget : getPolyTy? bundle id = .ok .Char := by
    unfold getPolyTy?; simp only [hlt, ↓reduceDIte]; rw [(Array.getElem?_eq_some_iff.mp hb).2]; rfl
  unfold resolvePolyTy? at hr
  cases hr0 : resolvePoly? T bundle env id with
  | error _ => simp [hr0, Functor.map, Except.map] at hr
  | ok r0 =>
    simp only [hr0, Functor.map, Except.map, Except.ok.injEq] at hr
    unfold resolvePoly? at hr0
    rw [hget] at hr0
    dsimp only [Bind.bind, bind, Except.bind] at hr0
    generalize (IntType.charType : _root_.MiniRust.Ty) = ty_c at hr0
    exact hr.symm.trans (ers_scalarResolved_bind_ty_eq T ty_c true hr0)

theorem ers_valueInst_transmute_inv {κ : InstCtx T GF pc sem} {tbl : MonoTables}
    {pty : PolyTyId} {operand : PolyValueExpr} {res : ValueExpr}
    (hv : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv (.UnOp (.Cast (.Transmute pty)) operand) res) :
    ∃ mOperand targetTy,
      resolvePolyTy? T pc.bundle κ.monoEnv pty = .ok targetTy ∧
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv operand mOperand ∧
      res = .UnOp (.Cast (.Transmute targetTy)) mOperand := by
  cases hv with
  | unOp _ _ mOperand _ hvi hlow =>
    unfold lowerUnOpExpr? at hlow; dsimp only at hlow
    cases hr : resolvePolyTy? T pc.bundle κ.monoEnv pty with
    | error _ => simp [hr, Bind.bind, Except.bind] at hlow
    | ok t =>
      simp only [hr, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hlow
      exact ⟨mOperand, t, rfl, hvi, hlow.symm⟩

theorem ers_val_valid_char (env : GlobalEnv (BasicMem T)) (c : Char) :
    ⊢@{IProp GF} val_valid T env (.Int (Int.ofNat c.toNat)) IntType.charType := by
  obtain ⟨hrep, hniche⟩ := ers_char_to_u32_valid c
  unfold val_valid IntType.charType
  isplitr
  · unfold val_valid; ipureintro; exact hrep
  · ipureintro; exact hniche

theorem ers_integerTy_withOverflow_ret (_h8 : (Target.ptrSize T).bytesNat = 8) (it : IntegerTy) :
    let int_ty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
    ∃ al : Align, int_ty.align T = .ret al ∧
      int_ty.withOverflow T = .ret (.Tuple [(Size.ZERO, .Int int_ty), (int_ty.size, .Bool)]
        ⟨int_ty.size + ⟨al.bytesNat⟩, al, none⟩ none) := by
  intro int_ty
  have hpow2 : SpecInt.isPowerOfTwo int_ty.size.bytes = true := by
    cases it with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide
  let al0 := min (Option.get! (Align.fromBytes int_ty.size.bytes)) (Target.intMaxAlign T)
  have hal? : int_ty.align? T = some al0 := by
    unfold IntType.align? Align.fromBytes; simp [hpow2, al0]
  refine ⟨al0, IntType.align_eq_ret_of_align? T int_ty al0 hal?, ?_⟩
  rw [IntType.withOverflow_eq_ret_iff_withOverflow?]
  have hsb : Size.fromBytes al0.bytes = some ⟨al0.bytesNat⟩ := by
    unfold Size.fromBytes Align.bytes Align.bytesNat
    have hnn : ¬ (Int.ofNat (2 ^ al0.log2) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    simp only [hnn, ↓reduceIte]; rfl
  simp [IntType.withOverflow?, hal?, hsb]

theorem ers_checkedArith_agrees (hp8 : 0 < 8) (binop : MiniRust.LLBC.BinOp) (iop : IntBinOpWithOverflow)
    (hp : (binop = .AddChecked ∧ iop = .Add) ∨ (binop = .SubChecked ∧ iop = .Sub) ∨ (binop = .MulChecked ∧ iop = .Mul))
    (ity : IntegerTy) (x y : _root_.Aeneas.Std.IntScalar 64 ity) :
    let int_ty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 ity
    let raw := match iop with | .Add => x.val + y.val | .Sub => x.val - y.val | .Mul => x.val * y.val
    ∃ z : _root_.Aeneas.Std.IntScalar 64 ity,
      _root_.Aeneas.Std.evalIntBinOp binop x.toScalarVal y.toScalarVal =
        .ok (.intWithOverflow ity z (!int_ty.canRepresent raw)) ∧
      z.val = int_ty.bringInBounds raw := by
  intro int_ty raw
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ity with
  | Unsigned u =>
    have hsz := _root_.Aeneas.Std.UIntTy.toMiniTy_size_pos hp8 u
    first
      | exact ⟨x.addWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_addChecked_u u x y,
               _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 u]; rfl,
          by change (x.addWrap y).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 u).bringInBounds (x.val + y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
               _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.addWrap_val]; rfl⟩
      | exact ⟨x.subWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_subChecked_u u x y,
               _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 u]; rfl,
          by change (x.subWrap y).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 u).bringInBounds (x.val - y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
               _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.subWrap_val]; rfl⟩
      | exact ⟨x.mulWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_mulChecked_u u x y,
               _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 u]; rfl,
          by change (x.mulWrap y).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 u).bringInBounds (x.val * y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
               _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.mulWrap_val]; rfl⟩
  | Signed i =>
    have hw := _root_.Aeneas.Std.IntTy.numBits_64_pos i
    have hsz := _root_.Aeneas.Std.IntTy.toMiniTy_size_pos hp8 i
    have hmul : (MiniRust.LLBC.IntegerTy.Signed i).byteSize 8 * 8 = _root_.Aeneas.Std.IntTy.numBits 64 i := by
      cases i <;> rfl
    first
      | exact ⟨x.addWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_addChecked_i i hw x y,
               _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 i]; rfl,
          by change (x.addWrap y).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 i).bringInBounds (x.val + y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul,
               _root_.Aeneas.Std.IScalar.addWrap_val, BitVec.toInt_ofInt]; rfl⟩
      | exact ⟨x.subWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_subChecked_i i hw x y,
               _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 i]; rfl,
          by change (x.subWrap y).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 i).bringInBounds (x.val - y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul,
               _root_.Aeneas.Std.IScalar.subWrap_val, BitVec.toInt_ofInt]; rfl⟩
      | exact ⟨x.mulWrap y,
          by dsimp only [_root_.Aeneas.Std.IntScalar.toScalarVal, int_ty, raw, _root_.Aeneas.Std.IntegerTy.toMiniTy]
             rw [_root_.Aeneas.Std.evalIntBinOp_mulChecked_i i hw x y,
               _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 i]; rfl,
          by change (x.mulWrap y).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 i).bringInBounds (x.val * y.val)
             unfold IntType.bringInBounds
             rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul,
               _root_.Aeneas.Std.IScalar.mulWrap_val, BitVec.toInt_ofInt]; rfl⟩

theorem ers_isU8PolyTy_sound {bundle : PolyBundle} {id : PolyTyId} (h : isU8PolyTy bundle id = true) :
    bundle.polyTypes[id]? = some (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩) := by
  unfold isU8PolyTy at h; split at h <;> simp_all [Size.fromBytesConst]

theorem ers_isU32PolyTy_sound {bundle : PolyBundle} {id : PolyTyId} (h : isU32PolyTy bundle id = true) :
    bundle.polyTypes[id]? = some (.Int u32IntTy) := by
  unfold isU32PolyTy at h; split at h <;> simp_all [u32IntTy]

theorem ers_isUsizePolyTy_sound {ptrSize : Nat} {bundle : PolyBundle} {id : PolyTyId}
    (h : isUsizePolyTy ptrSize bundle id = true) :
    ∃ ps, bundle.polyTypes[id]? = some (.Int (usizeIntTy ptrSize) ps) := by
  unfold isUsizePolyTy at h
  cases hb : bundle.polyTypes[id]? with
  | none => simp [hb] at h
  | some def_ =>
    cases def_ <;> simp [hb] at h
    rename_i it ps; rw [h]; exact ⟨ps, rfl⟩

theorem ers_lval_constInt_poly {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {tbl : MonoTables} {iv : Int} {mt : IntType} {ps : Bool} {ity : PolyTyId} {mmZero : ValueExpr}
    (hb : pc.bundle.polyTypes[ity]? = some (.Int mt ps))
    (hv : ValueInst T pc.bundle pc.env.prog tbl ctx.κ.monoEnv (.Constant (.Int iv mt) ity) mmZero)
    {self : Thread (BasicMem T)} {E F : CoPset} :
    (emp : IProp GF) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid E F F self mmZero
        (fun lv lty => iprop(⌜lv = .Int iv ∧ lty = .Int mt⌝)) := by
  cases hv with
  | constantEnumInt _ _ _ _ _ _ _ _ _ hres | constantUnitInt _ _ _ _ _ hres =>
    cases hres' : resolvePolyTy? T pc.bundle ctx.κ.monoEnv ity <;> rw [hres'] at hres
    · cases hres
    · cases ers_resolvePolyTy_of_int hb hres'; cases hres
  | constant _ _ mTy _ hres _ hc =>
    have hm : mTy = .Int mt := ers_resolvePolyTy_of_int hb hres
    subst hm
    exact lval_constInst_intPlain ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      self hc (fun _ _ h => by cases h)

theorem ers_scalarValToCarrier?_rel {sc : CharonStateCtx T GF Eff pc krate fd}
    (h8 : (Target.ptrSize T).bytesNat = 8)
    {s_out : ScalarTy} {sv_out : _root_.Aeneas.Std.ScalarVal 64}
    {a_out : sc.ctx.carrier (.scalar s_out)} {mv_out : MrValue} {ty_out : _root_.MiniRust.Ty}
    (hsc : _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out = some a_out)
    (hm : match s_out, sv_out with
      | .Bool, .bool b => mv_out = .Bool b ∧ ty_out = .Bool
      | .Char, .char c => mv_out = .Int (Int.ofNat c.toNat) ∧ ty_out = IntType.charType
      | .Integer (.Unsigned u), .unsigned u' z =>
        u' = u ∧ mv_out = .Int z.val ∧ ty_out = .Int (_root_.Aeneas.Std.UIntTy.toMiniTy 8 u)
      | .Integer (.Signed i), .signed i' z =>
        i' = i ∧ mv_out = .Int z.val ∧ ty_out = .Int (_root_.Aeneas.Std.IntTy.toMiniTy 8 i)
      | _, _ => False) :
    CharonEvalScalarRel sc s_out a_out mv_out ty_out := by
  cases s_out with
  | Float _ => cases sv_out <;> exact False.elim hm
  | Bool =>
    cases sv_out <;> try exact False.elim hm
    simp only [_root_.Aeneas.Sym.scalarValToCarrier?, Option.some.injEq] at hsc; subst hsc
    simpa [CharonEvalScalarRel] using hm
  | Char =>
    cases sv_out <;> try exact False.elim hm
    simp only [_root_.Aeneas.Sym.scalarValToCarrier?, Option.some.injEq] at hsc; subst hsc
    simpa [CharonEvalScalarRel] using hm
  | Integer it =>
    cases it with
    | Unsigned u =>
      cases sv_out with
      | unsigned u' z =>
        rcases hm with ⟨rfl, rfl, rfl⟩
        simp only [_root_.Aeneas.Sym.scalarValToCarrier?, ↓reduceDIte, Option.some.injEq] at hsc; subst hsc
        exact ⟨by simp, congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 u').symm⟩
      | _ => exact False.elim hm
    | Signed i =>
      cases sv_out with
      | signed i' z =>
        rcases hm with ⟨rfl, rfl, rfl⟩
        simp only [_root_.Aeneas.Sym.scalarValToCarrier?, ↓reduceDIte, Option.some.injEq] at hsc; subst hsc
        exact ⟨by simp, congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 i').symm⟩
      | _ => exact False.elim hm

theorem ers_fupd_ub_elim {α : Type} (MS : MagicSpecs GF Eff)
    {TermPost : TerminationInfo → IProp GF}
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝)
    (msg : String) (Ψ : α → IProp GF) {P : IProp GF} :
    wpWith MS ⊤ TermPost (Aeneas.ITree.ub msg) Ψ ⊢@{IProp GF} |={⊤}=> P := by
  iintro Hwp
  imod wpWith_ub_elim_of_noUb MS TermPost hNoUb msg Ψ $$ Hwp with %hf
  exact False.elim hf

theorem ers_LValWP_lupd1_r {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (γt : LLBCThreadId) (γf : GName)
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {E F₁ F₂ : CoPset} {self : Thread (BasicMem T)} {ve : ValueExpr}
    {Φ : MrValue → _root_.MiniRust.Ty → IProp GF} :
    LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve
      (fun mv mty => LUpd1 κ γt γf E F₂ (Φ mv mty)) ⊢@{IProp GF}
      LValWP κ γt γf SpawnOblig TermPost tid E F₁ F₂ self ve Φ := by
  iintro Hwp
  iapply LValWP_lupd_r κ γt γf SpawnOblig TermPost tid $$ Hwp
  iintro %mv %mty H; iexact H

/-! ### `checkPatOp` Pattern-Wrapped Scalar Operand Helpers (`[P2-ERS-1]`) -/

/-- Decidable `checkPatOp` predicate matching `AstLowerExpr.lean:2517–2524`. -/
def checkPatOp (krate : TcbCrate) (ptrSize : Nat) (bundle : PolyBundle)
    (rawOp : TcbOperand) (e : PolyValueExpr) : Bool :=
  match operandTy rawOp with
  | .Pattern _ _ =>
    match e with
    | .UnOp (.Cast (.Transmute uty)) mOp =>
      checkTyLowers krate ptrSize bundle (unwrapPatternTy (operandTy rawOp)) uty &&
      checkOperandLowers krate ptrSize bundle rawOp mOp
    | _ => false
  | _ => checkOperandLowers krate ptrSize bundle rawOp e

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_checkPatOp_has_operandLowers {krate_e : TcbCrate} {bundle : PolyBundle} {ptrSize : Nat}
    {op : TcbOperand} {e : PolyValueExpr}
    (h : checkPatOp krate_e ptrSize bundle op e = true) :
    ∃ mOp, OperandLowers krate_e ptrSize bundle op mOp := by
  unfold checkPatOp at h
  cases hty : operandTy op with
  | Pattern _ _ =>
    rw [hty] at h
    cases e with | UnOp u mOp => ?_ | _ => simp at h
    cases u with | Cast c => ?_ | _ => simp at h
    cases c with | Transmute uty => ?_ | _ => simp at h
    simp only [Bool.and_eq_true] at h
    exact ⟨mOp, h.2⟩
  | _ => rw [hty] at h; exact ⟨e, h⟩

private def ersScalarMiniTy : ScalarTy → _root_.MiniRust.Ty
  | .Bool => .Bool
  | .Integer it => .Int (integerTyToMini 8 it)
  | .Char => IntType.charType
  | .Float _ => .Bool

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
private theorem ers_scalarTy_noSafePtrs_layout (T : Type) [Target T] :
    ∀ (s : ScalarTy) (hs_nf : ∀ f, s ≠ .Float f),
      (ersScalarMiniTy s).hasNoSafePtrs = true ∧ ∃ sz al, (ersScalarMiniTy s).layout T = .ret (.Sized sz al) := by
  intro s hs_nf
  cases s with
  | Float f => exact False.elim (hs_nf f rfl)
  | Bool =>
    dsimp only [ersScalarMiniTy]
    exact ⟨by simp [_root_.MiniRust.Ty.hasNoSafePtrs], ⟨1⟩, Align.ONE,
      Ty.layout_eq_ret_of_layout? T .Bool _ rfl⟩
  | Integer it =>
    dsimp only [ersScalarMiniTy]
    let mt := integerTyToMini 8 it
    have hpow : SpecInt.isPowerOfTwo mt.size.bytes = true := by
      cases it with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide
    let al := min (Option.get! (Align.fromBytes mt.size.bytes)) (Target.intMaxAlign T)
    have hal? : mt.align? T = some al := by
      unfold IntType.align? Align.fromBytes; simp [hpow, al]
    have hlay : (_root_.MiniRust.Ty.Int mt).layout T = .ret (.Sized mt.size al) :=
      Ty.layout_eq_ret_of_layout? T (.Int mt) _ (by simp [_root_.MiniRust.Ty.layout?, hal?])
    exact ⟨by simp [_root_.MiniRust.Ty.hasNoSafePtrs], mt.size, al, hlay⟩
  | Char =>
    dsimp only [ersScalarMiniTy]
    have hal32? : u32IntTy.align? T = some (min ⟨2⟩ (Target.intMaxAlign T)) := by
      unfold IntType.align? u32IntTy Align.fromBytes
      have h4 : SpecInt.isPowerOfTwo (Size.fromBytesConst 4).bytes = true := by decide
      simp [h4]; rfl
    have hlay_c : IntType.charType.layout T = .ret (.Sized u32IntTy.size (min ⟨2⟩ (Target.intMaxAlign T))) :=
      Ty.layout_eq_ret_of_layout? T IntType.charType _
        (by simp [IntType.charType, _root_.MiniRust.Ty.layout?, show IntType.U32 = u32IntTy from rfl, hal32?])
    exact ⟨by simp [_root_.MiniRust.Ty.hasNoSafePtrs, IntType.charType], u32IntTy.size, min ⟨2⟩ (Target.intMaxAlign T), hlay_c⟩

/-- Step either a plain `OperandLowers` or a `.Pattern` `.UnOp (.Cast (.Transmute uty)) mOp` wrapper
    (`checkPatOp`, `AstLowerExpr.lean:2517–2524`) into the same `evalOperandRange_pending_sound` postcondition. -/
theorem ers_evalOperandRange_checkPatOp_pending_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hwf : CharonEvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (pending : List (PendingEntry T))
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {v_op : SymVal} {s : ScalarTy}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s))}
    (hs₀ : (pushPendingAnons Ω (pending.map Prod.fst)).freshSym ≤ s₀)
    (hop_eval : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω op v_op (.scalar s) Ω' it_op)
    (hs_nf : ∀ f, s ≠ .Float f)
    (hpat_s : unwrapPatternTy (operandTy op.erase) = .Scalar s)
    {mE : PolyValueExpr} {mmE : ValueExpr}
    (hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true)
    (hchk : checkPatOp ctx.krate ctx.ptrSize pc.bundle op.erase mE = true)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mE mmE)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s)) → IProp GF) :
    CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
          (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ ∧
          CharonEvalScalarRel sc s a_out mv ty_mr⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, .scalar s, mv, ty_mr)]) env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmE Φ := by
  have h8 : (Target.ptrSize T).bytesNat = 8 := hwf.hPtrBytes8
  have hptr8 : ctx.ptrSize = 8 := hwf.hptr8
  unfold checkPatOp at hchk
  cases hty_op : operandTy op.erase with
  | Pattern base pat =>
    rw [hty_op] at hchk
    cases mE with | UnOp u mOp => ?_ | _ => simp at hchk
    cases u with | Cast c => ?_ | _ => simp at hchk
    cases c with | Transmute uty => ?_ | _ => simp at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hty_u, hop_l⟩ := hchk
    rw [hty_op] at hpat_s
    rw [hpat_s] at hty_u
    obtain ⟨mOp', targetTy, hres_t, hv_op, rfl⟩ := ers_valueInst_transmute_inv hvi
    have htgt_eq : targetTy = ersScalarMiniTy s := by
      cases s with
      | Float f => exact absurd rfl (hs_nf f)
      | Bool =>
        have hb : pc.bundle.polyTypes[uty]? = some .Bool := by
          dsimp only [TyLowers, checkTyLowers] at hty_u
          rw [checkTyLowersAux.eq_def] at hty_u
          cases hp : pc.bundle.polyTypes[uty]? <;> rw [hp] at hty_u <;> try contradiction
          rename_i d; cases d <;> simp at hty_u ⊢
        exact ers_resolvePolyTy_of_bool hb hres_t
      | Integer it =>
        have ⟨ps, hi⟩ : ∃ ps, pc.bundle.polyTypes[uty]? = some (.Int (integerTyToMini 8 it) ps) := by
          dsimp only [TyLowers, checkTyLowers] at hty_u
          rw [checkTyLowersAux.eq_def] at hty_u
          cases hp : pc.bundle.polyTypes[uty]? <;> rw [hp] at hty_u <;> try contradiction
          rename_i d; cases d <;> simp [hptr8] at hty_u ⊢; subst hty_u; exact ⟨_, rfl⟩
        exact ers_resolvePolyTy_of_int hi hres_t
      | Char =>
        have hc : pc.bundle.polyTypes[uty]? = some .Char := by
          dsimp only [TyLowers, checkTyLowers] at hty_u
          rw [checkTyLowersAux.eq_def] at hty_u
          cases hp : pc.bundle.polyTypes[uty]? <;> rw [hp] at hty_u <;> try contradiction
          rename_i d; cases d <;> simp at hty_u ⊢
        exact ers_resolvePolyTy_of_char hc hres_t
    have hwf_t : targetTy.Wf T pc.env.prog := by
      have hrt : ∃ rty_t, ctx.κ.resolvePoly? uty false 64 = .ok rty_t ∧ rty_t.ty = targetTy := by
        have hr := hres_t
        unfold resolvePolyTy? at hr
        cases hr0 : MiniRust.Poly.resolvePoly? T pc.bundle ctx.κ.monoEnv uty with
        | error _ => simp [hr0, Functor.map, Except.map] at hr
        | ok r0 =>
          simp only [hr0, Functor.map, Except.map, Except.ok.injEq] at hr
          exact ⟨r0, hr0, hr⟩
      rcases hrt with ⟨rty_t, hres_rty, hty_rty⟩
      rw [← hty_rty]
      exact ctx.κ.resolvePoly?_ty_wf hres_rty
    obtain ⟨hno_t, sz, al, hlay_t⟩ := ers_scalarTy_noSafePtrs_layout T s hs_nf
    rw [← htgt_eq] at hno_t hlay_t
    iintro Hsim Hwp Hk
    iapply (lval_cast_transmute_noSafePtrs ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th targetTy mOp' hno_t Φ
      iprop(CharonSimInvPending sc ci TermPost extPin fr Ω pending env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_op env_exec) Ψ ∗
        (∀ env_out a_out mv ty_mr,
          ⌜SymEnvValsAgreeOn (pushPendingAnons Ω' (pending.map Prod.fst)) env_exec env_out ∧
            (pushPendingAnons Ω' (pending.map Prod.fst ++ [v_op])).freshSym ≤ s₁ ∧
            CharonEvalScalarRel sc s a_out mv ty_mr⌝ -∗
          Ψ (env_out, a_out) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω' (pending ++ [(v_op, .scalar s, mv, ty_mr)]) env_out extHook -∗
          val_valid T pc.env mv ty_mr -∗
          Φ mv ty_mr))) $$ [Hsim Hwp Hk]
    · iintro ⟨Hsim', Hwp', Hk'⟩
      iapply evalOperandRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval hop_ast hop_l hv_op
        $$ Hsim' Hwp'
      iintro %env_out %a_out %mv %old_ty %⟨hagr, hs₁, hsc⟩ Hψ Hsim_out #Hvv
      have hsc_s := hsc s rfl
      have hold_eq : old_ty = targetTy := by
        rw [htgt_eq]
        cases s with
        | Float f => exact absurd rfl (hs_nf f)
        | Bool => exact hsc_s.2
        | Char => exact hsc_s.2
        | Integer it =>
          cases it with
          | Unsigned u => exact hsc_s.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 u))
          | Signed i => exact hsc_s.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 i))
      subst hold_eq
      have hvv_pure : ValueValid T pc.env.prog mv old_ty := by
        rw [htgt_eq]
        cases s with
        | Float f => exact False.elim (hs_nf f rfl)
        | Bool =>
          obtain ⟨rfl, _⟩ := hsc_s; unfold ValueValid ersScalarMiniTy; trivial
        | Char =>
          obtain ⟨rfl, _⟩ := hsc_s
          obtain ⟨hrep32, hniche⟩ := ers_char_to_u32_valid (cast sc.ctx.carrier_char a_out)
          dsimp only [ersScalarMiniTy]
          unfold ValueValid IntType.charType; exact ⟨by unfold ValueValid; exact hrep32, hniche⟩
        | Integer it =>
          cases it with
          | Unsigned u =>
            obtain ⟨rfl, _⟩ := hsc_s
            dsimp only [ersScalarMiniTy]; unfold ValueValid
            rw [ers_integerTyToMini_eq (.Unsigned u), ← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy (by decide) u]
            exact _root_.Aeneas.Std.UScalar.canRepresent_val _
          | Signed i =>
            obtain ⟨rfl, _⟩ := hsc_s
            dsimp only [ersScalarMiniTy]; unfold ValueValid
            rw [ers_integerTyToMini_eq (.Signed i), ← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy (by decide) i]
            exact _root_.Aeneas.Std.IScalar.canRepresent_val (_root_.Aeneas.Std.IntTy.numBits_64_pos i) _
      obtain ⟨bytes, henc⟩ := ty_encode_exists T hwf.hWidePtrWf pc.env.prog old_ty mv hwf_t hvv_pure
      have hdec := Ty.decode_encode_roundtrip_ret pc.env.prog old_ty mv bytes hwf_t hvv_pure
        ((runPanic_eq_ok_iff _ _).mpr henc)
      iexists al, al, sz, bytes, mv
      isplitr; · ipureintro; exact ⟨hlay_t, hlay_t, henc, hdec⟩
      isplitr; · iexact Hvv
      iintro #Hvv'
      iapply Hk' $$ %env_out %a_out %mv %old_ty [] Hψ Hsim_out Hvv'
      ipureintro; exact ⟨hagr, hs₁, hsc_s⟩
    · iframe Hsim Hwp Hk
  | _ =>
    rw [hty_op] at hchk
    iintro Hsim Hwp Hk
    iapply evalOperandRange_pending_sound hwf hstab pending fr th hth env_exec hs₀ hop_eval hop_ast hchk hvi Φ Ψ
      $$ Hsim Hwp
    iintro %e %a %m %t %⟨ha, hs₁, hsc⟩ Hψ Hs #Hv
    iapply Hk $$ %e %a %m %t [] Hψ Hs Hv
    ipureintro; exact ⟨ha, hs₁, hsc s rfl⟩

/-! ### Additional Helpers for `[P1-ERS-2]` & `[P1-ERS-6]` (`Int`, `DestTy`, & Non-Moving `Repeat`) -/

theorem ers_intToIntegerCarrier_canRepresent_rel
    (h8 : (Target.ptrSize T).bytesNat = 8)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {it : IntegerTy} {n : Int} {a : sc.ctx.carrier (.scalar (.Integer it))}
    (h : intToIntegerCarrier? sc.ctx it n = some a) :
    (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).canRepresent n = true ∧
    CharonEvalScalarRel sc (.Integer it) a (.Int n) (.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)) := by
  have hp8 : 0 < 8 := by decide
  cases it with
  | Unsigned uty =>
    simp only [intToIntegerCarrier?, Option.map_eq_some_iff] at h
    rcases h with ⟨u, hu, rfl⟩
    obtain ⟨hrep, hval⟩ := (_root_.Aeneas.Std.UScalar.ofInt?_eq_some_iff n u).mp hu
    refine ⟨(_root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty n).symm.trans hrep, ?_⟩
    exact ⟨by simp [hval], congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 uty).symm⟩
  | Signed ity =>
    simp only [intToIntegerCarrier?, Option.map_eq_some_iff] at h
    rcases h with ⟨i, hi, rfl⟩
    obtain ⟨hrep, hval⟩ := (_root_.Aeneas.Std.IScalar.ofInt?_eq_some_iff n i).mp hi
    refine ⟨(_root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity n).symm.trans hrep, ?_⟩
    exact ⟨by simp [hval], congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 ity).symm⟩

theorem ers_intToIntegerCarrier_val_valid
    (h8 : (Target.ptrSize T).bytesNat = 8)
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {it : IntegerTy} {n : Int} {a : sc.ctx.carrier (.scalar (.Integer it))}
    (h : intToIntegerCarrier? sc.ctx it n = some a) :
    ⊢@{IProp GF} val_valid T pc.env (.Int n) (.Int (integerTyToMini 8 it)) := by
  have hrep := (ers_intToIntegerCarrier_canRepresent_rel h8 sc h).1
  rw [← ers_integerTyToMini_eq it] at hrep
  unfold val_valid; dsimp only; ipureintro; exact hrep

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_rvalDestTyMatches_int_inv {aliasFuel : Nat} {it_d it : IntegerTy}
    (h : ∃ τ_dest,
      (SymTy.ofLLBCTy? krate aliasFuel (.Scalar (.Integer it_d))).map
        (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
      (SymTy.scalar (.Integer it)).eqUpToRegions τ_dest = true) :
    it_d = it := by
  rcases h with ⟨τ_dest, h1, h2⟩
  simp [SymTy.ofLLBCTy?, SymTy.substRegion] at h1
  subst h1
  simp only [SymTy.eqUpToRegions] at h2
  have hbe : (ScalarTy.Integer it == ScalarTy.Integer it_d) = true := h2
  cases it <;> cases it_d <;> simp only [BEq.beq] at hbe <;>
    first
    | exact False.elim (Bool.false_ne_true hbe)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact False.elim (Bool.false_ne_true hbe))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_rvalDestTyMatches_pattern_scalar_false {aliasFuel : Nat}
    {base : MiniRust.LLBC.Reg.Ty} {pat : MiniRust.LLBC.Reg.TypePattern} {s : ScalarTy}
    (h : ∃ τ_dest,
      (SymTy.ofLLBCTy? krate aliasFuel (.Pattern base pat)).map
        (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
      (SymTy.scalar s).eqUpToRegions τ_dest = true) :
    False := by
  rcases h with ⟨τ_dest, h1, h2⟩
  simp only [SymTy.ofLLBCTy?, Option.map_eq_some_iff] at h1
  rcases h1 with ⟨τ₀, hopt, rfl⟩
  cases hτ₀ : SymTy.ofLLBCTy? krate aliasFuel base 0 <;> simp [hτ₀] at hopt
  rename_i b; subst hopt
  simp [SymTy.substRegion, SymTy.eqUpToRegions] at h2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_evalPlaceAndOperandAtRange_nonMoving_state_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} :
    ∀ n : Nat,
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts n s₀ s₁ Ω pl sp Ω₁ it_pl →
        pl.projOperandsAllNonMoving = true → Ω₁ = Ω) ∧
      (∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy} {it_op},
        EvalOperandAtRange krate opaqueAdts ctx sglobSig n s₀ s₁ Ω op v τ Ω₁ it_op →
        op.isNonMoving = true → Ω₁ = Ω)
  | 0 => ⟨fun h _ => False.elim h, fun hop hnm => by
      dsimp only [EvalOperandAtRange] at hop
      cases hop <;> first | exact False.elim ‹False› | rfl⟩
  | n + 1 =>
    let ih := ers_evalPlaceAndOperandAtRange_nonMoving_state_eq n
    have hpl : ∀ {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {it_pl},
        EvalPlaceExprAtRange krate ctx sglobSig opaqueAdts (n + 1) s₀ s₁ Ω pl sp Ω₁ it_pl →
        pl.projOperandsAllNonMoving = true → Ω₁ = Ω := by
      intro s₀ s₁ Ω Ω₁ pl sp it_pl hp hnm
      dsimp only [EvalPlaceExprAtRange] at hp
      induction hp with
      | «local» | global => rfl
      | deref _ _ _ _ _ ihp | field _ _ _ _ _ _ _ ihp | ptrMetadata _ _ _ _ _ ihp =>
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving] at hnm
        exact ihp hnm
      | index _ hidx _ ihp =>
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving, Bool.and_eq_true] at hnm
        exact (ih.2 hidx hnm.2).trans (ihp hnm.1)
      | subslice _ hfr hto _ _ ihp =>
        simp only [MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving, Bool.and_eq_true] at hnm
        exact (ih.2 hto hnm.2).trans ((ih.2 hfr hnm.1.2).trans (ihp hnm.1.1))
    ⟨hpl, fun hop hnm => by
      dsimp only [EvalOperandAtRange] at hop
      cases hop with
      | copy _ hexpr | copyStatic hexpr | copyDynStatic hexpr =>
        simp only [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
        exact hpl hexpr hnm
      | move => simp [MiniRust.LLBC.Reg.Operand.isNonMoving] at hnm
      | _ => rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_evalPlaceRange_nonMoving_state_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hp : EvalPlaceExprRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hnm : pl.projOperandsAllNonMoving = true) : Ω₁ = Ω :=
  let ⟨n, hn⟩ := hp
  (ers_evalPlaceAndOperandAtRange_nonMoving_state_eq n).1 hn hnm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_evalOperandRange_nonMoving_state_eq
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : MiniRust.LLBC.Reg.Operand} {v : SymVal} {τ : SymTy}
    {it_op : SymExecEnv ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hop : EvalOperandRange krate opaqueAdts ctx sglobSig s₀ s₁ Ω op v τ Ω₁ it_op)
    (hnm : op.isNonMoving = true) : Ω₁ = Ω :=
  let ⟨n, hn⟩ := hop
  (ers_evalPlaceAndOperandAtRange_nonMoving_state_eq n).2 hn hnm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_refreshCopyValListRange_len
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} :
    ∀ {s₀ s₁ : SymId} {vs vs' : List SymVal} {newSyms : List SymId}
      {upd : SymValEnv ctx → SymValEnv ctx},
      RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd → vs'.length = vs.length
  | _, _, _, _, _, _, .nil _ => rfl
  | _, _, _, _, _, _, .cons _ htl => by simp [ers_refreshCopyValListRange_len htl]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_hole_read_syms_sub_allSyms
    {Ω : SymState} {h : SymHole} {v : SymVal} (hr : h.read? Ω = some v) :
    ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms := by
  intro σ hvc
  have hc_plug : ∀ (C : SymValCtx), (C.plug v).containsSym σ = true := fun C => by
    induction C with
    | hole => exact hvc
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
    | tuple pre C' post ih | variant _ _ _ pre C' post ih
    | array _ pre C' post ih | slice _ pre C' post ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and,
        Subtype.exists, List.mem_append, List.mem_cons]
      exact ⟨C'.plug v, Or.inr (Or.inl rfl), ih⟩
  rw [mem_allSyms_iff_containsSym]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr
    cases hx : Ω.getLocal? x <;> simp [hx] at hr
    rename_i s; cases s <;> simp at hr; rename_i root
    have hroot := SymValCtx.extract?_eq_some_iff.mp hr
    subst hroot; exact Or.inl ⟨x, C.plug v, hx, hc_plug C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr
    cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i root
    have hroot := SymValCtx.extract?_eq_some_iff.mp hr
    subst hroot; exact Or.inr (Or.inl ⟨u, C.plug v, hu, hc_plug C⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_absHole_read_syms_sub_allSyms
    {Ω : SymState} {t : SymReadTarget} {v : SymVal}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some v) :
    ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms := by
  intro σ hvc
  cases t with
  | symHole h => exact ers_hole_read_syms_sub_allSyms hr σ hvc
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr
    rename_i A
    cases he : A.entries[idx]? <;> simp [he] at hr
    rename_i e
    cases hv : e.val? <;> simp [hv] at hr
    rename_i root
    have hroot := SymValCtx.extract?_eq_some_iff.mp hr
    have hc_plug : ∀ (C' : SymValCtx), (C'.plug v).containsSym σ = true := fun C' => by
      induction C' with
      | hole => exact hvc
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [SymValCtx.plug, SymVal.containsSym] using ih
      | tuple pre C'' post ih | variant _ _ _ pre C'' post ih
      | array _ pre C'' post ih | slice _ pre C'' post ih =>
        simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and,
          Subtype.exists, List.mem_append, List.mem_cons]
        exact ⟨C''.plug v, Or.inr (Or.inl rfl), ih⟩
    have hc_root : root.containsSym σ = true := hroot ▸ hc_plug C
    have hm_A : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
    have hm_e : e ∈ A.entries := List.mem_of_getElem? he
    have hc_e : e.containsSym σ = true := by
      cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;>
        simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hc_root
    rw [mem_allSyms_iff_containsSym]
    exact Or.inr (Or.inr ⟨A, hm_A, by simp [RegionAbs.containsSym]; exact ⟨e, hm_e, hc_e⟩⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem ers_evalSymVal_congr_env
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    {Γ₁ Γ₂ : SymValEnv ctx}
    (hagr_s : ∀ σ ∈ Ω.allSyms, ∀ τ, Γ₂.sym σ τ = Γ₁.sym σ τ)
    (hagr_l : ∀ ℓ ∈ Ω.allLoans, ∀ τ, Γ₂.stat ℓ τ = Γ₁.stat ℓ τ) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      (∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₂ v τ a := by
  intro v τ a hsub hev
  refine EvalSymVal.rec (motive_1 := fun v τ a _ =>
      (∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ₂ v τ a)
    (motive_2 := fun vs elemTy as' _ =>
      (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω Γ₂ vs elemTy as')
    (motive_3 := fun vs τs tup _ =>
      (∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω Γ₂ vs τs tup)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hev hsub
  · intro b _; exact .bool b
  · intro u n u' hu _; exact .uint u n u' hu
  · intro i n i' hi _; exact .sint i n i' hi
  · intro c _; exact .char c
  · intro _ _ _ hfp heq _; exact .fnDef hfp heq
  · intro _ _ _ _ heqTy heq _; exact .boxDerefPtr heqTy heq
  · intro σ τ' τ a' hget heqTy heq hsub
    exact .sym ((hagr_s σ (hsub σ (by simp [SymVal.containsSym])) τ').trans hget) heqTy heq
  · intro σ τ' τ a' hget heqTy heq hsub
    exact .symB ((hagr_s σ (hsub σ (by simp [SymVal.containsSym])) τ').trans hget) heqTy heq
  · intro σ et' et len a' hget heqTy heq hsub
    exact .symSliceAsArray ((hagr_s σ (hsub σ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq
  · intro σ et' et len a' hget heqTy heq hsub
    exact .symBSliceAsArray ((hagr_s σ (hsub σ (by simp [SymVal.containsSym])) _).trans hget) heqTy heq
  · intro _ _ _ _ ih hsub
    exact .box (ih fun σ hc => hsub σ (by simpa [SymVal.containsSym] using hc))
  · intro _ _ _ _ _ _ ih hsub
    exact .borrowMut (ih fun σ hc => hsub σ (by simpa [SymVal.containsSym] using hc))
  · intro ℓ ρ ty_b τ t_loan snap a hfind ht hread _ ih _
    have ht_read := ers_absHole_read_syms_sub_allSyms ht hread
    exact .borrowShrLocal hfind ht hread
      (ih fun σ hc => ht_read σ (by simpa [SymVal.containsSym] using hc))
  · intro ℓ ρ ty_b τ t_loan snap a hfind ht hread _ ih _
    have ht_read := ers_absHole_read_syms_sub_allSyms ht hread
    exact .borrowRes hfind ht hread
      (ih fun σ hc => ht_read σ (by simpa [SymVal.containsSym] using hc))
  · intro ℓ ρ ty_b τ gid entry hsglob hloan heqTy heq _
    exact .borrowShrStatic hsglob hloan heqTy heq
  · intro ℓ ρ ty_b τ ty_s a' hstat hnotGlob hget heqTy heq _
    have hmem : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr
      (Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨ty_s, hstat⟩))))
    exact .borrowShrDynStatic hstat hnotGlob ((hagr_l ℓ hmem ty_s).trans hget) heqTy heq
  · intro ℓ snap τ a _ ih hsub
    exact .loanShr (ih fun σ hc => hsub σ (by simpa [SymVal.containsSym] using hc))
  · intro elemTy elemTy' es len elems' heqTy hlen _ ih hsub
    refine .array heqTy hlen (ih fun v hv σ hc => hsub σ ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro elemTy elemTy' es elems' heqTy _ ih hsub
    refine .slice heqTy (ih fun v hv σ hc => hsub σ ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro elemTy elemTy' es elems' heqTy _ ih hsub
    refine .arrayAsSlice heqTy (ih fun v hv σ hc => hsub σ ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro elemTy elemTy' es len elems' heqTy hlen _ ih hsub
    refine .sliceAsArray heqTy hlen (ih fun v hv σ hc => hsub σ ?_)
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro vs τs tup a_tup _ heq ha ih hsub
    refine .tuple (ih fun v hv σ hc => hsub σ ?_) heq ha
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro v base pat a _ heq ih hsub
    exact .pattern (ih hsub) heq
  · intro id rs ts cs trs vs fieldTys tup a hfields _ hpack ih hsub
    refine .structAdt hfields (ih fun v hv σ hc => hsub σ ?_) hpack
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro id rs ts cs trs vid disc vs vd fieldTys tup a hfields _ hpack ih hsub
    refine .enumAdt hfields (ih fun v hv σ hc => hsub σ ?_) hpack
    simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨v, hv, hc⟩
  · intro elemTy _; exact .nil elemTy
  · intro v vs elemTy a as' _ _ ih1 ih2 hsub
    exact .cons (ih1 (hsub v (.head _))) (ih2 (fun w hw => hsub w (.tail _ hw)))
  · intro _; exact .nil
  · intro v τ a _ ih hsub; exact .single (ih (hsub v (.head _)))
  · intro v₁ v₂ vs τ₁ τ₂ τs a₁ tl _ _ ih1 ih2 hsub
    exact .cons (ih1 (hsub v₁ (.head _))) (ih2 (fun w hw => hsub w (.tail _ hw)))

end ScalarAgreementHelpers

/-! ## Section 2: `fd`-Scoped AST Well-Formedness Checkers (`checkPlaceAstWf`, `checkRvalAstWf`, `checkStmtRvalsWf`) -/

section AstWfCheckers

/-- Region-retaining counterpart to `AstLowerExpr.unwrapPatternTy`. -/
def regUnwrapPatternTy : MiniRust.LLBC.Reg.Ty → MiniRust.LLBC.Reg.Ty
  | .Pattern base _ => regUnwrapPatternTy base
  | ty => ty

/-- Region-retaining counterpart to `AstLowerExpr.operandTy`. -/
def regOperandTy : MiniRust.LLBC.Reg.Operand → MiniRust.LLBC.Reg.Ty
  | .Copy pl | .Move pl => pl.ty
  | .Const c => c.ty

@[simp] theorem regUnwrapPatternTy_erase :
    ∀ (ty : MiniRust.LLBC.Reg.Ty), (regUnwrapPatternTy ty).erase = unwrapPatternTy ty.erase
  | .Pattern base _ => regUnwrapPatternTy_erase base
  | .Scalar _ | .Array _ _ | .Slice _ | .Adt _ | .Ref _ _ _ | .RawPtr _ _ | .FnDef _
  | .FnPtr _ _ _ _ _ _ _ | .DynTrait _ _ _ _ | .Never | .TypeVar _ | .TraitType _ _ _
  | .PtrMetadata _ | .Error _ => rfl

@[simp] theorem regOperandTy_erase :
    ∀ (op : MiniRust.LLBC.Reg.Operand), (regOperandTy op).erase = operandTy op.erase
  | .Copy _ | .Move _ | .Const _ => rfl

/-- Check that if `SymTy.ofLLBCTy?` yields a plain `.scalar s`, then `ty` is syntactically `.Scalar s`
    (no hidden `.Adt` type-alias hiding a scalar). -/
def checkScalarTyMatchesSym (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) : Bool :=
  match SymTy.ofLLBCTy? krate aliasFuel ty with
  | some (.scalar s) => llbcTyEq ty.erase (.Scalar s)
  | _ => true

/-- Computable AST well-formedness check for `MiniRust.LLBC.Reg.ConstExpr` (`[P1-1]`). -/
def checkConstExprAstWf (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat) :
    MiniRust.LLBC.Reg.ConstExpr → Bool
  | ⟨kind, ty⟩ =>
    checkScalarTyMatchesSym krate aliasFuel ty &&
    match kind with
    | .Bool _ => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar .Bool)
    | .Integer iv => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar (.Integer iv.ty))
    | .Char _ => llbcTyEq (unwrapPatternTy ty.erase) (.Scalar .Char)
    | .FnDef _ => match unwrapPatternTy ty.erase with | .FnDef _ => true | _ => false
    | .Repeat v cnt =>
      checkConstExprAstWf krate aliasFuel v && checkConstExprAstWf krate aliasFuel cnt
    | .Adt _ fs => fs.attach.all fun ⟨f, _⟩ => checkConstExprAstWf krate aliasFuel f
    | .Cast inner => checkConstExprAstWf krate aliasFuel inner
    | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have hlt := List.sizeOf_lt_of_mem ‹_›; omega

/-- Unwrap outer `.Pattern` wrappers and `.Alias` type declarations up to `aliasFuel`. -/
def unwrapAliasAndPatternTy (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty :=
  match aliasFuel with
  | 0 => regUnwrapPatternTy ty
  | fuel' + 1 =>
    let u := regUnwrapPatternTy ty
    match u with
    | .Adt ref =>
      if [isLoweredBoxTy krate.erase u.erase, isNonNullRef krate.erase ref.erase,
          isDynMetadataRef krate.erase ref.erase,
          ref.builtin == some .Str,
          (match ref.builtin with | some (.Tuple _) => true | _ => false)].any id then u
      else match (krate.typeDecls[ref.id]?).join with
        | some td => match td.kind with
          | .Alias inner => unwrapAliasAndPatternTy krate fuel' (substLLBCTy ref.generics inner 0)
          | _ => u
        | none => u
    | _ => u
termination_by aliasFuel

/-- Validate `srcPlace.ty` for `BoxDerefTransmute` (`*const inner` / `NonNull<inner>` / `Unique<inner>`). -/
def checkBoxDerefSrcTy (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (ty : MiniRust.LLBC.Reg.Ty) (inner : SymTy) : Bool :=
  match ty with
  | .RawPtr pt _ =>
    match (SymTy.ofLLBCTy? krate aliasFuel pt).map (·.substRegion RegionVar.normalizeSig) with
    | some pt_s => pt_s.eqUpToRegions inner
    | none => false
  | .Pattern base _ =>
    match aliasFuel with
    | 0 => false
    | fuel' + 1 => checkBoxDerefSrcTy krate fuel' base inner
  | .Adt ref =>
    if isNonNullRef krate.erase ref.erase then
      match ref.generics.types.head? with
      | some pt =>
        match (SymTy.ofLLBCTy? krate aliasFuel pt).map (·.substRegion RegionVar.normalizeSig) with
        | some pt_s => pt_s.eqUpToRegions inner
        | none => false
      | none => false
    else
      match aliasFuel with
      | 0 => false
      | fuel' + 1 =>
        match (krate.typeDecls[ref.id]?).join with
        | some td =>
          match td.kind with
          | .Alias innerAlias =>
            checkBoxDerefSrcTy krate fuel' (substLLBCTy ref.generics innerAlias 0) inner
          | .Struct (f :: _) =>
            checkBoxDerefSrcTy krate fuel' (substLLBCTy ref.generics f.ty 0) inner
          | _ => false
        | none => false
  | _ => false
termination_by (aliasFuel, sizeOf ty)

mutual
  /-- Computable `fd`-scoped AST well-formedness check for `MiniRust.LLBC.Reg.Place` (`[P1-1]`). -/
  def checkPlaceAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
      (aliasFuel : Nat) : MiniRust.LLBC.Reg.Place → Bool
    | ⟨kind, ty⟩ =>
      checkScalarTyMatchesSym krate aliasFuel ty &&
      (match kind with
      | .Local x =>
        ((fd.body.bind fun sb => sb.locals.find? (·.index == x)).map
          fun ld => llbcTyEqModRegions ty.erase ld.ty.erase).getD false
      | .Global gid gs =>
        ((krate.globalDecls[gid]?).join.map fun gd =>
          llbcTyEqModRegions ty.erase
            (if gs.types.isEmpty && gs.constGenerics.isEmpty &&
                gs.traitRefs.isEmpty && gs.regions.isEmpty then gd.ty
             else substLLBCTy gs gd.ty 0).erase).getD false
      | .Projection base elem =>
        checkPlaceAstWf krate fd aliasFuel base &&
        let uBase := unwrapAliasAndPatternTy krate aliasFuel base.ty
        match elem with
        | .Deref =>
          match uBase with
          | .Ref pt _ _ | .RawPtr pt _ => llbcTyEqModRegions ty.erase pt.erase
          | .Adt ref => isLoweredBoxTy krate.erase uBase.erase &&
            (ref.generics.types.head?.map (fun pt => llbcTyEqModRegions ty.erase pt.erase)).getD false
          | _ => false
        | .Field vid? fid =>
          match uBase with
          | .Adt ref =>
            if (match ref.builtin with | some (.Tuple _) => true | _ => false) then
              vid?.isNone && (ref.generics.types[fid]?.map (fun ft => llbcTyEqModRegions ty.erase ft.erase)).getD false
            else match (krate.typeDecls[ref.id]?).join with
              | none => false
              | some td =>
                Bool.or
                (match vid?, td.kind with
                 | none, .Struct fs | none, .Union fs =>
                   (fs[fid]?.map fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | none, .Enum [vd] =>
                   (vd.fields[fid]?.map fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | some vid, .Enum vs =>
                   ((vs[vid]?.bind fun vd => vd.fields[fid]?).map
                     fun f => llbcTyEqModRegions ty.erase (substLLBCTy ref.generics f.ty 0).erase).getD false
                 | _, _ => false)
                (vid?.isNone && fid == 0 && Bool.or (isLoweredBoxTy krate.erase uBase.erase) (isNonNullRef krate.erase ref.erase) &&
                  match (SymTy.ofLLBCTy? krate aliasFuel (ref.generics.types.head?.getD .Never) 0).map
                      (·.substRegion RegionVar.normalizeSig) with
                  | some pt_s => checkBoxDerefSrcTy krate aliasFuel ty pt_s
                  | none => false)
          | _ => false
        | .Index op _ =>
          checkOperandAstWf krate fd aliasFuel op &&
          match uBase with
          | .Array elem _ | .Slice elem => llbcTyEqModRegions ty.erase elem.erase
          | _ => false
        | .Subslice fOp tOp _ =>
          checkOperandAstWf krate fd aliasFuel fOp && checkOperandAstWf krate fd aliasFuel tOp &&
          match uBase, unwrapAliasAndPatternTy krate aliasFuel ty with
          | .Array elem _, .Slice pe | .Slice elem, .Slice pe => llbcTyEqModRegions pe.erase elem.erase
          | .Array elem _, .Array pe _ => llbcTyEqModRegions pe.erase elem.erase
          | _, _ => false
        | .Offset op _ => checkOperandAstWf krate fd aliasFuel op
        | .PtrMetadata => true) &&
      fdPlaceAstWf krate fd aliasFuel ⟨kind, ty⟩
  termination_by pl => sizeOf pl

  /-- Computable `fd`-scoped AST well-formedness check for `MiniRust.LLBC.Reg.Operand` (`[P1-1]`). -/
  def checkOperandAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
      (aliasFuel : Nat) (op : MiniRust.LLBC.Reg.Operand) : Bool :=
    match op with
    | .Copy pl | .Move pl => checkPlaceAstWf krate fd aliasFuel pl
    | .Const c => checkConstExprAstWf krate aliasFuel c && fdOperandAstWf krate fd aliasFuel (.Const c)
  termination_by sizeOf op
end

theorem checkPlaceAstWf_to_fd
    {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    {pl : MiniRust.LLBC.Reg.Place}
    (h : checkPlaceAstWf krate fd aliasFuel pl = true) :
    fdPlaceAstWf krate fd aliasFuel pl = true := by
  rcases pl with ⟨kind, ty⟩
  rw [checkPlaceAstWf.eq_def] at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2

theorem checkOperandAstWf_to_fd
    {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    {op : MiniRust.LLBC.Reg.Operand}
    (h : checkOperandAstWf krate fd aliasFuel op = true) :
    fdOperandAstWf krate fd aliasFuel op = true := by
  cases op with
  | Copy pl | Move pl =>
    rw [checkOperandAstWf.eq_def] at h
    simpa [fdOperandAstWf] using checkPlaceAstWf_to_fd h
  | Const c =>
    rw [checkOperandAstWf.eq_def] at h
    exact ((Bool.and_eq_true _ _).mp h).2

theorem checkOperandListAstWf_to_fd
    {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat}
    {ops : List MiniRust.LLBC.Reg.Operand}
    (h : ops.all (checkOperandAstWf krate fd aliasFuel ·) = true) :
    ops.all (fdOperandAstWf krate fd aliasFuel) = true :=
  List.all_eq_true.mpr fun op hop => checkOperandAstWf_to_fd ((List.all_eq_true.mp h) op hop)

theorem ers_checkPlaceAstWf_unwrapBoxField0Place
    {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl} {aliasFuel : Nat} :
    ∀ (pl : MiniRust.LLBC.Reg.Place),
      checkPlaceAstWf krate fd aliasFuel pl = true →
      checkPlaceAstWf krate fd aliasFuel (unwrapBoxField0Place pl) = true
  | { kind := .Local _, ty := _ }, h => h
  | { kind := .Global _ _, ty := _ }, h => h
  | { kind := .Projection base elem, ty := _ }, h => by
    cases elem with
    | Field _ fid =>
      cases fid with
      | zero =>
        rw [checkPlaceAstWf.eq_def] at h
        simp only [Bool.and_eq_true] at h
        exact ers_checkPlaceAstWf_unwrapBoxField0Place base h.2.1.1
      | succ _ => exact h
    | Deref | Index _ _ | Subslice _ _ _ | Offset _ _ | PtrMetadata => exact h

/-- Pure computable AST well-formedness check for `(rv, destTy)` (`[P1-1]`, `[P1-3]`).
    Excludes synthetic ill-typed constants, mismatched binary/unary operand types,
    out-of-range array-to-slice lengths, direct `Box`/`NonNull`/`DynMetadata` aggregates,
    and mismatched `BoxDerefTransmute` source places; evaluates via `by decide` on real crates. -/
def checkRvalAstWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat)
    (rv : MiniRust.LLBC.Reg.Rvalue) (destTy : MiniRust.LLBC.Reg.Ty) : Bool :=
  match rv with
  | .Use op _ => checkOperandAstWf krate fd aliasFuel op
  | .Ref pl _ | .RawPtr pl _ => checkPlaceAstWf krate fd aliasFuel pl
  | .Discriminant pl =>
    checkPlaceAstWf krate fd aliasFuel pl &&
    checkScalarTyMatchesSym krate aliasFuel destTy &&
    (match pl.ty with
     | .Adt ref =>
       !isNonNullRef krate.erase ref.erase && !isDynMetadataRef krate.erase ref.erase &&
       !(Bool.or (ref.builtin == some .Box) (((krate.typeDecls[ref.id]?).join).map (fun td => isBoxTypeDecl td.erase) |>.getD false)) &&
       !(ref.builtin == some .Str) &&
       match (SymTy.ofLLBCTy? krate aliasFuel pl.ty).map (fun x : SymTy => x.substRegion RegionVar.normalizeSig) with
       | some (.adt tid rs ts cs trs) =>
         ref.id == tid &&
         match (krate.typeDecls[tid]?).join with
         | some td =>
           match td.kind with
           | .Enum (v0 :: _) =>
             (enumVariantFieldSymTys? krate tid 0 v0.discriminant.value rs ts cs trs).isSome
           | _ => false
         | none => false
       | _ => false
     | _ => false)
  | .UnaryOp unop op =>
    checkOperandAstWf krate fd aliasFuel op &&
    match unop with
    | .Not =>
      Bool.or (llbcTyEq (operandTy op.erase) (.Scalar .Bool))
        (match operandTy op.erase with | .Scalar (.Integer _) => true | _ => false)
    | .Neg .Wrap =>
      match operandTy op.erase with | .Scalar (.Integer _) => true | _ => false
    | .Neg .UB =>
      match unwrapPatternTy (operandTy op.erase) with | .Scalar (.Integer _) => true | _ => false
    | .Neg .Panic => false
    | .Cast (.Scalar dst) =>
      match dst with
      | .Bool | .Float _ => false
      | .Char =>
        Bool.or (llbcTyEq (operandTy op.erase) (.Scalar (.Integer (.Unsigned .U8))))
          (llbcTyEq (operandTy op.erase) (.Scalar .Char))
      | .Integer _ =>
        match operandTy op.erase with
        | .Scalar (.Float _) => false
        | .Scalar _ => true
        | _ => false
    | .Cast (.Unsize _ umeta _) =>
      match (SymTy.ofLLBCTy? krate aliasFuel (regOperandTy op)).map (fun x : SymTy => x.substRegion RegionVar.normalizeSig) with
      | some (.ref _ (.array _ n) _) =>
        (match op with | .Copy _ | .Move _ => true | _ => false) &&
        decide (n < 2 ^ 64) &&
        (match regOperandTy op with
         | .Ref (.Array _ lenConst) _ _ =>
           _root_.Aeneas.Sym.constNatVal? lenConst == some n && (match lenConst.kind with | .Integer _ => true | _ => false)
         | _ => false) &&
        (match umeta with
         | .Length uLen =>
           _root_.Aeneas.Sym.constNatVal? uLen == some n && (match uLen.kind with | .Integer _ => true | _ => false)
         | .UnsizeClause _ | .CoerceUnsizedClause _ | .Unknown => true
         | .VTable _ _ | .VTableUpcast _ => false) &&
        (match (SymTy.ofLLBCTy? krate aliasFuel destTy).map (fun x : SymTy => x.substRegion RegionVar.normalizeSig) with
         | some (.ref _ (.slice _) _) =>
           match destTy with | .Ref (.Slice _) _ _ => true | _ => false
         | _ => false)
      | _ => true
    | .Cast kind =>
      match extractBoxPlaceAndTy? krate aliasFuel op with
      | some (_, _, innerTy) =>
        (match kind with | .Transmute _ => true | .Other "BoxDerefTransmute" => true | _ => false) &&
        match op with
        | .Copy srcPlace => checkBoxDerefSrcTy krate aliasFuel srcPlace.ty innerTy
        | _ => false
      | none => true
    | _ => true
  | .BinaryOp op lhs rhs =>
    checkOperandAstWf krate fd aliasFuel lhs &&
    checkOperandAstWf krate fd aliasFuel rhs &&
    let lt := unwrapPatternTy (operandTy lhs.erase)
    let rt := unwrapPatternTy (operandTy rhs.erase)
    match op with
    | .BitAnd | .BitOr | .BitXor =>
      Bool.or
        (llbcTyEq lt (.Scalar .Bool) && llbcTyEq rt (.Scalar .Bool) &&
          checkScalarTyMatchesSym krate aliasFuel destTy &&
          llbcTyEq (unwrapPatternTy destTy.erase) (.Scalar .Bool))
        (match lt, rt with
         | .Scalar (.Integer it1), .Scalar (.Integer it2) =>
           it1 == it2 && checkScalarTyMatchesSym krate aliasFuel destTy &&
           llbcTyEq (unwrapPatternTy destTy.erase) (.Scalar (.Integer it1))
         | _, _ => false)
    | .Add _ | .Sub _ | .Mul _ | .Div _ | .Rem _ =>
      match lt, rt with
       | .Scalar (.Integer it1), .Scalar (.Integer it2) =>
         it1 == it2 && checkScalarTyMatchesSym krate aliasFuel destTy &&
         llbcTyEq (unwrapPatternTy destTy.erase) (.Scalar (.Integer it1))
       | _, _ => false
    | .Shl _ | .Shr _ =>
      match lt, rt with
      | .Scalar (.Integer it1), .Scalar (.Integer _) =>
        checkScalarTyMatchesSym krate aliasFuel destTy &&
        llbcTyEq (unwrapPatternTy destTy.erase) (.Scalar (.Integer it1))
      | _, _ => false
    | .Eq | .Ne | .Lt | .Le | .Gt | .Ge =>
      match lt, rt with
      | .Scalar s1, .Scalar s2 =>
        s1 == s2 && (match s1 with | .Float _ => false | _ => true) &&
        checkScalarTyMatchesSym krate aliasFuel destTy &&
        llbcTyEq (unwrapPatternTy destTy.erase) (.Scalar .Bool)
      | _, _ => false
    | .Cmp =>
      match lt, rt with
      | .Scalar s1, .Scalar s2 =>
        s1 == s2 && (match s1 with | .Float _ => false | _ => true) &&
        checkScalarTyMatchesSym krate aliasFuel destTy &&
        (match destTy with
         | .Scalar sc_d => llbcTyEq (.Scalar sc_d) (.Scalar (.Integer (.Signed .I8)))
         | _ => true)
      | _, _ => false
    | .AddChecked | .SubChecked | .MulChecked =>
      match lt, rt with
      | .Scalar (.Integer it1), .Scalar (.Integer it2) => it1 == it2
      | _, _ => false
    | .Offset => true
  | .Aggregate kind ops =>
    ops.all (checkOperandAstWf krate fd aliasFuel ·) &&
    match kind with
    | .Adt tref none none =>
      (match destTy with
       | .Adt dref => dref.id == tref.id && dref.builtin == tref.builtin
       | _ => false) &&
      (match tref.builtin with
       | none => true
       | some (.Tuple ar) =>
         match (krate.typeDecls[tref.id]?).join with
         | some td =>
           !isBoxTypeDecl td.erase && !td.isUnsafeCell && !td.isUnsafePinned &&
           !(isNonNullTypeDecl td.erase || isDynMetadataTypeDecl td.erase) &&
           !(td.itemMeta.name == "str" && td.itemMeta.langItem == some "str") &&
           match td.kind with
           | .Struct fs => fs.length == ops.length && ar == ops.length
           | _ => false
         | none => false
       | _ => false) &&
      !isNonNullRef krate.erase tref.erase && !isLoweredBoxTy krate.erase destTy.erase &&
      !isDynMetadataTy krate.erase destTy.erase &&
      !tyIsKnownUnsizedPure krate.erase destTy.erase
    | .Adt tref (some _) none =>
      match destTy with
      | .Adt dref => dref.id == tref.id && dref.builtin == none
      | _ => false
    | .Array _ _ => match destTy with | .Array _ _ => true | _ => false
    | _ => true
  | .Len pl _ sz? =>
    checkPlaceAstWf krate fd aliasFuel pl &&
    match sz? with
    | some c =>
      (match c.kind with | .Bool _ => false | _ => true) &&
      checkConstExprAstWf krate aliasFuel c
    | none => true
  | .Repeat op _ cnt =>
    checkOperandAstWf krate fd aliasFuel op && checkConstExprAstWf krate aliasFuel cnt &&
    match destTy with | .Array _ _ => true | _ => false
  | .ShallowInitBox op _ => checkOperandAstWf krate fd aliasFuel op
  | .NullaryOp _ _ | .Unsupported _ => true

mutual
  def checkStmtRvalsWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
      MiniRust.LLBC.Reg.Statement → Bool
    | .Assign dest rv =>
      match rv with
      | .Aggregate (.Adt _ none none) (ptrOp :: extraOps) =>
        if isLoweredBoxTy krate.erase dest.ty.erase then
          checkPlaceAstWf krate fd aliasFuel dest &&
          (ptrOp :: extraOps).all (checkOperandAstWf krate fd aliasFuel ·)
        else checkRvalAstWf krate fd aliasFuel rv dest.ty
      | _ => checkRvalAstWf krate fd aliasFuel rv dest.ty
    | .Drop _ _ _ ⟨stmts⟩ | .Assert _ ⟨stmts⟩ | .Call _ _ ⟨stmts⟩ | .Panic _ ⟨stmts⟩ | .Loop ⟨stmts⟩ =>
      checkStmtsRvalsWf krate fd aliasFuel stmts
    | .Switch _ brs => checkBlockListRvalsWf krate fd aliasFuel brs
    | _ => true
  termination_by s => sizeOf s

  def checkStmtsRvalsWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
      List MiniRust.LLBC.Reg.Statement → Bool
    | [] => true
    | s :: ss => checkStmtRvalsWf krate fd aliasFuel s && checkStmtsRvalsWf krate fd aliasFuel ss
  termination_by ss => sizeOf ss

  def checkBlockListRvalsWf (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl) (aliasFuel : Nat) :
      List MiniRust.LLBC.Reg.Block → Bool
    | [] => true
    | ⟨stmts⟩ :: bs => checkStmtsRvalsWf krate fd aliasFuel stmts && checkBlockListRvalsWf krate fd aliasFuel bs
  termination_by bs => sizeOf bs
end

def checkFunRvalsWf (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat) (fd : MiniRust.LLBC.Reg.FunDecl) : Bool :=
  match fd.body with
  | some sb => checkStmtsRvalsWf krate fd aliasFuel sb.body.statements
  | none => true

end AstWfCheckers

end Aeneas.IrisWP
