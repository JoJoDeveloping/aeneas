/-
  Phase-2 Hardened Rvalue Evaluation Soundness
  (`Aeneas.IrisWP.EvalRvalSound`, Milestone `M58` Part 3).

  Target module path: `Proofs.Aeneas.IrisWP.EvalRvalSound`
  Imports: `Proofs.Aeneas.IrisWP.EvalRvalSoundRef`, `Proofs.Aeneas.IrisWP.EvalRvalSoundRepeat`

  Completes all remaining constructors of the 23-constructor `[s₀, s₁)`-ranged `EvalRvalRange`
  and top-level `EvalRval` relation over the canonical Phase-2 `CharonSimInv` →
  `CharonSimInvPending` (`pushPendingAnons Ω₁ [v_new]`) state interpretation, resolving
  `[P1-ERS-1..6]`, `[P2-ERS-1]`, `[P3-ERS-1]`, `[P1-5]`, and `[P1-XMOD-1]` with zero
  opaque `LValWP` bypasses and complete kernel-checked proofs:

  - **Section 1**: `evalRval_binaryScalar_sound` over `[s₀, s_l)` / `[s_l, s_r)` / `σ_out ∈ [s_r, s₁)`
      (wrapping/UB arithmetic, `div`/`rem` UB, shifts, bitwise ops, and relational ops across
      `Bool`/`Int`/`Char`, including `.Pattern` `checkPatOp` `.Transmute` wrappers, integer
      `.Cmp`, and `core::cmp::Ordering` `.Transmute` `.Cmp`).
  - **Section 2**: Direct `LValWP`-stepped `evalRval_discriminantConcrete_sound`,
      `evalRval_discriminantSym_sound` (with pre-focus `wpWith` + `hNoUb` case-splits),
      `evalRval_lenArray_sound`, lockstep `evalRval_lenSlice_sound`, `evalRval_repeatArray_sound`
      (`n = 1` vs copyable non-moving `RefreshCopyValListRange`), and the unified 23-constructor
      `evalRvalRange_sound` / existential `evalRval_sound` (with `EvalRvalSoundRef` providing
      lockstep references, `boxDerefTransmute`, unsizing, and `&raw`).
  - **Section 3**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.EvalRvalSoundRef
import Proofs.Aeneas.IrisWP.EvalRvalSoundRepeat
import Proofs.LLBC.AstWP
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

/-! ## Section 1: Binary Scalar `[s₀, s₁)` `EvalRvalRange` Soundness -/

section BinaryScalarRvalSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

private theorem ers_relBinOp_of_binOp {isBool : Bool} {op : MiniRust.LLBC.BinOp} {mrel : RelOp}
    (h : checkBinOpKind isBool op (.Rel mrel) = true) :
    match op, mrel with
    | .Eq, .Eq | .Ne, .Ne | .Lt, .Lt | .Le, .Le | .Gt, .Gt | .Ge, .Ge | .Cmp, .Cmp => True
    | _, _ => False := by
  cases isBool <;> cases op <;> cases mrel <;> simp [checkBinOpKind] at h <;> trivial

private theorem ers_natBitLen_bound (n : Nat) : n < 2 ^ (if n == 0 then 0 else n.log2 + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [beq_false_of_ne hn]; exact Nat.lt_log2_self

private theorem ers_specInt_bitOp_toNat_u (k a b : Nat) (_ha : a < 2 ^ k) (_hb : b < 2 ^ k) :
    let w := max (if a == 0 then 0 else a.log2 + 1) (if b == 0 then 0 else b.log2 + 1) + 2
    Int.emod (Int.ofNat a) (Int.ofNat (2 ^ w)) = Int.ofNat a ∧
    Int.emod (Int.ofNat b) (Int.ofNat (2 ^ w)) = Int.ofNat b := by
  intro w
  have ha_w : a < 2 ^ w :=
    Nat.lt_of_lt_of_le (ers_natBitLen_bound a) (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  have hb_w : b < 2 ^ w :=
    Nat.lt_of_lt_of_le (ers_natBitLen_bound b) (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  exact ⟨Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr ha_w),
         Int.emod_eq_of_lt (Int.natCast_nonneg b) (Int.ofNat_lt.mpr hb_w)⟩

private theorem ers_u_toNat_band_lt {w a b : Nat} (_ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    Nat.land a b < 2 ^ w :=
  Nat.and_lt_two_pow a hb

private theorem ers_u_toNat_bor_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    Nat.lor a b < 2 ^ w :=
  Nat.or_lt_two_pow ha hb

private theorem ers_u_toNat_bxor_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    Nat.xor a b < 2 ^ w :=
  Nat.xor_lt_two_pow ha hb

/-- `SpecInt.bitAnd`/`bitOr`/`bitXor` agrees modulo `IntType.bringInBounds` with `UScalar`/`IScalar`
    bitwise operations. -/
theorem ers_specInt_bitBinOp_agrees (_h8 : (Target.ptrSize T).bytesNat = 8)
    (op : MiniRust.LLBC.BinOp) (iop : IntBinOp)
    (hop : (op = .BitAnd ∧ iop = .BitAnd) ∨ (op = .BitOr ∧ iop = .BitOr) ∨ (op = .BitXor ∧ iop = .BitXor))
    (it : MiniRust.LLBC.IntegerTy) (l r : _root_.Aeneas.Std.IntScalar 64 it) :
    ∃ z : _root_.Aeneas.Std.IntScalar 64 it, ∃ mv : Int,
      _root_.Aeneas.Std.evalIntBinOp op l.toScalarVal r.toScalarVal = .ok z.toScalarVal ∧
      (GlobalEnv.evalIntBinOp iop l.val r.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run =
        .ret (.ok mv) ∧
      z.val = (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).bringInBounds mv := by
  have hp8 : 0 < 8 := by decide
  cases it with
  | Unsigned uty =>
    have hsz := _root_.Aeneas.Std.UIntTy.toMiniTy_size_pos hp8 uty
    have ha_lt := l.toNat_lt; have hb_lt := r.toNat_lt
    obtain ⟨hma, hmb⟩ := ers_specInt_bitOp_toNat_u (_root_.Aeneas.Std.UIntTy.numBits 64 uty)
      l.toNat r.toNat ha_lt hb_lt
    have hna : ¬ l.val < 0 := Int.not_lt.mpr l.val_nonneg
    have hnb : ¬ r.val < 0 := Int.not_lt.mpr r.val_nonneg
    have hna' : decide (l.val < 0) = false := decide_eq_false hna
    have hnb' : decide (r.val < 0) = false := decide_eq_false hnb
    have hpow_w_lt : ∀ (w' : Nat),
        (if l.val < 0 && r.val < 0 then Int.ofNat (Nat.land (Int.emod l.val (Int.ofNat (2 ^ w'))).toNat (Int.emod r.val (Int.ofNat (2 ^ w'))).toNat) - Int.ofNat (2 ^ w')
         else Int.ofNat (Nat.land (Int.emod l.val (Int.ofNat (2 ^ w'))).toNat (Int.emod r.val (Int.ofNat (2 ^ w'))).toNat)) =
        _ := fun _ => rfl
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨l &&& r, SpecInt.bitAnd l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l &&& r).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).bringInBounds (SpecInt.bitAnd l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
        _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.bitAnd_val]
      let w0 := max (if l.toNat == 0 then 0 else l.toNat.log2 + 1) (if r.toNat == 0 then 0 else r.toNat.log2 + 1) + 2
      have hspec : SpecInt.bitAnd l.val r.val =
          Int.ofNat (Nat.land (Int.emod (Int.ofNat l.toNat) (Int.ofNat (2 ^ w0))).toNat
            (Int.emod (Int.ofNat r.toNat) (Int.ofNat (2 ^ w0))).toNat) := by
        have hba : SpecInt.bitAnd l.val r.val =
            (let w := w0; let m := Int.ofNat (2 ^ w);
             let lo := Nat.land (Int.emod l.val m).toNat (Int.emod r.val m).toNat;
             if l.val < 0 && r.val < 0 then Int.ofNat lo - m else Int.ofNat lo) := rfl
        rw [hba]
        change (if (decide (l.val < 0) && decide (r.val < 0)) = true then _ else _) = _
        rw [hna', hnb']; rfl
      rw [hspec, hma, hmb]; dsimp only [Int.toNat]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (ers_u_toNat_band_lt ha_lt hb_lt))).symm
    · refine ⟨l ||| r, SpecInt.bitOr l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l ||| r).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).bringInBounds (SpecInt.bitOr l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
        _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.bitOr_val]
      let w0 := max (if l.toNat == 0 then 0 else l.toNat.log2 + 1) (if r.toNat == 0 then 0 else r.toNat.log2 + 1) + 2
      have hspec : SpecInt.bitOr l.val r.val =
          Int.ofNat (Nat.lor (Int.emod (Int.ofNat l.toNat) (Int.ofNat (2 ^ w0))).toNat
            (Int.emod (Int.ofNat r.toNat) (Int.ofNat (2 ^ w0))).toNat) := by
        have hbo : SpecInt.bitOr l.val r.val =
            (let w := w0; let m := Int.ofNat (2 ^ w);
             let lo := Nat.lor (Int.emod l.val m).toNat (Int.emod r.val m).toNat;
             if (l.val < 0) || (r.val < 0) then Int.ofNat lo - m else Int.ofNat lo) := rfl
        rw [hbo]
        change (if (decide (l.val < 0) || decide (r.val < 0)) = true then _ else _) = _
        rw [hna', hnb']; rfl
      rw [hspec, hma, hmb]; dsimp only [Int.toNat]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (ers_u_toNat_bor_lt ha_lt hb_lt))).symm
    · refine ⟨l ^^^ r, SpecInt.bitXor l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l ^^^ r).val = (_root_.Aeneas.Std.UIntTy.toMiniTy 8 uty).bringInBounds (SpecInt.bitXor l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
        _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight, _root_.Aeneas.Std.UScalar.bitXor_val]
      let w0 := max (if l.toNat == 0 then 0 else l.toNat.log2 + 1) (if r.toNat == 0 then 0 else r.toNat.log2 + 1) + 2
      have hspec : SpecInt.bitXor l.val r.val =
          Int.ofNat (Nat.xor (Int.emod (Int.ofNat l.toNat) (Int.ofNat (2 ^ w0))).toNat
            (Int.emod (Int.ofNat r.toNat) (Int.ofNat (2 ^ w0))).toNat) := by
        have hbx : SpecInt.bitXor l.val r.val =
            (let w := w0; let m := Int.ofNat (2 ^ w);
             let lo := Nat.xor (Int.emod l.val m).toNat (Int.emod r.val m).toNat;
             if (l.val < 0) != (r.val < 0) then Int.ofNat lo - m else Int.ofNat lo) := rfl
        rw [hbx]
        change (if (decide (l.val < 0) != decide (r.val < 0)) = true then _ else _) = _
        rw [hna', hnb']; rfl
      rw [hspec, hma, hmb]; dsimp only [Int.toNat]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (Int.ofNat_lt.mpr (ers_u_toNat_bxor_lt ha_lt hb_lt))).symm
  | Signed ity =>
    have hsz := _root_.Aeneas.Std.IntTy.toMiniTy_size_pos hp8 ity
    have hmul : (MiniRust.LLBC.IntegerTy.Signed ity).byteSize 8 * 8 =
        _root_.Aeneas.Std.IntTy.numBits 64 ity := by cases ity <;> rfl
    let k := _root_.Aeneas.Std.IntTy.numBits 64 ity
    have hk_pos : 0 < k := _root_.Aeneas.Std.IntTy.numBits_64_pos ity
    let w := max (if l.val.natAbs == 0 then 0 else l.val.natAbs.log2 + 1)
                 (if r.val.natAbs == 0 then 0 else r.val.natAbs.log2 + 1) + 2
    have hw_pos : 0 < w := by dsimp [w]; omega
    have hpow_w : (2 : Int) ^ w = Int.ofNat (2 ^ w) := (_root_.Aeneas.Std.int_ofNat_two_pow w).symm
    have hpow_k : (2 : Int) ^ k = Int.ofNat (2 ^ k) := (_root_.Aeneas.Std.int_ofNat_two_pow k).symm
    have hbv_int : ∀ (m : Nat) (_hm : 0 < m) (x : Int),
        -((2 : Int) ^ (m - 1)) ≤ x → x < (2 : Int) ^ (m - 1) → (BitVec.ofInt m x).toInt = x := by
      intro m hm x hlo hhi
      have hpow : (2 : Int) ^ m = 2 * (2 : Int) ^ (m - 1) := by
        conv => lhs; rw [show m = (m - 1) + 1 by omega]
        rw [Int.pow_succ, Int.mul_comm]
      have hhalf : ((2 : Int) ^ m + 1) / 2 = (2 : Int) ^ (m - 1) := by rw [hpow]; omega
      rw [BitVec.toInt_ofInt, Int.bmod_def, ← Int.ofNat_eq_natCast, _root_.Aeneas.Std.int_ofNat_two_pow, hhalf]
      by_cases hn : 0 ≤ x
      · rw [Int.emod_eq_of_lt hn (by omega)]; split <;> omega
      · have hmod : x % (2 : Int) ^ m = x + (2 : Int) ^ m := by
          rw [← Int.add_emod_right x _, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]; split <;> omega
    have hbound_w : ∀ x : Int, x.natAbs < 2 ^ (w - 2) →
        -((2 : Int) ^ (w - 1)) ≤ x ∧ x < (2 : Int) ^ (w - 1) := fun x hx => by
      have hxi : Int.ofNat x.natAbs < (2 : Int) ^ (w - 1) := by
        rw [← _root_.Aeneas.Std.int_ofNat_two_pow]
        exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rcases Int.natAbs_eq x with hx_eq | hx_eq <;> omega
    have hl_bw := hbound_w l.val (Nat.lt_of_lt_of_le (ers_natBitLen_bound l.val.natAbs)
      (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)))
    have hr_bw := hbound_w r.val (Nat.lt_of_lt_of_le (ers_natBitLen_bound r.val.natAbs)
      (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega)))
    have htoNat_eq : ∀ x : Int, -((2 : Int) ^ (w - 1)) ≤ x → x < (2 : Int) ^ (w - 1) →
        (BitVec.ofInt w x).toNat = (Int.emod x (Int.ofNat (2 ^ w))).toNat := fun x hlo hhi => by
      have hm_nn : 0 ≤ Int.emod x (Int.ofNat (2 ^ w)) :=
        Int.emod_nonneg x (by rw [← hpow_w]; exact Int.ne_of_gt (_root_.Aeneas.Std.two_pow_pos_int w))
      have hm_lt : (Int.emod x (Int.ofNat (2 ^ w))).toNat < 2 ^ w := by
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg hm_nn, ← hpow_w]
        exact Int.emod_lt_of_pos x (_root_.Aeneas.Std.two_pow_pos_int w)
      have huv : BitVec.ofNat w (Int.emod x (Int.ofNat (2 ^ w))).toNat = BitVec.ofInt w x := by
        apply BitVec.eq_of_toInt_eq
        rw [hbv_int w hw_pos x hlo hhi, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hm_lt, Int.toNat_of_nonneg hm_nn]
        have h1 : (BitVec.ofInt w (Int.emod x (Int.ofNat (2 ^ w)))).toInt = (BitVec.ofInt w x).toInt := by
          rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_def, Int.bmod_def]
          simp only [← Int.ofNat_eq_natCast, ← hpow_w]
          rw [Int.emod_emod]
        rw [← BitVec.toInt_ofInt, h1, hbv_int w hw_pos x hlo hhi]
      rw [← huv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
    let bvL := BitVec.ofInt w l.val; let bvR := BitVec.ofInt w r.val
    have hl_msb : bvL.msb = decide (l.val < 0) := by
      rw [BitVec.msb_eq_toInt, hbv_int w hw_pos l.val hl_bw.1 hl_bw.2]
    have hr_msb : bvR.msb = decide (r.val < 0) := by
      rw [BitVec.msb_eq_toInt, hbv_int w hw_pos r.val hr_bw.1 hr_bw.2]
    have h_k : ∀ s : _root_.Aeneas.Std.IScalar 64 ity,
        -((2 : Int) ^ (w - 1)) ≤ s.val → s.val < (2 : Int) ^ (w - 1) →
        s.bv = (if k ≤ w then (BitVec.ofInt w s.val).setWidth k else (BitVec.ofInt w s.val).signExtend k) :=
      fun s hs1 hs2 => by
        have hk_e : s.bv = BitVec.ofInt k s.val := BitVec.eq_of_toInt_eq
          (by change s.bv.toInt = _; rw [hbv_int k hk_pos s.val s.hBounds.1 s.hBounds.2]; rfl)
        rw [hk_e]; apply BitVec.eq_of_toInt_eq; rw [hbv_int k hk_pos s.val s.hBounds.1 s.hBounds.2]
        by_cases hkw : k ≤ w
        · simp only [hkw, ↓reduceIte, BitVec.toInt_setWidth]
          have hmod_k : (↑(BitVec.ofInt w s.val).toNat) % (2 : Int) ^ k = s.val % (2 : Int) ^ k := by
            rw [htoNat_eq s.val hs1 hs2, Int.toNat_of_nonneg
              (Int.emod_nonneg _ (by rw [← hpow_w]; exact Int.ne_of_gt (_root_.Aeneas.Std.two_pow_pos_int w)))]
            have hdvd : (2 : Int) ^ k ∣ Int.ofNat (2 ^ w) := by
              rw [hpow_k]; exact Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hkw)
            exact Int.emod_emod_of_dvd s.val hdvd
          rw [Int.bmod_def, hmod_k, ← Int.bmod_def, ← BitVec.toInt_ofInt,
            hbv_int k hk_pos s.val s.hBounds.1 s.hBounds.2]
        · simp only [hkw, ↓reduceIte, BitVec.toInt_signExtend_of_le (Nat.le_of_not_ge hkw)]
          exact (hbv_int w hw_pos s.val hs1 hs2).symm
    have hL_k := h_k l hl_bw.1 hl_bw.2; have hR_k := h_k r hr_bw.1 hr_bw.2
    have hres_eq : ∀ (bvZ : BitVec w) (cond : Bool) (_hmsb : bvZ.msb = cond) (bvOp : BitVec k),
        bvOp = (if k ≤ w then bvZ.setWidth k else bvZ.signExtend k) →
        bvOp.toInt = (BitVec.ofInt k
          (if cond then Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w) else Int.ofNat bvZ.toNat)).toInt :=
      fun bvZ cond hmsb bvOp hbvOp => by
        have hbvZ_int : bvZ.toInt =
            if cond then Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w) else Int.ofNat bvZ.toNat := by
          have hm' : bvZ.msb = decide (bvZ.toInt < 0) := BitVec.msb_eq_toInt
          rw [hmsb] at hm'; rw [BitVec.toInt_eq_toNat_cond] at hm' ⊢
          have _hlt_w : Int.ofNat bvZ.toNat < Int.ofNat (2 ^ w) := Int.ofNat_lt.mpr bvZ.isLt
          cases cond <;> split at hm' <;> simp_all <;> omega
        rw [hbvOp]; by_cases hkw : k ≤ w
        · simp only [hkw, ↓reduceIte, BitVec.toInt_setWidth, BitVec.toInt_ofInt]
          have hmod_eq : (if cond then Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w)
              else Int.ofNat bvZ.toNat) % (2 : Int) ^ k = (Int.ofNat bvZ.toNat) % (2 : Int) ^ k := by
            cases cond
            · rfl
            · have h0 : Int.ofNat (2 ^ w) % (2 : Int) ^ k = 0 := by
                rw [hpow_k]; exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hkw))
              change (Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w)) % (2 : Int) ^ k = _
              rw [Int.sub_emod, h0, Int.sub_zero, Int.emod_emod]
          rw [Int.bmod_def, Int.bmod_def]
          simp only [← Int.ofNat_eq_natCast, ← hpow_k]
          rw [hmod_eq]
        · simp only [hkw, ↓reduceIte, BitVec.toInt_signExtend_of_le (Nat.le_of_not_ge hkw), hbvZ_int]
          have hpow_le : (2 : Int) ^ w ≤ (2 : Int) ^ (k - 1) := by
            rw [hpow_w, ← _root_.Aeneas.Std.int_ofNat_two_pow]
            exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ k - 1))
          have hlo_int : Int.ofNat bvZ.toNat < (2 : Int) ^ w := by
            rw [hpow_w]; exact Int.ofNat_lt.mpr bvZ.isLt
          have hnn_int : 0 ≤ Int.ofNat bvZ.toNat := Int.natCast_nonneg _
          have hlo_k : -((2 : Int) ^ (k - 1)) ≤
              (if cond then Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w) else Int.ofNat bvZ.toNat) := by
            rw [← hpow_w]; cases cond <;> omega
          have hhi_k : (if cond then Int.ofNat bvZ.toNat - Int.ofNat (2 ^ w) else Int.ofNat bvZ.toNat) <
              (2 : Int) ^ (k - 1) := by
            rw [← hpow_w]; cases cond <;> omega
          exact (hbv_int k hk_pos _ hlo_k hhi_k).symm
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨l &&& r, SpecInt.bitAnd l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l &&& r).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).bringInBounds (SpecInt.bitAnd l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul]
      have hcond : (decide (l.val < 0) && decide (r.val < 0)) = (l.val < 0 && r.val < 0) := by
        cases h1 : decide (l.val < 0) <;> cases h2 : decide (r.val < 0) <;> simp_all
      have hnat : (bvL &&& bvR).toNat =
          Nat.land (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat := by
        rw [BitVec.toNat_and, htoNat_eq l.val hl_bw.1 hl_bw.2, htoNat_eq r.val hr_bw.1 hr_bw.2]; rfl
      have hfin := hres_eq (bvL &&& bvR) ((l.val < 0) && (r.val < 0))
        (by rw [BitVec.msb_and, hl_msb, hr_msb, hcond]) (l.bv &&& r.bv) (by
          rw [hL_k, hR_k]; by_cases hkw : k ≤ w <;> simp only [hkw, ↓reduceIte]
          exact BitVec.setWidth_and.symm; exact BitVec.signExtend_and.symm)
      have hba : SpecInt.bitAnd l.val r.val =
          (if l.val < 0 && r.val < 0 then
             Int.ofNat (Nat.land (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat) -
               Int.ofNat (2 ^ w)
           else
             Int.ofNat (Nat.land (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat)) := rfl
      rw [hba, ← hnat]
      exact hfin
    · refine ⟨l ||| r, SpecInt.bitOr l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l ||| r).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).bringInBounds (SpecInt.bitOr l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul]
      have hcond : (decide (l.val < 0) || decide (r.val < 0)) = ((l.val < 0) || (r.val < 0)) := by
        cases h1 : decide (l.val < 0) <;> cases h2 : decide (r.val < 0) <;> simp_all
      have hnat : (bvL ||| bvR).toNat =
          Nat.lor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat := by
        rw [BitVec.toNat_or, htoNat_eq l.val hl_bw.1 hl_bw.2, htoNat_eq r.val hr_bw.1 hr_bw.2]; rfl
      have hfin := hres_eq (bvL ||| bvR) ((l.val < 0) || (r.val < 0))
        (by rw [BitVec.msb_or, hl_msb, hr_msb, hcond]) (l.bv ||| r.bv) (by
          rw [hL_k, hR_k]; by_cases hkw : k ≤ w <;> simp only [hkw, ↓reduceIte]
          exact BitVec.setWidth_or.symm; exact BitVec.signExtend_or.symm)
      have hbo : SpecInt.bitOr l.val r.val =
          (if (l.val < 0) || (r.val < 0) then
             Int.ofNat (Nat.lor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat) -
               Int.ofNat (2 ^ w)
           else
             Int.ofNat (Nat.lor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat)) := rfl
      rw [hbo, ← hnat]
      exact hfin
    · refine ⟨l ^^^ r, SpecInt.bitXor l.val r.val,
        by simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal], rfl, ?_⟩
      change (l ^^^ r).val = (_root_.Aeneas.Std.IntTy.toMiniTy 8 ity).bringInBounds (SpecInt.bitXor l.val r.val)
      unfold IntType.bringInBounds
      rw [_root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz, hmul]
      have hnat : (bvL ^^^ bvR).toNat =
          Nat.xor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat := by
        rw [BitVec.toNat_xor, htoNat_eq l.val hl_bw.1 hl_bw.2, htoNat_eq r.val hr_bw.1 hr_bw.2]; rfl
      have hfin := hres_eq (bvL ^^^ bvR) (decide (l.val < 0) != decide (r.val < 0))
        (by rw [BitVec.msb_xor, hl_msb, hr_msb]) (l.bv ^^^ r.bv) (by
          rw [hL_k, hR_k]; by_cases hkw : k ≤ w <;> simp only [hkw, ↓reduceIte]
          exact BitVec.setWidth_xor.symm; exact BitVec.signExtend_xor.symm)
      have hbx : SpecInt.bitXor l.val r.val =
          (if (l.val < 0) != (r.val < 0) then
             Int.ofNat (Nat.xor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat) -
               Int.ofNat (2 ^ w)
           else
             Int.ofNat (Nat.xor (Int.emod l.val (Int.ofNat (2 ^ w))).toNat (Int.emod r.val (Int.ofNat (2 ^ w))).toNat)) := rfl
      rw [hbx, ← hnat]
      exact hfin

private theorem ers_shlM_run {x sh : Int} (hlo : 0 ≤ sh) (hhi : sh < 2 ^ 128) :
    (liftM (SpecInt.shlM x sh) : ResultPanicM Int).run = .ret (.ok (x * (2 : Int) ^ sh.toNat)) := by
  have hs : SpecInt.shlM x sh = Specr.ITree.ret (x * (2 : Int) ^ sh.toNat) := by
    unfold SpecInt.shlM Specr.assertM
    simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte]; rfl
  dsimp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, ExceptT.run, ExceptT.mk]
  rw [hs]; rfl

private theorem ers_shrM_run {x sh : Int} (hlo : 0 ≤ sh) (hhi : sh < 2 ^ 128) :
    (liftM (SpecInt.shrM x sh) : ResultPanicM Int).run =
      .ret (.ok (Int.fdiv x ((2 : Int) ^ sh.toNat))) := by
  have hs : SpecInt.shrM x sh = Specr.ITree.ret (Int.fdiv x ((2 : Int) ^ sh.toNat)) := by
    unfold SpecInt.shrM Specr.assertM
    simp only [decide_eq_true hlo, decide_eq_true hhi, Bool.and_self, ↓reduceIte]; rfl
  dsimp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map, ExceptT.run, ExceptT.mk]
  rw [hs]; rfl

theorem ers_evalIntBinOp_shl_agrees_res (_h8 : (Target.ptrSize T).bytesNat = 8)
    (mode : OverflowMode) (hm : mode = .Wrap ∨ mode = .UB)
    (it_l : MiniRust.LLBC.IntegerTy) (l : _root_.Aeneas.Std.IntScalar 64 it_l)
    (sh : Int) (sv_r : _root_.Aeneas.Std.ScalarVal 64) (hshr : sv_r.intVal? = some sh) :
    let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l
    let mop := match mode with | .Wrap => IntBinOp.Shl | _ => IntBinOp.ShlUnchecked
    match _root_.Aeneas.Std.evalIntBinOp (.Shl mode) l.toScalarVal sv_r,
          (GlobalEnv.evalIntBinOp mop l.val sh mty).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it_l) ∧ z.intVal? = some (mty.bringInBounds mv)
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  intro mty mop
  have hp8 : 0 < 8 := by decide
  have hw_lt128 : _root_.Aeneas.Std.IntegerTy.numBits 64 it_l < 2 ^ 128 := by
    cases it_l with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide
  have hw_pos := _root_.Aeneas.Std.IntegerTy.numBits_pos (by decide : 0 < 64) it_l
  have hpow128 : Int.ofNat (_root_.Aeneas.Std.IntegerTy.numBits 64 it_l) < (2 ^ 128 : Int) := by
    rw [show (2 ^ 128 : Int) = Int.ofNat (2 ^ 128) by decide]
    exact Int.ofNat_lt.mpr hw_lt128
  cases it_l with
  | Unsigned uty =>
    have hsz := _root_.Aeneas.Std.UIntTy.toMiniTy_size_pos hp8 uty
    have hbits : mty.size.bits = Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty) :=
      _root_.Aeneas.Std.UIntTy.toMiniTy_bits 8 uty
    rcases hm with rfl | rfl
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
        _root_.Aeneas.Std.UScalar.shlMode, _root_.Aeneas.Std.UScalar.shlWrapInt]
      rw [hshr]
      simp only [beq_false_of_ne (Nat.ne_of_gt hw_pos), Bool.false_eq_true, ↓reduceIte, Except.map]
      let off := SpecInt.remEuclid sh mty.size.bits
      have hoff_nn : 0 ≤ off := Int.emod_nonneg sh (by rw [hbits]; exact Int.ne_of_gt (Int.natCast_pos.mpr hw_pos))
      have hoff_lt : off < (2 ^ 128 : Int) := by
        have hlt_b : off < Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty) := by
          dsimp only [off, SpecInt.remEuclid]; rw [hbits]; exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos)
        exact Int.lt_trans hlt_b hpow128
      unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; rw [ers_shlM_run hoff_nn hoff_lt]
      refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
      unfold IntType.bringInBounds
      rw [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl,
        _root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
        _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight]
      dsimp only [_root_.Aeneas.Std.UScalar.val]
      rw [show ∀ (b : BitVec _) (n : Nat), b.shiftLeft n = b <<< n from fun _ _ => rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      push_cast; rfl
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal]
      rw [hshr]
      by_cases hok : 0 ≤ sh ∧ sh < Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty)
      · have hok_lt : sh < ↑(_root_.Aeneas.Std.UIntTy.numBits 64 uty) := by
          simpa [Int.ofNat_eq_natCast] using hok.2
        have hok_val : _root_.Aeneas.Std.UScalar.shlUncheckedInt l sh = .ok ⟨l.bv.shiftLeft sh.toNat⟩ := by
          unfold _root_.Aeneas.Std.UScalar.shlUncheckedInt _root_.Aeneas.Std.UScalar.shlInt
            _root_.Aeneas.Std.ScalarResult.toUb
          have h_and : (decide (0 ≤ sh) && decide (sh < Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty))) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hok.1, decide_eq_true hok.2⟩
          simp only [Int.ofNat_eq_natCast] at h_and ⊢
          simp only [h_and, ↓reduceIte]
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = false := by
          rw [hbits, Bool.or_eq_false_iff]
          exact ⟨decide_eq_false (Int.not_lt.mpr hok.1), decide_eq_false (Int.not_le.mpr hok.2)⟩
        have hrun : (GlobalEnv.evalIntBinOp .ShlUnchecked l.val sh mty).run =
            .ret (.ok (l.val * (2 : Int) ^ sh.toNat)) := by
          unfold GlobalEnv.evalIntBinOp; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ers_shlM_run hok.1 (Int.lt_trans hok.2 hpow128)
        dsimp only [mop]
        simp only [_root_.Aeneas.Std.UScalar.shlMode, hok_val, Except.map, hrun]
        refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
        unfold IntType.bringInBounds
        rw [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl,
          _root_.Aeneas.Std.specInt_bringInBounds_unsigned_eq _ hsz,
          _root_.Aeneas.Std.UIntTy.toMiniTy_size_raw_mul_eight]
        dsimp only [_root_.Aeneas.Std.UScalar.val]
        rw [show ∀ (b : BitVec _) (n : Nat), b.shiftLeft n = b <<< n from fun _ _ => rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        push_cast; rfl
      · have herr : _root_.Aeneas.Std.UScalar.shlUncheckedInt l sh = .error .undef := by
          rw [_root_.Aeneas.Std.UScalar.shlUncheckedInt_err_iff]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = true := by
          rw [hbits, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hrun : ∃ msg, (GlobalEnv.evalIntBinOp mop l.val sh mty).run = .ret (.error (.Ub msg)) := by
          unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; simp only [hcond, ↓reduceIte]; exact ⟨_, rfl⟩
        obtain ⟨msg, hrun⟩ := hrun
        dsimp only [_root_.Aeneas.Std.UScalar.shlMode]; rw [herr, hrun]; trivial
  | Signed ity =>
    have hsz := _root_.Aeneas.Std.IntTy.toMiniTy_size_pos hp8 ity
    have hbits : mty.size.bits = Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity) :=
      _root_.Aeneas.Std.IntTy.toMiniTy_bits 8 ity
    rcases hm with rfl | rfl
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
        _root_.Aeneas.Std.IScalar.shlMode, _root_.Aeneas.Std.IScalar.shlWrapInt]
      rw [hshr]
      simp only [beq_false_of_ne (Nat.ne_of_gt hw_pos), Bool.false_eq_true, ↓reduceIte, Except.map]
      let off := SpecInt.remEuclid sh mty.size.bits
      have hoff_nn : 0 ≤ off := Int.emod_nonneg sh (by rw [hbits]; exact Int.ne_of_gt (Int.natCast_pos.mpr hw_pos))
      have hoff_lt : off < (2 ^ 128 : Int) := by
        have hlt_b : off < Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity) := by
          dsimp only [off, SpecInt.remEuclid]; rw [hbits]; exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos)
        exact Int.lt_trans hlt_b hpow128
      unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; rw [ers_shlM_run hoff_nn hoff_lt]
      refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
      unfold IntType.bringInBounds
      rw [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl,
        _root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz,
        _root_.Aeneas.Std.IntTy.toMiniTy_size_raw_mul_eight,
        show (Int.emod sh (Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity))).toNat = off.toNat
          by dsimp only [off, SpecInt.remEuclid]; rw [hbits]]
      have hoff_lt_n : off.toNat < _root_.Aeneas.Std.IntTy.numBits 64 ity := Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg hoff_nn]
        dsimp only [off, SpecInt.remEuclid]; rw [hbits]
        exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos))
      have hoff_mod : off.toNat % _root_.Aeneas.Std.IntTy.numBits 64 ity = off.toNat :=
        Nat.mod_eq_of_lt hoff_lt_n
      have hshl := _root_.Aeneas.Std.IScalar.shlWrap_val l off.toNat
      simp only [_root_.Aeneas.Std.IScalar.shlWrap, hoff_mod] at hshl
      rw [show (⟨l.bv.shiftLeft off.toNat⟩ : _root_.Aeneas.Std.IScalar 64 ity).val =
        (l.val * (2 : Int) ^ off.toNat).bmod (2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity) from hshl,
        BitVec.toInt_ofInt]
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal]
      rw [hshr]
      by_cases hok : 0 ≤ sh ∧ sh < Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity)
      · have hok_lt : sh < ↑(_root_.Aeneas.Std.IntTy.numBits 64 ity) := by
          simpa [Int.ofNat_eq_natCast] using hok.2
        have hok_val : _root_.Aeneas.Std.IScalar.shlUncheckedInt l sh = .ok ⟨l.bv.shiftLeft sh.toNat⟩ := by
          unfold _root_.Aeneas.Std.IScalar.shlUncheckedInt _root_.Aeneas.Std.IScalar.shlInt
            _root_.Aeneas.Std.ScalarResult.toUb
          have h_and : (decide (0 ≤ sh) && decide (sh < ↑(_root_.Aeneas.Std.IntTy.numBits 64 ity))) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hok.1, decide_eq_true hok_lt⟩
          simp only [Int.ofNat_eq_natCast] at h_and ⊢
          simp only [h_and, ↓reduceIte]
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = false := by
          rw [hbits, Bool.or_eq_false_iff]
          exact ⟨decide_eq_false (Int.not_lt.mpr hok.1), decide_eq_false (Int.not_le.mpr hok.2)⟩
        have hrun : (GlobalEnv.evalIntBinOp .ShlUnchecked l.val sh mty).run =
            .ret (.ok (l.val * (2 : Int) ^ sh.toNat)) := by
          unfold GlobalEnv.evalIntBinOp; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ers_shlM_run hok.1 (Int.lt_trans hok.2 hpow128)
        dsimp only [mop]
        simp only [_root_.Aeneas.Std.IScalar.shlMode, hok_val, Except.map, hrun]
        refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
        unfold IntType.bringInBounds
        rw [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl,
          _root_.Aeneas.Std.specInt_bringInBounds_signed_eq _ hsz,
          _root_.Aeneas.Std.IntTy.toMiniTy_size_raw_mul_eight]
        have hsh_mod : sh.toNat % _root_.Aeneas.Std.IntTy.numBits 64 ity = sh.toNat :=
          Nat.mod_eq_of_lt (Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hok.1]))
        have hshl := _root_.Aeneas.Std.IScalar.shlWrap_val l sh.toNat
        simp only [_root_.Aeneas.Std.IScalar.shlWrap, hsh_mod] at hshl
        rw [show (⟨l.bv.shiftLeft sh.toNat⟩ : _root_.Aeneas.Std.IScalar 64 ity).val =
          (l.val * (2 : Int) ^ sh.toNat).bmod (2 ^ _root_.Aeneas.Std.IntTy.numBits 64 ity) from hshl,
          BitVec.toInt_ofInt]
      · have herr : _root_.Aeneas.Std.IScalar.shlUncheckedInt l sh = .error .undef := by
          rw [_root_.Aeneas.Std.IScalar.shlUncheckedInt_err_iff]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = true := by
          rw [hbits, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hrun : ∃ msg, (GlobalEnv.evalIntBinOp mop l.val sh mty).run = .ret (.error (.Ub msg)) := by
          unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; simp only [hcond, ↓reduceIte]; exact ⟨_, rfl⟩
        obtain ⟨msg, hrun⟩ := hrun
        dsimp only [_root_.Aeneas.Std.IScalar.shlMode]; rw [herr, hrun]; trivial

theorem ers_evalIntBinOp_shr_agrees_res (_h8 : (Target.ptrSize T).bytesNat = 8)
    (mode : OverflowMode) (hm : mode = .Wrap ∨ mode = .UB)
    (it_l : MiniRust.LLBC.IntegerTy) (l : _root_.Aeneas.Std.IntScalar 64 it_l)
    (sh : Int) (sv_r : _root_.Aeneas.Std.ScalarVal 64) (hshr : sv_r.intVal? = some sh) :
    let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l
    let mop := match mode with | .Wrap => IntBinOp.Shr | _ => IntBinOp.ShrUnchecked
    match _root_.Aeneas.Std.evalIntBinOp (.Shr mode) l.toScalarVal sv_r,
          (GlobalEnv.evalIntBinOp mop l.val sh mty).run with
    | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it_l) ∧ z.intVal? = some (mty.bringInBounds mv)
    | .error .undef, .ret (.error (.Ub _)) => True
    | _, _ => False := by
  intro mty mop
  have hp8 : 0 < 8 := by decide
  have hw_lt128 : _root_.Aeneas.Std.IntegerTy.numBits 64 it_l < 2 ^ 128 := by
    cases it_l with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide
  have hw_pos := _root_.Aeneas.Std.IntegerTy.numBits_pos (by decide : 0 < 64) it_l
  have hpow128 : Int.ofNat (_root_.Aeneas.Std.IntegerTy.numBits 64 it_l) < (2 ^ 128 : Int) := by
    rw [show (2 ^ 128 : Int) = Int.ofNat (2 ^ 128) by decide]
    exact Int.ofNat_lt.mpr hw_lt128
  have hbib : ∀ x, mty.canRepresent x = true → mty.bringInBounds x = x := fun x hx => by
    unfold IntType.canRepresent SpecInt.inBounds at hx
    simp only [Bool.and_eq_true, beq_iff_eq] at hx; exact hx.2.symm
  cases it_l with
  | Unsigned uty =>
    have hbits : mty.size.bits = Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty) :=
      _root_.Aeneas.Std.UIntTy.toMiniTy_bits 8 uty
    rcases hm with rfl | rfl
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
        _root_.Aeneas.Std.UScalar.shrMode, _root_.Aeneas.Std.UScalar.shrWrapInt]
      rw [hshr]
      simp only [beq_false_of_ne (Nat.ne_of_gt hw_pos), Bool.false_eq_true, ↓reduceIte, Except.map]
      let off := SpecInt.remEuclid sh mty.size.bits
      have hoff_nn : 0 ≤ off := Int.emod_nonneg sh (by rw [hbits]; exact Int.ne_of_gt (Int.natCast_pos.mpr hw_pos))
      have hoff_lt : off < (2 ^ 128 : Int) := by
        have hlt_b : off < Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty) := by
          dsimp only [off, SpecInt.remEuclid]; rw [hbits]; exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos)
        exact Int.lt_trans hlt_b hpow128
      unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; rw [ers_shrM_run hoff_nn hoff_lt]
      refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
      have hoff_lt_n : off.toNat < _root_.Aeneas.Std.UIntTy.numBits 64 uty := Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg hoff_nn]
        dsimp only [off, SpecInt.remEuclid]; rw [hbits]
        exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos))
      have hoff_mod : off.toNat % _root_.Aeneas.Std.UIntTy.numBits 64 uty = off.toNat :=
        Nat.mod_eq_of_lt hoff_lt_n
      have hshr_w := _root_.Aeneas.Std.UScalar.shrWrap_val l off.toNat
      simp only [_root_.Aeneas.Std.UScalar.shrWrap, hoff_mod] at hshr_w
      have hval_eq : (⟨l.bv.ushiftRight (Int.emod sh (Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty))).toNat⟩ :
          _root_.Aeneas.Std.UScalar 64 uty).val = Int.fdiv l.val ((2 : Int) ^ off.toNat) := by
        simpa [off, hbits, SpecInt.remEuclid, _root_.Aeneas.Std.IntScalar.val] using hshr_w
      exact hval_eq.trans (hbib _ (by
        rw [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl,
          ← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty, ← hval_eq]
        exact _root_.Aeneas.Std.UScalar.canRepresent_val _)).symm
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal]
      rw [hshr]
      by_cases hok : 0 ≤ sh ∧ sh < Int.ofNat (_root_.Aeneas.Std.UIntTy.numBits 64 uty)
      · have hok_lt : sh < ↑(_root_.Aeneas.Std.UIntTy.numBits 64 uty) := by
          simpa [Int.ofNat_eq_natCast] using hok.2
        have hok_val : _root_.Aeneas.Std.UScalar.shrUncheckedInt l sh = .ok ⟨l.bv.ushiftRight sh.toNat⟩ := by
          unfold _root_.Aeneas.Std.UScalar.shrUncheckedInt _root_.Aeneas.Std.UScalar.shrInt
            _root_.Aeneas.Std.ScalarResult.toUb
          have h_and : (decide (0 ≤ sh) && decide (sh < ↑(_root_.Aeneas.Std.UIntTy.numBits 64 uty))) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hok.1, decide_eq_true hok_lt⟩
          simp only [Int.ofNat_eq_natCast] at h_and ⊢
          simp only [h_and, ↓reduceIte]
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = false := by
          rw [hbits, Bool.or_eq_false_iff]
          exact ⟨decide_eq_false (Int.not_lt.mpr hok.1), decide_eq_false (Int.not_le.mpr hok.2)⟩
        have hrun : (GlobalEnv.evalIntBinOp .ShrUnchecked l.val sh mty).run =
            .ret (.ok (Int.fdiv l.val ((2 : Int) ^ sh.toNat))) := by
          unfold GlobalEnv.evalIntBinOp; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ers_shrM_run hok.1 (Int.lt_trans hok.2 hpow128)
        dsimp only [mop]
        simp only [_root_.Aeneas.Std.UScalar.shrMode, hok_val, Except.map, hrun]
        refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
        have hsh_mod : sh.toNat % _root_.Aeneas.Std.UIntTy.numBits 64 uty = sh.toNat :=
          Nat.mod_eq_of_lt (Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hok.1]))
        have hshr_w := _root_.Aeneas.Std.UScalar.shrWrap_val l sh.toNat
        simp only [_root_.Aeneas.Std.UScalar.shrWrap, hsh_mod] at hshr_w
        change (⟨l.bv.ushiftRight sh.toNat⟩ : _root_.Aeneas.Std.UScalar 64 uty).val =
          mty.bringInBounds (Int.fdiv l.val ((2 : Int) ^ sh.toNat))
        exact hshr_w.trans (hbib _ (by
          rw [show mty = _root_.Aeneas.Std.UIntTy.toMiniTy 8 uty from rfl,
            ← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 uty, ← hshr_w]
          exact _root_.Aeneas.Std.UScalar.canRepresent_val _)).symm
      · have herr : _root_.Aeneas.Std.UScalar.shrUncheckedInt l sh = .error .undef := by
          rw [_root_.Aeneas.Std.UScalar.shrUncheckedInt_err_iff]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = true := by
          rw [hbits, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hrun : ∃ msg, (GlobalEnv.evalIntBinOp mop l.val sh mty).run = .ret (.error (.Ub msg)) := by
          unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; simp only [hcond, ↓reduceIte]; exact ⟨_, rfl⟩
        obtain ⟨msg, hrun⟩ := hrun
        dsimp only [_root_.Aeneas.Std.UScalar.shrMode]; rw [herr, hrun]; trivial
  | Signed ity =>
    have hbits : mty.size.bits = Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity) :=
      _root_.Aeneas.Std.IntTy.toMiniTy_bits 8 ity
    rcases hm with rfl | rfl
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal,
        _root_.Aeneas.Std.IScalar.shrMode, _root_.Aeneas.Std.IScalar.shrWrapInt]
      rw [hshr]
      simp only [beq_false_of_ne (Nat.ne_of_gt hw_pos), Bool.false_eq_true, ↓reduceIte, Except.map]
      let off := SpecInt.remEuclid sh mty.size.bits
      have hoff_nn : 0 ≤ off := Int.emod_nonneg sh (by rw [hbits]; exact Int.ne_of_gt (Int.natCast_pos.mpr hw_pos))
      have hoff_lt : off < (2 ^ 128 : Int) := by
        have hlt_b : off < Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity) := by
          dsimp only [off, SpecInt.remEuclid]; rw [hbits]; exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos)
        exact Int.lt_trans hlt_b hpow128
      unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; rw [ers_shrM_run hoff_nn hoff_lt]
      refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
      have hoff_lt_n : off.toNat < _root_.Aeneas.Std.IntTy.numBits 64 ity := Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg hoff_nn]
        dsimp only [off, SpecInt.remEuclid]; rw [hbits]
        exact Int.emod_lt_of_pos sh (Int.natCast_pos.mpr hw_pos))
      have hoff_mod : off.toNat % _root_.Aeneas.Std.IntTy.numBits 64 ity = off.toNat :=
        Nat.mod_eq_of_lt hoff_lt_n
      have hshr_w := _root_.Aeneas.Std.IScalar.shrWrap_val l off.toNat
      simp only [_root_.Aeneas.Std.IScalar.shrWrap, hoff_mod] at hshr_w
      have hval_eq : (⟨l.bv.sshiftRight (Int.emod sh (Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity))).toNat⟩ :
          _root_.Aeneas.Std.IScalar 64 ity).val = Int.fdiv l.val ((2 : Int) ^ off.toNat) := by
        simpa [off, hbits, SpecInt.remEuclid, _root_.Aeneas.Std.IntScalar.val] using hshr_w
      exact hval_eq.trans (hbib _ (by
        rw [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl,
          ← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity, ← hval_eq]
        exact _root_.Aeneas.Std.IScalar.canRepresent_val hw_pos _)).symm
    · dsimp only [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal]
      rw [hshr]
      by_cases hok : 0 ≤ sh ∧ sh < Int.ofNat (_root_.Aeneas.Std.IntTy.numBits 64 ity)
      · have hok_lt : sh < ↑(_root_.Aeneas.Std.IntTy.numBits 64 ity) := by
          simpa [Int.ofNat_eq_natCast] using hok.2
        have hok_val : _root_.Aeneas.Std.IScalar.shrUncheckedInt l sh = .ok ⟨l.bv.sshiftRight sh.toNat⟩ := by
          unfold _root_.Aeneas.Std.IScalar.shrUncheckedInt _root_.Aeneas.Std.IScalar.shrInt
            _root_.Aeneas.Std.ScalarResult.toUb
          have h_and : (decide (0 ≤ sh) && decide (sh < ↑(_root_.Aeneas.Std.IntTy.numBits 64 ity))) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hok.1, decide_eq_true hok_lt⟩
          simp only [Int.ofNat_eq_natCast] at h_and ⊢
          simp only [h_and, ↓reduceIte]
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = false := by
          rw [hbits, Bool.or_eq_false_iff]
          exact ⟨decide_eq_false (Int.not_lt.mpr hok.1), decide_eq_false (Int.not_le.mpr hok.2)⟩
        have hrun : (GlobalEnv.evalIntBinOp .ShrUnchecked l.val sh mty).run =
            .ret (.ok (Int.fdiv l.val ((2 : Int) ^ sh.toNat))) := by
          unfold GlobalEnv.evalIntBinOp; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ers_shrM_run hok.1 (Int.lt_trans hok.2 hpow128)
        dsimp only [mop]
        simp only [_root_.Aeneas.Std.IScalar.shrMode, hok_val, Except.map, hrun]
        refine ⟨rfl, ?_⟩; dsimp only [_root_.Aeneas.Std.ScalarVal.intVal?]; congr 1
        have hsh_mod : sh.toNat % _root_.Aeneas.Std.IntTy.numBits 64 ity = sh.toNat :=
          Nat.mod_eq_of_lt (Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hok.1]))
        have hshr_w := _root_.Aeneas.Std.IScalar.shrWrap_val l sh.toNat
        simp only [_root_.Aeneas.Std.IScalar.shrWrap, hsh_mod] at hshr_w
        change (⟨l.bv.sshiftRight sh.toNat⟩ : _root_.Aeneas.Std.IScalar 64 ity).val =
          mty.bringInBounds (Int.fdiv l.val ((2 : Int) ^ sh.toNat))
        exact hshr_w.trans (hbib _ (by
          rw [show mty = _root_.Aeneas.Std.IntTy.toMiniTy 8 ity from rfl,
            ← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 ity, ← hshr_w]
          exact _root_.Aeneas.Std.IScalar.canRepresent_val hw_pos _)).symm
      · have herr : _root_.Aeneas.Std.IScalar.shrUncheckedInt l sh = .error .undef := by
          rw [_root_.Aeneas.Std.IScalar.shrUncheckedInt_err_iff]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hcond : (decide (sh < 0) || decide (sh ≥ mty.size.bits)) = true := by
          rw [hbits, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact Classical.not_and_iff_not_or_not.mp hok |>.imp Int.lt_of_not_ge Int.le_of_not_gt
        have hrun : ∃ msg, (GlobalEnv.evalIntBinOp mop l.val sh mty).run = .ret (.error (.Ub msg)) := by
          unfold GlobalEnv.evalIntBinOp; dsimp only [mop]; simp only [hcond, ↓reduceIte]; exact ⟨_, rfl⟩
        obtain ⟨msg, hrun⟩ := hrun
        dsimp only [_root_.Aeneas.Std.IScalar.shrMode]; rw [herr, hrun]; trivial

private theorem ers_scalarVal_eq_intScalar_of_ty {sv : _root_.Aeneas.Std.ScalarVal 64}
    {it : IntegerTy} {mv : Int}
    (hst : sv.scalarTy? = some (.Integer it)) (hiv : sv.intVal? = some mv) :
    ∃ z : _root_.Aeneas.Std.IntScalar 64 it, sv = z.toScalarVal ∧ z.val = mv := by
  cases sv with
  | unsigned _ z | signed _ z =>
    simp [_root_.Aeneas.Std.ScalarVal.scalarTy?] at hst; subst hst
    simp [_root_.Aeneas.Std.ScalarVal.intVal?] at hiv; subst hiv
    exact ⟨z, rfl, rfl⟩
  | bool _ | char _ | intWithOverflow _ _ _ => cases hst

private theorem ers_binaryScalar_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T))
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState}
    (env_exec env₁ env₂ : SymExecEnv sc.ctx)
    {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand} {v_l v_r : SymVal}
    {s_l_ty s_r_ty s_out : ScalarTy} {σ_out : SymId}
    {it_l : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_l_ty))}
    {it_r : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_r_ty))}
    {destTy : MiniRust.LLBC.Reg.Ty}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar s_l_ty) Ω₁ it_l)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar s_r_ty) Ω₂ it_r)
    (hb : s_r ≤ σ_out ∧ σ_out < s₁)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hagr₀₁ : SymEnvValsAgreeOn Ω₁ env_exec env₁)
    (hagr₁₂ : SymEnvValsAgreeOn (pushPendingAnons Ω₂ [v_l]) env₁ env₂)
    (mv_l : MrValue) (ty_l : _root_.MiniRust.Ty) (mv_r : MrValue) (ty_r : _root_.MiniRust.Ty)
    (binop : MiniRust.LLBC.BinOp) (sv_l sv_r : _root_.Aeneas.Std.ScalarVal 64)
    (a_l : sc.ctx.carrier (.scalar s_l_ty)) (a_r : sc.ctx.carrier (.scalar s_r_ty))
    (hcar_l : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_l_ty a_l = some sv_l)
    (hcar_r : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_r_ty a_r = some sv_r)
    (sv_out : _root_.Aeneas.Std.ScalarVal 64)
    (hev : _root_.Aeneas.Std.evalIntBinOp binop sv_l sv_r = .ok sv_out)
    (mv_out : MrValue) (ty_out : _root_.MiniRust.Ty)
    (hrel_out : ∀ a_out, _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out = some a_out →
      CharonEvalScalarRel sc s_out a_out mv_out ty_out)
    (R_goal : IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    CharonSimInvPending sc ci TermPost extPin fr Ω₂
      [(v_l, .scalar s_l_ty, mv_l, ty_l), (v_r, .scalar s_r_ty, mv_r, ty_r)] env₂ extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_l_ty a_l,
               _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_r_ty a_r with
         | some sv_l, some sv_r =>
           do let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
              | none => Aeneas.ITree.ub "binaryScalar output mismatch"
              | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
         | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ -∗
      val_valid T pc.env mv_out ty_out -∗
      (∀ env_out a_out,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar s_out), .scalar s_out, mv_out, ty_out)] env_out extHook -∗
        val_valid T pc.env mv_out ty_out -∗
        R_goal) -∗
      |={⊤}=> R_goal := by
  have hs_l_base : Ω₁.freshSym ≤ s_l :=
    freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs₀ hlhs)
  have hs_r_base : Ω₂.freshSym ≤ s_r :=
    freshSym_base_le_of_pushed (evalOperandRange_freshSym_le (vs := []) hs_l_base hrhs)
  have hfr₂ : Ω₂.SymFresh σ_out := symFresh_of_freshSym_le (Nat.le_trans hs_r_base hb.1)
  have hs₁_out : (pushPendingAnons Ω₂ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁ :=
    ers_pushed_single_freshSym_le_of_lt
      (Nat.le_trans (freshSym_pos Ω₂) (Nat.le_trans hs_r_base (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hσ => Nat.lt_of_lt_of_le (SymState.freshSym_gt_allSyms Ω₂ σ hσ)
        (Nat.le_trans hs_r_base (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))))
      (fun σ hc => by simp [SymVal.containsSym] at hc; subst hc; exact hb.2)
  iintro Hsim₂ Hwp #Hvv Hk
  icases CharonSimInvPending_stateWF $$ Hsim₂ with ⟨%hwfP₂, Hsim₂⟩
  have hvwf_l : ValWF krate false v_l := by
    obtain ⟨u_l, hu_l⟩ := (pushPendingAnons_exists_anon_iff Ω₂ [v_l, v_r] v_l).mpr (Or.inr (.head _))
    exact hwfP₂.partialWF.anonsWF u_l v_l hu_l
  have hvwf_r : ValWF krate false v_r := by
    obtain ⟨u_r, hu_r⟩ := (pushPendingAnons_exists_anon_iff Ω₂ [v_l, v_r] v_r).mpr (Or.inr (.tail _ (.head _)))
    exact hwfP₂.partialWF.anonsWF u_r v_r hu_r
  obtain ⟨hnl_l, hnb_l⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hlhs hvwf_l
  obtain ⟨hnl_r, hnb_r⟩ := epo_evalOperandRange_scalar_noLoans_noBorrows hrhs hvwf_r
  irevert Hwp
  rw [hcar_l, hcar_r]; dsimp only
  rw [_root_.Aeneas.Std.wpWith_evalIntBinOpITree_ok_bind_eq hev]; iintro Hwp'
  cases hsc : _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
  | none =>
    dsimp only
    iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "binaryScalar output mismatch" Ψ); iexact Hwp'
  | some a_out =>
    irevert Hwp'; rw [wpWith_pure]; iintro Hψ
    imod Hψ
    imodintro
    ihave Hsim_out := hrwf.scalarBinaryOut_repack_p2 fr Ω₂ env₂ v_l s_l_ty mv_l ty_l v_r s_r_ty mv_r ty_r
      σ_out s_out a_out mv_out ty_out hstab hdestTy hdestCompat hnl_l hnb_l hnl_r hnb_r hfr₂ (hrel_out a_out hsc) $$ Hsim₂ Hvv
    have hagr_tot : SymEnvValsAgreeSymOn Ω₂ env_exec (env₂.insertVal σ_out (.scalar s_out) a_out) := by
      have hsub₁₂ := evalOperandRange_allSyms_allLoans_sub_pushed hrhs []
      have hsub_base := pushPendingAnons_allSyms_allLoans_sub_base Ω₂ [v_l]
      have h02 := SymEnvValsAgreeSymOn_trans_sub
        (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
        (SymEnvValsAgreeSymOn_mono_state (SymEnvValsAgreeSymOn_of_agreeOn hagr₁₂) hsub_base.1)
        hsub₁₂.1
      exact SymEnvValsAgreeSymOn_trans_sub h02
        (SymEnvValsAgreeSymOn_insertVal_fresh env₂ _ a_out hfr₂) (fun _ h => h)
    iapply Hk $$ %(env₂.insertVal σ_out (.scalar s_out) a_out) %a_out [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨hagr_tot, hs₁_out⟩

private theorem ers_binaryScalar_undef_elim
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {P : IProp GF} {env₂ : SymExecEnv sc.ctx}
    {s_l s_r s_out : ScalarTy} {σ_out : SymId} {binop : MiniRust.LLBC.BinOp}
    {sv_l sv_r : _root_.Aeneas.Std.ScalarVal 64}
    {a_l : sc.ctx.carrier (.scalar s_l)} {a_r : sc.ctx.carrier (.scalar s_r)}
    (hcar_l : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_l a_l = some sv_l)
    (hcar_r : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_r a_r = some sv_r)
    (herr : _root_.Aeneas.Std.evalIntBinOp binop sv_l sv_r = .error .undef)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF)
    (hNoUb : ∀ msg, TermPost (.Ub msg) ⊢@{IProp GF} ⌜False⌝) :
    wpWith (sc.MSpecs ci.γt) ⊤ TermPost
      (match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_l a_l,
             _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_r a_r with
       | some sv_l, some sv_r =>
         do let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
            match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
            | none => Aeneas.ITree.ub "binaryScalar output mismatch"
            | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
       | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ ⊢@{IProp GF}
      |={⊤}=> P := by
  iintro Hwp; irevert Hwp; rw [hcar_l, hcar_r]; dsimp only; iintro Hwp
  ihave H := wpWith_bind_inv _ _ _ $$ Hwp
  have heq : _root_.Aeneas.Std.evalIntBinOpITree (E := termE ⊕ₑ Eff) binop sv_l sv_r =
      Aeneas.ITree.ub "Aeneas undef" := by
    unfold _root_.Aeneas.Std.evalIntBinOpITree; rw [herr]; rfl
  irevert H; rw [heq]; iintro H
  iapply (ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "Aeneas undef" _); iexact H

private theorem ers_compare_intOfNat_eq (a b : Nat) :
    compare (Int.ofNat a) (Int.ofNat b) = compare a b := by
  simp [compare, Ord.compare, compareOfLessAndEq, Int.ofNat_eq_natCast, Int.natCast_inj]

private theorem ers_binaryInt_helper
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (h8 : (Target.ptrSize T).bytesNat = 8)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv sc.ctx}
    {binop : MiniRust.LLBC.BinOp} {iop : IntBinOp} {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand}
    {v_l v_r : SymVal} {it_l it_r : IntegerTy} {σ_out : SymId}
    {it_l_fn : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it_l)))}
    {it_r_fn : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it_r)))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar (.Integer it_l)) Ω₁ it_l_fn)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar (.Integer it_r)) Ω₂ it_r_fn)
    (hb : s_r ≤ σ_out ∧ σ_out < s₁)
    {mL mR : PolyValueExpr} {mmRval : ValueExpr} {destTy : MiniRust.LLBC.Reg.Ty}
    (hlhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel lhsOp = true)
    (hrhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel rhsOp = true)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it_l)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true)
    (hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.BinOp (.Int iop) mL mR) mmRval)
    (hagree : ∀ (x : _root_.Aeneas.Std.IntScalar 64 it_l) (y : _root_.Aeneas.Std.IntScalar 64 it_r),
      let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l
      match _root_.Aeneas.Std.evalIntBinOp binop x.toScalarVal y.toScalarVal,
            (GlobalEnv.evalIntBinOp iop x.val y.val mty).run with
      | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it_l) ∧ z.intVal? = some (mty.bringInBounds mv)
      | .error .undef, .ret (.error (.Ub _)) => True
      | _, _ => False)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it_l))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_l) ← it_l_fn env_exec
            let (env₂, a_r) ← it_r_fn env₁
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_l) a_l,
                  _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_r) a_r with
            | some sv_l, some sv_r =>
              let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer it_l) sv_out with
              | none => Aeneas.ITree.ub "binaryScalar output mismatch"
              | some a_out => pure (env₂.insertVal σ_out (.scalar (.Integer it_l)) a_out, a_out)
            | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar (.Integer it_l))]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar (.Integer it_l)), .scalar (.Integer it_l), mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
  obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
  have hs_nf_l : ∀ f, ScalarTy.Integer it_l ≠ .Float f := fun _ h => by cases h
  have hs_nf_r : ∀ f, ScalarTy.Integer it_r ≠ .Float f := fun _ h => by cases h
  have hpat_l := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
  have hpat_r := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  iapply (lval_valueInst_binOp_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
    (E := ⊤) (F₁ := ci.entryMask) (F₂ := ci.entryMask) (F₃ := ci.entryMask) th hvi
    (fun mv mty => iprop(|={⊤}=> Φ mv mty))
    iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_l_fn env_exec) (fun r =>
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost
          (match r with
           | (env₁, a_l) => do
             let (env₂, a_r) ← it_r_fn env₁
             match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_l) a_l,
                   _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_r) a_r with
             | some sv_l, some sv_r => do
               let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
               match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx (.Integer it_l) sv_out with
               | none => Aeneas.ITree.ub "binaryScalar output mismatch"
               | some a_out => pure (env₂.insertVal σ_out (.scalar (.Integer it_l)) a_out, a_out)
             | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ) ∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar (.Integer it_l))]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar (.Integer it_l)), .scalar (.Integer it_l), mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗ Φ mv ty_mr)) ?_) $$ [Hsim Hwp Hk]
  · intro mL' mR' hvL hvR; iintro ⟨Hsim', Hwp', Hk'⟩
    ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
    iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
      hs₀ hlhs hs_nf_l hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL) $$ HsimP₀ Hwp'
    iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
    ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
    irevert Hsim₁; dsimp only [List.nil_append]; iintro Hsim₁
    iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
      [(v_l, .scalar (.Integer it_l), mv_l, ty_l)] fr th hth env₁
      hs_l_p hrhs hs_nf_r hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR) $$ Hsim₁ Hcont_l
    iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
    let x_l : _root_.Aeneas.Std.IntScalar 64 it_l :=
      match it_l, a_l with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
    let x_r : _root_.Aeneas.Std.IntScalar 64 it_r :=
      match it_r, a_r with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
    have hcar_l : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_l) a_l = some x_l.toScalarVal := by
      cases it_l <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_l]
    have hcar_r : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it_r) a_r = some x_r.toScalarVal := by
      cases it_r <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_r]
    have hmv_l : mv_l = .Int x_l.val := by cases it_l <;> exact hsr_l.1
    have hty_l : ty_l = .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l) := by
      cases it_l with
      | Unsigned u => exact hsr_l.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_uIntTy_toMiniIntType_eq h8 u))
      | Signed i => exact hsr_l.2.trans (congrArg _root_.MiniRust.Ty.Int (ers_intTy_toMiniIntType_eq h8 i))
    have hmv_r : mv_r = .Int x_r.val := by cases it_r <;> exact hsr_r.1
    have hagr := hagree x_l x_r
    cases hev : _root_.Aeneas.Std.evalIntBinOp binop x_l.toScalarVal x_r.toScalarVal with
    | error e =>
      rw [hev] at hagr
      cases hmev : (GlobalEnv.evalIntBinOp iop x_l.val x_r.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l)).run with
      | tau _ | vis _ _ => rw [hmev] at hagr; exact False.elim hagr
      | ret res =>
        cases res with
        | ok _ => rw [hmev] at hagr; exact False.elim hagr
        | error err =>
          cases err with
          | Panic _ => rw [hmev] at hagr; exact False.elim hagr
          | Ub _ =>
            rw [hmev] at hagr; cases e <;> try exact False.elim hagr
            iapply (ers_binaryScalar_undef_elim hcar_l hcar_r hev Ψ hNoUb); iexact Hcont_r
    | ok sv_out =>
      rw [hev] at hagr
      cases hmev : (GlobalEnv.evalIntBinOp iop x_l.val x_r.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l)).run with
      | tau _ | vis _ _ => rw [hmev] at hagr; exact False.elim hagr
      | ret res =>
        cases res with
        | error _ => rw [hmev] at hagr; exact False.elim hagr
        | ok out =>
        rw [hmev] at hagr; obtain ⟨hst_z, hiv_z⟩ := hagr
        let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it_l
        iexists x_l.val, x_r.val, out, mty
        isplitr; · ipureintro; exact ⟨hmv_l, hty_l, hmv_r, hmev⟩
        iapply (ers_binaryScalar_step hrwf hstab fr env_exec env₁ env₂ hs₀ hlhs hrhs hb hdestTy hdestCompat
          hagr₀₁ hagr₁₂ mv_l ty_l mv_r ty_r binop x_l.toScalarVal x_r.toScalarVal a_l a_r
          hcar_l hcar_r sv_out hev (.Int (mty.bringInBounds out)) (.Int mty)
          (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc (by
            cases sv_out <;> simp [_root_.Aeneas.Std.ScalarVal.scalarTy?] at hst_z <;> subst hst_z <;>
              simp [_root_.Aeneas.Std.ScalarVal.intVal?] at hiv_z <;>
              exact ⟨rfl, congrArg MrValue.Int hiv_z.symm, rfl⟩))
          _ Ψ hNoUb) $$ Hsim₂ Hcont_r [] [Hk']
        · iapply _root_.LLBC.val_valid_int_of_canRepresent; ipureintro
          exact ers_bringInBounds_canRepresent _
            (by cases it_l with | Unsigned u => cases u <;> decide | Signed i => cases i <;> decide) _
        · iintro %env_out %a_out %hp Hψ Hsim_out #Hvv
          iapply Hk' $$ %env_out %a_out %(.Int (mty.bringInBounds out)) %(.Int mty) [] Hψ Hsim_out Hvv
          ipureintro; exact hp
  · iframe Hsim Hwp Hk

private theorem ers_binaryBoolBit_helper
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (h8 : (Target.ptrSize T).bytesNat = 8)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} {env_exec : SymExecEnv sc.ctx}
    {binop : MiniRust.LLBC.BinOp} {pop : PolyBinOp} {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand}
    {v_l v_r : SymVal} {σ_out : SymId}
    {it_l_fn : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    {it_r_fn : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar .Bool) Ω₁ it_l_fn)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar .Bool) Ω₂ it_r_fn)
    (hb : s_r ≤ σ_out ∧ σ_out < s₁)
    {mL mR : PolyValueExpr} {mmRval : ValueExpr} {destTy : MiniRust.LLBC.Reg.Ty}
    (hlhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel lhsOp = true)
    (hrhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel rhsOp = true)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar .Bool))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true)
    (hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.BinOp pop mL mR) mmRval)
    (hpop : (binop = .BitAnd ∧ pop = .BoolBitAnd) ∨
            (binop = .BitOr ∧ pop = .BoolBitOr) ∨
            (binop = .BitXor ∧ pop = .BoolXor))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar .Bool)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_l) ← it_l_fn env_exec
            let (env₂, a_r) ← it_r_fn env₁
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx .Bool a_l,
                  _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx .Bool a_r with
            | some sv_l, some sv_r =>
              let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx .Bool sv_out with
              | none => Aeneas.ITree.ub "binaryScalar output mismatch"
              | some a_out => pure (env₂.insertVal σ_out (.scalar .Bool) a_out, a_out)
            | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar .Bool)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar .Bool), .scalar .Bool, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
  obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
  have hs_nf_b : ∀ f, ScalarTy.Bool ≠ .Float f := fun _ h => by cases h
  have hpat_l := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
  have hpat_r := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  have boolAndOr : ∀ (f : Bool → Bool → Bool)
      (_hhev : ∀ b_l b_r, _root_.Aeneas.Std.evalIntBinOp (ptrBits := 64) binop (.bool b_l) (.bool b_r) =
        .ok (.bool (f b_l b_r))),
      ∀ mL' mR',
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mL mL' →
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mR mR' →
        CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_l_fn env_exec) (fun (env₁, a_l) =>
            wpWith (sc.MSpecs ci.γt) ⊤ TermPost
              (do let (env₂, a_r) ← it_r_fn env₁
                  match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx .Bool a_l,
                        _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx .Bool a_r with
                  | some sv_l, some sv_r =>
                    let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
                    match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx .Bool sv_out with
                    | none => Aeneas.ITree.ub "binaryScalar output mismatch"
                    | some a_out => pure (env₂.insertVal σ_out (.scalar .Bool) a_out, a_out)
                  | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ) ∗
          (∀ env_out a_out mv ty_mr,
            ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
              (pushPendingAnons Ω₂ [.sym σ_out (.scalar .Bool)]).freshSym ≤ s₁⌝ -∗
            Ψ (env_out, a_out) -∗
            CharonSimInvPending sc ci TermPost extPin fr Ω₂
              [(.sym σ_out (.scalar .Bool), .scalar .Bool, mv, ty_mr)] env_out extHook -∗
            val_valid T pc.env mv ty_mr -∗ Φ mv ty_mr) ⊢@{IProp GF}
        LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
          ⊤ ci.entryMask ci.entryMask th mL'
          (fun mv_l ty_l => iprop(∃ b_l, ⌜mv_l = .Bool b_l ∧ ty_l = .Bool⌝ ∗
            LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              ⊤ ci.entryMask ci.entryMask th mR'
              (fun mv_r ty_r => iprop(∃ b_r, ⌜mv_r = .Bool b_r ∧ ty_r = .Bool⌝ ∗
                |={⊤}=> Φ (.Bool (f b_l b_r)) .Bool)))) :=
    fun f hhev mL' mR' hvL hvR => by
      iintro ⟨Hsim', Hwp', Hk'⟩
      ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
        hs₀ hlhs hs_nf_b hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL) $$ HsimP₀ Hwp'
      iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
      ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
      irevert Hsim₁; dsimp only [List.nil_append]; iintro Hsim₁
      obtain ⟨hmv_l, hty_l⟩ := hsr_l
      let b_l := cast sc.ctx.carrier_bool a_l
      iexists b_l; isplitr; · ipureintro; exact ⟨hmv_l, hty_l⟩
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
        [(v_l, .scalar .Bool, mv_l, ty_l)] fr th hth env₁
        hs_l_p hrhs hs_nf_b hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR) $$ Hsim₁ Hcont_l
      iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
      obtain ⟨hmv_r, hty_r⟩ := hsr_r
      let b_r := cast sc.ctx.carrier_bool a_r
      iexists b_r; isplitr; · ipureintro; exact ⟨hmv_r, hty_r⟩
      iapply (ers_binaryScalar_step hrwf hstab fr env_exec env₁ env₂ hs₀ hlhs hrhs hb hdestTy hdestCompat
        hagr₀₁ hagr₁₂ mv_l ty_l mv_r ty_r binop (.bool b_l) (.bool b_r) a_l a_r rfl rfl
        (.bool (f b_l b_r)) (hhev b_l b_r) (.Bool (f b_l b_r)) .Bool
        (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, rfl⟩)
        _ Ψ hNoUb) $$ Hsim₂ Hcont_r [] [Hk']
      · iapply _root_.LLBC.val_valid_bool
      · iintro %env_out %a_out %hp Hψ Hsim_out #Hvv
        iapply Hk' $$ %env_out %a_out %(.Bool (f b_l b_r)) %.Bool [] Hψ Hsim_out Hvv
        ipureintro; exact hp
  rcases hpop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · iapply (lval_valueInst_binOp_boolBitAnd ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi _ _ ?_) $$ [Hsim Hwp Hk]
    · intro mL' mR' hvL hvR
      exact boolAndOr (· && ·) (fun _ _ => by simp [_root_.Aeneas.Std.evalIntBinOp]) mL' mR' hvL hvR
    · iframe Hsim Hwp Hk
  · iapply (lval_valueInst_binOp_boolBitOr ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi _ _ ?_) $$ [Hsim Hwp Hk]
    · intro mL' mR' hvL hvR
      exact boolAndOr (· || ·) (fun _ _ => by simp [_root_.Aeneas.Std.evalIntBinOp]) mL' mR' hvL hvR
    · iframe Hsim Hwp Hk
  · iapply (lval_valueInst_binOp_boolXor ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi _ _ ?_) $$ [Hsim Hwp Hk]
    · intro mL' mR' hvL hvR; iintro ⟨Hsim', Hwp', Hk'⟩
      ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
        hs₀ hlhs hs_nf_b hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL) $$ HsimP₀ Hwp'
      iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
      ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
      irevert Hsim₁; dsimp only [List.nil_append]; iintro Hsim₁
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
        [(v_l, .scalar .Bool, mv_l, ty_l)] fr th hth env₁
        hs_l_p hrhs hs_nf_b hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR) $$ Hsim₁ Hcont_l
      iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
      obtain ⟨hmv_l, hty_l⟩ := hsr_l
      obtain ⟨hmv_r, _⟩ := hsr_r
      let b_l := cast sc.ctx.carrier_bool a_l
      let b_r := cast sc.ctx.carrier_bool a_r
      iexists b_l, b_r; isplitr; · ipureintro; exact ⟨hty_l, hmv_l, hmv_r⟩
      iapply (ers_binaryScalar_step hrwf hstab fr env_exec env₁ env₂ hs₀ hlhs hrhs hb hdestTy hdestCompat
        hagr₀₁ hagr₁₂ mv_l ty_l mv_r ty_r .BitXor (.bool b_l) (.bool b_r) a_l a_r rfl rfl
        (.bool (b_l != b_r)) (by simp [_root_.Aeneas.Std.evalIntBinOp]) (.Bool (b_l != b_r)) .Bool
        (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, rfl⟩)
        _ Ψ hNoUb) $$ Hsim₂ Hcont_r [] [Hk']
      · iapply _root_.LLBC.val_valid_bool
      · iintro %env_out %a_out %hp Hψ Hsim_out #Hvv
        iapply Hk' $$ %env_out %a_out %(.Bool (b_l != b_r)) %.Bool [] Hψ Hsim_out Hvv
        ipureintro; exact hp
    · iframe Hsim Hwp Hk

private theorem ers_binaryRel_binExpr_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (h8 : (Target.ptrSize T).bytesNat = 8)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    {binop : MiniRust.LLBC.BinOp} {mrel : RelOp} {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand}
    {v_l v_r : SymVal} {s : ScalarTy} {s_out : ScalarTy} {σ_out : SymId}
    {it_l : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s))}
    {it_r : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s))}
    (hs_nf : ∀ f, s ≠ .Float f)
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar s) Ω₁ it_l)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar s) Ω₂ it_r)
    (hb : s_r ≤ σ_out ∧ σ_out < s₁)
    (hs_out : if binop == .Cmp then s_out = .Integer (.Signed .I8) else s_out = .Bool)
    {destTy_rel : MiniRust.LLBC.Reg.Ty}
    (hlhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel lhsOp = true)
    (hrhs_wf : checkOperandAstWf krate fd sc.ctx.aliasFuel rhsOp = true)
    (hdestTy_rel : RvalDestTyMatches krate sc.ctx.aliasFuel destTy_rel (.scalar s_out))
    (hdestCompat_rel : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy_rel).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    {mL mR : PolyValueExpr} {mmBin : ValueExpr}
    (hchk_rel : checkBinOpKind (match s with | .Bool => true | _ => false) binop (.Rel mrel) = true)
    (hargs_rel :
      if s = .Char then
        ∃ u32L u32R l0 r0,
          mL = .UnOp (.Cast (.Transmute u32L)) l0 ∧
          mR = .UnOp (.Cast (.Transmute u32R)) r0 ∧
          isU32PolyTy pc.bundle u32L = true ∧ isU32PolyTy pc.bundle u32R = true ∧
          checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true ∧
          checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true
      else
        checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
        checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true)
    (hvi_bin : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.BinOp (.Rel mrel) mL mR) mmBin)
    (Φ_bin : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_l) ← it_l env_exec
            let (env₂, a_r) ← it_r env₁
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s a_l,
                  _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s a_r with
            | some sv_l, some sv_r =>
              let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
              | none => Aeneas.ITree.ub "binaryScalar output mismatch"
              | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
            | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ -∗
      (∀ (ord : Ordering) env_out a_out,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar s_out), .scalar s_out,
            (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1,
            (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2)] env_out extHook -∗
        val_valid T pc.env
          (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1
          (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2 -∗
        Φ_bin (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1
          (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmBin Φ_bin := by
  have hal32 : u32IntTy.align T = .ret (min ⟨2⟩ (Target.intMaxAlign T)) :=
    IntType.align_eq_ret_of_align? (by unfold IntType.align? u32IntTy Align.fromBytes; rfl)
  have hmrel_match : match binop, mrel with
      | .Eq, .Eq | .Ne, .Ne | .Lt, .Lt | .Le, .Le | .Gt, .Gt | .Ge, .Ge | .Cmp, .Cmp => True
      | _, _ => False := by
    cases binop <;> cases mrel <;> first | trivial | exact ers_relBinOp_of_binOp hchk_rel
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  iapply (lval_valueInst_binOp_rel ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
    th hvi_bin _ _ ?_) $$ [Hsim Hwp Hk]
  · intro mL' mR' hvL hvR; iintro ⟨Hsim', Hwp', Hk'⟩
    have finishRel := fun (sv_l sv_r : _root_.Aeneas.Std.ScalarVal 64)
        (a_l a_r : sc.ctx.carrier (.scalar s)) hcar_l hcar_r
        (mv_l : MrValue) (ty_l : _root_.MiniRust.Ty) (mv_r : MrValue) (ty_r : _root_.MiniRust.Ty)
        (env₁ env₂ : SymExecEnv sc.ctx) hagr₀₁ hagr₁₂
        (ord : Ordering)
        (hev_ord : _root_.Aeneas.Std.evalIntBinOp binop sv_l sv_r =
          _root_.Aeneas.Std.evalRelBinOp binop ord)
        (Hsim₂ : _) (Hcont_r : _) (Hk_cur : _) => by
      have hrel_agr := _root_.Aeneas.Std.evalRelBinOp_agrees_with_miniRust binop mrel hmrel_match ord
      cases hbin_ev : _root_.Aeneas.Std.evalRelBinOp (ptrBits := 64) binop ord with
      | error e => rw [hbin_ev] at hrel_agr; exact False.elim hrel_agr
      | ok sv_out =>
        rw [hbin_ev] at hrel_agr
        have hev_full : _root_.Aeneas.Std.evalIntBinOp binop sv_l sv_r = .ok sv_out :=
          hev_ord.trans hbin_ev
        cases binop <;> simp at hmrel_match hrel_agr hs_out ⊢
        all_goals first
          | (subst ‹s_out = .Bool›
             cases sv_out <;> try exact False.elim hrel_agr
             rename_i b_out
             have hmv_b : (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1 = .Bool b_out ∧
                 (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2 = .Bool := by
               cases mrel <;> try exact False.elim hmrel_match
               all_goals exact ⟨hrel_agr.symm, rfl⟩
             iapply (ers_binaryScalar_step hrwf hstab fr env_exec env₁ env₂ hs₀ hlhs hrhs hb hdestTy_rel hdestCompat_rel
               hagr₀₁ hagr₁₂ mv_l ty_l mv_r ty_r _ sv_l sv_r a_l a_r hcar_l hcar_r
               (.bool b_out) hev_full
               ((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1)
               ((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2)
               (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc hmv_b)
               _ Ψ hNoUb) $$ Hsim₂ Hcont_r [] [Hk_cur]
             · rw [hmv_b.1, hmv_b.2]; iapply _root_.LLBC.val_valid_bool
             · iintro %env_out %a_out %hp Hψ Hsim_out #Hvv
               iapply Hk_cur $$ %ord %env_out %a_out [] Hψ Hsim_out Hvv
               ipureintro; exact hp)
          | (subst ‹s_out = .Integer (.Signed .I8)›
             cases sv_out <;> try exact False.elim hrel_agr
             rename_i ity' i1
             cases ity' <;> try exact False.elim hrel_agr
             have hmv_eq : (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1 = .Int i1.val := by
               cases mrel <;> try exact False.elim hmrel_match
               exact hrel_agr.symm
             have hty_eq : (@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2 = .Int IntType.I8 := by
               cases mrel <;> try exact False.elim hmrel_match
               rfl
             have hcan_i8 : IntType.I8.canRepresent i1.val = true := by
               cases mrel <;> try exact False.elim hmrel_match
               cases ord <;> simp [GlobalEnv.evalRelOp] at hrel_agr <;> rw [hrel_agr] <;> decide
             iapply (ers_binaryScalar_step hrwf hstab fr env_exec env₁ env₂ hs₀ hlhs hrhs hb hdestTy_rel hdestCompat_rel
               hagr₀₁ hagr₁₂ mv_l ty_l mv_r ty_r _ sv_l sv_r a_l a_r hcar_l hcar_r
               (.signed .I8 i1) hev_full
               ((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1)
               ((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2)
               (fun a_out hsc => ers_scalarValToCarrier?_rel h8 hsc ⟨rfl, hmv_eq, hty_eq⟩)
               _ Ψ hNoUb) $$ Hsim₂ Hcont_r [] [Hk_cur]
             · rw [hmv_eq, hty_eq]
               iapply _root_.LLBC.val_valid_int_of_canRepresent; ipureintro; exact hcan_i8
             · iintro %env_out %a_out %hp Hψ Hsim_out #Hvv
               iapply Hk_cur $$ %ord %env_out %a_out [] Hψ Hsim_out Hvv
               ipureintro; exact hp)
    cases s with
    | Float f => exact absurd rfl (hs_nf f)
    | Bool =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hargs_rel; obtain ⟨hL, hR⟩ := hargs_rel
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      have hpat_l := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
      have hpat_r := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
      ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
        hs₀ hlhs hs_nf hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL) $$ HsimP₀ Hwp'
      iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
      ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
      irevert Hsim₁; dsimp only [List.nil_append]; iintro Hsim₁
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
        [(v_l, .scalar .Bool, mv_l, ty_l)] fr th hth env₁
        hs_l_p hrhs hs_nf hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR) $$ Hsim₁ Hcont_l
      iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
      obtain ⟨hmv_l, hty_l⟩ := hsr_l
      obtain ⟨hmv_r, _⟩ := hsr_r
      let b_l := cast sc.ctx.carrier_bool a_l
      let b_r := cast sc.ctx.carrier_bool a_r
      let ord := match b_l, b_r with
        | false, false | true, true => Ordering.eq
        | false, true => Ordering.lt
        | true, false => Ordering.gt
      iexists ord; isplitr; · ipureintro; right; left; exact ⟨b_l, b_r, hty_l, hmv_l, hmv_r, rfl⟩
      exact finishRel (.bool b_l) (.bool b_r) a_l a_r rfl rfl mv_l ty_l mv_r ty_r
        env₁ env₂ hagr₀₁ hagr₁₂ ord
        (by cases binop <;> first | exact False.elim hmrel_match | rfl) Hsim₂ Hcont_r Hk'
    | Integer it =>
      have hnf : (ScalarTy.Integer it = ScalarTy.Char) → False := fun h => by cases h
      simp only [if_neg hnf] at hargs_rel; obtain ⟨hL, hR⟩ := hargs_rel
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      have hpat_l := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
      have hpat_r := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
      ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
        hs₀ hlhs hs_nf hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL) $$ HsimP₀ Hwp'
      iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
      ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
      irevert Hsim₁; dsimp only [List.nil_append]; iintro Hsim₁
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
        [(v_l, .scalar (.Integer it), mv_l, ty_l)] fr th hth env₁
        hs_l_p hrhs hs_nf hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR) $$ Hsim₁ Hcont_l
      iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
      let x_l : _root_.Aeneas.Std.IntScalar 64 it :=
        match it, a_l with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
      let x_r : _root_.Aeneas.Std.IntScalar 64 it :=
        match it, a_r with | .Unsigned u, a => cast (sc.ctx.carrier_uint u) a | .Signed i, a => cast (sc.ctx.carrier_int i) a
      have hcar_l : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a_l = some x_l.toScalarVal := by
        cases it <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_l]
      have hcar_r : _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx (.Integer it) a_r = some x_r.toScalarVal := by
        cases it <;> simp [_root_.Aeneas.Sym.carrierToScalarVal?, _root_.Aeneas.Std.IntScalar.toScalarVal, x_r]
      have hmv_l : mv_l = .Int x_l.val := by cases it <;> exact hsr_l.1
      have hmv_r : mv_r = .Int x_r.val := by cases it <;> exact hsr_r.1
      obtain ⟨int_ty, hty_l⟩ : ∃ int_ty, ty_l = .Int int_ty := by
        cases it with | Unsigned u => exact ⟨_, hsr_l.2⟩ | Signed i => exact ⟨_, hsr_l.2⟩
      iexists compare x_l.val x_r.val
      isplitr; · ipureintro; left; exact ⟨int_ty, x_l.val, x_r.val, hty_l, hmv_l, hmv_r, rfl⟩
      have hev_ord : _root_.Aeneas.Std.evalIntBinOp binop x_l.toScalarVal x_r.toScalarVal =
          _root_.Aeneas.Std.evalRelBinOp binop (compare x_l.val x_r.val) := by
        cases it <;> cases binop <;> first
          | exact False.elim hmrel_match
          | simp [_root_.Aeneas.Std.evalIntBinOp, _root_.Aeneas.Std.IntScalar.toScalarVal]
      exact finishRel x_l.toScalarVal x_r.toScalarVal a_l a_r hcar_l hcar_r mv_l ty_l mv_r ty_r
        env₁ env₂ hagr₀₁ hagr₁₂ (compare x_l.val x_r.val) hev_ord Hsim₂ Hcont_r Hk'
    | Char =>
      simp only [↓reduceIte] at hargs_rel
      obtain ⟨u32L, u32R, l0, r0, rfl, rfl, huL, huR, hL, hR⟩ := hargs_rel
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      have hpat_l := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0
      have hpat_r := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0
      obtain ⟨mL0, trL, hresL, hvL0, rfl⟩ := ers_valueInst_transmute_inv hvL
      obtain ⟨mR0, trR, hresR, hvR0, rfl⟩ := ers_valueInst_transmute_inv hvR
      obtain rfl : trL = .Int u32IntTy := ers_resolvePolyTy_of_int (T := T) (isU32PolyTy_sound huL) hresL
      obtain rfl : trR = .Int u32IntTy := ers_resolvePolyTy_of_int (T := T) (isU32PolyTy_sound huR) hresR
      iapply (lval_cast_transmute_patterned_to_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        th u32IntTy [(0xD800, 0xE000), (0x110000, 0x100000000)] mL0 _ _ ?_) $$ [Hsim' Hwp' Hk']
      iintro ⟨Hsim'', Hwp'', Hk''⟩
      ihave HsimP₀ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim''
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab [] fr th hth env_exec
        hs₀ hlhs hs_nf hpat_l (checkOperandAstWf_to_fd hlhs_wf) hL hvL0) $$ HsimP₀ Hwp''
      iintro %env₁ %a_l %mv_l %ty_l %⟨hagr₀₁, hs_l_p, hsr_l⟩ Hcont_l Hsim₁ #_
      ihave Hcont_l := wpWith_bind_inv _ _ _ $$ Hcont_l
      obtain ⟨hmv_l, hty_l⟩ := hsr_l
      let c_l := cast sc.ctx.carrier_char a_l
      iexists (Int.ofNat c_l.toNat), (min ⟨2⟩ (Target.intMaxAlign T))
      isplitr; · ipureintro; exact ⟨hmv_l, hty_l, hal32, (ers_char_to_u32_valid c_l).1⟩
      iapply (lval_cast_transmute_patterned_to_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) NoErrPost ci.tid
        th u32IntTy [(0xD800, 0xE000), (0x110000, 0x100000000)] mR0 _ _ ?_) $$ [Hsim₁ Hcont_l Hk'']
      iintro ⟨Hsim₁', Hcont_l', Hk'''⟩
      irevert Hsim₁'; dsimp only [List.nil_append]; iintro Hsim₁'
      iapply (ers_evalOperandRange_checkPatOp_pending_sound hrwf.base hstab
        [(v_l, .scalar .Char, mv_l, ty_l)] fr th hth env₁
        hs_l_p hrhs hs_nf hpat_r (checkOperandAstWf_to_fd hrhs_wf) hR hvR0) $$ Hsim₁' Hcont_l'
      iintro %env₂ %a_r %mv_r %ty_r %⟨hagr₁₂, _, hsr_r⟩ Hcont_r Hsim₂ #_
      obtain ⟨hmv_r, hty_r⟩ := hsr_r
      let c_r := cast sc.ctx.carrier_char a_r
      iexists (Int.ofNat c_r.toNat), (min ⟨2⟩ (Target.intMaxAlign T))
      isplitr; · ipureintro; exact ⟨hmv_r, hty_r, hal32, (ers_char_to_u32_valid c_r).1⟩
      iexists compare (Int.ofNat c_l.toNat) (Int.ofNat c_r.toNat)
      isplitr; · ipureintro; left; exact ⟨u32IntTy, Int.ofNat c_l.toNat, Int.ofNat c_r.toNat, rfl, rfl, rfl, rfl⟩
      rw [ers_compare_intOfNat_eq]
      exact finishRel (.char c_l) (.char c_r) a_l a_r rfl rfl mv_l ty_l mv_r ty_r
        env₁ env₂ hagr₀₁ hagr₁₂ (compare c_l.toNat c_r.toNat)
        (by cases binop <;> first | exact False.elim hmrel_match | rfl) Hsim₂ Hcont_r Hk'''
  · iframe Hsim Hwp Hk

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.binaryScalar` (wrapping/UB arithmetic, `div`/`rem`
    UB, shifts, bitwise ops, and relational ops across `Bool`/`Int`/`Char`, including BOTH integer
    and `core::cmp::Ordering` destinations for `.Cmp`). -/
theorem evalRval_binaryScalar_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} (env_exec : SymExecEnv sc.ctx)
    {binop : MiniRust.LLBC.BinOp} {lhsOp rhsOp : MiniRust.LLBC.Reg.Operand}
    {v_l v_r : SymVal} {s_l_ty s_r_ty s_out : ScalarTy} {σ_out : SymId}
    {it_l : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_l_ty))}
    {it_r : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff)
      (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_r_ty))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hlhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_l Ω lhsOp v_l (.scalar s_l_ty) Ω₁ it_l)
    (hrhs : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s_l s_r Ω₁ rhsOp v_r (.scalar s_r_ty) Ω₂ it_r)
    (hnotChk : binop ≠ .AddChecked ∧ binop ≠ .SubChecked ∧ binop ≠ .MulChecked ∧ binop ≠ .Offset)
    (hb : s_r ≤ σ_out ∧ σ_out < s₁)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.BinaryOp binop lhsOp rhsOp) destTy = true)
    (hwt : RvalWellTyped ctx.krate ctx.ptrSize (.BinaryOp binop lhsOp rhsOp) destTy (.scalar s_out))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.BinaryOp binop lhsOp rhsOp).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar s_out))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar s_out)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env₁, a_l) ← it_l env_exec
            let (env₂, a_r) ← it_r env₁
            match _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_l_ty a_l,
                  _root_.Aeneas.Sym.carrierToScalarVal? sc.ctx s_r_ty a_r with
            | some sv_l, some sv_r =>
              let sv_out ← _root_.Aeneas.Std.evalIntBinOpITree binop sv_l sv_r
              match _root_.Aeneas.Sym.scalarValToCarrier? sc.ctx s_out sv_out with
              | none => Aeneas.ITree.ub "binaryScalar output mismatch"
              | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
            | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch") Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₂ env_exec env_out ∧
          (pushPendingAnons Ω₂ [.sym σ_out (.scalar s_out)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₂
          [(.sym σ_out (.scalar s_out), .scalar s_out, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have h8 : (Target.ptrSize T).bytesNat = 8 := hrwf.base.hPtrBytes8
  have ⟨hlhs_wf, hrhs_wf⟩ :
      checkOperandAstWf krate fd sc.ctx.aliasFuel lhsOp = true ∧
      checkOperandAstWf krate fd sc.ctx.aliasFuel rhsOp = true := by
    dsimp only [checkRvalAstWf] at hrvWf
    simp only [Bool.and_eq_true] at hrvWf
    exact ⟨hrvWf.1.1, hrvWf.1.2⟩
  have hp8 : 0 < 8 := by decide
  have bib_self : ∀ (mty : IntType) (x : Int), mty.canRepresent x = true → mty.bringInBounds x = x :=
    fun mty x hx => by
      unfold IntType.canRepresent SpecInt.inBounds at hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx; exact hx.2.symm
  cases binop with
  | AddChecked => exact absurd rfl hnotChk.1
  | SubChecked => exact absurd rfl hnotChk.2.1
  | MulChecked => exact absurd rfl hnotChk.2.2.1
  | Offset => exact absurd rfl hnotChk.2.2.2
  | BitAnd | BitOr | BitXor =>
    rcases hwt with ⟨htl, htr, hs_o⟩ | ⟨it, htl, htr, hs_o⟩
    · cases hs_o
      dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
      cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrv; obtain ⟨hchk, hL, hR⟩ := hrv
      have hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
        unfold checkPatOp; rw [htl]; exact hL
      have hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
        unfold checkPatOp; rw [htr]; exact hR
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      obtain rfl : s_l_ty = .Bool := by
        have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl
      obtain rfl : s_r_ty = .Bool := by
        have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl
      cases pop with
      | BoolBitAnd =>
        first
        | (simp only [checkBinOpKind] at hchk; cases hchk; done)
        | exact ers_binaryBoolBit_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
            (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
            hdestTy hdestCompat hL hR hvi (Or.inl ⟨rfl, rfl⟩) Φ Ψ
      | BoolBitOr =>
        first
        | (simp only [checkBinOpKind] at hchk; cases hchk; done)
        | exact ers_binaryBoolBit_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
            (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
            hdestTy hdestCompat hL hR hvi (Or.inr (Or.inl ⟨rfl, rfl⟩)) Φ Ψ
      | BoolXor =>
        first
        | (simp only [checkBinOpKind] at hchk; cases hchk; done)
        | exact ers_binaryBoolBit_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
            (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
            hdestTy hdestCompat hL hR hvi (Or.inr (Or.inr ⟨rfl, rfl⟩)) Φ Ψ
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
    · cases hs_o
      dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
      cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrv; obtain ⟨hchk, hL, hR⟩ := hrv
      have hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
        unfold checkPatOp; rw [htl]; exact hL
      have hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
        unfold checkPatOp; rw [htr]; exact hR
      obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
      obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
      obtain rfl : s_l_ty = .Integer it := by
        have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl
      obtain rfl : s_r_ty = .Integer it := by
        have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl
      have mkBit : ∀ (b_op : MiniRust.LLBC.BinOp) (iop' : IntBinOp)
          (_hop_b : (b_op = .BitAnd ∧ iop' = .BitAnd) ∨
                    (b_op = .BitOr ∧ iop' = .BitOr) ∨ (b_op = .BitXor ∧ iop' = .BitXor))
          (x y : _root_.Aeneas.Std.IntScalar 64 it),
          let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
          match _root_.Aeneas.Std.evalIntBinOp b_op x.toScalarVal y.toScalarVal,
                (GlobalEnv.evalIntBinOp iop' x.val y.val mty).run with
          | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it) ∧ z.intVal? = some (mty.bringInBounds mv)
          | .error .undef, .ret (.error (.Ub _)) => True
          | _, _ => False := fun b_op iop' hop_b x y => by
        obtain ⟨z, mv, hev, hmev, hbib⟩ := ers_specInt_bitBinOp_agrees (T := T) h8 b_op iop' hop_b it x y
        rw [hev, hmev]; dsimp only; rw [hbib]; exact ⟨rfl, rfl⟩
      cases pop with
      | Int iop' =>
        cases iop' with
        | BitAnd =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkBit .BitAnd .BitAnd (Or.inl ⟨rfl, rfl⟩)) Φ Ψ
        | BitOr =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkBit .BitOr .BitOr (Or.inr (Or.inl ⟨rfl, rfl⟩))) Φ Ψ
        | BitXor =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkBit .BitXor .BitXor (Or.inr (Or.inr ⟨rfl, rfl⟩))) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
  | Add mode | Sub mode | Mul mode =>
    obtain ⟨it, htl, htr, hs_o⟩ := hwt
    cases hs_o
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
    cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrv; obtain ⟨hchk, hL, hR⟩ := hrv
    have hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
      unfold checkPatOp; rw [htl]; exact hL
    have hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
      unfold checkPatOp; rw [htr]; exact hR
    obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
    obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
    obtain rfl : s_l_ty = .Integer it := by
      have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl
    obtain rfl : s_r_ty = .Integer it := by
      have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl
    cases mode with
    | Panic => simp only [checkBinOpKind] at hchk; cases hchk
    | Wrap =>
      have mkWrap : ∀ (b_op : MiniRust.LLBC.BinOp) (iop' : IntBinOp)
          (_hw : ∀ x y : _root_.Aeneas.Std.IntScalar 64 it,
            ∃ z mv, _root_.Aeneas.Std.evalIntBinOp b_op x.toScalarVal y.toScalarVal = .ok z.toScalarVal ∧
              (GlobalEnv.evalIntBinOp iop' x.val y.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run = .ret (.ok mv) ∧
              z.val = (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).bringInBounds mv)
          (x y : _root_.Aeneas.Std.IntScalar 64 it),
          let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
          match _root_.Aeneas.Std.evalIntBinOp b_op x.toScalarVal y.toScalarVal,
                (GlobalEnv.evalIntBinOp iop' x.val y.val mty).run with
          | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it) ∧ z.intVal? = some (mty.bringInBounds mv)
          | .error .undef, .ret (.error (.Ub _)) => True
          | _, _ => False := fun b_op iop' hw x y => by
        obtain ⟨z, mv, hev, hmev, hbib⟩ := hw x y; rw [hev, hmev]; dsimp only; rw [hbib]; exact ⟨rfl, rfl⟩
      cases pop with
      | Int iop' =>
        cases iop' with
        | Add =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkWrap (.Add .Wrap) .Add
                (fun x y => _root_.Aeneas.Std.evalIntBinOp_add_wrap_agrees_with_miniRust hp8 it x y)) Φ Ψ
        | Sub =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkWrap (.Sub .Wrap) .Sub
                (fun x y => _root_.Aeneas.Std.evalIntBinOp_sub_wrap_agrees_with_miniRust hp8 it x y)) Φ Ψ
        | Mul =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkWrap (.Mul .Wrap) .Mul
                (fun x y => _root_.Aeneas.Std.evalIntBinOp_mul_wrap_agrees_with_miniRust hp8 it x y)) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
    | UB =>
      have mkUB : ∀ (b_op : MiniRust.LLBC.BinOp) (iop' : IntBinOp)
          (_hco : (b_op, iop') = (.Add .UB, .AddUnchecked) ∨
                  (b_op, iop') = (.Sub .UB, .SubUnchecked) ∨
                  (b_op, iop') = (.Mul .UB, .MulUnchecked))
          (x y : _root_.Aeneas.Std.IntScalar 64 it),
          let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
          match _root_.Aeneas.Std.evalIntBinOp b_op x.toScalarVal y.toScalarVal,
                (GlobalEnv.evalIntBinOp iop' x.val y.val mty).run with
          | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it) ∧ z.intVal? = some (mty.bringInBounds mv)
          | .error .undef, .ret (.error (.Ub _)) => True
          | _, _ => False := fun b_op iop' hco x y => by
        have ha := ers_evalIntBinOp_arith_ub_agrees (T := T) h8 b_op iop' hco it x y
        cases h1 : _root_.Aeneas.Std.evalIntBinOp b_op x.toScalarVal y.toScalarVal <;>
          cases h2 : (GlobalEnv.evalIntBinOp iop' x.val y.val (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run <;>
          simp only [h1, h2] at ha ⊢
        · rename_i e err; cases e <;> cases err <;> exact ha
        · cases ‹_› <;> exact ha
        · exact False.elim ha
        · rename_i res; cases res with
          | error _ => exact False.elim ha
          | ok mv => obtain ⟨hst, hiv, hbib⟩ := ha; rw [hbib] at hiv; exact ⟨hst, hiv⟩
      cases pop with
      | Int iop' =>
        cases iop' with
        | AddUnchecked =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkUB (.Add .UB) .AddUnchecked (Or.inl ⟨rfl, rfl⟩)) Φ Ψ
        | SubUnchecked =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkUB (.Sub .UB) .SubUnchecked (Or.inr (Or.inl ⟨rfl, rfl⟩))) Φ Ψ
        | MulUnchecked =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (mkUB (.Mul .UB) .MulUnchecked (Or.inr (Or.inr ⟨rfl, rfl⟩))) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
  | Div mode | Rem mode =>
    obtain ⟨it, htl, htr, hs_o⟩ := hwt
    cases hs_o
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
    cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrv; obtain ⟨hchk, hL, hR⟩ := hrv
    have hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
      unfold checkPatOp; rw [htl]; exact hL
    have hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
      unfold checkPatOp; rw [htr]; exact hR
    obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
    obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
    obtain rfl : s_l_ty = .Integer it := by
      have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl
    obtain rfl : s_r_ty = .Integer it := by
      have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl
    have divRemAgree : ∀ (isDiv : Bool) (iop' : IntBinOp) (mode' : OverflowMode),
        (iop' = if isDiv then .Div else .Rem) →
        (mode' = .Wrap ∨ mode' = .UB) →
        ∀ x y : _root_.Aeneas.Std.IntScalar 64 it,
          let mty := _root_.Aeneas.Std.IntegerTy.toMiniTy 8 it
          match _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div mode' else .Rem mode') x.toScalarVal y.toScalarVal,
                (GlobalEnv.evalIntBinOp iop' x.val y.val mty).run with
          | .ok z, .ret (.ok mv) => z.scalarTy? = some (.Integer it) ∧ z.intVal? = some (mty.bringInBounds mv)
          | .error .undef, .ret (.error (.Ub _)) => True
          | _, _ => False := fun isDiv iop' mode' hiop hmd x y => by
      subst hiop
      have hrw : _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div mode' else .Rem mode') x.toScalarVal y.toScalarVal =
          _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div .Wrap else .Rem .Wrap) x.toScalarVal y.toScalarVal := by
        rcases hmd with rfl | rfl
        · rfl
        · exact ers_evalIntBinOp_div_rem_ub_eq_wrap isDiv x.toScalarVal y.toScalarVal
      rw [hrw]
      have ha := by
        cases isDiv
        · exact _root_.Aeneas.Std.evalIntBinOp_rem_agrees_with_miniRust hp8 it x y
        · exact _root_.Aeneas.Std.evalIntBinOp_div_agrees_with_miniRust hp8 it x y
      cases h1 : _root_.Aeneas.Std.evalIntBinOp (if isDiv then .Div .Wrap else .Rem .Wrap) x.toScalarVal y.toScalarVal <;>
        cases h2 : (GlobalEnv.evalIntBinOp (if isDiv then .Div else .Rem) x.val y.val
          (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it)).run <;>
        simp only [h1, h2] at ha ⊢
      · rename_i e err; cases e <;> cases err <;> exact ha
      · cases ‹_› <;> exact ha
      · exact False.elim ha
      · rename_i sv res; cases res with
        | error _ => exact False.elim ha
        | ok mv =>
          obtain ⟨hst, hiv⟩ := ha
          obtain ⟨z', _, hzv⟩ := ers_scalarVal_eq_intScalar_of_ty hst hiv
          have hcan : (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 it).canRepresent mv = true := by
            rw [← hzv]; cases it with
            | Unsigned u =>
              rw [← _root_.Aeneas.Std.UIntTy.canRepresent_eq_toMiniTy hp8 u]
              exact _root_.Aeneas.Std.UScalar.canRepresent_val _
            | Signed i =>
              rw [← _root_.Aeneas.Std.IntTy.canRepresent_eq_toMiniTy hp8 i]
              exact _root_.Aeneas.Std.IScalar.canRepresent_val (_root_.Aeneas.Std.IntTy.numBits_64_pos i) _
          rw [bib_self _ mv hcan]; exact ⟨hst, hiv⟩
    cases mode with
    | Panic => simp only [checkBinOpKind] at hchk; cases hchk
    | Wrap =>
      cases pop with
      | Int iop' =>
        cases iop' with
        | Div =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (divRemAgree true .Div .Wrap rfl (Or.inl rfl)) Φ Ψ
        | Rem =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (divRemAgree false .Rem .Wrap rfl (Or.inl rfl)) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
    | UB =>
      cases pop with
      | Int iop' =>
        cases iop' with
        | Div =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (divRemAgree true .Div .UB rfl (Or.inr rfl)) Φ Ψ
        | Rem =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (divRemAgree false .Rem .UB rfl (Or.inr rfl)) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
  | Shl mode | Shr mode =>
    obtain ⟨it_l, it_r, htl, htr, hs_o⟩ := hwt
    cases hs_o
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
    cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrv; obtain ⟨hchk, hL, hR⟩ := hrv
    have hL : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
      unfold checkPatOp; rw [htl]; exact hL
    have hR : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
      unfold checkPatOp; rw [htr]; exact hR
    obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL
    obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR
    obtain rfl : s_l_ty = .Integer it_l := by
      have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl
    obtain rfl : s_r_ty = .Integer it_r := by
      have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl
    cases mode with
    | Panic => simp only [checkBinOpKind] at hchk; cases hchk
    | Wrap =>
      cases pop with
      | Int iop' =>
        cases iop' with
        | Shl =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (fun x y => by
              have hshr : y.toScalarVal.intVal? = some y.val := by cases it_r <;> rfl
              exact ers_evalIntBinOp_shl_agrees_res (T := T) h8 .Wrap (Or.inl rfl) it_l x y.val y.toScalarVal hshr) Φ Ψ
        | Shr =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (fun x y => by
              have hshr : y.toScalarVal.intVal? = some y.val := by cases it_r <;> rfl
              exact ers_evalIntBinOp_shr_agrees_res (T := T) h8 .Wrap (Or.inl rfl) it_l x y.val y.toScalarVal hshr) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
    | UB =>
      cases pop with
      | Int iop' =>
        cases iop' with
        | ShlUnchecked =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (fun x y => by
              have hshr : y.toScalarVal.intVal? = some y.val := by cases it_r <;> rfl
              exact ers_evalIntBinOp_shl_agrees_res (T := T) h8 .UB (Or.inr rfl) it_l x y.val y.toScalarVal hshr) Φ Ψ
        | ShrUnchecked =>
          first
          | (simp only [checkBinOpKind] at hchk; cases hchk; done)
          | exact ers_binaryInt_helper hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin)
              (env_exec := env_exec) hstab h8 fr th hth hs₀ hlhs hrhs hb hlhs_wf hrhs_wf
              hdestTy hdestCompat hL hR hvi (fun x y => by
              have hshr : y.toScalarVal.intVal? = some y.val := by cases it_r <;> rfl
              exact ers_evalIntBinOp_shr_agrees_res (T := T) h8 .UB (Or.inr rfl) it_l x y.val y.toScalarVal hshr) Φ Ψ
        | _ => simp only [checkBinOpKind] at hchk; cases hchk
      | _ => simp only [checkBinOpKind] at hchk; cases hchk
  | Eq | Ne | Lt | Le | Gt | Ge =>
    obtain ⟨s, hs_nf, htl, htr, hs_o⟩ := hwt
    cases hs_o
    have hrv' : _ := hrv
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'; rw [htl, htr] at hrv'
    cases mRval with | BinOp pop mL mR => ?_ | _ => simp at hrv'
    cases pop with
    | Rel mrel =>
      dsimp only at hrv'; simp only [Bool.and_eq_true] at hrv'
      obtain ⟨hchk, hargs⟩ := hrv'
      have hchk' : checkBinOpKind (match s with | .Bool => true | _ => false) _ (.Rel mrel) = true := by
        cases s <;> exact hchk
      have hargs' :
          if s = .Char then
            ∃ u32L u32R l0 r0,
              mL = .UnOp (.Cast (.Transmute u32L)) l0 ∧ mR = .UnOp (.Cast (.Transmute u32R)) r0 ∧
              isU32PolyTy pc.bundle u32L = true ∧ isU32PolyTy pc.bundle u32R = true ∧
              checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true ∧
              checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true
          else
            checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
            checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
        by_cases hch : s = .Char
        · subst hch; simp only [↓reduceIte] at hargs ⊢
          cases mL with | UnOp uL l0 => ?_ | _ => simp at hargs
          cases uL with | Cast cL => ?_ | _ => simp at hargs
          cases cL with | Transmute u32L => ?_ | _ => simp at hargs
          cases mR with | UnOp uR r0 => ?_ | _ => simp at hargs
          cases uR with | Cast cR => ?_ | _ => simp at hargs
          cases cR with | Transmute u32R => ?_ | _ => simp at hargs
          simp only [Bool.and_eq_true] at hargs
          have hL0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true := by
            unfold checkPatOp; rw [htl]; exact hargs.1.2
          have hR0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true := by
            unfold checkPatOp; rw [htr]; exact hargs.2
          exact ⟨u32L, u32R, l0, r0, rfl, rfl, hargs.1.1.1, hargs.1.1.2, hL0, hR0⟩
        · have hbf : (match s with | .Char => true | _ => false) = false := by
            cases s <;> first | exact absurd rfl hch | rfl
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hargs
          have hL0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
            unfold checkPatOp; rw [htl]; exact hargs.1
          have hR0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
            unfold checkPatOp; rw [htr]; exact hargs.2
          rw [if_neg hch]; exact ⟨hL0, hR0⟩
      have ⟨hL0, hR0⟩ : (∃ mL0, OperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL0) ∧
          (∃ mR0, OperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR0) := by
        by_cases hch : s = .Char
        · simp only [hch, ↓reduceIte] at hargs'
          rcases hargs' with ⟨_, _, _, _, _, _, _, _, hL1, hR1⟩
          exact ⟨ers_checkPatOp_has_operandLowers hL1, ers_checkPatOp_has_operandLowers hR1⟩
        · simp only [ite_eq_right_iff] at hargs'
          have hp := hargs' hch
          exact ⟨ers_checkPatOp_has_operandLowers hp.1, ers_checkPatOp_has_operandLowers hp.2⟩
      obtain ⟨_mL0, hL0'⟩ := hL0
      obtain ⟨_mR0, hR0'⟩ := hR0
      obtain rfl : s_l_ty = s := by
        have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0'; rw [htl] at hm; cases hm; rfl
      obtain rfl : s_r_ty = s := by
        have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0'; rw [htr] at hm; cases hm; rfl
      iintro Hsim Hwp Hk
      iapply (ers_binaryRel_binExpr_sound hrwf hstab h8 fr th hth env_exec hs_nf hs₀ hlhs hrhs hb rfl
        hlhs_wf hrhs_wf hdestTy hdestCompat hchk' hargs' hvi Φ Ψ) $$ Hsim Hwp
      iintro %ord %env_out %a_out %hp Hψ Hsim_out #Hvv
      iapply Hk $$ %env_out %a_out %((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).1)
        %((@GlobalEnv.evalRelOp (BasicProvenance Unit) mrel ord).2) [] Hψ Hsim_out Hvv
      ipureintro; exact hp
    | _ => simp [checkBinOpKind] at hrv'
  | Cmp =>
    obtain ⟨s, hs_nf, htl, htr, hs_o⟩ := hwt
    cases hs_o
    have unpackCheckBin : ∀ (binExpr : PolyValueExpr),
        (match binExpr with
         | .BinOp pop l r =>
           checkBinOpKind (match _root_.MiniRust.LLBC.Ty.Scalar s with | .Scalar .Bool => true | _ => false) .Cmp pop &&
           (if (match _root_.MiniRust.LLBC.Ty.Scalar s with | .Scalar .Char => true | _ => false) then
              match pop with
              | .Rel _ =>
                match l, r with
                | .UnOp (.Cast (.Transmute u32L)) l0, .UnOp (.Cast (.Transmute u32R)) r0 =>
                  isU32PolyTy pc.bundle u32L && isU32PolyTy pc.bundle u32R &&
                  (match operandTy lhsOp.erase with
                   | .Pattern _ _ =>
                     match l0 with
                     | .UnOp (.Cast (.Transmute uty)) mOp =>
                       checkTyLowers ctx.krate ctx.ptrSize pc.bundle (.Scalar s) uty &&
                       checkOperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mOp
                     | _ => false
                   | _ => checkOperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0) &&
                  (match operandTy rhsOp.erase with
                   | .Pattern _ _ =>
                     match r0 with
                     | .UnOp (.Cast (.Transmute uty)) mOp =>
                       checkTyLowers ctx.krate ctx.ptrSize pc.bundle (.Scalar s) uty &&
                       checkOperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mOp
                     | _ => false
                   | _ => checkOperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0)
                | _, _ => false
              | _ => false
            else
              (match operandTy lhsOp.erase with
               | .Pattern _ _ =>
                 match l with
                 | .UnOp (.Cast (.Transmute uty)) mOp =>
                   checkTyLowers ctx.krate ctx.ptrSize pc.bundle (.Scalar s) uty &&
                   checkOperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mOp
                 | _ => false
               | _ => checkOperandLowers ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l) &&
              (match operandTy rhsOp.erase with
               | .Pattern _ _ =>
                 match r with
                 | .UnOp (.Cast (.Transmute uty)) mOp =>
                   checkTyLowers ctx.krate ctx.ptrSize pc.bundle (.Scalar s) uty &&
                   checkOperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mOp
                 | _ => false
               | _ => checkOperandLowers ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r))
         | _ => false) = true →
        ∃ mL mR,
          binExpr = .BinOp (.Rel .Cmp) mL mR ∧
          checkBinOpKind (match s with | .Bool => true | _ => false) .Cmp (.Rel .Cmp) = true ∧
          (if s = .Char then
             ∃ u32L u32R l0 r0,
               mL = .UnOp (.Cast (.Transmute u32L)) l0 ∧ mR = .UnOp (.Cast (.Transmute u32R)) r0 ∧
               isU32PolyTy pc.bundle u32L = true ∧ isU32PolyTy pc.bundle u32R = true ∧
               checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true ∧
               checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true
           else
             checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
             checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true) :=
      fun binExpr hb_chk => by
        cases binExpr with | BinOp pop mL mR => ?_ | _ => simp at hb_chk
        cases pop with
        | Rel mrel =>
          cases mrel with
          | Cmp =>
            refine ⟨mL, mR, rfl, by cases s <;> simp [checkBinOpKind], ?_⟩
            by_cases hch : s = .Char
            · subst hch; simp only [checkBinOpKind, Bool.true_and, ↓reduceIte] at hb_chk ⊢
              cases mL with | UnOp uL l0 => ?_ | _ => simp at hb_chk
              cases uL with | Cast cL => ?_ | _ => simp at hb_chk
              cases cL with | Transmute u32L => ?_ | _ => simp at hb_chk
              cases mR with | UnOp uR r0 => ?_ | _ => simp at hb_chk
              cases uR with | Cast cR => ?_ | _ => simp at hb_chk
              cases cR with | Transmute u32R => ?_ | _ => simp at hb_chk
              simp only [Bool.and_eq_true] at hb_chk
              have hL0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true := by
                unfold checkPatOp; rw [htl]; exact hb_chk.1.2
              have hR0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true := by
                unfold checkPatOp; rw [htr]; exact hb_chk.2
              exact ⟨u32L, u32R, l0, r0, rfl, rfl, hb_chk.1.1.1, hb_chk.1.1.2, hL0, hR0⟩
            · have hbf : (match _root_.MiniRust.LLBC.Ty.Scalar s with | .Scalar .Char => true | _ => false) = false := by
                cases s <;> first | exact absurd rfl hch | rfl
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hb_chk
              have hL0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true := by
                unfold checkPatOp; rw [htl]; exact hb_chk.2.1
              have hR0 : checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true := by
                unfold checkPatOp; rw [htr]; exact hb_chk.2.2
              rw [if_neg hch]; exact ⟨hL0, hR0⟩
          | _ => simp [checkBinOpKind] at hb_chk
        | _ => simp [checkBinOpKind] at hb_chk
    have getLR : ∀ {mL mR : PolyValueExpr},
        (if s = .Char then
           ∃ u32L u32R l0 r0,
             mL = .UnOp (.Cast (.Transmute u32L)) l0 ∧ mR = .UnOp (.Cast (.Transmute u32R)) r0 ∧
             isU32PolyTy pc.bundle u32L = true ∧ isU32PolyTy pc.bundle u32R = true ∧
             checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true ∧
             checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true
         else
           checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
           checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true) →
        s_l_ty = s ∧ s_r_ty = s := fun hargs' => by
      by_cases hch : s = .Char
      · simp only [hch, ↓reduceIte] at hargs'
        rcases hargs' with ⟨_, _, _, _, _, _, _, _, hL1, hR1⟩
        obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hL1
        obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hR1
        exact ⟨by have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl,
               by have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl⟩
      · rw [if_neg hch] at hargs'
        obtain ⟨_mL0, hL0⟩ := ers_checkPatOp_has_operandLowers hargs'.1
        obtain ⟨_mR0, hR0⟩ := ers_checkPatOp_has_operandLowers hargs'.2
        exact ⟨by have hm := hrwf.evalOperandRange_scalar_ty hlhs hlhs_wf hL0; rw [htl] at hm; cases hm; rfl,
               by have hm := hrwf.evalOperandRange_scalar_ty hrhs hrhs_wf hR0; rw [htr] at hm; cases hm; rfl⟩
    by_cases hdest_int : ∃ it_d, destTy = .Scalar (.Integer it_d)
    · obtain ⟨it_d, rfl⟩ := hdest_int
      dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv; rw [htl, htr] at hrv
      obtain ⟨mL, mR, rfl, hchk, hargs'⟩ := unpackCheckBin mRval hrv
      obtain ⟨rfl, rfl⟩ := getLR hargs'
      iintro Hsim Hwp Hk
      iapply (ers_binaryRel_binExpr_sound hrwf hstab h8 fr th hth env_exec hs_nf hs₀ hlhs hrhs hb
        (binop := .Cmp) (mrel := .Cmp) rfl
        hlhs_wf hrhs_wf hdestTy hdestCompat hchk hargs' hvi Φ Ψ) $$ Hsim Hwp
      iintro %ord %env_out %a_out %hp Hψ Hsim_out #Hvv
      iapply Hk $$ %env_out %a_out %((@GlobalEnv.evalRelOp (BasicProvenance Unit) .Cmp ord).1)
        %((@GlobalEnv.evalRelOp (BasicProvenance Unit) .Cmp ord).2) [] Hψ Hsim_out Hvv
      ipureintro; exact hp
    · -- `destTy` is `core::cmp::Ordering`: `mRval = .UnOp (.Cast (.Transmute ordTy)) binExpr`
      have hrv' : _ := hrv
      dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'; rw [htl, htr] at hrv'
      have htrans_unpack : ∃ ordTy binExpr,
          mRval = .UnOp (.Cast (.Transmute ordTy)) binExpr ∧
          TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase ordTy ∧
          ∃ mL mR,
            binExpr = .BinOp (.Rel .Cmp) mL mR ∧
            checkBinOpKind (match s with | .Bool => true | _ => false) .Cmp (.Rel .Cmp) = true ∧
            (if s = .Char then
               ∃ u32L u32R l0 r0,
                 mL = .UnOp (.Cast (.Transmute u32L)) l0 ∧ mR = .UnOp (.Cast (.Transmute u32R)) r0 ∧
                 isU32PolyTy pc.bundle u32L = true ∧ isU32PolyTy pc.bundle u32R = true ∧
                 checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase l0 = true ∧
                 checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase r0 = true
             else
               checkPatOp ctx.krate ctx.ptrSize pc.bundle lhsOp.erase mL = true ∧
               checkPatOp ctx.krate ctx.ptrSize pc.bundle rhsOp.erase mR = true) := by
        cases destTy with
        | Scalar sc_d =>
          cases sc_d with
          | Integer it_d => exact False.elim (hdest_int ⟨it_d, rfl⟩)
          | Bool | Char | Float _ =>
            dsimp only [MiniRust.LLBC.Reg.Ty.erase, eraseTy] at hrv'
            cases mRval with | UnOp u binExpr => ?_ | _ => simp at hrv'
            cases u with | Cast c => ?_ | _ => simp at hrv'
            cases c with | Transmute ordTy => ?_ | _ => simp at hrv'
            simp only [Bool.and_eq_true] at hrv'
            exact ⟨ordTy, binExpr, rfl, hrv'.1, unpackCheckBin binExpr hrv'.2⟩
        | Array _ _ | Slice _ | Adt _ | Ref _ _ _ | RawPtr _ _ | FnDef _
        | FnPtr _ _ _ _ _ _ _ | DynTrait _ _ _ _ | Pattern _ _ | Never | TypeVar _
        | TraitType _ _ _ | PtrMetadata _ | Error _ =>
          dsimp only [MiniRust.LLBC.Reg.Ty.erase, eraseTy] at hrv'
          cases mRval with | UnOp u binExpr => ?_ | _ => simp at hrv'
          cases u with | Cast c => ?_ | _ => simp at hrv'
          cases c with | Transmute ordTy => ?_ | _ => simp at hrv'
          simp only [Bool.and_eq_true] at hrv'
          exact ⟨ordTy, binExpr, rfl, hrv'.1, unpackCheckBin binExpr hrv'.2⟩
      obtain ⟨ordTy, binExpr, rfl, hty_ord, mL, mR, rfl, hchk, hargs'⟩ := htrans_unpack
      obtain ⟨rfl, rfl⟩ := getLR hargs'
      obtain ⟨_mBin, targetTy, hres_ord, _hv_bin, _⟩ := ers_valueInst_transmute_inv hvi
      iintro Hsim Hwp Hk
      iapply (lval_valueInst_unOp_cast_transmute ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid th hvi hres_ord Φ _ ?_) $$ [Hsim Hwp Hk]
      · intro mmBin hv_bin'; iintro ⟨Hsim', Hwp', Hk'⟩
        iapply (ers_binaryRel_binExpr_sound hrwf hstab h8 fr th hth env_exec hs_nf hs₀ hlhs hrhs hb
          (binop := .Cmp) (mrel := .Cmp) rfl
          hlhs_wf hrhs_wf hdestTy hdestCompat hchk hargs' hv_bin' _ Ψ) $$ Hsim' Hwp'
        iintro %ord %env_out %a_out %hp Hψ Hsim_i8 #_
        obtain ⟨oldAl, newAl, sz, bytes, raw_val, hlay_old, hlay_new, henc, hdec, hvv_d, hretype⟩ :=
          hrwf.orderingTransmute_ok_p2 (ci := ci) (TermPost := TermPost) (extPin := extPin)
            ord hstab hrvWf hrv hty_ord hres_ord hdestTy
        icases hvv_d $$ [] with ⟨#Hvv_ord, _⟩
        iexists oldAl, newAl, sz, bytes, raw_val, iprop(emp)
        isplitr
        · ipureintro
          refine ⟨hlay_old, hlay_new, henc, hdec, ?_⟩
          iintro _; icases hvv_d $$ [] with ⟨_, Hderef⟩; iexact Hderef
        isplitr; · iexact Hvv_ord
        isplitr; · itrivial
        iintro ⟨#Hvv_ord', _⟩
        ihave Hsim_ord := hretype fr Ω₂ env_out σ_out $$ Hsim_i8
        iapply Hk' $$ %env_out %a_out %raw_val %targetTy [] Hψ Hsim_ord Hvv_ord'
        ipureintro; exact hp
      · iframe Hsim Hwp Hk

end BinaryScalarRvalSound

/-! ## Section 2: Discriminants, Lengths, `Repeat`, & Unified 23-Constructor `evalRvalRange_sound` -/

section DiscriminantLenRepeatAndUnified

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

private theorem ers_lval_pack3 {P₁ P₂ P₃ G : IProp GF}
    (h : iprop(P₁ ∗ P₂ ∗ P₃) ⊢@{IProp GF} G) :
    ⊢@{IProp GF} P₁ -∗ P₂ -∗ P₃ -∗ G := by
  iintro H1 H2 H3; iapply h; iframe H1 H2 H3

private theorem ers_resolveConstInt_of_constNatVal {tcbKrate : TcbCrate} {bundle : PolyBundle} {ptrSize : Nat}
    {env : MonoEnv} {c : MiniRust.LLBC.Reg.ConstExpr} {mCnt : PolyConst} {len : Nat} {n' : Int}
    (hcnt : _root_.Aeneas.Sym.constNatVal? c = some len)
    (hlow : ConstLowers tcbKrate ptrSize bundle c.erase mCnt)
    (hres : resolveConstInt? T bundle env mCnt = .ok n') :
    n' = Int.ofNat len := by
  rcases c with ⟨ck, cty⟩
  cases ck with
  | Integer iv =>
    have hlow' : checkConstLowersAux tcbKrate ptrSize bundle { kind := .Integer iv, ty := cty.erase } mCnt 64 = true := hlow
    unfold checkConstLowersAux at hlow'; dsimp only at hlow'
    cases mCnt <;> simp at hlow'
    have hiv : iv.value = Int.ofNat len := by
      unfold _root_.Aeneas.Sym.constNatVal? _root_.Aeneas.Sym.constIntVal? at hcnt
      cases hv : iv.value <;> simp [hv] at hcnt; rw [hcnt]
    unfold resolveConstInt? at hres; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
    rw [← hres, ← hlow'.1, hiv]
  | Char ch =>
    have hlow' : checkConstLowersAux tcbKrate ptrSize bundle { kind := .Char ch, ty := cty.erase } mCnt 64 = true := hlow
    unfold checkConstLowersAux at hlow'; dsimp only at hlow'
    cases mCnt <;> simp at hlow'
    have hch : (ch.val.toNat : Int) = Int.ofNat len := by
      unfold _root_.Aeneas.Sym.constNatVal? _root_.Aeneas.Sym.constIntVal? at hcnt
      simp at hcnt; rw [← hcnt]; rfl
    unfold resolveConstInt? at hres; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
    rw [← hres, ← hlow'.1, hch]
  | Bool _ =>
    simp [_root_.Aeneas.Sym.constNatVal?, _root_.Aeneas.Sym.constIntVal?] at hcnt
  | Cast inner =>
    have hlow' : checkConstLowersAux tcbKrate ptrSize bundle { kind := .Cast inner.erase, ty := cty.erase } mCnt 64 = true := hlow
    unfold checkConstLowersAux at hlow'; dsimp only at hlow'
    cases mCnt <;> simp at hlow'
    unfold resolveConstInt? at hres; simp at hres
  | _ =>
    simp [_root_.Aeneas.Sym.constNatVal?, _root_.Aeneas.Sym.constIntVal?] at hcnt

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ers_valueListInst_length {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem} {tbl : MonoTables} :
    ∀ {mOps : List PolyValueExpr} {mElems : List ValueExpr},
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv mOps mElems → mOps.length = mElems.length
  | _, _, .nil => rfl
  | _, _, .cons _ _ _ _ _ hrest => by simp [ers_valueListInst_length hrest]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ers_valueListInst_getElem? {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem} {tbl : MonoTables} :
    ∀ {mOps : List PolyValueExpr} {mElems : List ValueExpr} {k : Nat} {e : PolyValueExpr} {m : ValueExpr},
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv mOps mElems →
      mOps[k]? = some e → mElems[k]? = some m →
      ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv e m
  | _, _, 0, _, _, .cons _ _ _ _ hv _, h1, h2 => by
    simp at h1 h2; subst h1 h2; exact hv
  | _, _, k + 1, _, _, .cons _ _ _ _ _ hrest, h1, h2 =>
    ers_valueListInst_getElem? hrest h1 h2

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
private theorem ers_valueListInst_replicate {sem : SemCtx T GF pc} {κ : InstCtx T GF pc sem} {tbl : MonoTables}
    {mv : PolyValueExpr} {mVal : ValueExpr}
    (hvi : ValueInst T pc.bundle pc.env.prog tbl κ.monoEnv mv mVal) :
    ∀ n : Nat,
      ValueListInst T pc.bundle pc.env.prog tbl κ.monoEnv
        (List.replicate n mv) (List.replicate n mVal)
  | 0 => .nil
  | n + 1 => .cons mv (List.replicate n mv) mVal (List.replicate n mVal)
      hvi (ers_valueListInst_replicate hvi n)

private theorem ers_discriminant_lowers_inv {tcbKrate : TcbCrate} {bundle : PolyBundle} {ptrSize sc_aliasFuel : Nat}
    {pl : MiniRust.LLBC.Reg.Place} {it : IntegerTy} {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr}
    (hdestTy : RvalDestTyMatches krate sc_aliasFuel destTy (.scalar (.Integer it)))
    (hrv : RvalueLowers tcbKrate ptrSize bundle ((MiniRust.LLBC.Reg.Rvalue.Discriminant pl).erase) destTy.erase mRval) :
    ∃ (mp : PolyPlaceExpr) (ptId : PolyTyId) (isBare : Bool),
      PlaceLowers tcbKrate ptrSize bundle pl.erase mp ∧
      TyLowers tcbKrate ptrSize bundle pl.ty.erase ptId ∧
      (if isBare then
         mRval = .GetDiscriminant mp (some ptId) ∧ ∀ it_d, destTy ≠ .Scalar (.Integer it_d)
       else
         mRval = .UnOp (.Cast (.IntToInt (integerTyToMini ptrSize it)))
           (.GetDiscriminant mp (some ptId))) := by
  have hnotPat : ∀ base pat, destTy ≠ .Pattern base pat := fun base pat heq => by
    subst heq; exact ers_rvalDestTyMatches_pattern_scalar_false hdestTy
  have hrv' := hrv
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'
  by_cases hInt : ∃ it_d, destTy = .Scalar (.Integer it_d)
  · obtain ⟨it_d, rfl⟩ := hInt
    obtain rfl : it_d = it := ers_rvalDestTyMatches_int_inv hdestTy
    simp only [MiniRust.LLBC.Reg.Ty.erase, eraseTy, unwrapPatternTy] at hrv'
    cases mRval with | UnOp u disc => ?_ | _ => simp at hrv'
    cases u with | Cast c => ?_ | _ => simp at hrv'
    cases c with | IntToInt mit => ?_ | _ => simp at hrv'
    cases disc with | GetDiscriminant mp pt? => ?_ | _ => simp at hrv'
    cases pt? with | none => simp at hrv' | some ptId => ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at hrv'
    obtain ⟨rfl, hpl, hpt⟩ := hrv'
    exact ⟨mp, ptId, false, hpl, hpt, rfl⟩
  · cases destTy with
    | Pattern base pat => exact False.elim (hnotPat base pat rfl)
    | Scalar s =>
      cases s with
      | Integer it_d => exact False.elim (hInt ⟨it_d, rfl⟩)
      | Bool | Char | Float _ =>
        dsimp only [MiniRust.LLBC.Reg.Ty.erase, eraseTy, unwrapPatternTy] at hrv'
        cases mRval with | GetDiscriminant mp pt? => ?_ | _ => simp at hrv'
        cases pt? with | none => simp at hrv' | some ptId => ?_
        simp only [Bool.and_eq_true] at hrv'
        exact ⟨mp, ptId, true, hrv'.1, hrv'.2, rfl, fun it_d heq => hInt ⟨it_d, heq⟩⟩
    | Array _ _ | Slice _ | Adt _ | Ref _ _ _ | RawPtr _ _ | FnDef _
    | FnPtr _ _ _ _ _ _ _ | DynTrait _ _ _ _ | Never | TypeVar _
    | TraitType _ _ _ | PtrMetadata _ | Error _ =>
      dsimp only [MiniRust.LLBC.Reg.Ty.erase, eraseTy, unwrapPatternTy] at hrv'
      cases mRval with | GetDiscriminant mp pt? => ?_ | _ => simp at hrv'
      cases pt? with | none => simp at hrv' | some ptId => ?_
      simp only [Bool.and_eq_true] at hrv'
      exact ⟨mp, ptId, true, hrv'.1, hrv'.2, rfl, fun it_d heq => hInt ⟨it_d, heq⟩⟩

private theorem ers_discriminantConcrete_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
    {fs : List SymVal} {adtTy : SymTy} {it : IntegerTy}
    {a_d : sc.ctx.carrier (.scalar (.Integer it))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hs₁_out : (pushPendingAnons Ω₁ [.int it disc]).freshSym ≤ s₁)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy)
    (hval : intToIntegerCarrier? sc.ctx it disc = some a_d)
    {destTy : MiniRust.LLBC.Reg.Ty} {mp : PolyPlaceExpr} {ptId : PolyTyId} {isBare : Bool}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hpl_l : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mp)
    (hty_pt : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId)
    (hnotBare : isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d))
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (mmDisc : ValueExpr)
    (hv_d : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.GetDiscriminant mp (some ptId)) mmDisc)
    (Φ_d : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (env₁, a_d)) Ψ -∗
      (∀ env_out mv_out ty_out,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.int it disc]).freshSym ≤ s₁ ∧
          ((isBare = true → ty_out = .Int (integerTyToMini 8 it) ∧ mv_out = .Int disc) ∧
           (isBare = false → ∃ d_raw, mv_out = .Int d_raw ∧
             (integerTyToMini 8 it).bringInBounds d_raw = disc))⌝ -∗
        Ψ (env_out, a_d) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.int it disc, .scalar (.Integer it), .Int disc, .Int (integerTyToMini 8 it))] env_out extHook -∗
        val_valid T pc.env (.Int disc) (.Int (integerTyToMini 8 it)) -∗
        Φ_d mv_out ty_out) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDisc Φ_d := by
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  cases hv_d with
  | getDiscriminant _ _ mPlace hpl_i hex =>
    obtain ⟨variants, dt, d_m, sz, al, hres_pt⟩ :
        ∃ variants dt d_m sz al, resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId =
          .ok (.Enum variants dt d_m sz al) := by
      rcases hex with hnone | ⟨_ptId, vs, dt, dm, sz, al, hsome, hEnum⟩
      · cases hnone
      · cases hsome; exact ⟨vs, dt, dm, sz, al, hEnum⟩
    iintro Hsim Hwp Hk
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    iapply (ers_LValWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (lval_getDiscriminant_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) th mPlace
      (fun mv mty => iprop(LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ_d mv mty)))
      iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) (fun env₁ =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost (pure (env₁, a_d)) Ψ) ∗
        (∀ env_out mv_out ty_out,
          ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
            (pushPendingAnons Ω₁ [.int it disc]).freshSym ≤ s₁ ∧
            ((isBare = true → ty_out = .Int (integerTyToMini 8 it) ∧ mv_out = .Int disc) ∧
             (isBare = false → ∃ d_raw, mv_out = .Int d_raw ∧
               (integerTyToMini 8 it).bringInBounds d_raw = disc))⌝ -∗
          Ψ (env_out, a_d) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.int it disc, .scalar (.Integer it), .Int disc, .Int (integerTyToMini 8 it))] env_out extHook -∗
          val_valid T pc.env (.Int disc) (.Int (integerTyToMini 8 it)) -∗
          Φ_d mv_out ty_out)) ?_) $$ [Hsim Hwp Hk]
    iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    have hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hrvWf).1).1
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpl_i _ _)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
    iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _)
    imod Hwp₁ with Hψ
    ihave Hfoc := hrwf.discriminantConcrete_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy t tyId vid disc fs
      adtTy it a_d destTy isBare hstab hplWf hrvWf hnotBare
      hbounds hres hread hval hty_pt hres_pt hdestTy hdestCompat $$ HsimF
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
    iintro ⟨%dq, %d, %data, %⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2, hbare_dt, hcast_d⟩, Hpts, Hinb, Hclose⟩
    iexists variants, dt, d_m, sz, al, dq, d, data
    isplitr
    · ipureintro; exact ⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2⟩
    isplitl [Hpts]
    · iexact Hpts
    isplitl [Hinb]
    · iexact Hinb
    iintro Hpts'
    ihave Hcl := Hclose $$ Hpts'
    iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
    iintro ⟨Hsim_out, #Hvv⟩
    have hcast_eq : (if isBare then d else (integerTyToMini 8 it).bringInBounds d) = disc := hcast_d
    irevert Hsim_out; rw [hcast_eq]; iintro Hsim_out
    ihave #Hvv' : val_valid T pc.env (.Int disc) (.Int (integerTyToMini 8 it)) $$ []
    · rw [← hcast_eq]; iexact Hvv
    iapply Hk' $$ %env₁ %(.Int d) %(.Int dt) [] Hψ Hsim_out Hvv'
    ipureintro
    refine ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out, ?_, ?_⟩
    · intro hb; simp only [hb, ↓reduceIte] at hbare_dt hcast_d
      exact ⟨congrArg _root_.MiniRust.Ty.Int (hbare_dt hb), congrArg MrValue.Int hcast_d⟩
    · intro hnb; exact ⟨d, rfl, by simp [hnb] at hcast_d; exact hcast_d⟩
  | getDiscriminantNonEnum _ _ mPt mPlace _hpl_i hres_pt hnotEnum =>
    iintro Hsim Hwp Hk
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
    ihave Hupd := evalPlace_pending_itree_lupd hrwf.base hstab [] fr env_exec hs₀ hexpr _ $$ HsimP Hwp
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
    iintro ⟨%env₁, %⟨hagr₀₁, _⟩, Hwp₁, HsimP₁⟩
    ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extHook).mp $$ HsimP₁
    irevert Hwp₁; rw [wpWith_pure]; iintro Hwp₁
    iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    imod Hwp₁ with Hψ; imodintro
    ihave Hne := hrwf.discriminantConcrete_nonEnum_p2 fr Ω₁ env₁ pl sp t tyId vid disc fs adtTy it a_d
      destTy isBare hstab hrvWf hbounds hres hread hval hty_pt hres_pt hnotEnum hdestTy $$ Hsim₁
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hne
    iintro ⟨%⟨hb_u8, hc_0⟩, Hsim_out, #Hvv⟩
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        (Φ := fun mv ty => iprop(⌜mv = .Int 0 ∧ ty = .Int _root_.LLBC.u8IntTy⌝)))
      $$ [Hψ Hsim_out Hk] []
    · iintro %mv %ty_mr %⟨rfl, rfl⟩
      irevert Hsim_out; rw [hc_0]; iintro Hsim_out
      ihave #Hvv' : val_valid T pc.env (.Int disc) (.Int (integerTyToMini 8 it)) $$ []
      · rw [← hc_0]; iexact Hvv
      iapply Hk $$ %env₁ %(.Int 0) %(.Int _root_.LLBC.u8IntTy) [] Hψ Hsim_out Hvv'
      ipureintro
      refine ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out, ?_, ?_⟩
      · intro hb
        obtain rfl := hb_u8 hb
        simp only [hb, ↓reduceIte] at hc_0
        exact ⟨by simp [integerTyToMini, hptr8, _root_.LLBC.u8IntTy], by rw [← hc_0]⟩
      · intro hnb; exact ⟨0, rfl, by simp [hnb] at hc_0; exact hc_0⟩
    · iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th 0 (.Int _root_.LLBC.u8IntTy))

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.discriminantConcrete` (`[P1-ERS-1]`, `[P1-ERS-2]`). -/
theorem evalRval_discriminantConcrete_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
    {fs : List SymVal} {adtTy : SymTy} {it : IntegerTy}
    {a_d : sc.ctx.carrier (.scalar (.Integer it))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t (.variant tyId vid disc fs) adtTy)
    (hval : intToIntegerCarrier? sc.ctx it disc = some a_d)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Discriminant pl).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (do let env₁ ← it_pl env_exec; pure (env₁, a_d)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.int it disc]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.int it disc, .scalar (.Integer it), mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.discriminantConcrete hexpr hbounds hres hread hval)
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  obtain ⟨mp, ptId, isBare, hpl_l, hty_pt, hm_shape⟩ := ers_discriminant_lowers_inv hdestTy hrv
  cases isBare
  · dsimp only [ite_false] at hm_shape; subst hm_shape
    iintro Hsim Hwp Hk
    iapply (lval_valueInst_unOp_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi Φ _ ?_) $$ [Hsim Hwp Hk]
    · intro mmDisc hv_d; iintro ⟨Hsim', Hwp', Hk'⟩
      iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (ers_discriminantConcrete_step hrwf hstab fr th hth env_exec hs₀ hs₁_out hexpr
        hbounds hres hread hval hrvWf hpl_l hty_pt
        (fun hb => by simp [hb] at hm_shape; exact hm_shape.2)
        hdestTy hdestCompat mmDisc hv_d _ Ψ) $$ Hsim' Hwp'
      iintro %env_out %mv_out %ty_out %⟨hagr, hs₁_l, _, hcb⟩ Hψ Hsim_out #Hvv
      obtain ⟨d_raw, rfl, hd_eq⟩ := hcb rfl
      iexists d_raw
      isplitr
      · ipureintro; rfl
      rw [← hptr8] at hd_eq ⊢
      rw [hd_eq]
      iintro Htr
      iapply Hk' $$ %env_out %a_d %(.Int disc) %(.Int (integerTyToMini ctx.ptrSize it)) [] Hψ Hsim_out Hvv
      ipureintro; exact ⟨hagr, hs₁_l⟩
    · iframe Hsim Hwp Hk
  · dsimp only [ite_true] at hm_shape; obtain ⟨rfl, _⟩ := hm_shape
    iintro Hsim Hwp Hk
    iapply (ers_discriminantConcrete_step hrwf hstab fr th hth env_exec hs₀ hs₁_out hexpr
      hbounds hres hread hval hrvWf hpl_l hty_pt
      (fun _ => hm_shape.2)
      hdestTy hdestCompat mmRval hvi Φ Ψ) $$ Hsim Hwp
    iintro %env_out %mv_out %ty_out %⟨hagr, hs₁_l, hcb, _⟩ Hψ Hsim_out #Hvv
    obtain ⟨rfl, rfl⟩ := hcb rfl
    iapply Hk $$ %env_out %a_d %(.Int disc) %(.Int (integerTyToMini 8 it)) [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨hagr, hs₁_l⟩

private theorem ers_discriminantSym_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v : SymVal} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {it : IntegerTy} {σ_d : SymId}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hs₁_out : (pushPendingAnons Ω₁ [.sym σ_d (.scalar (.Integer it))]).freshSym ≤ s₁)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs))
    (hsym : v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs))
    (hfresh : Ω₁.SymFresh σ_d)
    {destTy : MiniRust.LLBC.Reg.Ty} {mp : PolyPlaceExpr} {ptId : PolyTyId} {isBare : Bool}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hpl_l : PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mp)
    (hty_pt : TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase ptId)
    (hnotBare : isBare = true → ∀ it_d, destTy ≠ .Scalar (.Integer it_d))
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (mmDisc : ValueExpr)
    (hv_d : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv (.GetDiscriminant mp (some ptId)) mmDisc)
    (Φ_d : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match env₁.vals σ (.adt id rs ts cs trs) with
            | none => Aeneas.ITree.ub "missing sym enum"
            | some a_enum =>
              match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
              | none => Aeneas.ITree.ub "invalid enum variant"
              | some (_vid, disc, _) =>
                match intToIntegerCarrier? sc.ctx it disc with
                | none => Aeneas.ITree.ub "invalid discriminant scalar"
                | some a_d => pure (env₁.insertVal σ_d (.scalar (.Integer it)) a_d, a_d)) Ψ -∗
      (∀ env_out a_out mv_out ty_out mv_p ty_p,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.sym σ_d (.scalar (.Integer it))]).freshSym ≤ s₁ ∧
          ty_p = .Int (integerTyToMini 8 it) ∧
          ((isBare = true → ty_out = ty_p ∧ mv_out = mv_p) ∧
           (isBare = false → ∃ d_raw, mv_out = .Int d_raw ∧
             mv_p = .Int ((integerTyToMini 8 it).bringInBounds d_raw)))⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it), mv_p, ty_p)] env_out extHook -∗
        val_valid T pc.env mv_p ty_p -∗
        Φ_d mv_out ty_out) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmDisc Φ_d := by
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  cases hv_d with
  | getDiscriminant _ _ mPlace hpl_i hex =>
    obtain ⟨variants, dt, d_m, sz, al, hres_pt⟩ :
        ∃ variants dt d_m sz al, resolvePolyTy? T pc.bundle ctx.κ.monoEnv ptId =
          .ok (.Enum variants dt d_m sz al) := by
      rcases hex with hnone | ⟨_ptId, vs, dt, dm, sz, al, hsome, hEnum⟩
      · cases hnone
      · cases hsome; exact ⟨vs, dt, dm, sz, al, hEnum⟩
    iintro Hsim Hwp Hk
    icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    iapply (ers_LValWP_lupd1_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (lval_getDiscriminant_live ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      (F₁ := ci.entryMask) (F₂ := ci.entryMask) th mPlace
      (fun mv mty => iprop(LUpd1 ctx.κ ci.γt ci.γf ⊤ ci.entryMask (Φ_d mv mty)))
      iprop(CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook ∗
        wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it_pl env_exec) (fun env₁ =>
          wpWith (sc.MSpecs ci.γt) ⊤ TermPost
            (match env₁.vals σ (.adt id rs ts cs trs) with
             | none => Aeneas.ITree.ub "missing sym enum"
             | some a_enum =>
               match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
               | none => Aeneas.ITree.ub "invalid enum variant"
               | some (_vid, disc, _) =>
                 match intToIntegerCarrier? sc.ctx it disc with
                 | none => Aeneas.ITree.ub "invalid discriminant scalar"
                 | some a_d => pure (env₁.insertVal σ_d (.scalar (.Integer it)) a_d, a_d)) Ψ) ∗
        (∀ env_out a_out mv_out ty_out mv_p ty_p,
          ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
            (pushPendingAnons Ω₁ [.sym σ_d (.scalar (.Integer it))]).freshSym ≤ s₁ ∧
            ty_p = .Int (integerTyToMini 8 it) ∧
            ((isBare = true → ty_out = ty_p ∧ mv_out = mv_p) ∧
             (isBare = false → ∃ d_raw, mv_out = .Int d_raw ∧
               mv_p = .Int ((integerTyToMini 8 it).bringInBounds d_raw)))⌝ -∗
          Ψ (env_out, a_out) -∗
          CharonSimInvPending sc ci TermPost extPin fr Ω₁
            [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it), mv_p, ty_p)] env_out extHook -∗
          val_valid T pc.env mv_p ty_p -∗
          Φ_d mv_out ty_out)) ?_) $$ [Hsim Hwp Hk]
    iintro ⟨Hsim', Hwp', Hk'⟩
    subst hth
    have hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true :=
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hrvWf).1).1
    iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpl_i _ _)
      $$ Hsim' Hwp'
    iintro %env₁ %p_sub %subTy %hagr₀₁ Hwp₁ HsimF
    cases henv_σ : env₁.vals σ (.adt id rs ts cs trs) with
    | none =>
      irevert Hwp₁; rw [henv_σ]; iintro Hwp₁
      iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym enum" _
        (E := ⊤) (F := ci.entryMask) (P := _))
      iexact Hwp₁
    | some a_enum =>
      cases hunp : sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
      | none =>
        irevert Hwp₁; rw [henv_σ, hunp]; iintro Hwp₁
        iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "invalid enum variant" _
          (E := ⊤) (F := ci.entryMask) (P := _))
        iexact Hwp₁
      | some vdp =>
        rcases vdp with ⟨vid, disc, payload⟩
        cases hint_d : intToIntegerCarrier? sc.ctx it disc with
        | none =>
          irevert Hwp₁; rw [henv_σ, hunp, hint_d]; iintro Hwp₁
          iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "invalid discriminant scalar" _
            (E := ⊤) (F := ci.entryMask) (P := _))
          iexact Hwp₁
        | some a_d =>
          irevert Hwp₁; rw [henv_σ, hunp, hint_d, wpWith_pure]; iintro Hwp₁
          iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _)
          imod Hwp₁ with Hψ
          ihave Hfoc := hrwf.discriminantSym_focus_p2 fr Ω₁ env₁ pl sp p_sub subTy t v σ id rs ts cs trs
            it σ_d a_enum vid disc a_d destTy isBare hstab hplWf hrvWf hnotBare
            hbounds hres hread hsym hfresh henv_σ hunp hint_d hty_pt hres_pt hdestTy hdestCompat $$ HsimF
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hfoc
          iintro ⟨%dq, %d, %data, %⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2, hbare_dt, hcast_d, _hrel_d⟩,
            Hpts, Hinb, Hclose⟩
          iexists variants, dt, d_m, sz, al, dq, d, data
          isplitr
          · ipureintro; exact ⟨rfl, hwf_e, hsz_b, hp_b1, hp_b2⟩
          isplitl [Hpts]
          · iexact Hpts
          isplitl [Hinb]
          · iexact Hinb
          iintro Hpts'
          ihave Hcl := Hclose $$ Hpts'
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hψ Hk'] Hcl
          iintro ⟨Hsim_out, #Hvv⟩
          have hagr_tot : SymEnvValsAgreeSymOn Ω₁ env_exec (env₁.insertVal σ_d (.scalar (.Integer it)) a_d) :=
            SymEnvValsAgreeSymOn_trans_sub (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
              (SymEnvValsAgreeSymOn_insertVal_fresh env₁ _ a_d hfresh) (fun _ h => h)
          iapply Hk' $$ %(env₁.insertVal σ_d (.scalar (.Integer it)) a_d) %a_d %(.Int d) %(.Int dt)
            %(.Int (if isBare then d else (integerTyToMini 8 it).bringInBounds d))
            %(.Int (integerTyToMini 8 it)) [] Hψ Hsim_out Hvv
          ipureintro
          refine ⟨hagr_tot, hs₁_out, rfl, ?_, ?_⟩
          · intro hb'; simp only [hb', ↓reduceIte]
            exact ⟨congrArg _root_.MiniRust.Ty.Int (hbare_dt hb'), rfl⟩
          · intro hnb; exact ⟨d, rfl, by simp [hnb]⟩
  | getDiscriminantNonEnum _ _ mPt mPlace _hpl_i hres_pt hnotEnum =>
    iintro Hsim Hwp Hk
    icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
    ihave Hupd := evalPlace_pending_itree_lupd hrwf.base hstab [] fr env_exec hs₀ hexpr _ $$ HsimP Hwp
    iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
    iintro ⟨%env₁, %⟨hagr₀₁, _⟩, Hwp₁, HsimP₁⟩
    ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extHook).mp $$ HsimP₁
    cases henv_σ : env₁.vals σ (.adt id rs ts cs trs) with
    | none =>
      irevert Hwp₁; dsimp only; iintro Hwp₁
      iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      ihave Hfalse := ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "missing sym enum" _ $$ Hwp₁
      imod Hfalse with %hf; exact False.elim hf
    | some a_enum =>
      cases hunp : sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
      | none =>
        irevert Hwp₁; dsimp only; iintro Hwp₁
        iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        ihave Hfalse := ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "invalid enum variant" _ $$ Hwp₁
        imod Hfalse with %hf; exact False.elim hf
      | some vdp =>
        rcases vdp with ⟨vid, disc, payload⟩
        cases hint_d : intToIntegerCarrier? sc.ctx it disc with
        | none =>
          irevert Hwp₁; dsimp only; iintro Hwp₁
          iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
          ihave Hfalse := ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "invalid discriminant scalar" _ $$ Hwp₁
          imod Hfalse with %hf; exact False.elim hf
        | some a_d =>
          irevert Hwp₁; dsimp only; rw [wpWith_pure]; iintro Hwp₁
          iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
          imod Hwp₁ with Hψ; imodintro
          ihave Hne := hrwf.discriminantSym_nonEnum_p2 fr Ω₁ env₁ pl sp t v σ id rs ts cs trs it σ_d
            a_enum vid disc a_d destTy isBare hstab hrvWf hbounds hres hread hsym hfresh
            henv_σ hunp hint_d hty_pt hres_pt hnotEnum hdestTy $$ Hsim₁
          iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hne
          iintro ⟨%⟨hb_u8, _hc_0, _hrel_d⟩, Hsim_out, #Hvv⟩
          iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              (Φ := fun mv ty => iprop(⌜mv = .Int 0 ∧ ty = .Int _root_.LLBC.u8IntTy⌝)))
            $$ [Hψ Hsim_out Hk] []
          · iintro %mv %ty_mr %⟨rfl, rfl⟩
            have hagr_tot : SymEnvValsAgreeSymOn Ω₁ env_exec (env₁.insertVal σ_d (.scalar (.Integer it)) a_d) :=
              SymEnvValsAgreeSymOn_trans_sub (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
                (SymEnvValsAgreeSymOn_insertVal_fresh env₁ _ a_d hfresh) (fun _ h => h)
            iapply Hk $$ %(env₁.insertVal σ_d (.scalar (.Integer it)) a_d) %a_d %(.Int 0) %(.Int _root_.LLBC.u8IntTy)
              %(.Int (if isBare then 0 else (integerTyToMini 8 it).bringInBounds 0))
              %(.Int (integerTyToMini 8 it)) [] Hψ Hsim_out Hvv
            ipureintro
            refine ⟨hagr_tot, hs₁_out, rfl, ?_, ?_⟩
            · intro hb'; obtain rfl := hb_u8 hb'; simp only [hb', ↓reduceIte]
              exact ⟨by simp [integerTyToMini, hptr8, _root_.LLBC.u8IntTy], rfl⟩
            · intro hnb; exact ⟨0, rfl, by simp [hnb]⟩
          · iapply (lval_const_int ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th 0 (.Int _root_.LLBC.u8IntTy))

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.discriminantSym` (`[P1-ERS-1]`, `[P1-ERS-2]`):
    case-splits `env₁.vals`, `unpackVariant?`, and `intToIntegerCarrier?` against `wpWith` + `hNoUb`
    *before* calling `discriminantSym_focus_p2` / `discriminantSym_nonEnum_p2`. -/
theorem evalRval_discriminantSym_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v : SymVal} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {it : IntegerTy} {σ_d : SymId}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.adt id rs ts cs trs))
    (hsym : v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs))
    (hb : s_pl ≤ σ_d ∧ σ_d < s₁)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Discriminant pl) destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Discriminant pl).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer it)))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer it))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match env₁.vals σ (.adt id rs ts cs trs) with
            | none => Aeneas.ITree.ub "missing sym enum"
            | some a_enum =>
              match sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
              | none => Aeneas.ITree.ub "invalid enum variant"
              | some (_vid, disc, _) =>
                match intToIntegerCarrier? sc.ctx it disc with
                | none => Aeneas.ITree.ub "invalid discriminant scalar"
                | some a_d => pure (env₁.insertVal σ_d (.scalar (.Integer it)) a_d, a_d)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.sym σ_d (.scalar (.Integer it))]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_d (.scalar (.Integer it)), .scalar (.Integer it), mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs_pl : Ω₁.freshSym ≤ s_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
  have hfresh : Ω₁.SymFresh σ_d := symFresh_of_freshSym_le (Nat.le_trans hs_pl hb.1)
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.discriminantSym (it := it) hexpr hbounds hres hread hsym hfresh hb)
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  obtain ⟨mp, ptId, isBare, hpl_l, hty_pt, hm_shape⟩ := ers_discriminant_lowers_inv hdestTy hrv
  cases isBare
  · dsimp only [ite_false] at hm_shape; subst hm_shape
    iintro Hsim Hwp Hk
    iapply (lval_valueInst_unOp_cast_intToInt ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th hvi Φ _ ?_) $$ [Hsim Hwp Hk]
    · intro mmDisc hv_d; iintro ⟨Hsim', Hwp', Hk'⟩
      iapply (LValWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      iapply (ers_discriminantSym_step hrwf hstab fr th hth env_exec hs₀ hs₁_out hexpr
        hbounds hres hread hsym hfresh hrvWf hpl_l hty_pt
        (fun hb => by simp [hb] at hm_shape; exact hm_shape.2)
        hdestTy hdestCompat mmDisc hv_d _ Ψ) $$ Hsim' Hwp'
      iintro %env_out %a_out %mv_out %ty_out %mv_p %ty_p %⟨hagr, hs₁_l, rfl, _, hcb⟩ Hψ Hsim_out #Hvv
      obtain ⟨d_raw, rfl, rfl⟩ := hcb rfl
      iexists d_raw
      isplitr
      · ipureintro; rfl
      rw [← hptr8]
      iintro Htr
      iapply Hk' $$ %env_out %a_out %(.Int ((integerTyToMini ctx.ptrSize it).bringInBounds d_raw))
        %(.Int (integerTyToMini ctx.ptrSize it)) [] Hψ Hsim_out Hvv
      ipureintro; exact ⟨hagr, hs₁_l⟩
    · iframe Hsim Hwp Hk
  · dsimp only [ite_true] at hm_shape; obtain ⟨rfl, _⟩ := hm_shape
    iintro Hsim Hwp Hk
    iapply (ers_discriminantSym_step hrwf hstab fr th hth env_exec hs₀ hs₁_out hexpr
      hbounds hres hread hsym hfresh hrvWf hpl_l hty_pt
      (fun _ => hm_shape.2)
      hdestTy hdestCompat mmRval hvi Φ Ψ) $$ Hsim Hwp
    iintro %env_out %a_out %mv_out %ty_out %mv_p %ty_p %⟨hagr, hs₁_l, rfl, hcb, _⟩ Hψ Hsim_out #Hvv
    obtain ⟨rfl, rfl⟩ := hcb rfl
    iapply Hk $$ %env_out %a_out %mv_p %(.Int (integerTyToMini 8 it)) [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨hagr, hs₁_l⟩

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.lenArray` (`[P1-ERS-2]`, via `ers_lval_constInt_poly`
    and `scalarIntPush_repack_p2`, zero `lenArray_focus_p2` bypass). -/
theorem evalRval_lenArray_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {llbcTy : MiniRust.LLBC.Reg.Ty} {sz? : Option MiniRust.LLBC.Reg.ConstExpr}
    {sp : SymPlace} {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {len : Nat}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.array elemTy len))
    (hsz : ∃ c, sz? = some c ∧ _root_.Aeneas.Sym.constNatVal? c = some len)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hwt : RvalWellTyped ctx.krate ctx.ptrSize (.Len pl llbcTy sz?) destTy (.scalar (.Integer (.Unsigned .Usize))))
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Len pl llbcTy sz?).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Unsigned .Usize))))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            let a_len ← natToUsizeCarrierITree sc.ctx len
            pure (env₁, a_len)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.int (.Unsigned .Usize) (Int.ofNat len)]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.int (.Unsigned .Usize) (Int.ofNat len), .scalar (.Integer (.Unsigned .Usize)), mv, ty_mr)]
          env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have h8 : (Target.ptrSize T).bytesNat = 8 := hrwf.base.hPtrBytes8
  have hptr8 : ctx.ptrSize = 8 := hrwf.base.hptr8
  have hs₁_out := evalRvalRange_freshSym_le hs₀ (EvalRvalRange.lenArray (llbcTy := llbcTy) hexpr hbounds hres hread hsz)
  obtain ⟨c, rfl, hc⟩ := hsz
  have hnotBool : ∀ b, c.kind ≠ .Bool b := hwt
  have hrv' : _ := hrv
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'
  cases mRval with | Constant pc_c usizeId => ?_ | _ => simp at hrv'
  simp only [Bool.and_eq_true] at hrv'
  obtain ⟨husize, hconst_l⟩ := hrv'
  obtain ⟨_ps_us, hb_us⟩ := ers_isUsizePolyTy_sound husize
  have hpc_c : ∃ mt : IntType, pc_c = .Int (Int.ofNat len) mt := by
    unfold _root_.Aeneas.Sym.constNatVal? at hc
    cases hci : _root_.Aeneas.Sym.constIntVal? c with
    | none => rw [hci] at hc; cases hc
    | some iv_int =>
      rw [hci] at hc
      cases iv_int with
      | negSucc _ => cases hc
      | ofNat m =>
        simp only [Option.some.injEq] at hc; subst hc
        rcases c with ⟨ck, _⟩
        cases ck with
        | Bool b => exact False.elim (hnotBool b rfl)
        | Integer iv =>
          simp only [_root_.Aeneas.Sym.constIntVal?, Option.some.injEq] at hci
          dsimp only [Option.map, MiniRust.LLBC.Reg.ConstExpr.erase, eraseConst, eraseConstKind, ConstLowers, checkConstLowers] at hconst_l
          rw [checkConstLowersAux.eq_def] at hconst_l
          cases pc_c with | Int v mt => ?_ | _ => simp at hconst_l
          simp only [Bool.and_eq_true, beq_iff_eq] at hconst_l
          exact ⟨mt, by rw [← hconst_l.1, hci]⟩
        | Char ch =>
          simp only [_root_.Aeneas.Sym.constIntVal?, Option.some.injEq] at hci
          dsimp only [Option.map, MiniRust.LLBC.Reg.ConstExpr.erase, eraseConst, eraseConstKind, ConstLowers, checkConstLowers] at hconst_l
          rw [checkConstLowersAux.eq_def] at hconst_l
          cases pc_c with | Int v mt => ?_ | _ => simp at hconst_l
          simp only [Bool.and_eq_true, beq_iff_eq] at hconst_l
          have hch_len : (ch.val.toNat : Int) = Int.ofNat m := by simpa [Int.ofNat_eq_natCast] using hci
          exact ⟨mt, by rw [← hconst_l.1, hch_len]⟩
        | Cast _ =>
          exfalso
          dsimp only [Option.map, MiniRust.LLBC.Reg.ConstExpr.erase, eraseConst, eraseConstKind, ConstLowers, checkConstLowers] at hconst_l
          rw [checkConstLowersAux.eq_def] at hconst_l
          cases pc_c <;> simp at hconst_l
          cases hvi with
          | constant _ _ mTy _ hres _ hci' => cases hci'
        | _ => simp [_root_.Aeneas.Sym.constIntVal?] at hci
  obtain ⟨mt, rfl⟩ := hpc_c
  have hlval_c : (emp : IProp GF) ⊢@{IProp GF}
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval
        (fun lv lty => iprop(⌜lv = .Int (Int.ofNat len) ∧ lty = .Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 (.Unsigned .Usize))⌝)) := by
    cases hvi with
    | constantEnumInt _ _ _ _ _ _ _ _ _ hres | constantUnitInt _ _ _ _ _ hres =>
      cases hres' : resolvePolyTy? T pc.bundle ctx.κ.monoEnv usizeId <;> rw [hres'] at hres
      · cases hres
      · cases ers_resolvePolyTy_of_int hb_us hres'; cases hres
    | constant _ _ mTy _ hres _ hci' =>
      have hm : mTy = .Int (usizeIntTy ctx.ptrSize) := ers_resolvePolyTy_of_int hb_us hres
      subst hm
      have hus : usizeIntTy ctx.ptrSize = _root_.Aeneas.Std.IntegerTy.toMiniTy 8 (.Unsigned .Usize) := by
        rw [hptr8]; rfl
      rw [← hus]
      exact lval_constInst_intPlain ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        th hci' (fun _ _ h => by cases h)
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim
  ihave Hupd := evalPlace_pending_itree_lupd hrwf.base hstab [] fr env_exec hs₀ hexpr _ $$ HsimP Hwp
  iapply (LValWP_lupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid) $$ Hupd
  iintro ⟨%env₁, %⟨hagr₀₁, _⟩, Hwp₁, HsimP₁⟩
  ihave Hsim₁ := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω₁ env₁ extHook).mp $$ HsimP₁
  cases halen : natToUsizeCarrier? sc.ctx len with
  | none =>
    irevert Hwp₁; rw [natToUsizeCarrierITree_of_none halen]; iintro Hwp₁
    ihave Hwp₁ := wpWith_bind_inv _ _ _ $$ Hwp₁
    iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    ihave Hfalse := ers_fupd_ub_elim (sc.MSpecs ci.γt) hNoUb "natToUsize overflow" _ $$ Hwp₁
    imod Hfalse with %hf; exact False.elim hf
  | some a_len =>
    irevert Hwp₁; rw [natToUsizeCarrierITree_of_some halen, pure_bind, wpWith_pure]; iintro Hwp₁
    have hint_len := ers_natToUsizeCarrier?_eq_int halen
    ihave #Hvv := ers_intToIntegerCarrier_val_valid h8 sc hint_len
    rw [ers_integerTyToMini_eq (.Unsigned .Usize)] at Hvv
    ihave Hsim_out := hrwf.scalarIntPush_repack_p2 fr Ω₁ env₁ (.Unsigned .Usize) (Int.ofNat len) a_len
      hstab hdestTy hdestCompat hint_len $$ Hsim₁ Hvv
    iapply (LValWP_fupd_l ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
    imod Hwp₁ with Hψ; imodintro
    iapply (LValWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
      $$ [Hψ Hsim_out Hk] (hlval_c $$ [])
    iintro %mv %ty_mr %⟨rfl, rfl⟩
    iapply Hk $$ %env₁ %a_len %(.Int (Int.ofNat len)) %(.Int (_root_.Aeneas.Std.IntegerTy.toMiniTy 8 (.Unsigned .Usize)))
      [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁, hs₁_out⟩

/-- Direct lockstep `[s₀, s₁)` soundness for `EvalRvalRange.lenSlice` via `lval_valueInst_unOp_getMetadata`
    + `lval_valueInst_addrOf` + `lval_addrOf_raw` + `evalPlace_pending_focus_p2` (`[P1-ERS-1]`). -/
theorem evalRval_lenSlice_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_pl s₁ : SymId} {Ω Ω₁ : SymState} (env_exec : SymExecEnv sc.ctx)
    {pl : MiniRust.LLBC.Reg.Place} {llbcTy : MiniRust.LLBC.Reg.Ty} {sz? : Option MiniRust.LLBC.Reg.ConstExpr}
    {sp : SymPlace} {it_pl : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {σ_len : SymId}
    (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier (.slice elemTy)))
    (hs₀ : Ω.freshSym ≤ s₀)
    (hexpr : EvalPlaceExprRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_pl Ω pl sp Ω₁ it_pl)
    (hbounds : PlaceBoundsOk Ω₁ sp) (hres : ResolvePlaceRead Ω₁ sp t)
    (hread : ReadTargetVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ t v (.slice elemTy))
    (hb : s_pl ≤ σ_len ∧ σ_len < s₁)
    (hval : ∀ env (a : sc.ctx.carrier (.slice elemTy)),
      valOf env = some a ↔ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env.vals v (.slice elemTy) a)
    (hsz : sz? = none)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hplWf : checkPlaceAstWf krate fd sc.ctx.aliasFuel pl = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Len pl llbcTy sz?).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.scalar (.Integer (.Unsigned .Usize))))
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let env₁ ← it_pl env_exec
            match valOf env₁ with
            | none => Aeneas.ITree.ub "missing sym slice"
            | some a =>
              let xs : List (sc.ctx.carrier elemTy) := cast (sc.ctx.carrier_slice elemTy) a
              let a_len ← natToUsizeCarrierITree sc.ctx xs.length
              pure (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len, a_len)) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω₁ env_exec env_out ∧
          (pushPendingAnons Ω₁ [.sym σ_len (.scalar (.Integer (.Unsigned .Usize)))]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω₁
          [(.sym σ_len (.scalar (.Integer (.Unsigned .Usize))),
            .scalar (.Integer (.Unsigned .Usize)), mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs_pl : Ω₁.freshSym ≤ s_pl := evalPlaceExprRange_freshSym_le (vs := []) hs₀ hexpr
  have hfresh : Ω₁.SymFresh σ_len := symFresh_of_freshSym_le (Nat.le_trans hs_pl hb.1)
  have hs₁_out := evalRvalRange_freshSym_le hs₀
    (EvalRvalRange.lenSlice (llbcTy := llbcTy) valOf hexpr hbounds hres hread hfresh hb hval hsz)
  subst hsz
  have hrv' : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Len pl llbcTy none).erase) destTy.erase mRval := hrv
  dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'
  have hunpack_len : ∃ mTarget ptrTy mutbl innerPtId,
      mRval = .UnOp .GetMetadata (.AddrOf mTarget ptrTy) ∧
      PlaceLowers ctx.krate ctx.ptrSize pc.bundle pl.erase mTarget ∧
      pc.bundle.polyTypes[ptrTy]? = some (.RawPtr mutbl innerPtId) ∧
      TyLowers ctx.krate ctx.ptrSize pc.bundle pl.ty.erase innerPtId := by
    cases mRval with | UnOp u addrExpr => ?_ | _ => simp at hrv'
    cases u with | GetMetadata => ?_ | _ => simp at hrv'
    cases addrExpr with | AddrOf mTarget ptrTy => ?_ | _ => simp at hrv'
    dsimp only at hrv'
    simp only [Bool.and_eq_true] at hrv'
    obtain ⟨hpl_l, hptr_ty⟩ := hrv'
    cases hb_pt : pc.bundle.polyTypes[ptrTy]? with
    | none => rw [hb_pt] at hptr_ty; simp at hptr_ty
    | some pt_poly =>
      cases pt_poly <;> rw [hb_pt] at hptr_ty <;> simp at hptr_ty
      rename_i mutbl innerPtId
      exact ⟨mTarget, ptrTy, mutbl, innerPtId, rfl, hpl_l, hb_pt, hptr_ty⟩
  obtain ⟨mTarget, ptrTy, mutbl, innerPtId, rfl, hpl_l, hb_pt, hty_pl⟩ := hunpack_len
  iintro Hsim Hwp Hk
  icases CharonSimInv_extract_noUb $$ Hsim with ⟨%hNoUb, Hsim⟩
  ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
  iapply (LValWP_fupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
  irevert Hsim Hwp Hk
  refine ers_lval_pack3 (lval_valueInst_unOp_getMetadata ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
    _root_.MiniRust.Iris.NoErrPost ci.tid th hvi _ _ ?_)
  · intro mmAddr hv_addr; iintro ⟨Hsim', Hwp', Hk'⟩
    irevert Hsim' Hwp' Hk'
    refine ers_lval_pack3 (lval_valueInst_addrOf ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
      _root_.MiniRust.Iris.NoErrPost ci.tid th hv_addr _ _ ?_)
    · intro mmTarget pt_mr hpi hres_pt; iintro ⟨Hsim'', Hwp'', Hk''⟩
      obtain ⟨mk, rfl⟩ := ers_resolvePolyTy_rawPtr_mk hb_pt hres_pt
      irevert Hsim'' Hwp'' Hk''
      refine ers_lval_pack3 (lval_addrOf_raw ctx.κ ci.γt ci.γf (threadWP pc.env TermPost)
        _root_.MiniRust.Iris.NoErrPost ci.tid th mmTarget mk _ _ ?_)
      · iintro ⟨Hsim''', Hwp''', Hk'''⟩
        have hne_stk : th.stack ≠ [] := by rw [hth]; simp
        subst hth
        iapply (LPlaceWP_lupd_r ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
        iapply (evalPlace_pending_focus_p2 hrwf hstab fr env_exec pl sp hplWf hexpr hbounds hpl_l hpi _ _)
          $$ Hsim''' Hwp'''
        iintro %env₁ %p_sl %subTy %hagr₀₁ Hwp₁ HsimF
        cases hvo : valOf env₁ with
        | none =>
          irevert Hwp₁; rw [hvo]; iintro Hwp₁
          iapply (ers_lupd_ub_elim (sc.MSpecs ci.γt) ctx.κ ci.γt ci.γf hNoUb "missing sym slice" _
            (E := ⊤) (F := ci.entryMask) (P := _))
          iexact Hwp₁
        | some a_sl =>
          have hev_sl : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals v (.slice elemTy) a_sl :=
            (hval env₁ a_sl).mp hvo
          irevert Hwp₁; rw [hvo]; dsimp only; iintro Hwp₁
          ihave Hfoc := hrwf.lenSlice_focus_p2 fr Ω₁ env₁ pl sp p_sl subTy t v elemTy σ_len a_sl
            mk hstab hplWf hdestTy hdestCompat hbounds hres hread hfresh hev_sl ⟨mutbl, hb_pt⟩ hty_pl hres_pt $$ HsimF
          iapply (LUpd_mono ctx.κ ci.γt ci.γf) $$ [Hwp₁ Hk'''] Hfoc
          iintro ⟨%a_len, %⟨rfl, hinb, hmeta, hcan, halen, _hrel⟩, Hsim_out, #Hvv⟩
          iapply (LUpd_fupd ctx.κ ci.γt ci.γf ⊤ ⊤ ci.entryMask _)
          irevert Hwp₁
          rw [natToUsizeCarrierITree_of_some halen, pure_bind, wpWith_pure]
          iintro Hψ; imod Hψ; imodintro
          isplitr
          · ipureintro; exact ⟨hne_stk, hinb, by rw [hmeta]; exact hcan⟩
          let xs : List (sc.ctx.carrier elemTy) := cast (sc.ctx.carrier_slice elemTy) a_sl
          iexists p_sl.ptr, (.Raw .ElementCount), (Int.ofNat xs.length)
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, hmeta, hcan⟩
          have hagr_tot : SymEnvValsAgreeSymOn Ω₁ env_exec
              (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len) :=
            SymEnvValsAgreeSymOn_trans_sub (SymEnvValsAgreeSymOn_of_agreeOn hagr₀₁)
              (SymEnvValsAgreeSymOn_insertVal_fresh env₁ _ a_len hfresh) (fun _ h => h)
          iapply Hk''' $$ %(env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len)
            %a_len %(.Int (Int.ofNat xs.length)) %(.Int (IntType.usizeTy T)) [] Hψ Hsim_out Hvv
          ipureintro; exact ⟨hagr_tot, hs₁_out⟩

/-- Direct `[s₀, s₁)` soundness for `EvalRvalRange.repeatArray` (`[P1-ERS-2]`): handles both
    `n = 1` (single operand evaluation) and copyable non-moving `n`-element replication via
    `ers_evalOperandRange_repeatCopy_list` + `repeatArray_repack_p2`. -/
theorem evalRval_repeatArray_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s_op s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {op : MiniRust.LLBC.Reg.Operand} {llbcElem : MiniRust.LLBC.Reg.Ty} {cnt : MiniRust.LLBC.Reg.ConstExpr}
    {v : SymVal} {elemTy : SymTy} {n : Nat} {vs : List SymVal}
    {upd : SymValEnv sc.ctx → SymValEnv sc.ctx}
    {it_op : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier elemTy)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hop : EvalOperandRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s_op Ω op v elemTy Ω' it_op)
    (hcnt : _root_.Aeneas.Sym.constNatVal? cnt = some n)
    (hcopy : (n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
      (elemTy.isCopyable krate sc.opaqueAdts sc.ctx = true ∧ op.isNonMoving = true ∧
        ∃ newSyms, RefreshCopyValListRange krate sc.ctx Ω' s_op s₁ (List.replicate n v) vs newSyms upd))
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel (.Repeat op llbcElem cnt) destTy = true)
    (hagg : RvalAggregateLayoutWf T pc.bundle ctx.κ.monoEnv ctx.krate ctx.ptrSize
      (.Repeat op llbcElem cnt) destTy)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle ((MiniRust.LLBC.Reg.Rvalue.Repeat op llbcElem cnt).erase) destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : RvalDestTyMatches krate sc.ctx.aliasFuel destTy (.array elemTy n))
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier (.array elemTy n)) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost
        (do let (env', a) ← it_op env_exec
            pure (env'.withVals upd, cast (sc.ctx.carrier_array elemTy n).symm (List.replicate n a))) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [.array elemTy vs]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω'
          [(.array elemTy vs, .array elemTy n, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hs₁_out := evalRvalRange_freshSym_le hs₀ (EvalRvalRange.repeatArray (llbcElem := llbcElem) hop hcnt hcopy)
  have hop_ast : fdOperandAstWf krate fd sc.ctx.aliasFuel op = true :=
    checkOperandAstWf_to_fd ((Bool.and_eq_true _ _).mp hrvWf).1
  have hunpack : ∃ (tyId : PolyTyId) (mTy : _root_.MiniRust.Ty) (mOps : List PolyValueExpr) (mElems : List ValueExpr),
      mmRval = .Tuple mElems mTy ∧
      TyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId ∧
      resolvePolyTy? T pc.bundle ctx.κ.monoEnv tyId = .ok mTy ∧
      mOps.length = n ∧
      mElems.length = n ∧
      (∀ e ∈ mOps, OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase e) ∧
      ValueListInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mOps mElems := by
    have hrv' : _ := hrv
    dsimp only [MiniRust.LLBC.Reg.Rvalue.erase, Option.map, MiniRust.LLBC.Reg.Ty.erase, eraseTy, RvalueLowers, checkRvalueLowers] at hrv'
    cases mRval with
    | Tuple elems tyId =>
      cases hck : cnt.erase.kind with
      | Integer iv =>
        rw [hck] at hrv'
        simp only [Bool.and_eq_true, beq_iff_eq] at hrv'
        obtain ⟨⟨⟨_hge, hlen_e⟩, hty⟩, hall⟩ := hrv'
        have hiv_n : iv.value = Int.ofNat n := by
          rcases cnt with ⟨ck, _⟩; cases ck <;> simp [MiniRust.LLBC.Reg.ConstExpr.erase, eraseConst, eraseConstKind] at hck
          subst hck
          unfold _root_.Aeneas.Sym.constNatVal? _root_.Aeneas.Sym.constIntVal? at hcnt
          cases hv : iv.value <;> simp [hv] at hcnt; rw [hcnt]
        have hlen_n : elems.length = n := by rw [hlen_e, hiv_n]; rfl
        cases hvi with
        | tuple _ _ mElems mTy hres hvs =>
          exact ⟨tyId, mTy, elems, mElems, rfl, hty, hres, hlen_n,
            (ers_valueListInst_length hvs).symm.trans hlen_n,
            fun e he => (List.all_eq_true.mp hall) e he, hvs⟩
      | _ => rw [hck] at hrv'; simp at hrv'
    | Repeat mv mCnt tyId =>
      have h_rep : checkOperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase mv = true ∧
          checkConstLowers ctx.krate ctx.ptrSize pc.bundle cnt.erase mCnt = true ∧
          checkTyLowers ctx.krate ctx.ptrSize pc.bundle destTy.erase tyId = true := by
        cases hck : cnt.erase.kind with
        | Integer _ =>
          rw [hck] at hrv'; simp only [Bool.and_eq_true] at hrv'
          exact ⟨hrv'.1.1, hrv'.1.2, hrv'.2⟩
        | _ =>
          rw [hck] at hrv'; simp only [Bool.and_eq_true] at hrv'
          exact ⟨hrv'.1.1, hrv'.1.2, hrv'.2⟩
      obtain ⟨hop_l, hcnt_l, hty⟩ := h_rep
      cases hvi with
      | «repeat» _ _ _ mVal n' mTy hresTy hresN _ hvi_m =>
        have hn' : n' = Int.ofNat n := ers_resolveConstInt_of_constNatVal hcnt hcnt_l hresN
        have hn_nat : n'.toNat = n := by rw [hn']; rfl
        refine ⟨tyId, mTy, List.replicate n mv, List.replicate n'.toNat mVal, rfl, hty, hresTy,
          by simp, by simp [hn_nat], fun e he => by rw [(List.mem_replicate.mp he).2]; exact hop_l, ?_⟩
        rw [hn_nat]; exact ers_valueListInst_replicate hvi_m n
    | _ => cases cnt.erase.kind <;> simp at hrv'
  obtain ⟨tyId, mTy, mOps, mElems, rfl, hty, hres, hm_len, he_len, hmOps_l, hvs_i⟩ := hunpack
  obtain ⟨elemMr, rfl⟩ := hagg tyId mTy n hcnt hty hres
  rcases hcopy with ⟨rfl, rfl, rfl, hs_le⟩ | ⟨hcopyTy, hnm, newSyms, href⟩
  · cases mOps with
    | nil => simp at hm_len
    | cons mOp restOps =>
      cases restOps with
      | cons _ _ => simp at hm_len
      | nil =>
        cases hvs_i with
        | cons _ _ mmOp restElems hv_op hnil =>
          cases hnil with
          | nil =>
            iintro Hsim Hwp Hk
            ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
            iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              th [mmOp] (.Array elemMr (Int.ofNat 1)) Φ _ ?_) $$ [Hsim Hwp Hk]
            refine LValListWP_cons ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
              th mmOp [] _ _ ?_
            iintro ⟨Hsim', Hwp', Hk'⟩
            ihave HsimP := (CharonSimInvPending_nil_iff sc ci TermPost extPin fr Ω env_exec extHook).mpr $$ Hsim'
            iapply (evalOperandRange_pending_sound hrwf.base hstab [] fr th hth env_exec hs₀ hop
              hop_ast (hmOps_l mOp (.head _)) hv_op) $$ HsimP Hwp'
            iintro %env₁ %a₁ %mv₁ %ty₁ %⟨hagr, _, _⟩ Hcont Hsim₁ #Hvv₁
            iapply (LValListWP_wand ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid)
              $$ [Hcont Hsim₁ Hvv₁ Hk']
              (LValListWP_nil ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid th)
            iintro %_vals %hnil_eq
            subst hnil_eq
            let triples : List (PendingEntry T) := [(v, elemTy, mv₁, ty₁)]
            icases hrwf.repeatEntry_operandTy_resolves hop (Or.inl ⟨rfl, rfl, rfl, hs_le⟩)
              rfl hmOps_l (ValueListInst.cons mOp [] mmOp [] hv_op .nil)
              hty hres hdestTy rfl rfl rfl $$ Hsim₁ with ⟨%hm_tys, Hsim₁⟩
            have hmatch_all : ∀ ty_mr ∈ triples.map (fun e => e.2.2.2), elemMr = ty_mr := fun ty_mr ht => by
              simp only [triples, List.map_cons, List.map_nil, List.mem_singleton] at ht
              subst ht
              exact hm_tys ty₁ (.head _)
            ihave #Hvv_list : ([∗list] mv; ty_mr ∈ [mv₁]; [ty₁], val_valid T pc.env mv ty_mr) $$ []
            · iapply BigSepL2.bigSepL2_cons.mpr; isplitr; · iexact Hvv₁; · itrivial
            ihave #Hvv := ers_val_valid_array_of_bigSepL2 pc.env elemMr 1 [mv₁] [ty₁] rfl hmatch_all $$ Hvv_list
            ihave Hsim_out := hrwf.repeatArray_repack_p2 fr env₁ env₁ triples [v] id tyId elemMr
              hstab hop hcnt (Or.inl ⟨rfl, rfl, rfl, hs_le⟩) hrv hty hdestTy rfl rfl rfl hres
              (SymEnvValsAgreeOn_refl _ _) (fun _ _ _ => rfl) (Or.inl rfl) rfl rfl rfl rfl $$ Hsim₁ Hvv
            irevert Hcont; rw [wpWith_pure]; iintro Hψ
            imod Hψ; imodintro
            iapply Hk' $$ %env₁ %(cast (sc.ctx.carrier_array elemTy 1).symm [a₁])
              %(.Tuple [mv₁]) %(.Array elemMr (Int.ofNat 1)) [] Hψ Hsim_out Hvv
            ipureintro; exact ⟨SymEnvValsAgreeSymOn_of_agreeOn hagr, hs₁_out⟩
  · have hElems : ∀ m ∈ mElems, ∃ e,
        OperandLowers ctx.krate ctx.ptrSize pc.bundle op.erase e ∧
        ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv e m := by
      intro m hm
      obtain ⟨k, hkm⟩ := List.mem_iff_getElem?.mp hm
      have hk_lt : k < mElems.length := (List.getElem?_eq_some_iff.mp hkm).1
      have hk_ops : k < mOps.length := by omega
      exact ⟨mOps[k], hmOps_l mOps[k] (List.getElem_mem hk_ops),
        ers_valueListInst_getElem? hvs_i (List.getElem?_eq_getElem hk_ops) hkm⟩
    iintro Hsim Hwp Hk
    ihave Hwp := wpWith_bind_inv _ _ _ $$ Hwp
    iapply (lval_tuple ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
      th mElems (.Array elemMr (Int.ofNat n)) Φ _ ?_) $$ [Hsim Hwp Hk]
    iintro ⟨Hsim', Hwp', Hk'⟩
    iapply (ers_evalOperandRange_repeatCopy_list hrwf.base hstab fr th hth env_exec hs₀ hop
      hnm hop_ast href mElems he_len hElems _ _) $$ Hsim' Hwp'
    iintro %env_base %a_base %env_fin %triples
      %⟨hagr_tot, _, hmap_v, hmap_τ, hlen_t, hagr_fin, hexact, hfin_eq_or, hstat, hbacks, hinner, hused⟩
      Hcont Hsim_triples #Hvv_list
    have hvs_len : vs.length = n := by
      simpa using (ers_refreshCopyValListRange_len href)
    icases hrwf.repeatEntry_operandTy_resolves hop
      (Or.inr ⟨hcopyTy, hnm, newSyms, href⟩) hm_len hmOps_l hvs_i hty hres hdestTy
      hmap_v (by simpa [hlen_t] using hmap_τ) hlen_t $$ Hsim_triples with ⟨%hm_tys, Hsim_triples⟩
    ihave #Hvv := ers_val_valid_array_of_bigSepL2 pc.env elemMr n
      (triples.map (fun e => e.2.2.1)) (triples.map (fun e => e.2.2.2))
      (by simp [hlen_t]) hm_tys $$ Hvv_list
    ihave Hsim_out := hrwf.repeatArray_repack_p2 fr env_fin (env_base.withVals upd) triples vs upd tyId elemMr
      hstab hop hcnt (Or.inr ⟨hcopyTy, hnm, newSyms, href⟩) hrv hty hdestTy
      hmap_v (by simpa [hlen_t] using hmap_τ) hvs_len hres
      hagr_fin hexact hfin_eq_or hstat hbacks hinner hused $$ Hsim_triples Hvv
    irevert Hcont; rw [wpWith_pure]; iintro Hψ
    imod Hψ; imodintro
    iapply Hk' $$ %(env_base.withVals upd)
      %(cast (sc.ctx.carrier_array elemTy n).symm (List.replicate n a_base))
      %(.Tuple (triples.map (fun e => e.2.2.1))) %(.Array elemMr (Int.ofNat n)) [] Hψ Hsim_out Hvv
    ipureintro; exact ⟨hagr_tot, hs₁_out⟩

/-- Unified 23-constructor `[s₀, s₁)`-ranged `EvalRvalRange` soundness (`M58`). -/
theorem evalRvalRange_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {s₀ s₁ : SymId} {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {rval : MiniRust.LLBC.Reg.Rvalue} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (hrv_eval : EvalRvalRange krate sc.opaqueAdts sc.ctx sc.sglobSig s₀ s₁ Ω rval v τ Ω' it)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel rval destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval.erase destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : ∃ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
      τ.eqUpToRegions τ_dest = true)
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out ∧
          (pushPendingAnons Ω' [v]).freshSym ≤ s₁⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' [(v, τ, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  have hwt := hrwf.rvalWellTyped_of_lowers hrv_eval hdestTy hrvWf hrv
  have hagg := hrwf.rvalAggregateLayoutWf_of_lowers hrv_eval hdestTy hrvWf hrv
  cases hrv_eval with
  | use hop => exact evalRval_use_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hop hrvWf hrv hvi Φ Ψ
  | refSharedAlloc valOf hexpr hbnd hres hphys hnShr hread htyPl htym hnShrV hnoL hnoB hnoR hnoI hnoSB hfresh hwrite hval =>
    beta_reduce
    exact evalRefSharedAlloc_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hexpr hbnd hres hphys hnShr
      hread htyPl htym hnShrV hnoL hnoB hnoR hnoI hnoSB hfresh hwrite hval hrvWf hrv hvi Φ Ψ
  | refSharedReuse valOf hexpr hbnd hres ht hread htyPl htym hval =>
    beta_reduce
    exact evalRefSharedReuse_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hexpr hbnd hres ht hread htyPl htym hval hrvWf hrv hvi Φ Ψ
  | refSharedStatic hexpr hbnd hres hsglob hstat =>
    exact evalRefSharedStatic_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hexpr hbnd hres hsglob hstat hrvWf hrv hvi Φ Ψ
  | refMut valOf hbk hexpr hbnd hres hbox hphys hnShr hread htyPl htym hnoL hnoB hnoR hnoI hfresh hwrite hval =>
    beta_reduce
    exact evalRefMut_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hbk hexpr hbnd hres hbox hphys hnShr
      hread htyPl htym hnoL hnoB hnoR hnoI hfresh hwrite hval hrvWf hrv hvi Φ Ψ
  | refTwoPhase valOf hexpr hbnd hres hbox hphys hnShr hread htyPl htym hnShrV hnoL hnoB hnoR hnoI hfresh hwrite hval =>
    beta_reduce
    exact evalRefTwoPhase_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hexpr hbnd hres hbox hphys hnShr
      hread htyPl htym hnShrV hnoL hnoB hnoR hnoI hfresh hwrite hval hrvWf hrv hvi Φ Ψ
  | refFake valOf hbk hexpr hbnd hres hread htyPl htym hinit hval =>
    beta_reduce
    exact evalRefFake_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hbk hexpr hbnd hres hread htyPl htym hinit hval hrvWf hrv hvi Φ Ψ
  | unaryScalar hop hunop hs_eq _hfr hb =>
    beta_reduce
    exact evalRval_unaryScalar_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hop hunop hs_eq hb hrvWf hwt hrv hvi hdestTy hdestCompat Φ Ψ
  | boxDerefTransmute hle hkind hext hbnd hres hbox heq =>
    exact evalBoxDerefTransmute_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hle hkind hext hbnd hres hbox heq hrvWf hrv hvi hdestTy Φ Ψ
  | unsizeArrayShr hop hnoBor hshrArr =>
    exact evalUnsizeArrayShr_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hop hnoBor hshrArr hrvWf hrv hvi hdestTy Φ Ψ
  | unsizeArrayMut hop hnoBor hloanArr =>
    exact evalUnsizeArrayMut_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab hunsizeStab fr th hth env_exec hs₀ hop hnoBor hloanArr hrvWf hrv hvi hdestTy Φ Ψ
  | unsizeArrayRes hop hnoBor hshrArr =>
    exact evalUnsizeArrayRes_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hop hnoBor hshrArr hrvWf hrv hvi hdestTy Φ Ψ
  | binaryScalar hlhs hrhs hnotChk _hfr hb =>
    beta_reduce
    exact evalRval_binaryScalar_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hlhs hrhs hnotChk hb hrvWf hwt hrv hvi hdestTy hdestCompat Φ Ψ
  | binaryChecked hchk hlhs hrhs _hfv _hfov hb_v hb_ov hne heqProd =>
    beta_reduce
    exact evalRval_binaryChecked_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hchk hlhs hrhs hb_v hb_ov hne heqProd hrvWf hwt hrv hvi hdestTy hdestCompat Φ Ψ
  | aggregateTuple htup hops heq =>
    exact evalRval_aggregateTuple_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ htup hops heq hrvWf hagg hrv hvi hdestTy Φ Ψ
  | aggregateStruct hbuiltin hnotOp hadtTy hfields hops =>
    beta_reduce
    exact evalRval_aggregateStruct_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hbuiltin hnotOp hadtTy hfields hops hrvWf hagg hrv hvi hdestTy Φ Ψ
  | aggregateEnum hbuiltin hnotOp hadtTy hfields hops =>
    beta_reduce
    exact evalRval_aggregateEnum_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hbuiltin hnotOp hadtTy hfields hops hrvWf hagg hrv hvi hdestTy Φ Ψ
  | aggregateArray hlen hops =>
    exact evalRval_aggregateArray_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hlen hops hrvWf hagg hrv hvi hdestTy Φ Ψ
  | discriminantConcrete hexpr hbnd hres hread hval =>
    exact evalRval_discriminantConcrete_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hexpr hbnd hres hread hval hrvWf hrv hvi hdestTy hdestCompat Φ Ψ
  | discriminantSym hexpr hbnd hres hread hsym _hfr hb =>
    beta_reduce
    exact evalRval_discriminantSym_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hexpr hbnd hres hread hsym hb hrvWf hrv hvi hdestTy hdestCompat Φ Ψ
  | lenArray hexpr hbnd hres hread hsz =>
    exact evalRval_lenArray_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hexpr hbnd hres hread hsz hwt hrv hvi hdestTy hdestCompat Φ Ψ
  | lenSlice valOf hexpr hbnd hres hread _hfr hb hval hsz =>
    beta_reduce
    exact evalRval_lenSlice_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec valOf hs₀ hexpr hbnd hres hread hb hval hsz
      ((Bool.and_eq_true _ _).mp hrvWf).1 hrv hvi hdestTy hdestCompat Φ Ψ
  | repeatArray hop hcnt hcopy =>
    exact evalRval_repeatArray_sound hrwf (ci := ci) (TermPost := TermPost) (extPin := extPin) hstab fr th hth env_exec hs₀ hop hcnt hcopy hrvWf hagg hrv hvi hdestTy Φ Ψ

/-- Top-level existential `EvalRval` soundness wrapper (`M58`). -/
theorem evalRval_sound
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {ctx : AstFunCtx T GF pc SemCtx.empty}
    (hrwf : CharonRvalStaticWf sc ctx)
    {ci : AstCallerInfo T ctx} {TermPost : TerminationInfo → IProp GF}
    {extPin : CharonExtPinInv GF} {extHook : CharonExtPinHook T GF sc}
    (hstab : CharonExtPinExprStable sc extHook)
    (hunsizeStab : CharonExtPinUnsizeMutStable sc extHook)
    (fr : StackFrame (BasicMem T)) (th : Thread (BasicMem T))
    (hth : th = { stack := (ci.callers ++ [ci.caller_fr]) ++ [fr], state := .Enabled, unwind_payloads := ci.up })
    {Ω Ω' : SymState} (env_exec : SymExecEnv sc.ctx)
    {rval : MiniRust.LLBC.Reg.Rvalue} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx × sc.ctx.carrier τ)}
    (hrv_eval : EvalRval krate sc.opaqueAdts sc.ctx sc.sglobSig Ω rval v τ Ω' it)
    {destTy : MiniRust.LLBC.Reg.Ty} {mRval : PolyValueExpr} {mmRval : ValueExpr}
    (hrvWf : checkRvalAstWf krate fd sc.ctx.aliasFuel rval destTy = true)
    (hrv : RvalueLowers ctx.krate ctx.ptrSize pc.bundle rval.erase destTy.erase mRval)
    (hvi : ValueInst T pc.bundle pc.env.prog ctx.tbl ctx.κ.monoEnv mRval mmRval)
    (hdestTy : ∃ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest ∧
      τ.eqUpToRegions τ_dest = true)
    (hdestCompat : ∀ τ_dest,
      (SymTy.ofLLBCTy? krate sc.ctx.aliasFuel destTy).map (·.substRegion RegionVar.normalizeSig) = some τ_dest →
      ∃ t_dest, SymTyAppCompat sc.env τ_dest t_dest)
    (Φ : MrValue → _root_.MiniRust.Ty → IProp GF)
    (Ψ : (SymExecEnv sc.ctx × sc.ctx.carrier τ) → IProp GF) :
    CharonSimInv sc ci TermPost extPin fr Ω env_exec extHook -∗
      wpWith (sc.MSpecs ci.γt) ⊤ TermPost (it env_exec) Ψ -∗
      (∀ env_out a_out mv ty_mr,
        ⌜SymEnvValsAgreeSymOn Ω' env_exec env_out⌝ -∗
        Ψ (env_out, a_out) -∗
        CharonSimInvPending sc ci TermPost extPin fr Ω' [(v, τ, mv, ty_mr)] env_out extHook -∗
        val_valid T pc.env mv ty_mr -∗
        Φ mv ty_mr) -∗
      LValWP ctx.κ ci.γt ci.γf (threadWP pc.env TermPost) _root_.MiniRust.Iris.NoErrPost ci.tid
        ⊤ ci.entryMask ci.entryMask th mmRval Φ := by
  obtain ⟨s₀, s₁, hs₀, hrange⟩ := hrv_eval
  iintro Hsim Hwp Hk
  iapply (evalRvalRange_sound hrwf hstab hunsizeStab fr th hth env_exec hs₀ hrange hrvWf hrv hvi hdestTy hdestCompat Φ Ψ) $$ Hsim Hwp
  iintro %env_out %a_out %mv %ty_mr %⟨hagr, _⟩ Hψ Hsim_out #Hvv
  iapply Hk $$ %env_out %a_out %mv %ty_mr [] Hψ Hsim_out Hvv
  ipureintro; exact hagr

end DiscriminantLenRepeatAndUnified

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section Canaries

private example {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl} : True := by
  let _ := @evalRval_binaryScalar_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefSharedAlloc_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefSharedReuse_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefSharedStatic_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefMut_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefTwoPhase_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRefFake_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalBoxDerefTransmute_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalUnsizeArrayShr_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalUnsizeArrayMut_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalUnsizeArrayRes_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_discriminantConcrete_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_discriminantSym_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_lenArray_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_lenSlice_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_repeatArray_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRvalRange_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  let _ := @evalRval_sound T _ GF hlc _ _ _ _ _ _ Eff pc krate fd
  trivial

end Canaries

end Aeneas.IrisWP
