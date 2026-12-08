import MiniRustSpec.Lang.WellFormed

namespace MiniRust

open Specr

section EndiannessLemmas

private theorem nat_mod_mul_split (n A B : Nat) (hA : 0 < A) (hB : 0 < B) :
    n % (A * B) = ((n / B) % A) * B + n % B := by
  have h1 : n = (n / B) * B + n % B := by rw [Nat.mul_comm (n / B) B, Nat.div_add_mod]
  have h2 : n / B = ((n / B) / A) * A + (n / B) % A := by
    rw [Nat.mul_comm ((n / B) / A) A, Nat.div_add_mod]
  have hlt1 : n % B < B := Nat.mod_lt n hB
  have hlt2 : (n / B) % A < A := Nat.mod_lt (n / B) hA
  have hbound : ((n / B) % A) * B + n % B < A * B := by
    have hle : ((n / B) % A) * B + B ≤ A * B := by
      have : ((n / B) % A) + 1 ≤ A := hlt2
      calc ((n / B) % A) * B + B
          = ((n / B) % A + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ A * B := Nat.mul_le_mul_right B this
    omega
  have hn : n = (A * B) * ((n / B) / A) + (((n / B) % A) * B + n % B) := by
    calc n = (n / B) * B + n % B := h1
      _ = (((n / B) / A) * A + (n / B) % A) * B + n % B := by rw [← h2]
      _ = ((n / B) / A) * (A * B) + (((n / B) % A) * B + n % B) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = (A * B) * ((n / B) / A) + (((n / B) % A) * B + n % B) := by
        rw [Nat.mul_comm ((n / B) / A) (A * B)]
  conv => lhs; rw [hn, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hbound

private theorem foldl_base256_shift (l : List UInt8) (init : Int) :
    l.foldl (fun acc (b : UInt8) => acc * 256 + Int.ofNat b.toNat) init =
      init * Int.ofNat (256 ^ l.length) +
        l.foldl (fun acc (b : UInt8) => acc * 256 + Int.ofNat b.toNat) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Int.zero_mul, Int.zero_add]
    rw [ih (init * 256 + Int.ofNat b.toNat), ih (Int.ofNat b.toNat)]
    have hpow : Int.ofNat (256 ^ (bs.length + 1)) = 256 * Int.ofNat (256 ^ bs.length) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Int.natCast_mul _ _
    rw [hpow, Int.add_mul, ← Int.mul_assoc, Int.mul_comm init 256, Int.mul_assoc, Int.add_assoc]

private def beBytesNat (nBytes n : Nat) : List UInt8 :=
  (List.range nBytes).reverse.map fun j => UInt8.ofNat ((n / 2 ^ (j * 8)) % 256)

private theorem beBytesNat_length (nBytes n : Nat) : (beBytesNat nBytes n).length = nBytes := by
  simp [beBytesNat]

private theorem foldl_beBytesNat (nBytes n : Nat) :
    (beBytesNat nBytes n).foldl (fun acc (b : UInt8) => acc * 256 + Int.ofNat b.toNat) 0 =
      Int.ofNat (n % 2 ^ (nBytes * 8)) := by
  induction nBytes with
  | zero => simp [beBytesNat]
  | succ m ih =>
    unfold beBytesNat at ih ⊢
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, List.foldl_cons]
    simp only [Int.zero_mul, Int.zero_add]
    rw [foldl_base256_shift]
    simp only [List.length_map, List.length_reverse, List.length_range]
    rw [ih]
    have hmod256 : (UInt8.ofNat (n / 2 ^ (m * 8) % 256)).toNat = (n / 2 ^ (m * 8)) % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hmod256]
    have hpow : 256 ^ m = 2 ^ (m * 8) := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm 8 m]
    have hsplit : n % 2 ^ ((m + 1) * 8) = ((n / 2 ^ (m * 8)) % 256) * 2 ^ (m * 8) + n % 2 ^ (m * 8) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * 8)) (2 ^ 8)]
      exact nat_mod_mul_split n (2 ^ 8) (2 ^ (m * 8)) (by decide) (Nat.two_pow_pos _)
    rw [hpow, hsplit]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]

private theorem int_inBounds_bounds {x : Int} {signed : Signedness} {size : Size}
    (h : SpecInt.inBounds x signed size = true) :
    0 < size.raw ∧
    0 ≤ (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x) ∧
    (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x) < Int.ofNat (2 ^ (size.raw * 8)) ∧
    (signed = .Unsigned → x = (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x)) ∧
    (signed = .Signed →
      (x < 0 ↔ Int.ofNat (2 ^ (size.raw * 8 - 1)) ≤
        (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x))) := by
  unfold SpecInt.inBounds SpecInt.bringInBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq,
    beq_iff_eq] at h
  rcases h with ⟨hnonzero, hxeq⟩
  have hpos : 0 < size.raw := Nat.pos_of_ne_zero hnonzero
  simp only [hnonzero, ↓reduceIte] at hxeq
  have hmpos : (0 : Int) < Int.ofNat (2 ^ (size.raw * 8)) := by
    exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hrem0 : 0 ≤ x.emod (Int.ofNat (2 ^ (size.raw * 8))) := Int.emod_nonneg x (by omega)
  have hremLt : x.emod (Int.ofNat (2 ^ (size.raw * 8))) < Int.ofNat (2 ^ (size.raw * 8)) :=
    Int.emod_lt_of_pos x hmpos
  cases signed with
  | Unsigned =>
    dsimp only at hxeq
    have hx0 : 0 ≤ x := by rw [hxeq]; exact hrem0
    have hxm : x < Int.ofNat (2 ^ (size.raw * 8)) := by rw [hxeq]; exact hremLt
    have hnotlt : ¬ (x < 0) := by omega
    have hite : (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x) = x := by
      split <;> omega
    rw [hite]
    exact ⟨hpos, hx0, hxm, fun _ => rfl, fun h => Signedness.noConfusion h⟩
  | Signed =>
    dsimp only at hxeq
    have hpow2 : 2 ^ (size.raw * 8) = 2 * 2 ^ (size.raw * 8 - 1) := by
      have h1 : size.raw * 8 = (size.raw * 8 - 1) + 1 := by omega
      conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
    have hhalf_pos : (0 : Int) < Int.ofNat (2 ^ (size.raw * 8 - 1)) :=
      Int.natCast_pos.mpr (Nat.two_pow_pos _)
    have hm_eq : Int.ofNat (2 ^ (size.raw * 8)) = 2 * Int.ofNat (2 ^ (size.raw * 8 - 1)) := by
      rw [hpow2]; exact Int.natCast_mul _ _
    split at hxeq
    · rename_i hge
      have hxlt : x < 0 := by omega
      have hite : (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x) =
          x + Int.ofNat (2 ^ (size.raw * 8)) := by split <;> omega
      rw [hite]
      have hx'eq : x + Int.ofNat (2 ^ (size.raw * 8)) = x.emod (Int.ofNat (2 ^ (size.raw * 8))) := by omega
      rw [hx'eq]
      exact ⟨hpos, hrem0, hremLt, fun h => Signedness.noConfusion h, fun _ => ⟨fun _ => hge, fun _ => hxlt⟩⟩
    · rename_i hlt
      have hxge : 0 ≤ x := by omega
      have hnotlt : ¬ (x < 0) := by omega
      have hite : (if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x) = x := by
        split <;> omega
      rw [hite]
      have hrem_eq : x = x.emod (Int.ofNat (2 ^ (size.raw * 8))) := hxeq
      rw [hrem_eq]
      exact ⟨hpos, hrem0, hremLt, fun h => Signedness.noConfusion h,
        fun _ => ⟨fun h => absurd h (by omega), fun _ => by omega⟩⟩

theorem Endianness.encode_eq_some {e : Endianness} {signed : Signedness} {size : Size} {x : Int}
    (hb : SpecInt.inBounds x signed size = true) :
    let x' := if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x
    let beBytes := beBytesNat size.raw x'.toNat
    e.encode signed size x = some (match e with | .LittleEndian => beBytes.reverse | .BigEndian => beBytes) := by
  intro x' beBytes
  unfold Endianness.encode
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hnonneg : 0 ≤ x' := (int_inBounds_bounds hb).2.1
  have hmap : (List.map (fun j => UInt8.ofNat (Int.emod (SpecInt.shrNat x' (j * 8)) 256).toNat)
      (List.range size.raw).reverse) = beBytes := by
    apply List.map_congr_left
    intro j _
    congr 1
    unfold SpecInt.shrNat
    have hpow : (2 : Int) ^ (j * 8) = Int.ofNat (2 ^ (j * 8)) := by simp
    rw [hpow, Int.fdiv_eq_ediv_of_nonneg]
    · have hx'eq : x' = Int.ofNat x'.toNat := (Int.toNat_of_nonneg hnonneg).symm
      conv => lhs; arg 1; arg 1; arg 1; rw [hx'eq]
      change (Int.emod (Int.ofNat x'.toNat / Int.ofNat (2 ^ (j * 8))) 256).toNat = _
      simp only [Int.ofNat_eq_natCast]
      rw [← Int.natCast_ediv]
      change (Int.ofNat (x'.toNat / 2 ^ (j * 8)) % Int.ofNat 256).toNat = _
      simp only [Int.ofNat_eq_natCast]
      rw [← Int.natCast_emod]
      rfl
    · exact Int.natCast_nonneg _
  change some (match e with
    | .LittleEndian => (List.map (fun j => UInt8.ofNat (Int.emod (SpecInt.shrNat x' (j * 8)) 256).toNat)
        (List.range size.raw).reverse).reverse
    | .BigEndian => List.map (fun j => UInt8.ofNat (Int.emod (SpecInt.shrNat x' (j * 8)) 256).toNat)
        (List.range size.raw).reverse) = _
  rw [hmap]

theorem Endianness.encode_length {e : Endianness} {signed : Signedness} {size : Size} {x : Int}
    {bs : List UInt8} (henc : e.encode signed size x = some bs) :
    bs.length = size.raw := by
  unfold Endianness.encode at henc
  split at henc
  · cases henc
  · cases henc
    cases e <;> simp

private theorem decode_beBytes (signed : Signedness) (size : Size) (x : Int)
    (hb : SpecInt.inBounds x signed size = true) :
    let x' := if x < 0 then x + Int.ofNat (2 ^ (size.raw * 8)) else x
    Endianness.BigEndian.decode signed (beBytesNat size.raw x'.toNat) = ITree.ret x := by
  intro x'
  have hbounds := int_inBounds_bounds hb
  rcases hbounds with ⟨hpos, hx'0, hx'lt, huns, hsgn⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hbe : beBytesNat size.raw x'.toNat =
      UInt8.ofNat (x'.toNat / 2 ^ (k * 8) % 256) :: beBytesNat k x'.toNat := by
    unfold beBytesNat
    rw [hk, List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons]
  unfold Endianness.decode
  dsimp only
  rw [hbe]
  simp only [List.head?_cons, Option.unwrapM, List.tail_cons, pure_bind]
  have hfold_full := foldl_beBytesNat size.raw x'.toNat
  rw [hbe, List.foldl_cons] at hfold_full
  simp only [Int.zero_mul, Int.zero_add] at hfold_full
  have hx'toNat : x'.toNat < 2 ^ (size.raw * 8) := (Int.toNat_lt hx'0).mpr hx'lt
  have hmod_full : x'.toNat % 2 ^ (size.raw * 8) = x'.toNat := Nat.mod_eq_of_lt hx'toNat
  rw [hmod_full] at hfold_full
  have hx'nat_eq : Int.ofNat x'.toNat = x' := Int.toNat_of_nonneg hx'0
  rw [hx'nat_eq] at hfold_full
  have hk_add : size.raw = k + 1 := hk
  have hpow_succ : 2 ^ (size.raw * 8) = 256 * 2 ^ (k * 8) := by
    rw [hk_add, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm (2 ^ (k * 8)) (2 ^ 8)]
  have hfirst_lt : x'.toNat / 2 ^ (k * 8) < 256 := by
    have hmul : x'.toNat < 2 ^ (k * 8) * 256 := by rw [Nat.mul_comm, ← hpow_succ]; exact hx'toNat
    exact Nat.div_lt_of_lt_mul hmul
  have hfirst_toNat : (UInt8.ofNat (x'.toNat / 2 ^ (k * 8) % 256)).toNat = x'.toNat / 2 ^ (k * 8) := by
    rw [Nat.mod_eq_of_lt hfirst_lt, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt hfirst_lt
  rw [hfirst_toNat] at hfold_full
  cases signed with
  | Unsigned =>
    dsimp only
    change ITree.ret _ = ITree.ret x
    rw [hfirst_toNat, hfold_full]
    exact congrArg ITree.ret (huns rfl).symm
  | Signed =>
    dsimp only
    have hge128_iff : x'.toNat / 2 ^ (k * 8) ≥ 128 ↔ Int.ofNat (2 ^ (size.raw * 8 - 1)) ≤ x' := by
      have hhalf_eq : 2 ^ (size.raw * 8 - 1) = 128 * 2 ^ (k * 8) := by
        rw [hk_add, Nat.add_mul, Nat.one_mul]
        have hsub : k * 8 + 8 - 1 = k * 8 + 7 := by omega
        rw [hsub, Nat.pow_add, Nat.mul_comm (2 ^ (k * 8)) (2 ^ 7)]
      rw [hhalf_eq]
      have hdiv_ge : x'.toNat / 2 ^ (k * 8) ≥ 128 ↔ 128 * 2 ^ (k * 8) ≤ x'.toNat := by
        constructor
        · intro h
          calc 128 * 2 ^ (k * 8) ≤ (x'.toNat / 2 ^ (k * 8)) * 2 ^ (k * 8) :=
              Nat.mul_le_mul_right _ h
            _ ≤ x'.toNat := Nat.div_mul_le_self _ _
        · intro h
          exact Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr h
      rw [hdiv_ge, ← hx'nat_eq]
      exact Int.ofNat_le.symm
    rw [hfirst_toNat]
    split
    · rename_i hge
      have hxlt : x < 0 := (hsgn rfl).mpr (hge128_iff.mp hge)
      have hx'def : x' = x + Int.ofNat (2 ^ (size.raw * 8)) := by dsimp only [x']; split <;> omega
      change ITree.ret _ = ITree.ret x
      rw [foldl_base256_shift, beBytesNat_length]
      have hpos_fold := foldl_base256_shift (beBytesNat k x'.toNat) (Int.ofNat (x'.toNat / 2 ^ (k * 8)))
      rw [beBytesNat_length] at hpos_fold
      have h256 : 256 * Int.ofNat (256 ^ k) = Int.ofNat (2 ^ (size.raw * 8)) := by
        have hkpow : 256 ^ k = 2 ^ (k * 8) := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.mul_comm 8 k]
        rw [hkpow, hpow_succ]
        exact (Int.natCast_mul _ _).symm
      have hsub : (Int.ofNat (x'.toNat / 2 ^ (k * 8)) - 256) * Int.ofNat (256 ^ k) =
          Int.ofNat (x'.toNat / 2 ^ (k * 8)) * Int.ofNat (256 ^ k) - Int.ofNat (2 ^ (size.raw * 8)) := by
        rw [Int.sub_mul, h256]
      rw [hsub]
      congr 1
      omega
    · rename_i hlt
      have hnotge : ¬ (Int.ofNat (2 ^ (size.raw * 8 - 1)) ≤ x') := fun h => hlt (hge128_iff.mpr h)
      have hxnlt : ¬ (x < 0) := fun h => hnotge ((hsgn rfl).mp h)
      have hx'def : x' = x := by dsimp only [x']; split <;> omega
      change ITree.ret _ = ITree.ret x
      rw [hfold_full, hx'def]

theorem Endianness.decode_encode (e : Endianness) (signed : Signedness) (size : Size) (x : Int)
    (bs : List UInt8) (henc : e.encode signed size x = some bs) :
    e.decode signed bs = .ret x := by
  have hb : SpecInt.inBounds x signed size = true := by
    unfold Endianness.encode at henc
    split at henc
    · cases henc
    · rename_i hnb
      simpa using hnb
  have henc' := Endianness.encode_eq_some (e := e) hb
  rw [henc] at henc'
  injection henc' with hbs
  subst hbs
  cases e with
  | LittleEndian =>
    unfold Endianness.decode
    simp only [List.reverse_reverse]
    exact decode_beBytes signed size x hb
  | BigEndian =>
    exact decode_beBytes signed size x hb

end EndiannessLemmas

section PanicAndPrimitiveLemmas

theorem runPanic_eq_ok_iff {α : Type} (t : ITree PanicSig α) (a : α) :
    runPanic t = .ok a ↔ t = .ret a := by
  cases t with
  | ret r => simp [runPanic]
  | vis q _ => cases q; simp [runPanic]

@[simp] theorem runPanic_ret {α : Type} (a : α) : runPanic (ITree.ret a) = .ok a := rfl

private theorem list_mapM_data_init {Prov : Type} (l : List UInt8)
    (g : Nat → Option (ProvenanceFrag Prov)) :
    (l.mapIdx (fun idx b => AbstractByte.Init b (g idx))).mapM AbstractByte.data = some l := by
  induction l generalizing g with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mapIdx_cons, List.mapM_cons, AbstractByte.data, pure, Option.bind_eq_bind]
    have h := ih (fun idx => g (idx + 1))
    change Option.bind (some b) (fun y => Option.bind
      ((bs.mapIdx (fun idx b => AbstractByte.Init b (g (idx + 1)))).mapM AbstractByte.data)
      (fun ys => some (y :: ys))) = some (b :: bs)
    rw [h]
    rfl

private theorem list_mapM_data_none {Prov : Type} (l : List UInt8) :
    (l.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).mapM AbstractByte.data = some l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.mapM_cons, AbstractByte.data, pure, Option.bind_eq_bind]
    change Option.bind (some b) (fun y => Option.bind
      ((bs.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).mapM AbstractByte.data)
      (fun ys => some (y :: ys))) = some (b :: bs)
    rw [ih]
    rfl

theorem encodeIntBytes_eq_ret (T : Type) [Target T] {Prov : Type} (int_ty : IntType) (i : Int)
    (hrep : int_ty.canRepresent i = true) :
    ∃ bs_u8, (Target.endianness T).encode int_ty.signed int_ty.size i = some bs_u8 ∧
      encodeIntBytes T int_ty i (Prov := Prov) = .ret (bs_u8.map (fun b => .Init b none)) ∧
      bs_u8.length = int_ty.size.bytesNat := by
  have henc := Endianness.encode_eq_some (e := Target.endianness T) hrep
  refine ⟨_, henc, ?_, Endianness.encode_length henc⟩
  unfold encodeIntBytes
  rw [henc]
  rfl

theorem encodeIntBytes_length (T : Type) [Target T] {Prov : Type} (int_ty : IntType) (i : Int)
    (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodeIntBytes T int_ty i) = .ok bs) :
    bs.length = int_ty.size.bytesNat := by
  rw [runPanic_eq_ok_iff] at henc
  unfold encodeIntBytes at henc
  cases h : (Target.endianness T).encode int_ty.signed int_ty.size i with
  | none =>
    rw [h] at henc
    simp only [Option.unwrapM, specPanic] at henc
    cases henc
  | some bs_u8 =>
    rw [h] at henc
    simp only [Option.unwrapM, pure_bind] at henc
    cases henc
    simp [Endianness.encode_length h, Size.bytesNat]

theorem decodeIntBytes_encodeIntBytes_ret (T : Type) [Target T] {Prov : Type} (int_ty : IntType) (i : Int)
    (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodeIntBytes T int_ty i) = .ok bs) :
    OptionT.run (decodeIntBytes T int_ty bs) = .ret (some i) := by
  rw [runPanic_eq_ok_iff] at henc
  unfold encodeIntBytes at henc
  cases h : (Target.endianness T).encode int_ty.signed int_ty.size i with
  | none =>
    rw [h] at henc
    simp only [Option.unwrapM, specPanic] at henc
    cases henc
  | some bs_u8 =>
    rw [h] at henc
    simp only [Option.unwrapM, pure_bind] at henc
    cases henc
    have hlen : bs_u8.length = int_ty.size.raw := Endianness.encode_length h
    have hmapM := list_mapM_data_none (Prov := Prov) bs_u8
    have hdec := Endianness.decode_encode (Target.endianness T) int_ty.signed int_ty.size i bs_u8 h
    unfold decodeIntBytes
    simp only [SpecList.len, List.length_map, hlen, Size.bytes, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hmapM]
    change OptionT.run (do
      let bytes_data ← OptionT.mk (pure (some bs_u8))
      OptionT.lift ((Target.endianness T).decode int_ty.signed bytes_data)) = .ret (some i)
    simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift,
      Option.elim]
    rw [hdec]
    rfl

theorem decodeIntBytes_encodeIntBytes (T : Type) [Target T] {Prov : Type} (int_ty : IntType) (i : Int)
    (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodeIntBytes T int_ty i) = .ok bs) :
    runPanic (OptionT.run (decodeIntBytes T int_ty bs)) = .ok (some i) := by
  rw [decodeIntBytes_encodeIntBytes_ret T int_ty i bs henc]
  rfl

private theorem foldl_ptrProv_none {Prov : Type} [BEq Prov]
    (l : List UInt8) (k : Nat) (g : Nat → Option (ProvenanceFrag Prov)) :
    let step := fun (p : Int × Option Prov) (byte : AbstractByte Prov) =>
      (p.1 + 1, match byte.provenanceFrag, p.2 with
        | some frag, some accProv =>
          if frag.position == p.1 && frag.provenance == accProv then p.2 else none
        | _, _ => none)
    (l.mapIdx (fun idx b => AbstractByte.Init b (g idx))).foldl step (Int.ofNat k, none) =
      (Int.ofNat (k + l.length), none) := by
  induction l generalizing k g with
  | nil => simp
  | cons b bs ih =>
    intro step
    simp only [List.mapIdx_cons, List.foldl_cons, List.length_cons]
    have hstep : step (Int.ofNat k, none) (AbstractByte.Init b (g 0)) = (Int.ofNat (k + 1), none) := by
      simp [step, AbstractByte.provenanceFrag, Int.natCast_add]
    rw [hstep, ih (k + 1) (fun idx => g (idx + 1))]
    congr 2; omega

private theorem foldl_ptrProv_some {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (l : List UInt8) (k : Nat) (p : Prov) :
    let step := fun (q : Int × Option Prov) (byte : AbstractByte Prov) =>
      (q.1 + 1, match byte.provenanceFrag, q.2 with
        | some frag, some accProv =>
          if frag.position == q.1 && frag.provenance == accProv then q.2 else none
        | _, _ => none)
    (l.mapIdx (fun idx b => AbstractByte.Init b (some ⟨p, Int.ofNat (k + idx)⟩))).foldl step (Int.ofNat k, some p) =
      (Int.ofNat (k + l.length), some p) := by
  induction l generalizing k with
  | nil => simp
  | cons b bs ih =>
    intro step
    simp only [List.mapIdx_cons, List.foldl_cons, List.length_cons]
    have hstep : step (Int.ofNat k, some p) (AbstractByte.Init b (some ⟨p, Int.ofNat (k + 0)⟩)) =
        (Int.ofNat (k + 1), some p) := by
      simp [step, AbstractByte.provenanceFrag, Int.natCast_add]
    rw [hstep]
    have hcongr : (bs.mapIdx (fun idx b => AbstractByte.Init b (some ⟨p, Int.ofNat (k + (idx + 1))⟩))) =
        bs.mapIdx (fun idx b => AbstractByte.Init b (some ⟨p, Int.ofNat ((k + 1) + idx)⟩)) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_mapIdx]
      congr 4; omega
    rw [hcongr, ih (k + 1)]
    congr 2; omega

theorem encodePtr_eq_ret (T : Type) [Target T] {Prov : Type} (ptr : ThinPointer Prov)
    (hb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true) :
    ∃ bs_u8, (Target.endianness T).encode .Unsigned (Target.ptrSize T) ptr.addr = some bs_u8 ∧
      encodePtr T ptr = .ret (SpecList.mapWithIdx bs_u8 fun i b =>
        .Init b (ptr.provenance.map (fun provenance => ⟨provenance, i⟩))) ∧
      bs_u8.length = (Target.ptrSize T).bytesNat := by
  have henc := Endianness.encode_eq_some (e := Target.endianness T) hb
  refine ⟨_, henc, ?_, Endianness.encode_length henc⟩
  unfold encodePtr
  rw [henc]
  rfl

theorem encodePtr_length (T : Type) [Target T] {Prov : Type} (ptr : ThinPointer Prov)
    (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodePtr T ptr) = .ok bs) :
    bs.length = (Target.ptrSize T).bytesNat := by
  rw [runPanic_eq_ok_iff] at henc
  unfold encodePtr at henc
  cases h : (Target.endianness T).encode .Unsigned (Target.ptrSize T) ptr.addr with
  | none =>
    rw [h] at henc
    simp only [Option.unwrapM, specPanic] at henc
    cases henc
  | some bs_u8 =>
    rw [h] at henc
    simp only [Option.unwrapM, pure_bind] at henc
    cases henc
    simp [SpecList.mapWithIdx, Endianness.encode_length h, Size.bytesNat]

private theorem optionT_run_bind_mk_some {E : EffectSig} {α β : Type} (a : α) (f : α → OptionM E β) :
    OptionT.run (OptionT.mk (pure (some a)) >>= f) = OptionT.run (f a) := by
  simp [OptionT.run_bind, OptionT.run_mk, Option.elimM]

private theorem optionT_run_bind_lift_ret {E : EffectSig} {α β : Type} (a : α) (f : α → OptionM E β) :
    OptionT.run ((liftM (ITree.ret a : ITree E α) : OptionM E α) >>= f) = OptionT.run (f a) := by
  simp [OptionT.run, bind, OptionT.bind, liftM, monadLift, MonadLift.monadLift,
    OptionT.lift, OptionT.mk, pure, ITree.pure, ITree.bind]

private theorem optionT_run_pure {E : EffectSig} {α : Type} (a : α) :
    OptionT.run (pure a : OptionM E α) = ITree.ret (some a) := rfl

theorem decodePtr_encodePtr_ret (T : Type) [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ptr : ThinPointer Prov) (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodePtr T ptr) = .ok bs) :
    OptionT.run (decodePtr T bs) = .ret (some ptr) := by
  rw [runPanic_eq_ok_iff] at henc
  unfold encodePtr at henc
  cases h : (Target.endianness T).encode .Unsigned (Target.ptrSize T) ptr.addr with
  | none =>
    rw [h] at henc
    simp only [Option.unwrapM, specPanic] at henc
    cases henc
  | some bs_u8 =>
    rw [h] at henc
    simp only [Option.unwrapM, pure_bind] at henc
    cases henc
    have hb : SpecInt.inBounds ptr.addr .Unsigned (Target.ptrSize T) = true := by
      unfold Endianness.encode at h
      split at h
      · cases h
      · rename_i hnb; simpa using hnb
    have hpos : 0 < (Target.ptrSize T).raw := (int_inBounds_bounds hb).1
    have hlen : bs_u8.length = (Target.ptrSize T).raw := Endianness.encode_length h
    have hne : bs_u8 ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
    obtain ⟨b0, bs_tail, hbs_cons⟩ := List.exists_cons_of_ne_nil hne
    have hmapM : (SpecList.mapWithIdx bs_u8 fun i b =>
        AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩)).mapM AbstractByte.data = some bs_u8 := by
      exact list_mapM_data_init bs_u8 (fun i => ptr.provenance.map fun p => ⟨p, Int.ofNat i⟩)
    have hdec := Endianness.decode_encode (Target.endianness T) .Unsigned (Target.ptrSize T) ptr.addr bs_u8 h
    have hidx0 : (SpecList.mapWithIdx bs_u8 fun i b =>
        AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩)).indexAtM 0 =
        .ret (AbstractByte.Init b0 (ptr.provenance.map fun p => ⟨p, 0⟩)) := by
      unfold SpecList.indexAtM SpecList.mapWithIdx
      rw [hbs_cons, List.mapIdx_cons]
      rfl
    have hprov : SpecList.foldWithIdx
        (SpecList.mapWithIdx bs_u8 fun i b =>
          AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩))
        ((AbstractByte.Init b0 (ptr.provenance.map fun p => ⟨p, (0 : Int)⟩)).provenanceFrag.map (·.provenance))
        (fun acc idx byte => match byte.provenanceFrag, acc with
          | some frag, some accProv =>
            if frag.position == idx && frag.provenance == accProv then acc else none
          | _, _ => none) = ptr.provenance := by
      unfold SpecList.foldWithIdx SpecList.mapWithIdx
      cases hp : ptr.provenance with
      | none =>
        simp only [Option.map_none, AbstractByte.provenanceFrag]
        have hf := foldl_ptrProv_none (Prov := Prov) bs_u8 0 (fun _ => none)
        exact congrArg Prod.snd hf
      | some p =>
        simp only [Option.map_some, AbstractByte.provenanceFrag]
        have hcongr : (bs_u8.mapIdx fun idx b => AbstractByte.Init b (some ⟨p, Int.ofNat idx⟩)) =
            bs_u8.mapIdx fun idx b => AbstractByte.Init b (some ⟨p, Int.ofNat (0 + idx)⟩) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_mapIdx, Nat.zero_add]
        rw [hcongr]
        have hf := foldl_ptrProv_some bs_u8 0 p
        exact congrArg Prod.snd hf
    unfold decodePtr
    simp only [SpecList.len, SpecList.mapWithIdx, List.length_mapIdx, hlen, Size.bytes,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    change OptionT.run (do
      let bytes_data ← OptionT.mk (pure ((SpecList.mapWithIdx bs_u8 fun i b =>
        AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩)).mapM AbstractByte.data))
      let addr ← OptionT.lift ((Target.endianness T).decode .Unsigned bytes_data)
      let byte0 ← OptionT.lift ((SpecList.mapWithIdx bs_u8 fun i b =>
        AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩)).indexAtM 0)
      let initProv := byte0.provenanceFrag.map (·.provenance)
      let provenance := SpecList.foldWithIdx (SpecList.mapWithIdx bs_u8 fun i b =>
        AbstractByte.Init b (ptr.provenance.map fun p => ⟨p, i⟩)) initProv _
      pure { addr := addr, provenance := provenance }) = .ret (some ptr)
    rw [hmapM]
    rw [optionT_run_bind_mk_some]
    change OptionT.run (OptionT.lift ((Target.endianness T).decode .Unsigned bs_u8) >>= _) = _
    rw [hdec]
    change OptionT.run ((liftM (ITree.ret ptr.addr : ITree PanicSig Int) : OptionM PanicSig Int) >>= _) = _
    rw [optionT_run_bind_lift_ret]
    change OptionT.run (OptionT.lift _ >>= _) = _
    rw [hidx0]
    change OptionT.run ((liftM (ITree.ret _ : ITree PanicSig (AbstractByte Prov)) :
      OptionM PanicSig (AbstractByte Prov)) >>= _) = _
    rw [optionT_run_bind_lift_ret, optionT_run_pure]
    cases ptr
    congr 3

theorem decodePtr_encodePtr (T : Type) [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ptr : ThinPointer Prov) (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (encodePtr T ptr) = .ok bs) :
    runPanic (OptionT.run (decodePtr T bs)) = .ok (some ptr) := by
  rw [decodePtr_encodePtr_ret T ptr bs henc]
  rfl

end PanicAndPrimitiveLemmas

section SubsliceLemmas

theorem writeSubsliceAtIndexM_eq_ret {α : Type} (l src : List α) (start : Int)
    (hs : 0 ≤ start) (hbound : start.toNat + src.length ≤ l.length) :
    SpecList.writeSubsliceAtIndexM l start src =
      .ret (l.take start.toNat ++ src ++ l.drop (start.toNat + src.length)) := by
  unfold SpecList.writeSubsliceAtIndexM assertM
  have hb1 : decide (start ≥ 0) = true := decide_eq_true (by omega)
  have hb2 : decide (start.toNat + src.length ≤ l.length) = true := decide_eq_true hbound
  simp only [hb1, hb2, ↓reduceIte, pure_bind]
  rfl

theorem writeSubsliceAtIndexM_spec {α : Type} (l src l' : List α) (start : Int)
    (hw : SpecList.writeSubsliceAtIndexM l start src = .ret l') :
    0 ≤ start ∧ start.toNat + src.length ≤ l.length ∧
    l' = l.take start.toNat ++ src ++ l.drop (start.toNat + src.length) ∧
    l'.length = l.length := by
  unfold SpecList.writeSubsliceAtIndexM assertM at hw
  split at hw
  · rename_i hs
    simp only [pure_bind] at hw
    split at hw
    · rename_i hbound
      cases hw
      have hs' : 0 ≤ start := of_decide_eq_true hs
      have hb' : start.toNat + src.length ≤ l.length := of_decide_eq_true hbound
      refine ⟨hs', hb', rfl, ?_⟩
      simp only [List.length_append, List.length_take, List.length_drop]
      omega
    · simp [specPanic, Functor.map, ITree.bind] at hw
  · simp [specPanic, bind, ITree.bind] at hw

theorem subsliceWithLengthM_eq_ret {α : Type} (l : List α) (start len : Int)
    (hs : 0 ≤ start) (hn : 0 ≤ len) (hbound : start.toNat + len.toNat ≤ l.length) :
    SpecList.subsliceWithLengthM l start len = .ret ((l.drop start.toNat).take len.toNat) := by
  unfold SpecList.subsliceWithLengthM assertM
  have hb1 : decide (start ≥ 0) = true := decide_eq_true (by omega)
  have hb2 : decide (len ≥ 0) = true := decide_eq_true (by omega)
  have hb3 : decide (start.toNat + len.toNat ≤ l.length) = true := decide_eq_true hbound
  simp only [hb1, hb2, hb3, Bool.and_self, ↓reduceIte, pure_bind]
  rfl

theorem subsliceWithLengthM_writeSubsliceAtIndexM_same {α : Type} (l src l' : List α) (start : Int)
    (hw : SpecList.writeSubsliceAtIndexM l start src = .ret l') :
    SpecList.subsliceWithLengthM l' start (Int.ofNat src.length) = .ret src := by
  obtain ⟨hs, hb, rfl, hlen⟩ := writeSubsliceAtIndexM_spec l src l' start hw
  have hlen' : start.toNat + (Int.ofNat src.length).toNat ≤
      (l.take start.toNat ++ src ++ l.drop (start.toNat + src.length)).length := by
    rw [hlen]; simpa using hb
  rw [subsliceWithLengthM_eq_ret _ start (Int.ofNat src.length) hs (Int.natCast_nonneg _) hlen']
  have hdrop_nil : List.drop start.toNat (List.take start.toNat l) = [] :=
    List.drop_eq_nil_of_le (by simp; omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), hdrop_nil,
    List.nil_append]
  simp [Int.ofNat_eq_natCast]

theorem subsliceWithLengthM_writeSubsliceAtIndexM_disjoint {α : Type} (l src l' : List α)
    (start1 start2 len2 : Int)
    (hw : SpecList.writeSubsliceAtIndexM l start1 src = .ret l')
    (hs2 : 0 ≤ start2) (hn2 : 0 ≤ len2) (hb2 : start2.toNat + len2.toNat ≤ l.length)
    (hdisj : start2.toNat + len2.toNat ≤ start1.toNat ∨ start1.toNat + src.length ≤ start2.toNat) :
    SpecList.subsliceWithLengthM l' start2 len2 = SpecList.subsliceWithLengthM l start2 len2 := by
  obtain ⟨hs1, hb1, rfl, hlen⟩ := writeSubsliceAtIndexM_spec l src l' start1 hw
  have hb2' : start2.toNat + len2.toNat ≤
      (l.take start1.toNat ++ src ++ l.drop (start1.toNat + src.length)).length := by
    rw [hlen]; exact hb2
  rw [subsliceWithLengthM_eq_ret _ start2 len2 hs2 hn2 hb2',
      subsliceWithLengthM_eq_ret _ start2 len2 hs2 hn2 hb2]
  congr 1
  rcases hdisj with hleft | hright
  · have hle : start2.toNat ≤ (l.take start1.toNat).length := by
      rw [List.length_take_of_le (by omega)]; omega
    rw [List.append_assoc, List.drop_append_of_le_length hle, List.drop_take]
    rw [List.take_append_of_le_length (by simp [List.length_take, List.length_drop]; omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
  · have hlen_pref : (l.take start1.toNat ++ src).length = start1.toNat + src.length := by
      rw [List.length_append, List.length_take_of_le (by omega)]
    have hle : (l.take start1.toNat ++ src).length ≤ start2.toNat := by omega
    rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append, hlen_pref, List.drop_drop]
    have hadd : start1.toNat + src.length + (start2.toNat - (start1.toNat + src.length)) = start2.toNat := by
      omega
    rw [hadd]

theorem subsliceWithLengthM_append_middle {α : Type} (pref cur suf : List α) :
    SpecList.subsliceWithLengthM (pref ++ cur ++ suf) (Int.ofNat pref.length) (Int.ofNat cur.length) =
      .ret cur := by
  rw [subsliceWithLengthM_eq_ret (pref ++ cur ++ suf) (Int.ofNat pref.length) (Int.ofNat cur.length)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simp)]
  simp [List.append_assoc]

end SubsliceLemmas

section LayoutAndWfLemmas

theorem Size.le_alignTo (s : Size) (a : Align) : s.raw ≤ (s.alignTo a).raw := by
  unfold Size.alignTo
  dsimp only
  have hab : 0 < a.bytesNat := Nat.two_pow_pos _
  have hdiv : s.raw ≤ ((s.raw + a.bytesNat - 1) / a.bytesNat) * a.bytesNat := by
    have h1 : s.raw + a.bytesNat - 1 < ((s.raw + a.bytesNat - 1) / a.bytesNat + 1) * a.bytesNat := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ a.bytesNat]
      have hmod := Nat.div_add_mod (s.raw + a.bytesNat - 1) a.bytesNat
      have hlt := Nat.mod_lt (s.raw + a.bytesNat - 1) hab
      omega
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  exact hdiv

theorem Size.alignTo_eq_self_of_dvd (s : Size) (a : Align)
    (hdvd : s.bytes % a.bytes == 0) : s.alignTo a = s := by
  unfold Size.alignTo
  have hab : 0 < a.bytesNat := Nat.two_pow_pos _
  have hmod : s.raw % a.bytesNat = 0 := by
    simp only [Size.bytes, Align.bytes, beq_iff_eq] at hdvd
    change Int.ofNat (s.raw % a.bytesNat) = Int.ofNat 0 at hdvd
    exact Int.ofNat.inj hdvd
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hcalc : (s.raw + a.bytesNat - 1) / a.bytesNat = k := by
    rw [hk]
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    | succ k' =>
      have h1 : a.bytesNat * (k' + 1) + a.bytesNat - 1 = (a.bytesNat - 1) + a.bytesNat * (k' + 1) := by omega
      rw [h1, Nat.add_mul_div_left _ _ hab, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  cases s
  dsimp only at hcalc hk ⊢
  rw [hcalc, hk, Nat.mul_comm]

theorem IntType.align_eq_ret_of_align? (T : Type) [Target T] (int_ty : IntType) (al : Align)
    (h : int_ty.align? T = some al) : int_ty.align T = .ret al := by
  unfold IntType.align? at h
  unfold IntType.align
  cases hfb : Align.fromBytes int_ty.size.bytes with
  | none => rw [hfb] at h; cases h
  | some nat_al =>
    rw [hfb] at h
    cases h
    simp [Option.unwrapM, pure, ITree.pure, bind, ITree.bind]

theorem Ty.layout_eq_ret_of_layout? (T : Type) [Target T] :
    ∀ (ty : Ty) (lay : LayoutStrategy), ty.layout? T = some lay → ty.layout T = .ret lay
  | .Int int_ty, lay, h => by
    unfold Ty.layout? at h
    unfold Ty.layout
    cases ha : int_ty.align? T with
    | none => rw [ha] at h; cases h
    | some al =>
      rw [ha] at h; cases h
      rw [IntType.align_eq_ret_of_align? T int_ty al ha]
      rfl
  | .Bool, lay, h => by
    unfold Ty.layout? at h; cases h; rfl
  | .Ptr p, lay, h => by
    unfold Ty.layout? at h
    unfold Ty.layout
    split at h
    · rename_i hmk
      cases h
      simp [hmk, pure, ITree.pure]
    · rename_i hmk
      cases h
      simp only [hmk, Size.mulM, Size.fromBytes, Size.bytes]
      have hnn : ¬ ((_root_.Int.ofNat (Target.ptrSize T).raw * 2) < 0) := by
        have hp : (0 : _root_.Int) ≤ _root_.Int.ofNat (Target.ptrSize T).raw := _root_.Int.natCast_nonneg _
        omega
      simp only [hnn, ↓reduceIte, Option.unwrapM, bind, ITree.bind, pure, ITree.pure]
      have htoNat : (_root_.Int.ofNat (Target.ptrSize T).raw * 2).toNat = (Target.ptrSize T).raw * 2 := by
        change (_root_.Int.ofNat (Target.ptrSize T).raw * _root_.Int.ofNat 2).toNat = _
        simp only [_root_.Int.ofNat_eq_natCast]
        rw [← _root_.Int.natCast_mul]
        exact _root_.Int.toNat_natCast _
      simp only [Size.mulNat, htoNat]
      rfl
  | .PatternedPrim ty _, lay, h => Ty.layout_eq_ret_of_layout? T ty lay h
  | .Union _ _ _ _, lay, h => by unfold Ty.layout? at h; cases h; rfl
  | .Enum _ _ _ _ _, lay, h => by unfold Ty.layout? at h; cases h; rfl
  | .Tuple _ _ none, lay, h => by unfold Ty.layout? at h; cases h; rfl
  | .Tuple _ head (some tail_ty), lay, h => by
    unfold Ty.layout? at h
    unfold Ty.layout
    cases ht : tail_ty.layout? T with
    | none => rw [ht] at h; cases h
    | some tlay =>
      rw [ht] at h; cases h
      rw [Ty.layout_eq_ret_of_layout? T tail_ty tlay ht]
      rfl
  | .Array elem count, lay, h => by
    unfold Ty.layout? at h
    unfold Ty.layout
    split at h
    · cases h
    · rename_i hnc
      cases he : elem.layout? T with
      | none => rw [he] at h; cases h
      | some elay =>
        rw [he] at h
        cases elay with
        | Sized esz eal =>
          dsimp only at h
          cases hs : Size.fromBytes (esz.bytes * count) with
          | none => rw [hs] at h; cases h
          | some tsz =>
            rw [hs] at h; cases h
            rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) he]
            simp only [bind, ITree.bind, pure, ITree.pure, LayoutStrategy.expectSize,
              LayoutStrategy.expectAlign, Size.mulM, Option.unwrapM]
            rw [hs]
            rfl
        | _ => dsimp only at h; cases h
  | .Slice elem, lay, h => by
    unfold Ty.layout? at h
    unfold Ty.layout
    cases he : elem.layout? T with
    | none => rw [he] at h; cases h
    | some elay =>
      rw [he] at h
      cases elay with
      | Sized esz eal =>
        cases h
        rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) he]
        rfl
      | _ => cases h
  | .TraitObject _, lay, h => by unfold Ty.layout? at h; cases h; rfl

theorem wf_bind_ok {α β : Type} (x : WfM α) (f : α → WfM β) (r : β)
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ensureWfPure_ok (b : Bool) (msg : String)
    (h : ensureWfPure b msg = .ok ()) : b = true := by
  unfold ensureWfPure at h
  cases b with
  | false => cases h
  | true => rfl

private theorem foldr_ins_perm {α : Type} (ins : α → List α → List α)
    (hnil : ∀ x, ins x [] = [x])
    (hcons : ∀ x y ys, ∃ b : Bool, ins x (y :: ys) = if b then y :: ins x ys else x :: y :: ys) :
    (∀ x xs, List.Perm (ins x xs) (x :: xs)) ∧ (∀ l, List.Perm (l.foldr ins []) l) := by
  have hins : ∀ x xs, List.Perm (ins x xs) (x :: xs) := by
    intro x xs
    induction xs with
    | nil => rw [hnil]
    | cons y ys ih =>
      obtain ⟨b, hb⟩ := hcons x y ys
      rw [hb]
      cases b
      · exact List.Perm.refl _
      · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)
  refine ⟨hins, fun l => ?_⟩
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact List.Perm.trans (hins x _) (List.Perm.cons x ih)

theorem sortByKey_perm {α K : Type} [Ord K] (l : SpecList α) (f : α → K) :
    List.Perm (SpecList.sortByKey l f) l := by
  unfold SpecList.sortByKey
  refine (foldr_ins_perm _ ?_ ?_).2 l
  · intro x; rfl
  · intro x y ys; exact ⟨compare (f x) (f y) == .gt, rfl⟩

private theorem forIn_size_monotone {α : Type}
    (step : α → Size → WfM Size)
    (hmono : ∀ x s s', step x s = .ok s' → s ≤ s')
    (xs : List α) (init final : Size)
    (hrun : (forIn xs init (fun x s => do let s' ← step x s; pure (.yield s'))) = .ok final) :
    init ≤ final ∧
    (∀ x ∈ xs, ∃ s1 s2, init ≤ s1 ∧ step x s1 = .ok s2 ∧ s2 ≤ final) ∧
    xs.Pairwise (fun x y => ∃ s1 s2 s3 s4, init ≤ s1 ∧ step x s1 = .ok s2 ∧ s2 ≤ s3 ∧
      step y s3 = .ok s4 ∧ s4 ≤ final) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hrun
    subst hrun
    exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | cons x xs ih =>
    simp only [List.forIn_cons] at hrun
    obtain ⟨r, hr, hrest⟩ := wf_bind_ok _ _ _ hrun
    obtain ⟨s', hs', hyeq⟩ := wf_bind_ok (step x init) _ _ hr
    simp only [pure, Except.pure, Except.ok.injEq] at hyeq
    subst hyeq
    dsimp only at hrest
    have hle1 : init ≤ s' := hmono x init s' hs'
    obtain ⟨hle2, hmem, hpw⟩ := ih s' hrest
    refine ⟨Nat.le_trans hle1 hle2, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨init, s', Nat.le_refl _, hs', hle2⟩
      · obtain ⟨s1, s2, hs1, hstep, hs2⟩ := hmem y hy
        exact ⟨s1, s2, Nat.le_trans hle1 hs1, hstep, hs2⟩
    · refine List.Pairwise.cons ?_ (hpw.imp fun {a b} ⟨s1, s2, s3, s4, hs1, h1, h23, h2, hs4⟩ =>
        ⟨s1, s2, s3, s4, Nat.le_trans hle1 hs1, h1, h23, h2, hs4⟩)
      intro y hy
      obtain ⟨s3, s4, hs3, hstep, hs4⟩ := hmem y hy
      exact ⟨init, s', s3, s4, Nat.le_refl _, hs', hs3, hstep, hs4⟩

private theorem checkTyLayoutWf_ptr_wide_aligned (T : Type) [Target T] (prog : Program)
    (ptr_type : PtrType)
    (h : (do
      let layout := LayoutStrategy.Sized ((Target.ptrSize T).mulNat 2) (Target.ptrAlign T)
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == (Ty.Ptr ptr_type).metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok ()) :
    ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes == 0 := by
  dsimp only at h
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
  obtain ⟨_, h2, _⟩ := wf_bind_ok _ _ _ h1
  exact ensureWfPure_ok _ _ h2

theorem Ty.wf_ptr_aligned (T : Type) [Target T] (prog : Program) (ptr_type : PtrType)
    (hwf : (Ty.Ptr ptr_type).Wf T prog) (hwide : ptr_type.metaKind ≠ .None) :
    ((Target.ptrSize T).mulNat 2).bytes % (Target.ptrAlign T).bytes == 0 := by
  have hwf' : Ty.checkWf T prog (.Ptr ptr_type) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Ptr ptr_type) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h⟩ := wf_bind_ok _ _ _ hwf'
  cases ptr_type with
  | FnPtr => exact absurd rfl hwide
  | VTablePtr _ => exact absurd rfl hwide
  | Raw mk =>
    cases mk with
    | None => exact absurd rfl hwide
    | ElementCount =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog (.Raw .ElementCount) h
    | VTablePointer tn =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog (.Raw (.VTablePointer tn)) h
  | Ref mutbl pointee =>
    rcases pointee with ⟨lay, inh, uc, frz, unp⟩
    rename_i w left
    clear hwf hwf' w left
    induction lay with
    | Sized _ _ => exact absurd rfl hwide
    | Slice _ _ =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog _ h
    | TraitObject _ =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog _ h
    | Tuple hd tl ih =>
      exact ih (by simpa [PtrType.metaKind, LayoutStrategy.metaKind] using hwide) h
  | Box pointee =>
    rcases pointee with ⟨lay, inh, uc, frz, unp⟩
    rename_i w left
    clear hwf hwf' w left
    induction lay with
    | Sized _ _ => exact absurd rfl hwide
    | Slice _ _ =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog _ h
    | TraitObject _ =>
      exact checkTyLayoutWf_ptr_wide_aligned T prog _ h
    | Tuple hd tl ih =>
      exact ih (by simpa [PtrType.metaKind, LayoutStrategy.metaKind] using hwide) h

theorem Ty.wf_patternedPrim (T : Type) [Target T] (prog : Program) (innerTy : Ty) (pat : PrimPattern)
    (hwf : (Ty.PatternedPrim innerTy pat).Wf T prog) : innerTy.Wf T prog := by
  have hwf' : Ty.checkWf T prog (.PatternedPrim innerTy pat) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.PatternedPrim innerTy pat) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, h1, _⟩ := wf_bind_ok _ _ _ hwf'
  simp [Ty.Wf, h1, Except.isOk, Except.toBool]

theorem Ty.wf_array (T : Type) [Target T] (prog : Program) (elem : Ty) (count : _root_.Int)
    (hwf : (Ty.Array elem count).Wf T prog) :
    0 ≤ count ∧ elem.Wf T prog ∧ ∃ sz al, elem.layout? T = some (.Sized sz al) := by
  have hwf' : Ty.checkWf T prog (.Array elem count) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Array elem count) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, h1, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, h2, hrest2⟩ := wf_bind_ok _ _ _ hrest1
  have hcnt : 0 ≤ count := by
    have hb := ensureWfPure_ok _ _ h1
    exact of_decide_eq_true hb
  have hewf : elem.Wf T prog := by simp [Ty.Wf, h2, Except.isOk, Except.toBool]
  dsimp only at hrest2
  cases hlay : elem.layout? T with
  | none => rw [hlay] at hrest2; cases hrest2
  | some lay =>
    rw [hlay] at hrest2
    cases lay with
    | Sized sz al => exact ⟨hcnt, hewf, sz, al, rfl⟩
    | _ => dsimp only at hrest2; cases hrest2

theorem Ty.wf_union (T : Type) [Target T] (prog : Program)
    (fields : List (Offset × Ty)) (chunks : SpecList (Offset × Size)) (size : Size) (align : Align)
    (hwf : (Ty.Union fields chunks size align).Wf T prog) :
    (∀ c ∈ chunks, c.1.raw + c.2.raw ≤ size.raw) ∧
    chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw) := by
  have hwf' : Ty.checkWf T prog (.Union fields chunks size align) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Union fields chunks size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨final, hloop, hrest2⟩ := wf_bind_ok _ _ _ hrest1
  obtain ⟨_, hfit, _⟩ := wf_bind_ok _ _ _ hrest2
  have hfit' : final.raw ≤ size.raw := of_decide_eq_true (ensureWfPure_ok _ _ hfit)
  let step : Offset × Size → Size → WfM Size := fun (offset, csize) last_end => do
    ensureWfPure (offset ≥ last_end) "Type::Union: chunks are not stored in ascending order"
    pure (offset + csize)
  have hmono : ∀ x s s', step x s = Except.ok s' → s ≤ s' := by
    intro ⟨off, csz⟩ s s' hs
    obtain ⟨_, hge, heq⟩ := wf_bind_ok _ _ _ hs
    have hge' : s.raw ≤ off.raw := of_decide_eq_true (ensureWfPure_ok _ _ hge)
    cases heq
    change s.raw ≤ off.raw + csz.raw
    omega
  have hrun : forIn chunks Size.ZERO (fun x s => do let s' ← step x s; pure (.yield s')) =
      Except.ok final := by
    simpa [step, bind_assoc] using hloop
  obtain ⟨_, hmem, hpw⟩ := forIn_size_monotone step hmono chunks Size.ZERO final hrun
  refine ⟨?_, ?_⟩
  · intro ⟨off, csz⟩ hmem_c
    obtain ⟨s1, s2, _, hs, hs2⟩ := hmem (off, csz) hmem_c
    obtain ⟨_, _, heq⟩ := wf_bind_ok _ _ _ hs
    cases heq
    have h2 : off.raw + csz.raw ≤ final.raw := hs2
    dsimp only; omega
  · refine hpw.imp ?_
    intro ⟨o1, sz1⟩ ⟨o2, sz2⟩ ⟨s1, s2, s3, s4, _, hs1, hs23, hs2, _⟩
    obtain ⟨_, _, heq1⟩ := wf_bind_ok _ _ _ hs1
    obtain ⟨_, hge2, _⟩ := wf_bind_ok _ _ _ hs2
    cases heq1
    have hle1 : o1.raw + sz1.raw ≤ s3.raw := hs23
    have hge2' : s3.raw ≤ o2.raw := of_decide_eq_true (ensureWfPure_ok _ _ hge2)
    dsimp only; omega

private theorem attachTupleFieldsWf_eq_map (T : Type) [Target T] (prog : Program)
    (fields : List (Offset × Ty)) :
    Ty.attachTupleFieldsWf T prog fields =
      fields.map (fun (o, t) => (o, t, Ty.checkWf T prog t)) := by
  induction fields with
  | nil => rfl
  | cons p ps ih =>
    simp [Ty.attachTupleFieldsWf, ih]

theorem Ty.wf_tuple_none (T : Type) [Target T] (prog : Program)
    (sized_fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwf : (Ty.Tuple sized_fields head none).Wf T prog) :
    (∀ f ∈ sized_fields, f.2.Wf T prog ∧
      ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ head.«end».raw) ∧
    sized_fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)) := by
  have hwf' : Ty.checkWf T prog (.Tuple sized_fields head none) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Tuple sized_fields head none) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨final, hloop, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, _, hrest2⟩ := wf_bind_ok _ _ _ hrest1
  obtain ⟨_, _, hrest3⟩ := wf_bind_ok _ _ _ hrest2
  obtain ⟨_, hfit, _⟩ := wf_bind_ok _ _ _ hrest3
  have hfit' : final.raw ≤ head.«end».raw := of_decide_eq_true (ensureWfPure_ok _ _ hfit)
  let step : Offset × Ty × WfM Unit → Size → WfM Size := fun (offset, ty, wfAction) last_end => do
    wfAction
    ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
    let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
    let .Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
    pure (offset + sz)
  have hstep_ok : ∀ o t w s s', step (o, t, w) s = Except.ok s' →
      w = Except.ok () ∧ s.raw ≤ o.raw ∧
      ∃ sz al, t.layout? T = some (.Sized sz al) ∧ s' = o + sz := by
    intro o t w s s' hs
    obtain ⟨_, hw, hs1⟩ := wf_bind_ok _ _ _ hs
    obtain ⟨_, hge, hs2⟩ := wf_bind_ok _ _ _ hs1
    have hge' : s.raw ≤ o.raw := of_decide_eq_true (ensureWfPure_ok _ _ hge)
    cases hlay : t.layout? T with
    | none => rw [hlay] at hs2; cases hs2
    | some lay =>
      rw [hlay] at hs2
      cases lay with
      | Sized sz al =>
        dsimp only at hs2
        cases hs2
        exact ⟨hw, hge', sz, al, rfl, rfl⟩
      | _ => dsimp only at hs2; cases hs2
  have hmono : ∀ x s s', step x s = Except.ok s' → s ≤ s' := by
    intro ⟨o, t, w⟩ s s' hs
    obtain ⟨_, hge, sz, _, _, rfl⟩ := hstep_ok o t w s s' hs
    change s.raw ≤ o.raw + sz.raw; omega
  let keyFn : Offset × Ty × WfM Unit → Offset × Size := fun (offset, ty, _) =>
    let sz := match ty.layout? T with
      | some (.Sized sz _) => sz
      | _ => Size.ZERO
    (offset, sz)
  let sorted := SpecList.sortByKey (Ty.attachTupleFieldsWf T prog sized_fields) keyFn
  have hstep_fun : (fun (x : Offset × Ty × WfM Unit) s => do let s' ← step x s; pure (ForInStep.yield s')) =
      (fun x __s =>
        have last_end := __s
        match x with
        | (offset, ty, wfAction) => do
          wfAction
          ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
          let some lay := ty.layout? T | (do
            throwWf "Type::Tuple: invalid field layout"
            pure (ForInStep.yield last_end))
          let .Sized sz _ := lay | (do
            throwWf "Type::Tuple: unsized field type in head"
            pure (ForInStep.yield last_end))
          have last_end := offset + sz
          pure (ForInStep.yield last_end)) := by
    funext ⟨o, t, w⟩ s
    simp only [step, bind_assoc]
    congr 1; funext _; congr 1; funext _
    cases hlay : t.layout? T with
    | none => rfl
    | some lay => cases lay <;> rfl
  have hrun : forIn sorted Size.ZERO (fun x s => do let s' ← step x s; pure (.yield s')) =
      Except.ok final := by
    rw [hstep_fun]
    exact hloop
  obtain ⟨_, hmem, hpw⟩ := forIn_size_monotone step hmono sorted Size.ZERO final hrun
  have hperm := sortByKey_perm (Ty.attachTupleFieldsWf T prog sized_fields) keyFn
  have hmem_orig : ∀ x ∈ Ty.attachTupleFieldsWf T prog sized_fields, x ∈ sorted :=
    fun x hx => hperm.mem_iff.mpr hx
  refine ⟨?_, ?_⟩
  · intro ⟨o, t⟩ hf
    have hmem_att : (o, t, Ty.checkWf T prog t) ∈ Ty.attachTupleFieldsWf T prog sized_fields := by
      rw [attachTupleFieldsWf_eq_map]
      exact List.mem_map_of_mem hf
    obtain ⟨s1, s2, _, hs, hs2⟩ := hmem _ (hmem_orig _ hmem_att)
    obtain ⟨hw, _, sz, al, hlay, rfl⟩ := hstep_ok o t _ s1 s2 hs
    have h2 : o.raw + sz.raw ≤ final.raw := hs2
    refine ⟨?_, sz, al, hlay, by dsimp only; omega⟩
    simp [Ty.Wf, hw, Except.isOk, Except.toBool]
  · have hpw_sym : sorted.Pairwise (fun a b =>
        ∃ sza ala szb alb, a.2.1.layout? T = some (.Sized sza ala) ∧
          b.2.1.layout? T = some (.Sized szb alb) ∧
          (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)) := by
      refine hpw.imp ?_
      intro ⟨o1, t1, w1⟩ ⟨o2, t2, w2⟩ ⟨s1, s2, s3, s4, _, hs1, hs23, hs2, _⟩
      obtain ⟨_, _, sz1, al1, hlay1, rfl⟩ := hstep_ok o1 t1 w1 s1 s2 hs1
      obtain ⟨_, hge2, sz2, al2, hlay2, _⟩ := hstep_ok o2 t2 w2 s3 s4 hs2
      have hle1 : o1.raw + sz1.raw ≤ s3.raw := hs23
      exact ⟨sz1, al1, sz2, al2, hlay1, hlay2, Or.inl (by dsimp only; omega)⟩
    have hpw_att := (List.Perm.pairwise_iff (fun {a b} h => by
      rcases h with ⟨sza, ala, szb, alb, h1, h2, hor⟩
      exact ⟨szb, alb, sza, ala, h2, h1, hor.symm⟩) hperm).mp hpw_sym
    rw [attachTupleFieldsWf_eq_map, List.pairwise_map] at hpw_att
    exact hpw_att.imp fun {a b} h => by exact h

private theorem checkEnumVariantsWf_mem (T : Type) [Target T] (prog : Program)
    (entries : List (_root_.Int × Variant)) (dt : IntType) (size : Size) (align : Align)
    (h : Ty.checkEnumVariantsWf T prog entries dt size align = Except.ok ()) :
    ∀ d v, (d, v) ∈ entries → v.ty.Wf T prog ∧ ∃ al, v.ty.layout? T = some (.Sized size al) := by
  induction entries with
  | nil => intro d v hm; cases hm
  | cons entry rest ih =>
    intro d v hm
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    unfold Ty.checkEnumVariantsWf at h
    obtain ⟨_, _, hrest1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hv0, hrest2⟩ := wf_bind_ok _ _ _ hrest1
    simp only [List.mem_cons] at hm
    rcases hm with heq | hm
    · cases heq
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, hvwf, hvrest⟩ := wf_bind_ok _ _ _ hv0
      dsimp only at hvrest
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hvrest; cases hvrest
      | some lay =>
        rw [hlay] at hvrest
        cases lay with
        | Sized vsz val =>
          dsimp only at hvrest
          obtain ⟨_, hsz, _⟩ := wf_bind_ok _ _ _ hvrest
          have hsz' : vsz = size := by
            have hbeq := ensureWfPure_ok _ _ hsz
            cases vsz; cases size
            congr; exact beq_iff_eq.mp hbeq
          subst hsz'
          exact ⟨by simp [Ty.Wf, hvwf, Except.isOk, Except.toBool], val, rfl⟩
        | _ => cases hvrest
    · exact ih hrest2 d v hm

theorem Ty.wf_enum (T : Type) [Target T] (prog : Program)
    (variants : SpecMap _root_.Int Variant) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum variants dt disc size align).Wf T prog)
    (d : _root_.Int) (v : Variant) (hget : variants.get d = some v) :
    v.ty.Wf T prog ∧ ∃ al, v.ty.layout? T = some (.Sized size al) := by
  have hwf' : Ty.checkWf T prog (.Enum variants dt disc size align) = Except.ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum variants dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, hen, _⟩ := wf_bind_ok _ _ _ hrest1
  unfold SpecMap.get at hget
  cases hf : variants.entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget
    cases hget
    exact checkEnumVariantsWf_mem T prog variants.entries dt size align hen p.1 p.2 (List.mem_of_find?_eq_some hf)

end LayoutAndWfLemmas

section EncodeLengthLemmas

theorem panic_bind_eq_ret {α β : Type} (t : PanicM α) (f : α → PanicM β) (r : β)
    (h : (t >>= f) = ITree.ret r) : ∃ a, t = ITree.ret a ∧ f a = ITree.ret r := by
  cases t with
  | ret a => exact ⟨a, rfl, h⟩
  | vis q _ => cases q; cases h

theorem assertM_eq_ret (b : _root_.Bool) (msg : String) (r : Unit)
    (h : assertM b msg = ITree.ret r) : b = true := by
  unfold assertM at h
  cases b with
  | false => simp [specPanic] at h
  | true => rfl

theorem unwrapM_eq_ret {α : Type} (o : Option α) (msg : String) (r : α)
    (h : o.unwrapM msg = ITree.ret r) : o = some r := by
  cases o with
  | none => simp [Option.unwrapM, specPanic] at h
  | some a => simp [Option.unwrapM, pure, ITree.pure] at h; subst h; rfl

private theorem encodeTupleFields_length (T : Type) [Target T] {Prov : Type}
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov))
    (h : Ty.encodeTupleFields T fields vals bytes = ITree.ret res) :
    res.length = bytes.length := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at h
      simp [pure, ITree.pure] at h
      subst h; rfl
    | cons _ _ =>
      unfold Ty.encodeTupleFields at h
      simp [specPanic] at h
  | cons f fs ih =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at h
      simp [specPanic] at h
    | cons v vs =>
      unfold Ty.encodeTupleFields at h
      obtain ⟨enc, _, h1⟩ := panic_bind_eq_ret _ _ _ h
      obtain ⟨bytes', hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      have hlen1 := (writeSubsliceAtIndexM_spec bytes enc bytes' f.1.bytes hw).2.2.2
      rw [ih vs bytes' h2, hlen1]

private theorem encodeArrayElems_length (T : Type) [Target T] {Prov : Type}
    (elem : Ty) (elem_size : Size) (vals : List (Value Prov))
    (res : SpecList (AbstractByte Prov))
    (h : Ty.encodeArrayElems T elem elem_size vals = ITree.ret res) :
    res.length = vals.length * elem_size.raw := by
  induction vals generalizing res with
  | nil =>
    unfold Ty.encodeArrayElems at h
    simp [pure, ITree.pure] at h
    subst h; simp
  | cons v vs ih =>
    unfold Ty.encodeArrayElems at h
    obtain ⟨bs, _, h1⟩ := panic_bind_eq_ret _ _ _ h
    obtain ⟨_, ha, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨rbs, hrest, hret⟩ := panic_bind_eq_ret _ _ _ h2
    have hblen : bs.length = elem_size.raw := by
      have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ ha)
      simp only [SpecList.len, Size.bytes] at hb
      exact _root_.Int.ofNat.inj hb
    simp [pure, ITree.pure] at hret
    subst hret
    simp [List.length_append, hblen, ih rbs hrest, Nat.succ_mul, Nat.add_comm]

private theorem forIn_union_write_length {Prov : Type}
    (pairs : List ((Offset × Size) × SpecList (AbstractByte Prov)))
    (bytes res : SpecList (AbstractByte Prov))
    (h : forIn pairs bytes (fun x bytes =>
        match x with
        | ((offset, csize), data) => do
          assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
          let bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
          pure (.yield bytes)) = ITree.ret res) :
    res.length = bytes.length := by
  induction pairs generalizing bytes with
  | nil =>
    simp [List.forIn_nil, pure, ITree.pure] at h
    subst h; rfl
  | cons p ps ih =>
    simp only [List.forIn_cons] at h
    obtain ⟨step, hs, hrest⟩ := panic_bind_eq_ret _ _ _ h
    obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ hs
    obtain ⟨bytes', hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
    simp [pure, ITree.pure] at h2
    subst h2
    have hlen1 := (writeSubsliceAtIndexM_spec bytes p.2 bytes' p.1.1.bytes hw).2.2.2
    rw [ih bytes' hrest, hlen1]

private theorem forIn_encodeDisc_length (T : Type) [Target T] {Prov : Type}
    (entries : List (Offset × (IntType × _root_.Int)))
    (bytes res : SpecList (AbstractByte Prov))
    (h : (forIn entries PUnit.unit
        (fun x (__s : PUnit) =>
          (liftM (encodeIntBytes T x.2.1 (Prov := Prov) x.2.2) : StateT _ PanicM _).bind fun value_bytes =>
            ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
              (liftM (SpecList.writeSubsliceAtIndexM cur x.1.bytes value_bytes) : StateT _ PanicM _).bind fun next =>
                set next).bind fun _ => StateT.pure (ForInStep.yield PUnit.unit))
        bytes) = ITree.ret (PUnit.unit, res)) :
    res.length = bytes.length := by
  induction entries generalizing bytes with
  | nil =>
    simp only [List.forIn_nil] at h
    cases h; rfl
  | cons e es ih =>
    simp only [List.forIn_cons, StateT.bind, bind] at h
    obtain ⟨⟨step, bytes1⟩, hs, hrest⟩ := panic_bind_eq_ret _ _ _ h
    simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.get, get, getThe, MonadStateOf.get, StateT.set, set, MonadStateOf.set,
      StateT.pure, pure, ITree.pure] at hs
    obtain ⟨vbytes_p, hv1, h1⟩ := panic_bind_eq_ret _ _ _ hs
    obtain ⟨vbytes, _, hv2⟩ := panic_bind_eq_ret _ _ _ hv1
    cases hv2
    obtain ⟨cur_p, hc1, h1'⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨cur_p2, hget, hw_bind⟩ := panic_bind_eq_ret _ _ _ hc1
    cases hget
    obtain ⟨bytes2_p, hw1, h2⟩ := panic_bind_eq_ret _ _ _ hw_bind
    obtain ⟨bytes2, hw, hw2⟩ := panic_bind_eq_ret _ _ _ hw1
    cases hw2
    cases h2
    cases h1'
    have hlen1 := (writeSubsliceAtIndexM_spec bytes vbytes bytes2 e.1.bytes hw).2.2.2
    rw [ih bytes2 hrest, hlen1]

theorem PtrType.asWidePair_spec (T : Type) [Target T] (ptr_type : PtrType)
    (res : Option Ty) (h : ptr_type.asWidePair T = ITree.ret res) :
    (res = none ∧ ptr_type.metaKind = .None) ∨
    (∃ flds head, res = some (.Tuple flds head none) ∧ ptr_type.metaKind ≠ .None ∧
      head.«end» = (Target.ptrSize T).mulNat 2 ∧ head.align = Target.ptrAlign T) := by
  unfold PtrType.asWidePair at h
  dsimp only at h
  cases hmk : ptr_type.metaKind with
  | None =>
    rw [hmk] at h
    simp [pure, ITree.pure] at h
    cases h
    exact Or.inl ⟨rfl, rfl⟩
  | ElementCount =>
    rw [hmk] at h
    have hfalse : (PointerMetaKind.ElementCount == PointerMetaKind.None) = false := rfl
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨mlay, _, h1⟩ := panic_bind_eq_ret _ _ _ h
    obtain ⟨msz, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨mal, _, h3⟩ := panic_bind_eq_ret _ _ _ h2
    obtain ⟨_, _, h4⟩ := panic_bind_eq_ret _ _ _ h3
    obtain ⟨_, _, h5⟩ := panic_bind_eq_ret _ _ _ h4
    obtain ⟨tot, hmul, h6⟩ := panic_bind_eq_ret _ _ _ h5
    simp [pure, ITree.pure] at h6
    subst h6
    have htot : tot = (Target.ptrSize T).mulNat 2 := by
      simp only [Size.mulM, Size.fromBytes, Size.bytes] at hmul
      have hnn : ¬ ((_root_.Int.ofNat (Target.ptrSize T).raw * 2) < 0) := by
        have hp : (0 : _root_.Int) ≤ _root_.Int.ofNat (Target.ptrSize T).raw := _root_.Int.natCast_nonneg _
        omega
      simp only [hnn, ↓reduceIte, Option.unwrapM, pure, ITree.pure, ITree.ret.injEq] at hmul
      subst hmul
      cases Target.ptrSize T
      simp only [Size.mulNat]
      congr 1
    exact Or.inr ⟨_, _, rfl, by simp, htot, rfl⟩
  | VTablePointer tn =>
    rw [hmk] at h
    have hfalse : (PointerMetaKind.VTablePointer tn == PointerMetaKind.None) = false := rfl
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨mlay, _, h1⟩ := panic_bind_eq_ret _ _ _ h
    obtain ⟨msz, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨mal, _, h3⟩ := panic_bind_eq_ret _ _ _ h2
    obtain ⟨_, _, h4⟩ := panic_bind_eq_ret _ _ _ h3
    obtain ⟨_, _, h5⟩ := panic_bind_eq_ret _ _ _ h4
    obtain ⟨tot, hmul, h6⟩ := panic_bind_eq_ret _ _ _ h5
    simp [pure, ITree.pure] at h6
    subst h6
    have htot : tot = (Target.ptrSize T).mulNat 2 := by
      simp only [Size.mulM, Size.fromBytes, Size.bytes] at hmul
      have hnn : ¬ ((_root_.Int.ofNat (Target.ptrSize T).raw * 2) < 0) := by
        have hp : (0 : _root_.Int) ≤ _root_.Int.ofNat (Target.ptrSize T).raw := _root_.Int.natCast_nonneg _
        omega
      simp only [hnn, ↓reduceIte, Option.unwrapM, pure, ITree.pure, ITree.ret.injEq] at hmul
      subst hmul
      cases Target.ptrSize T
      simp only [Size.mulNat]
      congr 1
    exact Or.inr ⟨_, _, rfl, by simp, htot, rfl⟩

theorem Ty.encode_length {T : Type} [Target T] {Prov : Type} (prog : Program) :
    ∀ (ty : Ty) (v : Value Prov) (bs : SpecList (AbstractByte Prov)) (sz : Size) (al : Align),
      ty.Wf T prog → ty.layout? T = some (.Sized sz al) →
      runPanic (ty.encode T v) = .ok bs → bs.length = sz.raw
  | .Bool, v, bs, sz, al, _, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.encode at henc
    cases v <;> try simp [specPanic] at henc
    simp [pure, ITree.pure] at henc; subst henc; rfl
  | .Int int_ty, v, bs, sz, al, _, hlay, henc => by
    unfold Ty.layout? at hlay
    cases ha : int_ty.align? T <;> rw [ha] at hlay <;> cases hlay
    unfold Ty.encode at henc
    cases v <;> try (rw [runPanic_eq_ok_iff] at henc; simp [specPanic] at henc)
    exact encodeIntBytes_length T int_ty _ bs ((runPanic_eq_ok_iff _ _).mpr henc)
  | .Ptr ptr_type, v, bs, sz, al, hwf, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    unfold Ty.encode at henc
    cases v <;> try simp [specPanic] at henc
    rename_i ptr
    obtain ⟨wpOpt, hwp, h1⟩ := panic_bind_eq_ret _ _ _ henc
    rcases PtrType.asWidePair_spec T ptr_type wpOpt hwp with ⟨rfl, hmk⟩ | ⟨flds, head, rfl, hmk, hend, hal⟩
    · simp only [Ty.layout?, hmk] at hlay
      cases hlay
      dsimp only at h1
      obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
      exact encodePtr_length T _ bs ((runPanic_eq_ok_iff _ _).mpr h2)
    · have hne : (ptr_type.metaKind == .None) = false := by
        cases hmk' : ptr_type.metaKind with
        | None => exact absurd hmk' hmk
        | ElementCount => rfl
        | VTablePointer _ => rfl
      simp only [Ty.layout?, hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        LayoutStrategy.Sized.injEq] at hlay
      rcases hlay with ⟨rfl, rfl⟩
      dsimp only at h1
      obtain ⟨mval, hmval, h2⟩ := panic_bind_eq_ret _ _ _ h1
      have hdvd := Ty.wf_ptr_aligned T prog ptr_type hwf hmk
      have htot_eq : head.headSizeAndAlign.1 = (Target.ptrSize T).mulNat 2 := by
        unfold TupleHeadLayout.headSizeAndAlign
        rw [hend, hal]
        exact Size.alignTo_eq_self_of_dvd _ _ hdvd
      rw [htot_eq] at h2
      have hwide_ec : ∀ (p : PtrType) (cnt : _root_.Int), p.metaKind = .ElementCount →
          (do
            let bytes0 : SpecList (AbstractByte Prov) :=
              List.replicate ((Target.ptrSize T).mulNat 2).bytesNat AbstractByte.Uninit
            let enc0 ← encodePtr T ptr.thin_pointer
            let bytes1 ← SpecList.writeSubsliceAtIndexM bytes0 Size.ZERO.bytes enc0
            let enc1 ← encodeIntBytes T (IntType.usizeTy T) cnt
            SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1) = ITree.ret bs →
          bs.length = ((Target.ptrSize T).mulNat 2).raw := by
        intro p cnt _ hw
        obtain ⟨enc0, _, h3⟩ := panic_bind_eq_ret _ _ _ hw
        obtain ⟨bytes1, hw1, h4⟩ := panic_bind_eq_ret _ _ _ h3
        obtain ⟨enc1, _, h5⟩ := panic_bind_eq_ret _ _ _ h4
        have hlen1 := (writeSubsliceAtIndexM_spec _ enc0 bytes1 Size.ZERO.bytes hw1).2.2.2
        have hlen2 := (writeSubsliceAtIndexM_spec bytes1 enc1 bs (Target.ptrSize T).bytes h5).2.2.2
        rw [hlen2, hlen1]
        simp [Size.bytesNat]
      have hwide_vt : ∀ (vptr : ThinPointer Prov),
          (do
            let bytes0 : SpecList (AbstractByte Prov) :=
              List.replicate ((Target.ptrSize T).mulNat 2).bytesNat AbstractByte.Uninit
            let enc0 ← encodePtr T ptr.thin_pointer
            let bytes1 ← SpecList.writeSubsliceAtIndexM bytes0 Size.ZERO.bytes enc0
            assertM (vptr.widen none).metadata.isNone "ptr_type and value have mismatching metadata"
            let enc1 ← encodePtr T (vptr.widen none).thin_pointer
            SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1) = ITree.ret bs →
          bs.length = ((Target.ptrSize T).mulNat 2).raw := by
        intro vptr hw
        obtain ⟨enc0, _, h3⟩ := panic_bind_eq_ret _ _ _ hw
        obtain ⟨bytes1, hw1, h4⟩ := panic_bind_eq_ret _ _ _ h3
        obtain ⟨_, _, h4'⟩ := panic_bind_eq_ret _ _ _ h4
        obtain ⟨enc1, _, h5⟩ := panic_bind_eq_ret _ _ _ h4'
        have hlen1 := (writeSubsliceAtIndexM_spec _ enc0 bytes1 Size.ZERO.bytes hw1).2.2.2
        have hlen2 := (writeSubsliceAtIndexM_spec bytes1 enc1 bs (Target.ptrSize T).bytes h5).2.2.2
        rw [hlen2, hlen1]
        simp [Size.bytesNat]
      have hwide_dispatch : ∀ (p : PtrType) (mval' : Value Prov),
          p.metaKind = ptr_type.metaKind →
          ptr_type.metaKind.encodeAsValue ptr.metadata = ITree.ret mval' →
          (do
            let enc0 ← encodePtr T ptr.thin_pointer
            let bytes1 ← SpecList.writeSubsliceAtIndexM
              (List.replicate ((Target.ptrSize T).mulNat 2).bytesNat AbstractByte.Uninit) Size.ZERO.bytes enc0
            let enc1 ← match p.metaKind, mval' with
              | .ElementCount, .Int count => encodeIntBytes T (IntType.usizeTy T) count
              | .VTablePointer _, .Ptr vptr => do
                assertM vptr.metadata.isNone "ptr_type and value have mismatching metadata"
                encodePtr T vptr.thin_pointer
              | _, _ => specPanic "encodeWidePtr: metadata type/value mismatch"
            SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1) = ITree.ret bs →
          bs.length = ((Target.ptrSize T).mulNat 2).raw := by
        intro p mval' hpeq hmval' hw
        cases hmk' : ptr_type.metaKind with
        | None => exact absurd hmk' hmk
        | ElementCount =>
          rw [hmk'] at hmval' hpeq
          cases hmval_c : ptr.metadata <;> rw [hmval_c] at hmval'
          · simp [PointerMetaKind.encodeAsValue, specPanic] at hmval'
          · rename_i pm; cases pm <;> simp [PointerMetaKind.encodeAsValue, pure, ITree.pure, specPanic] at hmval'
            subst hmval'
            rw [hpeq] at hw
            exact hwide_ec p _ hpeq hw
        | VTablePointer tn =>
          rw [hmk'] at hmval' hpeq
          cases hmval_c : ptr.metadata <;> rw [hmval_c] at hmval'
          · simp [PointerMetaKind.encodeAsValue, specPanic] at hmval'
          · rename_i pm; cases pm <;> simp [PointerMetaKind.encodeAsValue, pure, ITree.pure, specPanic] at hmval'
            subst hmval'
            rw [hpeq] at hw
            exact hwide_vt _ hw
      clear hwf henc hwp h1 hne hdvd htot_eq
      cases ptr_type with
      | FnPtr => exact absurd rfl hmk
      | VTablePtr _ => exact absurd rfl hmk
      | Raw mk => exact hwide_dispatch (.Raw mk) mval rfl hmval h2
      | Ref mutbl pointee =>
        rcases pointee with ⟨lay, inh, uc, frz, unp⟩
        induction lay with
        | Sized _ _ => exact absurd rfl hmk
        | Slice _ _ => exact hwide_dispatch _ mval rfl hmval h2
        | TraitObject _ => exact hwide_dispatch _ mval rfl hmval h2
        | Tuple hd tl ih => exact ih hmk hmval h2 hwide_dispatch
      | Box pointee =>
        rcases pointee with ⟨lay, inh, uc, frz, unp⟩
        induction lay with
        | Sized _ _ => exact absurd rfl hmk
        | Slice _ _ => exact hwide_dispatch _ mval rfl hmval h2
        | TraitObject _ => exact hwide_dispatch _ mval rfl hmval h2
        | Tuple hd tl ih => exact ih hmk hmval h2 hwide_dispatch
  | .PatternedPrim innerTy pat, v, bs, sz, al, hwf, hlay, henc => by
    unfold Ty.encode at henc
    exact Ty.encode_length prog innerTy v bs sz al (Ty.wf_patternedPrim T prog innerTy pat hwf) hlay henc
  | .Tuple sized_fields head none, v, bs, sz, al, _, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.encode at henc
    obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ henc
    cases v <;> try simp [specPanic] at h1
    obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
    rw [encodeTupleFields_length T sized_fields _ _ bs h2]
    simp [TupleHeadLayout.headSizeAndAlign, Size.bytesNat]
  | .Tuple _ _ (some _), _, _, _, _, _, hlay, _ => by
    unfold Ty.layout? at hlay
    cases h : Ty.layout? T _ <;> rw [h] at hlay <;> cases hlay
  | .Array elem count, v, bs, sz, al, hwf, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    obtain ⟨hcnt, _, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    have hnlt : ¬ (count < 0) := by omega
    unfold Ty.layout? at hlay
    simp only [hnlt, ↓reduceIte, helay] at hlay
    cases hsb : Size.fromBytes (esz.bytes * count) with
    | none => rw [hsb] at hlay; cases hlay
    | some tsz =>
      rw [hsb] at hlay; cases hlay
      unfold Ty.encode at henc
      cases v <;> try simp [specPanic] at henc
      rename_i vals
      obtain ⟨_, hcnt_eq, h1⟩ := panic_bind_eq_ret _ _ _ henc
      have hlen_vals : vals.length = count.toNat := by
        have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ hcnt_eq)
        simp only [SpecList.len] at hb
        have hce : count = _root_.Int.ofNat count.toNat := (_root_.Int.toNat_of_nonneg hcnt).symm
        rw [hce] at hb
        exact _root_.Int.ofNat.inj hb
      obtain ⟨elay, helay', h2⟩ := panic_bind_eq_ret _ _ _ h1
      rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz al) helay] at helay'
      cases helay'
      obtain ⟨esz', hesz, h3⟩ := panic_bind_eq_ret _ _ _ h2
      cases hesz
      rw [encodeArrayElems_length T elem esz vals bs h3, hlen_vals]
      simp only [Size.fromBytes] at hsb
      have hnn : ¬ (esz.bytes * count < 0) := by
        have h1' : (0 : _root_.Int) ≤ esz.bytes := _root_.Int.natCast_nonneg _
        exact _root_.Int.not_lt.mpr (_root_.Int.mul_nonneg h1' hcnt)
      simp only [hnn, ↓reduceIte, Option.some.injEq] at hsb
      subst hsb
      simp only [Size.bytes]
      have heq : (_root_.Int.ofNat esz.raw * count).toNat = count.toNat * esz.raw := by
        have hce : count = _root_.Int.ofNat count.toNat := (_root_.Int.toNat_of_nonneg hcnt).symm
        conv => lhs; arg 1; arg 2; rw [hce]
        simp only [_root_.Int.ofNat_eq_natCast, ← _root_.Int.natCast_mul, _root_.Int.toNat_natCast]
        exact Nat.mul_comm _ _
      exact heq.symm
  | .Union fields chunks size align, v, bs, sz, al, _, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.encode at henc
    cases v <;> try simp [specPanic] at henc
    obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ henc
    rw [forIn_union_write_length _ _ bs h1]
    simp [Size.bytesNat]
  | .Enum variants dt disc size align, v, bs, sz, al, hwf, hlay, henc => by
    rw [runPanic_eq_ok_iff] at henc
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.encode at henc
    cases v <;> try simp [specPanic] at henc
    rename_i d data
    cases hv : variants.get d with
    | none => rw [hv] at henc; simp at henc
    | some var =>
      rw [hv] at henc
      rcases var with ⟨vty, vtagger⟩
      obtain ⟨hvwf, val, hvlay⟩ := Ty.wf_enum T prog variants dt disc size align hwf d ⟨vty, vtagger⟩ hv
      obtain ⟨bytes0, henc0, h1⟩ := panic_bind_eq_ret _ _ _ henc
      obtain ⟨⟨_, bytes1⟩, hdisc, h2⟩ := panic_bind_eq_ret _ _ _ h1
      cases h2
      unfold encodeDiscriminant at hdisc
      simp only [StateT.run, StateT.bind, bind, pure, StateT.pure, ITree.pure] at hdisc
      obtain ⟨⟨fst_u, b'⟩, hd, hend⟩ := panic_bind_eq_ret _ _ _ hdisc
      cases fst_u
      cases hend
      have hlen0 := Ty.encode_length prog vty data bytes0 size val hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr henc0)
      have hlen1 := forIn_encodeDisc_length T vtagger.entries bytes0 b' hd
      rw [hlen1, hlen0]
  | .Slice _, _, _, _, _, _, hlay, _ => by
    unfold Ty.layout? at hlay
    cases h : Ty.layout? T _ <;> rw [h] at hlay
    · cases hlay
    · rename_i l; cases l <;> cases hlay
  | .TraitObject _, _, _, _, _, _, hlay, _ => by
    unfold Ty.layout? at hlay; cases hlay

end EncodeLengthLemmas

section RoundTripDefs

mutual
  /-- Pure representation validity predicate matching what `Ty.encode`/`Ty.decode` require. -/
  def ValueValid (T : Type) [Target T] (prog : Program) {Prov : Type} : Value Prov → Ty → Prop
    | .Bool _, .Bool => True
    | .Int i, .Int int_ty => int_ty.canRepresent i = true
    | .Ptr ptr, .Ptr ptr_type =>
      SpecInt.inBounds ptr.thin_pointer.addr .Unsigned (Target.ptrSize T) = true ∧
      (match ptr_type.metaKind, ptr.metadata with
       | .None, none => True
       | .ElementCount, some (.ElementCount count) => (IntType.usizeTy T).canRepresent count = true
       | .VTablePointer _, some (.VTablePointer vptr) =>
         SpecInt.inBounds vptr.addr .Unsigned (Target.ptrSize T) = true
       | _, _ => False) ∧
      (match ptr_type.safePointee with
       | some pi => ptr.thin_pointer.addr ≠ 0 ∧ pi.inhabited = true
       | none =>
         match ptr_type with
         | .FnPtr => ptr.thin_pointer.addr ≠ 0
         | _ => True)
    | v, .PatternedPrim innerTy pat =>
      ValueValid T prog v innerTy ∧
      match v, pat with
      | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
      | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
      | _, _ => False
    | .Tuple vals, .Tuple sized_fields _ none =>
      TupleFieldsValid T prog vals sized_fields
    | .Tuple vals, .Array elem count =>
      SpecList.len vals = count ∧ ArrayElemsValid T prog elem vals
    | .Union chunk_data, .Union _ chunks _ _ =>
      chunk_data.length = chunks.length ∧
      (∀ p ∈ chunk_data.zip chunks, SpecList.len p.1 = p.2.2.bytes)
    | .Variant discriminant data, .Enum variants _ _ _ _ =>
      match hvar : variants.get discriminant with
      | none => False
      | some ⟨vty, _⟩ =>
        have _hlt := SpecMap.get_sizeOf_lt variants discriminant hvar
        ValueValid T prog data vty
    | _, _ => False
  termination_by _ ty => (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def TupleFieldsValid (T : Type) [Target T] (prog : Program) {Prov : Type} :
      List (Value Prov) → List (Offset × Ty) → Prop
    | [], [] => True
    | v :: vs, (_, fty) :: fs => ValueValid T prog v fty ∧ TupleFieldsValid T prog vs fs
    | _, _ => False
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  def ArrayElemsValid (T : Type) [Target T] (prog : Program) {Prov : Type}
      (elem : Ty) : List (Value Prov) → Prop
    | [] => True
    | v :: vs => ValueValid T prog v elem ∧ ArrayElemsValid T prog elem vs
  termination_by vs => (sizeOf elem, sizeOf vs)
  decreasing_by
    all_goals (apply Prod.Lex.right; simp_wf; omega)
end

end RoundTripDefs

section ContainerRoundTripHelpers

private theorem optionT_run_bind_some {E : EffectSig} {α β : Type}
    (t : OptionM E α) (a : α) (f : α → OptionM E β)
    (ht : OptionT.run t = ITree.ret (some a)) :
    OptionT.run (t >>= f) = OptionT.run (f a) := by
  simp only [OptionT.run_bind, ht, Option.elimM]
  rfl

private theorem optionT_run_lift_ret {E : EffectSig} {α : Type} (t : ITree E α) (a : α)
    (ht : t = ITree.ret a) :
    OptionT.run (liftM t : OptionM E α) = ITree.ret (some a) := by
  simp [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
    ht, pure, ITree.pure, bind, ITree.bind]

private theorem union_step_spec {Prov : Type} (offset : Offset) (csize : Size)
    (data bytes bytes' : SpecList (AbstractByte Prov))
    (h : (do
        assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
        let bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
        pure (ForInStep.yield bytes)) = ITree.ret (ForInStep.yield bytes')) :
    data.length = csize.raw ∧
    SpecList.writeSubsliceAtIndexM bytes offset.bytes data = ITree.ret bytes' := by
  obtain ⟨_, ha, h1⟩ := panic_bind_eq_ret _ _ _ h
  obtain ⟨b1, hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
  simp only [pure, ITree.pure, ITree.ret.injEq, ForInStep.yield.injEq] at h2
  subst h2
  have hlen : data.length = csize.raw := by
    have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ ha)
    simp only [Size.bytes, SpecList.len] at hb
    exact (_root_.Int.ofNat.inj hb).symm
  exact ⟨hlen, hw⟩

private theorem forIn_union_preserves_disjoint {Prov : Type}
    (pairs : List ((Offset × Size) × SpecList (AbstractByte Prov)))
    (bytes res : SpecList (AbstractByte Prov)) (s len : Nat)
    (hbound : s + len ≤ bytes.length)
    (hdisj : ∀ p ∈ pairs, s + len ≤ p.1.1.raw ∨ p.1.1.raw + p.1.2.raw ≤ s)
    (hrun : forIn pairs bytes (fun x bytes =>
        match x with
        | ((offset, csize), data) => do
          assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
          let bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
          pure (ForInStep.yield bytes)) = ITree.ret res) :
    SpecList.subsliceWithLengthM res (_root_.Int.ofNat s) (_root_.Int.ofNat len) =
      SpecList.subsliceWithLengthM bytes (_root_.Int.ofNat s) (_root_.Int.ofNat len) := by
  induction pairs generalizing bytes with
  | nil =>
    simp only [List.forIn_nil, pure, ITree.pure, ITree.ret.injEq] at hrun
    subst hrun; rfl
  | cons p ps ih =>
    rcases p with ⟨⟨off, csz⟩, data⟩
    simp only [List.forIn_cons] at hrun
    obtain ⟨step, hs, hrest⟩ := panic_bind_eq_ret _ _ _ hrun
    cases step with
    | done d =>
      obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ hs
      obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
      simp [pure, ITree.pure] at h2
    | yield bytes1 =>
      obtain ⟨hdlen, hw⟩ := union_step_spec off csz data bytes bytes1 hs
      have hlen1 := (writeSubsliceAtIndexM_spec bytes data bytes1 off.bytes hw).2.2.2
      have hdisj0 := hdisj ((off, csz), data) (by simp)
      have hdisj' : s + len ≤ off.bytes.toNat ∨ off.bytes.toNat + data.length ≤ s := by
        simpa [Size.bytes, hdlen] using hdisj0
      have hpres := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes data bytes1
        off.bytes (_root_.Int.ofNat s) (_root_.Int.ofNat len) hw
        (_root_.Int.natCast_nonneg _) (_root_.Int.natCast_nonneg _)
        (by simpa using hbound) (by simpa using hdisj')
      have ih' := ih bytes1 (by rw [hlen1]; exact hbound)
        (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) hrest
      rw [ih', hpres]

private theorem union_chunks_roundtrip {Prov : Type}
    (chunks : List (Offset × Size)) (chunk_data : List (SpecList (AbstractByte Prov)))
    (bytes res : SpecList (AbstractByte Prov))
    (hlen : chunk_data.length = chunks.length)
    (hbounds : ∀ c ∈ chunks, c.1.raw + c.2.raw ≤ bytes.length)
    (hpw : chunks.Pairwise (fun a b => a.1.raw + a.2.raw ≤ b.1.raw))
    (hrun : forIn (chunks.zip chunk_data) bytes (fun x bytes =>
        match x with
        | ((offset, csize), data) => do
          assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
          let bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
          pure (ForInStep.yield bytes)) = ITree.ret res) :
    OptionT.run (chunks.mapM (fun (offset, csize) =>
      (liftM (res.subsliceWithLengthM offset.bytes csize.bytes) : OptionM PanicSig (SpecList (AbstractByte Prov))))) =
      ITree.ret (some chunk_data) := by
  induction chunks generalizing chunk_data bytes with
  | nil =>
    cases chunk_data with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases chunk_data with
    | nil => simp at hlen
    | cons d ds =>
      rcases c with ⟨off, csz⟩
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.forIn_cons] at hrun
      obtain ⟨step, hs, hrest⟩ := panic_bind_eq_ret _ _ _ hrun
      cases step with
      | done _ =>
        obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ hs
        obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
        simp [pure, ITree.pure] at h2
      | yield bytes1 =>
        obtain ⟨hdlen, hw⟩ := union_step_spec off csz d bytes bytes1 hs
        have hlen1 := (writeSubsliceAtIndexM_spec bytes d bytes1 off.bytes hw).2.2.2
        have hcb0 := hbounds (off, csz) (by simp)
        have hpw_head := (List.pairwise_cons.mp hpw).1
        have hpw_tail := (List.pairwise_cons.mp hpw).2
        have hdisj : ∀ p ∈ cs.zip ds, off.raw + csz.raw ≤ p.1.1.raw ∨ p.1.1.raw + p.1.2.raw ≤ off.raw := by
          intro p hp
          have hmem1 := List.of_mem_zip hp |>.1
          exact Or.inl (hpw_head p.1 hmem1)
        have hsame := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes d bytes1 off.bytes hw
        have hpres := forIn_union_preserves_disjoint (cs.zip ds) bytes1 res off.raw csz.raw
          (by rw [hlen1]; exact hcb0) hdisj hrest
        have hsub0 : SpecList.subsliceWithLengthM res off.bytes csz.bytes = ITree.ret d := by
          change SpecList.subsliceWithLengthM res (_root_.Int.ofNat off.raw) (_root_.Int.ofNat csz.raw) = _
          rw [hpres]
          have hsame' : SpecList.subsliceWithLengthM bytes1 off.bytes (_root_.Int.ofNat d.length) = ITree.ret d := hsame
          rw [← hdlen]
          exact hsame'
        have hih := ih ds bytes1 hlen (fun c' hc' => by rw [hlen1]; exact hbounds c' (List.mem_cons_of_mem _ hc'))
          hpw_tail hrest
        simp only [List.mapM_cons]
        rw [optionT_run_bind_some _ d _ (optionT_run_lift_ret _ d hsub0)]
        rw [optionT_run_bind_some _ ds _ hih]
        rfl

private theorem decodeArrayElems_encodeArrayElems (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (elem : Ty) (elem_size : Size)
    (vals : List (Value Prov)) (pref restBytes : SpecList (AbstractByte Prov)) (idx : Nat)
    (hpref : pref.length = idx * elem_size.raw)
    (henc : Ty.encodeArrayElems T elem elem_size vals = ITree.ret restBytes)
    (hdec : ∀ v ∈ vals, ∀ bs,
      Ty.encode T elem v = ITree.ret bs →
      OptionT.run (Ty.decode T elem bs) = ITree.ret (some v)) :
    OptionT.run (Ty.decodeArrayElems T (pref ++ restBytes) elem elem_size idx vals.length) =
      ITree.ret (some vals) := by
  induction vals generalizing pref idx restBytes with
  | nil =>
    unfold Ty.encodeArrayElems at henc
    simp [pure, ITree.pure] at henc
    subst henc
    simp [Ty.decodeArrayElems]; rfl
  | cons v vs ih =>
    unfold Ty.encodeArrayElems at henc
    obtain ⟨vbytes, hev, h1⟩ := panic_bind_eq_ret _ _ _ henc
    obtain ⟨_, ha, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨tailBytes, htail, h3⟩ := panic_bind_eq_ret _ _ _ h2
    simp only [pure, ITree.pure, ITree.ret.injEq] at h3
    subst h3
    have hvlen : vbytes.length = elem_size.raw := by
      have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ ha)
      simp only [SpecList.len, Size.bytes] at hb
      exact _root_.Int.ofNat.inj hb
    have hsub : SpecList.subsliceWithLengthM (pref ++ (vbytes ++ tailBytes))
        (_root_.Int.ofNat idx * elem_size.bytes) elem_size.bytes = ITree.ret vbytes := by
      have h1' : _root_.Int.ofNat idx * elem_size.bytes = _root_.Int.ofNat pref.length := by
        rw [hpref]; simp only [Size.bytes, _root_.Int.ofNat_eq_natCast, _root_.Int.natCast_mul]
      have h2' : elem_size.bytes = _root_.Int.ofNat vbytes.length := by
        rw [hvlen]; rfl
      rw [h1', h2', ← List.append_assoc]
      exact subsliceWithLengthM_append_middle pref vbytes tailBytes
    have hdv := hdec v (by simp) vbytes hev
    have hih := ih (pref ++ vbytes) tailBytes (idx + 1)
      (by simp [List.length_append, hpref, hvlen, Nat.succ_mul]) htail
      (fun w hw => hdec w (List.mem_cons_of_mem _ hw))
    unfold Ty.decodeArrayElems
    simp only [List.length_cons]
    rw [optionT_run_bind_some _ vbytes _ (optionT_run_lift_ret _ vbytes hsub)]
    rw [optionT_run_bind_some _ v _ hdv]
    have hlen_app : pref ++ (vbytes ++ tailBytes) = (pref ++ vbytes) ++ tailBytes :=
      (List.append_assoc _ _ _).symm
    rw [hlen_app]
    rw [optionT_run_bind_some _ vs _ hih]
    rfl

private theorem encodeTupleFields_preserves_disjoint (T : Type) [Target T] {Prov : Type} (prog : Program)
    (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov)) (s len : Nat)
    (hbound : s + len ≤ bytes.length)
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hdisj : ∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) →
      s + len ≤ f.1.raw ∨ f.1.raw + sz.raw ≤ s)
    (hrun : Ty.encodeTupleFields T fields vals bytes = ITree.ret res) :
    SpecList.subsliceWithLengthM res (_root_.Int.ofNat s) (_root_.Int.ofNat len) =
      SpecList.subsliceWithLengthM bytes (_root_.Int.ofNat s) (_root_.Int.ofNat len) := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at hrun
      simp [pure, ITree.pure] at hrun
      subst hrun; rfl
    | cons _ _ =>
      unfold Ty.encodeTupleFields at hrun
      simp [specPanic] at hrun
  | cons f fs ih =>
    cases vals with
    | nil =>
      unfold Ty.encodeTupleFields at hrun
      simp [specPanic] at hrun
    | cons v vs =>
      rcases f with ⟨off, fty⟩
      unfold Ty.encodeTupleFields at hrun
      obtain ⟨enc, henc, h1⟩ := panic_bind_eq_ret _ _ _ hrun
      obtain ⟨bytes1, hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      have hlen1 := (writeSubsliceAtIndexM_spec bytes enc bytes1 off.bytes hw).2.2.2
      have hfwf0 := hfwf (off, fty) (by simp)
      obtain ⟨fsz, fal, hlay0⟩ := hflay (off, fty) (by simp)
      have helen := Ty.encode_length prog fty v enc fsz fal hfwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc)
      have hdisj0 := hdisj (off, fty) (by simp) fsz fal hlay0
      have hdisj' : s + len ≤ off.bytes.toNat ∨ off.bytes.toNat + enc.length ≤ s := by
        simpa [Size.bytes, helen] using hdisj0
      have hpres := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes enc bytes1
        off.bytes (_root_.Int.ofNat s) (_root_.Int.ofNat len) hw
        (_root_.Int.natCast_nonneg _) (_root_.Int.natCast_nonneg _)
        (by simpa using hbound) (by simpa using hdisj')
      have ih' := ih vs bytes1 (by rw [hlen1]; exact hbound)
        (fun q hq => hfwf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hflay q (List.mem_cons_of_mem _ hq))
        (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) h2
      rw [ih', hpres]

private theorem decodeTupleFields_encodeTupleFields (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (prog : Program) (fields : List (Offset × Ty)) (vals : List (Value Prov))
    (bytes res : SpecList (AbstractByte Prov))
    (hval : TupleFieldsValid T prog vals fields)
    (hfwf : ∀ f ∈ fields, f.2.Wf T prog)
    (hflay : ∀ f ∈ fields, ∃ sz al, f.2.layout? T = some (.Sized sz al))
    (hbounds : ∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) → f.1.raw + sz.raw ≤ bytes.length)
    (hpw : fields.Pairwise (fun a b =>
      ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧
        (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)))
    (hrun : Ty.encodeTupleFields T fields vals bytes = ITree.ret res)
    (hdec : ∀ f ∈ fields, ∀ (v : Value Prov) (bs : SpecList (AbstractByte Prov)),
      ValueValid T prog v f.2 → Ty.encode T f.2 v = ITree.ret bs →
      OptionT.run (Ty.decode T f.2 bs) = ITree.ret (some v)) :
    OptionT.run (Ty.decodeTupleFields T res fields) = ITree.ret (some vals) := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil => simp [Ty.decodeTupleFields]; rfl
    | cons _ _ => unfold TupleFieldsValid at hval; exact False.elim hval
  | cons f fs ih =>
    cases vals with
    | nil => unfold TupleFieldsValid at hval; exact False.elim hval
    | cons v vs =>
      rcases f with ⟨off, fty⟩
      unfold TupleFieldsValid at hval
      unfold Ty.encodeTupleFields at hrun
      obtain ⟨enc, henc, h1⟩ := panic_bind_eq_ret _ _ _ hrun
      obtain ⟨bytes1, hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
      have hlen1 := (writeSubsliceAtIndexM_spec bytes enc bytes1 off.bytes hw).2.2.2
      have hfwf0 := hfwf (off, fty) (by simp)
      obtain ⟨fsz, fal, hlay0⟩ := hflay (off, fty) (by simp)
      have helen := Ty.encode_length prog fty v enc fsz fal hfwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc)
      have hbd0 := hbounds (off, fty) (by simp) fsz fal hlay0
      have hpw_head := (List.pairwise_cons.mp hpw).1
      have hpw_tail := (List.pairwise_cons.mp hpw).2
      have hdisj : ∀ q ∈ fs, ∀ sz al, q.2.layout? T = some (.Sized sz al) →
          off.raw + fsz.raw ≤ q.1.raw ∨ q.1.raw + sz.raw ≤ off.raw := by
        intro q hq sz al hqlay
        obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hpw_head q hq
        rw [hlay0] at ha; cases ha
        rw [hqlay] at hb; cases hb
        exact hor
      have hsame := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes enc bytes1 off.bytes hw
      have hpres := encodeTupleFields_preserves_disjoint T prog fs vs bytes1 res off.raw fsz.raw
        (by rw [hlen1]; exact hbd0)
        (fun q hq => hfwf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hflay q (List.mem_cons_of_mem _ hq))
        hdisj h2
      have hsub0 : SpecList.subsliceWithLengthM res off.bytes fsz.bytes = ITree.ret enc := by
        change SpecList.subsliceWithLengthM res (_root_.Int.ofNat off.raw) (_root_.Int.ofNat fsz.raw) = _
        rw [hpres]
        have hsame' : SpecList.subsliceWithLengthM bytes1 off.bytes (_root_.Int.ofNat enc.length) = ITree.ret enc := hsame
        rw [← helen]
        exact hsame'
      have hlay_ret := Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hlay0
      have hdv := hdec (off, fty) (by simp) v enc hval.1 henc
      have hih := ih vs bytes1 hval.2
        (fun q hq => hfwf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hflay q (List.mem_cons_of_mem _ hq))
        (fun q hq sz al hqlay => by rw [hlen1]; exact hbounds q (List.mem_cons_of_mem _ hq) sz al hqlay)
        hpw_tail h2 (fun q hq => hdec q (List.mem_cons_of_mem _ hq))
      unfold Ty.decodeTupleFields
      rw [optionT_run_bind_some _ (.Sized fsz fal) _ (optionT_run_lift_ret _ _ hlay_ret)]
      rw [optionT_run_bind_some _ fsz _ (optionT_run_lift_ret _ fsz (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ enc _ (optionT_run_lift_ret _ enc hsub0)]
      rw [optionT_run_bind_some _ v _ hdv]
      rw [optionT_run_bind_some _ vs _ hih]
      rfl

private theorem widePtr_asWidePair_metaLayout (T : Type) [Target T] (ptr_type : PtrType)
    (flds : List (Offset × Ty)) (head : TupleHeadLayout)
    (hwp : ptr_type.asWidePair T = ITree.ret (some (.Tuple flds head none))) :
    ∃ mlay mal, (ptr_type.metaKind.ty T).layout T = ITree.ret mlay ∧
      mlay = .Sized (Target.ptrSize T) mal := by
  unfold PtrType.asWidePair at hwp
  dsimp only at hwp
  split at hwp
  · simp [pure, ITree.pure] at hwp
  · obtain ⟨mlay, hmlay, h1⟩ := panic_bind_eq_ret _ _ _ hwp
    obtain ⟨msz, hmsz, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨mal, hmal, h3⟩ := panic_bind_eq_ret _ _ _ h2
    obtain ⟨_, hsz_eq, _⟩ := panic_bind_eq_ret _ _ _ h3
    have hmsz_eq : msz = Target.ptrSize T := by
      have hb := assertM_eq_ret _ _ _ hsz_eq
      cases msz; cases htp : Target.ptrSize T; rw [htp] at hb
      congr; exact beq_iff_eq.mp hb
    cases mlay with
    | Sized s a =>
      simp [LayoutStrategy.expectSize, pure, ITree.pure] at hmsz
      subst hmsz; subst hmsz_eq
      exact ⟨.Sized (Target.ptrSize T) a, a, hmlay, rfl⟩
    | _ => simp [LayoutStrategy.expectSize, specPanic] at hmsz

private theorem widePtr_subslices (T : Type) [Target T] {Prov : Type}
    (total_end : Size) (hle : 2 * (Target.ptrSize T).raw ≤ total_end.raw)
    (enc0 enc1 bytes1 bs : SpecList (AbstractByte Prov))
    (hlen0 : enc0.length = (Target.ptrSize T).raw)
    (hlen1 : enc1.length = (Target.ptrSize T).raw)
    (hw1 : SpecList.writeSubsliceAtIndexM
        (List.replicate total_end.bytesNat AbstractByte.Uninit) Size.ZERO.bytes enc0 = ITree.ret bytes1)
    (hw2 : SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1 = ITree.ret bs) :
    bs.length = total_end.raw ∧
    SpecList.subsliceWithLengthM bs Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret enc0 ∧
    SpecList.subsliceWithLengthM bs (Target.ptrSize T).bytes (Target.ptrSize T).bytes = ITree.ret enc1 := by
  have hlen_b1 := (writeSubsliceAtIndexM_spec _ enc0 bytes1 Size.ZERO.bytes hw1).2.2.2
  have hlen_bs := (writeSubsliceAtIndexM_spec bytes1 enc1 bs (Target.ptrSize T).bytes hw2).2.2.2
  simp only [List.length_replicate, Size.bytesNat] at hlen_b1
  have hlen_bs' : bs.length = total_end.raw := by rw [hlen_bs, hlen_b1]
  have hsame0 := subsliceWithLengthM_writeSubsliceAtIndexM_same _ enc0 bytes1 Size.ZERO.bytes hw1
  have hdisj : (0 : Nat) + (Target.ptrSize T).raw ≤ (Target.ptrSize T).raw ∨
      (Target.ptrSize T).raw + enc1.length ≤ 0 := Or.inl (by omega)
  have hpres0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes1 enc1 bs
    (Target.ptrSize T).bytes Size.ZERO.bytes (Target.ptrSize T).bytes hw2
    (_root_.Int.natCast_nonneg 0) (_root_.Int.natCast_nonneg _)
    (by rw [hlen_b1]; simp [Size.ZERO, Size.bytes]; omega)
    (by simp only [Size.ZERO, Size.bytes]; exact hdisj)
  have hsub0 : SpecList.subsliceWithLengthM bs Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret enc0 := by
    rw [hpres0]
    have hsame0' : SpecList.subsliceWithLengthM bytes1 Size.ZERO.bytes (_root_.Int.ofNat enc0.length) =
        ITree.ret enc0 := hsame0
    simpa [hlen0, Size.bytes] using hsame0'
  have hsame1 := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes1 enc1 bs (Target.ptrSize T).bytes hw2
  have hsub1 : SpecList.subsliceWithLengthM bs (Target.ptrSize T).bytes (Target.ptrSize T).bytes =
      ITree.ret enc1 := by
    have hsame1' : SpecList.subsliceWithLengthM bs (Target.ptrSize T).bytes (_root_.Int.ofNat enc1.length) =
        ITree.ret enc1 := hsame1
    simpa [hlen1, Size.bytes] using hsame1'
  exact ⟨hlen_bs', hsub0, hsub1⟩

private theorem ptr_wide_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ptr_type : PtrType) (ptr : Pointer Prov) (flds : List (Offset × Ty)) (head : TupleHeadLayout)
    (bs : SpecList (AbstractByte Prov))
    (hwp : ptr_type.asWidePair T = ITree.ret (some (.Tuple flds head none)))
    (hwide : ptr_type.metaKind ≠ .None)
    (hend : head.«end» = (Target.ptrSize T).mulNat 2)
    (henc : (do
      let meta_data_value ← ptr_type.metaKind.encodeAsValue ptr.metadata
      let bytes0 : SpecList (AbstractByte Prov) :=
        List.replicate head.headSizeAndAlign.1.bytesNat AbstractByte.Uninit
      let enc0 ← encodePtr T ptr.thin_pointer
      let bytes1 ← SpecList.writeSubsliceAtIndexM bytes0 Size.ZERO.bytes enc0
      let enc1 ← match ptr_type.metaKind, meta_data_value with
        | .ElementCount, .Int count => encodeIntBytes T (IntType.usizeTy T) count
        | .VTablePointer _, .Ptr vptr => do
          assertM vptr.metadata.isNone "ptr_type and value have mismatching metadata"
          encodePtr T vptr.thin_pointer
        | _, _ => specPanic "encodeWidePtr: metadata type/value mismatch"
      SpecList.writeSubsliceAtIndexM bytes1 (Target.ptrSize T).bytes enc1) = ITree.ret bs) :
    OptionT.run (do
      if bs.len != head.headSizeAndAlign.1.bytes then
        liftM (specPanic "decode of Type::Tuple with invalid length")
      let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
      let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
      let thin_sub ← liftM (bs.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
      let thin_ptr ← decodePtr T thin_sub
      let kind := ptr_type.metaKind
      let meta_ty := kind.ty T
      let meta_lay ← liftM (meta_ty.layout T)
      let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
      let meta_sub ← liftM (bs.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
      let metaVal : Value Prov ← match kind with
        | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
        | .ElementCount => do
          let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub
          pure (.Int i)
        | .VTablePointer _ => do
          let vp ← decodePtr T meta_sub
          pure (.Ptr (vp.widen none))
      let metaRes ← liftM (kind.decodeValue metaVal)
      liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
      return thin_ptr.widen metaRes) = ITree.ret (some ptr) := by
  have hle : 2 * (Target.ptrSize T).raw ≤ head.headSizeAndAlign.1.raw := by
    unfold TupleHeadLayout.headSizeAndAlign
    rw [hend]
    have h1 := Size.le_alignTo ((Target.ptrSize T).mulNat 2) head.align
    change (Target.ptrSize T).raw * 2 ≤ (((Target.ptrSize T).mulNat 2).alignTo head.align).raw at h1
    dsimp only
    omega
  obtain ⟨mlay, mal, hmlay, rfl⟩ := widePtr_asWidePair_metaLayout T ptr_type flds head hwp
  obtain ⟨mval, hmval, h1⟩ := panic_bind_eq_ret _ _ _ henc
  obtain ⟨enc0, henc0, h2⟩ := panic_bind_eq_ret _ _ _ h1
  obtain ⟨bytes1, hw1, h3⟩ := panic_bind_eq_ret _ _ _ h2
  have hlen0 := encodePtr_length T ptr.thin_pointer enc0 ((runPanic_eq_ok_iff _ _).mpr henc0)
  have hdec0 := decodePtr_encodePtr_ret T ptr.thin_pointer enc0 ((runPanic_eq_ok_iff _ _).mpr henc0)
  have hthin_lay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  cases hmk : ptr_type.metaKind <;> rw [hmk] at hmval h3 hmlay
  · exact absurd hmk hwide
  · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval
    · simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
    · rename_i pm; cases pm <;> simp [PointerMetaKind.encodeAsValue, pure, ITree.pure, specPanic] at hmval
      rename_i cnt; subst hmval
      dsimp only at h3
      obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h3
      have hlen1 := encodeIntBytes_length T (IntType.usizeTy T) cnt enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
      have hdec1 := decodeIntBytes_encodeIntBytes_ret T (IntType.usizeTy T) cnt enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
      obtain ⟨hbs_len, hsub0, hsub1⟩ := widePtr_subslices T head.headSizeAndAlign.1 hle
        enc0 enc1 bytes1 bs hlen0 hlen1 hw1 hw2
      have hbs_ne : (bs.len != head.headSizeAndAlign.1.bytes) = false := by
        simp [SpecList.len, Size.bytes, hbs_len]
      simp only [hbs_ne, Bool.false_eq_true, ↓reduceIte]
      rw [optionT_run_bind_some _ (.Sized (Target.ptrSize T) (Target.ptrAlign T)) _
        (optionT_run_lift_ret _ _ hthin_lay)]
      rw [optionT_run_bind_some _ (Target.ptrSize T) _
        (optionT_run_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ enc0 _ (optionT_run_lift_ret _ _ hsub0)]
      rw [optionT_run_bind_some _ ptr.thin_pointer _ hdec0]
      rw [optionT_run_bind_some _ (.Sized (Target.ptrSize T) mal) _ (optionT_run_lift_ret _ _ hmlay)]
      rw [optionT_run_bind_some _ (Target.ptrSize T) _
        (optionT_run_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ enc1 _ (optionT_run_lift_ret _ _ hsub1)]
      rw [optionT_run_bind_some _ cnt _ hdec1]
      simp only [pure_bind]
      rw [optionT_run_bind_some _ (some (PointerMeta.ElementCount cnt)) _
        (optionT_run_lift_ret _ _ (by simp [PointerMetaKind.decodeValue, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ () _
        (optionT_run_lift_ret _ () (by simp [assertM, pure, ITree.pure]))]
      cases ptr; simp at hm_c; subst hm_c; rfl
  · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval
    · simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
    · rename_i pm; cases pm <;> simp [PointerMetaKind.encodeAsValue, pure, ITree.pure, specPanic] at hmval
      rename_i vptr; subst hmval
      dsimp only at h3
      obtain ⟨_, _, h3'⟩ := panic_bind_eq_ret _ _ _ h3
      obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h3'
      have hlen1 := encodePtr_length T vptr enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
      have hdec1 := decodePtr_encodePtr_ret T vptr enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
      obtain ⟨hbs_len, hsub0, hsub1⟩ := widePtr_subslices T head.headSizeAndAlign.1 hle
        enc0 enc1 bytes1 bs hlen0 hlen1 hw1 hw2
      have hbs_ne : (bs.len != head.headSizeAndAlign.1.bytes) = false := by
        simp [SpecList.len, Size.bytes, hbs_len]
      simp only [hbs_ne, Bool.false_eq_true, ↓reduceIte]
      rw [optionT_run_bind_some _ (.Sized (Target.ptrSize T) (Target.ptrAlign T)) _
        (optionT_run_lift_ret _ _ hthin_lay)]
      rw [optionT_run_bind_some _ (Target.ptrSize T) _
        (optionT_run_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ enc0 _ (optionT_run_lift_ret _ _ hsub0)]
      rw [optionT_run_bind_some _ ptr.thin_pointer _ hdec0]
      rw [optionT_run_bind_some _ (.Sized (Target.ptrSize T) mal) _ (optionT_run_lift_ret _ _ hmlay)]
      rw [optionT_run_bind_some _ (Target.ptrSize T) _
        (optionT_run_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ enc1 _ (optionT_run_lift_ret _ _ hsub1)]
      rw [optionT_run_bind_some _ vptr _ hdec1]
      simp only [pure_bind]
      rw [optionT_run_bind_some _ (some (PointerMeta.VTablePointer vptr)) _
        (optionT_run_lift_ret _ _ (by simp [PointerMetaKind.decodeValue, ThinPointer.widen, pure, ITree.pure]))]
      rw [optionT_run_bind_some _ () _
        (optionT_run_lift_ret _ () (by simp [assertM, pure, ITree.pure]))]
      cases ptr; simp at hm_c; subst hm_c; rfl

end ContainerRoundTripHelpers

section MainRoundTrip

theorem union_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (prog : Program) (fields : List (Offset × Ty)) (chunks : SpecList (Offset × Size))
    (size : Size) (align : Align) (v : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (henc : runPanic ((Ty.Union fields chunks size align).encode T v) = .ok bs) :
    OptionT.run ((Ty.Union fields chunks size align).decode T bs) = ITree.ret (some v) := by
  have hlen_bs := Ty.encode_length prog (.Union fields chunks size align) v bs size align hwf rfl henc
  rw [runPanic_eq_ok_iff] at henc
  unfold Ty.encode at henc
  cases v <;> try simp [specPanic] at henc
  rename_i chunk_data
  obtain ⟨_, hclen, hfor⟩ := panic_bind_eq_ret _ _ _ henc
  have hclen' : chunk_data.length = chunks.length := by
    have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ hclen)
    simp only [SpecList.len] at hb
    exact _root_.Int.ofNat.inj hb
  obtain ⟨hbounds, hpw⟩ := Ty.wf_union T prog fields chunks size align hwf
  have hmap := union_chunks_roundtrip chunks chunk_data
    (List.replicate size.bytesNat AbstractByte.Uninit) bs hclen'
    (fun c hc => by simp [Size.bytesNat]; exact hbounds c hc) hpw hfor
  unfold Ty.decode
  have hne : (bs.len != size.bytes) = false := by
    simp [SpecList.len, Size.bytes, hlen_bs]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [optionT_run_bind_some _ chunk_data _ hmap]
  rfl

private theorem array_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (prog : Program) (elem : Ty) (count : _root_.Int) (vals : List (Value Prov))
    (bs : SpecList (AbstractByte Prov))
    (hwf : (Ty.Array elem count).Wf T prog)
    (henc : Ty.encode T (.Array elem count) (.Tuple vals) = ITree.ret bs)
    (hdec : ∀ w ∈ vals, ∀ wbs,
      Ty.encode T elem w = ITree.ret wbs →
      OptionT.run (Ty.decode T elem wbs) = ITree.ret (some w)) :
    OptionT.run (Ty.decode T (.Array elem count) bs) = ITree.ret (some (.Tuple vals)) := by
  obtain ⟨hcnt, _, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
  unfold Ty.encode at henc
  obtain ⟨_, hcnt_eq, h1⟩ := panic_bind_eq_ret _ _ _ henc
  have hlen_vals : vals.length = count.toNat := by
    have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ hcnt_eq)
    simp only [SpecList.len] at hb
    have hce : count = _root_.Int.ofNat count.toNat := (_root_.Int.toNat_of_nonneg hcnt).symm
    rw [hce] at hb
    exact _root_.Int.ofNat.inj hb
  obtain ⟨elay, helay', h2⟩ := panic_bind_eq_ret _ _ _ h1
  rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay] at helay'
  cases helay'
  obtain ⟨esz', hesz, h3⟩ := panic_bind_eq_ret _ _ _ h2
  cases hesz
  have hbs_len := encodeArrayElems_length T elem esz vals bs h3
  have hmul : esz.mulM count = ITree.ret ⟨count.toNat * esz.raw⟩ := by
    simp only [Size.mulM, Size.fromBytes, Size.bytes]
    have hnn : ¬ (_root_.Int.ofNat esz.raw * count < 0) := by
      have h1' : (0 : _root_.Int) ≤ _root_.Int.ofNat esz.raw := _root_.Int.natCast_nonneg _
      exact _root_.Int.not_lt.mpr (_root_.Int.mul_nonneg h1' hcnt)
    simp only [hnn, ↓reduceIte, Option.unwrapM, pure, ITree.pure, ITree.ret.injEq]
    congr 1
    have hce : count = _root_.Int.ofNat count.toNat := (_root_.Int.toNat_of_nonneg hcnt).symm
    conv => lhs; arg 1; arg 2; rw [hce]
    simp only [_root_.Int.ofNat_eq_natCast, ← _root_.Int.natCast_mul, _root_.Int.toNat_natCast]
    exact Nat.mul_comm _ _
  have hde := decodeArrayElems_encodeArrayElems T elem esz vals [] bs 0 (by simp) h3 hdec
  rw [List.nil_append, hlen_vals] at hde
  unfold Ty.decode
  rw [optionT_run_bind_some _ (.Sized esz eal) _
    (optionT_run_lift_ret _ _ (Ty.layout_eq_ret_of_layout? T elem (.Sized esz eal) helay))]
  rw [optionT_run_bind_some _ esz _
    (optionT_run_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
  rw [optionT_run_bind_some _ ⟨count.toNat * esz.raw⟩ _ (optionT_run_lift_ret _ _ hmul)]
  have hbs_ne : (bs.len != (⟨count.toNat * esz.raw⟩ : Size).bytes) = false := by
    simp [SpecList.len, Size.bytes, hbs_len, hlen_vals]
  simp only [hbs_ne, Bool.false_eq_true, ↓reduceIte]
  rw [optionT_run_bind_some _ vals _ hde]
  rfl

theorem bool_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (b : _root_.Bool) (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (Ty.encode T .Bool (.Bool b)) = .ok bs) :
    OptionT.run (Ty.decode T .Bool bs) = ITree.ret (some (.Bool b)) := by
  rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc
  simp [pure, ITree.pure] at henc; subst henc
  cases b <;> (
    unfold Ty.decode
    have hne : (_root_.Int.ofNat 1 != 1) = false := rfl
    simp only [SpecList.len, List.length_cons, List.length_nil, Nat.zero_add,
      hne, Bool.false_eq_true, ↓reduceIte]
    rw [optionT_run_bind_some _ _ _ (optionT_run_lift_ret _ _
      (by simp [SpecList.indexAtM, assertM, Option.unwrapM, pure, ITree.pure, bind, ITree.bind]; rfl))]
    rfl)

theorem int_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (int_ty : IntType) (i : _root_.Int) (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (Ty.encode T (.Int int_ty) (.Int i)) = .ok bs) :
    OptionT.run (Ty.decode T (.Int int_ty) bs) = ITree.ret (some (.Int i)) := by
  unfold Ty.encode at henc
  have hdec := decodeIntBytes_encodeIntBytes_ret T int_ty i bs henc
  unfold Ty.decode; rw [optionT_run_bind_some _ i _ hdec]; rfl

theorem ptr_roundtrip_core (T : Type) [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ptr_type : PtrType) (ptr : Pointer Prov) (bs : SpecList (AbstractByte Prov))
    (henc : runPanic (Ty.encode T (.Ptr ptr_type) (.Ptr ptr)) = .ok bs) :
    OptionT.run (Ty.decode T (.Ptr ptr_type) bs) = ITree.ret (some (.Ptr ptr)) := by
  rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc
  obtain ⟨wpOpt, hwp, h1⟩ := panic_bind_eq_ret _ _ _ henc
  rcases PtrType.asWidePair_spec T ptr_type wpOpt hwp with ⟨rfl, hmk⟩ | ⟨flds, head, rfl, hmk, hend, _⟩
  · dsimp only at h1
    obtain ⟨_, hnone, h2⟩ := panic_bind_eq_ret _ _ _ h1
    have hnone' : ptr.metadata = none := by
      have hb := assertM_eq_ret _ _ _ hnone
      cases hm : ptr.metadata <;> simp [hm] at hb; rfl
    have hdec := decodePtr_encodePtr_ret T ptr.thin_pointer bs ((runPanic_eq_ok_iff _ _).mpr h2)
    unfold Ty.decode
    rw [optionT_run_bind_some _ none _ (optionT_run_lift_ret _ _ hwp)]
    rw [optionT_run_bind_some _ ptr.thin_pointer _ hdec]
    cases ptr; simp at hnone'; subst hnone'; rfl
  · dsimp only at h1
    unfold Ty.decode
    rw [optionT_run_bind_some _ (some (.Tuple flds head none)) _ (optionT_run_lift_ret _ _ hwp)]
    dsimp only
    have hcore := ptr_wide_roundtrip_core T ptr_type ptr flds head bs hwp hmk hend h1
    change OptionT.run ((do
      if bs.len != head.headSizeAndAlign.1.bytes then
        liftM (specPanic "decode of Type::Tuple with invalid length")
      let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
      let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
      let thin_sub ← liftM (bs.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
      let thin_ptr ← decodePtr T thin_sub
      let kind := ptr_type.metaKind
      let meta_ty := kind.ty T
      let meta_lay ← liftM (meta_ty.layout T)
      let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
      let meta_sub ← liftM (bs.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
      let metaVal : Value Prov ← match kind with
        | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
        | .ElementCount => do
          let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub
          pure (.Int i)
        | .VTablePointer _ => do
          let vp ← decodePtr T meta_sub
          pure (.Ptr (vp.widen none))
      let metaRes ← liftM (kind.decodeValue metaVal)
      liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
      return thin_ptr.widen metaRes) >>= fun ptr => pure (Value.Ptr ptr)) = ITree.ret (some (.Ptr ptr))
    rw [optionT_run_bind_some _ ptr _ hcore]; rfl

end MainRoundTrip

end MiniRust