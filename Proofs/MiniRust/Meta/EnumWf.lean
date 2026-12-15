import MiniRustSpec.Lang.WellFormed
import Proofs.MiniRust.Meta.RepresentationLemmas

namespace MiniRust

open Specr

section IntervalAlgebra

def memIvs (x : Int) (ivs : List Interval) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ x ∧ x < iv.2

private theorem mem_insertIv (iv : Interval) (l : List Interval) (y : Interval) :
    y ∈ insertIv iv l ↔ y = iv ∨ y ∈ l := by
  induction l with
  | nil => simp [insertIv]
  | cons h t ih =>
    unfold insertIv
    split <;> simp [ih, or_left_comm]

private theorem mem_sortIvs (l : List Interval) (y : Interval) :
    y ∈ sortIvs l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortIvs]
  | cons h t ih => simp [sortIvs, mem_insertIv, ih]

private theorem memIvs_mergeSorted (x : Int) (l : List Interval) :
    memIvs x (mergeSorted l) ↔ memIvs x l := by
  fun_induction mergeSorted l with
  | case1 => rfl
  | case2 a => rfl
  | case3 s1 e1 s2 e2 rest h ih =>
    rw [ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h12, h21⟩
    simp only [memIvs, List.mem_cons]
    constructor
    · rintro ⟨iv, rfl | hmem, hx1, hx2⟩
      · by_cases hlt : x < e1
        · exact ⟨(s1, e1), Or.inl rfl, hx1, hlt⟩
        · exact ⟨(s2, e2), Or.inr (Or.inl rfl), by omega, by omega⟩
      · exact ⟨iv, Or.inr (Or.inr hmem), hx1, hx2⟩
    · rintro ⟨iv, rfl | rfl | hmem, hx1, hx2⟩
      · exact ⟨(s1, max e1 e2), Or.inl rfl, hx1, by omega⟩
      · exact ⟨(s1, max e1 e2), Or.inl rfl, by omega, by omega⟩
      · exact ⟨iv, Or.inr hmem, hx1, hx2⟩
  | case4 s1 e1 s2 e2 rest _ ih =>
    simp only [memIvs, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨iv, rfl | hmem, hx1, hx2⟩
      · exact ⟨(s1, e1), Or.inl rfl, hx1, hx2⟩
      · obtain ⟨iv', hm', h1, h2⟩ := ih.mp ⟨iv, hmem, hx1, hx2⟩
        exact ⟨iv', Or.inr hm', h1, h2⟩
    · rintro ⟨iv, rfl | hmem, hx1, hx2⟩
      · exact ⟨(s1, e1), Or.inl rfl, hx1, hx2⟩
      · obtain ⟨iv', hm', h1, h2⟩ := ih.mpr ⟨iv, hmem, hx1, hx2⟩
        exact ⟨iv', Or.inr hm', h1, h2⟩

theorem memIvs_normIvs (x : Int) (ivs : List Interval) :
    memIvs x (normIvs ivs) ↔ memIvs x ivs := by
  unfold normIvs
  rw [memIvs_mergeSorted]
  simp only [memIvs, mem_sortIvs, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨iv, ⟨hm, _⟩, h1, h2⟩; exact ⟨iv, hm, h1, h2⟩
  · rintro ⟨iv, hm, h1, h2⟩; exact ⟨iv, ⟨hm, by omega⟩, h1, h2⟩

theorem memIvs_mergeIvs (x : Int) (a b : List Interval) :
    memIvs x (mergeIvs a b) ↔ memIvs x a ∨ memIvs x b := by
  unfold mergeIvs
  rw [memIvs_normIvs]
  simp only [memIvs, List.mem_append]
  constructor
  · rintro ⟨iv, hm | hm, h1, h2⟩
    · exact Or.inl ⟨iv, hm, h1, h2⟩
    · exact Or.inr ⟨iv, hm, h1, h2⟩
  · rintro (⟨iv, hm, h1, h2⟩ | ⟨iv, hm, h1, h2⟩)
    · exact ⟨iv, Or.inl hm, h1, h2⟩
    · exact ⟨iv, Or.inr hm, h1, h2⟩

private theorem memIvs_interOne (x : Int) (iv : Interval) (b : List Interval) :
    memIvs x (interOne iv b) ↔ (iv.1 ≤ x ∧ x < iv.2) ∧ memIvs x b := by
  induction b with
  | nil => simp [interOne, memIvs]
  | cons p ps ih =>
    rcases p with ⟨s, e⟩
    unfold interOne
    dsimp only
    split
    · simp only [memIvs, List.mem_cons] at ih ⊢
      constructor
      · rintro ⟨iv', rfl | hmem, h1, h2⟩
        · exact ⟨⟨by omega, by omega⟩, (s, e), Or.inl rfl, by omega, by omega⟩
        · obtain ⟨hix, iv'', hm'', h1', h2'⟩ := ih.mp ⟨iv', hmem, h1, h2⟩
          exact ⟨hix, iv'', Or.inr hm'', h1', h2'⟩
      · rintro ⟨⟨hx1, hx2⟩, iv', rfl | hmem, h1, h2⟩
        · exact ⟨(max iv.1 s, min iv.2 e), Or.inl rfl, by omega, by omega⟩
        · obtain ⟨iv'', hm'', h1', h2'⟩ := ih.mpr ⟨⟨hx1, hx2⟩, iv', hmem, h1, h2⟩
          exact ⟨iv'', Or.inr hm'', h1', h2'⟩
    · rename_i hle
      rw [ih]
      simp only [memIvs, List.mem_cons]
      constructor
      · rintro ⟨hix, iv', hm', h1, h2⟩; exact ⟨hix, iv', Or.inr hm', h1, h2⟩
      · rintro ⟨⟨hx1, hx2⟩, iv', rfl | hmem, h1, h2⟩
        · omega
        · exact ⟨⟨hx1, hx2⟩, iv', hmem, h1, h2⟩

theorem memIvs_interIvs (x : Int) (a b : List Interval) :
    memIvs x (interIvs a b) ↔ memIvs x a ∧ memIvs x b := by
  unfold interIvs
  rw [memIvs_normIvs]
  simp only [memIvs, List.mem_flatMap]
  constructor
  · rintro ⟨iv', ⟨iv, ha, hio⟩, h1, h2⟩
    have := (memIvs_interOne x iv b).mp ⟨iv', hio, h1, h2⟩
    exact ⟨⟨iv, ha, this.1⟩, this.2⟩
  · rintro ⟨⟨iv, ha, hx1, hx2⟩, hmb⟩
    obtain ⟨iv', hio, h1, h2⟩ := (memIvs_interOne x iv b).mpr ⟨⟨hx1, hx2⟩, hmb⟩
    exact ⟨iv', ⟨iv, ha, hio⟩, h1, h2⟩

private theorem memIvs_subtractOne (x : Int) (iv sub : Interval) :
    memIvs x (subtractOne iv sub) ↔ (iv.1 ≤ x ∧ x < iv.2) ∧ ¬ (sub.1 ≤ x ∧ x < sub.2) := by
  unfold subtractOne
  split
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    simp only [memIvs, List.mem_singleton]
    constructor
    · rintro ⟨iv', rfl, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨iv, rfl, h1, h2⟩
  · rename_i hnor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_le] at hnor
    simp only [memIvs, List.mem_append]
    constructor
    · rintro ⟨iv', hl | hr, h1, h2⟩
      · split at hl <;> simp at hl; subst hl; exact ⟨⟨by omega, by omega⟩, by omega⟩
      · split at hr <;> simp at hr; subst hr; exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_cases hlt : x < sub.1
      · have hlt' : iv.1 < sub.1 := by omega
        exact ⟨(iv.1, sub.1), Or.inl (by simp [hlt']), h1, hlt⟩
      · have hge : sub.2 ≤ x := by omega
        have hlt' : sub.2 < iv.2 := by omega
        exact ⟨(sub.2, iv.2), Or.inr (by simp [hlt']), hge, h2⟩

theorem memIvs_subtractIvs (x : Int) (ivs subs : List Interval) :
    memIvs x (subtractIvs ivs subs) ↔ memIvs x ivs ∧ ¬ memIvs x subs := by
  unfold subtractIvs
  rw [memIvs_normIvs]
  have aux : ∀ l : List Interval,
      memIvs x (l.foldl (fun acc sub => acc.flatMap (fun iv => subtractOne iv sub)) ivs) ↔
        memIvs x ivs ∧ ¬ memIvs x l := by
    intro l
    induction l generalizing ivs with
    | nil => simp [memIvs]
    | cons s ss ih =>
      simp only [List.foldl_cons, ih]
      simp only [memIvs, List.mem_flatMap, List.mem_cons]
      constructor
      · rintro ⟨⟨iv', ⟨iv, hiv, hsub⟩, h1, h2⟩, hnot⟩
        obtain ⟨⟨hx1, hx2⟩, hns⟩ := (memIvs_subtractOne x iv s).mp ⟨iv', hsub, h1, h2⟩
        refine ⟨⟨iv, hiv, hx1, hx2⟩, ?_⟩
        rintro ⟨p, rfl | hmem, hp1, hp2⟩
        · exact hns ⟨hp1, hp2⟩
        · exact hnot ⟨p, hmem, hp1, hp2⟩
      · rintro ⟨⟨iv, hiv, hx1, hx2⟩, hnot⟩
        have hns : ¬ (s.1 ≤ x ∧ x < s.2) := fun h => hnot ⟨s, Or.inl rfl, h.1, h.2⟩
        obtain ⟨iv', hsub, h1, h2⟩ := (memIvs_subtractOne x iv s).mpr ⟨⟨hx1, hx2⟩, hns⟩
        refine ⟨⟨iv', ⟨iv, hiv, hsub⟩, h1, h2⟩, ?_⟩
        rintro ⟨p, hmem, hp1, hp2⟩
        exact hnot ⟨p, Or.inr hmem, hp1, hp2⟩
  exact aux subs

private theorem mergeSorted_lt (l : List Interval) (hl : ∀ iv ∈ l, iv.1 < iv.2) :
    ∀ iv ∈ mergeSorted l, iv.1 < iv.2 := by
  fun_induction mergeSorted l with
  | case1 => intro _ hm; cases hm
  | case2 a => exact hl
  | case3 s1 e1 s2 e2 rest _ ih =>
    apply ih
    intro iv hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · have h1 := hl (s1, e1) (by simp); dsimp only at h1 ⊢; omega
    · exact hl iv (by simp [hm])
  | case4 s1 e1 s2 e2 rest _ ih =>
    intro iv hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hl (s1, e1) (by simp)
    · exact ih (fun x hx => hl x (by simp [hx])) iv hm

theorem normIvs_lt (ivs : List Interval) :
    ∀ iv ∈ normIvs ivs, iv.1 < iv.2 := by
  unfold normIvs
  apply mergeSorted_lt
  intro iv hm
  rw [mem_sortIvs, List.mem_filter] at hm
  exact decide_eq_true_eq.mp hm.2

theorem ivsSubset_sound {a b : List Interval} (h : ivsSubset a b = true) :
    ∀ x, memIvs x a → memIvs x b := by
  intro x hx
  unfold ivsSubset at h
  exact Classical.byContradiction fun hnb => by
    have hmem := (memIvs_subtractIvs x a b).mpr ⟨hx, hnb⟩
    rw [List.isEmpty_iff.mp h] at hmem
    obtain ⟨iv, hm, _⟩ := hmem
    cases hm

theorem ivsDisjoint_sound {a b : List Interval} (h : ivsDisjoint a b = true) :
    ∀ x, ¬ (memIvs x a ∧ memIvs x b) := by
  intro x ⟨ha, hb⟩
  unfold ivsDisjoint at h
  have hmem := (memIvs_interIvs x a b).mpr ⟨ha, hb⟩
  rw [List.isEmpty_iff.mp h] at hmem
  obtain ⟨iv, hm, _⟩ := hmem
  cases hm

theorem ivsNonEmpty_witness {a : List Interval} (h : (normIvs a).isEmpty = false) :
    ∃ x, memIvs x a := by
  cases hne : normIvs a with
  | nil => rw [hne] at h; simp at h
  | cons iv rest =>
    have hlt := normIvs_lt a iv (by rw [hne]; simp)
    exact ⟨iv.1, (memIvs_normIvs iv.1 a).mp ⟨iv, by rw [hne]; simp, Int.le_refl _, hlt⟩⟩

end IntervalAlgebra

section UnsignedBounds

theorem intMod_eq_two_half (sz : Size) (hpos : 0 < sz.raw) :
    intMod sz = 2 * intHalf sz := by
  unfold intMod intHalf
  have h1 : sz.raw * 8 = (sz.raw * 8 - 1) + 1 := by omega
  rw [h1, Nat.pow_succ, Nat.mul_comm]
  exact Int.natCast_mul _ _

theorem canRepresent_iff_bounds (ity : IntType) (x : Int) :
    ity.canRepresent x = true ↔
      0 < ity.size.raw ∧ (intTypeBounds ity).1 ≤ x ∧ x < (intTypeBounds ity).2 := by
  unfold IntType.canRepresent SpecInt.inBounds SpecInt.bringInBounds
  simp only [Bool.and_eq_true, Bool.not_eq_true', Size.isZero, beq_eq_false_iff_ne, ne_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨hnz, hx⟩
    have hpos : 0 < ity.size.raw := Nat.pos_of_ne_zero hnz
    simp only [hnz, ↓reduceIte] at hx
    change x = _ at hx
    have hm_pos : (0 : Int) < intMod ity.size := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    have hrem0 : 0 ≤ x.emod (intMod ity.size) := Int.emod_nonneg x (by omega)
    have hremLt : x.emod (intMod ity.size) < intMod ity.size := Int.emod_lt_of_pos x hm_pos
    cases hs : ity.signed with
    | Unsigned =>
      simp only [hs] at hx
      change x = x.emod (intMod ity.size) at hx
      refine ⟨hpos, ?_, ?_⟩ <;> simp only [intTypeBounds, hs] <;> omega
    | Signed =>
      simp only [hs] at hx
      change x = if x.emod (intMod ity.size) ≥ intHalf ity.size then
        x.emod (intMod ity.size) - intMod ity.size else x.emod (intMod ity.size) at hx
      have hm2 := intMod_eq_two_half ity.size hpos
      refine ⟨hpos, ?_, ?_⟩
      · simp only [intTypeBounds, hs]; split at hx <;> omega
      · simp only [intTypeBounds, hs]; split at hx <;> omega
  · rintro ⟨hpos, hlo, hhi⟩
    have hnz : ity.size.raw ≠ 0 := Nat.ne_of_gt hpos
    refine ⟨hnz, ?_⟩
    simp only [hnz, ↓reduceIte]
    cases hs : ity.signed with
    | Unsigned =>
      simp only [intTypeBounds, hs] at hlo hhi
      exact (Int.emod_eq_of_lt hlo hhi).symm
    | Signed =>
      simp only [intTypeBounds, hs] at hlo hhi
      have hm2 := intMod_eq_two_half ity.size hpos
      by_cases hx0 : x < 0
      · have he : (x + intMod ity.size) % intMod ity.size = x + intMod ity.size :=
          Int.emod_eq_of_lt (by omega) (by omega)
        have hxmod : x % intMod ity.size = x + intMod ity.size := by
          rw [← Int.add_emod_right]; exact he
        change x = if x % intMod ity.size ≥ intHalf ity.size then
          x % intMod ity.size - intMod ity.size else x % intMod ity.size
        rw [hxmod]
        split <;> omega
      · have he : x % intMod ity.size = x := Int.emod_eq_of_lt (by omega) (by omega)
        change x = if x % intMod ity.size ≥ intHalf ity.size then
          x % intMod ity.size - intMod ity.size else x % intMod ity.size
        rw [he]
        split <;> omega

theorem toUnsignedVal_inBounds (ity : IntType) (x : Int) (h : ity.canRepresent x = true) :
    SpecInt.inBounds (toUnsignedVal ity x) .Unsigned ity.size = true ∧
      0 ≤ toUnsignedVal ity x ∧ toUnsignedVal ity x < intMod ity.size := by
  obtain ⟨hpos, hlo, hhi⟩ := (canRepresent_iff_bounds ity x).mp h
  have hhalf_pos : (0 : Int) < intHalf ity.size := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hbounds : 0 ≤ toUnsignedVal ity x ∧ toUnsignedVal ity x < intMod ity.size := by
    unfold toUnsignedVal
    cases hs : ity.signed with
    | Signed =>
      simp only [intTypeBounds, hs] at hlo hhi
      have hm2 := intMod_eq_two_half ity.size hpos
      rw [hm2]
      split <;> omega
    | Unsigned =>
      simp only [intTypeBounds, hs] at hlo hhi
      split <;> omega
  refine ⟨?_, hbounds⟩
  exact (canRepresent_iff_bounds ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity x)).mpr
    ⟨hpos, hbounds.1, hbounds.2⟩

theorem memIvs_toUnsignedIvs (ity : IntType) (ivs : List Interval) (x : Int)
    (h : ity.canRepresent x = true) :
    memIvs (toUnsignedVal ity x) (toUnsignedIvs ity ivs) ↔ memIvs x ivs := by
  obtain ⟨hpos, hlo, hhi⟩ := (canRepresent_iff_bounds ity x).mp h
  have hnz : (ity.size.raw == 0) = false := by simp [Nat.ne_of_gt hpos]
  unfold toUnsignedIvs
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  rw [memIvs_normIvs]
  simp only [memIvs, List.mem_flatMap]
  have hb : ∀ iv ∈ interIvs ivs [intTypeBounds ity],
      (intTypeBounds ity).1 ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ (intTypeBounds ity).2 := by
    intro iv hiv
    have hlt := normIvs_lt _ iv hiv
    have h1 := (memIvs_interIvs iv.1 ivs [intTypeBounds ity]).mp ⟨iv, hiv, Int.le_refl _, hlt⟩ |>.2
    have h2 := (memIvs_interIvs (iv.2 - 1) ivs [intTypeBounds ity]).mp
      ⟨iv, hiv, by omega, by omega⟩ |>.2
    simp only [memIvs, List.mem_singleton] at h1 h2
    rcases h1 with ⟨_, rfl, h1a, _⟩
    rcases h2 with ⟨_, rfl, _, h2b⟩
    exact ⟨h1a, hlt, by omega⟩
  have hm2 := intMod_eq_two_half ity.size hpos
  constructor
  · rintro ⟨iv', ⟨iv, hiv, hsp⟩, hx1, hx2⟩
    obtain ⟨hs_lo, hs_lt, hs_hi⟩ := hb iv hiv
    unfold splitToUnsigned at hsp
    simp only [List.mem_append] at hsp
    have hxin : memIvs x [intTypeBounds ity] := ⟨intTypeBounds ity, by simp, hlo, hhi⟩
    have hx_iv : iv.1 ≤ x ∧ x < iv.2 := by
      rcases hsp with hl | hr
      · split at hl <;> simp at hl; subst hl
        unfold toUnsignedVal at hx1 hx2
        cases hs : ity.signed <;> simp only [intTypeBounds, hs] at hs_lo hs_hi hlo hhi
        · omega
        · split at hx1 <;> omega
      · split at hr <;> simp at hr; subst hr
        unfold toUnsignedVal at hx1 hx2
        cases hs : ity.signed <;> simp only [intTypeBounds, hs] at hs_lo hs_hi hlo hhi
        · omega
        · split at hx1 <;> omega
    exact ((memIvs_interIvs x ivs [intTypeBounds ity]).mp ⟨iv, hiv, hx_iv⟩).1
  · intro hmem
    obtain ⟨iv, hiv, hx1, hx2⟩ := (memIvs_interIvs x ivs [intTypeBounds ity]).mpr
      ⟨hmem, intTypeBounds ity, by simp, hlo, hhi⟩
    by_cases hx0 : x < 0
    · have hlt : iv.1 < min iv.2 0 := by omega
      have hux : toUnsignedVal ity x = x + intMod ity.size := by simp [toUnsignedVal, hx0]
      refine ⟨(iv.1 + intMod ity.size, min iv.2 0 + intMod ity.size),
        ⟨iv, hiv, by simp [splitToUnsigned, hlt]⟩, by omega, by omega⟩
    · have hlt : max iv.1 0 < iv.2 := by omega
      have hux : toUnsignedVal ity x = x := by simp [toUnsignedVal, hx0]
      refine ⟨(max iv.1 0, iv.2), ⟨iv, hiv, by simp [splitToUnsigned, hlt]⟩, by omega, by omega⟩

theorem encodeIntBytes_eq_unsigned (T : Type) [Target T] {Prov : Type} (ity : IntType) (x : Int)
    (h : ity.canRepresent x = true) :
    encodeIntBytes T ity x (Prov := Prov) =
      encodeIntBytes T ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity x) := by
  have hb1 : SpecInt.inBounds x ity.signed ity.size = true := h
  have ⟨hb2, hu0, _⟩ := toUnsignedVal_inBounds ity x h
  have he1 := Endianness.encode_eq_some (e := Target.endianness T) hb1
  have he2 := Endianness.encode_eq_some (e := Target.endianness T) hb2
  have hite : (if toUnsignedVal ity x < 0 then toUnsignedVal ity x + Int.ofNat (2 ^ (ity.size.raw * 8))
      else toUnsignedVal ity x) = toUnsignedVal ity x := by split <;> omega
  dsimp only at he1 he2
  rw [hite] at he2
  have he_eq : (Target.endianness T).encode ity.signed ity.size x =
      (Target.endianness T).encode .Unsigned ity.size (toUnsignedVal ity x) := by
    rw [he1, he2]; rfl
  unfold encodeIntBytes
  dsimp only
  rw [he_eq]

theorem decodeIntBytes_of_unsignedBytes (T : Type) [Target T] {Prov : Type}
    (ity : IntType) (u : Int) (bs : SpecList (AbstractByte Prov))
    (hpos : 0 < ity.size.raw) (hu0 : 0 ≤ u) (hult : u < intMod ity.size)
    (henc : runPanic (encodeIntBytes T ⟨.Unsigned, ity.size⟩ u) = .ok bs) :
    ∃ val, OptionT.run (decodeIntBytes T ity bs) = ITree.ret (some val) ∧
      ity.canRepresent val = true ∧ toUnsignedVal ity val = u := by
  let val := SpecInt.bringInBounds u ity.signed ity.size
  have hhalf_pos : (0 : Int) < intHalf ity.size := Int.natCast_pos.mpr (Nat.two_pow_pos _)
  have hm2 := intMod_eq_two_half ity.size hpos
  have hmod : u % intMod ity.size = u := Int.emod_eq_of_lt hu0 hult
  have hnz : ity.size.isZero = false := by simp [Size.isZero, Nat.ne_of_gt hpos]
  have hval_spec : ity.canRepresent val = true ∧ toUnsignedVal ity val = u := by
    unfold val SpecInt.bringInBounds
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    change (match ity.signed with
      | .Unsigned => u % intMod ity.size
      | .Signed => if u % intMod ity.size ≥ intHalf ity.size then
          u % intMod ity.size - intMod ity.size else u % intMod ity.size) |> fun v =>
      ity.canRepresent v = true ∧ toUnsignedVal ity v = u
    rw [hmod]
    cases hs : ity.signed with
    | Signed =>
      dsimp only
      split
      · refine ⟨(canRepresent_iff_bounds ity (u - intMod ity.size)).mpr
          ⟨hpos, by simp [intTypeBounds, hs]; omega, by simp [intTypeBounds, hs]; omega⟩, ?_⟩
        unfold toUnsignedVal; split <;> omega
      · refine ⟨(canRepresent_iff_bounds ity u).mpr
          ⟨hpos, by simp [intTypeBounds, hs]; omega, by simp [intTypeBounds, hs]; omega⟩, ?_⟩
        unfold toUnsignedVal; split <;> omega
    | Unsigned =>
      dsimp only
      refine ⟨(canRepresent_iff_bounds ity u).mpr ⟨hpos, by simp [intTypeBounds, hs, hu0, hult]⟩, ?_⟩
      unfold toUnsignedVal; split <;> omega
  have henc' : runPanic (encodeIntBytes T ity val (Prov := Prov)) = .ok bs := by
    rw [encodeIntBytes_eq_unsigned T ity val hval_spec.1, hval_spec.2]
    exact henc
  exact ⟨val, decodeIntBytes_encodeIntBytes_ret T ity val bs henc', hval_spec⟩

end UnsignedBounds

section ComputableHelpers

private theorem enumVariantsInhabited_of_mem {d : Int} {var : Variant} :
    ∀ (entries : List (Int × Variant)), (d, var) ∈ entries → var.ty.isInhabited = true →
      enumVariantsInhabited entries = true
  | [], h, _ => by cases h
  | (d0, ⟨vty0, vtag0⟩) :: rest, h, hinh => by
    simp only [List.mem_cons] at h
    unfold enumVariantsInhabited
    rcases h with heq | hrest
    · cases heq; simp [hinh]
    · simp [enumVariantsInhabited_of_mem rest hrest hinh]

mutual
  theorem valueValidFull_implies_isInhabited {T : Type} [Target T] {prog : Program} {Prov : Type} :
      ∀ (v : Value Prov) (ty : Ty), ValueValid T prog v ty → ty.isInhabited = true
    | .Bool _, .Bool, _ => by unfold Ty.isInhabited; rfl
    | .Int _, .Int _, _ => by unfold Ty.isInhabited; rfl
    | .Ptr _, .Ptr p, h => by
      unfold ValueValid at h
      unfold Ty.isInhabited
      cases hp : p.safePointee with
      | none => rfl
      | some pi => rw [hp] at h; exact h.2.2.2
    | v, .PatternedPrim inner pat, h => by
      cases pat with
      | PatternedInt niches =>
        cases v with
        | Int i =>
          unfold ValueValid at h
          have h1 := valueValidFull_implies_isInhabited (.Int i) inner h.1
          cases inner with
          | Int int_ty =>
            unfold ValueValid at h
            have hx : memIvs i (subtractIvs [intTypeBounds int_ty] niches) := by
              rw [memIvs_subtractIvs]
              refine ⟨⟨intTypeBounds int_ty, by simp, (canRepresent_iff_bounds int_ty i).mp h.1 |>.2⟩, ?_⟩
              rintro ⟨⟨s, e⟩, hm, hs, he⟩
              have hany := h.2
              simp only [List.any_eq_false, decide_eq_true_eq, Bool.and_eq_true, not_and] at hany
              exact absurd he (Int.not_lt.mpr (by have := hany (s, e) hm; omega))
            unfold Ty.isInhabited
            simp only [h1, Bool.true_and, Bool.not_eq_true']
            cases heq : subtractIvs [intTypeBounds int_ty] niches with
            | nil => rw [heq] at hx; obtain ⟨iv, hm, _⟩ := hx; cases hm
            | cons _ _ => rfl
          | PatternedPrim _ _ => unfold Ty.isInhabited; simp [h1]
          | _ =>
            have h0 := h.1
            unfold ValueValid at h0
            exact False.elim h0
        | _ => unfold ValueValid at h; exact False.elim h.2
      | PatternedPtrNonNull =>
        cases v with
        | Ptr ptr =>
          unfold ValueValid at h
          have h1 := valueValidFull_implies_isInhabited (.Ptr ptr) inner h.1
          cases inner with
          | Ptr _ => unfold Ty.isInhabited; simp [h1]
          | PatternedPrim _ _ => unfold Ty.isInhabited; simp [h1]
          | _ =>
            have h0 := h.1
            unfold ValueValid at h0
            exact False.elim h0
        | _ => unfold ValueValid at h; exact False.elim h.2
    | .Tuple vals, .Tuple flds _ none, h => by
      unfold ValueValid at h
      unfold Ty.isInhabited
      simp [tupleFieldsValidFull_implies_inhabited vals flds h]
    | .Tuple vals, .Array elem cnt, h => by
      unfold ValueValid at h
      unfold Ty.isInhabited
      rcases h with ⟨hlen, harr⟩
      cases vals with
      | nil =>
        have h0 : cnt = 0 := by simp [SpecList.len] at hlen; omega
        simp [h0]
      | cons v0 _ =>
        unfold ArrayElemsValid at harr
        simp [valueValidFull_implies_isInhabited v0 elem harr.1]
    | .Union _, .Union _ _ _ _, _ => by unfold Ty.isInhabited; rfl
    | .Variant d data, .Enum ⟨entries⟩ _ _ _ _, h => by
      unfold ValueValid at h
      dsimp only at h
      revert h
      cases hv : SpecMap.get ⟨entries⟩ d with
      | none => intro h; exact False.elim h
      | some var =>
        rcases var with ⟨vty, vtag⟩
        intro h
        dsimp only at h
        have _hlt := SpecMap.get_sizeOf_lt ⟨entries⟩ d hv
        have hinh := valueValidFull_implies_isInhabited data vty h
        unfold SpecMap.get at hv
        cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
        | none => rw [hf] at hv; cases hv
        | some p =>
          have hp : p ∈ entries := List.mem_of_find?_eq_some hf
          rcases p with ⟨d', ⟨vty', vtag'⟩⟩
          rw [hf] at hv; cases hv
          unfold Ty.isInhabited
          exact enumVariantsInhabited_of_mem entries hp hinh
    | .Bool _, .Int _, h | .Bool _, .Ptr _, h | .Bool _, .Tuple _ _ _, h | .Bool _, .Array _ _, h
    | .Bool _, .Union _ _ _ _, h | .Bool _, .Enum _ _ _ _ _, h | .Bool _, .Slice _, h | .Bool _, .TraitObject _, h
    | .Int _, .Bool, h | .Int _, .Ptr _, h | .Int _, .Tuple _ _ _, h | .Int _, .Array _ _, h
    | .Int _, .Union _ _ _ _, h | .Int _, .Enum _ _ _ _ _, h | .Int _, .Slice _, h | .Int _, .TraitObject _, h
    | .Ptr _, .Bool, h | .Ptr _, .Int _, h | .Ptr _, .Tuple _ _ _, h | .Ptr _, .Array _ _, h
    | .Ptr _, .Union _ _ _ _, h | .Ptr _, .Enum _ _ _ _ _, h | .Ptr _, .Slice _, h | .Ptr _, .TraitObject _, h
    | .Tuple _, .Bool, h | .Tuple _, .Int _, h | .Tuple _, .Ptr _, h | .Tuple _, .Tuple _ _ (some _), h
    | .Tuple _, .Union _ _ _ _, h | .Tuple _, .Enum _ _ _ _ _, h | .Tuple _, .Slice _, h | .Tuple _, .TraitObject _, h
    | .Union _, .Bool, h | .Union _, .Int _, h | .Union _, .Ptr _, h | .Union _, .Tuple _ _ _, h
    | .Union _, .Array _ _, h | .Union _, .Enum _ _ _ _ _, h | .Union _, .Slice _, h | .Union _, .TraitObject _, h
    | .Variant _ _, .Bool, h | .Variant _ _, .Int _, h | .Variant _ _, .Ptr _, h | .Variant _ _, .Tuple _ _ _, h
    | .Variant _ _, .Array _ _, h | .Variant _ _, .Union _ _ _ _, h | .Variant _ _, .Slice _, h
    | .Variant _ _, .TraitObject _, h => by unfold ValueValid at h; exact False.elim h
  termination_by _ ty => (sizeOf ty, 0)
  decreasing_by
    all_goals
      try simp only [Variant.mk.sizeOf_spec, Ty.Enum.sizeOf_spec, SpecMap.mk.sizeOf_spec] at *
      first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)

  theorem tupleFieldsValidFull_implies_inhabited {T : Type} [Target T] {prog : Program} {Prov : Type} :
      ∀ (vals : List (Value Prov)) (fields : List (Offset × Ty)),
        TupleFieldsValid T prog vals fields → tupleFieldsInhabited fields = true
    | [], [], _ => by unfold tupleFieldsInhabited; rfl
    | v :: vs, (_, fty) :: fs, h => by
      unfold TupleFieldsValid at h
      unfold tupleFieldsInhabited
      simp [valueValidFull_implies_isInhabited v fty h.1, tupleFieldsValidFull_implies_inhabited vs fs h.2]
    | [], _ :: _, h => by unfold TupleFieldsValid at h; exact False.elim h
    | _ :: _, [], h => by unfold TupleFieldsValid at h; exact False.elim h
  termination_by _ fields => (sizeOf fields, 0)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; simp_wf; omega) | (apply Prod.Lex.right; simp_wf; omega)
end

end ComputableHelpers

mutual
  /-- Computable syntactic enum well-formedness check (`tags_preserve_payload`, `discr_complete`,
  and `discr_tags_le_defined` from `enum_wf_properties.md`), recursing into all child types. -/
  def checkEnumGaloisWf (T : Type) [Target T] : Ty → WfM Unit
    | .Bool | .Int _ | .Ptr _ | .TraitObject _ => .ok ()
    | .PatternedPrim inner _ => checkEnumGaloisWf T inner
    | .Tuple flds _ unsized => do
      checkTupleFieldsGaloisWf T flds
      match unsized with
      | none => .ok ()
      | some uf => checkEnumGaloisWf T uf
    | .Array elem _ => checkEnumGaloisWf T elem
    | .Slice elem => checkEnumGaloisWf T elem
    | .Union flds _ _ _ => checkTupleFieldsGaloisWf T flds
    | .Enum ⟨entries⟩ _ disc _ _ => do
      checkEnumVariantsGaloisWf T disc entries
      checkDiscrTagsLeDefined ⟨entries⟩ [] disc
  termination_by ty => sizeOf ty
  decreasing_by
    all_goals
      try simp only [Ty.Slice.sizeOf_spec] at *
      first | omega | (simp_wf; omega)

  def checkTupleFieldsGaloisWf (T : Type) [Target T] : List (Offset × Ty) → WfM Unit
    | [] => .ok ()
    | (_, fty) :: fs => do
      checkEnumGaloisWf T fty
      checkTupleFieldsGaloisWf T fs
  termination_by fs => sizeOf fs
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      simp_wf; omega

  def checkEnumVariantsGaloisWf (T : Type) [Target T] (disc : Discriminator) :
      List (Int × Variant) → WfM Unit
    | [] => .ok ()
    | (d, ⟨vty, vtagger⟩) :: rest => do
      checkEnumGaloisWf T vty
      checkTaggerDisjointAux vtagger.entries (vty.usedBytes T)
      if vty.isInhabited then
        checkDiscrComplete d (variantValidScalars (vty.validScalars T) vtagger) disc
      checkEnumVariantsGaloisWf T disc rest
  termination_by vs => sizeOf vs
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *
      simp_wf; omega
end

section InversionAndBounds

theorem checkEnumGaloisWf_ok_of_isOk {T : Type} [Target T] {ty : Ty}
    (h : (checkEnumGaloisWf T ty).isOk = true) : checkEnumGaloisWf T ty = .ok () := by
  cases hc : checkEnumGaloisWf T ty with
  | ok u => cases u; rfl
  | error e => rw [hc] at h; simp [Except.isOk, Except.toBool] at h

theorem checkTaggerDisjointAux_spec :
    ∀ (tagger : List (Offset × (IntType × Int))) (used : List (Offset × Size)),
      checkTaggerDisjointAux tagger used = .ok () →
      tagger.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) ∧
      (∀ t ∈ tagger, ∀ u ∈ used, rangeDisjoint t.1 t.2.1.size u.1 u.2 = true)
  | [], _, _ => ⟨List.Pairwise.nil, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | (ot, (it, v)) :: rest, used, h => by
    unfold checkTaggerDisjointAux at h
    obtain ⟨_, hpw, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hused, hrest⟩ := wf_bind_ok _ _ _ h1
    have hpw' := List.all_eq_true.mp (ensureWfPure_ok _ _ hpw)
    have hused' := List.all_eq_true.mp (ensureWfPure_ok _ _ hused)
    obtain ⟨ih_pw, ih_used⟩ := checkTaggerDisjointAux_spec rest used hrest
    refine ⟨List.Pairwise.cons (fun b hb => hpw' b hb) ih_pw, fun t ht u hu => ?_⟩
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hmem
    · exact hused' u hu
    · exact ih_used t hmem u hu

theorem checkTupleFieldsGaloisWf_mem {T : Type} [Target T] :
    ∀ (fs : List (Offset × Ty)), checkTupleFieldsGaloisWf T fs = .ok () →
      ∀ f ∈ fs, checkEnumGaloisWf T f.2 = .ok ()
  | [], _, _, hm => False.elim (List.not_mem_nil hm)
  | (o, fty) :: fs, h, f, hm => by
    unfold checkTupleFieldsGaloisWf at h
    obtain ⟨_, h0, hrest⟩ := wf_bind_ok _ _ _ h
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hmem
    · exact h0
    · exact checkTupleFieldsGaloisWf_mem fs hrest f hmem

theorem checkEnumGaloisWf_enum_mem {T : Type} [Target T] (disc : Discriminator) :
    ∀ (entries : List (Int × Variant)), checkEnumVariantsGaloisWf T disc entries = .ok () →
      ∀ d vty vtag, (d, ⟨vty, vtag⟩) ∈ entries →
        checkEnumGaloisWf T vty = .ok () ∧
        checkTaggerDisjointAux vtag.entries (vty.usedBytes T) = .ok () ∧
        (vty.isInhabited = true →
          checkDiscrComplete d (variantValidScalars (vty.validScalars T) vtag) disc = .ok ())
  | [], _, _, _, _, hm => False.elim (List.not_mem_nil hm)
  | (d0, ⟨vty0, vtag0⟩) :: rest, h, d, vty, vtag, hm => by
    unfold checkEnumVariantsGaloisWf at h
    obtain ⟨_, h0, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hdisj, h2⟩ := wf_bind_ok _ _ _ h1
    dsimp only at h2
    simp only [List.mem_cons] at hm
    cases hinh0 : vty0.isInhabited <;> simp only [hinh0, ↓reduceIte] at h2
    · rcases hm with heq | hmem
      · cases heq; exact ⟨h0, hdisj, fun h => by simp [hinh0] at h⟩
      · exact checkEnumGaloisWf_enum_mem disc rest h2 d vty vtag hmem
    · obtain ⟨_, hcomp, hrest⟩ := wf_bind_ok _ _ _ h2
      rcases hm with heq | hmem
      · cases heq; exact ⟨h0, hdisj, fun _ => hcomp⟩
      · exact checkEnumGaloisWf_enum_mem disc rest hrest d vty vtag hmem

private theorem checkEnumVariantsWf_tagger_mem {T : Type} [Target T] {prog : Program}
    (entries : List (Int × Variant)) (dt : IntType) (size : Size) (align : Align)
    (h : Ty.checkEnumVariantsWf T prog entries dt size align = .ok ()) :
    ∀ d var, (d, var) ∈ entries →
      ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw ∧
        e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  induction entries with
  | nil => intro _ _ hm; cases hm
  | cons entry rest ih =>
    intro d var hm e he
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    unfold Ty.checkEnumVariantsWf at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hv0, hrest⟩ := wf_bind_ok _ _ _ h1
    simp only [List.mem_cons] at hm
    rcases hm with heq | hmem
    · cases heq
      unfold Ty.checkVariantWf at hv0
      obtain ⟨_, _, hv1⟩ := wf_bind_ok _ _ _ hv0
      dsimp only at hv1
      cases hlay : vty0.layout? T with
      | none => rw [hlay] at hv1; cases hv1
      | some lay =>
        rw [hlay] at hv1
        cases lay with
        | Sized _ _ =>
          dsimp only at hv1
          obtain ⟨_, _, hv2⟩ := wf_bind_ok _ _ _ hv1
          obtain ⟨_, _, hv3⟩ := wf_bind_ok _ _ _ hv2
          obtain ⟨_, hfor, _⟩ := wf_bind_ok _ _ _ hv3
          have aux : ∀ l : List (Offset × (IntType × Int)),
              (forIn l PUnit.unit (fun (x : Offset × (IntType × Int)) (_ : PUnit) => do
                x.2.1.checkWf
                ensureWfPure (x.2.1.canRepresent x.2.2) "Type::Enum: invalid tagger value"
                ensureWfPure (x.1 + x.2.1.size ≤ size) "Type::Enum tagger type size too big for enum"
                pure (ForInStep.yield PUnit.unit))) = .ok PUnit.unit →
              ∀ p ∈ l, 0 < p.2.1.size.raw ∧ p.2.1.canRepresent p.2.2 = true ∧ p.1.raw + p.2.1.size.raw ≤ size.raw := by
            intro l hl p hp
            induction l with
            | nil => cases hp
            | cons x xs ihx =>
              simp only [List.forIn_cons] at hl
              obtain ⟨step, hs, hxs⟩ := wf_bind_ok _ _ _ hl
              obtain ⟨_, hcw, hs1⟩ := wf_bind_ok _ _ _ hs
              obtain ⟨_, hcr, hs2⟩ := wf_bind_ok _ _ _ hs1
              obtain ⟨_, hsz, hret⟩ := wf_bind_ok _ _ _ hs2
              cases hret
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hpxs
              · have hpow : SpecInt.isPowerOfTwo p.2.1.size.bytes = true :=
                  ensureWfPure_ok _ _ hcw
                have hpos : 0 < p.2.1.size.raw := by
                  unfold SpecInt.isPowerOfTwo at hpow
                  split at hpow
                  · cases hpow
                  · rename_i hle; simp [Size.bytes] at hle; omega
                exact ⟨hpos, ensureWfPure_ok _ _ hcr, of_decide_eq_true (ensureWfPure_ok _ _ hsz)⟩
              · exact ihx hxs hpxs
          exact aux vtag0.entries hfor e he
        | _ => cases hv1
    · exact ih hrest d var hmem e he

theorem wf_enum_tagger {T : Type} [Target T] (prog : Program)
    (entries : List (Int × Variant)) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum ⟨entries⟩ dt disc size align).Wf T prog)
    (d : Int) (var : Variant) (hget : (SpecMap.mk entries).get d = some var) :
    ∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw ∧
      e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw := by
  have hwf' : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, hen, _⟩ := wf_bind_ok _ _ _ h1
  unfold SpecMap.get at hget
  cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
  | none => rw [hf] at hget; cases hget
  | some p =>
    rw [hf] at hget; cases hget
    exact checkEnumVariantsWf_tagger_mem entries dt size align hen p.1 p.2
      (List.mem_of_find?_eq_some hf)

end InversionAndBounds

section EncodeExists

private theorem forIn_union_exists {Prov : Type}
    (pairs : List ((Offset × Size) × SpecList (AbstractByte Prov)))
    (bytes : SpecList (AbstractByte Prov))
    (hlen : ∀ p ∈ pairs, p.2.length = p.1.2.raw ∧ p.1.1.raw + p.1.2.raw ≤ bytes.length) :
    ∃ res, forIn pairs bytes (fun x bytes =>
        match x with
        | ((offset, csize), data) => do
          assertM (csize.bytes == SpecList.len data) "encode of Type::Union: chunk byte length mismatch"
          let bytes ← SpecList.writeSubsliceAtIndexM bytes offset.bytes data
          pure (ForInStep.yield bytes)) = ITree.ret res := by
  induction pairs generalizing bytes with
  | nil => exact ⟨bytes, rfl⟩
  | cons p ps ih =>
    rcases p with ⟨⟨off, csz⟩, data⟩
    obtain ⟨hdlen, hfit⟩ := hlen ((off, csz), data) (by simp)
    have ha : assertM (csz.bytes == SpecList.len data)
        "encode of Type::Union: chunk byte length mismatch" = ITree.ret () := by
      simp [assertM, Size.bytes, SpecList.len, hdlen, pure, ITree.pure]
    have hw := writeSubsliceAtIndexM_eq_ret bytes data off.bytes
      (Int.natCast_nonneg _) (by simpa [hdlen, Size.bytes] using hfit)
    have hlen1 := (writeSubsliceAtIndexM_spec bytes data _ off.bytes hw).2.2.2
    obtain ⟨res, hres⟩ := ih _ (fun q hq => by
      have hq' := hlen q (List.mem_cons_of_mem _ hq)
      rw [hlen1]; exact hq')
    refine ⟨res, ?_⟩
    simp only [List.forIn_cons]
    rw [ha]
    simp only [Bind.bind, Pure.pure, ITree.bind, ITree.pure]
    rw [hw]
    simp only [ITree.bind]
    exact hres

private theorem forIn_encodeDisc_exists (T : Type) [Target T] {Prov : Type}
    (entries : List (Offset × (IntType × Int)))
    (bytes : SpecList (AbstractByte Prov))
    (hfit : ∀ e ∈ entries, e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ bytes.length) :
    ∃ res, (forIn entries PUnit.unit
        (fun x (__s : PUnit) =>
          (liftM (encodeIntBytes T x.2.1 (Prov := Prov) x.2.2) : StateT _ PanicM _).bind fun value_bytes =>
            ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
              (liftM (SpecList.writeSubsliceAtIndexM cur x.1.bytes value_bytes) : StateT _ PanicM _).bind fun next =>
                set next).bind fun _ => StateT.pure (ForInStep.yield PUnit.unit))
        bytes) = ITree.ret (PUnit.unit, res) := by
  induction entries generalizing bytes with
  | nil => exact ⟨bytes, rfl⟩
  | cons e es ih =>
    rcases e with ⟨off, ⟨ity, val⟩⟩
    obtain ⟨hrep, hbound⟩ := hfit (off, (ity, val)) (by simp)
    obtain ⟨bs_u8, _, henc, hbslen⟩ := encodeIntBytes_eq_ret T ity val (Prov := Prov) hrep
    let vbytes := bs_u8.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))
    have hvlen : vbytes.length = ity.size.raw := by simp [vbytes, hbslen, Size.bytesNat]
    have hw := writeSubsliceAtIndexM_eq_ret bytes vbytes off.bytes
      (Int.natCast_nonneg _) (by simpa [hvlen, Size.bytes] using hbound)
    have hlen1 := (writeSubsliceAtIndexM_spec bytes vbytes _ off.bytes hw).2.2.2
    obtain ⟨res, hres⟩ := ih _ (fun q hq => by
      have hq' := hfit q (List.mem_cons_of_mem _ hq)
      rw [hlen1]; exact hq')
    refine ⟨res, ?_⟩
    simp only [List.forIn_cons, StateT.bind, bind, liftM, monadLift, MonadLiftT.monadLift,
      MonadLift.monadLift, StateT.lift, StateT.get, get, getThe, MonadStateOf.get,
      StateT.set, set, MonadStateOf.set, StateT.pure, pure, ITree.pure]
    rw [henc]
    simp only [ITree.bind]
    rw [hw]
    simp only [ITree.bind]
    exact hres

private theorem ptr_asWidePair_ret' (T : Type) [Target T]
    (hwide : (IntType.usizeTy T).align T = .ret (Target.ptrAlign T))
    (ptr_ty : PtrType) (hk : ptr_ty.metaKind ≠ .None) :
    ∃ flds head, ptr_ty.asWidePair T = .ret (some (.Tuple flds head none)) ∧
      head.«end» = (Target.ptrSize T).mulNat 2 ∧ head.align = Target.ptrAlign T := by
  have hmul : (Target.ptrSize T).mulM 2 = .ret ((Target.ptrSize T).mulNat 2) := by
    simp only [Size.mulM, Size.fromBytes, Size.bytes]
    have hnn : ¬ (_root_.Int.ofNat (Target.ptrSize T).raw * 2 < 0) :=
      Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) (by omega))
    simp only [hnn, ↓reduceIte, Option.unwrapM, Pure.pure]
    congr 1
  have hsz_eq : (Target.ptrSize T == Target.ptrSize T) = true := by
    cases Target.ptrSize T with | mk n => exact beq_self_eq_true n
  have hal_eq : (Target.ptrAlign T == Target.ptrAlign T) = true := by
    cases Target.ptrAlign T with | mk n => exact beq_self_eq_true n
  have hwp_ex : ∃ res, ptr_ty.asWidePair T = .ret res := by
    unfold PtrType.asWidePair
    cases hmk : ptr_ty.metaKind
    · exact absurd hmk hk
    · have hwide? : (IntType.usizeTy T).align? T = some (Target.ptrAlign T) :=
        (IntType.align_eq_ret_iff_align? T (IntType.usizeTy T) (Target.ptrAlign T)).mp hwide
      have hlay_u : (Ty.Int (IntType.usizeTy T)).layout T =
          .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := by
        simp only [Ty.layout, Ty.layout?, hwide?, Option.unwrapM, Pure.pure, ITree.pure]
        rfl
      simp only [PointerMetaKind.ty, hlay_u, LayoutStrategy.expectSize, LayoutStrategy.expectAlign,
        assertM, hmul, hsz_eq, hal_eq, ↓reduceIte, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
      exact ⟨_, rfl⟩
    · have hnone_eq : (PointerMetaKind.None == PointerMetaKind.None) = true := rfl
      simp only [PointerMetaKind.ty, Ty.layout, Ty.layout?, PtrType.metaKind, hnone_eq, ↓reduceIte,
        Option.unwrapM, LayoutStrategy.expectSize, LayoutStrategy.expectAlign, assertM, hmul,
        hsz_eq, hal_eq, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
      exact ⟨_, rfl⟩
  rcases hwp_ex with ⟨res, hwp⟩
  rcases PtrType.asWidePair_spec T ptr_ty res hwp with ⟨_, h0⟩ | ⟨flds, head, rfl, _, hend, hal⟩
  · exact absurd h0 hk
  · exact ⟨flds, head, hwp, hend, hal⟩

private theorem encode_ptr_exists {T : Type} [Target T]
    (hwide : (IntType.usizeTy T).align T = .ret (Target.ptrAlign T))
    (prog : Program) {Prov : Type} (ptr : Pointer Prov) (ptr_ty : PtrType)
    (hwf : (Ty.Ptr ptr_ty).Wf T prog) (hv : ValueValid T prog (.Ptr ptr) (.Ptr ptr_ty)) :
    ∃ bs, Ty.encode T (.Ptr ptr_ty) (.Ptr ptr) = .ret bs := by
  unfold ValueValid at hv
  rcases hv with ⟨hb, hmeta, _⟩
  obtain ⟨bs0, _, henc0_ret, hlen0_u8⟩ := encodePtr_eq_ret T ptr.thin_pointer hb
  unfold Ty.encode
  cases hk : ptr_ty.metaKind with
  | None =>
    have hm_none : ptr.metadata.isNone = true := by
      rw [hk] at hmeta; cases hm : ptr.metadata <;> simp_all
    have hwp : ptr_ty.asWidePair T = .ret none := by simp [PtrType.asWidePair, hk]; rfl
    simp only [hwp, assertM, hm_none, ↓reduceIte, pure_bind]
    rw [henc0_ret]; exact ⟨_, rfl⟩
  | ElementCount =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | VTablePointer _ => rw [hm] at hmeta; exact False.elim hmeta
      | ElementCount cnt =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1_u8⟩ := encodeIntBytes_eq_ret T (IntType.usizeTy T) cnt (Prov := Prov) hmeta
        obtain ⟨flds, head, hwp, hend, hal⟩ := ptr_asWidePair_ret' T hwide ptr_ty (by simp [hk])
        have hdvd := Ty.wf_ptr_aligned T prog ptr_ty hwf (by simp [hk])
        have htot_eq : head.headSizeAndAlign.1 = (Target.ptrSize T).mulNat 2 := by
          unfold TupleHeadLayout.headSizeAndAlign; rw [hend, hal]; exact Size.alignTo_eq_self_of_dvd _ _ hdvd
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
        change ∃ bs, ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, htot_eq, Size.mulNat, SpecList.mapWithIdx, hlen0_u8]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only; rw [henc1_ret]
        dsimp only [Bind.bind, ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (bs1.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, htot_eq, Size.mulNat, SpecList.mapWithIdx,
            hlen0_u8, hlen1_u8, IntType.usizeTy]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩
  | VTablePointer tn =>
    rw [hk] at hmeta
    cases hm : ptr.metadata with
    | none => rw [hm] at hmeta; exact False.elim hmeta
    | some pm =>
      cases pm with
      | ElementCount _ => rw [hm] at hmeta; exact False.elim hmeta
      | VTablePointer vp =>
        rw [hm] at hmeta
        obtain ⟨bs1, _, henc1_ret, hlen1_u8⟩ := encodePtr_eq_ret T vp hmeta
        obtain ⟨flds, head, hwp, hend, hal⟩ := ptr_asWidePair_ret' T hwide ptr_ty (by simp [hk])
        have hdvd := Ty.wf_ptr_aligned T prog ptr_ty hwf (by simp [hk])
        have htot_eq : head.headSizeAndAlign.1 = (Target.ptrSize T).mulNat 2 := by
          unfold TupleHeadLayout.headSizeAndAlign; rw [hend, hal]; exact Size.alignTo_eq_self_of_dvd _ _ hdvd
        simp only [hwp, hm, PointerMetaKind.encodeAsValue, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
        change ∃ bs, ITree.bind (encodePtr T ptr.thin_pointer) _ = .ret bs
        rw [henc0_ret]; dsimp only [ITree.bind]
        have hle1 : Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 fun i b => AbstractByte.Init b
            (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)).length ≤
            (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, htot_eq, Size.mulNat, SpecList.mapWithIdx, hlen0_u8]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ Size.ZERO.bytes (by simp [Size.ZERO, Size.bytes]) hle1]
        rw [hk]; dsimp only [ThinPointer.widen, assertM, Option.isNone_none, ↓reduceIte, Bind.bind, ITree.bind]
        rw [henc1_ret]
        dsimp only [Bind.bind, ITree.bind]
        have hle2 : (Target.ptrSize T).bytes.toNat +
            (SpecList.mapWithIdx bs1 (fun i b => AbstractByte.Init b
              (vp.provenance.map fun provenance => ⟨provenance, i⟩))).length ≤
            ((List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).take
              Size.ZERO.bytes.toNat ++
              SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩)) ++
              (List.replicate head.headSizeAndAlign.1.bytesNat (AbstractByte.Uninit : AbstractByte Prov)).drop
                (Size.ZERO.bytes.toNat + (SpecList.mapWithIdx bs0 (fun i b => AbstractByte.Init b
                  (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩))).length)).length := by
          simp [Size.ZERO, Size.bytes, Size.bytesNat, htot_eq, Size.mulNat, SpecList.mapWithIdx,
            hlen0_u8, hlen1_u8]; omega
        rw [writeSubsliceAtIndexM_eq_ret _ _ (Target.ptrSize T).bytes (Int.natCast_nonneg _) hle2]
        exact ⟨_, rfl⟩

private theorem tupleFieldsValidFull_len (T : Type) [Target T] (prog : Program) {Prov : Type} :
    ∀ (vals : List (Value Prov)) (fields : List (Offset × Ty)),
      TupleFieldsValid T prog vals fields → vals.length = fields.length
  | [], [], _ => rfl
  | _ :: vs, _ :: fs, hv => by
    unfold TupleFieldsValid at hv
    simp [tupleFieldsValidFull_len T prog vs fs hv.2]
  | [], _ :: _, hv => by unfold TupleFieldsValid at hv; exact False.elim hv
  | _ :: _, [], hv => by unfold TupleFieldsValid at hv; exact False.elim hv

private theorem encodeTupleFields_exists (T : Type) [Target T] (prog : Program) {Prov : Type}
    (bound : Size)
    (fields : List (Offset × Ty)) (vals : List (Value Prov)) (bytes : SpecList (AbstractByte Prov))
    (hblen : bytes.length = bound.raw)
    (hf : ∀ f ∈ fields, f.2.Wf T prog ∧ ∃ sz al, f.2.layout? T = some (.Sized sz al) ∧ f.1.raw + sz.raw ≤ bound.raw)
    (henc : ∀ f ∈ fields, ∀ v : Value Prov, ValueValid T prog v f.2 →
      ∃ enc, f.2.encode T v = .ret enc)
    (hv : TupleFieldsValid T prog vals fields) :
    ∃ res, Ty.encodeTupleFields T fields vals bytes = .ret res := by
  induction fields generalizing vals bytes with
  | nil =>
    cases vals with
    | nil => exact ⟨bytes, by simp [Ty.encodeTupleFields, pure, ITree.pure]⟩
    | cons _ _ => unfold TupleFieldsValid at hv; exact False.elim hv
  | cons f fs ih =>
    rcases f with ⟨off, fty⟩
    cases vals with
    | nil => unfold TupleFieldsValid at hv; exact False.elim hv
    | cons v vs =>
      unfold TupleFieldsValid at hv
      obtain ⟨hvf, hvs⟩ := hv
      have hf0 := hf (off, fty) (by simp)
      obtain ⟨enc, henc_ret⟩ := henc (off, fty) (by simp) v hvf
      obtain ⟨sz, al, hlay, hfit⟩ := hf0.2
      have helen := Ty.encode_length prog fty v enc sz al hf0.1 hlay ((runPanic_eq_ok_iff _ _).mpr henc_ret)
      have hw := writeSubsliceAtIndexM_eq_ret bytes enc off.bytes (Int.natCast_nonneg _) (by
        rw [hblen, helen]; exact hfit)
      have hblen1 := (writeSubsliceAtIndexM_spec bytes enc _ off.bytes hw).2.2.2
      obtain ⟨res, hres⟩ := ih vs _ (by rw [hblen1, hblen])
        (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        (fun q hq => henc q (List.mem_cons_of_mem _ hq)) hvs
      refine ⟨res, ?_⟩
      simp only [Ty.encodeTupleFields, Bind.bind]
      rw [henc_ret]; dsimp only [ITree.bind]
      rw [hw]; dsimp only [ITree.bind]
      exact hres

private theorem encodeArrayElems_exists (T : Type) [Target T] (prog : Program) {Prov : Type}
    (elem : Ty) (esz : Size) (al : Align)
    (hwf : elem.Wf T prog) (hlay : elem.layout? T = some (.Sized esz al))
    (henc : ∀ v : Value Prov, ValueValid T prog v elem → ∃ enc, elem.encode T v = .ret enc)
    (vals : List (Value Prov)) (hv : ArrayElemsValid T prog elem vals) :
    ∃ res, Ty.encodeArrayElems T elem esz vals = .ret res := by
  induction vals with
  | nil => exact ⟨[], by simp [Ty.encodeArrayElems, pure, ITree.pure]⟩
  | cons v vs ih =>
    unfold ArrayElemsValid at hv
    obtain ⟨enc, henc_ret⟩ := henc v hv.1
    have helen := Ty.encode_length prog elem v enc esz al hwf hlay ((runPanic_eq_ok_iff _ _).mpr henc_ret)
    have hbeq : (SpecList.len enc == esz.bytes) = true := by
      simp [SpecList.len, Size.bytes, helen]
    obtain ⟨res, hres⟩ := ih hv.2
    refine ⟨enc ++ res, ?_⟩
    simp only [Ty.encodeArrayElems, Bind.bind, Pure.pure, ITree.pure]
    rw [henc_ret]; dsimp only [ITree.bind]
    simp only [assertM, hbeq, ↓reduceIte]
    change ITree.bind (ITree.bind (ITree.ret ()) _) _ = _
    dsimp only [ITree.bind]
    rw [hres]; rfl

private theorem ty_encode_exists_aux (T : Type) [Target T]
    (hwide : (IntType.usizeTy T).align T = .ret (Target.ptrAlign T))
    (prog : Program) :
    ∀ (n : Nat) (ty : Ty), sizeOf ty ≤ n → ty.Wf T prog →
      ∀ {Prov : Type} (v : Value Prov), ValueValid T prog v ty →
      ∃ bs, ty.encode T v = .ret bs := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (ty : Ty), sizeOf ty ≤ n → ty.Wf T prog →
      ∀ {Prov : Type} (v : Value Prov), ValueValid T prog v ty →
      ∃ bs, ty.encode T v = .ret bs) n ?_
  intro n ih ty hsz hwf Prov v hv
  cases ty with
    | Bool =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact ⟨_, by unfold Ty.encode; rfl⟩
    | Int int_ty =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i i
      unfold ValueValid at hv
      obtain ⟨_, _, hret, _⟩ := encodeIntBytes_eq_ret T int_ty i (Prov := Prov) hv
      unfold Ty.encode
      exact ⟨_, hret⟩
    | Ptr ptr_ty =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      exact encode_ptr_exists hwide prog _ ptr_ty hwf hv
    | PatternedPrim innerTy pat =>
      have hwf' := Ty.wf_patternedPrim T prog innerTy pat hwf
      have hv' : ValueValid T prog v innerTy := by
        cases v <;> cases pat <;> unfold ValueValid at hv <;> first | exact hv.1 | exact False.elim hv
      have hlt : sizeOf innerTy ≤ n - 1 := by simp at hsz; omega
      obtain ⟨bs, hbs⟩ := ih (n - 1) (by simp at hsz; omega) innerTy hlt hwf' v hv'
      exact ⟨bs, by simp [Ty.encode, hbs]⟩
    | Tuple fields head unsized =>
      cases unsized with
      | some _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
      | none =>
        cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
        rename_i vals
        unfold ValueValid at hv
        have hwf' := Ty.wf_tuple_none T prog fields head hwf
        have hlen_vals := tupleFieldsValidFull_len T prog vals fields hv
        have hlen_eq : (SpecList.len vals == SpecList.len fields) = true := by
          simp [SpecList.len, hlen_vals]
        obtain ⟨res, hres⟩ := encodeTupleFields_exists T prog head.headSizeAndAlign.1 fields vals
          (List.replicate head.headSizeAndAlign.1.bytesNat AbstractByte.Uninit)
          (by simp [Size.bytesNat])
          (fun f hf =>
            let h := hwf'.1 f hf
            ⟨h.1, h.2.imp fun sz h' => h'.imp fun al h'' =>
              ⟨h''.1, Nat.le_trans h''.2 (Size.le_alignTo head.«end» head.align)⟩⟩)
          (fun f hf w hvw => by
            have hlt : sizeOf f.2 < sizeOf (Ty.Tuple fields head none) := by
              have hmem := List.sizeOf_lt_of_mem hf
              rcases f with ⟨o, t⟩; simp at hmem ⊢; omega
            exact ih (n - 1) (by omega) f.2 (by omega) (hwf'.1 f hf).1 w hvw)
          hv
        refine ⟨res, ?_⟩
        simp only [Ty.encode, assertM, Option.isNone_none, hlen_eq, ↓reduceIte,
          Bind.bind, Pure.pure, ITree.pure, ITree.bind]
        exact hres
    | Array elem count =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i vals
      unfold ValueValid at hv
      obtain ⟨_, hewf, esz, al, hlay⟩ := Ty.wf_array T prog elem count hwf
      have hcnt : (SpecList.len vals == count) = true := by simp [hv.1]
      have hlay_ret := Ty.layout_eq_ret_of_layout? T elem (.Sized esz al) hlay
      obtain ⟨res, hres⟩ := encodeArrayElems_exists T prog elem esz al hewf hlay
        (fun w hvw => ih (n - 1) (by simp at hsz; omega) elem (by simp at hsz; omega) hewf w hvw)
        vals hv.2
      refine ⟨res, ?_⟩
      simp only [Ty.encode, assertM, hcnt, ↓reduceIte, Bind.bind, Pure.pure, ITree.pure, ITree.bind]
      rw [hlay_ret]
      simp only [LayoutStrategy.expectSize, Pure.pure, ITree.pure, ITree.bind]
      exact hres
    | Union fields chunks size align =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i chunk_data
      unfold ValueValid at hv
      have hwf' := Ty.wf_union T prog fields chunks size align hwf
      have hlen_eq : (SpecList.len chunk_data == chunks.len) = true := by simp [SpecList.len, hv.1]
      let init := List.replicate size.bytesNat (AbstractByte.Uninit : AbstractByte Prov)
      have hzip_swap : ∀ (l1 : List (Offset × Size)) (l2 : List (SpecList (AbstractByte Prov))) c d,
          (c, d) ∈ l1.zip l2 → (d, c) ∈ l2.zip l1 := by
        intro l1 l2 c d hmem
        induction l1 generalizing l2 with
        | nil => cases hmem
        | cons a as ih =>
          cases l2 with
          | nil => cases hmem
          | cons b bs =>
            simp only [List.zip_cons_cons, List.mem_cons] at hmem ⊢
            rcases hmem with h | h
            · cases h; exact Or.inl rfl
            · exact Or.inr (ih bs h)
      have hfit : ∀ p ∈ chunks.zip chunk_data,
          p.2.length = p.1.2.raw ∧ p.1.1.raw + p.1.2.raw ≤ init.length := by
        intro ⟨c, d⟩ hp
        have hlen_d := hv.2 (d, c) (hzip_swap chunks chunk_data c d hp)
        have hd : d.length = c.2.raw := by
          have := hlen_d; simp only [SpecList.len, Size.bytes] at this; exact Int.ofNat.inj this
        have hbound := hwf'.1 c (List.of_mem_zip hp).1
        refine ⟨hd, ?_⟩
        simpa [init, Size.bytesNat] using hbound
      obtain ⟨res, hres⟩ := forIn_union_exists (chunks.zip chunk_data) init hfit
      refine ⟨res, ?_⟩
      have ha : assertM (SpecList.len chunk_data == chunks.len)
          "encode of Type::Union: chunk count mismatch" = ITree.ret () := by
        simp [assertM, hlen_eq, pure, ITree.pure]
      simp only [SpecList.len, Bind.bind, Pure.pure, ITree.pure] at hres
      simp only [Ty.encode, Bind.bind, Pure.pure, ITree.pure]
      rw [ha]; dsimp only [ITree.bind]
      change ITree.bind (forIn (List.zip chunks chunk_data) init _) _ = _
      simp only [SpecList.len]
      rw [hres]; rfl
    | Enum variants dt disc size align =>
      cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
      rename_i d data
      unfold ValueValid at hv
      split at hv
      · exact False.elim hv
      · rename_i vty vtagger hvget
        obtain ⟨hvwf, val, hvlay⟩ := Ty.wf_enum T prog variants dt disc size align hwf d ⟨vty, vtagger⟩ hvget
        have hlt_vty : sizeOf vty < sizeOf (Ty.Enum variants dt disc size align) := by
          have := SpecMap.get_sizeOf_lt variants d hvget
          simp [Variant.mk.sizeOf_spec] at this ⊢; omega
        obtain ⟨bytes0, henc0⟩ := ih (n - 1) (by omega) vty (by omega) hvwf data hv
        have hlen0 := Ty.encode_length prog vty data bytes0 size val hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr henc0)
        have htag := wf_enum_tagger prog variants.entries dt disc size align hwf d ⟨vty, vtagger⟩ hvget
        obtain ⟨res, hres⟩ := forIn_encodeDisc_exists T vtagger.entries bytes0 (fun e he => by
          have h := htag e he; rw [hlen0]; exact ⟨h.2.1, h.2.2⟩)
        refine ⟨res, ?_⟩
        simp only [Ty.encode, Bind.bind, Pure.pure, ITree.pure]
        rw [hvget]; dsimp only
        rw [henc0]; dsimp only [ITree.bind]
        simp only [encodeDiscriminant, StateT.run, StateT.bind, bind, pure, StateT.pure, ITree.pure]
        rw [hres]; rfl
    | Slice _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)
    | TraitObject _ => cases v <;> (unfold ValueValid at hv; exact False.elim hv)

theorem ty_encode_exists_full {T : Type} [Target T]
    (hwide : (IntType.usizeTy T).align T = .ret (Target.ptrAlign T))
    (prog : Program) {Prov : Type} (ty : Ty) (v : Value Prov)
    (hwf : ty.Wf T prog) (hv : ValueValid T prog v ty) :
    ∃ bs, ty.encode T v = .ret bs :=
  ty_encode_exists_aux T hwide prog (sizeOf ty) ty (Nat.le_refl _) hwf v hv

end EncodeExists

section Boundedness

private theorem mergeScalarEnvList_mem (k : Offset × Size) (ivs : List Interval) :
    ∀ envs : List ScalarEnv, (k, ivs) ∈ mergeScalarEnvList envs →
      ∃ e ∈ envs, ∃ ivs', (k, ivs') ∈ e
  | [], h => by simp [mergeScalarEnvList] at h
  | [e], h => ⟨e, by simp, ivs, by simpa [mergeScalarEnvList] using h⟩
  | e1 :: e2 :: rest, h => by
    unfold mergeScalarEnvList at h
    unfold intersectScalarEnvs at h
    simp only [List.mem_filterMap] at h
    rcases h with ⟨⟨k', ivs1⟩, hmem1, hmap⟩
    cases hlu : lookupScalar (mergeScalarEnvList (e2 :: rest)) k' with
    | none => rw [hlu] at hmap; cases hmap
    | some ivs2 =>
      rw [hlu] at hmap; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, _⟩
      exact ⟨e1, by simp, ivs1, hmem1⟩

private theorem enumVariantsValidScalars_mem (T : Type) [Target T]
    (entries : List (Int × Variant)) (e : ScalarEnv)
    (he : e ∈ enumVariantsValidScalars T entries) :
    ∃ d v, (d, v) ∈ entries ∧ v.ty.isInhabited = true ∧
      e = variantValidScalars (v.ty.validScalars T) v.tagger := by
  induction entries with
  | nil => simp [enumVariantsValidScalars] at he
  | cons entry rest ih =>
    rcases entry with ⟨d, ⟨vty, vtagger⟩⟩
    unfold enumVariantsValidScalars at he
    split at he
    · rename_i hinh
      simp only [List.mem_cons] at he
      rcases he with rfl | hrest
      · exact ⟨d, ⟨vty, vtagger⟩, by simp, hinh, rfl⟩
      · obtain ⟨d', v', hm', hinh', heq'⟩ := ih hrest
        exact ⟨d', v', List.mem_cons_of_mem _ hm', hinh', heq'⟩
    · obtain ⟨d', v', hm', hinh', heq'⟩ := ih he
      exact ⟨d', v', List.mem_cons_of_mem _ hm', hinh', heq'⟩

private theorem enumVariantsUsedBytes_of_mem (T : Type) [Target T]
    (entries : List (Int × Variant)) (d : Int) (v : Variant)
    (hm : (d, v) ∈ entries) (hinh : v.ty.isInhabited = true) :
    ∀ k, (k ∈ v.ty.usedBytes T ∨
        k ∈ ((v.tagger.entries.filter (fun (_, (ity, _)) => 0 < ity.size.raw)).map
          (fun (off, (ity, _)) => (off, ity.size)))) →
      k ∈ enumVariantsUsedBytes T entries := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    intro k hk
    unfold enumVariantsUsedBytes
    simp only [List.mem_cons] at hm
    rcases hm with heq | hrest
    · cases heq
      simp only [hinh, ↓reduceIte, List.mem_append]
      exact Or.inl hk
    · simp only [List.mem_append]
      exact Or.inr (ih hrest k hk)

private theorem validScalars_mem_usedBytes_aux (T : Type) [Target T] :
    ∀ (n : Nat) (ty : Ty), sizeOf ty ≤ n → ∀ k ivs, (k, ivs) ∈ ty.validScalars T → k ∈ ty.usedBytes T := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (ty : Ty), sizeOf ty ≤ n →
      ∀ k ivs, (k, ivs) ∈ ty.validScalars T → k ∈ ty.usedBytes T) n ?_
  intro n ih ty hsz k ivs hk
  cases ty with
  | Bool =>
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    simp only [List.mem_singleton, Prod.mk.injEq] at hk ⊢; exact hk.1
  | Int ity =>
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    split at hk <;> simp_all
  | Ptr ptr_type =>
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    by_cases hpos : 0 < (Target.ptrSize T).raw
    · simp only [hpos, ↓reduceIte] at hk ⊢
      by_cases hm : (ptr_type.metaKind == .None)
      · simp only [hm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk ⊢
        exact hk.1
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hk ⊢
        rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · simp only [hpos, ↓reduceIte] at hk; cases hk
  | PatternedPrim inner pat =>
    have hlt_inner : sizeOf inner < sizeOf (Ty.PatternedPrim inner pat) := by
      simp only [Ty.PatternedPrim.sizeOf_spec]; omega
    have hlt_n : sizeOf inner ≤ n - 1 := by omega
    have ih_inner := ih (n - 1) (by omega) inner hlt_n k ivs
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    cases pat with
    | PatternedInt niches =>
      cases inner with
      | Int ity =>
        dsimp only at hk
        split at hk
        · simp only [List.mem_singleton, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, _⟩
          unfold Ty.usedBytes; split <;> simp_all
        · cases hk
      | _ => exact by simpa [Ty.usedBytes] using ih_inner hk
    | PatternedPtrNonNull =>
      cases inner with
      | Ptr ptr_ty =>
        dsimp only at hk
        split at hk
        · simp only [List.mem_cons, List.mem_filter, Prod.mk.injEq] at hk
          rcases hk with ⟨rfl, _⟩ | ⟨hmem, _⟩
          · unfold Ty.usedBytes; split <;> simp_all
          · exact ih (n - 1) (by omega) (Ty.Ptr ptr_ty) hlt_n k ivs hmem
        · cases hk
      | _ => exact by simpa [Ty.usedBytes] using ih_inner hk
  | Tuple flds _ unsized =>
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    cases unsized <;> simp only [Option.isNone_none, Option.isNone_some, ↓reduceIte] at hk ⊢
    · induction flds with
      | nil => simp [tupleFieldsValidScalars] at hk
      | cons f fs ihf =>
        rcases f with ⟨off, fty⟩
        unfold tupleFieldsValidScalars at hk; unfold tupleFieldsUsedBytes
        simp only [List.mem_append] at hk ⊢
        rcases hk with hhead | htail
        · left
          unfold shiftScalars at hhead; simp only [List.mem_map, Prod.mk.injEq] at hhead
          rcases hhead with ⟨⟨k', ivs'⟩, hm', hk', _⟩
          have hsub := ih (n - 1) (by simp at hsz; omega) fty (by simp at hsz; omega) k' ivs' hm'
          unfold shiftUsedBytes; exact List.mem_map.mpr ⟨k', hsub, by cases hk'; rfl⟩
        · right
          exact ihf (by simp at hsz ⊢; omega) htail
    · cases hk
  | Array elem count =>
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    dsimp only at hk ⊢
    by_cases hcond : (elem.validScalars T).isEmpty || decide (count ≤ 0)
    · simp only [hcond, ↓reduceIte] at hk; cases hk
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hk
      have hne1 : elem.validScalars T ≠ [] := by
        intro he; simp [he] at hcond
      have hcnt : ¬ count ≤ 0 := by intro hc; simp [hc] at hcond
      have hebytes_ne : (elem.usedBytes T).isEmpty = false := by
        cases hvs : elem.validScalars T with
        | nil => exact absurd hvs hne1
        | cons p ps =>
          have hm := ih (n - 1) (by simp at hsz; omega) elem (by simp at hsz; omega) p.1 p.2 (by simp [hvs])
          cases hl : elem.usedBytes T <;> simp_all
      have hcond2 : ((elem.usedBytes T).isEmpty || decide (count ≤ 0)) = false := by
        simp [hebytes_ne, hcnt]
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
      cases hlay : elem.layout? T with
      | none => rw [hlay] at hk; cases hk
      | some lay =>
        rw [hlay] at hk
        cases lay with
        | Sized esz al =>
          simp only [List.mem_flatMap, List.mem_range] at hk ⊢
          rcases hk with ⟨i, hi, hs⟩
          unfold shiftScalars at hs; simp only [List.mem_map, Prod.mk.injEq] at hs
          rcases hs with ⟨⟨k', ivs'⟩, hm', hk', _⟩
          have hm'' := ih (n - 1) (by simp at hsz; omega) elem (by simp at hsz; omega) k' ivs' hm'
          exact ⟨i, hi, List.mem_map.mpr ⟨k', hm'', by cases hk'; rfl⟩⟩
        | _ => dsimp only at hk; cases hk
  | Union _ _ _ _ | Slice _ | TraitObject _ =>
    unfold Ty.validScalars at hk; cases hk
  | Enum variants dt disc size align =>
    rcases variants with ⟨entries⟩
    unfold Ty.validScalars at hk; unfold Ty.usedBytes
    obtain ⟨env, henv, ivs', hk'⟩ := mergeScalarEnvList_mem k ivs (enumVariantsValidScalars T entries) hk
    obtain ⟨d, ⟨vty, vtagger⟩, hmem_e, hinh, rfl⟩ := enumVariantsValidScalars_mem T entries env henv
    unfold variantValidScalars at hk'
    simp only [List.mem_append] at hk'
    apply enumVariantsUsedBytes_of_mem T entries d ⟨vty, vtagger⟩ hmem_e hinh
    rcases hk' with hkept | htags
    · left
      simp only [List.mem_filter] at hkept
      have hlt_vty : sizeOf vty < sizeOf (Ty.Enum ⟨entries⟩ dt disc size align) := by
        have hm := List.sizeOf_lt_of_mem hmem_e
        simp [Variant.mk.sizeOf_spec] at hm ⊢; omega
      exact ih (n - 1) (by omega) vty (by omega) k ivs' hkept.1
    · right
      simp only [List.mem_filterMap, List.mem_map, List.mem_filter] at htags ⊢
      rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
      split at hsome
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        exact ⟨(ot, (it, val)), ⟨hm_t, by simp [‹0 < (ot, (it, val)).2.1.size.raw›]⟩, hsome.1⟩
      · cases hsome

theorem validScalars_mem_usedBytes (T : Type) [Target T] (ty : Ty)
    (k : Offset × Size) (ivs : List Interval) :
    (k, ivs) ∈ ty.validScalars T → k ∈ ty.usedBytes T :=
  validScalars_mem_usedBytes_aux T (sizeOf ty) ty (Nat.le_refl _) k ivs

private theorem enum_entries_wf (T : Type) [Target T] (prog : Program)
    (entries : List (Int × Variant)) (dt : IntType) (disc : Discriminator)
    (size : Size) (align : Align)
    (hwf : (Ty.Enum ⟨entries⟩ dt disc size align).Wf T prog) :
    ∀ d var, (d, var) ∈ entries →
      var.ty.Wf T prog ∧ (∃ al, var.ty.layout? T = some (.Sized size al)) ∧
      (∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw ∧
        e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw) := by
  have hwf' : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Enum ⟨entries⟩ dt disc size align) <;> rw [hc] at hwf <;>
      simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, hen, _⟩ := wf_bind_ok _ _ _ h1
  have aux : ∀ (l : List (Int × Variant)),
      Ty.checkEnumVariantsWf T prog l dt size align = .ok () →
      ∀ d var, (d, var) ∈ l →
        var.ty.Wf T prog ∧ (∃ al, var.ty.layout? T = some (.Sized size al)) ∧
        (∀ e ∈ var.tagger.entries, 0 < e.2.1.size.raw ∧
          e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw) := by
    intro l hl
    induction l with
    | nil => intro d var hm; cases hm
    | cons entry rest ih =>
      rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
      unfold Ty.checkEnumVariantsWf at hl
      obtain ⟨_, _, hrest1⟩ := wf_bind_ok _ _ _ hl
      obtain ⟨_, hv0, hrest2⟩ := wf_bind_ok _ _ _ hrest1
      intro d var hm
      simp only [List.mem_cons] at hm
      rcases hm with h | hmem
      · cases h
        refine ⟨?_, ?_, checkEnumVariantsWf_tagger_mem ((d0, ⟨vty0, vtag0⟩) :: rest) dt size align hl d0 ⟨vty0, vtag0⟩ (by simp)⟩
        · unfold Ty.checkVariantWf at hv0
          obtain ⟨_, hvwf, _⟩ := wf_bind_ok _ _ _ hv0
          simp [Ty.Wf, hvwf, Except.isOk, Except.toBool]
        · unfold Ty.checkVariantWf at hv0
          obtain ⟨_, _, hv1⟩ := wf_bind_ok _ _ _ hv0
          dsimp only at hv1
          cases hlay : vty0.layout? T with
          | none => rw [hlay] at hv1; cases hv1
          | some lay =>
            rw [hlay] at hv1
            cases lay with
            | Sized vsz val =>
              dsimp only at hv1
              obtain ⟨_, hsz, _⟩ := wf_bind_ok _ _ _ hv1
              have hbeq := ensureWfPure_ok _ _ hsz
              have hsz' : vsz = size := by
                cases vsz; cases size; congr; exact beq_iff_eq.mp hbeq
              subst hsz'; exact ⟨val, rfl⟩
            | _ => cases hv1
      · exact ih hrest2 d var hmem
  exact aux entries hen

private theorem tupleFieldsUsedBytes_bounded (T : Type) [Target T]
    (fields : List (Offset × Ty)) (bound : Nat)
    (hf : ∀ f ∈ fields, ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧
      f.1.raw + fsz.raw ≤ bound ∧
      ∀ q ∈ f.2.usedBytes T, 0 < q.2.raw ∧ q.1.raw + q.2.raw ≤ fsz.raw) :
    ∀ p ∈ tupleFieldsUsedBytes T fields, 0 < p.2.raw ∧ p.1.raw + p.2.raw ≤ bound := by
  induction fields with
  | nil => intro p hp; simp [tupleFieldsUsedBytes] at hp
  | cons f fs ih =>
    rcases f with ⟨off, fty⟩
    intro p hp
    unfold tupleFieldsUsedBytes at hp
    simp only [List.mem_append] at hp
    rcases hp with hhead | htail
    · unfold shiftUsedBytes at hhead
      simp only [List.mem_map] at hhead
      rcases hhead with ⟨⟨qo, qs⟩, hmem, rfl⟩
      obtain ⟨fsz, fal, _, hfit, hq⟩ := hf (off, fty) (by simp)
      obtain ⟨hqpos, hqb⟩ := hq (qo, qs) hmem
      refine ⟨hqpos, ?_⟩
      dsimp only at hfit hqb
      change off.raw + qo.raw + qs.raw ≤ bound
      omega
    · exact ih (fun q hq => hf q (List.mem_cons_of_mem _ hq)) p htail

private theorem enumVariantsUsedBytes_mem (T : Type) [Target T]
    (entries : List (Int × Variant)) (p : Offset × Size)
    (hp : p ∈ enumVariantsUsedBytes T entries) :
    ∃ d v, (d, v) ∈ entries ∧ v.ty.isInhabited = true ∧
      (p ∈ v.ty.usedBytes T ∨
        ∃ ot it val, (ot, (it, val)) ∈ v.tagger.entries ∧ 0 < it.size.raw ∧ p = (ot, it.size)) := by
  induction entries with
  | nil => simp [enumVariantsUsedBytes] at hp
  | cons entry rest ih =>
    rcases entry with ⟨d, ⟨vty, vtagger⟩⟩
    unfold enumVariantsUsedBytes at hp
    simp only [List.mem_append] at hp
    rcases hp with hcur | htail
    · split at hcur
      · rename_i hinh
        simp only [List.mem_append, List.mem_map, List.mem_filter] at hcur
        rcases hcur with hv | ⟨⟨ot, ⟨it, val⟩⟩, ⟨hm, hpos⟩, rfl⟩
        · exact ⟨d, ⟨vty, vtagger⟩, by simp, hinh, Or.inl hv⟩
        · exact ⟨d, ⟨vty, vtagger⟩, by simp, hinh, Or.inr ⟨ot, it, val, hm, of_decide_eq_true hpos, rfl⟩⟩
      · cases hcur
    · obtain ⟨d', v', hm', hinh', hs'⟩ := ih htail
      exact ⟨d', v', List.mem_cons_of_mem _ hm', hinh', hs'⟩

private theorem usedBytes_bounded_aux (T : Type) [Target T] (prog : Program) :
    ∀ (n : Nat) (ty : Ty) (sz : Size) (al : Align),
      sizeOf ty ≤ n → ty.Wf T prog → ty.layout? T = some (.Sized sz al) →
      ∀ p ∈ ty.usedBytes T, 0 < p.2.raw ∧ p.1.raw + p.2.raw ≤ sz.raw := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (ty : Ty) (sz : Size) (al : Align),
      sizeOf ty ≤ n → ty.Wf T prog → ty.layout? T = some (.Sized sz al) →
      ∀ p ∈ ty.usedBytes T, 0 < p.2.raw ∧ p.1.raw + p.2.raw ≤ sz.raw) n ?_
  intro n ih ty sz al hsz hwf hlay p hp
  cases ty with
  | Bool =>
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.usedBytes at hp; simp only [List.mem_singleton] at hp; subst hp
    decide
  | Int ity =>
    unfold Ty.layout? at hlay
    cases hal' : IntType.align? T ity with
    | none => rw [hal'] at hlay; cases hlay
    | some _ =>
      rw [hal'] at hlay; cases hlay
      unfold Ty.usedBytes at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        rename_i hpos; simp [Size.ZERO, hpos]
      · cases hp
  | Ptr ptr_type =>
    unfold Ty.layout? at hlay; unfold Ty.usedBytes at hp
    by_cases hpos : 0 < (Target.ptrSize T).raw
    · simp only [hpos, ↓reduceIte] at hp
      by_cases hm : (ptr_type.metaKind == .None)
      · simp only [hm, ↓reduceIte] at hlay hp
        cases hlay; simp only [List.mem_singleton] at hp; subst hp
        simp [Size.ZERO, hpos]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hlay hp
        cases hlay; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Size.ZERO, Size.mulNat] <;> omega
    · simp only [hpos, ↓reduceIte] at hp; cases hp
  | PatternedPrim inner pat =>
    unfold Ty.layout? at hlay; unfold Ty.usedBytes at hp
    exact ih (n - 1) (by simp at hsz; omega) inner sz al (by simp at hsz; omega)
      (Ty.wf_patternedPrim T prog inner pat hwf) hlay p hp
  | Tuple fields head unsized =>
    cases unsized with
    | some tl =>
      unfold Ty.layout? at hlay
      cases htl : tl.layout? T <;> rw [htl] at hlay <;> simp at hlay
    | none =>
      unfold Ty.layout? at hlay; cases hlay
      unfold Ty.usedBytes at hp
      have hwf' := Ty.wf_tuple_none T prog fields head hwf
      have hal : head.«end».raw ≤ head.headSizeAndAlign.1.raw := Size.le_alignTo head.«end» head.align
      refine tupleFieldsUsedBytes_bounded T fields head.headSizeAndAlign.1.raw (fun f hf => ?_) p hp
      obtain ⟨fwf, fsz, fal, flay, ffit⟩ := hwf'.1 f hf
      have hlt : sizeOf f.2 < sizeOf (Ty.Tuple fields head none) := by
        have hm := List.sizeOf_lt_of_mem hf; rcases f with ⟨o, t⟩; simp at hm ⊢; omega
      exact ⟨fsz, fal, flay, Nat.le_trans ffit hal,
        ih (n - 1) (by omega) f.2 fsz fal (by omega) fwf flay⟩
  | Array elem count =>
    obtain ⟨hcnt, hewf, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    have hnotneg : ¬ count < 0 := Int.not_lt.mpr hcnt
    unfold Ty.layout? at hlay
    simp only [hnotneg, ↓reduceIte, helay] at hlay
    cases hsb : Size.fromBytes (esz.bytes * count) with
    | none => rw [hsb] at hlay; cases hlay
    | some tot =>
      rw [hsb] at hlay; cases hlay
      have hsz_eq : sz.raw = count.toNat * esz.raw := by
        simp only [Size.fromBytes] at hsb
        have hnn : ¬ (esz.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
        simp only [hnn, ↓reduceIte, Option.some.injEq] at hsb; subst hsb
        simp only [Size.bytes]
        have hce : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
        conv => lhs; arg 1; arg 2; rw [hce]
        simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Int.toNat_natCast]; exact Nat.mul_comm _ _
      unfold Ty.usedBytes at hp; dsimp only at hp
      split at hp
      · cases hp
      · rw [helay] at hp
        simp only [List.mem_flatMap, List.mem_range] at hp
        rcases hp with ⟨i, hi, hmap⟩
        unfold shiftUsedBytes at hmap
        simp only [List.mem_map] at hmap
        rcases hmap with ⟨⟨qo, qs⟩, hqmem, rfl⟩
        have ih_q := ih (n - 1) (by simp at hsz; omega) elem esz al (by simp at hsz; omega) hewf helay (qo, qs) hqmem
        dsimp only at ih_q
        refine ⟨ih_q.1, ?_⟩
        rw [hsz_eq]
        change i * esz.raw + qo.raw + qs.raw ≤ count.toNat * esz.raw
        have hle1 : i * esz.raw + qo.raw + qs.raw ≤ (i + 1) * esz.raw := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact Nat.le_trans hle1 (Nat.mul_le_mul_right esz.raw hi)
  | Union fields chunks size align =>
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.usedBytes at hp; simp only [List.mem_filter] at hp
    exact ⟨of_decide_eq_true hp.2, (Ty.wf_union T prog fields chunks sz al hwf).1 p hp.1⟩
  | Enum variants dt disc size align =>
    rcases variants with ⟨entries⟩
    unfold Ty.layout? at hlay; cases hlay
    unfold Ty.usedBytes at hp
    have hen := enum_entries_wf T prog entries dt disc sz al hwf
    obtain ⟨d, ⟨vty, vtagger⟩, hmem_e, _, hsrc⟩ := enumVariantsUsedBytes_mem T entries p hp
    have hvar := hen d ⟨vty, vtagger⟩ hmem_e
    rcases hsrc with hvub | ⟨ot, it, val, htmem, _, rfl⟩
    · obtain ⟨val_al, hvlay⟩ := hvar.2.1
      have hlt : sizeOf vty < sizeOf (Ty.Enum ⟨entries⟩ dt disc sz al) := by
        have hm := List.sizeOf_lt_of_mem hmem_e; simp [Variant.mk.sizeOf_spec] at hm ⊢; omega
      exact ih (n - 1) (by omega) vty sz val_al (by omega) hvar.1 hvlay p hvub
    · have htg := hvar.2.2 (ot, (it, val)) htmem
      exact ⟨htg.1, htg.2.2⟩
  | Slice elem =>
    unfold Ty.layout? at hlay
    cases hel : elem.layout? T with
    | none => rw [hel] at hlay; cases hlay
    | some l => rw [hel] at hlay; cases l <;> cases hlay
  | TraitObject _ => unfold Ty.layout? at hlay; cases hlay

theorem usedBytes_bounded (T : Type) [Target T] (prog : Program)
    (ty : Ty) (sz : Size) (al : Align)
    (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    ∀ p ∈ ty.usedBytes T, 0 < p.2.raw ∧ p.1.raw + p.2.raw ≤ sz.raw :=
  usedBytes_bounded_aux T prog (sizeOf ty) ty sz al (Nat.le_refl _) hwf hlay

theorem validScalars_bounded (T : Type) [Target T] (prog : Program)
    (ty : Ty) (sz : Size) (al : Align)
    (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    ∀ p ∈ ty.validScalars T, 0 < p.1.2.raw ∧ p.1.1.raw + p.1.2.raw ≤ sz.raw :=
  fun ⟨k, ivs⟩ hk => usedBytes_bounded T prog ty sz al hwf hlay k (validScalars_mem_usedBytes T ty k ivs hk)

end Boundedness

section DiscrSoundness

private def foldAccU8 (acc : Int) (b : UInt8) : Int :=
  acc * 256 + Int.ofNat b.toNat

private theorem foldl_acc_bounds (l : List UInt8) (init : Int) :
    init * Int.ofNat (256 ^ l.length) ≤ l.foldl foldAccU8 init ∧
      l.foldl foldAccU8 init < (init + 1) * Int.ofNat (256 ^ l.length) := by
  induction l generalizing init with
  | nil => simp; omega
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have hb0 : (0 : Int) ≤ Int.ofNat b.toNat := Int.natCast_nonneg _
    have hb256 : Int.ofNat b.toNat < 256 := Int.ofNat_lt.mpr b.toNat_lt
    obtain ⟨hl, hu⟩ := ih (foldAccU8 init b)
    have hp : (0 : Int) ≤ Int.ofNat (256 ^ bs.length) := Int.natCast_nonneg _
    have hs1 : init * 256 * Int.ofNat (256 ^ bs.length) ≤ foldAccU8 init b * Int.ofNat (256 ^ bs.length) := by
      unfold foldAccU8
      exact Int.mul_le_mul_of_nonneg_right (by omega : init * 256 ≤ init * 256 + Int.ofNat b.toNat) hp
    have hs2 : (foldAccU8 init b + 1) * Int.ofNat (256 ^ bs.length) ≤ (init + 1) * 256 * Int.ofNat (256 ^ bs.length) := by
      unfold foldAccU8
      exact Int.mul_le_mul_of_nonneg_right (by omega : init * 256 + Int.ofNat b.toNat + 1 ≤ (init + 1) * 256) hp
    have hpow : Int.ofNat (256 ^ bs.length * 256) = 256 * Int.ofNat (256 ^ bs.length) := by
      rw [Nat.mul_comm]; rfl
    rw [hpow]
    refine ⟨?_, ?_⟩
    · calc init * (256 * Int.ofNat (256 ^ bs.length))
        = init * 256 * Int.ofNat (256 ^ bs.length) := by rw [Int.mul_assoc]
      _ ≤ foldAccU8 init b * Int.ofNat (256 ^ bs.length) := hs1
      _ ≤ _ := hl
    · calc bs.foldl foldAccU8 (foldAccU8 init b)
        < (foldAccU8 init b + 1) * Int.ofNat (256 ^ bs.length) := hu
      _ ≤ (init + 1) * 256 * Int.ofNat (256 ^ bs.length) := hs2
      _ = (init + 1) * (256 * Int.ofNat (256 ^ bs.length)) := by rw [Int.mul_assoc]

private theorem foldl_acc_shift (l : List UInt8) (i1 i2 : Int) :
    l.foldl foldAccU8 i2 = l.foldl foldAccU8 i1 + (i2 - i1) * Int.ofNat (256 ^ l.length) := by
  induction l generalizing i1 i2 with
  | nil => simp; omega
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [ih (foldAccU8 i1 b) (foldAccU8 i2 b)]
    have hdiff : foldAccU8 i2 b - foldAccU8 i1 b = (i2 - i1) * 256 := by unfold foldAccU8; omega
    rw [hdiff]
    have hpow : Int.ofNat (256 ^ bs.length * 256) = 256 * Int.ofNat (256 ^ bs.length) := by
      rw [Nat.mul_comm]; rfl
    rw [hpow, ← Int.mul_assoc]

private theorem mapM_data_length {Prov : Type} :
    ∀ (bs : List (AbstractByte Prov)) (ds : List UInt8),
      bs.mapM AbstractByte.data = some ds → ds.length = bs.length
  | [], _, h => by simp [List.mapM_nil, pure] at h; subst h; rfl
  | b :: rest, _, h => by
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    cases hd : AbstractByte.data b <;> rw [hd] at h <;> simp at h
    cases hm : rest.mapM AbstractByte.data <;> rw [hm] at h <;> simp at h
    subst h; simp [mapM_data_length rest _ hm]

theorem decodeIntBytes_unsigned_sound (T : Type) [Target T] {Prov : Type}
    (ity : IntType) (bs : SpecList (AbstractByte Prov)) (u : Int)
    (hpos : 0 < ity.size.raw)
    (hdec : OptionT.run (decodeIntBytes T ⟨.Unsigned, ity.size⟩ bs) = ITree.ret (some u)) :
    0 ≤ u ∧ u < intMod ity.size ∧
    ∃ val, OptionT.run (decodeIntBytes T ity bs) = ITree.ret (some val) ∧
      ity.canRepresent val = true ∧ toUnsignedVal ity val = u := by
  unfold decodeIntBytes at hdec
  dsimp only at hdec
  by_cases hlen : (SpecList.len bs != ity.size.bytes) = true
  · simp only [hlen, ↓reduceIte, OptionT.run_bind] at hdec
    cases hdec
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hdec
    have hblen : bs.length = ity.size.raw := by
      have hbeq : (SpecList.len bs == ity.size.bytes) = true := by
        cases h : (SpecList.len bs == ity.size.bytes) <;> simp_all [bne]
      exact Int.ofNat.inj (by simpa [SpecList.len, Size.bytes] using beq_iff_eq.mp hbeq)
    change OptionT.run ((OptionT.mk (pure (bs.mapM AbstractByte.data))) >>=
      (fun bytes_data => OptionT.lift ((Target.endianness T).decode .Unsigned bytes_data))) =
      ITree.ret (some u) at hdec
    cases hmap : bs.mapM AbstractByte.data with
    | none =>
      rw [hmap] at hdec
      simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, Option.elim] at hdec
      cases hdec
    | some bytes_data =>
      rw [hmap] at hdec
      simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift,
        Option.elim] at hdec
      have hdlen : bytes_data.length = ity.size.raw := by
        rw [← hblen]; exact mapM_data_length bs bytes_data hmap
      unfold Endianness.decode at hdec
      dsimp only at hdec
      have holen : (match Target.endianness T with
          | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data).length = ity.size.raw := by
        cases Target.endianness T <;> simp [hdlen]
      cases hord : (match Target.endianness T with
          | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data) with
      | nil => rw [hord] at holen; simp at holen; omega
      | cons first tail =>
        rw [hord] at holen
        have htlen : tail.length + 1 = ity.size.raw := by simp at holen; exact holen
        have hpow_mod : (256 : Int) * Int.ofNat (256 ^ tail.length) = intMod ity.size := by
          unfold intMod
          have h1 : ity.size.raw * 8 = tail.length * 8 + 8 := by omega
          rw [h1, Nat.pow_add, show 256 ^ tail.length = 2 ^ (tail.length * 8) by
            rw [Nat.mul_comm tail.length 8, Nat.pow_mul]]
          have h8 : 2 ^ 8 = 256 := rfl
          rw [h8, Nat.mul_comm (2 ^ (tail.length * 8)) 256]; rfl
        have hpow_half : (128 : Int) * Int.ofNat (256 ^ tail.length) = intHalf ity.size := by
          unfold intHalf
          have h1 : ity.size.raw * 8 - 1 = tail.length * 8 + 7 := by omega
          rw [h1, Nat.pow_add, show 256 ^ tail.length = 2 ^ (tail.length * 8) by
            rw [Nat.mul_comm tail.length 8, Nat.pow_mul]]
          have h7 : 2 ^ 7 = 128 := rfl
          rw [h7, Nat.mul_comm (2 ^ (tail.length * 8)) 128]; rfl
        have hord_dec : (match Target.endianness T with
            | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data) = first :: tail := hord
        have hu_eq : tail.foldl foldAccU8 (Int.ofNat first.toNat) = u := by
          cases he : Target.endianness T <;> simp only [he] at hdec hord_dec <;>
            rw [hord_dec] at hdec <;>
            simp only [List.head?_cons, Option.unwrapM, List.tail_cons, Bind.bind, Pure.pure,
              ITree.pure, ITree.bind] at hdec
          all_goals
            have hdec' := Option.some.inj (ITree.ret.inj hdec)
            exact hdec'
        obtain ⟨hl_u, hu_u⟩ := foldl_acc_bounds tail (Int.ofNat first.toNat)
        rw [hu_eq] at hl_u hu_u
        have hf0 : (0 : Int) ≤ Int.ofNat first.toNat := Int.natCast_nonneg _
        have hf256 : Int.ofNat first.toNat < 256 := Int.ofNat_lt.mpr first.toNat_lt
        have hp0 : (0 : Int) ≤ Int.ofNat (256 ^ tail.length) := Int.natCast_nonneg _
        have hu_nonneg : 0 ≤ u := Int.le_trans (Int.mul_nonneg hf0 hp0) hl_u
        have hu_lt : u < intMod ity.size :=
          Int.lt_of_lt_of_le hu_u (by
            have := Int.mul_le_mul_of_nonneg_right (by omega : Int.ofNat first.toNat + 1 ≤ 256) hp0
            rw [hpow_mod] at this; exact this)
        refine ⟨hu_nonneg, hu_lt, ?_⟩
        let val := if ity.signed == .Signed && decide (u ≥ intHalf ity.size) then u - intMod ity.size else u
        refine ⟨val, ?_, ?_⟩
        · unfold decodeIntBytes
          simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          change OptionT.run ((OptionT.mk (pure (bs.mapM AbstractByte.data))) >>=
            (fun bd => OptionT.lift ((Target.endianness T).decode ity.signed bd))) = _
          rw [hmap]
          simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift,
            Option.elim]
          unfold Endianness.decode
          dsimp only
          have hord' : (match Target.endianness T with
              | .LittleEndian => bytes_data.reverse | .BigEndian => bytes_data) = first :: tail := hord
          cases he : Target.endianness T <;> simp only [he] at hord' ⊢ <;> rw [hord'] <;>
            simp only [List.head?_cons, Option.unwrapM, List.tail_cons, Bind.bind, Pure.pure,
              ITree.pure, ITree.bind] <;>
            cases hs : ity.signed with
            | Unsigned =>
              have huns : (Signedness.Unsigned == Signedness.Signed) = false := rfl
              simp only [val, hs, huns, Bool.false_and]
              change ITree.ret (some (tail.foldl foldAccU8 (Int.ofNat first.toNat))) = ITree.ret (some u)
              rw [hu_eq]
            | Signed =>
              have hsgn : (Signedness.Signed == Signedness.Signed) = true := rfl
              by_cases hf_ge : first.toNat ≥ 128
              · have hf_ge' : 128 ≤ Int.ofNat first.toNat := Int.ofNat_le.mpr hf_ge
                have hu_ge : u ≥ intHalf ity.size := by
                  have := Int.mul_le_mul_of_nonneg_right hf_ge' hp0
                  rw [hpow_half] at this; exact Int.le_trans this hl_u
                simp only [hf_ge, ↓reduceIte, val, hs, hsgn, Bool.true_and, decide_eq_true hu_ge]
                change ITree.ret (some (tail.foldl foldAccU8 (Int.ofNat first.toNat - 256))) = _
                rw [foldl_acc_shift tail (Int.ofNat first.toNat) (Int.ofNat first.toNat - 256), hu_eq]
                have heq : u + (Int.ofNat first.toNat - 256 - Int.ofNat first.toNat) * Int.ofNat (256 ^ tail.length) =
                    u - intMod ity.size := by have := hpow_mod; omega
                rw [heq]
              · have hf_lt' : Int.ofNat first.toNat < 128 := Int.ofNat_lt.mpr (Nat.lt_of_not_le hf_ge)
                have hu_lt_h : u < intHalf ity.size := by
                  have hle : Int.ofNat first.toNat + 1 ≤ 128 := by omega
                  have := Int.mul_le_mul_of_nonneg_right hle hp0
                  rw [hpow_half] at this; exact Int.lt_of_lt_of_le hu_u this
                have hng : ¬ (u ≥ intHalf ity.size) := by omega
                simp only [hf_ge, ↓reduceIte, val, hs, hsgn, Bool.true_and,
                  decide_eq_false hng, Bool.false_eq_true]
                change ITree.ret (some (tail.foldl foldAccU8 (Int.ofNat first.toNat))) = ITree.ret (some u)
                rw [hu_eq]
        · have hm2 := intMod_eq_two_half ity.size hpos
          have huns : (Signedness.Unsigned == Signedness.Signed) = false := rfl
          have hsgn : (Signedness.Signed == Signedness.Signed) = true := rfl
          cases hs : ity.signed with
          | Unsigned =>
            have hval : val = u := by simp [val, hs, huns]
            rw [hval]
            exact ⟨(canRepresent_iff_bounds ity u).mpr ⟨hpos, by simp [intTypeBounds, hs, hu_nonneg, hu_lt]⟩,
              by simp [toUnsignedVal, Int.not_lt.mpr hu_nonneg]⟩
          | Signed =>
            by_cases hge : u ≥ intHalf ity.size
            · have hval : val = u - intMod ity.size := by simp [val, hs, hsgn, hge]
              rw [hval]
              refine ⟨(canRepresent_iff_bounds ity (u - intMod ity.size)).mpr
                ⟨hpos, by simp [intTypeBounds, hs]; omega, by simp [intTypeBounds, hs]; omega⟩, ?_⟩
              simp [toUnsignedVal, show u - intMod ity.size < 0 by omega]
            · have hval : val = u := by simp [val, hs, hsgn, hge]
              rw [hval]
              refine ⟨(canRepresent_iff_bounds ity u).mpr
                ⟨hpos, by simp [intTypeBounds, hs]; omega, by simp [intTypeBounds, hs]; omega⟩, ?_⟩
              simp [toUnsignedVal, Int.not_lt.mpr hu_nonneg]

theorem mapM_data_mapIdx {Prov : Type} :
    ∀ (l : List UInt8) (g : Nat → Option (ProvenanceFrag Prov)),
      (l.mapIdx (fun i b => AbstractByte.Init b (g i))).mapM AbstractByte.data = some l
  | [], _ => rfl
  | b :: bs, g => by
    simp only [List.mapIdx_cons, List.mapM_cons, AbstractByte.data, pure, Option.bind_eq_bind]
    change Option.bind (some b) (fun y => Option.bind
      ((bs.mapIdx (fun i x => AbstractByte.Init x (g (i + 1)))).mapM AbstractByte.data)
      (fun ys => some (y :: ys))) = some (b :: bs)
    rw [mapM_data_mapIdx bs (fun i => g (i + 1))]
    rfl

theorem mapM_data_map_none {Prov : Type} :
    ∀ (l : List UInt8), (l.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).mapM AbstractByte.data = some l
  | [] => rfl
  | b :: bs => by
    simp only [List.map_cons, List.mapM_cons, AbstractByte.data, pure, Option.bind_eq_bind]
    change Option.bind (some b) (fun y => Option.bind
      ((bs.map (fun b => (AbstractByte.Init b none : AbstractByte Prov))).mapM AbstractByte.data)
      (fun ys => some (y :: ys))) = some (b :: bs)
    rw [mapM_data_map_none bs]
    rfl

theorem decodeIntBytes_unsigned_of_data (T : Type) [Target T] {Prov : Type}
    (sz : Size) (u : Int) (bs : SpecList (AbstractByte Prov)) (bs_u8 : List UInt8)
    (hmap : bs.mapM AbstractByte.data = some bs_u8)
    (henc : (Target.endianness T).encode .Unsigned sz u = some bs_u8) :
    OptionT.run (decodeIntBytes T ⟨.Unsigned, sz⟩ bs) = ITree.ret (some u) := by
  have hlen_u8 : bs_u8.length = sz.raw := Endianness.encode_length henc
  have hblen : bs.length = sz.raw := by rw [← hlen_u8, mapM_data_length bs bs_u8 hmap]
  have hdec := Endianness.decode_encode (Target.endianness T) .Unsigned sz u bs_u8 henc
  unfold decodeIntBytes
  have hne : (SpecList.len bs != sz.bytes) = false := by simp [SpecList.len, Size.bytes, hblen]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change OptionT.run ((OptionT.mk (pure (bs.mapM AbstractByte.data))) >>=
    (fun bd => OptionT.lift ((Target.endianness T).decode .Unsigned bd))) = _
  rw [hmap]
  simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, pure_bind, OptionT.run_lift, Option.elim]
  rw [hdec]; rfl

def BytesSatisfyKey (T : Type) [Target T] {Prov : Type} (bs : SpecList (AbstractByte Prov))
    (k : Offset × Size) (ivs : List Interval) : Prop :=
  0 < k.2.raw ∧ k.1.raw + k.2.raw ≤ bs.length ∧
  ∃ sub u, SpecList.subsliceWithLengthM bs k.1.bytes k.2.bytes = ITree.ret sub ∧
    OptionT.run (decodeIntBytes T ⟨.Unsigned, k.2⟩ sub) = ITree.ret (some u) ∧
    memIvs u ivs

def BytesSatisfyEnv (T : Type) [Target T] {Prov : Type} (bs : SpecList (AbstractByte Prov))
    (env : ScalarEnv) : Prop :=
  ∀ p ∈ env, BytesSatisfyKey T bs p.1 p.2

theorem bytesSatisfyEnv_lookup (T : Type) [Target T] {Prov : Type}
    (bs : SpecList (AbstractByte Prov)) (env : ScalarEnv) (k : Offset × Size) (ivs : List Interval)
    (henv : BytesSatisfyEnv T bs env) (hlu : lookupScalar env k = some ivs) :
    BytesSatisfyKey T bs k ivs := by
  unfold lookupScalar at hlu
  cases hf : env.find? (fun p => p.1 == k) with
  | none => rw [hf] at hlu; cases hlu
  | some p =>
    rw [hf] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu; subst hlu
    have hmem := List.mem_of_find?_eq_some hf
    have heq : p.1 = k := by
      have hp := List.find?_some hf
      rcases p with ⟨⟨⟨o1⟩, ⟨s1⟩⟩, _⟩
      rcases k with ⟨⟨o2⟩, ⟨s2⟩⟩
      simp only [BEq.beq] at hp
      have h1 : (o1 == o2) = true ∧ (s1 == s2) = true := Bool.and_eq_true _ _ |>.mp hp
      rw [beq_iff_eq.mp h1.1, beq_iff_eq.mp h1.2]
    rw [← heq]; exact henv p hmem

theorem bytesSatisfyEnv_setScalar (T : Type) [Target T] {Prov : Type}
    (bs : SpecList (AbstractByte Prov)) (env : ScalarEnv) (k : Offset × Size) (ivs : List Interval)
    (henv : BytesSatisfyEnv T bs env) (hk : BytesSatisfyKey T bs k ivs) :
    BytesSatisfyEnv T bs (setScalar env k ivs) := by
  intro p hp
  unfold setScalar at hp
  simp only [List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hm, _⟩
  · exact hk
  · exact henv p hm

theorem bytesSatisfyKey_of_subslice_eq (T : Type) [Target T] {Prov : Type}
    (bs0 bs1 : SpecList (AbstractByte Prov)) (k : Offset × Size) (ivs : List Interval)
    (hlen : bs1.length = bs0.length)
    (hsub : SpecList.subsliceWithLengthM bs1 k.1.bytes k.2.bytes =
      SpecList.subsliceWithLengthM bs0 k.1.bytes k.2.bytes)
    (hk : BytesSatisfyKey T bs0 k ivs) : BytesSatisfyKey T bs1 k ivs := by
  rcases hk with ⟨hpos, hfit, sub, u, hs, hdec, hm⟩
  exact ⟨hpos, hlen ▸ hfit, sub, u, hsub.trans hs, hdec, hm⟩

theorem bytesSatisfyEnv_merge (T : Type) [Target T] {Prov : Type}
    (bs : SpecList (AbstractByte Prov)) :
    ∀ envs : List ScalarEnv, (∃ e ∈ envs, BytesSatisfyEnv T bs e) →
      BytesSatisfyEnv T bs (mergeScalarEnvList envs)
  | [], ⟨_, hm, _⟩ => by cases hm
  | [e], ⟨e', hm, he⟩ => by
    simp only [List.mem_singleton] at hm; subst hm
    simpa [mergeScalarEnvList] using he
  | e1 :: e2 :: rest, ⟨e', hm, he⟩ => by
    intro p hp
    unfold mergeScalarEnvList at hp
    unfold intersectScalarEnvs at hp
    simp only [List.mem_filterMap] at hp
    rcases hp with ⟨⟨k, ivs1⟩, hm1, hmap⟩
    cases hlu : lookupScalar (mergeScalarEnvList (e2 :: rest)) k with
    | none => rw [hlu] at hmap; cases hmap
    | some ivs2 =>
      rw [hlu] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
      subst hmap
      rcases List.mem_cons.mp hm with rfl | hrest
      · rcases he (k, ivs1) hm1 with ⟨hpos, hfit, sub, u, hs, hdec, hmem1⟩
        exact ⟨hpos, hfit, sub, u, hs, hdec, (memIvs_mergeIvs u ivs1 ivs2).mpr (Or.inl hmem1)⟩
      · have ih := bytesSatisfyEnv_merge T bs (e2 :: rest) ⟨e', hrest, he⟩
        rcases bytesSatisfyEnv_lookup T bs (mergeScalarEnvList (e2 :: rest)) k ivs2 ih hlu with
          ⟨hpos, hfit, sub, u, hs, hdec, hmem2⟩
        exact ⟨hpos, hfit, sub, u, hs, hdec, (memIvs_mergeIvs u ivs1 ivs2).mpr (Or.inr hmem2)⟩

private theorem forIn_encodeDisc_write_spec (T : Type) [Target T] {Prov : Type} :
    ∀ (entries : List (Offset × (IntType × Int)))
      (bytes0 bytes1 : SpecList (AbstractByte Prov)),
      (forIn entries PUnit.unit
        (fun x (__s : PUnit) =>
          (liftM (encodeIntBytes T x.2.1 (Prov := Prov) x.2.2) : StateT _ PanicM _).bind fun value_bytes =>
            ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
              (liftM (SpecList.writeSubsliceAtIndexM cur x.1.bytes value_bytes) : StateT _ PanicM _).bind fun next =>
                set next).bind fun _ => StateT.pure (ForInStep.yield PUnit.unit))
        bytes0) = ITree.ret (PUnit.unit, bytes1) →
      entries.Pairwise (fun a b => rangeDisjoint a.1 a.2.1.size b.1 b.2.1.size = true) →
      (∀ e ∈ entries, e.2.1.canRepresent e.2.2 = true ∧
        0 < e.2.1.size.raw ∧ e.1.raw + e.2.1.size.raw ≤ bytes0.length) →
      bytes1.length = bytes0.length ∧
      (∀ o s, o.raw + s.raw ≤ bytes0.length →
        (∀ e ∈ entries, rangeDisjoint o s e.1 e.2.1.size = true) →
        SpecList.subsliceWithLengthM bytes1 o.bytes s.bytes =
          SpecList.subsliceWithLengthM bytes0 o.bytes s.bytes) ∧
      (∀ ot it val, (ot, (it, val)) ∈ entries →
        BytesSatisfyKey T bytes1 (ot, it.size) (toUnsignedIvs it [(val, val + 1)]))
  | [], bytes0, bytes1, hrun, _, _ => by
    simp only [List.forIn_nil, pure, StateT.pure, ITree.pure, ITree.ret.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, rfl⟩
    exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ hm => by cases hm⟩
  | (ot, (it, val)) :: rest, bytes0, bytes1, hrun, hpw, hfit => by
    obtain ⟨hrep, hpos, hbound⟩ := hfit (ot, (it, val)) (by simp)
    simp only [List.forIn_cons, StateT.bind, bind] at hrun
    obtain ⟨⟨step, next_s⟩, hs, hrest⟩ := panic_bind_eq_ret _ _ _ hrun
    simp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      StateT.lift, StateT.get, get, getThe, MonadStateOf.get, StateT.set, set, MonadStateOf.set,
      StateT.pure, pure, ITree.pure] at hs
    obtain ⟨vbytes_p, hv1, h1⟩ := panic_bind_eq_ret _ _ _ hs
    obtain ⟨value_bytes, henc, hv2⟩ := panic_bind_eq_ret _ _ _ hv1
    cases hv2
    obtain ⟨cur_p, hc1, h1'⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨cur_p2, hget, hw_bind⟩ := panic_bind_eq_ret _ _ _ hc1
    cases hget
    obtain ⟨bytes2_p, hw1, h2⟩ := panic_bind_eq_ret _ _ _ hw_bind
    obtain ⟨next, hw, hw2⟩ := panic_bind_eq_ret _ _ _ hw1
    cases hw2; cases h2; cases h1'
    dsimp only at hrest
    have hlen_vb := encodeIntBytes_length T it val value_bytes ((runPanic_eq_ok_iff _ _).mpr henc)
    have hvb_len : value_bytes.length = it.size.raw := by simpa [Size.bytesNat] using hlen_vb
    have hnext_len := (writeSubsliceAtIndexM_spec bytes0 value_bytes next ot.bytes hw).2.2.2
    obtain ⟨ih_len, ih_sub, ih_keys⟩ := forIn_encodeDisc_write_spec T rest next bytes1 hrest
      (List.Pairwise.tail hpw) (fun e he => by
        have h := hfit e (List.mem_cons_of_mem _ he); rw [hnext_len]; exact h)
    refine ⟨ih_len.trans hnext_len, fun o s hos hdisj => ?_, fun ot' it' val' hm => ?_⟩
    · have ho_rest := ih_sub o s (by rw [hnext_len]; exact hos)
        (fun e he => hdisj e (List.mem_cons_of_mem _ he))
      have hdisj0 := hdisj (ot, (it, val)) (by simp)
      unfold rangeDisjoint at hdisj0
      have hdisj_nat : o.raw + s.raw ≤ ot.raw ∨ ot.raw + value_bytes.length ≤ o.raw := by
        rw [hvb_len]
        rcases Bool.or_eq_true _ _ |>.mp hdisj0 with h | h
        · exact Or.inl (of_decide_eq_true h)
        · exact Or.inr (of_decide_eq_true h)
      have hsub0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes0 value_bytes next
        ot.bytes o.bytes s.bytes hw (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by simpa [Size.bytes] using hos) (by simpa [Size.bytes] using hdisj_nat)
      exact ho_rest.trans hsub0
    · simp only [List.mem_cons] at hm
      rcases hm with heq | hmem_rest
      · cases heq
        have hdisj_rest : ∀ e ∈ rest, rangeDisjoint ot it.size e.1 e.2.1.size = true :=
          fun e he => List.rel_of_pairwise_cons hpw he
        have hsub_keep := ih_sub ot it.size (by rw [hnext_len]; exact hbound) hdisj_rest
        have hsame := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes0 value_bytes next ot.bytes hw
        have hsame' : SpecList.subsliceWithLengthM next ot.bytes it.size.bytes = ITree.ret value_bytes := by
          simpa [Size.bytes, hvb_len] using hsame
        have henc_u : runPanic (encodeIntBytes T ⟨.Unsigned, it.size⟩ (toUnsignedVal it val)) =
            .ok value_bytes := by
          rw [← encodeIntBytes_eq_unsigned T it val hrep]
          exact (runPanic_eq_ok_iff _ _).mpr henc
        have hdec_u := decodeIntBytes_encodeIntBytes_ret T ⟨.Unsigned, it.size⟩ (toUnsignedVal it val)
          value_bytes henc_u
        have hmem_u : memIvs (toUnsignedVal it val) (toUnsignedIvs it [(val, val + 1)]) :=
          (memIvs_toUnsignedIvs it [(val, val + 1)] val hrep).mpr
            ⟨(val, val + 1), by simp, Int.le_refl _, by omega⟩
        exact ⟨hpos, by rw [ih_len, hnext_len]; exact hbound, value_bytes, toUnsignedVal it val,
          hsub_keep.trans hsame', hdec_u, hmem_u⟩
      · exact ih_keys ot' it' val' hmem_rest

theorem variantValidScalars_sound (T : Type) [Target T] {Prov : Type}
    (vty : Ty) (vtag : SpecMap Offset (IntType × Int)) (size : Size)
    (bytes0 bytes1 : SpecList (AbstractByte Prov))
    (hlen0 : bytes0.length = size.raw)
    (henv0 : BytesSatisfyEnv T bytes0 (vty.validScalars T))
    (hdisj : checkTaggerDisjointAux vtag.entries (vty.usedBytes T) = .ok ())
    (htag : ∀ e ∈ vtag.entries, 0 < e.2.1.size.raw ∧
      e.2.1.canRepresent e.2.2 = true ∧ e.1.raw + e.2.1.size.raw ≤ size.raw)
    (hdisc : StateT.run (encodeDiscriminant T (fun offset value_bytes =>
      ((get : StateT (SpecList (AbstractByte Prov)) PanicM _).bind fun cur =>
        (liftM (SpecList.writeSubsliceAtIndexM cur offset.bytes value_bytes) : StateT _ PanicM _).bind
          fun next => set next)) vtag) bytes0 = ITree.ret (PUnit.unit, bytes1)) :
    bytes1.length = size.raw ∧
    (∀ u ∈ vty.usedBytes T, 0 < u.2.raw → u.1.raw + u.2.raw ≤ size.raw →
      SpecList.subsliceWithLengthM bytes1 u.1.bytes u.2.bytes =
        SpecList.subsliceWithLengthM bytes0 u.1.bytes u.2.bytes) ∧
    BytesSatisfyEnv T bytes1 (variantValidScalars (vty.validScalars T) vtag) := by
  unfold encodeDiscriminant at hdisc
  simp only [StateT.run, StateT.bind, bind, pure, StateT.pure, ITree.pure] at hdisc
  obtain ⟨⟨fst_u, b'⟩, hd, hend⟩ := panic_bind_eq_ret _ _ _ hdisc
  cases fst_u; cases hend
  obtain ⟨hpw, hused⟩ := checkTaggerDisjointAux_spec vtag.entries (vty.usedBytes T) hdisj
  obtain ⟨hlen1, hsub1, hkeys1⟩ := forIn_encodeDisc_write_spec T vtag.entries bytes0 b' hd hpw
    (fun e he => by have h := htag e he; rw [hlen0]; exact ⟨h.2.1, h.1, h.2.2⟩)
  refine ⟨hlen1.trans hlen0, fun u hu hupos hufit => ?_, fun p hp => ?_⟩
  · exact hsub1 u.1 u.2 (by rw [hlen0]; exact hufit) (fun t ht => by
      have := hused t ht u hu; unfold rangeDisjoint at this ⊢; rw [Bool.or_comm]; exact this)
  · unfold variantValidScalars at hp
    simp only [List.mem_append] at hp
    rcases hp with hkept | htags
    · simp only [List.mem_filter, Bool.not_eq_true'] at hkept
      obtain ⟨hpmem, hnoov⟩ := hkept
      have hk0 := henv0 p hpmem
      have hdisj_p : ∀ e ∈ vtag.entries, rangeDisjoint p.1.1 p.1.2 e.1 e.2.1.size = true := by
        intro e he
        have : rangesOverlap p.1.1 p.1.2 e.1 e.2.1.size = false := by
          cases hov : rangesOverlap p.1.1 p.1.2 e.1 e.2.1.size
          · rfl
          · have hany : (vtag.entries.any fun (ot, (it, _)) => rangesOverlap p.1.1 p.1.2 ot it.size) = true :=
              List.any_eq_true.mpr ⟨e, he, by simpa using hov⟩
            rw [hany] at hnoov; cases hnoov
        unfold rangesOverlap at this
        cases h : rangeDisjoint p.1.1 p.1.2 e.1 e.2.1.size <;> simp_all
      exact bytesSatisfyKey_of_subslice_eq T bytes0 b' p.1 p.2 hlen1
        (hsub1 p.1.1 p.1.2 hk0.2.1 hdisj_p) hk0
    · simp only [List.mem_filterMap] at htags
      rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
      split at hsome
      · simp only [Option.some.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        exact hkeys1 ot it val hm_t
      · cases hsome

private theorem checkDiscrChildrenComplete_mem (expected : Int) (env : ScalarEnv)
    (off : Offset) (vty : IntType) (uivs : List Interval) :
    ∀ (entries : List ((Int × Int) × Discriminator)),
      checkDiscrChildrenComplete expected env off vty uivs entries = .ok () →
      ∀ s e child, ((s, e), child) ∈ entries →
        let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
        brUivs ≠ [] →
        checkDiscrComplete expected (setScalar env (off, vty.size) brUivs) child = .ok ()
  | [], _, _, _, _, hm, _ => by cases hm
  | ((s0, e0), c0) :: rest, h, s, e, child, hm, hne => by
    unfold checkDiscrChildrenComplete at h
    dsimp only at h
    simp only [List.mem_cons] at hm
    by_cases hemp0 : (interIvs uivs (toUnsignedIvs vty [(s0, e0)])).isEmpty
    · simp only [hemp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases hm with h1 | hmem
      · cases h1
        have hemp : interIvs uivs (toUnsignedIvs vty [(s0, e0)]) = [] := by
          cases hbr : interIvs uivs (toUnsignedIvs vty [(s0, e0)]) <;> simp_all
        exact absurd hemp hne
      · exact checkDiscrChildrenComplete_mem expected env off vty uivs rest h s e child hmem hne
    · simp only [hemp0, Bool.not_false, ↓reduceIte] at h
      obtain ⟨_, h0, hrest⟩ := wf_bind_ok _ _ _ h
      rcases hm with h1 | hmem
      · cases h1; exact h0
      · exact checkDiscrChildrenComplete_mem expected env off vty uivs rest hrest s e child hmem hne

theorem discr_complete_sound (T : Type) [Target T] {Prov : Type}
    (expected : Int) (bs : SpecList (AbstractByte Prov)) :
    ∀ (d : Discriminator) (env : ScalarEnv),
      checkDiscrComplete expected env d = .ok () →
      BytesSatisfyEnv T bs env →
      decodeDiscriminant T (fun offset sz => bs.subsliceWithLengthM offset.bytes sz.bytes) d =
        ITree.ret (some expected) := by
  intro d env
  refine Nat.strongRecOn (motive := fun m => ∀ (d : Discriminator) (env : ScalarEnv),
      sizeOf d ≤ m → checkDiscrComplete expected env d = .ok () →
      BytesSatisfyEnv T bs env →
      decodeDiscriminant T (fun offset sz => bs.subsliceWithLengthM offset.bytes sz.bytes) d =
        ITree.ret (some expected)) (sizeOf d) ?_ d env (Nat.le_refl _)
  intro m ih d env hsz hcomp henv
  cases d with
  | Known val =>
    unfold checkDiscrComplete at hcomp
    have heq := beq_iff_eq.mp (ensureWfPure_ok _ _ hcomp)
    subst heq; simp [decodeDiscriminant, pure, ITree.pure]
  | Invalid => unfold checkDiscrComplete at hcomp; cases hcomp
  | Branch off vty fb children =>
    rcases children with ⟨entries⟩
    unfold checkDiscrComplete at hcomp
    cases hlu : lookupScalar env (off, vty.size) with
    | none => rw [hlu] at hcomp; cases hcomp
    | some uivs =>
      rw [hlu] at hcomp; dsimp only at hcomp
      obtain ⟨_, hchildren, hfb_step⟩ := wf_bind_ok _ _ _ hcomp
      obtain ⟨hpos, hfit, sub, u, hsub, hdec_u, hmem_u⟩ :=
        bytesSatisfyEnv_lookup T bs env (off, vty.size) uivs henv hlu
      obtain ⟨hu0, hult, val, hdec_val, hrep, hu_val⟩ :=
        decodeIntBytes_unsigned_sound T vty sub u hpos hdec_u
      unfold decodeDiscriminant
      simp only [Bind.bind, Pure.pure, ITree.pure]
      rw [hsub]; dsimp only [ITree.bind]
      change ITree.bind (OptionT.run (decodeIntBytes T vty sub)) _ = _
      rw [hdec_val]; dsimp only [ITree.bind]
      cases hfind : entries.find? (fun ((s, e), _) => decide (s ≤ val) && decide (val < e)) with
      | some p =>
        rcases p with ⟨⟨s, e⟩, child⟩
        have hmem_e := List.mem_of_find?_eq_some hfind
        have hbounds := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        let brUivs := interIvs uivs (toUnsignedIvs vty [(s, e)])
        have hmem_br : memIvs u brUivs := by
          refine (memIvs_interIvs u uivs (toUnsignedIvs vty [(s, e)])).mpr ⟨hmem_u, ?_⟩
          rw [← hu_val]
          exact (memIvs_toUnsignedIvs vty [(s, e)] val hrep).mpr
            ⟨(s, e), by simp, hbounds.1, hbounds.2⟩
        have hbr_ne : brUivs ≠ [] := by
          intro hnil; obtain ⟨iv, hiv, _⟩ := hmem_br; rw [hnil] at hiv; cases hiv
        have hcomp_c := checkDiscrChildrenComplete_mem expected env off vty uivs entries hchildren
          s e child hmem_e hbr_ne
        have henv_c := bytesSatisfyEnv_setScalar T bs env (off, vty.size) brUivs henv
          ⟨hpos, hfit, sub, u, hsub, hdec_u, hmem_br⟩
        have hlt_c : sizeOf child < sizeOf (Discriminator.Branch off vty fb ⟨entries⟩) := by
          have hm := List.sizeOf_lt_of_mem hmem_e; simp [Prod.mk.sizeOf_spec] at hm ⊢; omega
        exact ih (m - 1) (by omega) child (setScalar env (off, vty.size) brUivs) (by omega) hcomp_c henv_c
      | none =>
        let fbUivs := subtractIvs uivs (toUnsignedIvs vty (entries.map Prod.fst))
        have hnot_mem : ¬ memIvs val (entries.map Prod.fst) := by
          rintro ⟨⟨s, e⟩, hmp, hs1, hs2⟩
          simp only [List.mem_map] at hmp
          rcases hmp with ⟨⟨⟨s', e'⟩, c'⟩, hm_c, heq⟩
          cases heq
          have hf := List.find?_eq_none.mp hfind ((s, e), c') hm_c
          dsimp only at hs1 hs2 hf
          simp [hs1, hs2] at hf
        have hnot_u : ¬ memIvs u (toUnsignedIvs vty (entries.map Prod.fst)) := by
          intro hm; rw [← hu_val] at hm
          exact hnot_mem ((memIvs_toUnsignedIvs vty (entries.map Prod.fst) val hrep).mp hm)
        have hmem_fb : memIvs u fbUivs :=
          (memIvs_subtractIvs u uivs (toUnsignedIvs vty (entries.map Prod.fst))).mpr ⟨hmem_u, hnot_u⟩
        have hfb_ne : !(fbUivs).isEmpty = true := by
          cases h : fbUivs with
          | nil => obtain ⟨iv, hiv, _⟩ := hmem_fb; rw [h] at hiv; cases hiv
          | cons _ _ => rfl
        have hcomp_fb : checkDiscrComplete expected (setScalar env (off, vty.size) fbUivs) fb = .ok () := by
          change (if !(fbUivs).isEmpty = true then checkDiscrComplete expected (setScalar env (off, vty.size) fbUivs) fb else pure ()) = .ok () at hfb_step
          rw [hfb_ne] at hfb_step
          exact hfb_step
        have henv_fb := bytesSatisfyEnv_setScalar T bs env (off, vty.size) fbUivs henv
          ⟨hpos, hfit, sub, u, hsub, hdec_u, hmem_fb⟩
        have hlt_fb : sizeOf fb < sizeOf (Discriminator.Branch off vty fb ⟨entries⟩) := by
          simp; omega
        exact ih (m - 1) (by omega) fb (setScalar env (off, vty.size) fbUivs) (by omega) hcomp_fb henv_fb

end DiscrSoundness

section MainRoundTripFull

def AgreesOn {Prov : Type} (bs1 bs0 : SpecList (AbstractByte Prov))
    (ubs : List (Offset × Size)) : Prop :=
  ∀ u ∈ ubs, 0 < u.2.raw → u.1.raw + u.2.raw ≤ bs0.length →
    SpecList.subsliceWithLengthM bs1 u.1.bytes u.2.bytes =
      SpecList.subsliceWithLengthM bs0 u.1.bytes u.2.bytes

theorem agreesOn_mono {Prov : Type} (bs1 bs0 : SpecList (AbstractByte Prov))
    (u1 u2 : List (Offset × Size)) (hsub : ∀ x ∈ u1, x ∈ u2)
    (h : AgreesOn bs1 bs0 u2) : AgreesOn bs1 bs0 u1 :=
  fun u hu => h u (hsub u hu)

theorem agreesOn_trans {Prov : Type} (bs2 bs1 bs0 : SpecList (AbstractByte Prov))
    (ubs : List (Offset × Size)) (hlen : bs1.length = bs0.length)
    (h21 : AgreesOn bs2 bs1 ubs) (h10 : AgreesOn bs1 bs0 ubs) :
    AgreesOn bs2 bs0 ubs :=
  fun u hu hpos hfit =>
    (h21 u hu hpos (by rw [hlen]; exact hfit)).trans (h10 u hu hpos hfit)

theorem bs_eq_of_agreesOn_full {Prov : Type} (bs1 bs0 : SpecList (AbstractByte Prov))
    (sz : Size) (hpos : 0 < sz.raw) (h1 : bs1.length = sz.raw) (h0 : bs0.length = sz.raw)
    (hag : AgreesOn bs1 bs0 [(Size.ZERO, sz)]) : bs1 = bs0 := by
  have heq := hag (Size.ZERO, sz) (by simp) hpos (by simp [Size.ZERO, h0])
  rw [subsliceWithLengthM_eq_ret bs1 Size.ZERO.bytes sz.bytes (by simp [Size.ZERO, Size.bytes])
        (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, h1]),
      subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes sz.bytes (by simp [Size.ZERO, Size.bytes])
        (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, h0])] at heq
  have htake := ITree.ret.inj heq
  simp only [Size.ZERO, Size.bytes, Int.ofNat_eq_natCast, List.drop_zero, Int.toNat_natCast] at htake
  have he1 : List.take sz.raw bs1 = bs1 := by rw [← h1, List.take_length]
  have he0 : List.take sz.raw bs0 = bs0 := by rw [← h0, List.take_length]
  rwa [he1, he0] at htake

theorem subsliceWithLengthM_subsliceWithLengthM {α : Type} (bs sub : List α)
    (off1 len1 off2 len2 : Nat)
    (hfit1 : off1 + len1 ≤ bs.length) (hfit2 : off2 + len2 ≤ len1)
    (hsub : SpecList.subsliceWithLengthM bs (Int.ofNat off1) (Int.ofNat len1) = ITree.ret sub) :
    SpecList.subsliceWithLengthM sub (Int.ofNat off2) (Int.ofNat len2) =
      SpecList.subsliceWithLengthM bs (Int.ofNat (off1 + off2)) (Int.ofNat len2) := by
  rw [subsliceWithLengthM_eq_ret bs (Int.ofNat off1) (Int.ofNat len1)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simpa [Int.ofNat_eq_natCast] using hfit1)] at hsub
  cases hsub
  have hslen : ((bs.drop off1).take len1).length = len1 := by
    rw [List.length_take_of_le]; rw [List.length_drop]; omega
  rw [subsliceWithLengthM_eq_ret _ (Int.ofNat off2) (Int.ofNat len2)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simpa [hslen, Int.ofNat_eq_natCast] using hfit2),
    subsliceWithLengthM_eq_ret bs (Int.ofNat (off1 + off2)) (Int.ofNat len2)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega)]
  congr 1
  simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]

theorem agreesOn_shift_subslice {Prov : Type}
    (bs1 bs0 sub1 sub0 : SpecList (AbstractByte Prov))
    (off : Offset) (fsz : Size) (ubs : List (Offset × Size))
    (hfit1 : off.raw + fsz.raw ≤ bs1.length) (hfit0 : off.raw + fsz.raw ≤ bs0.length)
    (hsub1 : SpecList.subsliceWithLengthM bs1 off.bytes fsz.bytes = ITree.ret sub1)
    (hsub0 : SpecList.subsliceWithLengthM bs0 off.bytes fsz.bytes = ITree.ret sub0)
    (hsub0_len : sub0.length = fsz.raw)
    (hag : AgreesOn bs1 bs0 (shiftUsedBytes off ubs)) :
    AgreesOn sub1 sub0 ubs := by
  intro ⟨uo, us⟩ hu hpos hfit
  rw [hsub0_len] at hfit
  dsimp only at hfit hpos ⊢
  have hm_sh : (off + uo, us) ∈ shiftUsedBytes off ubs :=
    List.mem_map.mpr ⟨(uo, us), hu, rfl⟩
  have h10 := hag (off + uo, us) hm_sh hpos (by change off.raw + uo.raw + us.raw ≤ bs0.length; omega)
  have hs1 := subsliceWithLengthM_subsliceWithLengthM bs1 sub1 off.raw fsz.raw uo.raw us.raw hfit1 hfit
    (by simpa [Size.bytes] using hsub1)
  have hs0 := subsliceWithLengthM_subsliceWithLengthM bs0 sub0 off.raw fsz.raw uo.raw us.raw hfit0 hfit
    (by simpa [Size.bytes] using hsub0)
  change SpecList.subsliceWithLengthM sub1 (Int.ofNat uo.raw) (Int.ofNat us.raw) =
    SpecList.subsliceWithLengthM sub0 (Int.ofNat uo.raw) (Int.ofNat us.raw)
  rw [hs1, hs0]
  exact h10

private theorem validScalars_shift_subslice (T : Type) [Target T] {Prov : Type}
    (bs sub : SpecList (AbstractByte Prov)) (off : Offset) (fsz : Size) (env : ScalarEnv)
    (hfit : off.raw + fsz.raw ≤ bs.length)
    (hsub : SpecList.subsliceWithLengthM bs off.bytes fsz.bytes = ITree.ret sub)
    (hsub_len : sub.length = fsz.raw)
    (henv : BytesSatisfyEnv T sub env)
    (hbnd : ∀ p ∈ env, 0 < p.1.2.raw ∧ p.1.1.raw + p.1.2.raw ≤ fsz.raw) :
    BytesSatisfyEnv T bs (shiftScalars off env) := by
  intro ⟨⟨ko, ks⟩, ivs⟩ hp
  unfold shiftScalars at hp
  simp only [List.mem_map, Prod.mk.injEq] at hp
  rcases hp with ⟨⟨⟨uo, us⟩, ivs'⟩, hmem, hko, rfl⟩
  rcases hko with ⟨rfl, rfl⟩
  rcases henv ((uo, us), ivs') hmem with ⟨hpos, _, ssub, u, hss, hdec, hmem_u⟩
  obtain ⟨_, hufit⟩ := hbnd ((uo, us), ivs') hmem
  dsimp only at hufit
  have hsub2 := subsliceWithLengthM_subsliceWithLengthM bs sub off.raw fsz.raw uo.raw us.raw hfit hufit
    (by simpa [Size.bytes] using hsub)
  change SpecList.subsliceWithLengthM sub (Int.ofNat uo.raw) (Int.ofNat us.raw) = _ at hsub2
  have hss' : SpecList.subsliceWithLengthM sub (Int.ofNat uo.raw) (Int.ofNat us.raw) = ITree.ret ssub := by
    simpa [Size.bytes] using hss
  rw [hss'] at hsub2
  refine ⟨hpos, by change off.raw + uo.raw + us.raw ≤ bs.length; omega, ssub, u, ?_, hdec, hmem_u⟩
  exact hsub2.symm

private theorem ptr_pos_of_inBounds {addr : Int} {sz : Size}
    (h : SpecInt.inBounds addr .Unsigned sz = true) : 0 < sz.raw := by
  unfold SpecInt.inBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  cases hsz : sz.raw with
  | zero => simp [Size.isZero, hsz] at h
  | succ k => omega

private theorem list_mapM_subslice_congr {α : Type} {Prov : Type}
    (bs1 bs0 : SpecList (AbstractByte Prov))
    (l : List α) (f : α → SpecList (AbstractByte Prov) → PanicM (SpecList (AbstractByte Prov)))
    (hf : ∀ x ∈ l, f x bs1 = f x bs0) :
    l.mapM (fun x => (liftM (f x bs1) : OptionM PanicSig (SpecList (AbstractByte Prov)))) =
      l.mapM (fun x => (liftM (f x bs0) : OptionM PanicSig (SpecList (AbstractByte Prov)))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mapM_cons, hf a (by simp), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]

private theorem decode_union_congr (T : Type) [Target T] (prog : Program) {Prov : Type} [BEq Prov]
    (fields : List (Offset × Ty)) (chunks : SpecList (Offset × Size)) (size : Size) (align : Align)
    (bs1 bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Union fields chunks size align).Wf T prog)
    (h1 : bs1.length = size.raw) (h0 : bs0.length = size.raw)
    (hag : AgreesOn bs1 bs0 ((Ty.Union fields chunks size align).usedBytes T)) :
    OptionT.run ((Ty.Union fields chunks size align).decode T bs1) =
      OptionT.run ((Ty.Union fields chunks size align).decode T bs0) := by
  have hwf_c := (Ty.wf_union T prog fields chunks size align hwf).1
  have hsub_eq : ∀ c ∈ chunks, SpecList.subsliceWithLengthM bs1 c.1.bytes c.2.bytes =
      SpecList.subsliceWithLengthM bs0 c.1.bytes c.2.bytes := by
    intro ⟨off, csz⟩ hc
    by_cases hpos : 0 < csz.raw
    · have hm : (off, csz) ∈ (Ty.Union fields chunks size align).usedBytes T := by
        unfold Ty.usedBytes; exact List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩
      exact hag (off, csz) hm hpos (by rw [h0]; exact hwf_c (off, csz) hc)
    · have hcz : csz.raw = 0 := by omega
      have hfit : off.raw ≤ size.raw := by have := hwf_c (off, csz) hc; dsimp only at this; omega
      rw [subsliceWithLengthM_eq_ret bs1 off.bytes csz.bytes (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (by simp [Size.bytes, h1, hcz, hfit]),
          subsliceWithLengthM_eq_ret bs0 off.bytes csz.bytes (Int.natCast_nonneg _)
            (Int.natCast_nonneg _) (by simp [Size.bytes, h0, hcz, hfit])]
      simp [Size.bytes, hcz]
  unfold Ty.decode
  have hb1 : (SpecList.len bs1 != size.bytes) = false := by simp [SpecList.len, Size.bytes, h1]
  have hb0 : (SpecList.len bs0 != size.bytes) = false := by simp [SpecList.len, Size.bytes, h0]
  simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte]
  rw [list_mapM_subslice_congr bs1 bs0 chunks (fun c bs => bs.subsliceWithLengthM c.1.bytes c.2.bytes) hsub_eq]

private theorem ptr_wide_meta_size (T : Type) [Target T] (ptr_type : PtrType)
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
    obtain ⟨mal, _, h3⟩ := panic_bind_eq_ret _ _ _ h2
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

private theorem opt_bind_some {E : EffectSig} {α β : Type}
    (t : OptionM E α) (a : α) (f : α → OptionM E β)
    (ht : OptionT.run t = ITree.ret (some a)) :
    OptionT.run (t >>= f) = OptionT.run (f a) := by
  simp only [OptionT.run_bind, ht, Option.elimM]; rfl

private theorem opt_lift_ret {E : EffectSig} {α : Type} (t : ITree E α) (a : α)
    (ht : t = ITree.ret a) :
    OptionT.run (liftM t : OptionM E α) = ITree.ret (some a) := by
  simp [OptionT.run, liftM, monadLift, MonadLift.monadLift, OptionT.lift, OptionT.mk,
    Bind.bind, ITree.bind, ht, pure, ITree.pure]

private theorem decode_wide_ptr_congr (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (ptr_type : PtrType) (flds : List (Offset × Ty)) (head : TupleHeadLayout)
    (bs1 bs0 : SpecList (AbstractByte Prov))
    (hwp : ptr_type.asWidePair T = ITree.ret (some (.Tuple flds head none)))
    (hpos : 0 < (Target.ptrSize T).raw)
    (h0_eq : bs0.length = head.headSizeAndAlign.1.raw)
    (h1 : bs1.length = bs0.length)
    (h0_le : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ bs0.length)
    (hag : AgreesOn bs1 bs0 ((Ty.Ptr ptr_type).usedBytes T))
    (hm : ptr_type.metaKind ≠ .None) :
    OptionT.run ((Ty.Ptr ptr_type).decode T bs1) =
      OptionT.run ((Ty.Ptr ptr_type).decode T bs0) := by
  have hm_b : (ptr_type.metaKind == .None) = false := by
    cases h : ptr_type.metaKind with
    | None => exact absurd h hm
    | ElementCount => rfl
    | VTablePointer _ => rfl
  have hub1 : (Size.ZERO, Target.ptrSize T) ∈ (Ty.Ptr ptr_type).usedBytes T := by
    unfold Ty.usedBytes; simp [hpos, hm_b]
  have hub2 : (Target.ptrSize T, Target.ptrSize T) ∈ (Ty.Ptr ptr_type).usedBytes T := by
    unfold Ty.usedBytes; simp [hpos, hm_b]
  have hs0 := hag (Size.ZERO, Target.ptrSize T) hub1 hpos (by simp [Size.ZERO]; omega)
  have hs1 := hag (Target.ptrSize T, Target.ptrSize T) hub2 hpos h0_le
  have henc0 : bs0.subsliceWithLengthM Size.ZERO.bytes (Target.ptrSize T).bytes =
      .ret ((bs0.drop Size.ZERO.bytes.toNat).take (Target.ptrSize T).bytes.toNat) :=
    subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Target.ptrSize T).bytes
      (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _)
      (by simp [Size.ZERO, Size.bytes]; omega)
  have henc1 : bs0.subsliceWithLengthM (Target.ptrSize T).bytes (Target.ptrSize T).bytes =
      .ret ((bs0.drop (Target.ptrSize T).bytes.toNat).take (Target.ptrSize T).bytes.toNat) :=
    subsliceWithLengthM_eq_ret bs0 (Target.ptrSize T).bytes (Target.ptrSize T).bytes
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simp [Size.bytes]; omega)
  have hs0' := hs0.trans henc0
  have hs1' := hs1.trans henc1
  dsimp only at hs0' hs1'
  obtain ⟨mlay, mal, hmlay, rfl⟩ := ptr_wide_meta_size T ptr_type flds head hwp
  have hthin_lay : (Ty.Ptr (.Raw .None)).layout T = .ret (.Sized (Target.ptrSize T) (Target.ptrAlign T)) := rfl
  have hb1 : (bs1.len != head.headSizeAndAlign.1.bytes) = false := by
    simp [SpecList.len, Size.bytes, h1, h0_eq]
  have hb0 : (bs0.len != head.headSizeAndAlign.1.bytes) = false := by
    simp [SpecList.len, Size.bytes, h0_eq]
  unfold Ty.decode
  rw [opt_bind_some _ (some (.Tuple flds head none)) _ (opt_lift_ret _ _ hwp),
      opt_bind_some _ (some (.Tuple flds head none)) _ (opt_lift_ret _ _ hwp)]
  dsimp only
  change OptionT.run ((do
    if bs1.len != head.headSizeAndAlign.1.bytes then liftM (specPanic "decode of Type::Tuple with invalid length")
    let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
    let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
    let thin_sub ← liftM (bs1.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
    let thin_ptr ← decodePtr T thin_sub
    let kind := ptr_type.metaKind
    let meta_ty := kind.ty T
    let meta_lay ← liftM (meta_ty.layout T)
    let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
    let meta_sub ← liftM (bs1.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
    let metaVal : Value Prov ← match kind with
      | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
      | .ElementCount => do let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub; pure (.Int i)
      | .VTablePointer _ => do let vp ← decodePtr T meta_sub; pure (.Ptr (vp.widen none))
    let metaRes ← liftM (kind.decodeValue metaVal)
    liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
    return thin_ptr.widen metaRes) >>= fun ptr => pure (Value.Ptr ptr)) =
    OptionT.run ((do
    if bs0.len != head.headSizeAndAlign.1.bytes then liftM (specPanic "decode of Type::Tuple with invalid length")
    let thin_lay ← liftM ((Ty.Ptr (.Raw .None)).layout T)
    let thin_size ← liftM (thin_lay.expectSize "WF ensures all sized tuple fields are sized")
    let thin_sub ← liftM (bs0.subsliceWithLengthM Size.ZERO.bytes thin_size.bytes)
    let thin_ptr ← decodePtr T thin_sub
    let kind := ptr_type.metaKind
    let meta_ty := kind.ty T
    let meta_lay ← liftM (meta_ty.layout T)
    let meta_size ← liftM (meta_lay.expectSize "WF ensures all sized tuple fields are sized")
    let meta_sub ← liftM (bs0.subsliceWithLengthM (Target.ptrSize T).bytes meta_size.bytes)
    let metaVal : Value Prov ← match kind with
      | .None => liftM (specPanic "as_wide_pair returned some for PointerMetaKind.None")
      | .ElementCount => do let i ← decodeIntBytes T (IntType.usizeTy T) meta_sub; pure (.Int i)
      | .VTablePointer _ => do let vp ← decodePtr T meta_sub; pure (.Ptr (vp.widen none))
    let metaRes ← liftM (kind.decodeValue metaVal)
    liftM (assertM metaRes.isSome "as_wide_pair always returns a suitable metadata type")
    return thin_ptr.widen metaRes) >>= fun ptr => pure (Value.Ptr ptr))
  simp only [hb1, hb0, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  rw [opt_bind_some _ (LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)) _ (opt_lift_ret _ _ hthin_lay),
      opt_bind_some _ (LayoutStrategy.Sized (Target.ptrSize T) (Target.ptrAlign T)) _ (opt_lift_ret _ _ hthin_lay)]
  rw [opt_bind_some _ (Target.ptrSize T) _ (opt_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure])),
      opt_bind_some _ (Target.ptrSize T) _ (opt_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
  rw [opt_bind_some _ _ _ (opt_lift_ret _ _ hs0'),
      opt_bind_some _ _ _ (opt_lift_ret _ _ henc0)]
  simp only [OptionT.run_bind, Option.elimM]
  congr 1; funext thin_ptr
  cases thin_ptr with
  | none => rfl
  | some x =>
    simp only [Option.elim, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift,
      OptionT.lift, OptionT.mk, OptionT.run, hmlay, LayoutStrategy.expectSize,
      Bind.bind, Pure.pure, ITree.bind, ITree.pure, hs1', henc1]

private theorem encodeTupleFields_preserves_disjoint (T : Type) [Target T] (prog : Program) {Prov : Type} :
    ∀ (fields : List (Offset × Ty)) (vals : List (Value Prov))
      (bytes res : SpecList (AbstractByte Prov)) (s len : Nat),
      s + len ≤ bytes.length →
      (∀ f ∈ fields, f.2.Wf T prog ∧ ∃ sz al, f.2.layout? T = some (.Sized sz al)) →
      (∀ f ∈ fields, ∀ sz al, f.2.layout? T = some (.Sized sz al) →
        s + len ≤ f.1.raw ∨ f.1.raw + sz.raw ≤ s) →
      Ty.encodeTupleFields T fields vals bytes = ITree.ret res →
      SpecList.subsliceWithLengthM res (Int.ofNat s) (Int.ofNat len) =
        SpecList.subsliceWithLengthM bytes (Int.ofNat s) (Int.ofNat len)
  | [], [], bytes, res, _, _, _, _, _, hrun => by
    unfold Ty.encodeTupleFields at hrun
    simp only [pure, ITree.pure, ITree.ret.injEq] at hrun; subst hrun; rfl
  | [], _ :: _, _, _, _, _, _, _, _, hrun => by simp [Ty.encodeTupleFields, specPanic] at hrun
  | _ :: _, [], _, _, _, _, _, _, _, hrun => by simp [Ty.encodeTupleFields, specPanic] at hrun
  | (off, fty) :: fs, v :: vs, bytes, res, s, len, hbd, hfwf, hdisj, hrun => by
    unfold Ty.encodeTupleFields at hrun
    obtain ⟨enc, henc, h1⟩ := panic_bind_eq_ret _ _ _ hrun
    obtain ⟨bytes1, hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
    have hlen1 := (writeSubsliceAtIndexM_spec bytes enc bytes1 off.bytes hw).2.2.2
    obtain ⟨hfwf0, fsz, fal, hlay0⟩ := hfwf (off, fty) (by simp)
    have helen := Ty.encode_length prog fty v enc fsz fal hfwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc)
    have hd0 := hdisj (off, fty) (by simp) fsz fal hlay0
    have hd' : s + len ≤ off.bytes.toNat ∨ off.bytes.toNat + enc.length ≤ s := by
      rw [helen]; simpa [Size.bytes] using hd0
    have hsub0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes enc bytes1
      off.bytes (Int.ofNat s) (Int.ofNat len) hw (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (by simpa [Int.ofNat_eq_natCast] using hbd) hd'
    have ih := encodeTupleFields_preserves_disjoint T prog fs vs bytes1 res s len
      (by rw [hlen1]; exact hbd) (fun q hq => hfwf q (List.mem_cons_of_mem _ hq))
      (fun q hq => hdisj q (List.mem_cons_of_mem _ hq)) h2
    exact ih.trans hsub0

private theorem tupleFields_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] (bound : Size) :
    ∀ (fields : List (Offset × Ty)) (vals : List (Value Prov)) (bytes bs0 : SpecList (AbstractByte Prov)),
      bytes.length = bound.raw →
      (∀ f ∈ fields, f.2.Wf T prog ∧ ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧ f.1.raw + fsz.raw ≤ bound.raw) →
      fields.Pairwise (fun a b => ∃ sza ala szb alb, a.2.layout? T = some (.Sized sza ala) ∧
        b.2.layout? T = some (.Sized szb alb) ∧ (a.1.raw + sza.raw ≤ b.1.raw ∨ b.1.raw + szb.raw ≤ a.1.raw)) →
      TupleFieldsValid T prog vals fields →
      Ty.encodeTupleFields T fields vals bytes = ITree.ret bs0 →
      (∀ f ∈ fields, ∀ (v : Value Prov) (fsz : Size) (fal : Align) (enc : SpecList (AbstractByte Prov)),
        f.2.Wf T prog → f.2.layout? T = some (.Sized fsz fal) →
        ValueValid T prog v f.2 → runPanic (f.2.encode T v) = .ok enc →
        BytesSatisfyEnv T enc (f.2.validScalars T) ∧
        (∀ bs1, bs1.length = fsz.raw → AgreesOn bs1 enc (f.2.usedBytes T) →
          OptionT.run (f.2.decode T bs1) = ITree.ret (some v))) →
      bs0.length = bound.raw ∧
      BytesSatisfyEnv T bs0 (tupleFieldsValidScalars T fields) ∧
      (∀ bs1, bs1.length = bound.raw → AgreesOn bs1 bs0 (tupleFieldsUsedBytes T fields) →
        OptionT.run (Ty.decodeTupleFields T bs1 fields) = ITree.ret (some vals))
  | [], [], bytes, bs0, hlen, _, _, _, henc, _ => by
    unfold Ty.encodeTupleFields at henc
    simp only [pure, ITree.pure, ITree.ret.injEq] at henc; subst henc
    refine ⟨hlen, fun p hp => by simp [tupleFieldsValidScalars] at hp, fun _ _ _ => ?_⟩
    simp [Ty.decodeTupleFields, pure]; rfl
  | [], _ :: _, _, _, _, _, _, hv, _, _ => by unfold TupleFieldsValid at hv; exact False.elim hv
  | _ :: _, [], _, _, _, _, _, hv, _, _ => by unfold TupleFieldsValid at hv; exact False.elim hv
  | (off, fty) :: fs, v :: vs, bytes, bs0, hlen, hfwf, hpw, hv, henc, hih => by
    unfold TupleFieldsValid at hv; obtain ⟨hvf, hvs⟩ := hv
    unfold Ty.encodeTupleFields at henc
    obtain ⟨enc, henc0, h1⟩ := panic_bind_eq_ret _ _ _ henc
    obtain ⟨bytes1, hw, h2⟩ := panic_bind_eq_ret _ _ _ h1
    have hlen1 := (writeSubsliceAtIndexM_spec bytes enc bytes1 off.bytes hw).2.2.2
    obtain ⟨hfwf0, fsz, fal, hlay0, hfit0⟩ := hfwf (off, fty) (by simp)
    have helen := Ty.encode_length prog fty v enc fsz fal hfwf0 hlay0 ((runPanic_eq_ok_iff _ _).mpr henc0)
    have hpw_head := (List.pairwise_cons.mp hpw).1
    have hdisj : ∀ q ∈ fs, ∀ sz al, q.2.layout? T = some (.Sized sz al) →
        off.raw + fsz.raw ≤ q.1.raw ∨ q.1.raw + sz.raw ≤ off.raw := by
      intro q hq sz al hqlay
      obtain ⟨sza, ala, szb, alb, ha, hb, hor⟩ := hpw_head q hq
      rw [hlay0] at ha; cases ha; rw [hqlay] at hb; cases hb; exact hor
    have hpres := encodeTupleFields_preserves_disjoint T prog fs vs bytes1 bs0 off.raw fsz.raw
      (by rw [hlen1, hlen]; exact hfit0) (fun q hq => ⟨(hfwf q (List.mem_cons_of_mem _ hq)).1,
        let ⟨s, a, l, _⟩ := (hfwf q (List.mem_cons_of_mem _ hq)).2; ⟨s, a, l⟩⟩) hdisj h2
    have hsame := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes enc bytes1 off.bytes hw
    have hsub0 : SpecList.subsliceWithLengthM bs0 off.bytes fsz.bytes = ITree.ret enc := by
      change SpecList.subsliceWithLengthM bs0 (Int.ofNat off.raw) (Int.ofNat fsz.raw) = _
      rw [hpres]; simpa [helen, Size.bytes] using hsame
    obtain ⟨henv_f, hdec_f⟩ := hih (off, fty) (by simp) v fsz fal enc hfwf0 hlay0 hvf
      ((runPanic_eq_ok_iff _ _).mpr henc0)
    obtain ⟨ih_len, ih_env, ih_dec⟩ := tupleFields_roundtrip_and_scalars T prog bound fs vs bytes1 bs0
      (hlen1.trans hlen) (fun q hq => hfwf q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.mp hpw).2 hvs h2 (fun q hq => hih q (List.mem_cons_of_mem _ hq))
    refine ⟨ih_len, fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
    · unfold tupleFieldsValidScalars at hp; simp only [List.mem_append] at hp
      rcases hp with hcur | htail
      · exact validScalars_shift_subslice T bs0 enc off fsz (fty.validScalars T)
          (by rw [ih_len]; exact hfit0) hsub0 helen henv_f (validScalars_bounded T prog fty fsz fal hfwf0 hlay0) p hcur
      · exact ih_env p htail
    · unfold tupleFieldsUsedBytes at hag
      have hag_f := agreesOn_mono bs1 bs0 _ _ (fun x hx => List.mem_append.mpr (Or.inl hx)) hag
      have hag_fs := agreesOn_mono bs1 bs0 _ _ (fun x hx => List.mem_append.mpr (Or.inr hx)) hag
      have hsub1 := subsliceWithLengthM_eq_ret bs1 off.bytes fsz.bytes
        (Int.natCast_nonneg _) (Int.natCast_nonneg _) (by simp [Size.bytes, hbs1, hfit0])
      let sub1 := (bs1.drop off.bytes.toNat).take fsz.bytes.toNat
      have hsub1_len : sub1.length = fsz.raw := by
        dsimp only [sub1]
        rw [List.length_take_of_le (by rw [List.length_drop, hbs1]; simp [Size.bytes]; dsimp only at hfit0; omega)]
        simp [Size.bytes]
      have hdv := hdec_f sub1 hsub1_len (agreesOn_shift_subslice bs1 bs0 sub1 enc off fsz
        (fty.usedBytes T) (by simp [hbs1]; exact hfit0) (by rw [ih_len]; exact hfit0) hsub1 hsub0 helen hag_f)
      unfold Ty.decodeTupleFields
      rw [opt_bind_some _ (LayoutStrategy.Sized fsz fal) _ (opt_lift_ret _ _ (Ty.layout_eq_ret_of_layout? T fty (.Sized fsz fal) hlay0))]
      rw [opt_bind_some _ fsz _ (opt_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      rw [opt_bind_some _ sub1 _ (opt_lift_ret _ _ hsub1), opt_bind_some _ v _ hdv, opt_bind_some _ vs _ (ih_dec bs1 hbs1 hag_fs)]
      rfl

private theorem arrayElems_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] (elem : Ty) (esz : Size) (al : Align)
    (hewf : elem.Wf T prog) (hlay : elem.layout? T = some (.Sized esz al)) :
    ∀ (vals : List (Value Prov)) (pref restBytes : SpecList (AbstractByte Prov)) (idx : Nat),
      pref.length = idx * esz.raw →
      ArrayElemsValid T prog elem vals →
      Ty.encodeArrayElems T elem esz vals = ITree.ret restBytes →
      (∀ v ∈ vals, ∀ enc : SpecList (AbstractByte Prov),
        runPanic (elem.encode T v) = .ok enc →
        BytesSatisfyEnv T enc (elem.validScalars T) ∧
        (∀ bs1, bs1.length = esz.raw → AgreesOn bs1 enc (elem.usedBytes T) →
          OptionT.run (elem.decode T bs1) = ITree.ret (some v))) →
      restBytes.length = vals.length * esz.raw ∧
      (∀ i < vals.length,
        BytesSatisfyEnv T (pref ++ restBytes) (shiftScalars ⟨(idx + i) * esz.raw⟩ (elem.validScalars T))) ∧
      (∀ bs1, bs1.length = (pref ++ restBytes).length →
        (∀ i < vals.length,
          AgreesOn bs1 (pref ++ restBytes) (shiftUsedBytes ⟨(idx + i) * esz.raw⟩ (elem.usedBytes T))) →
        OptionT.run (Ty.decodeArrayElems T bs1 elem esz idx vals.length) = ITree.ret (some vals))
  | [], pref, restBytes, idx, _, _, henc, _ => by
    unfold Ty.encodeArrayElems at henc
    simp only [pure, ITree.pure, ITree.ret.injEq] at henc; subst henc
    exact ⟨by simp, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ _ _ => by simp only [List.length_nil, Ty.decodeArrayElems]; rfl⟩
  | v :: vs, pref, restBytes, idx, hpref, hv, henc, hih => by
    unfold ArrayElemsValid at hv
    unfold Ty.encodeArrayElems at henc
    obtain ⟨vbytes, hev, h1⟩ := panic_bind_eq_ret _ _ _ henc
    obtain ⟨_, ha, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨tailBytes, htail, h3⟩ := panic_bind_eq_ret _ _ _ h2
    simp only [pure, ITree.pure, ITree.ret.injEq] at h3; subst h3
    have hvlen : vbytes.length = esz.raw := by
      have hb := beq_iff_eq.mp (assertM_eq_ret _ _ _ ha)
      simp only [SpecList.len, Size.bytes] at hb; exact Int.ofNat.inj hb
    have hsub0 : SpecList.subsliceWithLengthM (pref ++ (vbytes ++ tailBytes))
        (Size.bytes ⟨idx * esz.raw⟩) esz.bytes = ITree.ret vbytes := by
      have h1' : Size.bytes ⟨idx * esz.raw⟩ = Int.ofNat pref.length := by
        rw [hpref]; rfl
      have h2' : esz.bytes = Int.ofNat vbytes.length := by rw [hvlen]; rfl
      rw [h1', h2', ← List.append_assoc]
      exact subsliceWithLengthM_append_middle pref vbytes tailBytes
    have hfit0 : idx * esz.raw + esz.raw ≤ (pref ++ (vbytes ++ tailBytes)).length := by
      simp [List.length_append, hpref, hvlen]
    obtain ⟨henv_v, hdec_v⟩ := hih v (by simp) vbytes ((runPanic_eq_ok_iff _ _).mpr hev)
    obtain ⟨ih_len, ih_env, ih_dec⟩ := arrayElems_roundtrip_and_scalars T prog elem esz al hewf hlay vs
      (pref ++ vbytes) tailBytes (idx + 1)
      (by simp [List.length_append, hpref, hvlen, Nat.succ_mul]) hv.2 htail
      (fun w hw => hih w (List.mem_cons_of_mem _ hw))
    have hlen_tot : (vbytes ++ tailBytes).length = (v :: vs).length * esz.raw := by
      simp [List.length_append, hvlen, ih_len, Nat.succ_mul, Nat.add_comm]
    refine ⟨hlen_tot, fun i hi => ?_, fun bs1 hbs1 hag => ?_⟩
    · cases i with
      | zero =>
        simpa using validScalars_shift_subslice T (pref ++ (vbytes ++ tailBytes)) vbytes
          ⟨idx * esz.raw⟩ esz (elem.validScalars T) hfit0 hsub0 hvlen henv_v
          (validScalars_bounded T prog elem esz al hewf hlay)
      | succ j =>
        have ihj := ih_env j (Nat.lt_of_succ_lt_succ hi)
        rw [List.append_assoc, Nat.add_assoc, Nat.add_comm 1 j] at ihj
        exact ihj
    · have hag0 := hag 0 (Nat.zero_lt_succ _)
      have hsub1 : SpecList.subsliceWithLengthM bs1 (Int.ofNat idx * esz.bytes) esz.bytes =
          ITree.ret ((bs1.drop (idx * esz.raw)).take esz.raw) := by
        have h1' : Int.ofNat idx * esz.bytes = Int.ofNat (idx * esz.raw) := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1']
        exact subsliceWithLengthM_eq_ret bs1 (Int.ofNat (idx * esz.raw)) esz.bytes
          (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          (by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Size.bytes]; rw [hbs1]; exact hfit0)
      let sub1 := (bs1.drop (idx * esz.raw)).take esz.raw
      have hsub1_len : sub1.length = esz.raw := by
        dsimp only [sub1]
        rw [List.length_take_of_le (by rw [List.length_drop, hbs1]; omega)]
      have hsub1' : SpecList.subsliceWithLengthM bs1 (Size.bytes ⟨idx * esz.raw⟩) esz.bytes = ITree.ret sub1 := by
        have h1' : Size.bytes ⟨idx * esz.raw⟩ = Int.ofNat idx * esz.bytes := by
          simp [Size.bytes, Int.ofNat_eq_natCast, Int.natCast_mul]
        rw [h1']; exact hsub1
      have hdv := hdec_v sub1 hsub1_len (agreesOn_shift_subslice bs1 (pref ++ (vbytes ++ tailBytes)) sub1 vbytes
        ⟨idx * esz.raw⟩ esz (elem.usedBytes T) (by rw [hbs1]; exact hfit0) hfit0 hsub1' hsub0 hvlen
        (by simpa using hag0))
      have hvs_dec := ih_dec bs1 (by simpa [List.append_assoc] using hbs1) (fun j hj => by
        have h := hag (j + 1) (Nat.succ_lt_succ hj)
        simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm j 1] using h)
      unfold Ty.decodeArrayElems; simp only [List.length_cons]
      rw [opt_bind_some _ sub1 _ (opt_lift_ret _ _ hsub1), opt_bind_some _ v _ hdv, opt_bind_some _ vs _ hvs_dec]
      rfl

private theorem unsigned_nonneg_of_inBounds (x : Int) (sz : Size)
    (h : SpecInt.inBounds x .Unsigned sz = true) : 0 ≤ x ∧ x < intMod sz := by
  have hb := (canRepresent_iff_bounds ⟨.Unsigned, sz⟩ x).mp h
  simpa [intTypeBounds] using hb.2

private theorem ptr_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ptr_type : PtrType) (ptr : Pointer Prov) (sz : Size) (al : Align)
    (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Ptr ptr_type).Wf T prog)
    (hlay : (Ty.Ptr ptr_type).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog (.Ptr ptr) (.Ptr ptr_type))
    (henc : runPanic ((Ty.Ptr ptr_type).encode T (.Ptr ptr)) = .ok bs0) :
    BytesSatisfyEnv T bs0 ((Ty.Ptr ptr_type).validScalars T) ∧
    (ptr.thin_pointer.addr ≠ 0 →
      BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))]) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.Ptr ptr_type).usedBytes T) →
      OptionT.run ((Ty.Ptr ptr_type).decode T bs1) = ITree.ret (some (.Ptr ptr))) := by
  unfold ValueValid at hv
  have hpos : 0 < (Target.ptrSize T).raw := ptr_pos_of_inBounds hv.1
  have hbs0_len := Ty.encode_length prog (.Ptr ptr_type) (.Ptr ptr) bs0 sz al hwf hlay henc
  have hdec0 := ptr_roundtrip_core T ptr_type ptr bs0 henc
  rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc
  obtain ⟨wpOpt, hwp, h1⟩ := panic_bind_eq_ret _ _ _ henc
  rcases PtrType.asWidePair_spec T ptr_type wpOpt hwp with ⟨rfl, hmk⟩ | ⟨flds, head, rfl, hmk, hend, hal⟩
  · have hsz_eq : sz = Target.ptrSize T := by
      unfold Ty.layout? at hlay; simp [hmk] at hlay; cases hlay; rfl
    subst hsz_eq
    have hthin_key : BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T)
        (if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod (Target.ptrSize T))]
          else [(0, intMod (Target.ptrSize T))]) := by
      obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
      obtain ⟨bs_u8, hbs_u8, henc0, _⟩ := encodePtr_eq_ret T ptr.thin_pointer hv.1
      rw [henc0] at h2
      have hbs0_eq : bs0 = SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b
          (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩) :=
        (ITree.ret.inj h2).symm
      have hmap : bs0.mapM AbstractByte.data = some bs_u8 := by
        rw [hbs0_eq]; exact mapM_data_mapIdx bs_u8 _
      have hdec_u := decodeIntBytes_unsigned_of_data T (Target.ptrSize T) ptr.thin_pointer.addr bs0 bs_u8 hmap hbs_u8
      have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret bs0 := by
        rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Target.ptrSize T).bytes
          (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hbs0_len])]
        simp [Size.ZERO, Size.bytes, ← hbs0_len, List.take_length]
      obtain ⟨hu0, hult⟩ := unsigned_nonneg_of_inBounds ptr.thin_pointer.addr (Target.ptrSize T) hv.1
      refine ⟨hpos, by simp [Size.ZERO, hbs0_len], bs0, ptr.thin_pointer.addr, hsub, hdec_u, ?_⟩
      split
      · rename_i hs
        have hne : ptr.thin_pointer.addr ≠ 0 := by
          cases hsp : ptr_type.safePointee with
          | some pi => rw [hsp] at hv; exact hv.2.2.1
          | none =>
            rw [hsp] at hs hv
            cases ptr_type with
            | FnPtr => exact hv.2.2
            | Ref _ _ | Box _ | Raw _ | VTablePtr _ => cases hs
        have hge1 : 1 ≤ ptr.thin_pointer.addr := by
          cases h0 : ptr.thin_pointer.addr with
          | ofNat k => cases k with
            | zero => exact absurd h0 hne
            | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
          | negSucc k => rw [h0] at hu0; cases hu0
        exact ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩
      · exact ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩
    have hthin_nz : ptr.thin_pointer.addr ≠ 0 →
        BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))] := by
      intro hne
      rcases hthin_key with ⟨hp1, hp2, sub, u, hsub, hdec_u, hm⟩
      by_cases hcond : ptr_type.safePointee.isSome || ptr_type == .FnPtr
      · simp only [hcond, ↓reduceIte] at hm; exact ⟨hp1, hp2, sub, u, hsub, hdec_u, hm⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨_, hiv_m, hu0, hult⟩ := hm
        simp only [List.mem_singleton] at hiv_m; subst hiv_m
        have hlu : u = ptr.thin_pointer.addr := by
          obtain ⟨bs_u8, hbs_u8, henc0, _⟩ := encodePtr_eq_ret T ptr.thin_pointer hv.1
          obtain ⟨_, _, h2⟩ := panic_bind_eq_ret _ _ _ h1
          rw [henc0] at h2
          have hsub0 : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret bs0 := by
            rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Target.ptrSize T).bytes
              (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hbs0_len])]
            simp [Size.ZERO, Size.bytes, ← hbs0_len, List.take_length]
          have heq := hsub0.symm.trans hsub; cases heq
          have hmap0 : bs0.mapM AbstractByte.data = some bs_u8 := by
            rw [← (ITree.ret.inj h2)]; exact mapM_data_mapIdx bs_u8 _
          have hdu := decodeIntBytes_unsigned_of_data T (Target.ptrSize T) ptr.thin_pointer.addr bs0 bs_u8 hmap0 hbs_u8
          rw [hdec_u] at hdu; exact Option.some.inj (ITree.ret.inj hdu)
        rw [hlu] at hu0 hult
        have hge1 : 1 ≤ ptr.thin_pointer.addr := by
          cases hz : ptr.thin_pointer.addr with
          | ofNat k => cases k with
            | zero => exact absurd hz hne
            | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
          | negSucc _ => rw [hz] at hu0; cases hu0
        exact ⟨hp1, hp2, sub, ptr.thin_pointer.addr, hsub, hlu ▸ hdec_u,
          ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩⟩
    have hnone_beq : (PointerMetaKind.None == PointerMetaKind.None) = true := rfl
    refine ⟨fun p hp => ?_, hthin_nz, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp
      simp only [hpos, hmk, hnone_beq, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact hthin_key
    · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, Target.ptrSize T)] :=
        agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; simp [hpos, hmk, hnone_beq] at hx ⊢; exact hx) hag
      rw [bs_eq_of_agreesOn_full bs1 bs0 (Target.ptrSize T) hpos hbs1 hbs0_len hag']; exact hdec0
  · have hmb : (ptr_type.metaKind == .None) = false := by
      cases h : ptr_type.metaKind <;> first | exact absurd h hmk | rfl
    have hsz_eq : sz = (Target.ptrSize T).mulNat 2 := by
      unfold Ty.layout? at hlay; simp only [hmb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlay
      cases hlay; rfl
    have hdvd := Ty.wf_ptr_aligned T prog ptr_type hwf hmk
    have htot_eq : head.headSizeAndAlign.1 = (Target.ptrSize T).mulNat 2 := by
      unfold TupleHeadLayout.headSizeAndAlign; rw [hend, hal]; exact Size.alignTo_eq_self_of_dvd _ _ hdvd
    have h0_eq : bs0.length = head.headSizeAndAlign.1.raw := by rw [hbs0_len, hsz_eq, htot_eq]
    have h0_le : (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ bs0.length := by
      rw [h0_eq, htot_eq]; simp [Size.mulNat]; omega
    dsimp only at h1
    obtain ⟨mval, hmval, h2⟩ := panic_bind_eq_ret _ _ _ h1
    obtain ⟨enc0, henc0, h3⟩ := panic_bind_eq_ret _ _ _ h2
    obtain ⟨bytes1, hw1, h4⟩ := panic_bind_eq_ret _ _ _ h3
    obtain ⟨bs_u8, hbs_u8, henc0_eq, hlen0_u8⟩ := encodePtr_eq_ret T ptr.thin_pointer hv.1
    have henc0_val : enc0 = SpecList.mapWithIdx bs_u8 fun i b => AbstractByte.Init b
        (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩) :=
      ITree.ret.inj (henc0.symm.trans henc0_eq)
    have hlen_enc0 : enc0.length = (Target.ptrSize T).raw := by
      rw [henc0_val]; simp [SpecList.mapWithIdx, hlen0_u8, Size.bytesNat]
    have hlen_b1 := (writeSubsliceAtIndexM_spec _ enc0 bytes1 Size.ZERO.bytes hw1).2.2.2
    simp only [List.length_replicate, Size.bytesNat] at hlen_b1
    have hthin_key : BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T)
        (if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod (Target.ptrSize T))]
          else [(0, intMod (Target.ptrSize T))]) := by
      have hdisj : (0 : Nat) + (Target.ptrSize T).raw ≤ (Target.ptrSize T).raw ∨
          (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ 0 := Or.inl (by omega)
      have hsame0 := subsliceWithLengthM_writeSubsliceAtIndexM_same _ enc0 bytes1 Size.ZERO.bytes hw1
      have hmap0 : enc0.mapM AbstractByte.data = some bs_u8 := by
        rw [henc0_val]; exact mapM_data_mapIdx bs_u8 _
      have hdec_u := decodeIntBytes_unsigned_of_data T (Target.ptrSize T) ptr.thin_pointer.addr enc0 bs_u8 hmap0 hbs_u8
      obtain ⟨hu0, hult⟩ := unsigned_nonneg_of_inBounds ptr.thin_pointer.addr (Target.ptrSize T) hv.1
      have hmem0 : memIvs ptr.thin_pointer.addr
          (if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, intMod (Target.ptrSize T))]
            else [(0, intMod (Target.ptrSize T))]) := by
        split
        · rename_i hs
          have hne : ptr.thin_pointer.addr ≠ 0 := by
            cases hsp : ptr_type.safePointee with
            | some pi => rw [hsp] at hv; exact hv.2.2.1
            | none =>
              rw [hsp] at hs hv
              cases ptr_type with
              | FnPtr => exact hv.2.2
              | Ref _ _ | Box _ | Raw _ | VTablePtr _ => cases hs
          have hge1 : 1 ≤ ptr.thin_pointer.addr := by
            cases h0 : ptr.thin_pointer.addr with
            | ofNat k => cases k with
              | zero => exact absurd h0 hne
              | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
            | negSucc k => rw [h0] at hu0; cases hu0
          exact ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩
        · exact ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩
      cases hmk_c : ptr_type.metaKind <;> rw [hmk_c] at hmval h4
      · exact absurd hmk_c hmk
      · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
        rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
        subst hmval; dsimp only at h4
        obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4
        have hlen1 := encodeIntBytes_length T (IntType.usizeTy T) _ enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
        have hpres0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes1 enc1 bs0
          (Target.ptrSize T).bytes Size.ZERO.bytes (Target.ptrSize T).bytes hw2
          (Int.natCast_nonneg 0) (Int.natCast_nonneg _)
          (by rw [hlen_b1]; simp [Size.ZERO, Size.bytes]; omega)
          (by simp only [Size.ZERO, Size.bytes, hlen1, Size.bytesNat, IntType.usizeTy]; exact hdisj)
        have hsub0 : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret enc0 := by
          rw [hpres0]; simpa [hlen_enc0, Size.bytes] using hsame0
        exact ⟨hpos, by simp [Size.ZERO]; omega, enc0, ptr.thin_pointer.addr, hsub0, hdec_u, hmem0⟩
      · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
        rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
        subst hmval; dsimp only at h4
        obtain ⟨_, _, h4'⟩ := panic_bind_eq_ret _ _ _ h4
        obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4'
        have hlen1 := encodePtr_length T _ enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
        have hpres0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes1 enc1 bs0
          (Target.ptrSize T).bytes Size.ZERO.bytes (Target.ptrSize T).bytes hw2
          (Int.natCast_nonneg 0) (Int.natCast_nonneg _)
          (by rw [hlen_b1]; simp [Size.ZERO, Size.bytes]; omega)
          (by simp only [Size.ZERO, Size.bytes, hlen1, Size.bytesNat]; exact hdisj)
        have hsub0 : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret enc0 := by
          rw [hpres0]; simpa [hlen_enc0, Size.bytes] using hsame0
        exact ⟨hpos, by simp [Size.ZERO]; omega, enc0, ptr.thin_pointer.addr, hsub0, hdec_u, hmem0⟩
    have hmeta_key : BytesSatisfyKey T bs0 (Target.ptrSize T, Target.ptrSize T) [(0, intMod (Target.ptrSize T))] := by
      cases hmk_c : ptr_type.metaKind <;> rw [hmk_c] at hmval h4
      · exact absurd hmk_c hmk
      · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
        rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
        rename_i cnt; subst hmval; dsimp only at h4
        obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4
        have hlen1 := encodeIntBytes_length T (IntType.usizeTy T) cnt enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
        have hsame1 := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes1 enc1 bs0 (Target.ptrSize T).bytes hw2
        have hsub1 : SpecList.subsliceWithLengthM bs0 (Target.ptrSize T).bytes (Target.ptrSize T).bytes = ITree.ret enc1 := by
          simpa [hlen1, Size.bytes, Size.bytesNat, IntType.usizeTy] using hsame1
        have hdec1 := decodeIntBytes_encodeIntBytes_ret T (IntType.usizeTy T) cnt enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
        have hcnt_rep : (IntType.usizeTy T).canRepresent cnt = true := by rw [hmk_c, hm_c] at hv; exact hv.2.1
        obtain ⟨hu0, hult⟩ := unsigned_nonneg_of_inBounds cnt (Target.ptrSize T) hcnt_rep
        exact ⟨hpos, h0_le, enc1, cnt, hsub1, hdec1, ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩⟩
      · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
        rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
        rename_i vp; subst hmval; dsimp only at h4
        obtain ⟨_, _, h4'⟩ := panic_bind_eq_ret _ _ _ h4
        obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4'
        have hlen1 := encodePtr_length T vp enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
        have hsame1 := subsliceWithLengthM_writeSubsliceAtIndexM_same bytes1 enc1 bs0 (Target.ptrSize T).bytes hw2
        have hsub1 : SpecList.subsliceWithLengthM bs0 (Target.ptrSize T).bytes (Target.ptrSize T).bytes = ITree.ret enc1 := by
          simpa [hlen1, Size.bytes, Size.bytesNat] using hsame1
        have hvp_rep : SpecInt.inBounds vp.addr .Unsigned (Target.ptrSize T) = true := by rw [hmk_c, hm_c] at hv; exact hv.2.1
        obtain ⟨bs1_u8, hbs1_u8, henc1_eq, _⟩ := encodePtr_eq_ret T vp hvp_rep
        have henc1_val : enc1 = SpecList.mapWithIdx bs1_u8 fun i b => AbstractByte.Init b
            (vp.provenance.map fun provenance => ⟨provenance, i⟩) :=
          ITree.ret.inj (henc1.symm.trans henc1_eq)
        have hmap1 : enc1.mapM AbstractByte.data = some bs1_u8 := by
          rw [henc1_val]; exact mapM_data_mapIdx bs1_u8 _
        have hdec1 := decodeIntBytes_unsigned_of_data T (Target.ptrSize T) vp.addr enc1 bs1_u8 hmap1 hbs1_u8
        obtain ⟨hu0, hult⟩ := unsigned_nonneg_of_inBounds vp.addr (Target.ptrSize T) hvp_rep
        exact ⟨hpos, h0_le, enc1, vp.addr, hsub1, hdec1, ⟨(0, intMod (Target.ptrSize T)), by simp, hu0, hult⟩⟩
    have hthin_nz : ptr.thin_pointer.addr ≠ 0 →
        BytesSatisfyKey T bs0 (Size.ZERO, Target.ptrSize T) [(1, intMod (Target.ptrSize T))] := by
      intro hne
      rcases hthin_key with ⟨hp1, hp2, sub, u, hsub, hdec_u, hm⟩
      by_cases hcond : ptr_type.safePointee.isSome || ptr_type == .FnPtr
      · simp only [hcond, ↓reduceIte] at hm; exact ⟨hp1, hp2, sub, u, hsub, hdec_u, hm⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨_, hiv_m, hu0, hult⟩ := hm
        simp only [List.mem_singleton] at hiv_m; subst hiv_m
        have hge1 : 1 ≤ u := by
          obtain ⟨bs_u8', hbs_u8', henc0_eq', _⟩ := encodePtr_eq_ret T ptr.thin_pointer hv.1
          have hsub_u : ∃ enc0', SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Target.ptrSize T).bytes = ITree.ret enc0' ∧
              OptionT.run (decodeIntBytes T ⟨.Unsigned, Target.ptrSize T⟩ enc0') = ITree.ret (some ptr.thin_pointer.addr) := by
            have henc0_v : enc0 = SpecList.mapWithIdx bs_u8' fun i b => AbstractByte.Init b
                (ptr.thin_pointer.provenance.map fun provenance => ⟨provenance, i⟩) :=
              ITree.ret.inj (henc0.symm.trans henc0_eq')
            have hm' : enc0.mapM AbstractByte.data = some bs_u8' := by rw [henc0_v]; exact mapM_data_mapIdx bs_u8' _
            have hdu' := decodeIntBytes_unsigned_of_data T (Target.ptrSize T) ptr.thin_pointer.addr enc0 bs_u8' hm' hbs_u8'
            have hsame0' := subsliceWithLengthM_writeSubsliceAtIndexM_same _ enc0 bytes1 Size.ZERO.bytes hw1
            have hdisj0 : (0 : Nat) + (Target.ptrSize T).raw ≤ (Target.ptrSize T).raw ∨
                (Target.ptrSize T).raw + (Target.ptrSize T).raw ≤ 0 := Or.inl (by omega)
            cases hmk_c : ptr_type.metaKind <;> rw [hmk_c] at hmval h4
            · exact absurd hmk_c hmk
            · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
              rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
              subst hmval; dsimp only at h4
              obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4
              have hlen1 := encodeIntBytes_length T (IntType.usizeTy T) _ enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
              have hpres0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes1 enc1 bs0
                (Target.ptrSize T).bytes Size.ZERO.bytes (Target.ptrSize T).bytes hw2
                (Int.natCast_nonneg 0) (Int.natCast_nonneg _)
                (by rw [hlen_b1]; simp [Size.ZERO, Size.bytes, htot_eq, Size.mulNat]; omega)
                (by simp only [Size.ZERO, Size.bytes, hlen1, Size.bytesNat, IntType.usizeTy]; exact hdisj0)
              exact ⟨enc0, by rw [hpres0]; simpa [hlen_enc0, Size.bytes] using hsame0', hdu'⟩
            · cases hm_c : ptr.metadata <;> rw [hm_c] at hmval <;> try simp [PointerMetaKind.encodeAsValue, specPanic] at hmval
              rename_i pm; cases pm <;> simp [pure, ITree.pure] at hmval
              subst hmval; dsimp only at h4
              obtain ⟨_, _, h4'⟩ := panic_bind_eq_ret _ _ _ h4
              obtain ⟨enc1, henc1, hw2⟩ := panic_bind_eq_ret _ _ _ h4'
              have hlen1 := encodePtr_length T _ enc1 ((runPanic_eq_ok_iff _ _).mpr henc1)
              have hpres0 := subsliceWithLengthM_writeSubsliceAtIndexM_disjoint bytes1 enc1 bs0
                (Target.ptrSize T).bytes Size.ZERO.bytes (Target.ptrSize T).bytes hw2
                (Int.natCast_nonneg 0) (Int.natCast_nonneg _)
                (by rw [hlen_b1]; simp [Size.ZERO, Size.bytes, htot_eq, Size.mulNat]; omega)
                (by simp only [Size.ZERO, Size.bytes, hlen1, Size.bytesNat]; exact hdisj0)
              exact ⟨enc0, by rw [hpres0]; simpa [hlen_enc0, Size.bytes] using hsame0', hdu'⟩
          obtain ⟨enc0', hs', hd'⟩ := hsub_u
          rw [hsub] at hs'; cases hs'; rw [hdec_u] at hd'
          have hu_eq : u = ptr.thin_pointer.addr := Option.some.inj (ITree.ret.inj hd')
          rw [hu_eq] at hu0 ⊢
          cases hz : ptr.thin_pointer.addr with
          | ofNat k => cases k with
            | zero => exact absurd hz hne
            | succ m => exact Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
          | negSucc _ => rw [hz] at hu0; cases hu0
        exact ⟨hp1, hp2, sub, u, hsub, hdec_u, ⟨(1, intMod (Target.ptrSize T)), by simp, hge1, hult⟩⟩
    refine ⟨fun p hp => ?_, hthin_nz, fun bs1 hbs1 hag => ?_⟩
    · unfold Ty.validScalars at hp; simp only [hpos, hmb, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hthin_key
      · exact hmeta_key
    · rw [decode_wide_ptr_congr T ptr_type flds head bs1 bs0 hwp hpos h0_eq (hbs1.trans hbs0_len.symm) h0_le hag hmk]
      exact hdec0

private theorem enumVariantsValidScalars_of_mem (T : Type) [Target T]
    (entries : List (Int × Variant)) (d : Int) (v : Variant)
    (hm : (d, v) ∈ entries) (hinh : v.ty.isInhabited = true) :
    variantValidScalars (v.ty.validScalars T) v.tagger ∈ enumVariantsValidScalars T entries := by
  induction entries with
  | nil => cases hm
  | cons entry rest ih =>
    rcases entry with ⟨d0, ⟨vty0, vtag0⟩⟩
    unfold enumVariantsValidScalars
    simp only [List.mem_cons] at hm
    split
    · rcases hm with heq | hmem
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hmem)
    · rcases hm with heq | hmem
      · cases heq; simp_all
      · exact ih hmem

private theorem enum_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov]
    (entries : List (Int × Variant)) (dt : IntType) (disc : Discriminator) (size : Size) (align : Align)
    (d : Int) (data : Value Prov) (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Enum ⟨entries⟩ dt disc size align).Wf T prog)
    (hgal : checkEnumGaloisWf T (.Enum ⟨entries⟩ dt disc size align) = .ok ())
    (hv : ValueValid T prog (.Variant d data) (.Enum ⟨entries⟩ dt disc size align))
    (henc : runPanic ((Ty.Enum ⟨entries⟩ dt disc size align).encode T (.Variant d data)) = .ok bs0)
    (hih : ∀ vty vtag, (SpecMap.mk entries).get d = some ⟨vty, vtag⟩ →
      vty.Wf T prog → ∀ al, vty.layout? T = some (.Sized size al) →
      ValueValid T prog data vty → ∀ bytes0, runPanic (vty.encode T data) = .ok bytes0 →
      BytesSatisfyEnv T bytes0 (vty.validScalars T) ∧
      (∀ bs1, bs1.length = size.raw → AgreesOn bs1 bytes0 (vty.usedBytes T) →
        OptionT.run (vty.decode T bs1) = ITree.ret (some data))) :
    BytesSatisfyEnv T bs0 ((Ty.Enum ⟨entries⟩ dt disc size align).validScalars T) ∧
    (∀ bs1, bs1.length = size.raw → AgreesOn bs1 bs0 ((Ty.Enum ⟨entries⟩ dt disc size align).usedBytes T) →
      OptionT.run ((Ty.Enum ⟨entries⟩ dt disc size align).decode T bs1) = ITree.ret (some (.Variant d data))) := by
  rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc; dsimp only at henc
  unfold ValueValid at hv
  split at hv
  · exact False.elim hv
  · rename_i vty vtag hvget
    rw [hvget] at henc; dsimp only at henc
    obtain ⟨bytes0, henc0, h1⟩ := panic_bind_eq_ret _ _ _ henc
    obtain ⟨⟨fst_u, b1⟩, hdisc, h2⟩ := panic_bind_eq_ret _ _ _ h1
    cases fst_u
    have hb1_eq : b1 = bs0 := ITree.ret.inj h2
    rw [hb1_eq] at hdisc
    obtain ⟨hvwf, al_v, hvlay⟩ := Ty.wf_enum T prog ⟨entries⟩ dt disc size align hwf d ⟨vty, vtag⟩ hvget
    have hlen_b0 := Ty.encode_length prog vty data bytes0 size al_v hvwf hvlay ((runPanic_eq_ok_iff _ _).mpr henc0)
    obtain ⟨henv0, hdec0⟩ := hih vty vtag hvget hvwf al_v hvlay hv bytes0 ((runPanic_eq_ok_iff _ _).mpr henc0)
    have hmem_e : ∃ d', (d', ⟨vty, vtag⟩) ∈ entries ∧ d' = d := by
      unfold SpecMap.get at hvget
      cases hf : entries.find? (fun (ek, _) => compare ek d == .eq) with
      | none => rw [hf] at hvget; cases hvget
      | some p =>
        rcases p with ⟨ek, ⟨vty', vtag'⟩⟩
        rw [hf] at hvget; cases hvget
        have hc : (compare ek d == .eq) = true :=
          List.find?_some (p := fun (x : Int × Variant) => match x with | (ek, _) => compare ek d == .eq) hf
        have hc' := beq_iff_eq.mp hc
        have heq : ek = d := by
          simp only [compare, compareOfLessAndEq] at hc'
          split at hc'
          · cases hc'
          · split at hc'
            · assumption
            · cases hc'
        exact ⟨ek, List.mem_of_find?_eq_some hf, heq⟩
    rcases hmem_e with ⟨d', hmem_e, rfl⟩
    unfold checkEnumGaloisWf at hgal
    obtain ⟨_, hvars, _⟩ := wf_bind_ok _ _ _ hgal
    obtain ⟨_, hdisj, hcomp_fn⟩ := checkEnumGaloisWf_enum_mem disc entries hvars d' vty vtag hmem_e
    have hinh := valueValidFull_implies_isInhabited data vty hv
    have htag := wf_enum_tagger prog entries dt disc size align hwf d' ⟨vty, vtag⟩ hvget
    obtain ⟨hbs0_len, hag_vty, henv_var⟩ := variantValidScalars_sound T vty vtag size bytes0 bs0
      hlen_b0 henv0 hdisj htag hdisc
    refine ⟨?_, ?_⟩
    · unfold Ty.validScalars
      exact bytesSatisfyEnv_merge T bs0 (enumVariantsValidScalars T entries)
        ⟨_, enumVariantsValidScalars_of_mem T entries d' ⟨vty, vtag⟩ hmem_e hinh, henv_var⟩
    intro bs1 hbs1 hag
    have hag_v1 : AgreesOn bs1 bs0 (vty.usedBytes T) := by
      intro u hu
      unfold Ty.usedBytes at hag
      exact hag u (enumVariantsUsedBytes_of_mem T entries d' ⟨vty, vtag⟩ hmem_e hinh u (Or.inl hu))
    have hag_vb0 : AgreesOn bs1 bytes0 (vty.usedBytes T) :=
      agreesOn_trans bs1 bs0 bytes0 (vty.usedBytes T) (hbs0_len.trans hlen_b0.symm) hag_v1
        (fun u hu hp hf => hag_vty u hu hp (by rw [← hlen_b0]; exact hf))
    have henv_bs1 : BytesSatisfyEnv T bs1 (variantValidScalars (vty.validScalars T) vtag) := by
      intro ⟨k, ivs⟩ hk_var
      have hk0 := henv_var (k, ivs) hk_var
      have hk_in_ub : k ∈ enumVariantsUsedBytes T entries := by
        unfold variantValidScalars at hk_var; simp only [List.mem_append] at hk_var
        rcases hk_var with hkept | htags
        · simp only [List.mem_filter] at hkept
          exact enumVariantsUsedBytes_of_mem T entries d' ⟨vty, vtag⟩ hmem_e hinh k
            (Or.inl (validScalars_mem_usedBytes T vty k ivs hkept.1))
        · simp only [List.mem_filterMap] at htags
          rcases htags with ⟨⟨ot, ⟨it, val⟩⟩, hm_t, hsome⟩
          split at hsome
          · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, _⟩
            exact enumVariantsUsedBytes_of_mem T entries d' ⟨vty, vtag⟩ hmem_e hinh _
              (Or.inr (List.mem_map.mpr ⟨(ot, (it, val)),
                List.mem_filter.mpr ⟨hm_t, decide_eq_true (htag (ot, (it, val)) hm_t).1⟩, rfl⟩))
          · cases hsome
      unfold Ty.usedBytes at hag
      exact bytesSatisfyKey_of_subslice_eq T bs0 bs1 k ivs (hbs1.trans hbs0_len.symm)
        (hag k hk_in_ub hk0.1 hk0.2.1) hk0
    have hdec_disc := discr_complete_sound T d' bs1 disc _ (hcomp_fn hinh) henv_bs1
    have hdec_data := hdec0 bs1 hbs1 hag_vb0
    unfold Ty.decode
    have hb1 : (SpecList.len bs1 != size.bytes) = false := by simp [SpecList.len, Size.bytes, hbs1]
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    rw [opt_bind_some _ (some d') _ (opt_lift_ret _ _ hdec_disc)]
    change OptionT.run ((OptionT.mk (pure (some d'))) >>= _) = _
    rw [opt_bind_some _ d' _ (by simp [OptionT.run_mk, pure, ITree.pure])]
    split
    · rename_i hnone; rw [hvget] at hnone; cases hnone
    · rename_i vty' vtag' hvget'
      rw [hvget] at hvget'; cases hvget'
      rw [opt_bind_some _ data _ hdec_data]
      rfl

private theorem patternedPrim_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (inner : Ty) (pat : PrimPattern) (v : Value Prov) (sz : Size) (al : Align)
    (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.PatternedPrim inner pat).Wf T prog)
    (hlay : (Ty.PatternedPrim inner pat).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog v (.PatternedPrim inner pat))
    (henc : runPanic ((Ty.PatternedPrim inner pat).encode T v) = .ok bs0)
    (hih : ValueValid T prog v inner →
      BytesSatisfyEnv T bs0 (inner.validScalars T) ∧
      (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (inner.usedBytes T) →
        OptionT.run (inner.decode T bs1) = ITree.ret (some v))) :
    BytesSatisfyEnv T bs0 ((Ty.PatternedPrim inner pat).validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.PatternedPrim inner pat).usedBytes T) →
      OptionT.run ((Ty.PatternedPrim inner pat).decode T bs1) = ITree.ret (some v)) := by
  have hwf' := Ty.wf_patternedPrim T prog inner pat hwf
  have hlay' : inner.layout? T = some (.Sized sz al) := hlay
  have hv_in : ValueValid T prog v inner := by
    cases v <;> cases pat <;> unfold ValueValid at hv <;> first | exact hv.1 | exact False.elim hv
  have henc_in : runPanic (inner.encode T v) = .ok bs0 := by
    rw [runPanic_eq_ok_iff] at henc ⊢; unfold Ty.encode at henc; exact henc
  obtain ⟨henv_in, hdec_in⟩ := hih hv_in
  refine ⟨?_, fun bs1 hbs1 hag => ?_⟩
  · cases pat with
    | PatternedInt niches =>
      cases inner with
      | Int ity =>
        cases v <;> try (unfold ValueValid at hv; exact False.elim hv.2)
        rename_i i
        unfold ValueValid at hv hv_in; dsimp only at hv hv_in
        have henc_b : runPanic (encodeIntBytes T ity i) = .ok bs0 := by
          rw [runPanic_eq_ok_iff] at henc_in ⊢; unfold Ty.encode at henc_in; exact henc_in
        have hpos : 0 < ity.size.raw := (canRepresent_iff_bounds ity i).mp hv_in |>.1
        have hblen : bs0.length = ity.size.raw := by
          simpa [Size.bytesNat] using encodeIntBytes_length T ity i bs0 henc_b
        have henc_u : runPanic (encodeIntBytes T ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity i)) = .ok bs0 := by
          rw [← encodeIntBytes_eq_unsigned T ity i hv_in]; exact henc_b
        have hdec_u := decodeIntBytes_encodeIntBytes_ret T ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity i) bs0 henc_u
        have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes ity.size.bytes = ITree.ret bs0 := by
          rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes ity.size.bytes
            (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hblen])]
          simp [Size.ZERO, Size.bytes, ← hblen, List.take_length]
        have hmem_bnd : memIvs i [intTypeBounds ity] :=
          ⟨intTypeBounds ity, by simp, (canRepresent_iff_bounds ity i).mp hv_in |>.2⟩
        have hnot_n : ¬ memIvs i niches := by
          rintro ⟨⟨s, e⟩, hm, hs, he⟩
          have hany : (List.any niches fun x => match x with | (s, e) => decide (s ≤ i) && decide (i < e)) = true :=
            List.any_eq_true.mpr ⟨(s, e), hm, by simp [hs, he]⟩
          rw [hany] at hv; cases hv.2
        have hmem_iv : memIvs (toUnsignedVal ity i) (toUnsignedIvs ity (subtractIvs [intTypeBounds ity] niches)) :=
          (memIvs_toUnsignedIvs ity _ i hv_in).mpr ((memIvs_subtractIvs i [intTypeBounds ity] niches).mpr ⟨hmem_bnd, hnot_n⟩)
        intro p hp
        unfold Ty.validScalars at hp; dsimp only at hp
        simp only [hpos, ↓reduceIte, List.mem_singleton] at hp; subst hp
        exact ⟨hpos, by simp [Size.ZERO, hblen], bs0, toUnsignedVal ity i, hsub, hdec_u, hmem_iv⟩
      | _ => unfold Ty.validScalars; exact henv_in
    | PatternedPtrNonNull =>
      cases inner with
      | Ptr ptr_ty =>
        cases v <;> try (unfold ValueValid at hv; exact False.elim hv.2)
        rename_i ptr
        unfold ValueValid at hv; dsimp only at hv
        have hpos : 0 < (Target.ptrSize T).raw :=
          ptr_pos_of_inBounds (by unfold ValueValid at hv_in; exact hv_in.1)
        obtain ⟨henv_p, hnz, _⟩ := ptr_roundtrip_and_scalars T prog ptr_ty ptr sz al bs0 hwf' hlay' hv_in henc_in
        intro p hp
        unfold Ty.validScalars at hp; dsimp only at hp
        simp only [hpos, ↓reduceIte, List.mem_cons, List.mem_filter] at hp
        rcases hp with rfl | ⟨hm, _⟩
        · exact hnz hv.2
        · exact henv_p p hm
      | _ => unfold Ty.validScalars; exact henv_in
  · have hag' : AgreesOn bs1 bs0 (inner.usedBytes T) := by unfold Ty.usedBytes at hag; exact hag
    have hdin := hdec_in bs1 hbs1 hag'
    unfold Ty.decode
    rw [opt_bind_some _ v _ hdin]
    cases pat with
    | PatternedInt niches =>
      cases v <;> try (unfold ValueValid at hv; dsimp only at hv; exact False.elim hv.2)
      rename_i i
      unfold ValueValid at hv; dsimp only at hv
      have hcond : (niches.any fun (start, «end») => decide (start ≤ i) && decide (i < «end»)) = false := hv.2
      dsimp only; rw [hcond]; rfl
    | PatternedPtrNonNull =>
      cases v <;> try (unfold ValueValid at hv; dsimp only at hv; exact False.elim hv.2)
      rename_i ptr
      unfold ValueValid at hv; dsimp only at hv
      have hne : (ptr.thin_pointer.addr == 0) = false := by
        cases h : (ptr.thin_pointer.addr == 0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hv.2
      dsimp only; rw [hne]; rfl

private theorem array_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov]
    (elem : Ty) (count : Int) (vals : List (Value Prov)) (sz : Size) (al : Align)
    (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Array elem count).Wf T prog)
    (hlay : (Ty.Array elem count).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog (.Tuple vals) (.Array elem count))
    (henc : runPanic ((Ty.Array elem count).encode T (.Tuple vals)) = .ok bs0)
    (hih : ∀ (v : Value Prov) (esz : Size) (eal : Align) (enc : SpecList (AbstractByte Prov)),
      elem.Wf T prog → elem.layout? T = some (.Sized esz eal) →
      ValueValid T prog v elem → runPanic (elem.encode T v) = .ok enc →
      BytesSatisfyEnv T enc (elem.validScalars T) ∧
      (∀ bs1, bs1.length = esz.raw → AgreesOn bs1 enc (elem.usedBytes T) →
        OptionT.run (elem.decode T bs1) = ITree.ret (some v))) :
    BytesSatisfyEnv T bs0 ((Ty.Array elem count).validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.Array elem count).usedBytes T) →
      OptionT.run ((Ty.Array elem count).decode T bs1) = ITree.ret (some (.Tuple vals))) := by
  obtain ⟨hcnt, hewf, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
  unfold ValueValid at hv
  have hvals_len : vals.length = count.toNat := by
    have h := hv.1; simp only [SpecList.len] at h
    have hc : count = Int.ofNat count.toNat := (Int.toNat_of_nonneg hcnt).symm
    rw [hc] at h; exact Int.ofNat.inj h
  have hv_mem : ∀ w ∈ vals, ValueValid T prog w elem := by
    have hv2 := hv.2
    clear henc hwf hlay hv hvals_len
    induction vals with
    | nil => intro _ hw; cases hw
    | cons a as iha =>
      intro w hw; unfold ArrayElemsValid at hv2; simp only [List.mem_cons] at hw
      rcases hw with rfl | hm; exact hv2.1; exact iha hv2.2 w hm
  have hnotneg : ¬ count < 0 := Int.not_lt.mpr hcnt
  have hlay' := hlay; unfold Ty.layout? at hlay'
  simp only [hnotneg, ↓reduceIte, helay] at hlay'
  cases hsb : Size.fromBytes (esz.bytes * count) with
  | none => rw [hsb] at hlay'; cases hlay'
  | some tot =>
    rw [hsb] at hlay'; cases hlay'
    have hbs0_len := Ty.encode_length prog (.Array elem count) (.Tuple vals) bs0 sz al hwf hlay henc
    rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc
    obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ henc
    obtain ⟨lay_e, hlay_e, h2⟩ := panic_bind_eq_ret _ _ _ h1
    rw [Ty.layout_eq_ret_of_layout? T elem (.Sized esz al) helay] at hlay_e; cases hlay_e
    obtain ⟨esz', hesz, henc_arr⟩ := panic_bind_eq_ret _ _ _ h2; cases hesz
    obtain ⟨_, ih_env, ih_dec⟩ := arrayElems_roundtrip_and_scalars T prog elem esz al hewf helay
      vals [] bs0 0 (by simp : ([] : SpecList (AbstractByte Prov)).length = 0 * esz.raw)
      hv.2 henc_arr (fun w hw enc hw_enc => hih w esz al enc hewf helay (hv_mem w hw) hw_enc)
    refine ⟨?_, fun bs1 hbs1 hag => ?_⟩
    · intro p hp
      unfold Ty.validScalars at hp; dsimp only at hp
      by_cases hcond : (elem.validScalars T).isEmpty || decide (count ≤ 0)
      · simp only [hcond, ↓reduceIte] at hp; cases hp
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, helay, List.mem_flatMap, List.mem_range] at hp
        rcases hp with ⟨i, hi, hs⟩
        have hhi : i < vals.length := by rw [hvals_len]; exact hi
        exact by simpa using ih_env i hhi p (by simpa using hs)
    · have hag_i : ∀ i < vals.length,
          AgreesOn bs1 ([] ++ bs0) (shiftUsedBytes ⟨(0 + i) * esz.raw⟩ (elem.usedBytes T)) := by
        intro i hi u hu hp hf
        by_cases hmt : (elem.usedBytes T).isEmpty
        · have hem : elem.usedBytes T = [] := by cases hl : elem.usedBytes T <;> simp_all
          unfold shiftUsedBytes at hu; rw [hem] at hu; cases hu
        · have hmt_b : (elem.usedBytes T).isEmpty = false := Bool.eq_false_iff.mpr hmt
          have hcgt : decide (count ≤ 0) = false := decide_eq_false (by intro hle; rw [hvals_len] at hi; omega)
          have hmem_ub : u ∈ (Ty.Array elem count).usedBytes T := by
            unfold Ty.usedBytes; dsimp only
            simp only [hmt_b, hcgt, Bool.or_self, Bool.false_eq_true, ↓reduceIte, helay,
              List.mem_flatMap, List.mem_range]
            exact ⟨i, by rw [← hvals_len]; exact hi, by simpa using hu⟩
          exact hag u hmem_ub hp (by simpa using hf)
      have hdec_elems := ih_dec bs1 (by simpa [hbs0_len] using hbs1) hag_i
      unfold Ty.decode
      have hlay_ret := Ty.layout_eq_ret_of_layout? T elem (.Sized esz al) helay
      rw [opt_bind_some _ (LayoutStrategy.Sized esz al) _ (opt_lift_ret _ _ hlay_ret)]
      rw [opt_bind_some _ esz _ (opt_lift_ret _ _ (by simp [LayoutStrategy.expectSize, pure, ITree.pure]))]
      have hmul : esz.mulM count = ITree.ret sz := by simp [Size.mulM, hsb, Option.unwrapM, pure, ITree.pure]
      rw [opt_bind_some _ sz _ (opt_lift_ret _ _ hmul)]
      have hb1 : (SpecList.len bs1 != sz.bytes) = false := by simp [SpecList.len, Size.bytes, hbs1]
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      rw [hvals_len] at hdec_elems
      rw [opt_bind_some _ vals _ hdec_elems]
      rfl

private theorem bool_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov))
    (hwf : Ty.Bool.Wf T prog) (hlay : Ty.Bool.layout? T = some (.Sized sz al))
    (hv : ValueValid T prog v .Bool) (henc : runPanic (Ty.Bool.encode T v) = .ok bs0) :
    BytesSatisfyEnv T bs0 (Ty.Bool.validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (Ty.Bool.usedBytes T) →
      OptionT.run (Ty.Bool.decode T bs1) = ITree.ret (some v)) := by
  cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
  rename_i b
  have hsz_eq : sz = Size.fromBytesConst 1 := by unfold Ty.layout? at hlay; cases hlay; rfl
  subst hsz_eq
  have hpos : 0 < (Size.fromBytesConst 1).raw := by decide
  have hbs0_len := Ty.encode_length prog .Bool (.Bool b) bs0 (Size.fromBytesConst 1) al hwf hlay henc
  have hdec0 := bool_roundtrip_core T b bs0 henc
  have hbs0_eq : bs0 = [AbstractByte.Init (if b then 1 else 0) none] := by
    rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc
    simp only [pure, ITree.pure, ITree.ret.injEq] at henc; exact henc.symm
  have hmap : bs0.mapM AbstractByte.data = some [if b then (1 : UInt8) else 0] := by
    rw [hbs0_eq]; cases b <;> rfl
  have henc_u : (Target.endianness T).encode .Unsigned (Size.fromBytesConst 1) (if b then 1 else 0) =
      some [if b then 1 else 0] := by
    cases Target.endianness T <;> cases b <;> decide
  have hdec_u := decodeIntBytes_unsigned_of_data T (Size.fromBytesConst 1) (if b then 1 else 0)
    bs0 [if b then 1 else 0] hmap henc_u
  have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes (Size.fromBytesConst 1).bytes = ITree.ret bs0 := by
    rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes (Size.fromBytesConst 1).bytes
      (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hbs0_len])]
    simp [Size.ZERO, Size.bytes, ← hbs0_len, List.take_length]
  refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
  · unfold Ty.validScalars at hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hpos, by simp [Size.ZERO, hbs0_len], bs0, (if b then 1 else 0), hsub, hdec_u,
      ⟨(0, 2), by simp, by cases b <;> decide⟩⟩
  · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, Size.fromBytesConst 1)] :=
      agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; exact hx) hag
    rw [bs_eq_of_agreesOn_full bs1 bs0 (Size.fromBytesConst 1) hpos hbs1 hbs0_len hag']; exact hdec0

private theorem int_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (ity : IntType) (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Int ity).Wf T prog) (hlay : (Ty.Int ity).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog v (.Int ity)) (henc : runPanic ((Ty.Int ity).encode T v) = .ok bs0) :
    BytesSatisfyEnv T bs0 ((Ty.Int ity).validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.Int ity).usedBytes T) →
      OptionT.run ((Ty.Int ity).decode T bs1) = ITree.ret (some v)) := by
  cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
  rename_i i
  unfold ValueValid at hv
  have hsz_eq : sz = ity.size := by
    unfold Ty.layout? at hlay
    cases ha : ity.align? T <;> rw [ha] at hlay <;> cases hlay; rfl
  subst hsz_eq
  obtain ⟨hpos, _⟩ := (canRepresent_iff_bounds ity i).mp hv
  have hbs0_len := Ty.encode_length prog (.Int ity) (.Int i) bs0 ity.size al hwf hlay henc
  have hdec0 := int_roundtrip_core T ity i bs0 henc
  have henc_b : runPanic (encodeIntBytes T ity i) = .ok bs0 := by
    rw [runPanic_eq_ok_iff] at henc ⊢; unfold Ty.encode at henc; exact henc
  have henc_u : runPanic (encodeIntBytes T ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity i)) = .ok bs0 := by
    rw [← encodeIntBytes_eq_unsigned T ity i hv]; exact henc_b
  have hdec_u := decodeIntBytes_encodeIntBytes_ret T ⟨.Unsigned, ity.size⟩ (toUnsignedVal ity i) bs0 henc_u
  have hsub : SpecList.subsliceWithLengthM bs0 Size.ZERO.bytes ity.size.bytes = ITree.ret bs0 := by
    rw [subsliceWithLengthM_eq_ret bs0 Size.ZERO.bytes ity.size.bytes
      (by simp [Size.ZERO, Size.bytes]) (Int.natCast_nonneg _) (by simp [Size.ZERO, Size.bytes, hbs0_len])]
    simp [Size.ZERO, Size.bytes, ← hbs0_len, List.take_length]
  obtain ⟨_, hu0, hult⟩ := toUnsignedVal_inBounds ity i hv
  refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
  · unfold Ty.validScalars at hp; simp only [hpos, ↓reduceIte, List.mem_singleton] at hp; subst hp
    exact ⟨hpos, by simp [Size.ZERO, hbs0_len], bs0, toUnsignedVal ity i, hsub, hdec_u,
      ⟨(0, intMod ity.size), by simp, hu0, hult⟩⟩
  · have hag' : AgreesOn bs1 bs0 [(Size.ZERO, ity.size)] :=
      agreesOn_mono bs1 bs0 _ _ (fun x hx => by unfold Ty.usedBytes; simp only [hpos, ↓reduceIte] at hx ⊢; exact hx) hag
    rw [bs_eq_of_agreesOn_full bs1 bs0 ity.size hpos hbs1 hbs0_len hag']; exact hdec0

private theorem tupleField_sizeOf_lt (f : Offset × Ty) (fs : List (Offset × Ty))
    (hm : f ∈ fs) : sizeOf f.2 < sizeOf fs := by
  induction fs with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hrest
    · cases f; simp_wf; omega
    · have := ih hrest; simp_wf; omega

private theorem tuple_roundtrip_and_scalars (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov]
    (fields : List (Offset × Ty)) (head : TupleHeadLayout)
    (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov))
    (hwf : (Ty.Tuple fields head none).Wf T prog)
    (hlay : (Ty.Tuple fields head none).layout? T = some (.Sized sz al))
    (hv : ValueValid T prog v (.Tuple fields head none))
    (henc : runPanic ((Ty.Tuple fields head none).encode T v) = .ok bs0)
    (hih : ∀ f ∈ fields, ∀ (w : Value Prov) (fsz : Size) (fal : Align) (enc : SpecList (AbstractByte Prov)),
      f.2.Wf T prog → f.2.layout? T = some (.Sized fsz fal) →
      ValueValid T prog w f.2 → runPanic (f.2.encode T w) = .ok enc →
      BytesSatisfyEnv T enc (f.2.validScalars T) ∧
      (∀ bs1, bs1.length = fsz.raw → AgreesOn bs1 enc (f.2.usedBytes T) →
        OptionT.run (f.2.decode T bs1) = ITree.ret (some w))) :
    BytesSatisfyEnv T bs0 ((Ty.Tuple fields head none).validScalars T) ∧
    (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 ((Ty.Tuple fields head none).usedBytes T) →
      OptionT.run ((Ty.Tuple fields head none).decode T bs1) = ITree.ret (some v)) := by
  cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
  rename_i vals
  unfold ValueValid at hv
  have hsz_eq : sz = head.headSizeAndAlign.1 := by
    unfold Ty.layout? at hlay; dsimp only at hlay
    simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay; exact hlay.1.symm
  subst hsz_eq
  rw [runPanic_eq_ok_iff] at henc; unfold Ty.encode at henc; dsimp only at henc
  obtain ⟨_, _, h1⟩ := panic_bind_eq_ret _ _ _ henc
  obtain ⟨_, _, henc_f⟩ := panic_bind_eq_ret _ _ _ h1
  obtain ⟨hfwf_m, hpw⟩ := Ty.wf_tuple_none T prog fields head hwf
  have hle_tot : head.«end».raw ≤ head.headSizeAndAlign.1.raw := by
    unfold TupleHeadLayout.headSizeAndAlign; exact Size.le_alignTo head.«end» head.align
  have hfwf' : ∀ f ∈ fields, f.2.Wf T prog ∧ ∃ fsz fal, f.2.layout? T = some (.Sized fsz fal) ∧
      f.1.raw + fsz.raw ≤ head.headSizeAndAlign.1.raw := by
    intro f hf
    obtain ⟨hwf_f, fsz, fal, hlay_f, hfit_f⟩ := hfwf_m f hf
    exact ⟨hwf_f, fsz, fal, hlay_f, Nat.le_trans hfit_f hle_tot⟩
  let initB : SpecList (AbstractByte Prov) :=
    List.replicate head.headSizeAndAlign.1.bytesNat AbstractByte.Uninit
  have hinit_len : initB.length = head.headSizeAndAlign.1.raw := by
    simp [initB, Size.bytesNat]
  obtain ⟨_, henv_f, hdec_f⟩ := tupleFields_roundtrip_and_scalars T prog head.headSizeAndAlign.1
    fields vals initB bs0 hinit_len hfwf' hpw hv henc_f hih
  refine ⟨fun p hp => ?_, fun bs1 hbs1 hag => ?_⟩
  · unfold Ty.validScalars at hp; simp only [Option.isNone_none, ↓reduceIte] at hp
    exact henv_f p hp
  · have hag' : AgreesOn bs1 bs0 (tupleFieldsUsedBytes T fields) := by
      unfold Ty.usedBytes at hag; simpa using hag
    have hd := hdec_f bs1 hbs1 hag'
    unfold Ty.decode
    rw [opt_bind_some _ () _ (opt_lift_ret _ () (by simp [assertM, pure, ITree.pure]))]
    have hb1 : (SpecList.len bs1 != head.headSizeAndAlign.1.bytes) = false := by
      simp [SpecList.len, Size.bytes, hbs1]
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    rw [opt_bind_some _ vals _ hd]
    rfl

private theorem encode_validScalars_and_decode_agrees_aux (T : Type) [Target T] (prog : Program)
    {Prov : Type} [BEq Prov] [LawfulBEq Prov] (n : Nat) :
    ∀ (ty : Ty), sizeOf ty ≤ n →
    ∀ (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov)),
      ty.Wf T prog →
      checkEnumGaloisWf T ty = .ok () →
      ty.layout? T = some (.Sized sz al) →
      ValueValid T prog v ty →
      runPanic (ty.encode T v) = .ok bs0 →
      BytesSatisfyEnv T bs0 (ty.validScalars T) ∧
      (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (ty.usedBytes T) →
        OptionT.run (ty.decode T bs1) = ITree.ret (some v)) := by
  refine Nat.strongRecOn (motive := fun m => ∀ (ty : Ty), sizeOf ty ≤ m →
      ∀ (v : Value Prov) (sz : Size) (al : Align) (bs0 : SpecList (AbstractByte Prov)),
        ty.Wf T prog → checkEnumGaloisWf T ty = .ok () → ty.layout? T = some (.Sized sz al) →
        ValueValid T prog v ty → runPanic (ty.encode T v) = .ok bs0 →
        BytesSatisfyEnv T bs0 (ty.validScalars T) ∧
        (∀ bs1, bs1.length = sz.raw → AgreesOn bs1 bs0 (ty.usedBytes T) →
          OptionT.run (ty.decode T bs1) = ITree.ret (some v))) n ?_
  intro n ih ty hsz v sz al bs0 hwf hgal hlay hv henc
  cases ty with
  | Bool => exact bool_roundtrip_and_scalars T prog v sz al bs0 hwf hlay hv henc
  | Int ity => exact int_roundtrip_and_scalars T prog ity v sz al bs0 hwf hlay hv henc
  | Ptr ptr_type =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    have h := ptr_roundtrip_and_scalars T prog ptr_type _ sz al bs0 hwf hlay hv henc
    exact ⟨h.1, h.2.2⟩
  | PatternedPrim inner pat =>
    have hgal_in : checkEnumGaloisWf T inner = .ok () := by unfold checkEnumGaloisWf at hgal; exact hgal
    exact patternedPrim_roundtrip_and_scalars T prog inner pat v sz al bs0 hwf hlay hv henc
      (fun hv_in => ih (sizeOf inner) (by simp only [Ty.PatternedPrim.sizeOf_spec] at hsz; omega)
        inner (Nat.le_refl _) v sz al bs0
        (Ty.wf_patternedPrim T prog inner pat hwf) hgal_in hlay hv_in
        (by rw [runPanic_eq_ok_iff] at henc ⊢; unfold Ty.encode at henc; exact henc))
  | Tuple fields head unsized =>
    cases unsized with
    | some uf =>
      unfold Ty.layout? at hlay
      cases h : uf.layout? T <;> rw [h] at hlay <;> cases hlay
    | none =>
      have hgal_f : checkTupleFieldsGaloisWf T fields = .ok () := by
        unfold checkEnumGaloisWf at hgal
        obtain ⟨_, hf, _⟩ := wf_bind_ok _ _ _ hgal
        exact hf
      exact tuple_roundtrip_and_scalars T prog fields head v sz al bs0 hwf hlay hv henc
        (fun f hm w fsz fal enc hfwf hflay hwv hwenc =>
          ih (sizeOf f.2) (by
            have := tupleField_sizeOf_lt f fields hm
            simp only [Ty.Tuple.sizeOf_spec] at hsz; omega) f.2 (Nat.le_refl _)
            w fsz fal enc hfwf (checkTupleFieldsGaloisWf_mem fields hgal_f f hm) hflay hwv hwenc)
  | Array elem count =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    have hgal_e : checkEnumGaloisWf T elem = .ok () := by unfold checkEnumGaloisWf at hgal; exact hgal
    exact array_roundtrip_and_scalars T prog elem count _ sz al bs0 hwf hlay hv henc
      (fun w esz eal enc hewf helay hwv hwenc =>
        ih (sizeOf elem) (by simp only [Ty.Array.sizeOf_spec] at hsz; omega)
          elem (Nat.le_refl _) w esz eal enc hewf hgal_e helay hwv hwenc)
  | Union fields chunks size align =>
    unfold Ty.layout? at hlay; simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay
    rcases hlay with ⟨rfl, rfl⟩
    have hbs0_len := Ty.encode_length prog (.Union fields chunks size align) v bs0 size align hwf rfl henc
    have hdec0 := union_roundtrip_core T prog fields chunks size align v bs0 hwf henc
    refine ⟨fun p hp => by simp [Ty.validScalars] at hp, fun bs1 hbs1 hag => ?_⟩
    rw [decode_union_congr T prog fields chunks size align bs1 bs0 hwf hbs1 hbs0_len hag]; exact hdec0
  | Enum variants dt disc size align =>
    cases variants with | mk entries =>
    cases v <;> try (unfold ValueValid at hv; exact False.elim hv)
    rename_i d_val _
    unfold Ty.layout? at hlay; simp only [Option.some.injEq, LayoutStrategy.Sized.injEq] at hlay
    rcases hlay with ⟨rfl, rfl⟩
    have hgal_v : checkEnumVariantsGaloisWf T disc entries = .ok () := by
      unfold checkEnumGaloisWf at hgal
      obtain ⟨_, hv_ok, _⟩ := wf_bind_ok _ _ _ hgal
      exact hv_ok
    exact enum_roundtrip_and_scalars T prog entries dt disc size align _ _ bs0 hwf hgal hv henc
      (fun vty vtag hvget hvwf al_v hvlay hvdata bytes0 henc0 => by
        have hmem_v : ∃ d', (d', ⟨vty, vtag⟩) ∈ entries := by
          unfold SpecMap.get at hvget
          cases hf : entries.find? (fun (ek, _) => compare ek d_val == .eq) <;> rw [hf] at hvget
          · cases hvget
          · rename_i p
            have hp : p ∈ entries := List.mem_of_find?_eq_some hf
            rcases p with ⟨d', ⟨vty', vtag'⟩⟩
            cases hvget; exact ⟨d', hp⟩
        obtain ⟨d', hm_v⟩ := hmem_v
        exact ih (sizeOf vty) (by
          have _ := SpecMap.get_sizeOf_lt ⟨entries⟩ _ hvget
          simp only [Variant.mk.sizeOf_spec, Ty.Enum.sizeOf_spec, SpecMap.mk.sizeOf_spec] at *
          omega) vty (Nat.le_refl _) _ size al_v bytes0 hvwf
          (checkEnumGaloisWf_enum_mem disc entries hgal_v d' vty vtag hm_v).1 hvlay hvdata henc0)
  | Slice elem =>
    unfold Ty.layout? at hlay
    cases h : elem.layout? T <;> rw [h] at hlay
    · cases hlay
    · rename_i lay; cases lay <;> cases hlay
  | TraitObject _ => unfold Ty.layout? at hlay; cases hlay

private theorem int_wf_align_some (T : Type) [Target T] (prog : Program) (ity : IntType)
    (hwf : (Ty.Int ity).Wf T prog) : ∃ al, ity.align? T = some al := by
  have hwf' : Ty.checkWf T prog (.Int ity) = .ok () := by
    unfold Ty.Wf at hwf
    cases hc : Ty.checkWf T prog (.Int ity) <;> rw [hc] at hwf <;> simp [Except.isOk, Except.toBool] at hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
  cases ha : ity.align? T with
  | some al => exact ⟨al, rfl⟩
  | none =>
    have hnone : (Ty.Int ity).layout? T = none := by simp [Ty.layout?, ha]
    have hcontra : ∀ (h : (do
        let some layout := (Ty.Int ity).layout? T | throwWf "Type: invalid layout"
        layout.checkWf T prog
        layout.checkAligned
        ensureWfPure (layout.metaKind == (Ty.Int ity).metaKind)
          "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok ()), False := by
      intro h; rw [hnone] at h; cases h
    exact False.elim (hcontra h2)

theorem sized_layout_of_valueValidFull {T : Type} [Target T] {prog : Program} {Prov : Type} :
    ∀ (v : Value Prov) (ty : Ty), ty.Wf T prog → ValueValid T prog v ty →
      ∃ sz al, ty.layout? T = some (.Sized sz al)
  | _, .Bool, _, _ => ⟨Size.fromBytesConst 1, Align.ONE, rfl⟩
  | _, .Int ity, hwf, _ => by
    obtain ⟨al, hal⟩ := int_wf_align_some T prog ity hwf
    exact ⟨ity.size, al, by simp [Ty.layout?, hal]⟩
  | _, .Ptr p, _, _ => by
    unfold Ty.layout?; cases p.metaKind == .None <;> exact ⟨_, _, rfl⟩
  | v, .PatternedPrim inner pat, hwf, hv => by
    have hv_in : ValueValid T prog v inner := by
      cases v <;> cases pat <;> unfold ValueValid at hv <;> first | exact hv.1 | exact False.elim hv
    exact sized_layout_of_valueValidFull v inner (Ty.wf_patternedPrim T prog inner pat hwf) hv_in
  | _, .Tuple _ head none, _, _ => ⟨head.headSizeAndAlign.1, head.headSizeAndAlign.2, rfl⟩
  | v, .Tuple _ _ (some _), _, hv => by cases v <;> unfold ValueValid at hv <;> exact False.elim hv
  | _, .Array elem count, hwf, _ => by
    obtain ⟨hcnt, _, esz, eal, helay⟩ := Ty.wf_array T prog elem count hwf
    have hnn : ¬ count < 0 := Int.not_lt.mpr hcnt
    have hpn : ¬ (esz.bytes * count < 0) := Int.not_lt.mpr (Int.mul_nonneg (Int.natCast_nonneg _) hcnt)
    unfold Ty.layout?; simp only [hnn, ↓reduceIte, helay, Size.fromBytes, hpn]
    exact ⟨_, eal, rfl⟩
  | _, .Union _ _ size align, _, _ => ⟨size, align, rfl⟩
  | _, .Enum _ _ _ size align, _, _ => ⟨size, align, rfl⟩
  | v, .Slice _, _, hv => by cases v <;> unfold ValueValid at hv <;> exact False.elim hv
  | v, .TraitObject _, _, hv => by cases v <;> unfold ValueValid at hv <;> exact False.elim hv
termination_by _ ty => sizeOf ty
decreasing_by simp_wf; omega

theorem Ty.decode_encode_roundtrip_full_ret {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (ty : Ty) (v : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hwf : ty.Wf T prog) (hgal : checkEnumGaloisWf T ty = .ok ())
    (hv : ValueValid T prog v ty) (henc : runPanic (ty.encode T v) = .ok bs) :
    OptionT.run (ty.decode T bs) = ITree.ret (some v) := by
  obtain ⟨sz, al, hlay⟩ := sized_layout_of_valueValidFull v ty hwf hv
  have hlen := Ty.encode_length prog ty v bs sz al hwf hlay henc
  have ⟨_, hdec⟩ := encode_validScalars_and_decode_agrees_aux T prog (sizeOf ty) ty (Nat.le_refl _)
    v sz al bs hwf hgal hlay hv henc
  exact hdec bs hlen (fun u _ _ _ => rfl)

/-- Unconditional representation encode/decode round-trip for ALL MiniRust types (including `.Enum`),
given syntactic well-formedness (`ty.Wf` and `(checkEnumGaloisWf T ty).isOk`) and `ValueValid`. -/
theorem Ty.decode_encode_roundtrip_full {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (ty : Ty) (v : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hwf : ty.Wf T prog) (hgal : (checkEnumGaloisWf T ty).isOk = true)
    (hv : ValueValid T prog v ty) (henc : runPanic (ty.encode T v) = .ok bs) :
    runPanic (OptionT.run (ty.decode T bs)) = .ok (some v) := by
  rw [Ty.decode_encode_roundtrip_full_ret prog ty v bs hwf (checkEnumGaloisWf_ok_of_isOk hgal) hv henc]
  rfl

private theorem ty_wf_iff_checkWf (T : Type) [Target T] (prog : Program) (ty : Ty) :
    ty.Wf T prog ↔ Ty.checkWf T prog ty = .ok () := by
  unfold Ty.Wf
  cases Ty.checkWf T prog ty <;> simp [Except.isOk, Except.toBool]

private theorem attachTupleFieldsWf_eq_map' (T : Type) [Target T] (prog : Program) :
    ∀ (fs : List (Offset × Ty)),
      Ty.attachTupleFieldsWf T prog fs = fs.map (fun (o, t) => (o, t, Ty.checkWf T prog t))
  | [] => rfl
  | _ :: ps => by simp [Ty.attachTupleFieldsWf, attachTupleFieldsWf_eq_map' T prog ps]

private theorem forIn_yield_all {α σ : Type} {P : α → Prop} (l : List α) (s res : σ)
    (body : α → σ → WfM σ)
    (h : forIn l s (fun x acc => do let acc' ← body x acc; pure (ForInStep.yield acc')) = .ok res)
    (hbody : ∀ x ∈ l, ∀ s1 s2, body x s1 = .ok s2 → P x) :
    ∀ x ∈ l, P x := by
  induction l generalizing s with
  | nil => intro _ hm; cases hm
  | cons a as ih =>
    intro x hx
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases h0 : body a s with
    | error e => rw [h0] at h; cases h
    | ok s' =>
      rw [h0] at h; dsimp only [pure, Except.pure] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact hbody x (by simp) s s' h0
      · exact ih s' h (fun y hy => hbody y (List.mem_cons_of_mem _ hy)) x hrest

private theorem wf_tuple_subtypes (T : Type) [Target T] (prog : Program)
    (fields : List (Offset × Ty)) (head : TupleHeadLayout) (unsized : Option Ty)
    (hwf : (Ty.Tuple fields head unsized).Wf T prog) :
    (∀ f ∈ fields, f.2.Wf T prog) ∧ (∀ uf, unsized = some uf → uf.Wf T prog) := by
  have hwf' := (ty_wf_iff_checkWf T prog _).mp hwf
  unfold Ty.checkWf at hwf'
  obtain ⟨final, hloop, hrest1⟩ := wf_bind_ok _ _ _ hwf'
  obtain ⟨_, huns, _⟩ := wf_bind_ok _ _ _ hrest1
  let step : Offset × Ty × WfM Unit → Size → WfM Size := fun (offset, ty, wfAction) last_end => do
    wfAction
    ensureWfPure (offset ≥ last_end) "Type::Tuple: overlapping fields"
    let some lay := ty.layout? T | throwWf "Type::Tuple: invalid field layout"
    let .Sized sz _ := lay | throwWf "Type::Tuple: unsized field type in head"
    pure (offset + sz)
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
    simp only [step, bind_assoc]; congr 1; funext _; congr 1; funext _
    cases hlay : t.layout? T with
    | none => rfl
    | some lay => cases lay <;> rfl
  let keyFn : Offset × Ty × WfM Unit → Offset × Size := fun (offset, ty, _) =>
    let sz := match ty.layout? T with
      | some (.Sized sz _) => sz
      | _ => Size.ZERO
    (offset, sz)
  have hrun : forIn (SpecList.sortByKey (Ty.attachTupleFieldsWf T prog fields) keyFn) Size.ZERO
      (fun x s => do let s' ← step x s; pure (ForInStep.yield s')) = .ok final := by
    rw [hstep_fun]; exact hloop
  have hall := forIn_yield_all (P := fun x : Offset × Ty × WfM Unit => x.2.2 = .ok ())
    _ Size.ZERO final step hrun (fun ⟨_, _, w⟩ _ _ _ hs => by
      obtain ⟨_, hw, _⟩ := wf_bind_ok _ _ _ hs; exact hw)
  have hperm := sortByKey_perm (Ty.attachTupleFieldsWf T prog fields) keyFn
  refine ⟨fun ⟨o, t⟩ hf => ?_, fun uf hu => ?_⟩
  · have hm : (o, t, Ty.checkWf T prog t) ∈ Ty.attachTupleFieldsWf T prog fields := by
      rw [attachTupleFieldsWf_eq_map']; exact List.mem_map_of_mem hf
    exact (ty_wf_iff_checkWf T prog t).mpr (hall _ (hperm.mem_iff.mpr hm))
  · subst hu; unfold Ty.checkUnsizedFieldWf at huns
    obtain ⟨_, hw, _⟩ := wf_bind_ok _ _ _ huns
    exact (ty_wf_iff_checkWf T prog uf).mpr hw

private theorem checkUnionFieldsWf_mem (T : Type) [Target T] (prog : Program) (sz : Size) :
    ∀ (fields : List (Offset × Ty)), Ty.checkUnionFieldsWf T prog fields sz = .ok () →
      ∀ f ∈ fields, f.2.Wf T prog
  | [], _, _, hm => False.elim (List.not_mem_nil hm)
  | (_, t) :: fs, h, f, hm => by
    unfold Ty.checkUnionFieldsWf at h
    obtain ⟨_, h0, h1⟩ := wf_bind_ok _ _ _ h
    cases hlay : t.layout? T with
    | none => rw [hlay] at h1; cases h1
    | some lay =>
      rw [hlay] at h1; cases lay <;> try cases h1
      dsimp only at h1
      obtain ⟨_, _, hrest⟩ := wf_bind_ok _ _ _ h1
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hmem
      · exact (ty_wf_iff_checkWf T prog _).mpr h0
      · exact checkUnionFieldsWf_mem T prog sz fs hrest f hmem

private theorem checkEnumVariantsWf_all_mem (T : Type) [Target T] (prog : Program)
    (dt : IntType) (size : Size) (align : Align) :
    ∀ (entries : List (Int × Variant)), Ty.checkEnumVariantsWf T prog entries dt size align = .ok () →
      ∀ e ∈ entries, e.2.ty.Wf T prog
  | [], _, _, hm => False.elim (List.not_mem_nil hm)
  | (_, ⟨vty, vtag⟩) :: rest, h, e, hm => by
    unfold Ty.checkEnumVariantsWf at h
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ h
    obtain ⟨_, hv0, hrest⟩ := wf_bind_ok _ _ _ h1
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hmem
    · unfold Ty.checkVariantWf at hv0
      obtain ⟨_, hv, _⟩ := wf_bind_ok _ _ _ hv0
      exact (ty_wf_iff_checkWf T prog vty).mpr hv
    · exact checkEnumVariantsWf_all_mem T prog dt size align rest hrest e hmem

private theorem checkEnumVariantsGaloisWf_of_local (T : Type) [Target T] (disc : Discriminator) :
    ∀ (entries : List (Int × Variant)),
      (∀ e ∈ entries, checkEnumGaloisWf T e.2.ty = .ok ()) →
      checkEnumVariantsLocalGaloisWf T disc entries = .ok () →
      checkEnumVariantsGaloisWf T disc entries = .ok ()
  | [], _, _ => by unfold checkEnumVariantsGaloisWf; rfl
  | (d, ⟨vty, vtag⟩) :: rest, hrec, hloc => by
    unfold checkEnumVariantsLocalGaloisWf at hloc
    obtain ⟨_, hdisj, h1⟩ := wf_bind_ok _ _ _ hloc
    have h0 := hrec (d, ⟨vty, vtag⟩) (by simp)
    unfold checkEnumVariantsGaloisWf
    rw [h0]; dsimp only [bind, Except.bind]
    rw [hdisj]; dsimp only [bind, Except.bind]
    cases hinh : vty.isInhabited <;> simp only [hinh, ↓reduceIte] at h1 ⊢
    · exact checkEnumVariantsGaloisWf_of_local T disc rest (fun e he => hrec e (List.mem_cons_of_mem _ he)) h1
    · obtain ⟨_, hcomp, hrest⟩ := wf_bind_ok _ _ _ h1
      rw [hcomp]; dsimp only [bind, Except.bind]
      exact checkEnumVariantsGaloisWf_of_local T disc rest (fun e he => hrec e (List.mem_cons_of_mem _ he)) hrest

private theorem checkTupleFieldsGaloisWf_of_forall (T : Type) [Target T] :
    ∀ (fs : List (Offset × Ty)), (∀ f ∈ fs, checkEnumGaloisWf T f.2 = .ok ()) →
      checkTupleFieldsGaloisWf T fs = .ok ()
  | [], _ => by unfold checkTupleFieldsGaloisWf; rfl
  | (o, t) :: fs, h => by
    unfold checkTupleFieldsGaloisWf
    rw [h (o, t) (by simp)]; dsimp only [bind, Except.bind]
    exact checkTupleFieldsGaloisWf_of_forall T fs (fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem enumEntry_sizeOf_lt (e : Int × Variant) (entries : List (Int × Variant))
    (hm : e ∈ entries) : sizeOf e.2.ty < sizeOf entries := by
  induction entries with
  | nil => cases hm
  | cons a as ih =>
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hrest
    · cases e; rename_i v; cases v; simp_wf; omega
    · have := ih hrest; simp_wf; omega

private theorem wf_implies_checkEnumGaloisWf_aux (T : Type) [Target T] (prog : Program) (n : Nat) :
    ∀ (ty : Ty), sizeOf ty ≤ n → ty.Wf T prog → checkEnumGaloisWf T ty = .ok () := by
  refine Nat.strongRecOn (motive := fun m =>
    ∀ (ty : Ty), sizeOf ty ≤ m → ty.Wf T prog → checkEnumGaloisWf T ty = .ok ()) n ?_
  intro n ih ty hsz hwf
  cases ty with
  | Bool | Int _ | Ptr _ | TraitObject _ => unfold checkEnumGaloisWf; rfl
  | PatternedPrim inner pat =>
    unfold checkEnumGaloisWf
    exact ih (sizeOf inner) (by simp only [Ty.PatternedPrim.sizeOf_spec] at hsz; omega)
      inner (Nat.le_refl _) (Ty.wf_patternedPrim T prog inner pat hwf)
  | Tuple flds head unsized =>
    obtain ⟨hf_wf, hu_wf⟩ := wf_tuple_subtypes T prog flds head unsized hwf
    have hf_gal := checkTupleFieldsGaloisWf_of_forall T flds (fun f hf =>
      ih (sizeOf f.2) (by
        have := tupleField_sizeOf_lt f flds hf
        simp only [Ty.Tuple.sizeOf_spec] at hsz; omega) f.2 (Nat.le_refl _) (hf_wf f hf))
    unfold checkEnumGaloisWf; rw [hf_gal]; dsimp only [bind, Except.bind]
    cases unsized with
    | none => rfl
    | some uf =>
      exact ih (sizeOf uf) (by simp only [Ty.Tuple.sizeOf_spec, Option.some.sizeOf_spec] at hsz; omega)
        uf (Nat.le_refl _) (hu_wf uf rfl)
  | Array elem count =>
    unfold checkEnumGaloisWf
    exact ih (sizeOf elem) (by simp only [Ty.Array.sizeOf_spec] at hsz; omega)
      elem (Nat.le_refl _) (Ty.wf_array T prog elem count hwf).2.1
  | Slice elem =>
    have hwf' := (ty_wf_iff_checkWf T prog _).mp hwf
    unfold Ty.checkWf at hwf'
    obtain ⟨_, hel, _⟩ := wf_bind_ok _ _ _ hwf'
    unfold checkEnumGaloisWf
    exact ih (sizeOf elem) (by simp only [Ty.Slice.sizeOf_spec] at hsz; omega)
      elem (Nat.le_refl _) ((ty_wf_iff_checkWf T prog elem).mpr hel)
  | Union flds _ sz _ =>
    have hwf' := (ty_wf_iff_checkWf T prog _).mp hwf
    unfold Ty.checkWf at hwf'
    obtain ⟨_, huf, _⟩ := wf_bind_ok _ _ _ hwf'
    have hf_wf := checkUnionFieldsWf_mem T prog sz flds huf
    unfold checkEnumGaloisWf
    exact checkTupleFieldsGaloisWf_of_forall T flds (fun f hf =>
      ih (sizeOf f.2) (by
        have := tupleField_sizeOf_lt f flds hf
        simp only [Ty.Union.sizeOf_spec] at hsz; omega) f.2 (Nat.le_refl _) (hf_wf f hf))
  | Enum variants dt disc size align =>
    cases variants with | mk entries =>
    have hwf' := (ty_wf_iff_checkWf T prog _).mp hwf
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, hen, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, hloc, h4⟩ := wf_bind_ok _ _ _ h3
    obtain ⟨_, htags, _⟩ := wf_bind_ok _ _ _ h4
    have hm_wf := checkEnumVariantsWf_all_mem T prog dt size align entries hen
    have hm_gal : ∀ e ∈ entries, checkEnumGaloisWf T e.2.ty = .ok () := fun e he =>
      ih (sizeOf e.2.ty) (by
        have := enumEntry_sizeOf_lt e entries he
        simp only [Ty.Enum.sizeOf_spec, SpecMap.mk.sizeOf_spec] at hsz; omega)
        e.2.ty (Nat.le_refl _) (hm_wf e he)
    have hgv := checkEnumVariantsGaloisWf_of_local T disc entries hm_gal hloc
    unfold checkEnumGaloisWf; rw [hgv]; dsimp only [bind, Except.bind]; exact htags

/-- Any well-formed type (`ty.Wf T prog`) satisfies the syntactic Galois-connection
enum well-formedness check (`checkEnumGaloisWf T ty = .ok ()`). -/
theorem Ty.wf_implies_checkEnumGaloisWf {T : Type} [Target T] (prog : Program) (ty : Ty)
    (hwf : ty.Wf T prog) : checkEnumGaloisWf T ty = .ok () :=
  wf_implies_checkEnumGaloisWf_aux T prog (sizeOf ty) ty (Nat.le_refl _) hwf

/-- Theorem 5.1 (Unconditional Representation Round-Trip Bridge):
Encoding a valid `Value` at any well-formed sized `Ty` (including `.Enum`) and decoding
the resulting bytes recovers `some v`. -/
theorem Ty.decode_encode_roundtrip_ret {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (ty : Ty) (v : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hty : ty.Wf T prog) (hval : ValueValid T prog v ty)
    (henc : runPanic (ty.encode T v) = .ok bs) :
    OptionT.run (ty.decode T bs) = ITree.ret (some v) :=
  Ty.decode_encode_roundtrip_full_ret prog ty v bs hty
    (Ty.wf_implies_checkEnumGaloisWf prog ty hty) hval henc

theorem Ty.decode_encode_roundtrip {T : Type} [Target T] {Prov : Type} [BEq Prov] [LawfulBEq Prov]
    (prog : Program) (ty : Ty) (v : Value Prov) (bs : SpecList (AbstractByte Prov))
    (hty : ty.Wf T prog) (hval : ValueValid T prog v ty)
    (henc : runPanic (ty.encode T v) = .ok bs) :
    runPanic (OptionT.run (ty.decode T bs)) = .ok (some v) := by
  rw [Ty.decode_encode_roundtrip_ret prog ty v bs hty hval henc]; rfl

end MainRoundTripFull

end MiniRust
