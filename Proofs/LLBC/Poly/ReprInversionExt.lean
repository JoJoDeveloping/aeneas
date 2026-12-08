import Proofs.LLBC.Poly.ReprInversion

/-!
# Extended Declarative `AdtHasRepr` Layout Inversion Lemmas

Companion module to `LLBC.Poly.ReprInversion` providing declarative inversion lemmas for:
1. `repr(C)` struct field order & offset preservation (`AdtHasRepr.inv_struct_reprC`).
2. `repr(transparent)` struct layout identity (`AdtHasRepr.inv_struct_transparent`).
3. `repr(packed(N))` alignment bound (`AdtHasRepr.inv_struct_packed`).
4. NPO (null-pointer-optimization) niche enum tag encoding (`AdtHasRepr.inv_enum_npo`)
   and `findNpoEnumPair?` unpacking (`findNpoEnumPair?_spec`).
-/

namespace LLBC.Poly

open Specr MiniRust MiniRust.Poly

section Helpers

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem eq_of_bne_false {α : Type} [BEq α] (a b : α)
    (h : (a != b) = false) : (a == b) = true := by
  cases hab : (a == b) with
  | true => rfl
  | false => simp [bne, hab] at h

private theorem size_eq_of_bytes_toNat {s1 s2 : Size}
    (h : s1.bytes.toNat = s2.bytes.toNat) : s1 = s2 := by
  cases s1; cases s2
  simp only [Size.bytes, Int.ofNat_eq_natCast, Int.toNat_natCast] at h
  subst h; rfl

private theorem size_eq_zero_of_bytes_toNat {s : Size} (h : s.bytes.toNat = 0) :
    s = Size.ZERO :=
  size_eq_of_bytes_toNat (s2 := Size.ZERO) (by simpa [Size.ZERO, Size.bytes] using h)

private theorem two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ k =>
      have hk := Nat.two_pow_pos k
      simp only [Nat.pow_zero, Nat.pow_succ] at h
      omega
  | succ m ih =>
    cases b with
    | zero =>
      have hm := Nat.two_pow_pos m
      simp only [Nat.pow_zero, Nat.pow_succ] at h
      omega
    | succ k =>
      have h' : 2 ^ m = 2 ^ k := by
        simp only [Nat.pow_succ] at h
        omega
      rw [ih h']

private theorem align_eq_of_bytesNat {a1 a2 : Align}
    (h : a1.bytes.toNat = a2.bytesNat) : a1 = a2 := by
  cases a1; cases a2
  simp only [Align.bytes, Align.bytesNat, Int.ofNat_eq_natCast, Int.toNat_natCast] at h
  have hlog := two_pow_inj h
  subst hlog; rfl

private theorem align_eq_one_of_bytesNat {a : Align} (h : a.bytes.toNat = 1) :
    a = Align.ONE :=
  align_eq_of_bytesNat (a2 := Align.ONE) (by simpa [Align.ONE, Align.bytesNat] using h)

private theorem align_bytesNat_pos (a : Align) : 0 < a.bytesNat := by
  simp only [Align.bytesNat]
  exact Nat.two_pow_pos a.log2

private theorem isPow2Nat_pos {n : Nat} (h : isPow2Nat n = true) : 0 < n := by
  unfold isPow2Nat at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem alignUp_mod_zero (x a : Nat) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := by cases a with | zero => omega | succ _ => rfl
  simp [hne, Nat.mul_mod_left]

private theorem sizedLayoutOf?_some_iff {T : Type} [Target T] {ty : Ty} {sz al : Nat} :
    sizedLayoutOf? T ty = some (sz, al) ↔
    ∃ s a, ty.layout? T = some (.Sized s a) ∧ sz = s.bytesNat ∧ al = a.bytesNat := by
  unfold sizedLayoutOf?
  cases hl : ty.layout? T with
  | none => simp
  | some lay =>
    cases lay with
    | Sized s a =>
      simp only [Option.some.injEq, Prod.mk.injEq, LayoutStrategy.Sized.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨s, a, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨s', a', ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | _ => simp

private theorem forIn_list_punit_all {α : Type} (xs : List α)
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (P : α → Prop)
    {u : PUnit} (h : forIn xs PUnit.unit f = .ok u)
    (hf : ∀ x ∈ xs, ∀ st, f x PUnit.unit = .ok st → st = .yield PUnit.unit ∧ P x) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    intro x hx
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hhd : f hd PUnit.unit with
    | error e => simp [hhd] at h
    | ok st =>
      obtain ⟨rfl, hp⟩ := hf hd (List.Mem.head _) st hhd
      simp only [hhd] at h
      cases hx with
      | head => exact hp
      | tail _ htl => exact ih h (fun y hy => hf y (List.Mem.tail _ hy)) x htl

private theorem forIn_sizedLayoutOf_mapM {T : Type} [Target T]
    (xs : List (Offset × Ty)) (acc0 res : List (Nat × Nat))
    (h : forIn (m := Except String) xs acc0
      (fun (_, fty) fieldSAs => do
        let some sa := sizedLayoutOf? T fty | throw s!"expected sized head field {repr fty}"
        pure (.yield (fieldSAs ++ [sa]))) = .ok res) :
    ∃ suffix, res = acc0 ++ suffix ∧
      xs.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some suffix := by
  induction xs generalizing acc0 with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hsa : sizedLayoutOf? T fty with
    | none => simp [hsa, throw, throwThe, MonadExceptOf.throw] at h
    | some sa =>
      simp only [hsa, pure, Except.pure] at h
      obtain ⟨suffix, hres, hmap⟩ := ih (acc0 ++ [sa]) h
      refine ⟨sa :: suffix, ?_, ?_⟩
      · rw [hres, List.append_assoc]; rfl
      · simp [List.mapM_cons, hsa, hmap]

private theorem mapM_sizedLayoutOf_length {T : Type} [Target T]
    {xs : List (Offset × Ty)} {sas : List (Nat × Nat)}
    (h : xs.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some sas) :
    sas.length = xs.length := by
  induction xs generalizing sas with
  | nil => simp [List.mapM_nil] at h; subst h; rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hsa : sizedLayoutOf? T fty with
    | none => simp [hsa] at h
    | some sa =>
      simp only [hsa] at h
      cases htl : tl.mapM (fun (_, fty) => sizedLayoutOf? T fty) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl] at h
        change some (sa :: rest) = some sas at h
        cases h
        simp [ih htl]

private theorem mapM_sizedLayoutOf_forall {T : Type} [Target T]
    {xs : List (Offset × Ty)} {sas : List (Nat × Nat)}
    (h : xs.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some sas) :
    ∀ p ∈ xs, ∃ fsz fal, p.2.layout? T = some (.Sized fsz fal) := by
  induction xs generalizing sas with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hsa : sizedLayoutOf? T fty with
    | none => simp [hsa] at h
    | some sa =>
      simp only [hsa] at h
      cases htl : tl.mapM (fun (_, fty) => sizedLayoutOf? T fty) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl] at h
        change some (sa :: rest) = some sas at h
        cases h
        intro p hp
        cases hp with
        | head =>
          obtain ⟨fsz, fal, hlay, _⟩ := sizedLayoutOf?_some_iff.mp hsa
          exact ⟨fsz, fal, hlay⟩
        | tail _ hmem => exact ih htl p hmem

private theorem mapM_sizedLayoutOf_getElem {T : Type} [Target T]
    {xs : List (Offset × Ty)} {sas : List (Nat × Nat)}
    (h : xs.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some sas)
    (k : Nat) (hk1 : k < xs.length) (hk2 : k < sas.length) :
    sizedLayoutOf? T (xs[k]'hk1).2 = some (sas[k]'hk2) := by
  induction xs generalizing sas k with
  | nil => simp at hk1
  | cons hd tl ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hsa : sizedLayoutOf? T hd.2 with
    | none => simp [hsa] at h
    | some sa =>
      simp only [hsa] at h
      cases htl : tl.mapM (fun (_, fty) => sizedLayoutOf? T fty) with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl] at h
        change some (sa :: rest) = some sas at h
        cases h
        cases k with
        | zero => simpa using hsa
        | succ j => exact ih htl j (by simp at hk1; omega) (by simp at hk2; omega)

private theorem list_map_eq_of_zip_all {xs : List (Offset × Ty)} {offs : List Nat}
    (hlen : offs.length = xs.length)
    (h : ∀ p ∈ xs.zip offs, p.1.1.bytes.toNat = p.2) :
    xs.map (fun (off, _) => off.bytes.toNat) = offs := by
  induction xs generalizing offs with
  | nil =>
    simp only [List.length_nil] at hlen
    exact (List.length_eq_zero_iff.mp hlen).symm
  | cons hd tl ih =>
    cases offs with
    | nil => simp at hlen
    | cons o rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons] at h
      have hhead := h (hd, o) (List.Mem.head _)
      have htl := ih hlen (fun p hp => h p (List.Mem.tail _ hp))
      simp [hhead, htl]

private theorem reprCFields_go_packed_bounds (p cursor accAlign : Nat) (offsRev : List Nat)
    (fs : List (Nat × Nat))
    (hp : 0 < p) (hacc_pos : 0 < accAlign) (hacc_le : accAlign ≤ p)
    (hfs : ∀ q ∈ fs, 0 < q.2) :
    let res := reprCFields.go (some p) cursor accAlign offsRev fs
    ∃ newOffs, res.1 = offsRev.reverse ++ newOffs ∧
      newOffs.length = fs.length ∧
      accAlign ≤ res.2.2 ∧ res.2.2 ≤ p ∧
      ∀ i (hi : i < fs.length) (hn : i < newOffs.length),
        min p (fs[i]'hi).2 ≤ res.2.2 ∧ (newOffs[i]'hn) % min p (fs[i]'hi).2 = 0 := by
  induction fs generalizing cursor accAlign offsRev with
  | nil =>
    simp only [reprCFields.go, List.length_nil]
    exact ⟨[], by simp, rfl, Nat.le_refl _, hacc_le, fun i hi => by omega⟩
  | cons hd tl ih =>
    rcases hd with ⟨sz, al⟩
    have hal_pos : 0 < al := hfs (sz, al) (List.Mem.head _)
    have hea_pos : 0 < min al p := Nat.lt_min.mpr ⟨hal_pos, hp⟩
    have hea_le : min al p ≤ p := Nat.min_le_right _ _
    have hmax_pos : 0 < max accAlign (min al p) := Nat.lt_of_lt_of_le hacc_pos (Nat.le_max_left _ _)
    have hmax_le : max accAlign (min al p) ≤ p := Nat.max_le.mpr ⟨hacc_le, hea_le⟩
    have ih' := ih (alignUp cursor (min al p) + sz) (max accAlign (min al p))
      (alignUp cursor (min al p) :: offsRev) hmax_pos hmax_le (fun q hq => hfs q (List.Mem.tail _ hq))
    dsimp only at ih'
    obtain ⟨newOffs, hrev, hlen, hle_acc, hle_p, hforall⟩ := ih'
    simp only [reprCFields.go, effAlign]
    refine ⟨alignUp cursor (min al p) :: newOffs, ?_, by simp [hlen],
      Nat.le_trans (Nat.le_max_left _ _) hle_acc, hle_p, ?_⟩
    · rw [hrev]; simp [List.reverse_cons, List.append_assoc]
    · intro i hi hn
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [Nat.min_comm p al]
        exact ⟨Nat.le_trans (Nat.le_max_right _ _) hle_acc, alignUp_mod_zero cursor (min al p) hea_pos⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact hforall j (by simp at hi; omega) (by simp at hn; omega)

private theorem reprCFields_packed_bounds (p initOff : Nat) (fs : List (Nat × Nat))
    (hp : 0 < p) (hfs : ∀ q ∈ fs, 0 < q.2) :
    let res := reprCFields (some p) initOff 1 fs
    res.1.length = fs.length ∧
    1 ≤ res.2.2 ∧ res.2.2 ≤ p ∧
    ∀ i (hi : i < fs.length) (ho : i < res.1.length),
      min p (fs[i]'hi).2 ≤ res.2.2 ∧ (res.1[i]'ho) % min p (fs[i]'hi).2 = 0 := by
  have h := reprCFields_go_packed_bounds p initOff 1 [] fs hp (by omega) hp hfs
  dsimp only at h
  obtain ⟨newOffs, hrev, hlen, hle1, hlep, hfa⟩ := h
  simp only [reprCFields, hrev, List.reverse_nil, List.nil_append] at *
  exact ⟨hlen, hle1, hlep, hfa⟩

private theorem checkTransparentExclusive_spec {reprOpts : ReprOptions}
    (h : checkTransparentExclusive reprOpts = .ok ()) :
    reprOpts.reprAlgo = .Rust ∧
    reprOpts.alignModif = none ∧
    reprOpts.explicitDiscrType = none := by
  unfold checkTransparentExclusive at h
  cases halgo : reprOpts.reprAlgo with
  | C =>
    have hc : (ReprAlgorithm.C != ReprAlgorithm.Rust) = true := by decide
    simp [halgo, hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | Simd =>
    have hs : (ReprAlgorithm.Simd != ReprAlgorithm.Rust) = true := by decide
    simp [halgo, hs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | Rust =>
    have hr : (ReprAlgorithm.Rust != ReprAlgorithm.Rust) = false := by decide
    simp only [halgo, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases ham : reprOpts.alignModif with
    | some _ => simp [ham, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [ham, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      cases hed : reprOpts.explicitDiscrType with
      | some _ => simp [hed, throw, throwThe, MonadExceptOf.throw] at h
      | none => exact ⟨rfl, rfl, rfl⟩

private theorem forIn_transparent_nonZsts {T : Type} [Target T]
    (xs : List (Offset × Ty)) (acc res : List (Nat × Nat × Nat))
    (h : forIn (m := Except String) xs acc
      (fun (off, fty) nonZsts => do
        let some (fsz, fal) := sizedLayoutOf? T fty | throw s!"expected sized head field {repr fty}"
        if !(fsz == 0 && fal == 1) then
          pure (.yield (nonZsts ++ [(off.bytes.toNat, fsz, fal)]))
        else
          pure (.yield nonZsts)) = .ok res) :
    (∀ p ∈ xs, ∃ fsz fal, p.2.layout? T = some (.Sized fsz fal)) ∧
    res = acc ++ xs.filterMap (fun (off, fty) =>
      match sizedLayoutOf? T fty with
      | some (fsz, fal) => if !(fsz == 0 && fal == 1) then some (off.bytes.toNat, fsz, fal) else none
      | none => none) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨fun _ hp => ?_, by simp⟩
    cases hp
  | cons hd tl ih =>
    rcases hd with ⟨off, fty⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hsa : sizedLayoutOf? T fty with
    | none => simp [hsa, throw, throwThe, MonadExceptOf.throw] at h
    | some p =>
      rcases p with ⟨fsz, fal⟩
      simp only [hsa] at h
      cases hcond : !(fsz == 0 && fal == 1) with
      | true =>
        simp only [hcond, ↓reduceIte, pure, Except.pure] at h
        obtain ⟨htl_lay, htl_res⟩ := ih (acc ++ [(off.bytes.toNat, fsz, fal)]) h
        refine ⟨fun q hq => ?_, ?_⟩
        · cases hq with
          | head =>
            obtain ⟨s, a, hlay, _⟩ := sizedLayoutOf?_some_iff.mp hsa
            exact ⟨s, a, hlay⟩
          | tail _ hmem => exact htl_lay q hmem
        · rw [htl_res]
          simp only [List.filterMap_cons, hsa, hcond, ↓reduceIte, List.append_assoc]
          rfl
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
        obtain ⟨htl_lay, htl_res⟩ := ih acc h
        refine ⟨fun q hq => ?_, ?_⟩
        · cases hq with
          | head =>
            obtain ⟨s, a, hlay, _⟩ := sizedLayoutOf?_some_iff.mp hsa
            exact ⟨s, a, hlay⟩
          | tail _ hmem => exact htl_lay q hmem
        · rw [htl_res]
          simp only [List.filterMap_cons, hsa, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem filterMap_eq_nil_iff_all_none {α β : Type} (f : α → Option β) (xs : List α) :
    xs.filterMap f = [] ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.filterMap_cons]
    cases hhd : f hd with
    | none =>
      simp only [List.mem_cons, forall_eq_or_imp, hhd, true_and]
      exact ih
    | some b =>
      simp only [List.mem_cons, forall_eq_or_imp, hhd, reduceCtorEq, false_and]

private theorem filterMap_eq_singleton_iff {α β : Type} (f : α → Option β) (xs : List α) (b : β) :
    xs.filterMap f = [b] ↔
    ∃ (i : Nat) (hi : i < xs.length), f (xs[i]'hi) = some b ∧
      ∀ (j : Nat) (hj : j < xs.length), j ≠ i → f (xs[j]'hj) = none := by
  induction xs with
  | nil =>
    simp only [List.filterMap_nil, List.length_nil]
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, _⟩; omega
  | cons hd tl ih =>
    simp only [List.filterMap_cons]
    cases hhd : f hd with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨i, hi, hget, hrest⟩
        refine ⟨i + 1, by simp [hi], by simpa using hget, fun j hj hne => ?_⟩
        cases j with
        | zero => simpa using hhd
        | succ k => exact hrest k (by simp at hj; omega) (by omega)
      · rintro ⟨i, hi, hget, hrest⟩
        cases i with
        | zero => simp [hhd] at hget
        | succ k =>
          refine ⟨k, by simp at hi; omega, by simpa using hget, fun j hj hne => ?_⟩
          exact hrest (j + 1) (by simp; omega) (by omega)
    | some b0 =>
      constructor
      · intro heq
        simp only [List.cons.injEq] at heq
        rcases heq with ⟨rfl, hnil⟩
        refine ⟨0, by simp, by simpa using hhd, fun j hj hne => ?_⟩
        cases j with
        | zero => exact absurd rfl hne
        | succ k =>
          have hall := (filterMap_eq_nil_iff_all_none f tl).mp hnil
          exact hall (tl[k]'(by simp at hj; omega)) (List.getElem_mem _)
      · rintro ⟨i, hi, hget, hrest⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hget
          rw [hhd, Option.some.injEq] at hget
          subst hget
          have hnil : tl.filterMap f = [] := by
            rw [filterMap_eq_nil_iff_all_none]
            intro x hx
            rw [List.mem_iff_getElem] at hx
            obtain ⟨k, hk, rfl⟩ := hx
            exact hrest (k + 1) (by simp; omega) (by omega)
          simp [hnil]
        | succ k =>
          have h0 := hrest 0 (by simp) (by omega)
          simp [hhd] at h0

private theorem inv_struct_map_snd {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c)
    (hty : r.ty = .Tuple sizedFields head unsizedField) :
    sizedFields.map Prod.snd = (splitStructFields rFields).1.map (·.ty) := by
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  rw [hty] at hk
  obtain ⟨_, hmatch, _⟩ := except_bind_ok hk
  have hlen_match : sizedFields.length = (splitStructFields rFields).1.length := by
    unfold checkTupleFieldsMatch at hmatch
    dsimp only at hmatch
    cases hne : (sizedFields.length != (splitStructFields rFields).1.length) with
    | true => simp [hne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hmatch
    | false =>
      cases hbeq : (sizedFields.length == (splitStructFields rFields).1.length)
      · simp [bne, hbeq] at hne
      · exact Nat.eq_of_beq_eq_true hbeq
  obtain ⟨sf, hd, uf, hty', _, _, _, hnone, hsome, _⟩ := AdtHasRepr.inv_struct h
  rw [hty] at hty'
  cases hty'
  cases unsizedField with
  | none =>
    obtain ⟨hlen, hfs⟩ := hnone rfl
    have hsp1 : (splitStructFields rFields).1 = rFields := by
      unfold splitStructFields at hlen_match ⊢
      cases hrev : rFields.reverse with
      | nil =>
        have hnil := List.reverse_eq_nil_iff.mp hrev
        subst hnil
        rfl
      | cons last revInit =>
        have hrf : rFields = revInit.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        cases hsz : last.pointee.layout.isSized with
        | true => simp [hsz]
        | false =>
          exfalso
          simp only [hrev, hsz, Bool.false_eq_true, ↓reduceIte] at hlen_match
          have hrf_len : rFields.length = revInit.reverse.length + 1 := by
            have := congrArg List.length hrf; simpa using this
          omega
    rw [hsp1]
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map]
      exact hfs i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)
  | some uf0 =>
    obtain ⟨hlt, hlen1, hfs, _⟩ := hsome uf0 rfl
    have hsp1 : (splitStructFields rFields).1 = rFields.take sizedFields.length := by
      unfold splitStructFields at hlen_match ⊢
      cases hrev : rFields.reverse with
      | nil =>
        have : rFields = [] := List.reverse_eq_nil_iff.mp hrev
        simp [this] at hlt
      | cons last revInit =>
        have hrf : rFields = revInit.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        cases hsz : last.pointee.layout.isSized with
        | true =>
          simp only [hrev, hsz, ↓reduceIte] at hlen_match
          omega
        | false =>
          simp only [hrev, hsz, Bool.false_eq_true, ↓reduceIte] at hlen_match ⊢
          rw [hlen_match]
          conv => rhs; rw [hrf]
          simp
    rw [hsp1]
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_take]
      exact hfs i (by simp at hi1; exact hi1)

private theorem forIn_packed_all {T : Type} [Target T] (p hal : Nat)
    (upd : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat))
    (xs : List (Offset × Ty)) (acc0 res : List (Nat × Nat × Nat))
    (h : forIn (m := Except String) xs acc0
      (fun (off, fty) placed => do
        let some (fsz, fal) := sizedLayoutOf? T fty
          | throw s!"expected sized head field {repr fty}"
        let ea := min p fal
        if ea == 0 || off.bytes.toNat % ea != 0 then
          throw s!"packed({p}) field at offset {off.bytes} not aligned to {ea}"
        if hal < ea then
          throw s!"packed({p}) tuple align {hal} < effective field align {ea}"
        pure (.yield (upd (off.bytes.toNat, fsz, ea) placed))) = .ok res) :
    ∀ q ∈ xs, ∃ fsz fal, q.2.layout? T = some (.Sized fsz fal) ∧
      min p fal.bytesNat ≤ hal ∧ min p fal.bytesNat ∣ q.1.bytes.toNat := by
  induction xs generalizing acc0 with
  | nil => intro q hmem; cases hmem
  | cons hd tl ih =>
    intro q hmem
    rcases hd with ⟨off, fty⟩
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hsa : sizedLayoutOf? T fty with
    | none => simp [hsa, throw, throwThe, MonadExceptOf.throw] at h
    | some sa =>
      rcases sa with ⟨fsz0, fal0⟩
      simp only [hsa] at h
      cases hmod : (min p fal0 == 0 || off.bytes.toNat % min p fal0 != 0) with
      | true => simp [hmod, throw, throwThe, MonadExceptOf.throw] at h
      | false =>
        simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        cases hlt : decide (hal < min p fal0) with
        | true =>
          have hlt' := of_decide_eq_true hlt
          simp [hlt', throw, throwThe, MonadExceptOf.throw] at h
        | false =>
          have hngt : ¬(hal < min p fal0) := of_decide_eq_false hlt
          have hle' : min p fal0 ≤ hal := by omega
          simp only [hngt, ↓reduceIte, pure, Except.pure] at h
          cases hmem with
          | head =>
            obtain ⟨fsz, fal, hlay, _, hal_eq⟩ := sizedLayoutOf?_some_iff.mp hsa
            subst hal_eq
            have hmod0 : off.bytes.toNat % min p fal.bytesNat = 0 := by
              have hb := Bool.or_eq_false_iff.mp hmod
              exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb.2)
            exact ⟨fsz, fal, hlay, hle', Nat.dvd_of_mod_eq_zero hmod0⟩
          | tail _ htl_mem => exact ih _ h q htl_mem

end Helpers

/-! ## 1. `repr(C)` Struct Field Order & Offset Preservation -/

private theorem checkTupleReprC_fields_body {T : Type} [Target T]
    {packed : Option Nat} {minAlign : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    {fieldSAs : List (Nat × Nat)}
    (hfsas : forIn (m := Except String) sizedFields []
      (fun (_, fty) fieldSAs => do
        let some sa := sizedLayoutOf? T fty | throw s!"expected sized head field {repr fty}"
        pure (.yield (fieldSAs ++ [sa]))) = .ok fieldSAs)
    (hfor_offs : forIn (m := Except String)
      (sizedFields.zip (reprCFields packed 0 minAlign fieldSAs).1) PUnit.unit
      (fun ((off, _), expOff) _ => do
        if off.bytes.toNat != expOff then
          throw s!"repr(C) field offset {off.bytes} != expected {expOff}"
        pure (.yield PUnit.unit)) = .ok PUnit.unit)
    (hchk_al : head.align.bytes.toNat = (reprCFields packed 0 minAlign fieldSAs).2.2)
    (hnone_sz : unsizedField = none →
      head.«end».bytes.toNat = alignUp (reprCFields packed 0 minAlign fieldSAs).2.1
        (reprCFields packed 0 minAlign fieldSAs).2.2)
    (hsome_pk : unsizedField.isSome →
      head.packed_align.map (·.bytes.toNat) = packed) :
    ∃ sas : List (Nat × Nat),
      sizedFields.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some sas ∧
      let (expOffs, cursor, expAlign) := reprCFields packed 0 minAlign sas
      sizedFields.map (fun (off, _) => off.bytes.toNat) = expOffs ∧
      head.align.bytes.toNat = expAlign ∧
      (unsizedField = none → head.«end».bytes.toNat = alignUp cursor expAlign) ∧
      (unsizedField.isSome → head.packed_align.map (·.bytes.toNat) = packed) := by
  obtain ⟨suffix, hres_eq, hmapM⟩ := forIn_sizedLayoutOf_mapM sizedFields [] fieldSAs hfsas
  rw [List.nil_append] at hres_eq
  subst fieldSAs
  have hlen_sa := mapM_sizedLayoutOf_length hmapM
  have hlen_offs : (reprCFields packed 0 minAlign suffix).1.length = sizedFields.length := by
    rw [reprCFields_length, hlen_sa]
  have hzip_eq := forIn_list_punit_all (sizedFields.zip (reprCFields packed 0 minAlign suffix).1)
    (fun ((off, _), expOff) => off.bytes.toNat = expOff) hfor_offs
    (fun ((off, _), expOff) _ st hst => by
      dsimp only at hst
      cases hne : (off.bytes.toNat != expOff) with
      | true => simp [hne, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
      | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst
        exact ⟨hst.symm, Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)⟩)
  have hmap_offs : sizedFields.map (fun (off, _) => off.bytes.toNat) =
      (reprCFields packed 0 minAlign suffix).1 :=
    list_map_eq_of_zip_all hlen_offs hzip_eq
  exact ⟨suffix, hmapM, hmap_offs, hchk_al, hnone_sz, hsome_pk⟩

/-- Declarative inversion for `#[repr(C)]` (and `#[repr(C, packed(N))]` / `#[repr(C, align(N))]`)
    structs: preserves exact field types in declaration order, field offsets computed by
    `reprCFields`, head alignment, sized total size (`alignUp cursor expAlign`), and DST
    `packed_align`. -/
theorem AdtHasRepr.inv_struct_reprC {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c)
    (hty : r.ty = .Tuple sizedFields head unsizedField)
    (hC : reprOpts.reprAlgo = .C)
    (hnt : reprOpts.transparent = false) :
    let (packed, minAlign) := match reprOpts.alignModif with
      | none => (none, 1)
      | some (.Pack p) => (some p, 1)
      | some (.Align a) => (none, a)
    reprOpts.explicitDiscrType = none ∧
    sizedFields.map Prod.snd = (splitStructFields rFields).1.map (·.ty) ∧
    (∀ p, reprOpts.alignModif = some (.Pack p) → isValidReprAlign p = true) ∧
    (∀ a, reprOpts.alignModif = some (.Align a) → isValidReprAlign a = true) ∧
    ∃ fieldSAs : List (Nat × Nat),
      sizedFields.mapM (fun (_, fty) => sizedLayoutOf? T fty) = some fieldSAs ∧
      let (expOffs, cursor, expAlign) := reprCFields packed 0 minAlign fieldSAs
      sizedFields.map (fun (off, _) => off.bytes.toNat) = expOffs ∧
      head.align.bytes.toNat = expAlign ∧
      (unsizedField = none → head.«end».bytes.toNat = alignUp cursor expAlign) ∧
      (unsizedField.isSome → head.packed_align.map (·.bytes.toNat) = packed) := by
  have hmap_snd := inv_struct_map_snd h hty
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  rw [hty] at hk
  obtain ⟨_, _, hrepr⟩ := except_bind_ok hk
  unfold checkTupleRepr at hrepr
  cases hed : reprOpts.explicitDiscrType.isSome with
  | true => simp [hed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrepr
  | false =>
    have hed_none : reprOpts.explicitDiscrType = none := by
      cases hx : reprOpts.explicitDiscrType with
      | none => rfl
      | some _ => simp [hx] at hed
    simp only [hed, Bool.false_eq_true, ↓reduceIte, hnt, hC] at hrepr
    unfold checkTupleReprC at hrepr
    cases ham : reprOpts.alignModif with
    | none =>
      rw [ham] at hrepr; dsimp only at hrepr ⊢
      obtain ⟨_, hx, hbody⟩ := except_bind_ok hrepr
      simp only [pure, Except.pure, Except.ok.injEq] at hx
      subst hx
      obtain ⟨fieldSAs, hfsas, hrest⟩ := except_bind_ok hbody
      obtain ⟨u_offs, hfor_offs, hrest2⟩ := except_bind_ok hrest
      cases u_offs
      dsimp only at hrest2
      cases hchk_al : (head.align.bytes.toNat != (reprCFields none 0 1 fieldSAs).2.2) with
      | true => simp [hchk_al, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
      | false =>
        have hal_eq : head.align.bytes.toNat = (reprCFields none 0 1 fieldSAs).2.2 :=
          Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hchk_al)
        simp only [hchk_al, Bool.false_eq_true, ↓reduceIte] at hrest2
        refine ⟨hed_none, hmap_snd, (fun _ hc => nomatch hc), (fun _ hc => nomatch hc),
          checkTupleReprC_fields_body hfsas hfor_offs hal_eq ?_ ?_⟩
        · intro hun; subst hun
          dsimp only at hrest2
          cases hne : (head.«end».bytes.toNat != alignUp (reprCFields none 0 1 fieldSAs).2.1
              (reprCFields none 0 1 fieldSAs).2.2) with
          | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
          | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)
        · intro hus
          cases hus_eq : unsizedField with
          | none => simp [hus_eq] at hus
          | some uty =>
            rw [hus_eq] at hrest2; dsimp only at hrest2
            split at hrest2
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
            · cases hne : (head.packed_align.map (·.bytes.toNat) != none) with
              | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
              | false => exact beq_iff_eq.mp (eq_of_bne_false _ _ hne)
    | some m =>
      cases m with
      | Pack p =>
        rw [ham] at hrepr; dsimp only at hrepr ⊢
        cases hval : isValidReprAlign p with
        | false => simp [hval, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrepr
        | true =>
          simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrepr
          obtain ⟨_, hx, hbody⟩ := except_bind_ok hrepr
          simp only [pure, Except.pure, Except.ok.injEq] at hx
          subst hx
          obtain ⟨fieldSAs, hfsas, hrest⟩ := except_bind_ok hbody
          obtain ⟨u_offs, hfor_offs, hrest2⟩ := except_bind_ok hrest
          cases u_offs
          dsimp only at hrest2
          cases hchk_al : (head.align.bytes.toNat != (reprCFields (some p) 0 1 fieldSAs).2.2) with
          | true => simp [hchk_al, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
          | false =>
            have hal_eq : head.align.bytes.toNat = (reprCFields (some p) 0 1 fieldSAs).2.2 :=
              Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hchk_al)
            simp only [hchk_al, Bool.false_eq_true, ↓reduceIte] at hrest2
            refine ⟨hed_none, hmap_snd, (fun p' hp' => by cases hp'; exact hval), (fun _ hc => nomatch hc),
              checkTupleReprC_fields_body hfsas hfor_offs hal_eq ?_ ?_⟩
            · intro hun; subst hun
              dsimp only at hrest2
              cases hne : (head.«end».bytes.toNat != alignUp (reprCFields (some p) 0 1 fieldSAs).2.1
                  (reprCFields (some p) 0 1 fieldSAs).2.2) with
              | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
              | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)
            · intro hus
              cases hus_eq : unsizedField with
              | none => simp [hus_eq] at hus
              | some uty =>
                rw [hus_eq] at hrest2; dsimp only at hrest2
                split at hrest2
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
                · cases hne : (head.packed_align.map (·.bytes.toNat) != some p) with
                  | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
                  | false => exact beq_iff_eq.mp (eq_of_bne_false _ _ hne)
      | Align a =>
        rw [ham] at hrepr; dsimp only at hrepr ⊢
        cases hval : isValidReprAlign a with
        | false => simp [hval, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrepr
        | true =>
          simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrepr
          obtain ⟨_, hx, hbody⟩ := except_bind_ok hrepr
          simp only [pure, Except.pure, Except.ok.injEq] at hx
          subst hx
          obtain ⟨fieldSAs, hfsas, hrest⟩ := except_bind_ok hbody
          obtain ⟨u_offs, hfor_offs, hrest2⟩ := except_bind_ok hrest
          cases u_offs
          dsimp only at hrest2
          cases hchk_al : (head.align.bytes.toNat != (reprCFields none 0 a fieldSAs).2.2) with
          | true => simp [hchk_al, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
          | false =>
            have hal_eq : head.align.bytes.toNat = (reprCFields none 0 a fieldSAs).2.2 :=
              Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hchk_al)
            simp only [hchk_al, Bool.false_eq_true, ↓reduceIte] at hrest2
            refine ⟨hed_none, hmap_snd, (fun _ hc => nomatch hc), (fun a' ha' => by cases ha'; exact hval),
              checkTupleReprC_fields_body hfsas hfor_offs hal_eq ?_ ?_⟩
            · intro hun; subst hun
              dsimp only at hrest2
              cases hne : (head.«end».bytes.toNat != alignUp (reprCFields none 0 a fieldSAs).2.1
                  (reprCFields none 0 a fieldSAs).2.2) with
              | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
              | false => exact Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hne)
            · intro hus
              cases hus_eq : unsizedField with
              | none => simp [hus_eq] at hus
              | some uty =>
                rw [hus_eq] at hrest2; dsimp only at hrest2
                split at hrest2
                · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrest2
                · cases hne : (head.packed_align.map (·.bytes.toNat) != none) with
                  | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at hrest2
                  | false => exact beq_iff_eq.mp (eq_of_bne_false _ _ hne)

/-! ## 2. `repr(transparent)` Struct Layout Identity -/

/-- Declarative inversion for `#[repr(transparent)]` structs: guarantees exclusivity flags,
    exact field order preservation, all sized fields have sized layouts, and either:
    - sized struct with all 1-ZST fields (`size = 0, align = 1`),
    - sized struct with a unique non-1-ZST field at offset `0` whose size and align match the
      outer struct (`head.end = fsz, head.align = fal`), or
    - unsized DST struct with all-1-ZST head fields (`head.end = 0, head.align = 1,
      head.packed_align = none`). -/
theorem AdtHasRepr.inv_struct_transparent {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c)
    (hty : r.ty = .Tuple sizedFields head unsizedField)
    (htr : reprOpts.transparent = true) :
    reprOpts.reprAlgo = .Rust ∧
    reprOpts.alignModif = none ∧
    reprOpts.explicitDiscrType = none ∧
    sizedFields.map Prod.snd = (splitStructFields rFields).1.map (·.ty) ∧
    (∀ p ∈ sizedFields, ∃ fsz fal, p.2.layout? T = some (.Sized fsz fal)) ∧
    (unsizedField = none →
      ((∀ p ∈ sizedFields, ∃ fsz fal, p.2.layout? T = some (.Sized fsz fal) ∧
          fsz.bytes.toNat = 0 ∧ fal.bytes.toNat = 1) ∧
        head.«end» = Size.ZERO ∧ head.align = Align.ONE) ∨
      (∃ (i : Nat) (hi : i < sizedFields.length) (fsz : Size) (fal : Align),
        (sizedFields[i]'hi).1 = Size.ZERO ∧
        (sizedFields[i]'hi).2.layout? T = some (.Sized fsz fal) ∧
        ¬(fsz.bytes.toNat = 0 ∧ fal.bytes.toNat = 1) ∧
        head.«end» = fsz ∧ head.align = fal ∧
        (∀ (j : Nat) (hj : j < sizedFields.length), j ≠ i →
          ∃ zsz zal, (sizedFields[j]'hj).2.layout? T = some (.Sized zsz zal) ∧
            zsz.bytes.toNat = 0 ∧ zal.bytes.toNat = 1))) ∧
    (∀ uf, unsizedField = some uf →
      (∀ p ∈ sizedFields, ∃ fsz fal, p.2.layout? T = some (.Sized fsz fal) ∧
        fsz.bytes.toNat = 0 ∧ fal.bytes.toNat = 1) ∧
      head.«end» = Size.ZERO ∧ head.align = Align.ONE ∧ head.packed_align = none) := by
  have hmap_snd := inv_struct_map_snd h hty
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  rw [hty] at hk
  obtain ⟨_, _, hrepr⟩ := except_bind_ok hk
  unfold checkTupleRepr at hrepr
  cases hed : reprOpts.explicitDiscrType.isSome with
  | true => simp [hed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrepr
  | false =>
    simp only [hed, Bool.false_eq_true, ↓reduceIte, htr] at hrepr
    unfold checkTupleTransparent at hrepr
    obtain ⟨_, hexcl, hrest⟩ := except_bind_ok hrepr
    obtain ⟨halgo, ham, hed_none⟩ := checkTransparentExclusive_spec hexcl
    obtain ⟨nonZsts, hfor, hfin⟩ := except_bind_ok hrest
    obtain ⟨hall_lay, hnz_eq⟩ := forIn_transparent_nonZsts sizedFields [] nonZsts hfor
    rw [List.nil_append] at hnz_eq
    refine ⟨halgo, ham, hed_none, hmap_snd, hall_lay, ?_, ?_⟩
    · intro hun; subst hun
      dsimp only at hfin
      cases hnz_case : nonZsts with
      | nil =>
        rw [hnz_case] at hnz_eq hfin
        cases hchk : (head.«end».bytes.toNat != 0 || head.align.bytes.toNat != 1) with
        | true => simp [hchk, throw, throwThe, MonadExceptOf.throw] at hfin
        | false =>
          have hb := Bool.or_eq_false_iff.mp hchk
          have hend0 : head.«end» = Size.ZERO :=
            size_eq_zero_of_bytes_toNat (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb.1))
          have hal1 : head.align = Align.ONE :=
            align_eq_one_of_bytesNat (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb.2))
          left
          refine ⟨fun p hp => ?_, hend0, hal1⟩
          rcases p with ⟨off, fty⟩
          have hall_none := (filterMap_eq_nil_iff_all_none _ sizedFields).mp hnz_eq.symm (off, fty) hp
          obtain ⟨fsz, fal, hlay⟩ := hall_lay (off, fty) hp
          have hsa := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
          dsimp only at hall_none
          rw [hsa] at hall_none
          cases hcond : (fsz.bytesNat == 0 && fal.bytesNat == 1) with
          | false => simp [hcond] at hall_none
          | true =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact ⟨fsz, fal, hlay, hcond.1, hcond.2⟩
      | cons a0 tl0 =>
        cases tl0 with
        | cons _ _ =>
          rw [hnz_case] at hfin; simp [throw, throwThe, MonadExceptOf.throw] at hfin
        | nil =>
          rcases a0 with ⟨o0, sz0, al0⟩
          rw [hnz_case] at hnz_eq hfin
          cases hchk : (o0 != 0 || head.«end».bytes.toNat != sz0 || head.align.bytes.toNat != al0) with
          | true => simp [hchk, throw, throwThe, MonadExceptOf.throw] at hfin
          | false =>
            have hb := Bool.or_eq_false_iff.mp hchk
            have hb1 := Bool.or_eq_false_iff.mp hb.1
            have ho0 : o0 = 0 := Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb1.1)
            have hend_eq : head.«end».bytes.toNat = sz0 :=
              Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb1.2)
            have hal_eq : head.align.bytes.toNat = al0 :=
              Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb.2)
            obtain ⟨i, hi, hget, hrest_none⟩ := (filterMap_eq_singleton_iff _ sizedFields _).mp hnz_eq.symm
            obtain ⟨fsz, fal, hlay⟩ := hall_lay (sizedFields[i]'hi) (List.getElem_mem hi)
            have hsa := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
            have hget' : (match sizedLayoutOf? T (sizedFields[i]'hi).2 with
                | some (fsz, fal) => if !(fsz == 0 && fal == 1) then
                    some ((sizedFields[i]'hi).1.bytes.toNat, fsz, fal) else none
                | none => none) = some (o0, sz0, al0) := by
              simpa using hget
            rw [hsa] at hget'
            cases hcond : !(fsz.bytesNat == 0 && fal.bytesNat == 1) with
            | false => simp [hcond] at hget'
            | true =>
              simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hget'
              rcases hget' with ⟨hoff_eq, hsz_eq, hal_eq'⟩
              have hoff_z : (sizedFields[i]'hi).1 = Size.ZERO :=
                size_eq_zero_of_bytes_toNat (hoff_eq.trans ho0)
              have hend_fsz : head.«end» = fsz :=
                size_eq_of_bytes_toNat (by simpa [Size.bytes, Size.bytesNat] using hend_eq.trans hsz_eq.symm)
              have hal_fal : head.align = fal :=
                align_eq_of_bytesNat (hal_eq.trans hal_eq'.symm)
              have hnot_zst : ¬(fsz.bytes.toNat = 0 ∧ fal.bytes.toNat = 1) := by
                intro ⟨h1, h2⟩
                have h1' : fsz.bytesNat = 0 := h1
                have h2' : fal.bytesNat = 1 := h2
                simp [h1', h2'] at hcond
              right
              refine ⟨i, hi, fsz, fal, hoff_z, hlay, hnot_zst, hend_fsz, hal_fal, fun j hj hne => ?_⟩
              have hj_none := hrest_none j hj hne
              obtain ⟨zsz, zal, hlay_j⟩ := hall_lay (sizedFields[j]'hj) (List.getElem_mem hj)
              have hsa_j := sizedLayoutOf?_some_iff.mpr ⟨zsz, zal, hlay_j, rfl, rfl⟩
              have hj_none' : (match sizedLayoutOf? T (sizedFields[j]'hj).2 with
                  | some (fsz, fal) => if !(fsz == 0 && fal == 1) then
                      some ((sizedFields[j]'hj).1.bytes.toNat, fsz, fal) else none
                  | none => none) = none := by
                simpa using hj_none
              rw [hsa_j] at hj_none'
              cases hcond_j : (zsz.bytesNat == 0 && zal.bytesNat == 1) with
              | false => simp [hcond_j] at hj_none'
              | true =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond_j
                exact ⟨zsz, zal, hlay_j, hcond_j.1, hcond_j.2⟩
    · intro uf huf; subst huf
      dsimp only at hfin
      cases hchk : (!nonZsts.isEmpty || head.«end».bytes.toNat != 0 ||
          head.align.bytes.toNat != 1 || head.packed_align.isSome) with
      | true => simp [hchk, throw, throwThe, MonadExceptOf.throw] at hfin
      | false =>
        have hb := Bool.or_eq_false_iff.mp hchk
        have hb1 := Bool.or_eq_false_iff.mp hb.1
        have hb2 := Bool.or_eq_false_iff.mp hb1.1
        have hnz_nil : nonZsts = [] := List.isEmpty_iff.mp (by simpa using hb2.1)
        rw [hnz_nil] at hnz_eq
        have hend0 : head.«end» = Size.ZERO :=
          size_eq_zero_of_bytes_toNat (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb2.2))
        have hal1 : head.align = Align.ONE :=
          align_eq_one_of_bytesNat (Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb1.2))
        have hpk_none : head.packed_align = none := by
          cases hp : head.packed_align with
          | none => rfl
          | some _ => simp [hp] at hb
        refine ⟨fun p hp => ?_, hend0, hal1, hpk_none⟩
        rcases p with ⟨off, fty⟩
        have hall_none := (filterMap_eq_nil_iff_all_none _ sizedFields).mp hnz_eq.symm (off, fty) hp
        obtain ⟨fsz, fal, hlay⟩ := hall_lay (off, fty) hp
        have hsa := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
        dsimp only at hall_none
        rw [hsa] at hall_none
        cases hcond : (fsz.bytesNat == 0 && fal.bytesNat == 1) with
        | false => simp [hcond] at hall_none
        | true =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact ⟨fsz, fal, hlay, hcond.1, hcond.2⟩

/-! ## 3. `repr(packed(N))` Alignment Bound -/

/-- Declarative inversion for `#[repr(packed(N))]` (and `#[repr(C, packed(N))]`) structs:
    guarantees `isValidReprAlign N`, caps outer alignment by `N` (`head.align.bytes.toNat ≤ N`),
    enforces effective per-field alignment `min N fal` on both `head.align` and field offsets,
    and preserves `head.packed_align = some N` for DST structs. -/
theorem AdtHasRepr.inv_struct_packed {T : Type} [Target T] {prog : Program}
    {rFields : List ResolvedTy} {reprOpts : ReprOptions}
    {isUnsafeCell isPhantomPinned isUnit : Bool} {r : ResolvedTy} {c p : Nat}
    {sizedFields : List (Offset × Ty)} {head : TupleHeadLayout} {unsizedField : Option Ty}
    (h : AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r c)
    (hty : r.ty = .Tuple sizedFields head unsizedField)
    (hpack : reprOpts.alignModif = some (.Pack p))
    (hnsimd : reprOpts.reprAlgo ≠ .Simd) :
    reprOpts.transparent = false ∧
    reprOpts.explicitDiscrType = none ∧
    isValidReprAlign p = true ∧
    head.align.bytes.toNat ≤ p ∧
    (∀ off fty, (off, fty) ∈ sizedFields →
      ∃ fsz fal, fty.layout? T = some (.Sized fsz fal) ∧
        min p fal.bytesNat ≤ head.align.bytes.toNat ∧
        min p fal.bytesNat ∣ off.bytes.toNat) ∧
    (∀ uty, unsizedField = some uty → head.packed_align.map (·.bytes.toNat) = some p) := by
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  rw [hty] at hk
  obtain ⟨_, _, hrepr⟩ := except_bind_ok hk
  unfold checkTupleRepr at hrepr
  cases hed : reprOpts.explicitDiscrType.isSome with
  | true => simp [hed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrepr
  | false =>
    have hed_none : reprOpts.explicitDiscrType = none := by
      cases hx : reprOpts.explicitDiscrType with
      | none => rfl
      | some _ => simp [hx] at hed
    simp only [hed, Bool.false_eq_true, ↓reduceIte] at hrepr
    cases htr : reprOpts.transparent with
    | true =>
      simp only [htr, ↓reduceIte] at hrepr
      unfold checkTupleTransparent at hrepr
      obtain ⟨_, hexcl, _⟩ := except_bind_ok hrepr
      have hnone := (checkTransparentExclusive_spec hexcl).2.1
      rw [hpack] at hnone; cases hnone
    | false =>
      simp only [htr, Bool.false_eq_true, ↓reduceIte] at hrepr
      cases halgo : reprOpts.reprAlgo with
      | Simd => exact absurd halgo hnsimd
      | Rust =>
        simp only [halgo, hpack] at hrepr
        have hpk_ok : checkTuplePacked T p sizedFields head unsizedField = .ok () := by
          cases hc : checkTuplePacked T p sizedFields head unsizedField with
          | error e => simp [hc, bind, Except.bind] at hrepr
          | ok u => cases u; rfl
        unfold checkTuplePacked at hpk_ok
        cases hval : isValidReprAlign p with
        | false => simp [hval, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpk_ok
        | true =>
          simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpk_ok
          cases hgt : decide (head.align.bytes.toNat > p) with
          | true =>
            have hgt' : head.align.bytes.toNat > p := of_decide_eq_true hgt
            simp [hgt', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpk_ok
          | false =>
            have hngt : ¬(head.align.bytes.toNat > p) := of_decide_eq_false hgt
            have hle_p : head.align.bytes.toNat ≤ p := by omega
            simp only [hngt, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hpk_ok
            obtain ⟨placed, hfor1, hrest⟩ := except_bind_ok hpk_ok
            have hfields := forIn_packed_all p head.align.bytes.toNat _ sizedFields [] placed hfor1
            refine ⟨rfl, hed_none, rfl, hle_p, fun off fty hmem => hfields (off, fty) hmem, fun uty hut => ?_⟩
            subst hut
            obtain ⟨_, _, htail⟩ := except_bind_ok hrest
            dsimp only at htail
            split at htail
            · simp [throw, throwThe, MonadExceptOf.throw] at htail
            · cases hne : (head.packed_align.map (·.bytes.toNat) != some p) with
              | true => simp [hne, throw, throwThe, MonadExceptOf.throw] at htail
              | false => exact beq_iff_eq.mp (eq_of_bne_false _ _ hne)
      | C =>
        have hinvC := AdtHasRepr.inv_struct_reprC h hty halgo htr
        rw [hpack] at hinvC
        dsimp only at hinvC
        obtain ⟨_, _, hpk_val, _, fieldSAs, hmapM, hmap_offs, hal_eq, _, hpk_dst⟩ := hinvC
        have hval := hpk_val p rfl
        have hp_pos : 0 < p := by
          unfold isValidReprAlign at hval
          exact isPow2Nat_pos (Bool.and_eq_true _ _ ▸ hval).1
        have hlen_sa := mapM_sizedLayoutOf_length hmapM
        have hsas_pos : ∀ q ∈ fieldSAs, 0 < q.2 := by
          intro q hq
          rw [List.mem_iff_getElem] at hq
          obtain ⟨i, hi, rfl⟩ := hq
          have hall := mapM_sizedLayoutOf_forall hmapM (sizedFields[i]'(by omega)) (List.getElem_mem _)
          obtain ⟨fsz, fal, hlay⟩ := hall
          have hsi := mapM_sizedLayoutOf_getElem hmapM i (by omega) hi
          have hsa' := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
          rw [hsi, Option.some.injEq] at hsa'
          rw [hsa']; exact align_bytesNat_pos fal
        have hrc := reprCFields_packed_bounds p 0 fieldSAs hp_pos hsas_pos
        dsimp only at hrc
        obtain ⟨hlen_offs, _, hle_p, hfa_rc⟩ := hrc
        rw [← hal_eq] at hle_p
        refine ⟨rfl, hed_none, hval, hle_p, ?_, fun uty hut => ?_⟩
        · intro off fty hmem
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨i, hi, heq_i⟩ := hmem
          have hall := mapM_sizedLayoutOf_forall hmapM (sizedFields[i]'hi) (List.getElem_mem hi)
          obtain ⟨fsz, fal, hlay⟩ := hall
          have hsi := mapM_sizedLayoutOf_getElem hmapM i hi (by omega)
          have hsa' := sizedLayoutOf?_some_iff.mpr ⟨fsz, fal, hlay, rfl, rfl⟩
          rw [hsi, Option.some.injEq] at hsa'
          have hrc_i := hfa_rc i (by omega) (by omega)
          rw [hsa'] at hrc_i
          have hoff_eq : (sizedFields[i]'hi).1.bytes.toNat =
              (reprCFields (some p) 0 1 fieldSAs).1[i]'(by omega) := by
            have h0 := congrArg (fun xs => xs[i]?) hmap_offs
            rw [List.getElem?_map, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem (by omega : i < (reprCFields (some p) 0 1 fieldSAs).1.length)] at h0
            exact Option.some.inj (by simpa using h0)
          have hfty_eq : (sizedFields[i]'hi).2 = fty := by rw [heq_i]
          have hoff_eq' : (sizedFields[i]'hi).1 = off := by rw [heq_i]
          rw [← hfty_eq]
          refine ⟨fsz, fal, hlay, ?_, ?_⟩
          · rw [hal_eq]; exact hrc_i.1
          · rw [← hoff_eq', hoff_eq]; exact Nat.dvd_of_mod_eq_zero hrc_i.2
        · subst hut
          exact hpk_dst Option.isSome_some

/-! ## 4. NPO (Null-Pointer Optimization) Niche Enum Tag Encoding -/

/-- Declarative unpacking of `findNpoEnumPair?` returning the two variants' structural
    witnesses (`uFs` all layout-inhabited 1-ZSTs, `pFs` layout-inhabited with a unique
    non-1-ZST field `fMain` carrying a zero niche disjoint from `UnsafeCell`s). -/
theorem findNpoEnumPair?_spec {T : Type} [Target T]
    {variants : List (Int × List ResolvedTy)}
    {uDisc : Int} {uFs : List ResolvedTy} {pDisc : Int} {pFs : List ResolvedTy}
    {nOff : Nat} {nIntTy : IntType} {pSz pAl : Nat}
    (h : findNpoEnumPair? T variants = some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, pSz, pAl)) :
    (variants = [(uDisc, uFs), (pDisc, pFs)] ∨ variants = [(pDisc, pFs), (uDisc, uFs)]) ∧
    (∀ sf ∈ uFs, tyLayoutInhabited sf.ty = true ∧ sizedLayoutOf? T sf.ty = some (0, 1)) ∧
    (∀ sf ∈ pFs, tyLayoutInhabited sf.ty = true) ∧
    (∃ fMain ∈ pFs, ∃ cells,
      pFs.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) = [fMain] ∧
      zeroNicheOf? T fMain.ty = some (nOff, nIntTy, pSz, pAl) ∧
      fMain.pointee.unsafe_cells = .Sized cells ∧
      sizedLayoutOf? T fMain.ty ≠ some (0, 1) ∧
      (∀ cOff cSz, (cOff, cSz) ∈ cells →
        ¬(cSz.bytes.toNat > 0 ∧
          nOff < cOff.bytes.toNat + cSz.bytes.toNat ∧
          cOff.bytes.toNat < nOff + nIntTy.size.bytes.toNat))) := by
  unfold findNpoEnumPair? at h
  dsimp only at h
  have checkPair_spec : ∀ dA fsA dB fsB,
      (if fsA.all (fun sf => tyLayoutInhabited sf.ty && (sizedLayoutOf? T sf.ty == some (0, 1))) &&
          fsB.all (fun sf => tyLayoutInhabited sf.ty) then
        match fsB.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) with
        | [fMain] =>
          match zeroNicheOf? T fMain.ty, fMain.pointee.unsafe_cells with
          | some (nOff0, nIntTy0, pSz0, pAl0), .Sized cells =>
            let nSz := nIntTy0.size.bytes.toNat
            let overlapsCell := cells.any fun (cOff, cSz) =>
              let cs := cOff.bytes.toNat
              let cl := cSz.bytes.toNat
              cl > 0 && nOff0 < cs + cl && cs < nOff0 + nSz
            if overlapsCell then none
            else some (dA, fsA, dB, fsB, nOff0, nIntTy0, pSz0, pAl0)
          | _, _ => none
        | _ => none
      else none) = some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, pSz, pAl) →
      dA = uDisc ∧ fsA = uFs ∧ dB = pDisc ∧ fsB = pFs ∧
      (∀ sf ∈ uFs, tyLayoutInhabited sf.ty = true ∧ sizedLayoutOf? T sf.ty = some (0, 1)) ∧
      (∀ sf ∈ pFs, tyLayoutInhabited sf.ty = true) ∧
      (∃ fMain ∈ pFs, ∃ cells,
        pFs.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) = [fMain] ∧
        zeroNicheOf? T fMain.ty = some (nOff, nIntTy, pSz, pAl) ∧
        fMain.pointee.unsafe_cells = .Sized cells ∧
        sizedLayoutOf? T fMain.ty ≠ some (0, 1) ∧
        (∀ cOff cSz, (cOff, cSz) ∈ cells →
          ¬(cSz.bytes.toNat > 0 ∧
            nOff < cOff.bytes.toNat + cSz.bytes.toNat ∧
            cOff.bytes.toNat < nOff + nIntTy.size.bytes.toNat))) := by
    intro dA fsA dB fsB hp
    split at hp
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true] at hcond
      rcases hcond with ⟨hu, hp_inh⟩
      cases hf : fsB.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) with
      | nil => simp [hf] at hp
      | cons fMain rest =>
        cases rest with
        | cons _ _ => simp [hf] at hp
        | nil =>
          rw [hf] at hp
          dsimp only at hp
          cases hzn : zeroNicheOf? T fMain.ty with
          | none => simp [hzn] at hp
          | some p0 =>
            rcases p0 with ⟨nOff0, nIntTy0, pSz0, pAl0⟩
            cases huc : fMain.pointee.unsafe_cells with
            | Slice _ | TraitObject | Tuple _ _ => simp [hzn, huc] at hp
            | Sized cells =>
              simp only [hzn, huc] at hp
              split at hp
              · simp at hp
              · rename_i hno_ov
                simp only [Option.some.injEq, Prod.mk.injEq] at hp
                rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                have hfMain_mem : fMain ∈ fsB := by
                  have hm : fMain ∈ fsB.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) := by
                    rw [hf]; exact List.Mem.head _
                  exact (List.mem_filter.mp hm).1
                have hfMain_nz : sizedLayoutOf? T fMain.ty ≠ some (0, 1) := by
                  have hm : fMain ∈ fsB.filter (fun sf => !(sizedLayoutOf? T sf.ty == some (0, 1))) := by
                    rw [hf]; exact List.Mem.head _
                  have hpred := (List.mem_filter.mp hm).2
                  intro heq
                  simp [heq] at hpred
                have hdisj : ∀ cOff cSz, (cOff, cSz) ∈ cells →
                    ¬(cSz.bytes.toNat > 0 ∧
                      nOff0 < cOff.bytes.toNat + cSz.bytes.toNat ∧
                      cOff.bytes.toNat < nOff0 + nIntTy0.size.bytes.toNat) := by
                  intro cOff cSz hmem hov
                  apply hno_ov
                  rw [List.any_eq_true]
                  refine ⟨(cOff, cSz), hmem, ?_⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨hov.1, hov.2.1⟩, hov.2.2⟩
                refine ⟨rfl, rfl, rfl, rfl, fun sf hsf => ?_, hp_inh,
                  fMain, hfMain_mem, cells, hf, hzn, huc, hfMain_nz, hdisj⟩
                have h1 := hu sf hsf
                exact ⟨h1.1, beq_iff_eq.mp h1.2⟩
    · simp at hp
  have option_orElse_eq_some : ∀ {α : Type} (a : Option α) (b : Unit → Option α) (x : α),
      (Option.orElse a b) = some x → a = some x ∨ (a = none ∧ b () = some x) := by
    intro α a b x hor
    cases a with
    | some v =>
      left
      simp only [Option.orElse] at hor
      exact hor
    | none =>
      right
      refine ⟨rfl, ?_⟩
      simp only [Option.orElse] at hor
      exact hor
  cases variants with
  | nil => simp at h
  | cons p0 tl =>
    cases tl with
    | nil => simp at h
    | cons p1 tl2 =>
      cases tl2 with
      | cons _ _ => simp at h
      | nil =>
        rcases p0 with ⟨d0, fs0⟩
        rcases p1 with ⟨d1, fs1⟩
        dsimp only at h
        simp only [HOrElse.hOrElse, OrElse.orElse] at h
        rcases option_orElse_eq_some _ _ _ h with h01 | ⟨_, h10⟩
        · obtain ⟨rfl, rfl, rfl, rfl, hu, hp, hfm⟩ := checkPair_spec d0 fs0 d1 fs1 h01
          exact ⟨Or.inl rfl, hu, hp, hfm⟩
        · obtain ⟨rfl, rfl, rfl, rfl, hu, hp, hfm⟩ := checkPair_spec d1 fs1 d0 fs0 h10
          exact ⟨Or.inr rfl, hu, hp, hfm⟩

private theorem strip_inhab_guard {c : Bool} {k : Except String Unit}
    (h : (if (!c) = true then do throw "enum discriminator can reach an uninhabited variant"; k else k) = .ok ()) :
    k = .ok () := by
  cases c with
  | false => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | true => exact h

/-- Declarative inversion for Null-Pointer-Optimization (NPO) 2-variant `#[repr(Rust)]` enums:
    preserves exact outer size/align (`pSz`, `pAl`), distinctness `uDisc ≠ pDisc`, variant
    membership, and exact `tagger` niche encodings (`pVar.tagger.entries = []` for the payload
    variant and `uVar.tagger.entries = [(⟨nOff⟩, (tagTy, 0))]` with `tagTy.size = nIntTy.size`
    for the unit variant). -/
theorem AdtHasRepr.inv_enum_npo {T : Type} [Target T] {prog : Program}
    {rVariants : List (Int × List ResolvedTy)} {reprOpts : ReprOptions}
    {isPhantomPinned : Bool} {expDisc? : Option IntType} {r : ResolvedTy} {c : Nat}
    {vmap : SpecMap Int Variant} {discTy : IntType} {disc : Discriminator}
    {size : Size} {align : Align}
    {uDisc : Int} {uFs : List ResolvedTy} {pDisc : Int} {pFs : List ResolvedTy}
    {nOff : Nat} {nIntTy : IntType} {pSz pAl : Nat}
    (h : AdtHasRepr T prog (.enum rVariants reprOpts isPhantomPinned expDisc?) r c)
    (hty : r.ty = .Enum vmap discTy disc size align)
    (htr : reprOpts.transparent = false)
    (halgo : reprOpts.reprAlgo = .Rust)
    (ham : reprOpts.alignModif = none)
    (hed : reprOpts.explicitDiscrType = none)
    (hnpo : findNpoEnumPair? T rVariants = some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, pSz, pAl)) :
    uDisc ≠ pDisc ∧
    size.bytes.toNat = pSz ∧
    align.bytes.toNat = pAl ∧
    (uDisc, uFs) ∈ rVariants ∧
    (pDisc, pFs) ∈ rVariants ∧
    ∃ uVar pVar,
      vmap.get uDisc = some uVar ∧
      vmap.get pDisc = some pVar ∧
      pVar.tagger.entries = [] ∧
      ∃ tagTy,
        uVar.tagger.entries = [(⟨nOff⟩, (tagTy, 0))] ∧
        tagTy.size = nIntTy.size := by
  have hnpo_spec := findNpoEnumPair?_spec hnpo
  have hrVars_shape := hnpo_spec.1
  have hu_mem : (uDisc, uFs) ∈ rVariants := by
    rcases hrVars_shape with heq | heq <;> rw [heq] <;> simp
  have hp_mem : (pDisc, pFs) ∈ rVariants := by
    rcases hrVars_shape with heq | heq <;> rw [heq] <;> simp
  have hk := h.kind_ok
  unfold checkAdtKindHasRepr at hk
  rw [hty] at hk
  unfold checkEnumRepr at hk
  cases hlen : (vmap.entries.length != rVariants.length) with
  | true => simp [hlen, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hk
  | false =>
    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hk
    obtain ⟨matchedVars, hfor, hrest⟩ := except_bind_ok hk
    have hvars : ∀ (vs : List (Int × List ResolvedTy))
        (f : (Int × List ResolvedTy) →
          List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) →
          Except String (ForInStep (List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout))))
        (acc0 res : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout)),
        forIn (m := Except String) vs acc0 f = .ok res →
        (∀ x acc st, f x acc = .ok st →
          ∃ var vSized vHead, vmap.get x.1 = some var ∧
            st = .yield (acc ++ [(x.1, x.2, var, vSized, vHead)])) →
        ∃ suffix, res = acc0 ++ suffix ∧ suffix.length = vs.length ∧
          ∀ x ∈ suffix, vmap.get x.1 = some x.2.2.1 := by
      intro vs f
      induction vs with
      | nil =>
        intro acc0 res hfor_vs _
        simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor_vs
        subst hfor_vs
        exact ⟨[], by simp, rfl, fun _ hx => by cases hx⟩
      | cons hd tl ih =>
        intro acc0 res hfor_vs hf
        simp only [List.forIn_cons, bind, Except.bind] at hfor_vs
        cases hhd : f hd acc0 with
        | error e => simp [hhd] at hfor_vs
        | ok st =>
          obtain ⟨var, vSized, vHead, hget, rfl⟩ := hf hd acc0 st hhd
          simp only [hhd] at hfor_vs
          obtain ⟨suffix, hres, hslen, hmem⟩ := ih (acc0 ++ [(hd.1, hd.2, var, vSized, vHead)]) res hfor_vs hf
          refine ⟨(hd.1, hd.2, var, vSized, vHead) :: suffix,
            by rw [hres, List.append_assoc]; rfl, by simp [hslen], fun x hx => ?_⟩
          cases hx with
          | head => exact hget
          | tail _ htl_mem => exact hmem x htl_mem
    obtain ⟨suffix, hmat_eq, hmat_len, hmat_get⟩ := hvars rVariants _ [] matchedVars hfor (fun x acc st hst => by
      cases hget : vmap.get x.1 with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
      | some var =>
        rw [hget] at hst; dsimp only at hst
        cases hvt : var.ty with
        | Tuple vSized vHead unsized =>
          cases unsized with
          | some _ => simp [hvt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst
          | none =>
            rw [hvt] at hst
            obtain ⟨_, _, hrem⟩ := except_bind_ok hst
            split at hrem
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hrem
            · simp only [pure, Except.pure, Except.ok.injEq] at hrem
              exact ⟨var, vSized, vHead, rfl, hrem.symm⟩
        | _ => simp [hvt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hst)
    rw [List.nil_append] at hmat_eq
    subst matchedVars
    have hm_len2 : suffix.length = 2 := by
      rcases hrVars_shape with heq | heq <;> simp [hmat_len, heq]
    cases suffix with
    | nil => simp at hm_len2
    | cons m0 tl1 =>
      cases tl1 with
      | nil => simp at hm_len2
      | cons m1 tl2 =>
        cases tl2 with
        | cons _ _ => simp at hm_len2
        | nil =>
          have hrest := strip_inhab_guard hrest
          simp only [htr, Bool.false_eq_true, ↓reduceIte, ham, hed, halgo] at hrest
          obtain ⟨minAl, hmin, hbody⟩ := except_bind_ok hrest
          simp only [pure, Except.pure, Except.ok.injEq] at hmin
          subst minAl
          cases hlt : decide (align.bytes.toNat < 1) with
          | true =>
            have hlt' := of_decide_eq_true hlt
            simp [hlt', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hbody
          | false =>
            have hle' := of_decide_eq_false hlt
            simp only [hle', ↓reduceIte] at hbody
            cases hed_exp : expDisc?
            all_goals rw [hed_exp] at hbody
            rotate_left 1
            dsimp only at hbody
            split at hbody
            · simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
            all_goals
              obtain ⟨_, _, hnpo_blk⟩ := except_bind_ok hbody
              simp only [Option.isNone_none, ↓reduceIte, hnpo] at hnpo_blk
              cases hsz_al : (size.bytes.toNat != pSz || align.bytes.toNat != pAl) with
              | true => simp [hsz_al, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hnpo_blk
              | false =>
                have hb_sa := Bool.or_eq_false_iff.mp hsz_al
                have hsz_eq : size.bytes.toNat = pSz :=
                  Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb_sa.1)
                have hal_eq : align.bytes.toNat = pAl :=
                  Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb_sa.2)
                simp only [hsz_al, Bool.false_eq_true, ↓reduceIte] at hnpo_blk
                cases hfind_u : ([m0, m1] : List _).find? (·.1 == uDisc) with
                | none => simp [hfind_u, throw, throwThe, MonadExceptOf.throw] at hnpo_blk
                | some mu =>
                  rcases mu with ⟨uD', uF', uVar, uSized', uHead'⟩
                  rw [hfind_u] at hnpo_blk; dsimp only at hnpo_blk
                  have hu_mem_m := List.mem_of_find?_eq_some hfind_u
                  have hu_pred := List.find?_some hfind_u
                  dsimp only at hu_pred
                  have hu_d_eq : uD' = uDisc := beq_iff_eq.mp hu_pred
                  have hu_get : vmap.get uDisc = some uVar := by
                    rw [← hu_d_eq]; exact hmat_get _ hu_mem_m
                  cases hfind_p : ([m0, m1] : List _).find? (·.1 == pDisc) with
                  | none => simp [hfind_p, throw, throwThe, MonadExceptOf.throw] at hnpo_blk
                  | some mp =>
                    rcases mp with ⟨pD', pF', pVar, pSized', pHead'⟩
                    rw [hfind_p] at hnpo_blk; dsimp only at hnpo_blk
                    have hp_mem_m := List.mem_of_find?_eq_some hfind_p
                    have hp_pred := List.find?_some hfind_p
                    dsimp only at hp_pred
                    have hp_d_eq : pD' = pDisc := beq_iff_eq.mp hp_pred
                    have hp_get : vmap.get pDisc = some pVar := by
                      rw [← hp_d_eq]; exact hmat_get _ hp_mem_m
                    cases hemp_p : pVar.tagger.entries.isEmpty with
                    | false => simp [hemp_p, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hnpo_blk
                    | true =>
                      have hp_nil : pVar.tagger.entries = [] := List.isEmpty_iff.mp hemp_p
                      simp only [hemp_p, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnpo_blk
                      cases hent_u : uVar.tagger.entries with
                      | nil => simp [hent_u, throw, throwThe, MonadExceptOf.throw] at hnpo_blk
                      | cons e0 rest_u =>
                        cases rest_u with
                        | cons _ _ => simp [hent_u, throw, throwThe, MonadExceptOf.throw] at hnpo_blk
                        | nil =>
                          rcases e0 with ⟨off, ⟨tagTy, val⟩⟩
                          rw [hent_u] at hnpo_blk; dsimp only at hnpo_blk
                          cases hchk_u : (off.bytes.toNat != nOff || tagTy.size != nIntTy.size || val != 0) with
                          | true => simp [hchk_u, throw, throwThe, MonadExceptOf.throw] at hnpo_blk
                          | false =>
                            have hb_u := Bool.or_eq_false_iff.mp hchk_u
                            have hb_u1 := Bool.or_eq_false_iff.mp hb_u.1
                            have hoff_eq : off = ⟨nOff⟩ :=
                              size_eq_of_bytes_toNat (by
                                simpa [Size.bytes] using Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb_u1.1))
                            have hts_eq : tagTy.size = nIntTy.size :=
                              size_eq_of_bytes_toNat (by
                                simpa [Size.bytes] using Nat.eq_of_beq_eq_true (eq_of_bne_false _ _ hb_u1.2))
                            have hval_eq : val = 0 := beq_iff_eq.mp (eq_of_bne_false _ _ hb_u.2)
                            subst hoff_eq; subst hval_eq
                            have hne_disc : uDisc ≠ pDisc := by
                              intro heq; subst heq
                              rw [hu_get, Option.some.injEq] at hp_get; subst hp_get
                              rw [hp_nil] at hent_u; cases hent_u
                            exact ⟨hne_disc, hsz_eq, hal_eq, hu_mem, hp_mem,
                              uVar, pVar, hu_get, hp_get, hp_nil, tagTy, hent_u, hts_eq⟩

end LLBC.Poly
