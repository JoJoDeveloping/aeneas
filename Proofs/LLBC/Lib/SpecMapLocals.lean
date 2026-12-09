/-
  Public `SpecMap` + `LocalName` Sorted-Map Toolkit (`LLBC/Lib/SpecMapLocals.lean`).

  Centralizes the `SpecMap` algebraic, lookup, sortedness, extensionality, and `List.Perm`
  lemmas as well as the public `Std.{OrientedOrd,TransOrd,LawfulEqOrd} LocalName` instances,
  building on `Proofs.LLBC.IrisExt.StorageLiveReuse`.

  Provides:
  1. Public `Std.OrientedOrd`, `Std.TransOrd`, and `Std.LawfulEqOrd` instances for `LocalName`.
  2. Basic unfolding helpers (`specMap_get_{nil,cons}`, `specMap_remove_{nil,cons}`,
     `specMap_insertOnly_{nil,cons}`, `specMap_entries_mem_of_get_some`).
  3. Sorted removal & `StorageLive; StorageDead` round-trip (`specMap_remove_of_sorted_get_some`,
     `specMap_insertOnly_remove_of_get_none`, `specMap_insertOnly_remove_snd_of_get_none`,
     `specMap_get_remove_self_of_sorted`).
  4. Sorted-map extensionality (`specMap_eq_of_sorted_get`) and algebraic corollaries
     (`specMap_insertOnly_comm_of_sorted`, `specMap_insertOnly_idem_of_sorted`,
     `specMap_remove_insertOnly_of_ne_of_sorted`, `specMap_remove_comm_of_sorted`).
  5. Function-entry `List.Perm` + `specMapSorted` lookup and `Nodup` lemmas
     (`specMap_get_of_sorted_mem`, `specMap_get_none_of_not_mem`, `specMap_get_of_perm_sorted`,
     `specMap_get_none_of_perm_not_mem`, `specMap_nodup_keys_of_sorted`,
     `specMap_mem_iff_get_some_of_sorted`, `specMap_get_none_iff_not_mem`,
     `specMap_perm_insertOnly_of_get_none`, `specMap_perm_remove_of_sorted_get_some`).
-/
import Proofs.LLBC.IrisExt.StorageLiveReuse

namespace LLBC.IrisExt

open Specr MiniRust

section LocalNameOrd

private theorem ord_then_eq_loc (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_loc, ord_then_eq_loc]
    exact Std.OrientedOrd.eq_swap

instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_loc] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_loc]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_loc] at h
    congr 1
    exact Std.LawfulEqOrd.eq_of_compare h

end LocalNameOrd

section Unfolding

theorem specMap_get_nil {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).get k = none := rfl

theorem specMap_get_cons {K V : Type} [Ord K] (ek : K) (ev : V)
    (tl : List (K × V)) (k : K) :
    (SpecMap.mk ((ek, ev) :: tl)).get k =
      if compare ek k == .eq then some ev else (SpecMap.mk tl).get k := by
  simp only [SpecMap.get, List.find?]
  cases compare ek k == .eq <;> rfl

theorem specMap_remove_nil {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).remove k = (none, ⟨[]⟩) := rfl

theorem specMap_remove_cons {K V : Type} [Ord K] (k : K)
    (ek : K) (ev : V) (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt =>
        let res := (SpecMap.mk tl).remove k
        (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove
  dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

theorem specMap_insertOnly_nil {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

theorem specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
    (ek : K) (ev : V) (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert
  dsimp only
  conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

theorem specMap_entries_mem_of_get_some {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} (hget : m.get k = some v) :
    (k, v) ∈ m.entries := by
  cases m with | mk entries =>
  induction entries with
  | nil => simp [SpecMap.get, List.find?] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_get_cons] at hget
    by_cases he : (compare ek k == .eq) = true
    · simp only [he, ↓reduceIte] at hget
      injection hget with hveq
      subst hveq
      have heq := Std.LawfulEqOrd.eq_of_compare (beq_iff_eq.mp he)
      subst heq
      exact List.mem_cons_self ..
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hget
      exact List.mem_cons_of_mem _ (ih hget)

end Unfolding

section RemovalAndRoundTrip

theorem specMap_remove_of_sorted_get_some {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V)
    (hs : specMapSorted m) (hget : m.get k = some v) :
    ∃ m', m.remove k = (some v, m') ∧ specMapSorted m' ∧
      m'.get k = none ∧ (∀ k', k' ≠ k → m'.get k' = m.get k') := by
  cases m with | mk entries =>
  induction entries with
  | nil => simp [SpecMap.get, List.find?] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have h1 := List.pairwise_cons.mp hs
    rw [specMap_get_cons] at hget
    cases hcmp : compare k ek with
    | lt =>
      have hgt : compare ek k = .gt := by
        rw [Std.OrientedOrd.eq_swap (a := ek) (b := k), hcmp]; rfl
      have hne : (compare ek k == .eq) = false := by simp [hgt]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      have hlt := h1.1 (k, v) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl) hget)
      simp [hgt] at hlt
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      have hself : (compare k k == .eq) = true := by simp [Std.ReflOrd.compare_self]
      simp only [hself, ↓reduceIte] at hget
      injection hget with hveq; subst hveq
      have hnone : (SpecMap.mk tl).get k = none := by
        cases hgt_tl : (SpecMap.mk tl).get k with
        | none => rfl
        | some w =>
          have hlt := h1.1 (k, w) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl) hgt_tl)
          simp [Std.ReflOrd.compare_self] at hlt
      refine ⟨SpecMap.mk tl, ?_, h1.2, hnone, ?_⟩
      · rw [specMap_remove_cons, Std.ReflOrd.compare_self]
      · intro k' hk'ne
        have hncmp : (compare k k' == .eq) = false := by
          cases hc : compare k k' <;> simp
          exact absurd (Std.LawfulEqOrd.eq_of_compare hc) hk'ne.symm
        rw [specMap_get_cons]; simp [hncmp]
    | gt =>
      have hlt : compare ek k = .lt := by
        rw [Std.OrientedOrd.eq_swap (a := ek) (b := k), hcmp]; rfl
      have hne : (compare ek k == .eq) = false := by simp [hlt]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      obtain ⟨tl', hrem', hs', hnone', hget'⟩ := ih h1.2 hget
      have hrem_full : (SpecMap.mk ((ek, ev) :: tl)).remove k =
          (some v, SpecMap.mk ((ek, ev) :: tl'.entries)) := by
        rw [specMap_remove_cons, hcmp]; dsimp only; rw [hrem']
      have hs_full : specMapSorted (SpecMap.mk ((ek, ev) :: tl'.entries)) := by
        have hs_rem := specMapSorted_remove (SpecMap.mk ((ek, ev) :: tl)) k hs
        rwa [hrem_full] at hs_rem
      refine ⟨SpecMap.mk ((ek, ev) :: tl'.entries), hrem_full, hs_full, ?_, ?_⟩
      · rw [specMap_get_cons]; simp [hne, hnone']
      · intro k' hk'ne
        rw [specMap_get_cons, specMap_get_cons]
        cases compare ek k' == .eq <;> simp [hget' k' hk'ne]

theorem specMap_get_remove_self_of_sorted {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (hs : specMapSorted m) :
    (m.remove k).2.get k = none := by
  cases hget : m.get k with
  | none =>
    rw [specMap_remove_none_of_get_none m k hget]
    exact hget
  | some v =>
    obtain ⟨m', hrem, _, hnone, _⟩ := specMap_remove_of_sorted_get_some m k v hs hget
    rw [hrem]
    exact hnone

theorem specMap_insertOnly_remove_of_get_none {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hget : m.get k = none) :
    (m.insertOnly k v).remove k = (some v, m) := by
  have hmk : ∀ x : SpecMap K V, x = ⟨x.entries⟩ := fun ⟨_⟩ => rfl
  rcases m with ⟨xs⟩
  induction xs with
  | nil =>
    rw [hmk ((SpecMap.mk ([] : List (K × V))).insertOnly k v), specMap_insertOnly_nil,
      specMap_remove_cons]
    simp [Std.ReflCmp.compare_self]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, List.find?] at hget
    have hins := specMap_insertOnly_cons k v ek ev tl
    cases hek : compare ek k with
    | eq => simp [hek] at hget
    | gt =>
      have hcmp : compare k ek = .lt := by
        rw [Std.OrientedOrd.eq_swap (a := k) (b := ek), hek]; rfl
      have hcons : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v =
          SpecMap.mk ((k, v) :: (ek, ev) :: tl) := by
        rw [hmk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v), hins, hcmp]
      rw [hcons, specMap_remove_cons]; simp [Std.ReflCmp.compare_self]
    | lt =>
      have hne : (compare ek k == .eq) = false := by simp [hek]
      simp only [hne] at hget
      have hcmp : compare k ek = .gt := by
        rw [Std.OrientedOrd.eq_swap (a := k) (b := ek), hek]; rfl
      have hcons : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v =
          SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries) := by
        rw [hmk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v), hins, hcmp]
      rw [hcons, specMap_remove_cons, hcmp]; dsimp only; rw [ih hget]

theorem specMap_insertOnly_remove_snd_of_get_none {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hget : m.get k = none) :
    ((m.insertOnly k v).remove k).2 = m := by
  rw [specMap_insertOnly_remove_of_get_none m k v hget]

end RemovalAndRoundTrip

section Extensionality

theorem specMap_eq_of_sorted_get {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    {m₁ m₂ : SpecMap K V} (hs₁ : specMapSorted m₁) (hs₂ : specMapSorted m₂)
    (hget : ∀ k, m₁.get k = m₂.get k) : m₁ = m₂ := by
  rcases m₁ with ⟨xs₁⟩
  rcases m₂ with ⟨xs₂⟩
  congr 1
  induction xs₁ generalizing xs₂ with
  | nil =>
    cases xs₂ with
    | nil => rfl
    | cons hd₂ tl₂ =>
      rcases hd₂ with ⟨k₂, v₂⟩
      have h := hget k₂
      rw [specMap_get_nil, specMap_get_cons] at h
      simp [Std.ReflOrd.compare_self] at h
  | cons hd₁ tl₁ ih =>
    rcases hd₁ with ⟨k₁, v₁⟩
    cases xs₂ with
    | nil =>
      have h := hget k₁
      rw [specMap_get_cons, specMap_get_nil] at h
      simp [Std.ReflOrd.compare_self] at h
    | cons hd₂ tl₂ =>
      rcases hd₂ with ⟨k₂, v₂⟩
      have hp₁ := List.pairwise_cons.mp hs₁
      have hp₂ := List.pairwise_cons.mp hs₂
      cases hcmp : compare k₁ k₂ with
      | lt =>
        have hgt : compare k₂ k₁ = .gt := by
          rw [Std.OrientedOrd.eq_swap (a := k₂) (b := k₁), hcmp]; rfl
        have h := hget k₁
        rw [specMap_get_cons, specMap_get_cons] at h
        have hself : (compare k₁ k₁ == .eq) = true := by simp [Std.ReflOrd.compare_self]
        have hne : (compare k₂ k₁ == .eq) = false := by simp [hgt]
        simp only [hself, ↓reduceIte, hne, Bool.false_eq_true] at h
        have hlt := hp₂.1 (k₁, v₁) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl₂) h.symm)
        simp [hgt] at hlt
      | gt =>
        have h := hget k₂
        rw [specMap_get_cons, specMap_get_cons] at h
        have hself : (compare k₂ k₂ == .eq) = true := by simp [Std.ReflOrd.compare_self]
        have hne : (compare k₁ k₂ == .eq) = false := by simp [hcmp]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hself] at h
        have hlt := hp₁.1 (k₂, v₂) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl₁) h)
        simp [hcmp] at hlt
      | eq =>
        have hk : k₁ = k₂ := Std.LawfulEqOrd.eq_of_compare hcmp
        subst hk
        have hv : v₁ = v₂ := by
          have h := hget k₁
          rw [specMap_get_cons, specMap_get_cons] at h
          simp only [Std.ReflOrd.compare_self, beq_self_eq_true, ↓reduceIte] at h
          exact Option.some.inj h
        subst hv
        have htl_get : ∀ k, (SpecMap.mk tl₁).get k = (SpecMap.mk tl₂).get k := by
          intro k
          by_cases hk : k = k₁
          · subst hk
            have hn₁ : (SpecMap.mk tl₁).get k = none := by
              cases hg₁ : (SpecMap.mk tl₁).get k with
              | none => rfl
              | some w =>
                have hlt := hp₁.1 (k, w) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl₁) hg₁)
                simp [Std.ReflOrd.compare_self] at hlt
            have hn₂ : (SpecMap.mk tl₂).get k = none := by
              cases hg₂ : (SpecMap.mk tl₂).get k with
              | none => rfl
              | some w =>
                have hlt := hp₂.1 (k, w) (specMap_entries_mem_of_get_some (m := SpecMap.mk tl₂) hg₂)
                simp [Std.ReflOrd.compare_self] at hlt
            exact hn₁.trans hn₂.symm
          · have hncmp : (compare k₁ k == .eq) = false := by
              cases hc : compare k₁ k <;> simp
              exact absurd (Std.LawfulEqOrd.eq_of_compare hc) (Ne.symm hk)
            have h := hget k
            rw [specMap_get_cons, specMap_get_cons] at h
            simp only [hncmp, Bool.false_eq_true, ↓reduceIte] at h
            exact h
        rw [ih hp₁.2 tl₂ hp₂.2 htl_get]

theorem specMap_insertOnly_comm_of_sorted {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k₁ k₂ : K} (hne : k₁ ≠ k₂) (v₁ v₂ : V) (hs : specMapSorted m) :
    (m.insertOnly k₁ v₁).insertOnly k₂ v₂ = (m.insertOnly k₂ v₂).insertOnly k₁ v₁ := by
  apply specMap_eq_of_sorted_get
  · exact specMapSorted_insertOnly _ k₂ v₂ (specMapSorted_insertOnly m k₁ v₁ hs)
  · exact specMapSorted_insertOnly _ k₁ v₁ (specMapSorted_insertOnly m k₂ v₂ hs)
  · intro k
    by_cases h1 : k = k₁
    · subst h1
      rw [specMap_get_insertOnly_ne _ hne.symm v₂, specMap_get_insertOnly_self,
        specMap_get_insertOnly_self]
    · by_cases h2 : k = k₂
      · subst h2
        rw [specMap_get_insertOnly_self, specMap_get_insertOnly_ne _ hne v₁,
          specMap_get_insertOnly_self]
      · rw [specMap_get_insertOnly_ne _ (Ne.symm h2) v₂,
          specMap_get_insertOnly_ne _ (Ne.symm h1) v₁,
          specMap_get_insertOnly_ne _ (Ne.symm h1) v₁,
          specMap_get_insertOnly_ne _ (Ne.symm h2) v₂]

theorem specMap_insertOnly_idem_of_sorted {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v₁ v₂ : V) (hs : specMapSorted m) :
    (m.insertOnly k v₁).insertOnly k v₂ = m.insertOnly k v₂ := by
  apply specMap_eq_of_sorted_get
  · exact specMapSorted_insertOnly _ k v₂ (specMapSorted_insertOnly m k v₁ hs)
  · exact specMapSorted_insertOnly m k v₂ hs
  · intro k'
    by_cases hk : k' = k
    · subst hk
      rw [specMap_get_insertOnly_self, specMap_get_insertOnly_self]
    · rw [specMap_get_insertOnly_ne _ (Ne.symm hk) v₂,
        specMap_get_insertOnly_ne _ (Ne.symm hk) v₁,
        specMap_get_insertOnly_ne _ (Ne.symm hk) v₂]

theorem specMap_remove_insertOnly_of_ne_of_sorted {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k₁ k₂ : K} (hne : k₁ ≠ k₂) (v₂ : V) (hs : specMapSorted m) :
    ((m.remove k₁).2.insertOnly k₂ v₂) = ((m.insertOnly k₂ v₂).remove k₁).2 := by
  apply specMap_eq_of_sorted_get
  · exact specMapSorted_insertOnly _ k₂ v₂ (specMapSorted_remove m k₁ hs)
  · exact specMapSorted_remove _ k₁ (specMapSorted_insertOnly m k₂ v₂ hs)
  · intro k
    by_cases h1 : k = k₁
    · subst h1
      rw [specMap_get_insertOnly_ne _ hne.symm v₂,
        specMap_get_remove_self_of_sorted m k hs,
        specMap_get_remove_self_of_sorted _ k (specMapSorted_insertOnly m k₂ v₂ hs)]
    · rw [specMap_get_remove_ne _ (Ne.symm h1)]
      by_cases h2 : k = k₂
      · subst h2
        rw [specMap_get_insertOnly_self, specMap_get_insertOnly_self]
      · rw [specMap_get_insertOnly_ne _ (Ne.symm h2) v₂,
          specMap_get_remove_ne _ (Ne.symm h1),
          specMap_get_insertOnly_ne _ (Ne.symm h2) v₂]

theorem specMap_remove_comm_of_sorted {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k₁ k₂ : K) (hs : specMapSorted m) :
    ((m.remove k₁).2.remove k₂).2 = ((m.remove k₂).2.remove k₁).2 := by
  apply specMap_eq_of_sorted_get
  · exact specMapSorted_remove _ k₂ (specMapSorted_remove m k₁ hs)
  · exact specMapSorted_remove _ k₁ (specMapSorted_remove m k₂ hs)
  · intro k
    by_cases h1 : k = k₁
    · subst h1
      rw [specMap_get_remove_self_of_sorted _ k (specMapSorted_remove m k₂ hs)]
      by_cases h2 : k = k₂
      · subst h2
        rw [specMap_get_remove_self_of_sorted _ k (specMapSorted_remove m k hs)]
      · rw [specMap_get_remove_ne _ (Ne.symm h2), specMap_get_remove_self_of_sorted m k hs]
    · by_cases h2 : k = k₂
      · subst h2
        rw [specMap_get_remove_self_of_sorted _ k (specMapSorted_remove m k₁ hs),
          specMap_get_remove_ne _ (Ne.symm h1), specMap_get_remove_self_of_sorted m k hs]
      · rw [specMap_get_remove_ne _ (Ne.symm h2), specMap_get_remove_ne _ (Ne.symm h1),
          specMap_get_remove_ne _ (Ne.symm h1), specMap_get_remove_ne _ (Ne.symm h2)]

end Extensionality

section PermLookup

theorem specMap_get_of_sorted_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V}
    (hs : specMapSorted m) (hmem : (k, v) ∈ m.entries) :
    m.get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hp := List.pairwise_cons.mp hs
    rw [specMap_get_cons]
    rcases List.mem_cons.mp hmem with hhead | htl
    · injection hhead with hk hv
      subst hk; subst hv
      simp [Std.ReflOrd.compare_self]
    · have hlt : compare ek k = .lt := beq_iff_eq.mp (hp.1 (k, v) htl)
      have hne : (compare ek k == .eq) = false := by simp [hlt]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hp.2 htl

theorem specMap_get_none_of_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K}
    (hnot : ∀ v, (k, v) ∉ m.entries) :
    m.get k = none := by
  cases hget : m.get k with
  | none => rfl
  | some v => exact absurd (specMap_entries_mem_of_get_some hget) (hnot v)

theorem specMap_get_of_perm_sorted {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {l : List (K × V)} {k : K} {v : V}
    (hs : specMapSorted m) (hperm : List.Perm m.entries l) (hmem : (k, v) ∈ l) :
    m.get k = some v :=
  specMap_get_of_sorted_mem hs (hperm.mem_iff.mpr hmem)

theorem specMap_get_none_of_perm_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {l : List (K × V)} {k : K}
    (_hs : specMapSorted m) (hperm : List.Perm m.entries l) (hnot : ∀ v, (k, v) ∉ l) :
    m.get k = none :=
  specMap_get_none_of_not_mem (fun v hmem => hnot v (hperm.mem_iff.mp hmem))

theorem specMap_mem_iff_get_some_of_sorted {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} {v : V} (hs : specMapSorted m) :
    (k, v) ∈ m.entries ↔ m.get k = some v :=
  ⟨specMap_get_of_sorted_mem hs, specMap_entries_mem_of_get_some⟩

theorem specMap_get_none_iff_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} {k : K} :
    m.get k = none ↔ ∀ v, (k, v) ∉ m.entries := by
  constructor
  · intro hget v hmem
    cases m with | mk entries =>
    induction entries with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨ek, ev⟩
      rw [specMap_get_cons] at hget
      by_cases he : (compare ek k == .eq) = true
      · simp [he] at hget
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hget
        rcases List.mem_cons.mp hmem with hhead | htl
        · injection hhead with hk _
          subst hk
          simp [Std.ReflOrd.compare_self] at he
        · exact ih hget htl
  · exact specMap_get_none_of_not_mem

theorem specMap_nodup_keys_of_sorted {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    {m : SpecMap K V} (hs : specMapSorted m) :
    (m.entries.map Prod.fst).Nodup := by
  cases m with | mk entries =>
  induction entries with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hp := List.pairwise_cons.mp hs
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hp.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨⟨k', v'⟩, hmem', hk'⟩ := hmem
    dsimp only at hk'
    subst hk'
    have hlt := hp.1 (k', v') hmem'
    simp [Std.ReflOrd.compare_self] at hlt

theorem specMap_perm_insertOnly_of_get_none {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hget : m.get k = none) :
    List.Perm (m.insertOnly k v).entries ((k, v) :: m.entries) := by
  cases m with | mk entries =>
  induction entries with
  | nil => rw [specMap_insertOnly_nil]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_get_cons] at hget
    rw [specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => exact List.Perm.refl _
    | eq =>
      have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k)
      rw [hcmp] at hsw
      simp [hsw] at hget
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        have hsw := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at hsw
        simp [hsw]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
      exact List.Perm.trans (List.Perm.cons (ek, ev) (ih hget)) (List.Perm.swap _ _ _)

theorem specMap_perm_remove_of_sorted_get_some {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V)
    (hs : specMapSorted m) (hget : m.get k = some v) :
    List.Perm m.entries ((k, v) :: (m.remove k).2.entries) := by
  obtain ⟨m', hrem, hs', hnone', hother⟩ :=
    specMap_remove_of_sorted_get_some m k v hs hget
  have hrm : (m.remove k).2 = m' := by rw [hrem]
  rw [hrm]
  have hins : m'.insertOnly k v = m := by
    apply specMap_eq_of_sorted_get (specMapSorted_insertOnly m' k v hs') hs
    intro k'
    by_cases hk : k' = k
    · subst hk
      rw [specMap_get_insertOnly_self, hget]
    · rw [specMap_get_insertOnly_ne m' (Ne.symm hk) v, hother k' hk]
  rw [← hins]
  exact specMap_perm_insertOnly_of_get_none m' k v hnone'

end PermLookup

end LLBC.IrisExt
