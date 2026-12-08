import Proofs.LLBC.LLBCVal

/-!
# Generalized N-ary Hole Calculus (`LLBC.Holes`)

Defines `ValStep`, `ValHole`, `getHole`, `setHole`, hole disjointness (`ValHole.Disjoint` /
`ValHole.isDisjoint`), purity predicates (`noBorrowMut`, `noLoanShr`, `isPureProj`), and
the algebraic and predicate-preservation lemma suite.
-/

namespace LLBC

/-! ## Value Steps and Paths (`ValStep`, `ValHole`) -/

/-- A single projection or dereference step inside an `LLBCVal`. -/
inductive ValStep where
  | field     (i : Nat)
  | downcast  (disc : Int)
  | index     (i : Nat)
  | borrowMut
  | loanShr
  | box
  deriving Repr, DecidableEq

/-- Path of `ValStep`s from the root of an `LLBCVal` to a subvalue hole. -/
abbrev ValHole := List ValStep

/-! ## List Helpers (`listGet?`, `listSet?`) -/

/-- Safe indexed list lookup returning `none` when out of bounds. -/
def listGet? {α : Type} (xs : List α) (i : Nat) : Option α :=
  xs[i]?

/-- Safe indexed list update returning `none` when `i ≥ xs.length`. -/
def listSet? {α : Type} (xs : List α) (i : Nat) (u : α) : Option (List α) :=
  if i < xs.length then some (xs.set i u) else none

@[simp]
theorem listGet?_nil {α : Type} (i : Nat) : listGet? ([] : List α) i = none := rfl

@[simp]
theorem listSet?_nil {α : Type} (i : Nat) (u : α) : listSet? ([] : List α) i u = none := by
  simp [listSet?]

theorem listSet?_eq_some_iff {α : Type} {xs xs' : List α} {i : Nat} {u : α} :
    listSet? xs i u = some xs' ↔ i < xs.length ∧ xs' = xs.set i u := by
  unfold listSet?
  split
  · constructor
    · intro h; injection h with h'; exact ⟨‹_›, h'.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  · constructor
    · intro h; contradiction
    · rintro ⟨hlt, _⟩; exact absurd hlt ‹_›

theorem listGet?_eq_some_of_lt {α : Type} {xs : List α} {i : Nat} (h : i < xs.length) :
    listGet? xs i = some xs[i] := by
  simp [listGet?, h]

theorem listGet?_set_same {α : Type} {xs xs' : List α} {i : Nat} {u : α}
    (h : listSet? xs i u = some xs') :
    listGet? xs' i = some u := by
  rw [listSet?_eq_some_iff] at h
  rcases h with ⟨hlt, rfl⟩
  simp [listGet?, hlt]

theorem listGet?_set_ne {α : Type} {xs xs' : List α} {i j : Nat} {u : α}
    (hne : i ≠ j) (h : listSet? xs i u = some xs') :
    listGet? xs' j = listGet? xs j := by
  rw [listSet?_eq_some_iff] at h
  rcases h with ⟨_, rfl⟩
  simp [listGet?, List.getElem?_set_ne hne]

theorem listSet?_length {α : Type} {xs xs' : List α} {i : Nat} {u : α}
    (h : listSet? xs i u = some xs') :
    xs'.length = xs.length := by
  rw [listSet?_eq_some_iff] at h
  rcases h with ⟨_, rfl⟩
  simp

theorem listSet?_get_self {α : Type} {xs : List α} {i : Nat} {u : α}
    (h : listGet? xs i = some u) :
    listSet? xs i u = some xs := by
  simp only [listGet?, List.getElem?_eq_some_iff] at h
  rcases h with ⟨hlt, rfl⟩
  rw [listSet?_eq_some_iff]
  exact ⟨hlt, (List.set_getElem_self hlt).symm⟩

theorem listSet?_set_same {α : Type} {xs xs1 : List α} {i : Nat} {u1 u2 : α}
    (h : listSet? xs i u1 = some xs1) :
    listSet? xs1 i u2 = listSet? xs i u2 := by
  rw [listSet?_eq_some_iff] at h
  rcases h with ⟨hlt, rfl⟩
  simp [listSet?, hlt]

theorem listSet?_comm {α : Type} {xs xs1 xs12 : List α} {i j : Nat} {u1 u2 : α}
    (hne : i ≠ j)
    (h1 : listSet? xs i u1 = some xs1)
    (h2 : listSet? xs1 j u2 = some xs12) :
    ∃ xs2, listSet? xs j u2 = some xs2 ∧ listSet? xs2 i u1 = some xs12 := by
  rw [listSet?_eq_some_iff] at h1 h2
  rcases h1 with ⟨hi, rfl⟩
  rcases h2 with ⟨hj, rfl⟩
  simp only [List.length_set] at hj ⊢
  refine ⟨xs.set j u2, ?_, ?_⟩
  · rw [listSet?_eq_some_iff]; exact ⟨hj, rfl⟩
  · rw [listSet?_eq_some_iff]
    exact ⟨by simpa using hi, List.set_comm u1 u2 hne⟩

theorem listSet?_isSome_of_listGet? {α : Type} {xs : List α} {i : Nat} {u0 : α}
    (h : listGet? xs i = some u0) (u : α) :
    ∃ xs', listSet? xs i u = some xs' := by
  simp only [listGet?, List.getElem?_eq_some_iff] at h
  rcases h with ⟨hlt, _⟩
  exact ⟨xs.set i u, by simp [listSet?, hlt]⟩

theorem listAny_of_listGet? {α : Type} {P : α → Bool} {xs : List α} {i : Nat} {x : α}
    (hget : listGet? xs i = some x) (hp : P x = true) :
    xs.any P = true := by
  simp only [listGet?, List.getElem?_eq_some_iff] at hget
  rcases hget with ⟨hlt, rfl⟩
  exact List.any_eq_true.mpr ⟨xs[i], List.getElem_mem hlt, hp⟩

theorem listAll_of_listGet? {α : Type} {P : α → Bool} {xs : List α} {i : Nat} {x : α}
    (hall : xs.all P = true) (hget : listGet? xs i = some x) :
    P x = true := by
  simp only [listGet?, List.getElem?_eq_some_iff] at hget
  rcases hget with ⟨hlt, rfl⟩
  exact (List.all_eq_true.mp hall) xs[i] (List.getElem_mem hlt)

theorem listAny_eq_false_of_listSet? {α : Type} {P : α → Bool} {xs xs' : List α} {i : Nat} {u : α}
    (hxs : xs.any P = false) (hu : P u = false) (hset : listSet? xs i u = some xs') :
    xs'.any P = false := by
  rw [listSet?_eq_some_iff] at hset
  rcases hset with ⟨_, rfl⟩
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hxs ⊢
  rintro ⟨x, hx, hpx⟩
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact hxs ⟨x, hmem, hpx⟩
  · exact absurd hpx (by simp [hu])

theorem listAll_of_listSet? {α : Type} {P : α → Bool} {xs xs' : List α} {i : Nat} {u : α}
    (hxs : xs.all P = true) (hu : P u = true) (hset : listSet? xs i u = some xs') :
    xs'.all P = true := by
  rw [listSet?_eq_some_iff] at hset
  rcases hset with ⟨_, rfl⟩
  rw [List.all_eq_true] at hxs ⊢
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
  · exact hxs x hmem
  · exact hu

/-! ## Focusing Functions (`getHole`, `setHole`) -/

/-- Focus on the subvalue at `h` inside `v`. -/
def getHole (v : LLBCVal) : ValHole → Option LLBCVal
  | [] => some v
  | .field i :: rest =>
    match v with
    | .tuple fs =>
      match listGet? fs i with
      | some fi => getHole fi rest
      | none => none
    | _ => none
  | .downcast d :: rest =>
    match v with
    | .variant d' fs =>
      if d == d' then getHole (.tuple fs) rest else none
    | _ => none
  | .index i :: rest =>
    match v with
    | .array es =>
      match listGet? es i with
      | some ei => getHole ei rest
      | none => none
    | .slice es =>
      match listGet? es i with
      | some ei => getHole ei rest
      | none => none
    | _ => none
  | .borrowMut :: rest =>
    match v with
    | .borrowMut _ inner => getHole inner rest
    | _ => none
  | .loanShr :: rest =>
    match v with
    | .loanShr _ snap => getHole snap rest
    | _ => none
  | .box :: rest =>
    match v with
    | .box _ inner => getHole inner rest
    | _ => none

/-- Update the subvalue at `h` inside `v` with `u`. -/
def setHole (v : LLBCVal) : ValHole → LLBCVal → Option LLBCVal
  | [], u => some u
  | .field i :: rest, u =>
    match v with
    | .tuple fs =>
      match listGet? fs i with
      | some fi =>
        match setHole fi rest u with
        | some fi' => (listSet? fs i fi').map LLBCVal.tuple
        | none => none
      | none => none
    | _ => none
  | .downcast d :: rest, u =>
    match v with
    | .variant d' fs =>
      if d == d' then
        match setHole (.tuple fs) rest u with
        | some (.tuple fs') => some (.variant d' fs')
        | _ => none
      else none
    | _ => none
  | .index i :: rest, u =>
    match v with
    | .array es =>
      match listGet? es i with
      | some ei =>
        match setHole ei rest u with
        | some ei' => (listSet? es i ei').map LLBCVal.array
        | none => none
      | none => none
    | .slice es =>
      match listGet? es i with
      | some ei =>
        match setHole ei rest u with
        | some ei' => (listSet? es i ei').map LLBCVal.slice
        | none => none
      | none => none
    | _ => none
  | .borrowMut :: rest, u =>
    match v with
    | .borrowMut ℓ inner => (setHole inner rest u).map (LLBCVal.borrowMut ℓ)
    | _ => none
  | .loanShr :: rest, u =>
    match v with
    | .loanShr ℓ snap => (setHole snap rest u).map (LLBCVal.loanShr ℓ)
    | _ => none
  | .box :: rest, u =>
    match v with
    | .box p' inner => (setHole inner rest u).map (LLBCVal.box p')
    | _ => none

@[simp]
theorem getHole_nil (v : LLBCVal) : getHole v [] = some v := rfl

@[simp]
theorem setHole_nil (v u : LLBCVal) : setHole v [] u = some u := rfl

/-! ## Hole Predicates (`Disjoint`, `noBorrowMut`, `noLoanShr`, `isPureProj`) -/

namespace ValHole

/-- Two `ValHole` paths are disjoint if they diverge at some step (`s1 ≠ s2`). -/
inductive Disjoint : ValHole → ValHole → Prop where
  | diff {s1 s2 : ValStep} {r1 r2 : ValHole} (hne : s1 ≠ s2) :
      Disjoint (s1 :: r1) (s2 :: r2)
  | cons {s : ValStep} {r1 r2 : ValHole} (h : Disjoint r1 r2) :
      Disjoint (s :: r1) (s :: r2)

/-- Decidable boolean test for `ValHole.Disjoint`. -/
def isDisjoint : ValHole → ValHole → Bool
  | [], _ | _, [] => false
  | s1 :: r1, s2 :: r2 =>
    if s1 == s2 then isDisjoint r1 r2 else true

theorem isDisjoint_iff (h1 h2 : ValHole) : isDisjoint h1 h2 = true ↔ Disjoint h1 h2 := by
  induction h1 generalizing h2 with
  | nil =>
    cases h2 <;> simp only [isDisjoint, Bool.false_eq_true, false_iff] <;> intro h <;> cases h
  | cons s1 r1 ih =>
    cases h2 with
    | nil =>
      simp only [isDisjoint, Bool.false_eq_true, false_iff]
      intro h; cases h
    | cons s2 r2 =>
      simp only [isDisjoint]
      by_cases heq : s1 = s2
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, ih r2]
        constructor
        · exact Disjoint.cons
        · intro h; cases h with
          | diff hne => exact absurd rfl hne
          | cons h' => exact h'
      · have hbeq : (s1 == s2) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact Disjoint.diff heq

instance (h1 h2 : ValHole) : Decidable (Disjoint h1 h2) :=
  decidable_of_iff (isDisjoint h1 h2 = true) (isDisjoint_iff h1 h2)

theorem Disjoint.symm {h1 h2 : ValHole} (h : Disjoint h1 h2) : Disjoint h2 h1 := by
  induction h with
  | diff hne => exact .diff hne.symm
  | cons _ ih => exact .cons ih

theorem Disjoint.append_left {h1 h2 : ValHole} (h : Disjoint h1 h2) (r : ValHole) :
    Disjoint (h1 ++ r) h2 := by
  induction h with
  | diff hne => exact .diff hne
  | cons _ ih => exact .cons ih

theorem Disjoint.append_right {h1 h2 : ValHole} (h : Disjoint h1 h2) (r : ValHole) :
    Disjoint h1 (h2 ++ r) :=
  (h.symm.append_left r).symm

/-- Whether `h` contains no `.borrowMut` step. -/
def noBorrowMut (h : ValHole) : Bool :=
  h.all (· != .borrowMut)

/-- Whether `h` contains no `.loanShr` step. -/
def noLoanShr (h : ValHole) : Bool :=
  h.all (· != .loanShr)

/-- Whether `h` consists purely of in-place projections (`field`, `downcast`, `index`). -/
def isPureProj (h : ValHole) : Bool :=
  h.all fun s =>
    match s with
    | .field _ | .downcast _ | .index _ => true
    | .borrowMut | .loanShr | .box => false

@[simp] theorem noBorrowMut_nil : noBorrowMut [] = true := rfl
@[simp] theorem noBorrowMut_cons (s : ValStep) (h : ValHole) :
    noBorrowMut (s :: h) = ((s != .borrowMut) && noBorrowMut h) := rfl

@[simp] theorem noLoanShr_nil : noLoanShr [] = true := rfl
@[simp] theorem noLoanShr_cons (s : ValStep) (h : ValHole) :
    noLoanShr (s :: h) = ((s != .loanShr) && noLoanShr h) := rfl

@[simp] theorem isPureProj_nil : isPureProj [] = true := rfl
@[simp] theorem isPureProj_cons (s : ValStep) (h : ValHole) :
    isPureProj (s :: h) =
      ((match s with
        | .field _ | .downcast _ | .index _ => true
        | .borrowMut | .loanShr | .box => false) && isPureProj h) := rfl

theorem noBorrowMut_of_isPureProj {h : ValHole} (hp : h.isPureProj = true) :
    h.noBorrowMut = true := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    cases s <;> simp_all

theorem noLoanShr_of_isPureProj {h : ValHole} (hp : h.isPureProj = true) :
    h.noLoanShr = true := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    cases s <;> simp_all

end ValHole

/-! ## Algebraic Lemma Suite -/

theorem getHole_append (v : LLBCVal) (h1 h2 : ValHole) :
    getHole v (h1 ++ h2) = (getHole v h1).bind (fun u => getHole u h2) := by
  induction h1 generalizing v with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v with
      | tuple fs =>
        simp only [List.cons_append, getHole]
        cases listGet? fs i with
        | none => rfl
        | some fi => exact ih fi
      | _ => rfl
    | downcast d =>
      cases v with
      | variant d' fs =>
        simp only [List.cons_append, getHole]
        split
        · exact ih (.tuple fs)
        · rfl
      | _ => rfl
    | index i =>
      cases v with
      | array es | slice es =>
        simp only [List.cons_append, getHole]
        cases listGet? es i with
        | none => rfl
        | some ei => exact ih ei
      | _ => rfl
    | borrowMut =>
      cases v with
      | borrowMut _ inner => exact ih inner
      | _ => rfl
    | loanShr =>
      cases v with
      | loanShr _ snap => exact ih snap
      | _ => rfl
    | box =>
      cases v with
      | box _ inner => exact ih inner
      | _ => rfl

theorem setHole_tuple_is_tuple {fs : List LLBCVal} {s : ValStep} {rest : ValHole} {u v' : LLBCVal}
    (h : setHole (.tuple fs) (s :: rest) u = some v') :
    ∃ fs', v' = .tuple fs' := by
  cases s with
  | field i =>
    simp only [setHole] at h
    cases hget : listGet? fs i with
    | none => simp [hget] at h
    | some fi =>
      simp only [hget] at h
      cases hset : setHole fi rest u with
      | none => simp [hset] at h
      | some fi' =>
        simp only [hset, Option.map_eq_some_iff] at h
        rcases h with ⟨fs', _, rfl⟩
        exact ⟨fs', rfl⟩
  | downcast _ | index _ | borrowMut | loanShr | box => simp [setHole] at h

theorem setHole_append (v : LLBCVal) (h1 h2 : ValHole) (u : LLBCVal) :
    setHole v (h1 ++ h2) u =
      (getHole v h1).bind (fun mid => (setHole mid h2 u).bind (fun mid' => setHole v h1 mid')) := by
  induction h1 generalizing v with
  | nil =>
    simp only [List.nil_append, getHole_nil, Option.bind_some, setHole_nil]
    cases setHole v h2 u <;> rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v with
      | tuple fs =>
        simp only [List.cons_append, setHole, getHole]
        cases hget : listGet? fs i with
        | none => rfl
        | some fi =>
          simp only [ih fi]
          cases getHole fi rest with
          | none => rfl
          | some mid =>
            simp only [Option.bind_some]
            cases setHole mid h2 u with
            | none => rfl
            | some mid' =>
              simp only [Option.bind_some]
      | _ => rfl
    | downcast d =>
      cases v with
      | variant d' fs =>
        simp only [List.cons_append, setHole, getHole]
        by_cases hd : (d == d') = true
        · simp only [hd, ↓reduceIte, ih (.tuple fs)]
          cases getHole (.tuple fs) rest with
          | none => rfl
          | some mid =>
            simp only [Option.bind_some]
            cases setHole mid h2 u with
            | none => rfl
            | some mid' =>
              simp only [Option.bind_some]
        · simp [hd]
      | _ => rfl
    | index i =>
      cases v with
      | array es =>
        simp only [List.cons_append, setHole, getHole]
        cases hget : listGet? es i with
        | none => rfl
        | some ei =>
          simp only [ih ei]
          cases getHole ei rest with
          | none => rfl
          | some mid =>
            simp only [Option.bind_some]
            cases setHole mid h2 u with
            | none => rfl
            | some mid' =>
              simp only [Option.bind_some]
      | slice es =>
        simp only [List.cons_append, setHole, getHole]
        cases hget : listGet? es i with
        | none => rfl
        | some ei =>
          simp only [ih ei]
          cases getHole ei rest with
          | none => rfl
          | some mid =>
            simp only [Option.bind_some]
            cases setHole mid h2 u with
            | none => rfl
            | some mid' =>
              simp only [Option.bind_some]
      | _ => rfl
    | borrowMut =>
      cases v with
      | borrowMut ℓ inner =>
        simp only [List.cons_append, setHole, getHole, ih inner]
        cases getHole inner rest with
        | none => rfl
        | some mid =>
          simp only [Option.bind_some]
          cases setHole mid h2 u with
          | none => rfl
          | some mid' =>
            simp only [Option.bind_some]
      | _ => rfl
    | loanShr =>
      cases v with
      | loanShr ℓ snap =>
        simp only [List.cons_append, setHole, getHole, ih snap]
        cases getHole snap rest with
        | none => rfl
        | some mid =>
          simp only [Option.bind_some]
          cases setHole mid h2 u with
          | none => rfl
          | some mid' =>
            simp only [Option.bind_some]
      | _ => rfl
    | box =>
      cases v with
      | box p' inner =>
        simp only [List.cons_append, setHole, getHole, ih inner]
        cases getHole inner rest with
        | none => rfl
        | some mid =>
          simp only [Option.bind_some]
          cases setHole mid h2 u with
          | none => rfl
          | some mid' =>
            simp only [Option.bind_some]
      | _ => rfl

theorem setHole_append_some {v mid mid' u v' : LLBCVal} {h1 h2 : ValHole}
    (hg : getHole v h1 = some mid)
    (hs2 : setHole mid h2 u = some mid')
    (hs1 : setHole v h1 mid' = some v') :
    setHole v (h1 ++ h2) u = some v' := by
  rw [setHole_append, hg]
  simp [hs2, hs1]

theorem setHole_append_eq_some {v u v' : LLBCVal} {h1 h2 : ValHole}
    (h : setHole v (h1 ++ h2) u = some v') :
    ∃ mid mid', getHole v h1 = some mid ∧ setHole mid h2 u = some mid' ∧ setHole v h1 mid' = some v' := by
  rw [setHole_append] at h
  simp only [Option.bind_eq_some_iff] at h
  rcases h with ⟨mid, h1, mid', h2, h3⟩
  exact ⟨mid, mid', h1, h2, h3⟩

theorem getHole_setHole_same {v u v' : LLBCVal} {h : ValHole}
    (hset : setHole v h u = some v') :
    getHole v' h = some u := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hget : listGet? fs i <;> simp only [hget] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      rename_i fi'
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [getHole, listGet?_set_same hls]
      exact ih hs
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · simp only [hd, ↓reduceIte] at hset
        cases hs : setHole (.tuple fs) rest u with
        | none => simp [hs] at hset
        | some res =>
          cases res <;> simp only [hs] at hset <;> try contradiction
          rename_i fs'
          simp only [Option.some.injEq] at hset
          subst hset
          simp only [getHole, hd, ↓reduceIte]
          exact ih hs
      · simp [hd] at hset
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hget : listGet? es i <;> simp only [hget] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        rename_i ei'
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [getHole, listGet?_set_same hls]
        exact ih hs
      · rename_i es
        cases hget : listGet? es i <;> simp only [hget] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        rename_i ei'
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [getHole, listGet?_set_same hls]
        exact ih hs
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i ℓ inner
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [getHole]
      exact ih hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i ℓ snap
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨snap', hs, rfl⟩
      simp only [getHole]
      exact ih hs
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i p' inner
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [getHole]
      exact ih hs

theorem setHole_getHole_id {v u : LLBCVal} {h : ValHole}
    (hget : getHole v h = some u) :
    setHole v h u = some v := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      simp only [setHole, hg, ih hget, listSet?_get_self hg, Option.map_some]
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · simp only [hd, ↓reduceIte] at hget
        simp only [setHole, hd, ↓reduceIte, ih hget]
      · simp [hd] at hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        simp only [setHole, hg, ih hget, listSet?_get_self hg, Option.map_some]
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        simp only [setHole, hg, ih hget, listSet?_get_self hg, Option.map_some]
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      simp only [setHole, ih hget, Option.map_some]
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      simp only [setHole, ih hget, Option.map_some]
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      simp only [setHole, ih hget, Option.map_some]

theorem setHole_setHole_same {v v1 u1 u2 : LLBCVal} {h : ValHole}
    (hset : setHole v h u1 = some v1) :
    setHole v1 h u2 = setHole v h u2 := by
  induction h generalizing v v1 with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs1 : setHole fi rest u1 <;> simp only [hs1] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs1, hls, rfl⟩
      simp only [setHole, listGet?_set_same hls, hg, ih hs1]
      cases setHole fi rest u2 with
      | none => rfl
      | some fi2 => simp [listSet?_set_same hls]
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · simp only [hd, ↓reduceIte] at hset
        cases hs1 : setHole (.tuple fs) rest u1 with
        | none => simp [hs1] at hset
        | some res =>
          cases res <;> simp only [hs1] at hset <;> try contradiction
          simp only [Option.some.injEq] at hset
          subst hset
          simp only [setHole, hd, ↓reduceIte, ih hs1]
      · simp [hd] at hset
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs1 : setHole ei rest u1 <;> simp only [hs1] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es1, hls, rfl⟩
        simp only [setHole, listGet?_set_same hls, hg, ih hs1]
        cases setHole ei rest u2 with
        | none => rfl
        | some ei2 => simp [listSet?_set_same hls]
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs1 : setHole ei rest u1 <;> simp only [hs1] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es1, hls, rfl⟩
        simp only [setHole, listGet?_set_same hls, hg, ih hs1]
        cases setHole ei rest u2 with
        | none => rfl
        | some ei2 => simp [listSet?_set_same hls]
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner1, hs1, rfl⟩
      simp only [setHole, ih hs1]
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨snap1, hs1, rfl⟩
      simp only [setHole, ih hs1]
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner1, hs1, rfl⟩
      simp only [setHole, ih hs1]

theorem setHole_some_of_getHole {v u0 : LLBCVal} {h : ValHole}
    (hnd : ∀ d, h.getLast? ≠ some (.downcast d))
    (hget : getHole v h = some u0) (u : LLBCVal) :
    ∃ v', setHole v h u = some v' := by
  induction h generalizing v with
  | nil => exact ⟨u, rfl⟩
  | cons s rest ih =>
    have hnd_rest : ∀ d, rest.getLast? ≠ some (.downcast d) := by
      intro d hlast
      cases rest with
      | nil => contradiction
      | cons s' rest' =>
        apply hnd d
        simpa [List.getLast?_cons_cons] using hlast
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      obtain ⟨fi', hfi'⟩ := ih hnd_rest hget
      obtain ⟨fs', hfs'⟩ := listSet?_isSome_of_listGet? hg fi'
      exact ⟨.tuple fs', by simp [setHole, hg, hfi', hfs']⟩
    | downcast d =>
      cases rest with
      | nil => exact absurd rfl (hnd d)
      | cons s' rest' =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i d' fs
        by_cases hd : (d == d') = true
        · simp only [hd, ↓reduceIte] at hget
          obtain ⟨res, hres⟩ := ih hnd_rest hget
          obtain ⟨fs', rfl⟩ := setHole_tuple_is_tuple hres
          exact ⟨.variant d' fs', by simp [setHole, hd, hres]⟩
        · simp [hd] at hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        obtain ⟨ei', hei'⟩ := ih hnd_rest hget
        obtain ⟨es', hes'⟩ := listSet?_isSome_of_listGet? hg ei'
        exact ⟨.array es', by simp [setHole, hg, hei', hes']⟩
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        obtain ⟨ei', hei'⟩ := ih hnd_rest hget
        obtain ⟨es', hes'⟩ := listSet?_isSome_of_listGet? hg ei'
        exact ⟨.slice es', by simp [setHole, hg, hei', hes']⟩
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i ℓ inner
      obtain ⟨inner', hinner'⟩ := ih hnd_rest hget
      exact ⟨.borrowMut ℓ inner', by simp [setHole, hinner']⟩
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i ℓ snap
      obtain ⟨snap', hsnap'⟩ := ih hnd_rest hget
      exact ⟨.loanShr ℓ snap', by simp [setHole, hsnap']⟩
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i p' inner
      obtain ⟨inner', hinner'⟩ := ih hnd_rest hget
      exact ⟨.box p' inner', by simp [setHole, hinner']⟩

theorem setHole_some_of_getHole_downcast {v u0 : LLBCVal} {h : ValHole} {d : Int}
    (fs' : List LLBCVal)
    (hlast : h.getLast? = some (.downcast d))
    (hget : getHole v h = some u0) :
    ∃ v', setHole v h (.tuple fs') = some v' := by
  induction h generalizing v with
  | nil => simp at hlast
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · exact ⟨.variant d' fs', by simp [setHole, hd]⟩
      · simp [hd] at hget
    | cons s' rest' =>
      have hlast_rest : (s' :: rest').getLast? = some (.downcast d) := by
        simpa [List.getLast?_cons_cons] using hlast
      cases s with
      | field i =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i fs
        cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
        obtain ⟨fi', hfi'⟩ := ih hlast_rest hget
        obtain ⟨fs'', hfs''⟩ := listSet?_isSome_of_listGet? hg fi'
        exact ⟨.tuple fs'', by simp [setHole, hg, hfi', hfs'']⟩
      | downcast d0 =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i d' fs
        by_cases hd : (d0 == d') = true
        · simp only [hd, ↓reduceIte] at hget
          obtain ⟨res, hres⟩ := ih hlast_rest hget
          obtain ⟨fs'', rfl⟩ := setHole_tuple_is_tuple hres
          exact ⟨.variant d' fs'', by simp [setHole, hd, hres]⟩
        · simp [hd] at hget
      | index i =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        · rename_i es
          cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
          obtain ⟨ei', hei'⟩ := ih hlast_rest hget
          obtain ⟨es'', hes''⟩ := listSet?_isSome_of_listGet? hg ei'
          exact ⟨.array es'', by simp [setHole, hg, hei', hes'']⟩
        · rename_i es
          cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
          obtain ⟨ei', hei'⟩ := ih hlast_rest hget
          obtain ⟨es'', hes''⟩ := listSet?_isSome_of_listGet? hg ei'
          exact ⟨.slice es'', by simp [setHole, hg, hei', hes'']⟩
      | borrowMut =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i ℓ inner
        obtain ⟨inner', hinner'⟩ := ih hlast_rest hget
        exact ⟨.borrowMut ℓ inner', by simp [setHole, hinner']⟩
      | loanShr =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i ℓ snap
        obtain ⟨snap', hsnap'⟩ := ih hlast_rest hget
        exact ⟨.loanShr ℓ snap', by simp [setHole, hsnap']⟩
      | box =>
        cases v <;> simp only [getHole] at hget <;> try contradiction
        rename_i p' inner
        obtain ⟨inner', hinner'⟩ := ih hlast_rest hget
        exact ⟨.box p' inner', by simp [setHole, hinner']⟩

/-! ### Disjointness Commutation & Non-Interference -/

theorem getHole_setHole_disjoint {v u v' : LLBCVal} {h1 h2 : ValHole}
    (hdisj : ValHole.Disjoint h1 h2)
    (hset : setHole v h1 u = some v') :
    getHole v' h2 = getHole v h2 := by
  induction hdisj generalizing v v' with
  | @diff s1 s2 r1 r2 hne =>
    cases v with
    | tuple fs =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      rename_i i
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi r1 u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      cases s2
      · rename_i j
        have hij : i ≠ j := fun h => hne (congrArg ValStep.field h)
        simp only [getHole, listGet?_set_ne hij hls]
      all_goals rfl
    | variant d' fs =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      rename_i d1
      by_cases hd1 : (d1 == d') = true
      · simp only [hd1, ↓reduceIte] at hset
        cases hs : setHole (.tuple fs) r1 u with
        | none => simp [hs] at hset
        | some res =>
          cases res <;> simp only [hs] at hset <;> try contradiction
          simp only [Option.some.injEq] at hset
          subst hset
          cases s2
          case downcast d2 =>
            have hdne : d1 ≠ d2 := fun h => hne (congrArg ValStep.downcast h)
            have hd1_eq : d1 = d' := beq_iff_eq.mp hd1
            subst hd1_eq
            have hd2 : (d2 == d1) = false := beq_false_of_ne hdne.symm
            simp [getHole, hd2]
          all_goals rfl
      · simp [hd1] at hset
    | array es =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      rename_i i
      cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
      rename_i ei
      cases hs : setHole ei r1 u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨es', hls, rfl⟩
      cases s2
      case index j =>
        have hij : i ≠ j := fun h => hne (congrArg ValStep.index h)
        simp only [getHole, listGet?_set_ne hij hls]
      all_goals rfl
    | slice es =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      rename_i i
      cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
      rename_i ei
      cases hs : setHole ei r1 u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨es', hls, rfl⟩
      cases s2
      case index j =>
        have hij : i ≠ j := fun h => hne (congrArg ValStep.index h)
        simp only [getHole, listGet?_set_ne hij hls]
      all_goals rfl
    | borrowMut ℓ inner =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', _, rfl⟩
      cases s2
      case borrowMut => exact absurd rfl hne
      all_goals rfl
    | loanShr ℓ snap =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨snap', _, rfl⟩
      cases s2
      case loanShr => exact absurd rfl hne
      all_goals rfl
    | box p' inner =>
      cases s1 <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', _, rfl⟩
      cases s2
      case box => exact absurd rfl hne
      all_goals rfl
    | _ => cases s1 <;> simp [setHole] at hset
  | @cons s r1 r2 hrest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi r1 u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [getHole, listGet?_set_same hls, hg]
      exact ih hs
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · simp only [hd, ↓reduceIte] at hset
        cases hs : setHole (.tuple fs) r1 u with
        | none => simp [hs] at hset
        | some res =>
          cases res <;> simp only [hs] at hset <;> try contradiction
          simp only [Option.some.injEq] at hset
          subst hset
          simp only [getHole, hd, ↓reduceIte]
          exact ih hs
      · simp [hd] at hset
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei r1 u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [getHole, listGet?_set_same hls, hg]
        exact ih hs
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei r1 u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [getHole, listGet?_set_same hls, hg]
        exact ih hs
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [getHole]
      exact ih hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨snap', hs, rfl⟩
      simp only [getHole]
      exact ih hs
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [getHole]
      exact ih hs

theorem setHole_comm_disjoint {v v1 v12 u1 u2 : LLBCVal} {h1 h2 : ValHole}
    (hdisj : ValHole.Disjoint h1 h2)
    (hs1 : setHole v h1 u1 = some v1)
    (hs2 : setHole v1 h2 u2 = some v12) :
    ∃ v2, setHole v h2 u2 = some v2 ∧ setHole v2 h1 u1 = some v12 := by
  induction hdisj generalizing v v1 v12 with
  | @diff s1 s2 r1 r2 hne =>
    cases v with
    | tuple fs =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i i
      cases hg1 : listGet? fs i <;> simp only [hg1] at hs1 <;> try contradiction
      rename_i fi1
      cases hsi1 : setHole fi1 r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨fs1, hls1, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
      rename_i j
      have hij : i ≠ j := fun h => hne (congrArg ValStep.field h)
      simp only [listGet?_set_ne hij hls1] at hs2
      cases hg2 : listGet? fs j <;> simp only [hg2] at hs2 <;> try contradiction
      rename_i fj2
      cases hsi2 : setHole fj2 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨fs12, hls2, rfl⟩
      obtain ⟨fs2, hls2', hls1'⟩ := listSet?_comm hij hls1 hls2
      refine ⟨.tuple fs2, ?_, ?_⟩
      · simp [setHole, hg2, hsi2, hls2']
      · simp [setHole, listGet?_set_ne hij.symm hls2', hg1, hsi1, hls1']
    | variant d' fs =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i d1
      by_cases hd1 : (d1 == d') = true
      · simp only [hd1, ↓reduceIte] at hs1
        cases hsi1 : setHole (.tuple fs) r1 u1 with
        | none => simp [hsi1] at hs1
        | some res =>
          cases res <;> simp only [hsi1] at hs1 <;> try contradiction
          simp only [Option.some.injEq] at hs1
          subst hs1
          cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
          rename_i d2
          have hdne : d1 ≠ d2 := fun h => hne (congrArg ValStep.downcast h)
          have hd1_eq : d1 = d' := beq_iff_eq.mp hd1
          subst hd1_eq
          have hd2 : (d2 == d1) = false := beq_false_of_ne hdne.symm
          simp [hd2] at hs2
      · simp [hd1] at hs1
    | array es =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i i
      cases hg1 : listGet? es i <;> simp only [hg1] at hs1 <;> try contradiction
      rename_i ei1
      cases hsi1 : setHole ei1 r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨es1, hls1, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
      rename_i j
      have hij : i ≠ j := fun h => hne (congrArg ValStep.index h)
      simp only [listGet?_set_ne hij hls1] at hs2
      cases hg2 : listGet? es j <;> simp only [hg2] at hs2 <;> try contradiction
      rename_i ej2
      cases hsi2 : setHole ej2 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨es12, hls2, rfl⟩
      obtain ⟨es2, hls2', hls1'⟩ := listSet?_comm hij hls1 hls2
      refine ⟨.array es2, ?_, ?_⟩
      · simp [setHole, hg2, hsi2, hls2']
      · simp [setHole, listGet?_set_ne hij.symm hls2', hg1, hsi1, hls1']
    | slice es =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i i
      cases hg1 : listGet? es i <;> simp only [hg1] at hs1 <;> try contradiction
      rename_i ei1
      cases hsi1 : setHole ei1 r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨es1, hls1, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
      rename_i j
      have hij : i ≠ j := fun h => hne (congrArg ValStep.index h)
      simp only [listGet?_set_ne hij hls1] at hs2
      cases hg2 : listGet? es j <;> simp only [hg2] at hs2 <;> try contradiction
      rename_i ej2
      cases hsi2 : setHole ej2 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨es12, hls2, rfl⟩
      obtain ⟨es2, hls2', hls1'⟩ := listSet?_comm hij hls1 hls2
      refine ⟨.slice es2, ?_, ?_⟩
      · simp [setHole, hg2, hsi2, hls2']
      · simp [setHole, listGet?_set_ne hij.symm hls2', hg1, hsi1, hls1']
    | borrowMut ℓ inner =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨inner1, _, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
    | loanShr ℓ snap =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨snap1, _, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
    | box p' inner =>
      cases s1 <;> simp only [setHole] at hs1 <;> try contradiction
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨inner1, _, rfl⟩
      cases s2 <;> simp only [setHole] at hs2 <;> try contradiction
    | _ => cases s1 <;> simp [setHole] at hs1
  | @cons s r1 r2 hrest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hs1 <;> try contradiction
      rename_i fi
      cases hsi1 : setHole fi r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
      rename_i fi1
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨fs1, hls1, rfl⟩
      simp only [setHole, listGet?_set_same hls1] at hs2
      cases hsi2 : setHole fi1 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
      rename_i fi12
      simp only [Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨fs12, hls2, rfl⟩
      obtain ⟨fi2, hfi2, hfi12⟩ := ih hsi1 hsi2
      have hls_eq : listSet? fs1 i fi12 = listSet? fs i fi12 := listSet?_set_same hls1
      rw [hls_eq] at hls2
      obtain ⟨fs2, hls_fs2⟩ := listSet?_isSome_of_listGet? hg fi2
      refine ⟨.tuple fs2, ?_, ?_⟩
      · simp [setHole, hg, hfi2, hls_fs2]
      · simp [setHole, listGet?_set_same hls_fs2, hfi12, listSet?_set_same hls_fs2, hls2]
    | downcast d =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i d' fs
      by_cases hd : (d == d') = true
      · simp only [hd, ↓reduceIte] at hs1
        cases hsi1 : setHole (.tuple fs) r1 u1 with
        | none => simp [hsi1] at hs1
        | some res1 =>
          cases res1 <;> simp only [hsi1] at hs1 <;> try contradiction
          rename_i fs1
          simp only [Option.some.injEq] at hs1
          subst hs1
          simp only [setHole, hd, ↓reduceIte] at hs2
          cases hsi2 : setHole (.tuple fs1) r2 u2 with
          | none => simp [hsi2] at hs2
          | some res12 =>
            cases res12 <;> simp only [hsi2] at hs2 <;> try contradiction
            rename_i fs12
            simp only [Option.some.injEq] at hs2
            subst hs2
            obtain ⟨v2_tup, hv2, hv12⟩ := ih hsi1 hsi2
            cases hrest with
            | diff _ =>
              obtain ⟨fs2, rfl⟩ := setHole_tuple_is_tuple hv2
              exact ⟨.variant d' fs2, by simp [setHole, hd, hv2], by simp [setHole, hd, hv12]⟩
            | cons _ =>
              obtain ⟨fs2, rfl⟩ := setHole_tuple_is_tuple hv2
              exact ⟨.variant d' fs2, by simp [setHole, hd, hv2], by simp [setHole, hd, hv12]⟩
      · simp [hd] at hs1
    | index i =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hs1 <;> try contradiction
        rename_i ei
        cases hsi1 : setHole ei r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
        rename_i ei1
        simp only [Option.map_eq_some_iff] at hs1
        rcases hs1 with ⟨es1, hls1, rfl⟩
        simp only [setHole, listGet?_set_same hls1] at hs2
        cases hsi2 : setHole ei1 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
        rename_i ei12
        simp only [Option.map_eq_some_iff] at hs2
        rcases hs2 with ⟨es12, hls2, rfl⟩
        obtain ⟨ei2, hei2, hei12⟩ := ih hsi1 hsi2
        have hls_eq : listSet? es1 i ei12 = listSet? es i ei12 := listSet?_set_same hls1
        rw [hls_eq] at hls2
        obtain ⟨es2, hls_es2⟩ := listSet?_isSome_of_listGet? hg ei2
        refine ⟨.array es2, ?_, ?_⟩
        · simp [setHole, hg, hei2, hls_es2]
        · simp [setHole, listGet?_set_same hls_es2, hei12, listSet?_set_same hls_es2, hls2]
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hs1 <;> try contradiction
        rename_i ei
        cases hsi1 : setHole ei r1 u1 <;> simp only [hsi1] at hs1 <;> try contradiction
        rename_i ei1
        simp only [Option.map_eq_some_iff] at hs1
        rcases hs1 with ⟨es1, hls1, rfl⟩
        simp only [setHole, listGet?_set_same hls1] at hs2
        cases hsi2 : setHole ei1 r2 u2 <;> simp only [hsi2] at hs2 <;> try contradiction
        rename_i ei12
        simp only [Option.map_eq_some_iff] at hs2
        rcases hs2 with ⟨es12, hls2, rfl⟩
        obtain ⟨ei2, hei2, hei12⟩ := ih hsi1 hsi2
        have hls_eq : listSet? es1 i ei12 = listSet? es i ei12 := listSet?_set_same hls1
        rw [hls_eq] at hls2
        obtain ⟨es2, hls_es2⟩ := listSet?_isSome_of_listGet? hg ei2
        refine ⟨.slice es2, ?_, ?_⟩
        · simp [setHole, hg, hei2, hls_es2]
        · simp [setHole, listGet?_set_same hls_es2, hei12, listSet?_set_same hls_es2, hls2]
    | borrowMut =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i ℓ inner
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨inner1, hsi1, rfl⟩
      simp only [setHole, Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨inner12, hsi2, rfl⟩
      obtain ⟨inner2, hi2, hi12⟩ := ih hsi1 hsi2
      exact ⟨.borrowMut ℓ inner2, by simp [setHole, hi2], by simp [setHole, hi12]⟩
    | loanShr =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i ℓ snap
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨snap1, hsi1, rfl⟩
      simp only [setHole, Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨snap12, hsi2, rfl⟩
      obtain ⟨snap2, hs2', hs12'⟩ := ih hsi1 hsi2
      exact ⟨.loanShr ℓ snap2, by simp [setHole, hs2'], by simp [setHole, hs12']⟩
    | box =>
      cases v <;> simp only [setHole] at hs1 <;> try contradiction
      rename_i p' inner
      simp only [Option.map_eq_some_iff] at hs1
      rcases hs1 with ⟨inner1, hsi1, rfl⟩
      simp only [setHole, Option.map_eq_some_iff] at hs2
      rcases hs2 with ⟨inner12, hsi2, rfl⟩
      obtain ⟨inner2, hi2, hi12⟩ := ih hsi1 hsi2
      exact ⟨.box p' inner2, by simp [setHole, hi2], by simp [setHole, hi12]⟩

/-! ### Preservation of Value Predicates -/

theorem hasOuterLoan_of_getHole_pure {v u : LLBCVal} {h : ValHole}
    (hp : h.isPureProj = true)
    (hget : getHole v h = some u)
    (houter : u.hasOuterLoan = true) :
    v.hasOuterLoan = true := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; exact houter
  | cons s rest ih =>
    simp only [ValHole.isPureProj_cons, Bool.and_eq_true] at hp
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      simp only [LLBCVal.hasOuterLoan_tuple]
      exact listAny_of_listGet? hg (ih hp.2 hget)
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i d' fs
      split at hget <;> try contradiction
      simpa using ih hp.2 hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        simp only [LLBCVal.hasOuterLoan_array]
        exact listAny_of_listGet? hg (ih hp.2 hget)
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        simp only [LLBCVal.hasOuterLoan_slice]
        exact listAny_of_listGet? hg (ih hp.2 hget)
    | borrowMut | loanShr | box => simp at hp

theorem hasOuterLoan_setHole_false {v u v' : LLBCVal} {h : ValHole}
    (hv : v.hasOuterLoan = false)
    (hu : u.hasOuterLoan = false)
    (hset : setHole v h u = some v') :
    v'.hasOuterLoan = false := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; exact hu
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [LLBCVal.hasOuterLoan_tuple] at hv ⊢
      have hfi : fi.hasOuterLoan = false := by
        cases h : fi.hasOuterLoan
        · rfl
        · exact absurd (listAny_of_listGet? hg h) (by simp [hv])
      exact listAny_eq_false_of_listSet? hv (ih hfi hs) hls
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      split at hset <;> try contradiction
      cases hs : setHole (.tuple fs) rest u with
      | none => simp [hs] at hset
      | some res =>
        cases res <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.some.injEq] at hset
        subst hset
        simp only [LLBCVal.hasOuterLoan_variant] at hv ⊢
        simpa using ih (by simpa using hv) hs
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasOuterLoan_array] at hv ⊢
        have hei : ei.hasOuterLoan = false := by
          cases h : ei.hasOuterLoan
          · rfl
          · exact absurd (listAny_of_listGet? hg h) (by simp [hv])
        exact listAny_eq_false_of_listSet? hv (ih hei hs) hls
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasOuterLoan_slice] at hv ⊢
        have hei : ei.hasOuterLoan = false := by
          cases h : ei.hasOuterLoan
          · rfl
          · exact absurd (listAny_of_listGet? hg h) (by simp [hv])
        exact listAny_eq_false_of_listSet? hv (ih hei hs) hls
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨_, _, rfl⟩
      rfl
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨_, _, rfl⟩
      rfl

theorem hasNoLoanShr_getHole {v u : LLBCVal} {h : ValHole}
    (hv : v.hasNoLoanShr = true)
    (hget : getHole v h = some u) :
    u.hasNoLoanShr = true := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; exact hv
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      split at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget

theorem hasNoLoanShr_setHole {v u v' : LLBCVal} {h : ValHole}
    (hv : v.hasNoLoanShr = true)
    (hu : u.hasNoLoanShr = true)
    (hset : setHole v h u = some v') :
    v'.hasNoLoanShr = true := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; exact hu
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [LLBCVal.hasNoLoanShr_tuple] at hv ⊢
      exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      split at hset <;> try contradiction
      cases hs : setHole (.tuple fs) rest u with
      | none => simp [hs] at hset
      | some res =>
        cases res <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.some.injEq] at hset
        subst hset
        simp only [LLBCVal.hasNoLoanShr_variant] at hv ⊢
        simpa using ih (by simpa using hv) hs
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoLoanShr_array] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoLoanShr_slice] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoLoanShr_borrowMut] at hv ⊢
      exact ih hv hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoLoanShr_box] at hv ⊢
      exact ih hv hs

theorem hasNoLoans_getHole {v u : LLBCVal} {h : ValHole}
    (hv : v.hasNoLoans = true)
    (hget : getHole v h = some u) :
    u.hasNoLoans = true := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; exact hv
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      split at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget

theorem hasNoLoans_setHole {v u v' : LLBCVal} {h : ValHole}
    (hv : v.hasNoLoans = true)
    (hu : u.hasNoLoans = true)
    (hset : setHole v h u = some v') :
    v'.hasNoLoans = true := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; exact hu
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [LLBCVal.hasNoLoans_tuple] at hv ⊢
      exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      split at hset <;> try contradiction
      cases hs : setHole (.tuple fs) rest u with
      | none => simp [hs] at hset
      | some res =>
        cases res <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.some.injEq] at hset
        subst hset
        simp only [LLBCVal.hasNoLoans_variant] at hv ⊢
        simpa using ih (by simpa using hv) hs
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoLoans_array] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoLoans_slice] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoLoans_borrowMut] at hv ⊢
      exact ih hv hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoLoans_box] at hv ⊢
      exact ih hv hs

theorem hasNoBot_getHole {v u : LLBCVal} {h : ValHole}
    (hv : v.hasNoBot = true)
    (hget : getHole v h = some u) :
    u.hasNoBot = true := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; exact hv
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      split at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget

theorem hasNoBot_setHole {v u v' : LLBCVal} {h : ValHole}
    (hv : v.hasNoBot = true)
    (hu : u.hasNoBot = true)
    (hset : setHole v h u = some v') :
    v'.hasNoBot = true := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; exact hu
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [LLBCVal.hasNoBot_tuple] at hv ⊢
      exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      split at hset <;> try contradiction
      cases hs : setHole (.tuple fs) rest u with
      | none => simp [hs] at hset
      | some res =>
        cases res <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.some.injEq] at hset
        subst hset
        simp only [LLBCVal.hasNoBot_variant] at hv ⊢
        simpa using ih (by simpa using hv) hs
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoBot_array] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.hasNoBot_slice] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoBot_borrowMut] at hv ⊢
      exact ih hv hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨snap', hs, rfl⟩
      simp only [LLBCVal.hasNoBot_loanShr] at hv ⊢
      exact ih hv hs
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.hasNoBot_box] at hv ⊢
      exact ih hv hs

theorem isUnshared_getHole {v u : LLBCVal} {h : ValHole}
    (hv : v.isUnshared = true)
    (hget : getHole v h = some u) :
    u.isUnshared = true := by
  induction h generalizing v with
  | nil =>
    simp only [getHole_nil, Option.some.injEq] at hget
    subst hget; exact hv
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hget <;> try contradiction
      exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | downcast d =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      split at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | index i =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hget <;> try contradiction
        exact ih (listAll_of_listGet? (by simpa using hv) hg) hget
    | borrowMut =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget
    | loanShr =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
    | box =>
      cases v <;> simp only [getHole] at hget <;> try contradiction
      exact ih (by simpa using hv) hget

theorem isUnshared_setHole {v u v' : LLBCVal} {h : ValHole}
    (hv : v.isUnshared = true)
    (hu : u.isUnshared = true)
    (hset : setHole v h u = some v') :
    v'.isUnshared = true := by
  induction h generalizing v v' with
  | nil =>
    simp only [setHole_nil, Option.some.injEq] at hset
    subst hset; exact hu
  | cons s rest ih =>
    cases s with
    | field i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i fs
      cases hg : listGet? fs i <;> simp only [hg] at hset <;> try contradiction
      rename_i fi
      cases hs : setHole fi rest u <;> simp only [hs] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨fs', hls, rfl⟩
      simp only [LLBCVal.isUnshared_tuple] at hv ⊢
      exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | downcast d =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      rename_i d' fs
      split at hset <;> try contradiction
      cases hs : setHole (.tuple fs) rest u with
      | none => simp [hs] at hset
      | some res =>
        cases res <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.some.injEq] at hset
        subst hset
        simp only [LLBCVal.isUnshared_variant] at hv ⊢
        simpa using ih (by simpa using hv) hs
    | index i =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.isUnshared_array] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
      · rename_i es
        cases hg : listGet? es i <;> simp only [hg] at hset <;> try contradiction
        rename_i ei
        cases hs : setHole ei rest u <;> simp only [hs] at hset <;> try contradiction
        simp only [Option.map_eq_some_iff] at hset
        rcases hset with ⟨es', hls, rfl⟩
        simp only [LLBCVal.isUnshared_slice] at hv ⊢
        exact listAll_of_listSet? hv (ih (listAll_of_listGet? hv hg) hs) hls
    | borrowMut =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.isUnshared_borrowMut] at hv ⊢
      exact ih hv hs
    | loanShr =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
    | box =>
      cases v <;> simp only [setHole] at hset <;> try contradiction
      simp only [Option.map_eq_some_iff] at hset
      rcases hset with ⟨inner', hs, rfl⟩
      simp only [LLBCVal.isUnshared_box] at hv ⊢
      exact ih hv hs

end LLBC
