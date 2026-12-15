/-
  Wave-6A Shared AoC Standard Library Specifications: Layer-2 `HashMap<K, V, S, A>`,
  `hash_map::IntoIter<K, V, A>`, & `hash_map::Entry<'a, K, V, A>` Refinement
  (`Aeneas.Stdlib.HashMapHiRel`, `M85d`, Part 1).

  Models `std::collections::hash::map::HashMap<K, V, RandomState, Global>` (`Aoc2024Day11` `TD[7]`,
  `Aoc2018Day09` `TD[9]`, `48B`, `Cl = 9`), `std::collections::hash::map::IntoIter<K, V, Global>`
  (`Aoc2018Day09` `TD[12]`, `64B`, `Cl = 7`), and
  `std::collections::hash::map::Entry<'a, K, V, Global>` (`R = 1`, `mutRegions = [0]`, `Cl = 7`):
  - **Section 1**: Pure & effectful association-list algebra (`HashMapEntryVal`, `LawfulEqBy`,
      `NoDupKeysBy`, `assocGetBy`, `assocLookupBy`, `assocInsertBy`, `assocSplitBy`,
      `CoreBorrowMethods`, `assocGetItree`, `assocLookupItree`, `assocInsertItree`,
      `assocSplitItree`, `hashMapEntryItree`, `hashMapEntryOrDefaultItree`,
      `hashMapEntryOrInsertItree`), preserving existing stored keys on hit (`[P2-AOC-1]`).
  - **Section 2**: Real Charon `0.1.341` single-allocation `AssocBackingHeader` heap backing
      (`extractHashMapHeader?`, `extractHashMapIntoIterHeader?`, `assocBackingOwnRel`,
      `assocBackingShrRel`, aligned `(K, V)` slot layout, and fractionality — `[P1-HM-1]`).
  - **Section 3**: `HashMapSemBridge`, canonical `48B` `HashMap` & `64B` `IntoIter` `X86_64`
      `SemTyInterp`s, and 0-step `assocMapHiTyRelWithSem` / `hashMapHiTyRelWithSem` /
      `hashMapIntoIterHiTyRelWithSem`.
  - **Section 4**: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, `PlaceInboundsFor`,
      `isHashMapTypeDecl` / `isHashMapIntoIterTypeDecl` / `isHashMapEntryTypeDecl`,
      `adtMapWithHashMapAll`, `evalHiCarrier` lemmas, `AssocMapBridgeRel`, and `SymEraseCompat`
      supporting Charon `0.1.341` `Cl = 9` / `Cl = 7` trait clauses.
  - **Section 5**: Composable `OpaqueBorrowAdtSpec.orElse`, resourceful single-allocation value
      borrow accessors (`assocBackingShrRel_get_some_acc`, `assocBackingOwnRel_split_val_acc`), and
      `mkAssocEntryOpaqueBorrowAdtSpec` carrying `val_valid` (`[P2-HM-2]`).
  - **Section 6**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.VecHiRel
import Proofs.Aeneas.Stdlib.SliceAndIterOpsWP

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.Stdlib

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.Std _root_.Aeneas.HiRel _root_.Aeneas.IrisWP _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Association-List & `HashMapEntryVal` Logical Algebra -/

section HashMapAssocAlgebra

/-- Logical carrier for `std::collections::hash::map::Entry<'a, K, V, A>` (and reusable for
    `BTreeMap`'s `Entry`), tracking the surrounding split `(orig, before, after)` alongside `(key, val)`
    so `e.toList` reassembles the full map state self-containedly across `ownProjSlot?`:
    - `occupied before key val after`: key already existed between `before` and `after` with value `val`;
    - `vacant orig before key none after`: key was absent (`orig` untouched if dropped without insertion);
    - `vacant orig before key (some val) after`: key was absent and `or_default` inserted `val` between `before` and `after`. -/
inductive HashMapEntryVal (K V : Type) : Type where
  | occupied (before : List (K × V)) (key : K) (val : V) (after : List (K × V))
  | vacant   (orig before : List (K × V)) (key : K) (val : Option V) (after : List (K × V))
  deriving DecidableEq, Repr

namespace HashMapEntryVal

def keyOf {K V : Type} : HashMapEntryVal K V → K
  | .occupied _ k _ _ => k
  | .vacant _ _ k _ _ => k

/-- Self-contained map state represented by `e : HashMapEntryVal K V` (`orig` when untouched `.vacant`,
    `before ++ (key, val) :: after` when occupied or populated). -/
def toList {K V : Type} : HashMapEntryVal K V → List (K × V)
  | .occupied before k' v' after        => before ++ (k', v') :: after
  | .vacant _ before k' (some v') after => before ++ (k', v') :: after
  | .vacant orig _ _ none _             => orig

/-- Compatibility alias for `toList` when reassembling around split `(origEntries, before, after)`. -/
abbrev reassemble {K V : Type} (_origEntries _before _after : List (K × V))
    (e : HashMapEntryVal K V) : List (K × V) :=
  e.toList

@[simp] theorem toList_occupied {K V : Type}
    (before after : List (K × V)) (k' : K) (v' : V) :
    toList (.occupied before k' v' after) = before ++ (k', v') :: after := rfl

@[simp] theorem toList_vacant_some {K V : Type}
    (orig before after : List (K × V)) (k' : K) (v' : V) :
    toList (.vacant orig before k' (some v') after) = before ++ (k', v') :: after := rfl

@[simp] theorem toList_vacant_none {K V : Type}
    (orig before after : List (K × V)) (k' : K) :
    toList (.vacant orig before k' none after) = orig := rfl

end HashMapEntryVal

/-- Lawfulness of a boolean key-equality predicate `eqK : K → K → Bool` (`eqK a b = true ↔ a = b`). -/
structure LawfulEqBy {K : Type} (eqK : K → K → Bool) : Prop where
  eq_iff : ∀ a b : K, eqK a b = true ↔ a = b

namespace LawfulEqBy

theorem refl {K : Type} {eqK : K → K → Bool} (h : LawfulEqBy eqK) (a : K) :
    eqK a a = true :=
  (h.eq_iff a a).mpr rfl

theorem eq_false_iff {K : Type} {eqK : K → K → Bool} (h : LawfulEqBy eqK) (a b : K) :
    eqK a b = false ↔ a ≠ b := by
  cases heq : eqK a b with
  | false =>
    simp only [true_iff]
    intro hab
    have ht := (h.eq_iff a b).mpr hab
    rw [heq] at ht; cases ht
  | true =>
    simp only [Bool.true_eq_false, false_iff, Classical.not_not]
    exact (h.eq_iff a b).mp heq

theorem symm_bool {K : Type} {eqK : K → K → Bool} (h : LawfulEqBy eqK) (a b : K) :
    eqK a b = eqK b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [(h.eq_false_iff a b).mpr hab, (h.eq_false_iff b a).mpr (Ne.symm hab)]

end LawfulEqBy

theorem lawfulEqBy_of_decEq (K : Type) [DecidableEq K] :
    LawfulEqBy (fun a b : K => decide (a = b)) where
  eq_iff _ _ := decide_eq_true_iff

theorem lawfulEqBy_of_lawfulBEq (K : Type) [BEq K] [LawfulBEq K] :
    LawfulEqBy (fun a b : K => a == b) where
  eq_iff _ _ := beq_iff_eq

/-- Component-wise boolean equality on pairs `(A × B)` (e.g. `(u64, usize)` in `Aoc2024Day11`). -/
def pairEqBy {A B : Type} (eqA : A → A → Bool) (eqB : B → B → Bool)
    (p₁ p₂ : A × B) : Bool :=
  eqA p₁.1 p₂.1 && eqB p₁.2 p₂.2

theorem pairEqBy_lawful {A B : Type} {eqA : A → A → Bool} {eqB : B → B → Bool}
    (hA : LawfulEqBy eqA) (hB : LawfulEqBy eqB) :
    LawfulEqBy (pairEqBy eqA eqB) where
  eq_iff p₁ p₂ := by
    rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
    simp [pairEqBy, Bool.and_eq_true, hA.eq_iff, hB.eq_iff]

/-- Pairwise distinct keys under `eqK`. -/
def NoDupKeysBy {K V : Type} (eqK : K → K → Bool) (entries : List (K × V)) : Prop :=
  List.Pairwise (fun a b => eqK a.1 b.1 = false) entries

@[simp] theorem noDupKeysBy_nil {K V : Type} (eqK : K → K → Bool) :
    NoDupKeysBy eqK ([] : List (K × V)) :=
  List.Pairwise.nil

theorem noDupKeysBy_cons_iff {K V : Type} {eqK : K → K → Bool}
    {p : K × V} {rest : List (K × V)} :
    NoDupKeysBy eqK (p :: rest) ↔
      (∀ q ∈ rest, eqK p.1 q.1 = false) ∧ NoDupKeysBy eqK rest :=
  List.pairwise_cons

/-- Pure query lookup `HashMap::get(&self, q: &Q) -> Option<&V>` via `borrow : K → KQ` and
    `eqQ : KQ → Q → Bool` (matching `AocStd.assocGetM` 1-to-1). -/
def assocGetBy {K V KQ Q : Type} (borrow : K → KQ) (eqQ : KQ → Q → Bool) (q : Q) :
    List (K × V) → Option V
  | [] => none
  | (k, v) :: rest => if eqQ (borrow k) q then some v else assocGetBy borrow eqQ q rest

/-- Pure direct-key lookup `assocLookupBy eqK k entries` (`Q = K`, `borrow = id`). -/
def assocLookupBy {K V : Type} (eqK : K → K → Bool) (k : K) :
    List (K × V) → Option V
  | [] => none
  | (k', v) :: rest => if eqK k' k then some v else assocLookupBy eqK k rest

@[simp] theorem assocGetBy_nil {K V KQ Q : Type} (borrow : K → KQ) (eqQ : KQ → Q → Bool) (q : Q) :
    assocGetBy borrow eqQ q ([] : List (K × V)) = none := rfl

@[simp] theorem assocLookupBy_nil {K V : Type} (eqK : K → K → Bool) (k : K) :
    assocLookupBy eqK k ([] : List (K × V)) = none := rfl

@[simp] theorem assocGetBy_id_eq_assocLookupBy {K V : Type}
    (eqK : K → K → Bool) (k : K) :
    ∀ entries : List (K × V), assocGetBy id eqK k entries = assocLookupBy eqK k entries
  | [] => rfl
  | (k', v) :: rest => by
    unfold assocGetBy assocLookupBy
    dsimp only [id]
    by_cases hc : eqK k' k = true
    · simp [hc]
    · simp [hc, assocGetBy_id_eq_assocLookupBy eqK k rest]

theorem assocLookupBy_append {K V : Type} (eqK : K → K → Bool) (k : K) :
    ∀ (xs ys : List (K × V)),
      assocLookupBy eqK k (xs ++ ys) =
        match assocLookupBy eqK k xs with
        | some v => some v
        | none   => assocLookupBy eqK k ys
  | [], _ => rfl
  | (k', v) :: xs, ys => by
    simp only [List.cons_append, assocLookupBy]
    cases eqK k' k with
    | true => rfl
    | false => exact assocLookupBy_append eqK k xs ys

theorem assocLookupBy_eq_none_of_forall_false {K V : Type} (eqK : K → K → Bool) (k : K) :
    ∀ {xs : List (K × V)}, (∀ p ∈ xs, eqK p.1 k = false) → assocLookupBy eqK k xs = none
  | [], _ => rfl
  | (k', v) :: xs, hall => by
    simp only [assocLookupBy, hall (k', v) (.head _), Bool.false_eq_true, ↓reduceIte]
    exact assocLookupBy_eq_none_of_forall_false eqK k (fun p hp => hall p (.tail _ hp))

/-- Pure `HashMap::insert(&mut self, k, v) -> Option<V>`:
    updates the value of the first entry matching `k` in-place while preserving the existing stored
    key `k'` (matching Rust `HashMap::insert` semantics, `[P2-AOC-1]`) and returning `some v_old`,
    or appends `[(k, v)]` at the end returning `none`. -/
def assocInsertBy {K V : Type} (eqK : K → K → Bool) (k : K) (v : V) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    if eqK k' k then
      (some v', (k', v) :: rest)
    else
      let r := assocInsertBy eqK k v rest
      (r.1, (k', v') :: r.2)

@[simp] theorem assocInsertBy_nil {K V : Type} (eqK : K → K → Bool) (k : K) (v : V) :
    assocInsertBy eqK k v ([] : List (K × V)) = (none, [(k, v)]) := rfl

theorem assocInsertBy_fst_eq_assocLookupBy {K V : Type} (eqK : K → K → Bool) (k : K) (v : V) :
    ∀ entries : List (K × V),
      (assocInsertBy eqK k v entries).1 = assocLookupBy eqK k entries
  | [] => rfl
  | (k', v') :: rest => by
    simp only [assocInsertBy, assocLookupBy]
    cases eqK k' k with
    | true => rfl
    | false => exact assocInsertBy_fst_eq_assocLookupBy eqK k v rest

theorem assocLookupBy_assocInsertBy_self {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) (k : K) (v : V) :
    ∀ entries : List (K × V),
      assocLookupBy eqK k (assocInsertBy eqK k v entries).2 = some v
  | [] => by simp [assocInsertBy, assocLookupBy, hlaw.refl k]
  | (k', v') :: rest => by
    simp only [assocInsertBy]
    cases hkk : eqK k' k with
    | true => simp [assocLookupBy, hkk]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, assocLookupBy, hkk]
      exact assocLookupBy_assocInsertBy_self hlaw k v rest

theorem assocLookupBy_assocInsertBy_ne {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) (k q : K) (v : V) (hne : eqK k q = false) :
    ∀ entries : List (K × V),
      assocLookupBy eqK q (assocInsertBy eqK k v entries).2 = assocLookupBy eqK q entries
  | [] => by simp [assocInsertBy, assocLookupBy, hne]
  | (k', v') :: rest => by
    simp only [assocInsertBy]
    cases hkk : eqK k' k with
    | true =>
      have hk_eq : k' = k := (hlaw.eq_iff k' k).mp hkk
      subst hk_eq
      simp [assocLookupBy, hne]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, assocLookupBy]
      cases eqK k' q with
      | true => rfl
      | false => exact assocLookupBy_assocInsertBy_ne hlaw k q v hne rest

theorem mem_keys_assocInsertBy {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) (k : K) (v : V) :
    ∀ (entries : List (K × V)) (p : K × V),
      p ∈ (assocInsertBy eqK k v entries).2 → p.1 = k ∨ ∃ v₀, (p.1, v₀) ∈ entries
  | [], p, hp => by
    simp only [assocInsertBy, List.mem_singleton] at hp
    subst hp; exact Or.inl rfl
  | (k', v') :: rest, p, hp => by
    simp only [assocInsertBy] at hp
    cases hkk : eqK k' k with
    | true =>
      simp only [hkk, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact Or.inr ⟨v', .head _⟩
      · rcases p with ⟨pk, pv⟩; exact Or.inr ⟨pv, .tail _ hmem⟩
    | false =>
      simp only [hkk, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact Or.inr ⟨v', .head _⟩
      · rcases mem_keys_assocInsertBy hlaw k v rest p hmem with hk | ⟨v₀, hv₀⟩
        · exact Or.inl hk
        · exact Or.inr ⟨v₀, .tail _ hv₀⟩

theorem noDupKeysBy_assocInsertBy {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) (k : K) (v : V) :
    ∀ {entries : List (K × V)},
      NoDupKeysBy eqK entries → NoDupKeysBy eqK (assocInsertBy eqK k v entries).2
  | [], _ => List.pairwise_singleton _ (k, v)
  | (k', v') :: rest, hnd => by
    rw [noDupKeysBy_cons_iff] at hnd
    simp only [assocInsertBy]
    cases hkk : eqK k' k with
    | true =>
      simp only [↓reduceIte, noDupKeysBy_cons_iff]
      exact ⟨hnd.1, hnd.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, noDupKeysBy_cons_iff]
      refine ⟨fun q hq => ?_, noDupKeysBy_assocInsertBy hlaw k v hnd.2⟩
      rcases mem_keys_assocInsertBy hlaw k v rest q hq with hqk | ⟨v₀, hv₀⟩
      · rw [hqk]; exact hkk
      · exact hnd.1 (q.1, v₀) hv₀

/-- Pure split for `HashMap::entry(&mut self, k)` preserving the existing stored key `k'` on hit
    (`[P2-AOC-1]`): splits `entries` at the first pair matching `k` into
    `(before, some (k', v_cur), after)`, or `(entries, none, [])` if `k` is absent. -/
def assocSplitBy {K V : Type} (eqK : K → K → Bool) (k : K) :
    List (K × V) → List (K × V) × Option (K × V) × List (K × V)
  | [] => ([], none, [])
  | (k', v') :: rest =>
    if eqK k' k then
      ([], some (k', v'), rest)
    else
      let (before, cur, after) := assocSplitBy eqK k rest
      ((k', v') :: before, cur, after)

@[simp] theorem assocSplitBy_nil {K V : Type} (eqK : K → K → Bool) (k : K) :
    assocSplitBy eqK k ([] : List (K × V)) = ([], none, []) := rfl

theorem assocSplitBy_snd_fst_map_snd_eq_assocLookupBy {K V : Type} (eqK : K → K → Bool) (k : K) :
    ∀ entries : List (K × V),
      ((assocSplitBy eqK k entries).2.1).map Prod.snd = assocLookupBy eqK k entries
  | [] => rfl
  | (k', v') :: rest => by
    simp only [assocSplitBy, assocLookupBy]
    cases eqK k' k with
    | true => rfl
    | false => exact assocSplitBy_snd_fst_map_snd_eq_assocLookupBy eqK k rest

theorem assocSplitBy_spec_some {K V : Type} (eqK : K → K → Bool) (k : K) :
    ∀ {entries before after : List (K × V)} {k₀ : K} {v₀ : V},
      assocSplitBy eqK k entries = (before, some (k₀, v₀), after) →
      eqK k₀ k = true ∧
        entries = before ++ (k₀, v₀) :: after ∧
        (∀ p ∈ before, eqK p.1 k = false)
  | [], _, _, _, _, h => by simp [assocSplitBy] at h
  | (k', v') :: rest, before, after, k₀, v₀, h => by
    simp only [assocSplitBy] at h
    cases hkk : eqK k' k with
    | true =>
      rw [hkk] at h; simp only [↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨hkk, rfl, fun _ hp => nomatch hp⟩
    | false =>
      rw [hkk] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases hsp : assocSplitBy eqK k rest with ⟨b', c', a'⟩
      rw [hsp] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hc, rfl⟩
      subst hc
      obtain ⟨hk₀, hrest_eq, hbef⟩ := assocSplitBy_spec_some eqK k hsp
      refine ⟨hk₀, by rw [hrest_eq]; rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hkk
      · exact hbef p htl

theorem assocSplitBy_spec_none {K V : Type} (eqK : K → K → Bool) (k : K) :
    ∀ {entries before after : List (K × V)},
      assocSplitBy eqK k entries = (before, none, after) →
      before = entries ∧ after = [] ∧ (∀ p ∈ entries, eqK p.1 k = false)
  | [], before, after, h => by
    simp only [assocSplitBy, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.2.symm, fun _ hp => nomatch hp⟩
  | (k', v') :: rest, before, after, h => by
    simp only [assocSplitBy] at h
    cases hkk : eqK k' k with
    | true => rw [hkk] at h; simp at h
    | false =>
      rw [hkk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases hsp : assocSplitBy eqK k rest with ⟨b', c', a'⟩
      rw [hsp] at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hc, rfl⟩
      subst hc
      obtain ⟨rfl, rfl, hall⟩ := assocSplitBy_spec_none eqK k hsp
      refine ⟨rfl, rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hkk
      · exact hall p htl

theorem assocLookupBy_before_cons_after_self {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) {before after : List (K × V)} {k : K} (v_new : V)
    (hbef : ∀ p ∈ before, eqK p.1 k = false) :
    assocLookupBy eqK k (before ++ (k, v_new) :: after) = some v_new := by
  rw [assocLookupBy_append, assocLookupBy_eq_none_of_forall_false eqK k hbef]
  simp [assocLookupBy, hlaw.refl k]

theorem assocLookupBy_before_cons_after_ne {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) {before after : List (K × V)} {k₀ k q : K} {v₀ : V} (v_new : V)
    (hk₀ : eqK k₀ k = true) (hne : eqK k q = false) :
    assocLookupBy eqK q (before ++ (k, v_new) :: after) =
      assocLookupBy eqK q (before ++ (k₀, v₀) :: after) := by
  have hk_eq : k₀ = k := (hlaw.eq_iff k₀ k).mp hk₀
  subst hk_eq
  rw [assocLookupBy_append, assocLookupBy_append]
  cases assocLookupBy eqK q before with
  | some v => rfl
  | none => simp [assocLookupBy, hne]

theorem assocLookupBy_append_singleton_ne {K V : Type}
    (eqK : K → K → Bool) (entries : List (K × V)) {k q : K} (v_new : V)
    (hne : eqK k q = false) :
    assocLookupBy eqK q (entries ++ [(k, v_new)]) = assocLookupBy eqK q entries := by
  rw [assocLookupBy_append]
  cases assocLookupBy eqK q entries with
  | some v => rfl
  | none => simp [assocLookupBy, hne]

theorem noDupKeysBy_replace_split {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) {before after : List (K × V)} {k₀ k : K} {v₀ : V} (v_new : V)
    (hk₀ : eqK k₀ k = true)
    (hnd : NoDupKeysBy eqK (before ++ (k₀, v₀) :: after)) :
    NoDupKeysBy eqK (before ++ (k, v_new) :: after) := by
  have hk_eq : k₀ = k := (hlaw.eq_iff k₀ k).mp hk₀
  subst hk_eq
  unfold NoDupKeysBy at hnd ⊢
  rw [List.pairwise_append] at hnd ⊢
  rcases hnd with ⟨hpb, hpa, hrel⟩
  rw [List.pairwise_cons] at hpa
  refine ⟨hpb, List.pairwise_cons.mpr ⟨hpa.1, hpa.2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | hba
  · exact hrel a ha (k₀, v₀) (.head _)
  · exact hrel a ha b (.tail _ hba)

theorem noDupKeysBy_append_fresh {K V : Type} {eqK : K → K → Bool}
    (hlaw : LawfulEqBy eqK) {entries : List (K × V)} {k : K} (v_new : V)
    (hnd : NoDupKeysBy eqK entries)
    (hfresh : ∀ p ∈ entries, eqK p.1 k = false) :
    NoDupKeysBy eqK (entries ++ [(k, v_new)]) := by
  unfold NoDupKeysBy at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ (k, v_new), fun a ha b hb => ?_⟩
  rcases List.mem_singleton.mp hb with rfl
  have _ := hlaw
  exact hfresh a ha

/-! ### Effectful `ITree` Dictionary Operations (`CoreBorrowMethods` & `CorePartialEqMethods`) -/

/-- Effectful `core::borrow::Borrow<Borrowed>::borrow(&self) -> &Borrowed` dictionary. -/
structure CoreBorrowMethods (Eff : _root_.ITree.Effect.{0}) (K KQ : Type) where
  borrowItree : K → _root_.ITree.ITree (termE ⊕ₑ Eff) KQ

namespace CoreBorrowMethods

def id {Eff : _root_.ITree.Effect.{0}} (K : Type) : CoreBorrowMethods Eff K K where
  borrowItree k := Pure.pure k

@[simp] theorem id_borrowItree {Eff : _root_.ITree.Effect.{0}} {K : Type} (k : K) :
    (CoreBorrowMethods.id (Eff := Eff) K).borrowItree k = Pure.pure k := rfl

end CoreBorrowMethods

/-- Cross-type `PartialEq<Q>` dictionary (`eqItree : KQ → Q → ITree (termE ⊕ₑ Eff) Bool`). -/
structure CoreHeteroPartialEqMethods (Eff : _root_.ITree.Effect.{0}) (KQ Q : Type) where
  eqItree : KQ → Q → _root_.ITree.ITree (termE ⊕ₑ Eff) Bool

namespace CoreHeteroPartialEqMethods

def ofHom {Eff : _root_.ITree.Effect.{0}} {K : Type}
    (peq : CorePartialEqMethods Eff K) : CoreHeteroPartialEqMethods Eff K K where
  eqItree := peq.eqItree

def ofBoolEq {Eff : _root_.ITree.Effect.{0}} {KQ Q : Type}
    (eqQ : KQ → Q → Bool) : CoreHeteroPartialEqMethods Eff KQ Q where
  eqItree a b := Pure.pure (eqQ a b)

@[simp] theorem ofBoolEq_eqItree {Eff : _root_.ITree.Effect.{0}} {KQ Q : Type}
    (eqQ : KQ → Q → Bool) (a : KQ) (b : Q) :
    (ofBoolEq (Eff := Eff) eqQ).eqItree a b = Pure.pure (eqQ a b) := rfl

@[simp] theorem ofHom_ofPure {Eff : _root_.ITree.Effect.{0}} {K : Type}
    (eqK : K → K → Bool) :
    ofHom (CorePartialEqMethods.ofPure (Eff := Eff) eqK) = ofBoolEq (Eff := Eff) eqK := rfl

end CoreHeteroPartialEqMethods

/-- Effectful `HashMap::get` association-list scan (matching `AocStd.assocGetM` 1-to-1). -/
def assocGetItree {Eff : _root_.ITree.Effect.{0}} {K V KQ Q : Type}
    (bor : CoreBorrowMethods Eff K KQ) (peq : CoreHeteroPartialEqMethods Eff KQ Q) (q : Q) :
    List (K × V) → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V)
  | [] => Pure.pure none
  | (k, v) :: rest =>
    bor.borrowItree k >>= fun kq =>
      peq.eqItree kq q >>= fun b =>
        if b then Pure.pure (some v) else assocGetItree bor peq q rest

/-- Effectful `assocLookupItree` (`Q = K`, `borrow = id`). -/
def assocLookupItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (k : K) :
    List (K × V) → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V)
  | [] => Pure.pure none
  | (k', v) :: rest =>
    peq.eqItree k' k >>= fun b =>
      if b then Pure.pure (some v) else assocLookupItree peq k rest

/-- Effectful `HashMap::insert` preserving the existing stored key `k'` on hit (`[P2-AOC-1]`). -/
def assocInsertItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (k : K) (v : V) :
    List (K × V) → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V × List (K × V))
  | [] => Pure.pure (none, [(k, v)])
  | (k', v') :: rest =>
    peq.eqItree k' k >>= fun b =>
      if b then
        Pure.pure (some v', (k', v) :: rest)
      else
        assocInsertItree peq k v rest >>= fun (old, rest') =>
          Pure.pure (old, (k', v') :: rest')

/-- Effectful `assocSplitItree` for `HashMap::entry` preserving stored `(k', v')` on hit (`[P2-AOC-1]`). -/
def assocSplitItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (k : K) :
    List (K × V) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V) × Option (K × V) × List (K × V))
  | [] => Pure.pure ([], none, [])
  | (k', v') :: rest =>
    peq.eqItree k' k >>= fun b =>
      if b then
        Pure.pure ([], some (k', v'), rest)
      else
        assocSplitItree peq k rest >>= fun (before, cur, after) =>
          Pure.pure ((k', v') :: before, cur, after)

/-- Effectful `HashMap::entry(&'a mut self, k)` returning `(EntryVal, backClosure)`
    (preserving stored key `k'` on `.occupied`, `[P2-AOC-1]`). -/
def hashMapEntryItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (peq : CorePartialEqMethods Eff K) (entries : List (K × V)) (k : K) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (HashMapEntryVal K V ×
        (HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)))) :=
  assocSplitItree peq k entries >>= fun (before, cur, after) =>
    let back : HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)) :=
      fun e' => Pure.pure e'.toList
    match cur with
    | some (k', v) => Pure.pure (.occupied before k' v after, back)
    | none         => Pure.pure (.vacant entries before k none after, back)

/-- Effectful `hash_map::Entry::or_default(Entry<'a, K, V, A>) -> (&'a mut V, backClosure)`
    parameterized by `defaultItree : ITree (termE ⊕ₑ Eff) V` (e.g. `Pure.pure (0 : Usize)` in
    `Aoc2018Day09`). -/
def hashMapEntryOrDefaultItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (defaultItree : _root_.ITree.ITree (termE ⊕ₑ Eff) V)
    (e : HashMapEntryVal K V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (V × (V → _root_.ITree.ITree (termE ⊕ₑ Eff) (HashMapEntryVal K V))) :=
  match e with
  | .occupied before k v after =>
    Pure.pure (v, fun v' => Pure.pure (.occupied before k v' after))
  | .vacant orig before k (some v) after =>
    Pure.pure (v, fun v' => Pure.pure (.vacant orig before k (some v') after))
  | .vacant orig before k none after =>
    defaultItree >>= fun d =>
      Pure.pure (d, fun v' => Pure.pure (.vacant orig before k (some v') after))

/-- Effectful `Entry::or_insert(Entry<'a, K, V, A>, default: V) -> (&'a mut V, backClosure)`. -/
abbrev hashMapEntryOrInsertItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (d : V) (e : HashMapEntryVal K V) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (V × (V → _root_.ITree.ITree (termE ⊕ₑ Eff) (HashMapEntryVal K V))) :=
  hashMapEntryOrDefaultItree (Pure.pure d) e

@[simp] theorem assocGetItree_ofBoolEq {Eff : _root_.ITree.Effect.{0}} {K V KQ Q : Type}
    (borrow : K → KQ) (eqQ : KQ → Q → Bool) (q : Q) :
    ∀ entries : List (K × V),
      assocGetItree (Eff := Eff) ⟨fun k => Pure.pure (borrow k)⟩
          (CoreHeteroPartialEqMethods.ofBoolEq eqQ) q entries =
        Pure.pure (assocGetBy borrow eqQ q entries)
  | [] => rfl
  | (k, v) :: rest => by
    simp only [assocGetItree, assocGetBy, CoreHeteroPartialEqMethods.ofBoolEq_eqItree]
    rw [pure_bind, pure_bind]
    cases eqQ (borrow k) q with
    | true => rfl
    | false => exact assocGetItree_ofBoolEq borrow eqQ q rest

@[simp] theorem assocLookupItree_ofPure {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (eqK : K → K → Bool) (k : K) :
    ∀ entries : List (K × V),
      assocLookupItree (CorePartialEqMethods.ofPure (Eff := Eff) eqK) k entries =
        Pure.pure (assocLookupBy eqK k entries)
  | [] => rfl
  | (k', v) :: rest => by
    unfold assocLookupItree assocLookupBy CorePartialEqMethods.ofPure
    dsimp only
    rw [pure_bind]
    cases eqK k' k with
    | true => rfl
    | false => exact assocLookupItree_ofPure eqK k rest

@[simp] theorem assocInsertItree_ofPure {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (eqK : K → K → Bool) (k : K) (v : V) :
    ∀ entries : List (K × V),
      assocInsertItree (CorePartialEqMethods.ofPure (Eff := Eff) eqK) k v entries =
        Pure.pure (assocInsertBy eqK k v entries)
  | [] => rfl
  | (k', v') :: rest => by
    rw [assocInsertItree, assocInsertBy]
    change (Pure.pure (eqK k' k) >>= _) = _
    rw [pure_bind]
    by_cases hc : eqK k' k = true
    · simp [hc]
    · simp only [hc]; rw [assocInsertItree_ofPure eqK k v rest, pure_bind]; rfl

@[simp] theorem assocSplitItree_ofPure {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (eqK : K → K → Bool) (k : K) :
    ∀ entries : List (K × V),
      assocSplitItree (CorePartialEqMethods.ofPure (Eff := Eff) eqK) k entries =
        Pure.pure (assocSplitBy eqK k entries)
  | [] => rfl
  | (k', v') :: rest => by
    rw [assocSplitItree, assocSplitBy]
    change (Pure.pure (eqK k' k) >>= _) = _
    rw [pure_bind]
    by_cases hc : eqK k' k = true
    · simp [hc]
    · simp only [hc]; rw [assocSplitItree_ofPure eqK k rest, pure_bind]; rfl

end HashMapAssocAlgebra

/-! ## Section 2: Real Charon `0.1.341` Single-Allocation `AssocBackingHeader` & Fractionality -/

section AssocBackingExtractors

/-- Deep-freeze structural well-formedness for Layer-3 container header `LLBCVal`s
    (`.tuple`, `.variant`, `.int`, `.rawPtr`). -/
def AssocValWf (v : LLBCVal) : Prop :=
  v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
    v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true ∧ v.isDeepFreezeVal = true

theorem assocValWf_int (n : Int) : AssocValWf (.int n) := by
  simp [AssocValWf, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]

theorem assocValWf_rawPtr (p : MrPtr) : AssocValWf (.rawPtr p) := by
  simp [AssocValWf, LLBCVal.hasNoOuterAdt, LLBCVal.hasNoOuterUnsafeCell]

theorem assocValWf_tuple {fs : List LLBCVal} (h : ∀ f ∈ fs, AssocValWf f) :
    AssocValWf (.tuple fs) := by
  simp only [AssocValWf, LLBCVal.isUnshared_tuple, LLBCVal.hasNoLoans_tuple, LLBCVal.hasNoBot_tuple,
    LLBCVal.isDeepFreezeVal_tuple, List.all_eq_true]
  refine ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2.1, fun f hf => (h f hf).2.2.1, ?_, ?_,
    fun f hf => (h f hf).2.2.2.2.2⟩
  · unfold LLBCVal.hasNoOuterAdt; rw [List.all_eq_true]; rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.1
  · unfold LLBCVal.hasNoOuterUnsafeCell; rw [List.all_eq_true]
    rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.2.1

theorem assocValWf_variant (d : Int) {fs : List LLBCVal} (h : ∀ f ∈ fs, AssocValWf f) :
    AssocValWf (.variant d fs) := by
  simp only [AssocValWf, LLBCVal.isUnshared_variant, LLBCVal.hasNoLoans_variant,
    LLBCVal.hasNoBot_variant, LLBCVal.isDeepFreezeVal_variant, List.all_eq_true]
  refine ⟨fun f hf => (h f hf).1, fun f hf => (h f hf).2.1, fun f hf => (h f hf).2.2.1, ?_, ?_,
    fun f hf => (h f hf).2.2.2.2.2⟩
  · unfold LLBCVal.hasNoOuterAdt; rw [List.all_eq_true]; rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.1
  · unfold LLBCVal.hasNoOuterUnsafeCell; rw [List.all_eq_true]
    rintro ⟨f, hf⟩ _; exact (h f hf).2.2.2.2.1

theorem assocValWf_shareRel_left {v u : LLBCVal} (hwf : AssocValWf v) (hsh : ShareRel v u) :
    u = v :=
  ShareRel.eq_of_isDeepFreezeVal_left hsh hwf.2.2.2.2.2

theorem assocValWf_shareRel_right {v' u : LLBCVal} (hwf : AssocValWf u) (hsh : ShareRel v' u) :
    v' = u :=
  ShareRel.eq_of_isDeepFreezeVal_right hsh hwf.2.2.2.2.2

/-- Extracted single-allocation backing descriptor shared across `HashMap`, `hash_map::IntoIter`,
    and `BTreeMap` (`[P1-HM-1]`):
    - `alloc? = none`: unallocated empty container (`len = 0`, zero heap resources);
    - `alloc? = some (basePtr, startIdx)`: single heap allocation rooted at `basePtr`, with
      `len` active `(K, V)` slots starting at slot index `startIdx`. -/
structure AssocBackingHeader where
  alloc? : Option (MrPtr × Nat)
  len    : Nat
  deriving DecidableEq, Repr

/-- Align `n` upward to the next multiple of `a`. -/
def assocAlignUp (n a : Nat) : Nat :=
  if n % a == 0 then n else n + (a - n % a)

theorem assocAlignUp_ge (n a : Nat) : n ≤ assocAlignUp n a := by
  unfold assocAlignUp; split <;> omega

theorem assocAlignUp_zero (a : Nat) : assocAlignUp 0 a = 0 := by
  simp [assocAlignUp]

theorem assocAlignUp_eq_zero_iff (n a : Nat) : assocAlignUp n a = 0 ↔ n = 0 := by
  constructor
  · intro h; have := assocAlignUp_ge n a; omega
  · rintro rfl; exact assocAlignUp_zero a

/-- Combined block alignment `max keyAl valAl` for a single `(K, V)` slot allocation. -/
def assocBlockAlign (keyAl valAl : Align) : Align :=
  { log2 := Nat.max keyAl.log2 valAl.log2 }

/-- Aligned byte offset of `V` inside each `(K, V)` slot. -/
def assocValOffset (keySz : Size) (valAl : Align) : Nat :=
  assocAlignUp keySz.bytesNat valAl.bytesNat

/-- Aligned total byte stride of one `(K, V)` slot. -/
def assocSlotBytes (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) : Nat :=
  assocAlignUp (assocValOffset keySz valAl + valSz.bytesNat) (assocBlockAlign keyAl valAl).bytesNat

theorem assocSlotBytes_eq_zero_iff (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) :
    assocSlotBytes keySz keyAl valSz valAl = 0 ↔ keySz.bytesNat = 0 ∧ valSz.bytesNat = 0 := by
  unfold assocSlotBytes assocValOffset
  rw [assocAlignUp_eq_zero_iff, Nat.add_eq_zero_iff, assocAlignUp_eq_zero_iff]

/-- Dummy aligned thin pointer used as placeholder when `slotBytes == 0` (place-free ZST branch). -/
def assocDummyPtr : MrPtr :=
  ({ addr := 1, provenance := none } : MrThinPtr).widen none

/-- Sub-place at byte offset `byteOff` from thin allocation base `ptr`. -/
def assocBytePlace (ptr : MrPtr) (byteOff : Nat) : MrPlace :=
  { ptr := ({ addr := ptr.thin_pointer.addr + Int.ofNat byteOff
              provenance := ptr.thin_pointer.provenance } : MrThinPtr).widen none
    aligned := true }

@[simp] theorem assocBytePlace_aligned (ptr : MrPtr) (byteOff : Nat) :
    (assocBytePlace ptr byteOff).aligned = true := rfl

/-- Key place for slot `slotIdx` inside an allocation of stride `slotBytes`. -/
def assocKeyPlace (ptr : MrPtr) (slotBytes slotIdx : Nat) : MrPlace :=
  assocBytePlace ptr (slotIdx * slotBytes)

/-- Value place for slot `slotIdx` inside an allocation of stride `slotBytes` and value offset `valOff`. -/
def assocValPlace (ptr : MrPtr) (slotBytes valOff slotIdx : Nat) : MrPlace :=
  assocBytePlace ptr (slotIdx * slotBytes + valOff)

/-- Decode a flat `(ptr, cap, len)` `Vec`-like header into an `AssocBackingHeader`. -/
def assocHeaderOfPtrCapLen? (ptr : MrPtr) (cap len : Int) : Option AssocBackingHeader :=
  if len < 0 then none
  else if cap < len then none
  else if cap == 0 then
    if len == 0 then some { alloc? := none, len := 0 } else none
  else
    some { alloc? := some (ptr, 0), len := len.toNat }

/-- Extract `AssocBackingHeader` from Charon `0.1.341` `hashbrown::raw::RawTable` /
    `RawTableInner { bucket_mask, ctrl: NonNull<u8>, growth_left, items }`. -/
def extractRawTableHeader? : LLBCVal → Option AssocBackingHeader
  | .tuple [maskVal, ctrlVal, _growthVal, itemsVal] =>
    match extractVecInt? maskVal, extractVecPtr? ctrlVal, extractVecInt? itemsVal with
    | some mask, some ctrl, some items =>
      if items < 0 then none
      else if mask == 0 then
        if items == 0 then some { alloc? := none, len := 0 } else none
      else if 0 < mask then
        some { alloc? := some (ctrl, 0), len := items.toNat }
      else none
    | _, _, _ => none
  | .tuple [inner, _alloc, .tuple []] => extractRawTableHeader? inner
  | .tuple [inner, .tuple []] => extractRawTableHeader? inner
  | .tuple [inner] => extractRawTableHeader? inner
  | _ => none

/-- Extract `AssocBackingHeader` from real Charon `0.1.341` `48B`
    `std::collections::hash::map::HashMap { base: hashbrown::HashMap { hash_builder: RandomState { k0, k1 }, table: RawTable } }`
    (`Aoc2024Day11` `TD[7]`, `Aoc2018Day09` `TD[9]`), as well as direct `RawTable` or flat
    `(ptr, cap, len)` headers. -/
def extractHashMapHeader? (v : LLBCVal) : Option AssocBackingHeader :=
  match v with
  | .tuple [.tuple [_hashBuilder, rawTable]] =>
    match extractRawTableHeader? rawTable with
    | some hdr => some hdr
    | none =>
      match extractVecFields? v with
      | some (ptr, cap, len) => assocHeaderOfPtrCapLen? ptr cap len
      | none => none
  | .tuple [_hashBuilder, rawTable] =>
    match extractRawTableHeader? rawTable with
    | some hdr => some hdr
    | none =>
      match extractVecFields? v with
      | some (ptr, cap, len) => assocHeaderOfPtrCapLen? ptr cap len
      | none => none
  | _ =>
    match extractRawTableHeader? v with
    | some hdr => some hdr
    | none =>
      match extractVecFields? v with
      | some (ptr, cap, len) => assocHeaderOfPtrCapLen? ptr cap len
      | none => none

/-- Extract `(dataPtr, items)` from Charon `0.1.341` `hashbrown::raw::RawIter`
    (`RawIter { iter: RawIterRange { current_group, data: Bucket { ptr }, next_ctrl, end }, items }`). -/
def extractRawIterDataItems? : LLBCVal → Option (MrPtr × Int)
  | .tuple [.tuple [_group, dataVal, _nextCtrl, _end], itemsVal] =>
    match extractVecPtr? dataVal, extractVecInt? itemsVal with
    | some dataPtr, some items => some (dataPtr, items)
    | _, _ => none
  | .tuple [dataVal, itemsVal] =>
    match extractVecPtr? dataVal, extractVecInt? itemsVal with
    | some dataPtr, some items => some (dataPtr, items)
    | _, _ => none
  | _ => none

/-- Extract `allocPtr` from the payload of `Option::Some((NonNull<u8>, Layout, Global))` in
    `hashbrown::raw::RawIntoIter.allocation`. -/
def extractIntoIterAllocPtr? : LLBCVal → Option MrPtr
  | .tuple (ptrVal :: _) => extractVecPtr? ptrVal
  | ptrVal => extractVecPtr? ptrVal

/-- Extract `AssocBackingHeader` from real Charon `0.1.341` `64B`
    `std::collections::hash::map::IntoIter { base: hashbrown::IntoIter { inner: RawIntoIter { iter, allocation, marker } } }`
    (`Aoc2018Day09` `TD[12]`), computing `startIdx` deterministically from `dataPtr - allocPtr`. -/
def extractHashMapIntoIterCore? (slotBytes : Nat) : LLBCVal → Option AssocBackingHeader
  | .tuple [inner] => extractHashMapIntoIterCore? slotBytes inner
  | .tuple [rawIterVal, allocOptVal, .tuple []]
  | .tuple [rawIterVal, allocOptVal] =>
    match extractRawIterDataItems? rawIterVal, allocOptVal with
    | some (_dataPtr, items), .variant 0 [] =>
      if items == 0 then some { alloc? := none, len := 0 } else none
    | some (dataPtr, items), .variant 1 [allocPayload] =>
      match extractIntoIterAllocPtr? allocPayload with
      | some allocPtr =>
        if items < 0 then none
        else if dataPtr.thin_pointer.addr < allocPtr.thin_pointer.addr then none
        else
          let startIdx :=
            if slotBytes == 0 then 0
            else (dataPtr.thin_pointer.addr - allocPtr.thin_pointer.addr).toNat / slotBytes
          some { alloc? := some (allocPtr, startIdx), len := items.toNat }
      | none => none
    | _, _ => none
  | _ => none

def extractHashMapIntoIterHeader? (slotBytes : Nat) (v : LLBCVal) : Option AssocBackingHeader :=
  match extractHashMapIntoIterCore? slotBytes v with
  | some hdr => some hdr
  | none =>
    match extractVecFields? v with
    | some (ptr, cap, len) => assocHeaderOfPtrCapLen? ptr cap len
    | none => none

end AssocBackingExtractors

section AssocBackingOwnAndShrRel

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hm_false_entails {P : IProp GF} : iprop(⌜False⌝) ⊢@{IProp GF} P := by
  iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hm_fractional_false :
    Fractional (PROP := IProp GF) (fun _ => iprop(⌜False⌝)) := by
  constructor; intro _ _; isplit
  · iintro %hf; cases hf
  · iintro ⟨%hf, _⟩; ipureintro; exact hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_eq_of_map_fst_map_snd {α β : Type} :
    ∀ {xs ys : List (α × β)},
      xs.map Prod.fst = ys.map Prod.fst →
      xs.map Prod.snd = ys.map Prod.snd →
      xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp at h1
  | _ :: _, [], h1, _ => by simp at h1
  | (a₁, b₁) :: xs, (a₂, b₂) :: ys, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rcases h1 with ⟨rfl, h1'⟩
    rcases h2 with ⟨rfl, h2'⟩
    exact congrArg ((a₁, b₁) :: ·) (list_eq_of_map_fst_map_snd h1' h2')

/-- Shared witness type for single-allocation key-value collections (`HashMap`, `IntoIter`, `BTreeMap`):
    `(cap, (ws_keys, ws_vals))`. Keeping `cap : Nat` in `ShrWit` eliminates non-deterministic
    capacity existentials from `assocBackingShrRel`, giving zero-ghost-map `Fractional` & `HiSync`. -/
abbrev AssocMapShrWit (H_K H_V : HiTyRel T GF Eff pc) : Type :=
  Nat × List (LLBCVal × H_K.ShrWit) × List (LLBCVal × H_V.ShrWit)

/-- Sequential element drop `ITree` for `entries : List (H_K.HiTy × H_V.HiTy)`. -/
def assocPairDropItree (H_K H_V : HiTyRel T GF Eff pc) :
    List (H_K.HiTy × H_V.HiTy) → _root_.ITree.ITree (termE ⊕ₑ Eff) Unit
  | [] => Pure.pure ()
  | (k, v) :: rest =>
    H_K.dropItree k >>= fun _ =>
      H_V.dropItree v >>= fun _ =>
        assocPairDropItree H_K H_V rest

@[simp] theorem assocPairDropItree_pureDrop
    (H_K H_V : HiTyRel T GF Eff pc) [hk : HiPureDrop H_K] [hv : HiPureDrop H_V] :
    ∀ (entries : List (H_K.HiTy × H_V.HiTy)), assocPairDropItree H_K H_V entries = Pure.pure ()
  | [] => rfl
  | (k, v) :: rest => by
    dsimp only [assocPairDropItree]
    rw [hk.dropItree_eq k, pure_bind, hv.dropItree_eq v, pure_bind,
      assocPairDropItree_pureDrop H_K H_V rest]

/-- Pure allocation bounds for a live single-allocation `(K, V)` backing buffer of `cap` slots. -/
def AssocAllocPure (T : Type) [Target T] (slotBytes : Nat) (blockAl : Align)
    (ptr : MrPtr) (startIdx len cap : Nat) (id : AllocId) (allocSz : Size) : Prop :=
  startIdx + len ≤ cap ∧ 0 < cap ∧
  (IntType.usizeTy T).canRepresent (Int.ofNat len) = true ∧
  (IntType.usizeTy T).canRepresent (Int.ofNat cap) = true ∧
  0 < ptr.thin_pointer.addr ∧ ptr.metadata = none ∧
  IsValidVecAlign blockAl.bytes ∧
  blockAl.isAligned ptr.thin_pointer.addr = true ∧
  ptr.thin_pointer.provenance = some (id, ()) ∧
  allocSz.bytesNat = cap * slotBytes ∧
  allocSz.bytes ≤ vecIsizeMax - (blockAl.bytes - 1) ∧
  SpecInt.inBounds (ptr.thin_pointer.addr + allocSz.bytes) .Unsigned (Target.ptrSize T) = true

theorem AssocAllocPure.prov {slotBytes : Nat} {blockAl : Align}
    {ptr : MrPtr} {startIdx len cap : Nat} {id : AllocId} {allocSz : Size}
    (h : AssocAllocPure T slotBytes blockAl ptr startIdx len cap id allocSz) :
    ptr.thin_pointer.provenance = some (id, ()) :=
  h.2.2.2.2.2.2.2.2.1

theorem AssocAllocPure.bytesNat_eq {slotBytes : Nat} {blockAl : Align}
    {ptr : MrPtr} {startIdx len cap : Nat} {id : AllocId} {allocSz : Size}
    (h : AssocAllocPure T slotBytes blockAl ptr startIdx len cap id allocSz) :
    allocSz.bytesNat = cap * slotBytes :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Prefix, intra-slot padding, and suffix uninitialized byte ownership for a single `(K, V)`
    backing allocation (`Timeless` and `Fractional` in `dq = .own q`, independent of `γt`). -/
noncomputable def assocAllocUninitAndPads (T : Type) {GF : BundledGFunctors} [BasicMemGS T GF]
    (id : AllocId) (startIdx len cap : Nat)
    (keyBytes valOff valBytes slotBytes : Nat) (dq : DFrac) : IProp GF :=
  iprop(
    liveSlicePtsUninit T id ⟨0⟩ dq (startIdx * slotBytes) ∗
    ([∗list] i ∈ List.range len,
      iprop(liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + keyBytes⟩ dq (valOff - keyBytes) ∗
        liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + valOff + valBytes⟩ dq
          (slotBytes - (valOff + valBytes)))) ∗
    liveSlicePtsUninit T id ⟨(startIdx + len) * slotBytes⟩ dq ((cap - (startIdx + len)) * slotBytes))

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem assocPadsRange_timeless (id : AllocId) (startIdx : Nat)
    (keyBytes valOff valBytes slotBytes : Nat) (dq : DFrac) :
    ∀ idxs : List Nat,
      Timeless (PROP := IProp GF)
        ([∗list] i ∈ idxs,
          iprop(liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + keyBytes⟩ dq (valOff - keyBytes) ∗
            liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + valOff + valBytes⟩ dq
              (slotBytes - (valOff + valBytes))))
  | [] => by rw [BigSepL.bigSepL_nil.to_eq]; infer_instance
  | i :: rest => by
    rw [BigSepL.bigSepL_cons.to_eq]
    haveI := assocPadsRange_timeless id startIdx keyBytes valOff valBytes slotBytes dq rest
    infer_instance

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
instance instTimelessAssocAllocUninitAndPads (id : AllocId) (startIdx len cap : Nat)
    (keyBytes valOff valBytes slotBytes : Nat) (dq : DFrac) :
    Timeless (PROP := IProp GF)
      (assocAllocUninitAndPads T id startIdx len cap keyBytes valOff valBytes slotBytes dq) := by
  unfold assocAllocUninitAndPads
  haveI := assocPadsRange_timeless (T := T) (GF := GF) id startIdx keyBytes valOff valBytes slotBytes dq
    (List.range len)
  infer_instance

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
private theorem assocPadsRange_fractional (id : AllocId) (startIdx : Nat)
    (keyBytes valOff valBytes slotBytes : Nat) :
    ∀ idxs : List Nat,
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] i ∈ idxs,
          iprop(liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + keyBytes⟩ (.own q) (valOff - keyBytes) ∗
            liveSlicePtsUninit T id ⟨(startIdx + i) * slotBytes + valOff + valBytes⟩ (.own q)
              (slotBytes - (valOff + valBytes))))
  | [] => by
    constructor; intro _ _; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | i :: rest => by
    have hf_tl := assocPadsRange_fractional id startIdx keyBytes valOff valBytes slotBytes rest
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq]
    isplit
    · iintro ⟨⟨Hm, Ht⟩, Hrest⟩
      icases (liveSlicePtsUninit_split_qp id ⟨(startIdx + i) * slotBytes + keyBytes⟩ q₁ q₂ _).mp $$ Hm with ⟨Hm1, Hm2⟩
      icases (liveSlicePtsUninit_split_qp id ⟨(startIdx + i) * slotBytes + valOff + valBytes⟩ q₁ q₂ _).mp $$ Ht with ⟨Ht1, Ht2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Hrest with ⟨Hr1, Hr2⟩
      isplitl [Hm1 Ht1 Hr1]
      · isplitl [Hm1 Ht1]; · { iframe Hm1 Ht1 }; iexact Hr1
      · isplitl [Hm2 Ht2]; · { iframe Hm2 Ht2 }; iexact Hr2
    · iintro ⟨⟨⟨Hm1, Ht1⟩, Hr1⟩, ⟨⟨Hm2, Ht2⟩, Hr2⟩⟩
      isplitl [Hm1 Ht1 Hm2 Ht2]
      · isplitl [Hm1 Hm2]
        · iapply (liveSlicePtsUninit_split_qp id ⟨(startIdx + i) * slotBytes + keyBytes⟩ q₁ q₂ _).mpr
          iframe Hm1 Hm2
        · iapply (liveSlicePtsUninit_split_qp id ⟨(startIdx + i) * slotBytes + valOff + valBytes⟩ q₁ q₂ _).mpr
          iframe Ht1 Ht2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Hr1 Hr2

omit [Target T] [InvGS_gen hlc GF] [LLBCBaseGS GF] in
instance instFractionalAssocAllocUninitAndPads (id : AllocId) (startIdx len cap : Nat)
    (keyBytes valOff valBytes slotBytes : Nat) :
    Fractional (PROP := IProp GF) (fun q =>
      assocAllocUninitAndPads T id startIdx len cap keyBytes valOff valBytes slotBytes (.own q)) := by
  have hf_mid := assocPadsRange_fractional (T := T) (GF := GF) id startIdx keyBytes valOff valBytes
    slotBytes (List.range len)
  constructor; intro q₁ q₂; unfold assocAllocUninitAndPads; isplit
  · iintro ⟨Hpre, Hmid, Hsuf⟩
    icases (liveSlicePtsUninit_split_qp id ⟨0⟩ q₁ q₂ _).mp $$ Hpre with ⟨Hp1, Hp2⟩
    icases (hf_mid.fractional q₁ q₂).mp $$ Hmid with ⟨Hm1, Hm2⟩
    icases (liveSlicePtsUninit_split_qp id ⟨(startIdx + len) * slotBytes⟩ q₁ q₂ _).mp $$ Hsuf with ⟨Hs1, Hs2⟩
    isplitl [Hp1 Hm1 Hs1]
    · iframe Hp1 Hm1 Hs1
    · iframe Hp2 Hm2 Hs2
  · iintro ⟨⟨Hp1, Hm1, Hs1⟩, ⟨Hp2, Hm2, Hs2⟩⟩
    isplitl [Hp1 Hp2]
    · iapply (liveSlicePtsUninit_split_qp id ⟨0⟩ q₁ q₂ _).mpr; iframe Hp1 Hp2
    isplitl [Hm1 Hm2]
    · iapply (hf_mid.fractional q₁ q₂).mpr; iframe Hm1 Hm2
    · iapply (liveSlicePtsUninit_split_qp id ⟨(startIdx + len) * slotBytes⟩ q₁ q₂ _).mpr; iframe Hs1 Hs2

/-- Unified ZST / non-ZST single-element owned refinement at sub-place `p`. -/
noncomputable def assocElemOwn (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (γt : LLBCThreadId)
    (p : MrPlace) (x : H_T.HiTy) : IProp GF :=
  if elemSz.bytesNat == 0 then
    iprop(∃ v_i mv_i,
      H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x v_i)
  else
    iprop(∃ v_i : LLBCVal, H_T.ownHiPlace γt p x v_i)

/-- Unified ZST / non-ZST single-element shared refinement at sub-place `p`. -/
noncomputable def assocElemShr (H_T : HiTyRel T GF Eff pc) (elemSz : Size) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (x : H_T.HiTy) (w : LLBCVal × H_T.ShrWit) : IProp GF :=
  if elemSz.bytesNat == 0 then
    iprop((∃ mv_i, H_T.semInterp.concretizes w.1 mv_i) ∗ H_T.shrRel γt q x w.2 w.1)
  else
    H_T.shrHiPlace γt q p x w.2 w.1

private theorem assocElemShr_fractional (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) (w : LLBCVal × H_T.ShrWit) :
    Fractional (PROP := IProp GF) (fun q => assocElemShr H_T elemSz γt q p x w) := by
  unfold assocElemShr
  by_cases hz : elemSz.bytesNat == 0
  · simp only [hz, ↓reduceIte]
    have hf := H_T.shrRel_fractional γt x w.2 w.1
    haveI : Persistent (PROP := IProp GF) (∃ mv_i, H_T.semInterp.concretizes w.1 mv_i) :=
      @Iris.BI.exists_persistent _ _ _ _ (fun mv_i => H_T.semInterp.concretizes_persistent w.1 mv_i)
    constructor; intro q₁ q₂; isplit
    · iintro ⟨#Hc, Hshr⟩
      icases (hf.fractional q₁ q₂).mp $$ Hshr with ⟨H1, H2⟩
      isplitl [H1]; · { isplitr; · { iexact Hc }; iexact H1 }; isplitr; · { iexact Hc }; iexact H2
    · iintro ⟨⟨#Hc, H1⟩, ⟨_, H2⟩⟩
      isplitr; · iexact Hc
      iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact H_T.shrHiPlace_fractional γt p x w.2 w.1

omit [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem assocBigSepL_shift_succ {α : Type _} (placeAt : Nat → MrPlace)
    (f : MrPlace → α → IProp GF) (k : Nat) (xs : List α) :
    ([∗list] i ↦ x ∈ xs, f (placeAt (k + (i + 1))) x) =
      ([∗list] i ↦ x ∈ xs, f (placeAt (k + 1 + i)) x) := by
  apply BigSepL.bigSepL_eq; intro i x _; rw [show k + (i + 1) = k + 1 + i by omega]

private theorem assocElemShrList_fractional (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (γt : LLBCThreadId) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      Fractional (PROP := IProp GF) (fun q =>
        [∗list] i ↦ pair ∈ pairs, assocElemShr H_T elemSz γt q (placeAt (k + i)) pair.1 pair.2)
  | _, [] => by
    constructor; intro _ _; simp only [BigSepL.bigSepL_nil.to_eq]
    isplit <;> iintro _
    · isplitl [] <;> itrivial
    · itrivial
  | k, (x, w) :: rest => by
    have hf_hd := assocElemShr_fractional H_T elemSz γt (placeAt (k + 0)) x w
    have hf_tl := assocElemShrList_fractional H_T elemSz γt placeAt (k + 1) rest
    constructor; intro q₁ q₂
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt (q₁ + q₂) p pair.1 pair.2) k rest,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q₁ p pair.1 pair.2) k rest,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q₂ p pair.1 pair.2) k rest]
    isplit
    · iintro ⟨Hh, Ht⟩
      icases (hf_hd.fractional q₁ q₂).mp $$ Hh with ⟨Hh1, Hh2⟩
      icases (hf_tl.fractional q₁ q₂).mp $$ Ht with ⟨Ht1, Ht2⟩
      isplitl [Hh1 Ht1]; · { iframe Hh1 Ht1 }; iframe Hh2 Ht2
    · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩
      isplitl [Hh1 Hh2]
      · iapply (hf_hd.fractional q₁ q₂).mpr; iframe Hh1 Hh2
      · iapply (hf_tl.fractional q₁ q₂).mpr; iframe Ht1 Ht2

/-- Generic single-allocation Layer-2 owned refinement parameterized by `extractHeader?`,
    unifying real Charon `0.1.341` `48B` `HashMap`, `64B` `hash_map::IntoIter`, and `24B` `BTreeMap`
    (`[P1-HM-1]`). -/
noncomputable def assocBackingOwnRel (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v : LLBCVal) : IProp GF :=
  match extractHeader? v with
  | none => iprop(⌜False⌝)
  | some hdr =>
    let valOff := assocValOffset keySz valAl
    let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    let blockAl := assocBlockAlign keyAl valAl
    iprop(⌜AssocValWf v ∧ hdr.len = entries.length⌝ ∗
      if slotBytes == 0 then
        iprop(
          ([∗list] i ↦ k_i ∈ entries.map Prod.fst,
            assocElemOwn H_K keySz γt (assocKeyPlace assocDummyPtr 0 (0 + i)) k_i) ∗
          ([∗list] i ↦ v_i ∈ entries.map Prod.snd,
            assocElemOwn H_V valSz γt (assocValPlace assocDummyPtr 0 0 (0 + i)) v_i))
      else
        match hdr.alloc? with
        | none => iprop(⌜entries = []⌝)
        | some (ptr, startIdx) =>
          iprop(∃ (cap : Nat) (id : AllocId) (allocSz : Size),
            ⌜AssocAllocPure T slotBytes blockAl ptr startIdx entries.length cap id allocSz⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz blockAl ∗
            assocAllocUninitAndPads T id startIdx entries.length cap
              keySz.bytesNat valOff valSz.bytesNat slotBytes (.own 1) ∗
            ([∗list] i ↦ k_i ∈ entries.map Prod.fst,
              assocElemOwn H_K keySz γt (assocKeyPlace ptr slotBytes (startIdx + i)) k_i) ∗
            ([∗list] i ↦ v_i ∈ entries.map Prod.snd,
              assocElemOwn H_V valSz γt (assocValPlace ptr slotBytes valOff (startIdx + i)) v_i)))

/-- Generic single-allocation Layer-2 shared refinement parameterized by `extractHeader?`. -/
noncomputable def assocBackingShrRel (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (q : Qp) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) : IProp GF :=
  match extractHeader? u with
  | none => iprop(⌜False⌝)
  | some hdr =>
    let cap := w.1
    let wk := w.2.1
    let wv := w.2.2
    let valOff := assocValOffset keySz valAl
    let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    let blockAl := assocBlockAlign keyAl valAl
    iprop(⌜AssocValWf u ∧ hdr.len = entries.length ∧
        wk.length = entries.length ∧ wv.length = entries.length⌝ ∗
      if slotBytes == 0 then
        iprop(⌜cap = 0⌝ ∗
          ([∗list] i ↦ pair ∈ (entries.map Prod.fst).zip wk,
            assocElemShr H_K keySz γt q (assocKeyPlace assocDummyPtr 0 (0 + i)) pair.1 pair.2) ∗
          ([∗list] i ↦ pair ∈ (entries.map Prod.snd).zip wv,
            assocElemShr H_V valSz γt q (assocValPlace assocDummyPtr 0 0 (0 + i)) pair.1 pair.2))
      else
        match hdr.alloc? with
        | none => iprop(⌜cap = 0 ∧ entries = [] ∧ wk = [] ∧ wv = []⌝)
        | some (ptr, startIdx) =>
          iprop(∃ (id : AllocId) (allocSz : Size),
            ⌜AssocAllocPure T slotBytes blockAl ptr startIdx entries.length cap id allocSz⌝ ∗
            alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz blockAl ∗
            assocAllocUninitAndPads T id startIdx entries.length cap
              keySz.bytesNat valOff valSz.bytesNat slotBytes (.own q) ∗
            ([∗list] i ↦ pair ∈ (entries.map Prod.fst).zip wk,
              assocElemShr H_K keySz γt q (assocKeyPlace ptr slotBytes (startIdx + i)) pair.1 pair.2) ∗
            ([∗list] i ↦ pair ∈ (entries.map Prod.snd).zip wv,
              assocElemShr H_V valSz γt q (assocValPlace ptr slotBytes valOff (startIdx + i)) pair.1 pair.2)))

/-- `HashMap` specialization of `assocBackingOwnRel` using `extractHashMapHeader?`. -/
noncomputable abbrev hashMapOwnRel (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) :=
  assocBackingOwnRel extractHashMapHeader? H_K H_V keySz keyAl valSz valAl

/-- `HashMap` specialization of `assocBackingShrRel` using `extractHashMapHeader?`. -/
noncomputable abbrev hashMapShrRel (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) :=
  assocBackingShrRel extractHashMapHeader? H_K H_V keySz keyAl valSz valAl

/-- `hash_map::IntoIter` specialization of `assocBackingOwnRel` using `extractHashMapIntoIterHeader?`. -/
noncomputable abbrev hashMapIntoIterOwnRel (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) :=
  assocBackingOwnRel
    (extractHashMapIntoIterHeader? (assocSlotBytes keySz keyAl valSz valAl))
    H_K H_V keySz keyAl valSz valAl

/-- `hash_map::IntoIter` specialization of `assocBackingShrRel` using `extractHashMapIntoIterHeader?`. -/
noncomputable abbrev hashMapIntoIterShrRel (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align) :=
  assocBackingShrRel
    (extractHashMapIntoIterHeader? (assocSlotBytes keySz keyAl valSz valAl))
    H_K H_V keySz keyAl valSz valAl

theorem assocBackingShrRel_fractional (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    Fractional (PROP := IProp GF)
      (fun q => assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u) := by
  unfold assocBackingShrRel
  cases extractHeader? u with
  | none => exact hm_fractional_false
  | some hdr =>
    dsimp only
    let valOff := assocValOffset keySz valAl
    let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
    · simp only [hsb, ↓reduceIte]
      have hfk := assocElemShrList_fractional H_K keySz γt (assocKeyPlace assocDummyPtr 0) 0
        ((entries.map Prod.fst).zip w.2.1)
      have hfv := assocElemShrList_fractional H_V valSz γt (assocValPlace assocDummyPtr 0 0) 0
        ((entries.map Prod.snd).zip w.2.2)
      constructor; intro q₁ q₂; isplit
      · iintro ⟨%hp, %hc, Hk, Hv⟩
        icases (hfk.fractional q₁ q₂).mp $$ Hk with ⟨Hk1, Hk2⟩
        icases (hfv.fractional q₁ q₂).mp $$ Hv with ⟨Hv1, Hv2⟩
        isplitl [Hk1 Hv1]
        · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }; iframe Hk1 Hv1
        · isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }; iframe Hk2 Hv2
      · iintro ⟨⟨%hp, %hc, Hk1, Hv1⟩, ⟨_, _, Hk2, Hv2⟩⟩
        isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }
        isplitl [Hk1 Hk2]
        · iapply (hfk.fractional q₁ q₂).mpr; iframe Hk1 Hk2
        · iapply (hfv.fractional q₁ q₂).mpr; iframe Hv1 Hv2
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      cases hdr.alloc? with
      | none =>
        constructor; intro _ _; isplit
        · iintro ⟨%hp, %hem⟩
          isplitl [] <;> (isplitr; · { ipureintro; exact hp }; ipureintro; exact hem)
        · iintro ⟨⟨%hp, %hem⟩, _⟩; isplitr; · { ipureintro; exact hp }; ipureintro; exact hem
      | some alloc =>
        rcases alloc with ⟨ptr, startIdx⟩
        have hfk := assocElemShrList_fractional H_K keySz γt (assocKeyPlace ptr slotBytes) startIdx
          ((entries.map Prod.fst).zip w.2.1)
        have hfv := assocElemShrList_fractional H_V valSz γt (assocValPlace ptr slotBytes valOff) startIdx
          ((entries.map Prod.snd).zip w.2.2)
        constructor; intro q₁ q₂; isplit
        · iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hk, Hv⟩
          have hfp_id := instFractionalAssocAllocUninitAndPads (T := T) (GF := GF) id startIdx
            entries.length w.1 keySz.bytesNat valOff valSz.bytesNat slotBytes
          icases (hfp_id.fractional q₁ q₂).mp $$ Hun with ⟨Hu1, Hu2⟩
          icases (hfk.fractional q₁ q₂).mp $$ Hk with ⟨Hk1, Hk2⟩
          icases (hfv.fractional q₁ q₂).mp $$ Hv with ⟨Hv1, Hv2⟩
          isplitl [Hu1 Hk1 Hv1]
          · isplitr; · { ipureintro; exact hp }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
            iframe Hu1 Hk1 Hv1
          · isplitr; · { ipureintro; exact hp }
            iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
            iframe Hu2 Hk2 Hv2
        · iintro ⟨⟨%hp, %id1, %allocSz1, %hal1, #Hi1, Hu1, Hk1, Hv1⟩,
              ⟨_, %id2, %allocSz2, %hal2, _, Hu2, Hk2, Hv2⟩⟩
          have hid : id1 = id2 := by
            have a := hal1.prov; have b := hal2.prov
            rw [a] at b; cases b; rfl
          subst hid
          have hasz : allocSz1 = allocSz2 := by
            cases allocSz1 with | mk r1 => cases allocSz2 with | mk r2 =>
            have a : r1 = w.1 * slotBytes := hal1.bytesNat_eq
            have b : r2 = w.1 * slotBytes := hal2.bytesNat_eq
            subst a b; rfl
          subst hasz
          have hfp_id := instFractionalAssocAllocUninitAndPads (T := T) (GF := GF) id1 startIdx
            entries.length w.1 keySz.bytesNat valOff valSz.bytesNat slotBytes
          isplitr; · { ipureintro; exact hp }
          iexists id1, allocSz1; isplitr; · { ipureintro; exact hal1 }; isplitr; · { iexact Hi1 }
          isplitl [Hu1 Hu2]
          · iapply (hfp_id.fractional q₁ q₂).mpr; iframe Hu1 Hu2
          isplitl [Hk1 Hk2]
          · iapply (hfk.fractional q₁ q₂).mpr; iframe Hk1 Hk2
          · iapply (hfv.fractional q₁ q₂).mpr; iframe Hv1 Hv2

/-- Empty-map initialization bridge: any `LLBCVal` `v` with `AssocValWf v` and
    `extractHeader? v = some { alloc? := none, len := 0 }` (e.g. `HashMap::new()`,
    empty `IntoIter`, `BTreeMap::new()`) satisfies `assocBackingOwnRel ... [] v` with zero heap resources. -/
theorem assocBackingOwnRel_nil_of_unalloc (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (v : LLBCVal)
    (hwf : AssocValWf v) (hex : extractHeader? v = some { alloc? := none, len := 0 }) :
    ⊢@{IProp GF} assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt [] v := by
  unfold assocBackingOwnRel; rw [hex]; dsimp only
  isplitr; · { ipureintro; exact ⟨hwf, rfl⟩ }
  by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
  · simp only [hsb, ↓reduceIte, List.map_nil, BigSepL.bigSepL_nil.to_eq]; isplitr <;> itrivial
  · simp only [hsb, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial

end AssocBackingOwnAndShrRel

/-! ## Section 3: `HashMapSemBridge`, Real `48B`/`64B` `X86_64` `SemTyInterp`, & `assocMapHiTyRelWithSem` -/

section HashMapSemAndCombinator

/-- Semantic bridge for `HashMap<K, V, S, A>`, `hash_map::IntoIter<K, V, A>`, and `BTreeMap<K, V, A>`
    (`abbrev` for `VecSemBridge` so any `import_llbc`-lowered struct `SemTyInterp` with 0 share steps
    and `hasNoSafePtrs = true` composes with zero glue). -/
abbrev HashMapSemBridge {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (mapSem : SemTyInterp T GF pc) : Prop :=
  VecSemBridge pc mapSem

abbrev HashMapIntoIterSemBridge {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (iterSem : SemTyInterp T GF pc) : Prop :=
  VecSemBridge pc iterSem

/-- Real `48`-byte (align `8` on 64-bit) MiniRust `Ty` for Charon `0.1.341`
    `std::collections::hash::map::HashMap<K, V, RandomState, Global>`:
    `RandomState { k0: usize/u64, k1: usize/u64 }` (`16B`) +
    `RawTableInner { bucket_mask: usize, ctrl: *const u8, growth_left: usize, items: usize }` (`32B`). -/
def hashMapCanonTy (T : Type) [Target T] : _root_.MiniRust.Ty :=
  let uTy : _root_.MiniRust.Ty := .Int (IntType.usizeTy T)
  let pTy : _root_.MiniRust.Ty := .Ptr (.Raw .None)
  let rsTy : _root_.MiniRust.Ty :=
    .Tuple [ (Size.ZERO, uTy), (Target.ptrSize T, uTy) ]
      { «end» := (Target.ptrSize T).mulNat 2, align := Target.ptrAlign T, packed_align := none }
      none
  let rtTy : _root_.MiniRust.Ty :=
    .Tuple [ (Size.ZERO, uTy),
             (Target.ptrSize T, pTy),
             ((Target.ptrSize T).mulNat 2, uTy),
             ((Target.ptrSize T).mulNat 3, uTy) ]
      { «end» := (Target.ptrSize T).mulNat 4, align := Target.ptrAlign T, packed_align := none }
      none
  .Tuple
    [ (Size.ZERO, rsTy),
      ((Target.ptrSize T).mulNat 2, rtTy) ]
    { «end» := (Target.ptrSize T).mulNat 6, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `48B` `ResolvedTy` for `HashMap<K, V, RandomState, Global>` on `T`. -/
def hashMapResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := hashMapCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 6) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

/-- Real `64`-byte (align `8` on 64-bit) MiniRust `Ty` for Charon `0.1.341`
    `std::collections::hash::map::IntoIter<K, V, Global>` (`Aoc2018Day09` `TD[12]`, `[P1-HM-1]`):
    `RawIter { current_group, data, next_ctrl, end, items }` (`40B`) +
    `Option<(NonNull<u8>, Layout, Global)>` (`24B` niche-optimized `(ptr, size, align)`). -/
def hashMapIntoIterCanonTy (T : Type) [Target T] : _root_.MiniRust.Ty :=
  let uTy : _root_.MiniRust.Ty := .Int (IntType.usizeTy T)
  let pTy : _root_.MiniRust.Ty := .Ptr (.Raw .None)
  .Tuple
    [ (Size.ZERO, uTy),
      (Target.ptrSize T, pTy),
      ((Target.ptrSize T).mulNat 2, pTy),
      ((Target.ptrSize T).mulNat 3, pTy),
      ((Target.ptrSize T).mulNat 4, uTy),
      ((Target.ptrSize T).mulNat 5, pTy),
      ((Target.ptrSize T).mulNat 6, uTy),
      ((Target.ptrSize T).mulNat 7, uTy) ]
    { «end» := (Target.ptrSize T).mulNat 8, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `64B` `ResolvedTy` for `hash_map::IntoIter<K, V, Global>` on `T`. -/
def hashMapIntoIterResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := hashMapIntoIterCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 8) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

section CanonX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem hashMapResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (hashMapResolvedTy X86_64) := by
  have hwf : (hashMapCanonTy X86_64).checkWf X86_64 pc.env.prog = Except.ok () := by
    unfold hashMapCanonTy _root_.MiniRust.Ty.checkWf; rfl
  refine ⟨by rw [hashMapResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold hashMapResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem hashMapIntoIterResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (hashMapIntoIterResolvedTy X86_64) := by
  have hwf : (hashMapIntoIterCanonTy X86_64).checkWf X86_64 pc.env.prog = Except.ok () := by
    unfold hashMapIntoIterCanonTy _root_.MiniRust.Ty.checkWf; rfl
  refine ⟨by rw [hashMapIntoIterResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold hashMapIntoIterResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

/-- Pure concretization relation for canonical `48B` `HashMap` on `X86_64`. -/
def HashMapCanonConcretizes_x86_64 (v : LLBCVal) (mv : MrValue) : Prop :=
  AssocValWf v ∧ (extractHashMapHeader? v).isSome = true ∧
  ∃ (k0 k1 mask growth items : Int) (ctrl : MrPtr),
    mv = .Tuple [.Tuple [.Int k0, .Int k1],
                 .Tuple [.Int mask, .Ptr ctrl, .Int growth, .Int items]] ∧
    (IntType.usizeTy X86_64).canRepresent k0 = true ∧
    (IntType.usizeTy X86_64).canRepresent k1 = true ∧
    (IntType.usizeTy X86_64).canRepresent mask = true ∧
    SpecInt.inBounds ctrl.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
    ctrl.metadata = none ∧
    (IntType.usizeTy X86_64).canRepresent growth = true ∧
    (IntType.usizeTy X86_64).canRepresent items = true

omit [LLBCBaseGS GF] in
private theorem hashMapSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : HashMapCanonConcretizes_x86_64 v mv) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (hashMapResolvedTy X86_64).ty := by
  rcases hp with ⟨_, _, k0, k1, mask, growth, items, ctrl, rfl,
    hk0, hk1, hmask, hctrl_inb, hctrl_meta, hgrowth, hitems⟩
  simp only [hashMapResolvedTy, hashMapCanonTy, val_valid, tuple_fields_valid, SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr
  · isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hk0
    isplitr; · ipureintro; exact hk1
    itrivial
  isplitr
  · isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hmask
    isplitr
    · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]
      rw [hctrl_meta]; ipureintro; exact ⟨hctrl_inb, trivial, trivial⟩
    isplitr; · ipureintro; exact hgrowth
    isplitr; · ipureintro; exact hitems
    itrivial
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem hashMapSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : HashMapCanonConcretizes_x86_64 v mv) : ShareRel v v :=
  ShareRel.refl_of_isDeepFreezeVal hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2.2.2

/-- Canonical `48B` Layer-3 `SemTyInterp` for `HashMap<K, V, S, A>` on `X86_64`. -/
noncomputable def hashMapSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (hashMapResolvedTy X86_64) (hashMapResolvedTy_wf_x86_64 pc) rfl
    HashMapCanonConcretizes_x86_64 (hashMapSem_hValid_x86_64 pc) hashMapSem_hShare_x86_64

theorem hashMapSemBridge_x86_64 (pc : ProgCtx X86_64) :
    HashMapSemBridge pc (hashMapSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps :=
    mkPrimSemTyInterp_zeroShareSteps (GF := GF) pc _ _ _ _
      (hashMapSem_hValid_x86_64 pc) hashMapSem_hShare_x86_64
  noSafePtrs := by
    simp [hashMapSemTyInterp_x86_64, mkPrimSemTyInterp, hashMapResolvedTy,
      hashMapCanonTy, _root_.MiniRust.Ty.hasNoSafePtrs,
      _root_.MiniRust.Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend :=
    mkPrimSemTyInterp_send (GF := GF) pc _ _ _ _
      (hashMapSem_hValid_x86_64 pc) hashMapSem_hShare_x86_64
  semSync :=
    mkPrimSemTyInterp_sync (GF := GF) pc _ _ _ _
      (hashMapSem_hValid_x86_64 pc) hashMapSem_hShare_x86_64
  shrPlace_split_timeless :=
    mkPrimSemTyInterp_shrPlace_split_timeless (GF := GF) pc _ _ _ _
      (hashMapSem_hValid_x86_64 pc) hashMapSem_hShare_x86_64

/-- Pure concretization relation for canonical `64B` `hash_map::IntoIter` on `X86_64`. -/
def HashMapIntoIterCanonConcretizes_x86_64 (v : LLBCVal) (mv : MrValue) : Prop :=
  AssocValWf v ∧
  ∃ (grp items lsz lal : Int) (pData pCtrl pEnd pAlloc : MrPtr),
    mv = .Tuple [.Int grp, .Ptr pData, .Ptr pCtrl, .Ptr pEnd, .Int items,
                 .Ptr pAlloc, .Int lsz, .Int lal] ∧
    (IntType.usizeTy X86_64).canRepresent grp = true ∧
    SpecInt.inBounds pData.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧ pData.metadata = none ∧
    SpecInt.inBounds pCtrl.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧ pCtrl.metadata = none ∧
    SpecInt.inBounds pEnd.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧ pEnd.metadata = none ∧
    (IntType.usizeTy X86_64).canRepresent items = true ∧
    SpecInt.inBounds pAlloc.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧ pAlloc.metadata = none ∧
    (IntType.usizeTy X86_64).canRepresent lsz = true ∧
    (IntType.usizeTy X86_64).canRepresent lal = true

omit [LLBCBaseGS GF] in
private theorem hashMapIntoIterSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : HashMapIntoIterCanonConcretizes_x86_64 v mv) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (hashMapIntoIterResolvedTy X86_64).ty := by
  rcases hp with ⟨_, grp, items, lsz, lal, pData, pCtrl, pEnd, pAlloc, rfl,
    hgrp, hd_i, hd_m, hc_i, hc_m, he_i, he_m, hitems, ha_i, ha_m, hlsz, hlal⟩
  simp only [hashMapIntoIterResolvedTy, hashMapIntoIterCanonTy, val_valid, tuple_fields_valid,
    SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact hgrp
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]; rw [hd_m]; ipureintro; exact ⟨hd_i, trivial, trivial⟩
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]; rw [hc_m]; ipureintro; exact ⟨hc_i, trivial, trivial⟩
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]; rw [he_m]; ipureintro; exact ⟨he_i, trivial, trivial⟩
  isplitr; · ipureintro; exact hitems
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]; rw [ha_m]; ipureintro; exact ⟨ha_i, trivial, trivial⟩
  isplitr; · ipureintro; exact hlsz
  isplitr; · ipureintro; exact hlal
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem hashMapIntoIterSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : HashMapIntoIterCanonConcretizes_x86_64 v mv) : ShareRel v v :=
  ShareRel.refl_of_isDeepFreezeVal hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2.2.2

/-- Canonical `64B` Layer-3 `SemTyInterp` for `hash_map::IntoIter<K, V, A>` on `X86_64`. -/
noncomputable def hashMapIntoIterSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (hashMapIntoIterResolvedTy X86_64) (hashMapIntoIterResolvedTy_wf_x86_64 pc) rfl
    HashMapIntoIterCanonConcretizes_x86_64
    (hashMapIntoIterSem_hValid_x86_64 pc) hashMapIntoIterSem_hShare_x86_64

theorem hashMapIntoIterSemBridge_x86_64 (pc : ProgCtx X86_64) :
    HashMapIntoIterSemBridge pc (hashMapIntoIterSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps :=
    mkPrimSemTyInterp_zeroShareSteps (GF := GF) pc _ _ _ _
      (hashMapIntoIterSem_hValid_x86_64 pc) hashMapIntoIterSem_hShare_x86_64
  noSafePtrs := by
    simp [hashMapIntoIterSemTyInterp_x86_64, mkPrimSemTyInterp, hashMapIntoIterResolvedTy,
      hashMapIntoIterCanonTy, _root_.MiniRust.Ty.hasNoSafePtrs,
      _root_.MiniRust.Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend :=
    mkPrimSemTyInterp_send (GF := GF) pc _ _ _ _
      (hashMapIntoIterSem_hValid_x86_64 pc) hashMapIntoIterSem_hShare_x86_64
  semSync :=
    mkPrimSemTyInterp_sync (GF := GF) pc _ _ _ _
      (hashMapIntoIterSem_hValid_x86_64 pc) hashMapIntoIterSem_hShare_x86_64
  shrPlace_split_timeless :=
    mkPrimSemTyInterp_shrPlace_split_timeless (GF := GF) pc _ _ _ _
      (hashMapIntoIterSem_hValid_x86_64 pc) hashMapIntoIterSem_hShare_x86_64

end CanonX86_64

section Combinator

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_copset_union_sub_left {A B C : CoPset} (h : A ∪ B ⊆ C) : A ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inl hx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_copset_union_sub_right {A B C : CoPset} (h : A ∪ B ⊆ C) : B ⊆ C :=
  fun x hx => h x ((LawfulSet.mem_union).mpr (Or.inr hx))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_copset_subset_union {A B C : CoPset} (hA : A ⊆ C) (hB : B ⊆ C) : A ∪ B ⊆ C := by
  intro x hx
  rcases (LawfulSet.mem_union).mp hx with hx | hx
  · exact hA x hx
  · exact hB x hx

/-- CoPset unshare mask for single-allocation associative containers. -/
noncomputable def assocMapHiUnshareMask (H_K H_V : HiTyRel T GF Eff pc) (mapSem : SemTyInterp T GF pc)
    (entries : List (H_K.HiTy × H_V.HiTy)) (w : AssocMapShrWit H_K H_V) (u : LLBCVal) : CoPset :=
  mapSem.unshareMask u ∪
    (vecElemUnshareMask H_K (entries.map Prod.fst) w.2.1 ∪
     vecElemUnshareMask H_V (entries.map Prod.snd) w.2.2)

noncomputable abbrev hashMapHiUnshareMask := @assocMapHiUnshareMask T _ GF hlc _ _ _ Eff pc

private theorem hm_vecElemUnshareMask_sub (H_T : HiTyRel T GF Eff pc) :
    ∀ (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)), vecElemUnshareMask H_T xs ws ⊆ ↑syncN
  | a :: xs, (u_i, w_i) :: ws =>
    hm_copset_subset_union (H_T.hiUnshareMask_sub a w_i u_i) (hm_vecElemUnshareMask_sub H_T xs ws)
  | [], _ | _ :: _, [] => LawfulSet.empty_subset

theorem assocMapHiUnshareMask_sub (H_K H_V : HiTyRel T GF Eff pc) (mapSem : SemTyInterp T GF pc)
    (entries : List (H_K.HiTy × H_V.HiTy)) (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    assocMapHiUnshareMask H_K H_V mapSem entries w u ⊆ ↑syncN :=
  hm_copset_subset_union (mapSem.unshareMask_sub u)
    (hm_copset_subset_union
      (hm_vecElemUnshareMask_sub H_K (entries.map Prod.fst) w.2.1)
      (hm_vecElemUnshareMask_sub H_V (entries.map Prod.snd) w.2.2))

private theorem assocMap_semUnshareMask_le (H_K H_V : HiTyRel T GF Eff pc)
    (mapSem : SemTyInterp T GF pc)
    (entries : List (H_K.HiTy × H_V.HiTy)) (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    mapSem.unshareMask u ⊆ assocMapHiUnshareMask H_K H_V mapSem entries w u :=
  fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx)

private theorem assocBackingOwnRel_wf_lemma (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v : LLBCVal) :
    assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt entries v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝ := by
  unfold assocBackingOwnRel
  cases extractHeader? v with
  | none => exact hm_false_entails
  | some _ =>
    iintro ⟨%hp, _⟩
    ipureintro; exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1⟩

private theorem assocBackingShrRel_wf_lemma (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (q : Qp) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝ := by
  unfold assocBackingShrRel
  cases extractHeader? u with
  | none => exact hm_false_entails
  | some _ =>
    iintro ⟨%hp, _⟩
    ipureintro; exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1⟩

private theorem assocElem_share_step (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) (E F : CoPset) (hsub : ↑syncN ⊆ E) :
    assocElemOwn H_T elemSz γt p x ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ w : LLBCVal × H_T.ShrWit,
        assocElemShr H_T elemSz γt 1 p x w ∗ NaPool γt F := by
  unfold assocElemOwn assocElemShr
  by_cases hz : elemSz.bytesNat = 0
  · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
    iintro ⟨⟨%v0, %mv0, Hc0, Hna0, Hown0⟩, Hpool⟩
    imod ((hZst hz).zst_share γt x v0 mv0 E F hsub) $$ [Hc0 Hna0 Hown0 Hpool] with
      ⟨%w0, %u0, %mv0', Hc0', Hshr0, Hpool'⟩
    · iframe Hc0 Hna0 Hown0 Hpool
    imodintro; iexists (u0, w0); isplitr [Hpool']
    · isplitr [Hshr0]; · { iexists mv0'; iexact Hc0' }; iexact Hshr0
    · iexact Hpool'
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨⟨%v0, Hown0⟩, Hpool⟩
    imod (H_T.hi_share_hiPlace γt p x v0 E F hsub) $$ [Hown0 Hpool] with ⟨%w0, %u0, _, Hshr0, Hpool'⟩
    · iframe Hown0 Hpool
    imodintro; iexists (u0, w0); iframe Hshr0 Hpool'

private theorem assocElem_unshare_step (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) (w : LLBCVal × H_T.ShrWit)
    (E F : CoPset) (hmask : H_T.hiUnshareMask x w.2 w.1 ⊆ E) :
    assocElemShr H_T elemSz γt 1 p x w ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> assocElemOwn H_T elemSz γt p x ∗ NaPool γt F := by
  unfold assocElemShr assocElemOwn
  by_cases hz : elemSz.bytesNat = 0
  · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
    iintro ⟨⟨⟨%mv0, Hc0⟩, Hshr0⟩, Hpool⟩
    imod ((hZst hz).zst_unshare γt x w.2 w.1 mv0 E F hmask) $$ [Hc0 Hshr0 Hpool] with
      ⟨%v0', %mv0', Hc0', Hna0', Hown0', Hpool'⟩
    · iframe Hc0 Hshr0 Hpool
    imodintro; isplitr [Hpool']
    · iexists v0', mv0'; iframe Hc0' Hna0' Hown0'
    · iexact Hpool'
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hshr0, Hpool⟩
    imod (H_T.hi_unshare_hiPlace γt p x w.2 w.1 E F hmask) $$ [Hshr0 Hpool] with
      ⟨%v0', _, Hown0', Hpool'⟩
    · iframe Hshr0 Hpool
    imodintro; isplitr [Hpool']; · { iexists v0'; iexact Hown0' }; iexact Hpool'

private theorem assocElem_share_list (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (placeAt : Nat → MrPlace) (E : CoPset) (hsub : ↑syncN ⊆ E) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (F : CoPset),
      ([∗list] i ↦ x_i ∈ xs, assocElemOwn H_T elemSz γt (placeAt (k + i)) x_i) ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ∃ ws : List (LLBCVal × H_T.ShrWit),
          ⌜ws.length = xs.length⌝ ∗
          ([∗list] i ↦ pair ∈ xs.zip ws,
            assocElemShr H_T elemSz γt 1 (placeAt (k + i)) pair.1 pair.2) ∗
          NaPool γt F
  | _, [], F => by
    rw [BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro; iexists []
    isplitr; · { ipureintro; rfl }
    isplitr; · { rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]; itrivial }; iexact Hpool
  | k, x :: xs, F => by
    rw [BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p x_i => assocElemOwn H_T elemSz γt p x_i) k xs]
    iintro ⟨⟨Hown0, Hrest⟩, Hpool⟩
    imod (assocElem_share_step H_T elemSz hZst γt (placeAt (k + 0)) x E F hsub) $$
      [Hown0 Hpool] with ⟨%w0, Hshr0, Hpool1⟩
    · iframe Hown0 Hpool
    imod (assocElem_share_list H_T elemSz hZst γt placeAt E hsub (k + 1) xs F) $$
      [Hrest Hpool1] with ⟨%ws', %hlen', Hshr_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; iexists (w0 :: ws')
    isplitr; · { ipureintro; simp [hlen'] }
    isplitr [Hpool2]
    · rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
        assocBigSepL_shift_succ placeAt
          (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
            assocElemShr H_T elemSz γt 1 p pair.1 pair.2) k (xs.zip ws')]
      iframe Hshr0 Hshr_rest
    · iexact Hpool2

private theorem assocElem_unshare_list (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hZst : elemSz.bytesNat = 0 → VecZstShareSpec H_T)
    (γt : LLBCThreadId) (placeAt : Nat → MrPlace) (E : CoPset) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit)) (F : CoPset),
      ws.length = xs.length → vecElemUnshareMask H_T xs ws ⊆ E →
      ([∗list] i ↦ pair ∈ xs.zip ws,
        assocElemShr H_T elemSz γt 1 (placeAt (k + i)) pair.1 pair.2) ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=>
          ([∗list] i ↦ x_i ∈ xs, assocElemOwn H_T elemSz γt (placeAt (k + i)) x_i) ∗ NaPool γt F
  | _, [], [], F, _, _ => by
    rw [List.zip_nil_left, BigSepL.bigSepL_nil.to_eq]
    iintro ⟨_, Hpool⟩; imodintro
    isplitr; · { rw [BigSepL.bigSepL_nil.to_eq]; itrivial }; iexact Hpool
  | _, [], _ :: _, _, hlen, _ | _, _ :: _, [], _, hlen, _ => by simp at hlen
  | k, x :: xs, (u0, w0) :: ws, F, hlen, hmask => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold vecElemUnshareMask at hmask
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt
        (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
          assocElemShr H_T elemSz γt 1 p pair.1 pair.2) k (xs.zip ws)]
    iintro ⟨⟨Hshr0, Hrest⟩, Hpool⟩
    imod (assocElem_unshare_step H_T elemSz hZst γt (placeAt (k + 0)) x (u0, w0) E F
        (hm_copset_union_sub_left hmask)) $$
      [Hshr0 Hpool] with ⟨Hown0', Hpool1⟩
    · iframe Hshr0 Hpool
    imod (assocElem_unshare_list H_T elemSz hZst γt placeAt E (k + 1) xs ws F hlen
        (hm_copset_union_sub_right hmask)) $$
      [Hrest Hpool1] with ⟨Hown_rest, Hpool2⟩
    · iframe Hrest Hpool1
    imodintro; isplitr [Hpool2]
    · rw [BigSepL.bigSepL_cons.to_eq,
        assocBigSepL_shift_succ placeAt (fun p x_i => assocElemOwn H_T elemSz γt p x_i) k xs]
      iframe Hown0' Hown_rest
    · iexact Hpool2

theorem assocBacking_shareRel_step (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v u : LLBCVal)
    (E F : CoPset) (hsub : ↑syncN ⊆ E) (hsh : ShareRel v u) :
    assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt entries v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ w : AssocMapShrWit H_K H_V,
        assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt 1 entries w u ∗ NaPool γt F := by
  unfold assocBackingOwnRel
  cases hex : extractHeader? v with
  | none => iintro ⟨%hf, _⟩; cases hf
  | some hdr =>
    dsimp only
    let valOff := assocValOffset keySz valAl
    let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
    · simp only [hsb, ↓reduceIte]
      iintro ⟨⟨%hp, Hk, Hv⟩, Hpool⟩
      have hu_eq : u = v := assocValWf_shareRel_left hp.1 hsh
      subst hu_eq
      imod (assocElem_share_list H_K keySz hZstK γt (assocKeyPlace assocDummyPtr 0) E hsub 0
          (entries.map Prod.fst) F) $$ [Hk Hpool] with ⟨%wk, %hlk, Hsk, Hpool1⟩
      · iframe Hk Hpool
      imod (assocElem_share_list H_V valSz hZstV γt (assocValPlace assocDummyPtr 0 0) E hsub 0
          (entries.map Prod.snd) F) $$ [Hv Hpool1] with ⟨%wv, %hlv, Hsv, Hpool2⟩
      · iframe Hv Hpool1
      simp only [List.length_map] at hlk hlv
      imodintro; iexists (0, wk, wv)
      unfold assocBackingShrRel; rw [hex]; dsimp only; simp only [hsb, ↓reduceIte]
      isplitr [Hpool2]
      · isplitr; · { ipureintro; exact ⟨hp.1, hp.2, hlk, hlv⟩ }
        isplitr; · { ipureintro; trivial }; iframe Hsk Hsv
      · iexact Hpool2
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      cases halloc : hdr.alloc? with
      | none =>
        iintro ⟨⟨%hp, %hent⟩, Hpool⟩
        have hu_eq : u = v := assocValWf_shareRel_left hp.1 hsh
        subst hu_eq; subst hent
        imodintro; iexists (0, [], [])
        unfold assocBackingShrRel; rw [hex]; dsimp only
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, halloc]
        isplitr [Hpool]
        · isplitr; · { ipureintro; exact ⟨hp.1, hp.2, rfl, rfl⟩ }; ipureintro; exact ⟨trivial, trivial, trivial, trivial⟩
        · iexact Hpool
      | some alloc =>
        rcases alloc with ⟨ptr, startIdx⟩
        iintro ⟨⟨%hp, %cap, %id, %allocSz, %hal, #Hi, Hun, Hk, Hv⟩, Hpool⟩
        have hu_eq : u = v := assocValWf_shareRel_left hp.1 hsh
        subst hu_eq
        imod (assocElem_share_list H_K keySz hZstK γt (assocKeyPlace ptr slotBytes) E hsub startIdx
            (entries.map Prod.fst) F) $$ [Hk Hpool] with ⟨%wk, %hlk, Hsk, Hpool1⟩
        · iframe Hk Hpool
        imod (assocElem_share_list H_V valSz hZstV γt (assocValPlace ptr slotBytes valOff) E hsub startIdx
            (entries.map Prod.snd) F) $$ [Hv Hpool1] with ⟨%wv, %hlv, Hsv, Hpool2⟩
        · iframe Hv Hpool1
        simp only [List.length_map] at hlk hlv
        imodintro; iexists (cap, wk, wv)
        unfold assocBackingShrRel; rw [hex]; dsimp only
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, halloc]
        isplitr [Hpool2]
        · isplitr; · { ipureintro; exact ⟨hp.1, hp.2, hlk, hlv⟩ }
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
          iframe Hun Hsk Hsv
        · iexact Hpool2

theorem assocBacking_unshareRel_step (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u v' : LLBCVal) (E F : CoPset)
    (hmask : assocMapHiUnshareMask H_K H_V mapSem entries w u ⊆ E)
    (hsh : ShareRel v' u) :
    assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt 1 entries w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt entries v' ∗ NaPool γt F := by
  have hmask_kv := hm_copset_union_sub_right hmask
  have hmask_k := hm_copset_union_sub_left hmask_kv
  have hmask_v := hm_copset_union_sub_right hmask_kv
  unfold assocBackingShrRel
  cases hex : extractHeader? u with
  | none => iintro ⟨%hf, _⟩; cases hf
  | some hdr =>
    dsimp only
    let valOff := assocValOffset keySz valAl
    let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
    · simp only [hsb, ↓reduceIte]
      iintro ⟨⟨%hp, _, Hsk, Hsv⟩, Hpool⟩
      have hv_eq : v' = u := assocValWf_shareRel_right hp.1 hsh
      subst hv_eq
      have hlk : w.2.1.length = (entries.map Prod.fst).length := by simpa using hp.2.2.1
      have hlv : w.2.2.length = (entries.map Prod.snd).length := by simpa using hp.2.2.2
      imod (assocElem_unshare_list H_K keySz hZstK γt (assocKeyPlace assocDummyPtr 0) E 0
          (entries.map Prod.fst) w.2.1 F hlk hmask_k) $$ [Hsk Hpool] with ⟨Hok, Hpool1⟩
      · iframe Hsk Hpool
      imod (assocElem_unshare_list H_V valSz hZstV γt (assocValPlace assocDummyPtr 0 0) E 0
          (entries.map Prod.snd) w.2.2 F hlv hmask_v) $$ [Hsv Hpool1] with ⟨Hov, Hpool2⟩
      · iframe Hsv Hpool1
      imodintro
      unfold assocBackingOwnRel; rw [hex]; dsimp only; simp only [hsb, ↓reduceIte]
      isplitr [Hpool2]
      · isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1⟩ }; iframe Hok Hov
      · iexact Hpool2
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      cases halloc : hdr.alloc? with
      | none =>
        iintro ⟨⟨%hp, %hem⟩, Hpool⟩
        have hv_eq : v' = u := assocValWf_shareRel_right hp.1 hsh
        subst hv_eq
        imodintro
        unfold assocBackingOwnRel; rw [hex]; dsimp only
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, halloc]
        isplitr [Hpool]
        · isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1⟩ }; ipureintro; exact hem.2.1
        · iexact Hpool
      | some alloc =>
        rcases alloc with ⟨ptr, startIdx⟩
        iintro ⟨⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hsk, Hsv⟩, Hpool⟩
        have hv_eq : v' = u := assocValWf_shareRel_right hp.1 hsh
        subst hv_eq
        have hlk : w.2.1.length = (entries.map Prod.fst).length := by simpa using hp.2.2.1
        have hlv : w.2.2.length = (entries.map Prod.snd).length := by simpa using hp.2.2.2
        imod (assocElem_unshare_list H_K keySz hZstK γt (assocKeyPlace ptr slotBytes) E startIdx
            (entries.map Prod.fst) w.2.1 F hlk hmask_k) $$ [Hsk Hpool] with ⟨Hok, Hpool1⟩
        · iframe Hsk Hpool
        imod (assocElem_unshare_list H_V valSz hZstV γt (assocValPlace ptr slotBytes valOff) E startIdx
            (entries.map Prod.snd) w.2.2 F hlv hmask_v) $$ [Hsv Hpool1] with ⟨Hov, Hpool2⟩
        · iframe Hsv Hpool1
        imodintro
        unfold assocBackingOwnRel; rw [hex]; dsimp only
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, halloc]
        isplitr [Hpool2]
        · isplitr; · { ipureintro; exact ⟨hp.1, hp.2.1⟩ }
          iexists w.1, id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
          iframe Hun Hok Hov
        · iexact Hpool2

/-- Generic single-allocation Layer-2 `HiTyRel` combinator for associative key-value collections
    (`HashMap`, `hash_map::IntoIter`, and `BTreeMap`) parameterized by `extractHeader?`
    (`HiTy = List (H_K.HiTy × H_V.HiTy)`, `shareSteps = 0`, `unshareSteps = 0`). -/
noncomputable def assocMapHiTyRelWithSem (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel (List (H_K.HiTy × H_V.HiTy)) (AssocMapShrWit H_K H_V)
    mapSem br.zeroShareSteps br.noSafePtrs
    (assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingOwnRel_wf_lemma extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel_wf_lemma extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel_fractional extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocMapHiUnshareMask H_K H_V mapSem)
    (assocMapHiUnshareMask_sub H_K H_V mapSem)
    (assocMap_semUnshareMask_le H_K H_V mapSem)
    (assocBacking_shareRel_step extractHeader? H_K H_V keySz keyAl valSz valAl hZstK hZstV)
    (assocBacking_unshareRel_step extractHeader? H_K H_V keySz keyAl valSz valAl mapSem hZstK hZstV)
    (assocPairDropItree H_K H_V)

/-- Layer-2 `HiTyRel` combinator for `std::collections::hash::map::HashMap<K, V, S, A>`
    over real Charon `0.1.341` `48B` headers (`extractHashMapHeader?`). -/
noncomputable def hashMapHiTyRelWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel T GF Eff pc :=
  assocMapHiTyRelWithSem extractHashMapHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

/-- Convenience non-ZST `hashMapHiTyRelWithSem`. -/
noncomputable def hashMapHiTyRelNonZst (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hnzK : keySz.bytesNat ≠ 0) (hnzV : valSz.bytesNat ≠ 0) :
    HiTyRel T GF Eff pc :=
  hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br
    (fun h => absurd h hnzK) (fun h => absurd h hnzV)

/-- Layer-2 `HiTyRel` combinator for `std::collections::hash::map::IntoIter<K, V, A>`
    over real Charon `0.1.341` `64B` headers (`extractHashMapIntoIterHeader?`, `[P1-HM-1]`). -/
noncomputable def hashMapIntoIterHiTyRelWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (iterSem : SemTyInterp T GF pc) (br : HashMapIntoIterSemBridge pc iterSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel T GF Eff pc :=
  assocMapHiTyRelWithSem (extractHashMapIntoIterHeader? (assocSlotBytes keySz keyAl valSz valAl))
    H_K H_V keySz keyAl valSz valAl iterSem br hZstK hZstV

end Combinator

section X86_64Alias

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Ready-to-use `48B` `X86_64` `hashMapHiTyRel` over `hashMapSemTyInterp_x86_64`. -/
noncomputable def hashMapHiTyRel {pc : ProgCtx X86_64} (H_K H_V : HiTyRel X86_64 GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel X86_64 GF Eff pc :=
  hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl
    (hashMapSemTyInterp_x86_64 pc) (hashMapSemBridge_x86_64 pc) hZstK hZstV

/-- Ready-to-use `64B` `X86_64` `hashMapIntoIterHiTyRel` over `hashMapIntoIterSemTyInterp_x86_64`. -/
noncomputable def hashMapIntoIterHiTyRel {pc : ProgCtx X86_64} (H_K H_V : HiTyRel X86_64 GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel X86_64 GF Eff pc :=
  hashMapIntoIterHiTyRelWithSem H_K H_V keySz keyAl valSz valAl
    (hashMapIntoIterSemTyInterp_x86_64 pc) (hashMapIntoIterSemBridge_x86_64 pc) hZstK hZstV

end X86_64Alias

end HashMapSemAndCombinator

/-! ## Section 4: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, Carriers, & `SymEraseCompat` -/

section HashMapClassesCarriersAndEraseCompat

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem assocMapHiTyRelWithSem_hiPureDrop (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  ⟨fun entries => assocPairDropItree_pureDrop H_K H_V entries⟩

instance instHiPureDropAssocMapWithSem (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiPureDrop extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem hashMapHiTyRelWithSem_hiPureDrop (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiPureDrop extractHashMapHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

instance instHiPureDropHashMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  hashMapHiTyRelWithSem_hiPureDrop H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

private theorem assocElemOwn_send (H_T : HiTyRel T GF Eff pc) [hs : HiSend H_T]
    (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (x : H_T.HiTy) :
    assocElemOwn H_T elemSz γt₁ p x ⊢@{IProp GF} assocElemOwn H_T elemSz γt₂ p x := by
  unfold assocElemOwn
  by_cases hz : elemSz.bytesNat == 0
  · simp only [hz, ↓reduceIte]; iintro ⟨%v_i, %mv_i, Hc, Hna, Hown⟩
    iexists v_i, mv_i; isplitl [Hc]; · { iexact Hc }
    isplitl [Hna]; · { iapply (hs.sem_send.2 γt₁ γt₂ v_i); iexact Hna }
    iapply (hs.ownRel_send γt₁ γt₂ x v_i); iexact Hown
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]; iintro ⟨%v_i, Hown⟩
    iexists v_i; iapply (hs.ownHiPlace γt₁ γt₂ p x v_i); iexact Hown

private theorem assocElemOwnList_send (H_T : HiTyRel T GF Eff pc) [HiSend H_T]
    (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (placeAt : Nat → MrPlace) (k : Nat) (xs : List H_T.HiTy) :
    ([∗list] i ↦ x_i ∈ xs, assocElemOwn H_T elemSz γt₁ (placeAt (k + i)) x_i) ⊢@{IProp GF}
      ([∗list] i ↦ x_i ∈ xs, assocElemOwn H_T elemSz γt₂ (placeAt (k + i)) x_i) :=
  BigSepL.bigSepL_mono fun {i x_i} _ => assocElemOwn_send H_T elemSz γt₁ γt₂ (placeAt (k + i)) x_i

theorem assocMapHiTyRelWithSem_hiSend (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc) (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K) (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) := by
  refine mkNoSafePtrHiTyRel_hiSend _ _ mapSem br.zeroShareSteps br.noSafePtrs
    (assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl) _ _ _ _ _ _ _ _
    (assocPairDropItree H_K H_V) _ br.semSend (fun γt₁ γt₂ entries v => ?_)
  unfold assocBackingOwnRel
  cases extractHeader? v with
  | none => exact .rfl
  | some hdr =>
    dsimp only
    let valOff := assocValOffset keySz valAl; let slotBytes := assocSlotBytes keySz keyAl valSz valAl
    by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
    · simp only [hsb, ↓reduceIte]; iintro ⟨%hp, Hk, Hv⟩; isplitr; · { ipureintro; exact hp }
      isplitl [Hk]
      · iapply (assocElemOwnList_send H_K keySz γt₁ γt₂ (assocKeyPlace assocDummyPtr 0) 0); iexact Hk
      · iapply (assocElemOwnList_send H_V valSz γt₁ γt₂ (assocValPlace assocDummyPtr 0 0) 0); iexact Hv
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      cases hdr.alloc? with
      | none => exact .rfl
      | some alloc =>
        rcases alloc with ⟨ptr, startIdx⟩
        iintro ⟨%hp, %cap, %id, %allocSz, %hal, #Hi, Hun, Hk, Hv⟩
        isplitr; · { ipureintro; exact hp }
        iexists cap, id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
        isplitl [Hun]; · { iexact Hun }
        isplitl [Hk]
        · iapply (assocElemOwnList_send H_K keySz γt₁ γt₂ (assocKeyPlace ptr slotBytes) startIdx); iexact Hk
        · iapply (assocElemOwnList_send H_V valSz γt₁ γt₂ (assocValPlace ptr slotBytes valOff) startIdx); iexact Hv

instance instHiSendAssocMapWithSem (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc) (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K) (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiSend extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem hashMapHiTyRelWithSem_hiSend (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K) (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiSend extractHashMapHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

instance instHiSendHashMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K) (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  hashMapHiTyRelWithSem_hiSend H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_split_timeless_false
    (P : LLBCThreadId → Qp → IProp GF) (hP : ∀ γt q, P γt q ⊢@{IProp GF} ⌜False⌝) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, P γt q ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  refine ⟨iprop(⌜False⌝), fun _ => iprop(emp), inferInstance, inferInstance,
    fun _ => inferInstance, fun γt q => ?_⟩
  isplit
  · iintro H; isplitl [H]; · { iapply (hP γt q); iexact H }; itrivial
  · iintro ⟨%hf, _⟩; cases hf

private theorem assocElemShr_sync (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace)
    (x : H_T.HiTy) (w : LLBCVal × H_T.ShrWit) :
    assocElemShr H_T elemSz γt₁ q p x w ⊢@{IProp GF} assocElemShr H_T elemSz γt₂ q p x w := by
  unfold assocElemShr
  by_cases hz : elemSz.bytesNat == 0
  · simp only [hz, ↓reduceIte]; iintro ⟨Hc, Hs⟩; isplitl [Hc]; · { iexact Hc }
    iapply (hs.shrRel_sync γt₁ γt₂ q x w.2 w.1); iexact Hs
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact hs.shrHiPlace γt₁ γt₂ q p x w.2 w.1

private theorem assocElemShrList_sync (H_T : HiTyRel T GF Eff pc) [HiSync H_T]
    (elemSz : Size) (γt₁ γt₂ : LLBCThreadId) (q : Qp) (placeAt : Nat → MrPlace) (k : Nat)
    (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))) :
    ([∗list] i ↦ pair ∈ pairs, assocElemShr H_T elemSz γt₁ q (placeAt (k + i)) pair.1 pair.2) ⊢@{IProp GF}
      ([∗list] i ↦ pair ∈ pairs, assocElemShr H_T elemSz γt₂ q (placeAt (k + i)) pair.1 pair.2) :=
  BigSepL.bigSepL_mono fun {i pair} _ => assocElemShr_sync H_T elemSz γt₁ γt₂ q (placeAt (k + i)) pair.1 pair.2

private theorem assocElemShr_split_timeless (H_T : HiTyRel T GF Eff pc) [hs : HiSync H_T]
    (elemSz : Size) (p : MrPlace) (x : H_T.HiTy) (w : LLBCVal × H_T.ShrWit) :
    ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
      Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
      (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
      (∀ γt q, assocElemShr H_T elemSz γt q p x w ⊣⊢@{IProp GF} Spine ∗ Core q) := by
  unfold assocElemShr
  by_cases hz : elemSz.bytesNat == 0
  · simp only [hz, ↓reduceIte]
    obtain ⟨S, C, hP, hF, hT, hEq⟩ := hs.shrRel_split_timeless x w.2 w.1
    haveI : Persistent (PROP := IProp GF) (∃ mv_i, H_T.semInterp.concretizes w.1 mv_i) :=
      @Iris.BI.exists_persistent _ _ _ _ (fun mv_i => H_T.semInterp.concretizes_persistent w.1 mv_i)
    refine ⟨iprop((∃ mv_i, H_T.semInterp.concretizes w.1 mv_i) ∗ S), C, inferInstance, hF, hT,
      fun γt q => ?_⟩
    isplit
    · iintro ⟨#Hc, Hs⟩; icases (hEq γt q).mp $$ Hs with ⟨#HS, HC⟩
      isplitr [HC]; · { iframe Hc HS }; iexact HC
    · iintro ⟨⟨#Hc, #HS⟩, HC⟩; isplitr; · { iexact Hc }; iapply (hEq γt q).mpr; iframe HS HC
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact hs.shrHiPlace_split_timeless p x w.2 w.1

private theorem assocElemShrList_split_timeless (H_T : HiTyRel T GF Eff pc) [HiSync H_T]
    (elemSz : Size) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (pairs : List (H_T.HiTy × (LLBCVal × H_T.ShrWit))),
      ∃ (Spine : IProp GF) (Core : Qp → IProp GF),
        Persistent (PROP := IProp GF) Spine ∧ Fractional (PROP := IProp GF) Core ∧
        (∀ q, Timeless (PROP := IProp GF) (Core q)) ∧
        (∀ γt q, ([∗list] i ↦ pair ∈ pairs,
          assocElemShr H_T elemSz γt q (placeAt (k + i)) pair.1 pair.2) ⊣⊢@{IProp GF}
            Spine ∗ Core q)
  | _, [] => ⟨iprop(emp), fun _ => iprop(emp), inferInstance, inferInstance, fun _ => inferInstance,
      fun _ _ => by rw [BigSepL.bigSepL_nil.to_eq]; exact BI.emp_sep.symm⟩
  | k, (x, w) :: rest => by
    obtain ⟨S1, C1, hP1, hF1, hT1, hEq1⟩ := assocElemShr_split_timeless H_T elemSz (placeAt (k + 0)) x w
    obtain ⟨S2, C2, hP2, hF2, hT2, hEq2⟩ := assocElemShrList_split_timeless H_T elemSz placeAt (k + 1) rest
    refine ⟨iprop(S1 ∗ S2), fun q => iprop(C1 q ∗ C2 q), inferInstance, inferInstance,
      fun _ => inferInstance, fun γt q => ?_⟩
    rw [BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q p pair.1 pair.2) k rest]
    dsimp only; isplit
    · iintro ⟨H1, H2⟩
      icases (hEq1 γt q).mp $$ H1 with ⟨#HS1, HC1⟩
      icases (hEq2 γt q).mp $$ H2 with ⟨#HS2, HC2⟩
      isplitr [HC1 HC2]; · { iframe HS1 HS2 }; iframe HC1 HC2
    · iintro ⟨⟨HS1, HS2⟩, ⟨HC1, HC2⟩⟩
      isplitl [HS1 HC1]; · { iapply (hEq1 γt q).mpr; iframe HS1 HC1 }
      · iapply (hEq2 γt q).mpr; iframe HS2 HC2

theorem assocMapHiTyRelWithSem_hiSync (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) where
  sem_sync := br.semSync
  shrPlace_split_timeless := br.shrPlace_split_timeless
  shrRel_sync γt₁ γt₂ q entries w u := by
    dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel, assocBackingShrRel]
    cases extractHeader? u with
    | none => exact .rfl
    | some hdr =>
      dsimp only
      let valOff := assocValOffset keySz valAl
      let slotBytes := assocSlotBytes keySz keyAl valSz valAl
      by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
      · simp only [hsb, ↓reduceIte]
        iintro ⟨%hp, %hc, Hk, Hv⟩; isplitr; · { ipureintro; exact hp }; isplitr; · { ipureintro; exact hc }
        isplitl [Hk]
        · iapply (assocElemShrList_sync H_K keySz γt₁ γt₂ q (assocKeyPlace assocDummyPtr 0) 0); iexact Hk
        · iapply (assocElemShrList_sync H_V valSz γt₁ γt₂ q (assocValPlace assocDummyPtr 0 0) 0); iexact Hv
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        cases hdr.alloc? with
        | none => exact .rfl
        | some alloc =>
          rcases alloc with ⟨ptr, startIdx⟩
          iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hk, Hv⟩
          isplitr; · { ipureintro; exact hp }
          iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
          isplitl [Hun]; · { iexact Hun }
          isplitl [Hk]
          · iapply (assocElemShrList_sync H_K keySz γt₁ γt₂ q (assocKeyPlace ptr slotBytes) startIdx); iexact Hk
          · iapply (assocElemShrList_sync H_V valSz γt₁ γt₂ q (assocValPlace ptr slotBytes valOff) startIdx); iexact Hv
  shrRel_split_timeless entries w u := by
    dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel, assocBackingShrRel]
    cases extractHeader? u with
    | none => exact hm_split_timeless_false _ fun _ _ => .rfl
    | some hdr =>
      dsimp only
      let valOff := assocValOffset keySz valAl
      let slotBytes := assocSlotBytes keySz keyAl valSz valAl
      let blockAl := assocBlockAlign keyAl valAl
      let pureHdr : Prop := AssocValWf u ∧ hdr.len = entries.length ∧
        w.2.1.length = entries.length ∧ w.2.2.length = entries.length
      by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
      · simp only [hsb, ↓reduceIte]
        obtain ⟨SK, CK, hPK, hFK, hTK, hEqK⟩ :=
          assocElemShrList_split_timeless H_K keySz (assocKeyPlace assocDummyPtr 0) 0
            ((entries.map Prod.fst).zip w.2.1)
        obtain ⟨SV, CV, hPV, hFV, hTV, hEqV⟩ :=
          assocElemShrList_split_timeless H_V valSz (assocValPlace assocDummyPtr 0 0) 0
            ((entries.map Prod.snd).zip w.2.2)
        refine ⟨iprop(⌜pureHdr ∧ w.1 = 0⌝ ∗ SK ∗ SV), fun q => iprop(CK q ∗ CV q),
          inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
        dsimp only; isplit
        · iintro ⟨%hp, %hc, Hk, Hv⟩
          icases (hEqK γt q).mp $$ Hk with ⟨#HSK, HCK⟩
          icases (hEqV γt q).mp $$ Hv with ⟨#HSV, HCV⟩
          isplitr [HCK HCV]; · { isplitr; · { ipureintro; exact ⟨hp, hc⟩ }; iframe HSK HSV }; iframe HCK HCV
        · iintro ⟨⟨%hpc, #HSK, #HSV⟩, HCK, HCV⟩
          isplitr; · { ipureintro; exact hpc.1 }; isplitr; · { ipureintro; exact hpc.2 }
          isplitl [HCK]; · { iapply (hEqK γt q).mpr; iframe HSK HCK }
          · iapply (hEqV γt q).mpr; iframe HSV HCV
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        cases hdr.alloc? with
        | none =>
          let cond := pureHdr ∧ (w.1 = 0 ∧ entries = [] ∧ w.2.1 = [] ∧ w.2.2 = [])
          refine ⟨iprop(⌜cond⌝), fun _ => iprop(emp), inferInstance, inferInstance,
            fun _ => inferInstance, fun _ _ => ?_⟩
          isplit
          · iintro ⟨%hp, %hem⟩; isplitr; · { ipureintro; exact ⟨hp, hem⟩ }; itrivial
          · iintro ⟨%hc, _⟩; isplitr; · { ipureintro; exact hc.1 }; ipureintro; exact hc.2
        | some alloc =>
          rcases alloc with ⟨ptr, startIdx⟩
          cases hprov : ptr.thin_pointer.provenance with
          | none =>
            refine hm_split_timeless_false _ fun _ _ => ?_
            iintro ⟨_, %id, %allocSz, %hal, _⟩
            have h1 := hal.prov; rw [hprov] at h1; cases h1
          | some prov =>
            rcases prov with ⟨id, ⟨⟩⟩
            let allocSz : Size := ⟨w.1 * slotBytes⟩
            obtain ⟨SK, CK, hPK, hFK, hTK, hEqK⟩ :=
              assocElemShrList_split_timeless H_K keySz (assocKeyPlace ptr slotBytes) startIdx
                ((entries.map Prod.fst).zip w.2.1)
            obtain ⟨SV, CV, hPV, hFV, hTV, hEqV⟩ :=
              assocElemShrList_split_timeless H_V valSz (assocValPlace ptr slotBytes valOff) startIdx
                ((entries.map Prod.snd).zip w.2.2)
            let cond : Prop := pureHdr ∧ AssocAllocPure T slotBytes blockAl ptr startIdx
              entries.length w.1 id allocSz
            refine ⟨iprop(⌜cond⌝ ∗ alloc_info (T := T) id .Heap ptr.thin_pointer.addr allocSz blockAl ∗ SK ∗ SV),
              fun q => iprop(assocAllocUninitAndPads T id startIdx entries.length w.1
                keySz.bytesNat valOff valSz.bytesNat slotBytes (.own q) ∗ CK q ∗ CV q),
              inferInstance, inferInstance, fun _ => inferInstance, fun γt q => ?_⟩
            dsimp only; isplit
            · iintro ⟨%hp, %id', %allocSz', %hal, #Hi, Hun, Hk, Hv⟩
              have hid : id = id' := by have h := hal.prov; rw [hprov] at h; cases h; rfl
              subst hid
              have hasz : allocSz = allocSz' := by
                cases allocSz' with | mk r => have h : r = w.1 * slotBytes := hal.bytesNat_eq; subst h; rfl
              subst hasz
              icases (hEqK γt q).mp $$ Hk with ⟨#HSK, HCK⟩
              icases (hEqV γt q).mp $$ Hv with ⟨#HSV, HCV⟩
              isplitr [Hun HCK HCV]
              · isplitr; · { ipureintro; exact ⟨hp, hal⟩ }; iframe Hi HSK HSV
              · iframe Hun HCK HCV
            · iintro ⟨⟨%hc, #Hi, #HSK, #HSV⟩, Hun, HCK, HCV⟩
              isplitr; · { ipureintro; exact hc.1 }
              iexists id, allocSz; isplitr; · { ipureintro; exact hc.2 }; isplitr; · { iexact Hi }
              isplitl [Hun]; · { iexact Hun }
              isplitl [HCK]; · { iapply (hEqK γt q).mpr; iframe HSK HCK }
              · iapply (hEqV γt q).mpr; iframe HSV HCV

instance instHiSyncAssocMapWithSem (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiSync extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem hashMapHiTyRelWithSem_hiSync (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiSync extractHashMapHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

instance instHiSyncHashMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  hashMapHiTyRelWithSem_hiSync H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV

omit [LLBCBaseGS GF] in
private theorem hm_live_place_pts_own_one_excl
    (env : GlobalEnv (BasicMem T)) (p : MrPlace) (v₁ v₂ : MrValue) (ty : _root_.MiniRust.Ty)
    (sz : Size) (al : Align) (hlay : ty.layout? T = some (.Sized sz al)) (hpos : sz.bytesNat > 0) :
    live_place_pts T env p (.own 1) v₁ ty -∗
    live_place_pts T env p (.own 1) v₂ ty -∗ (⌜False⌝ : IProp GF) := by
  iintro H1 H2
  icases live_place_pts_decode env p (.own 1) v₁ ty $$ H1 with ⟨%bs1, _, Hraw1, _⟩
  icases live_place_pts_decode env p (.own 1) v₂ ty $$ H2 with ⟨%bs2, _, Hraw2, _⟩
  unfold live_place_pts_raw
  icases Hraw1 with ⟨%id1, %k1, %ba1, %asz1, %aal1, %off1, %sz1, %al1, %hp1, #Hi1, Hsl1⟩
  icases Hraw2 with ⟨%id2, %k2, %ba2, %asz2, %aal2, %off2, %sz2, %al2, %hp2, #Hi2, Hsl2⟩
  have hid : id1 = id2 := by have a := hp1.2.1; have b := hp2.2.1; rw [a] at b; cases b; rfl
  subst hid
  ihave %heq := alloc_info_agree id1 k1 k2 ba1 ba2 asz1 asz2 aal1 aal2 $$ Hi1 Hi2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  have hoff : off1 = off2 := by
    have a : off1.bytes = p.ptr.thin_pointer.addr - ba1 := hp1.2.2.1
    have b : off2.bytes = p.ptr.thin_pointer.addr - ba1 := hp2.2.2.1
    cases off1 with | mk r1 => cases off2 with | mk r2 =>
    change (r1 : Int) = p.ptr.thin_pointer.addr - ba1 at a
    change (r2 : Int) = p.ptr.thin_pointer.addr - ba1 at b
    congr; omega
  subst hoff
  have hbs1 : bs1.length = sz.bytesNat := by
    have h := hp1.2.2.2.1; rw [hlay] at h; cases h; exact hp1.2.2.2.2.2.2
  have hbs2 : bs2.length = sz.bytesNat := by
    have h := hp2.2.2.2.1; rw [hlay] at h; cases h; exact hp2.2.2.2.2.2.2
  cases bs1 with
  | nil => simp at hbs1; omega
  | cons b1 bs1' =>
    cases bs2 with
    | nil => simp at hbs2; omega
    | cons b2 bs2' =>
      icases (live_slice_pts_cons id1 off1 (.own 1) b1 bs1').mp $$ Hsl1 with ⟨Hb1, _⟩
      icases (live_slice_pts_cons id1 off1 (.own 1) b2 bs2').mp $$ Hsl2 with ⟨Hb2, _⟩
      unfold live_byte_pts
      icases Hb1 with ⟨%dk1, %dba1, %dsz1, %dal1, _, _, Hbyte1, _⟩
      icases Hb2 with ⟨%dk2, %dba2, %dsz2, %dal2, _, _, Hbyte2, _⟩
      icombine Hbyte1 Hbyte2 gives ⟨%hv, _⟩
      exact absurd (DFrac.valid_own_op hv) (by decide)

private theorem assocElemZstOwnList_agree (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hz : elemSz.bytesNat = 0)
    (hz_ag : ∀ γt a₁ a₂ v₁ v₂, H_T.ownRel γt a₁ v₁ -∗ H_T.ownRel γt a₂ v₂ -∗ (⌜a₁ = a₂⌝ : IProp GF))
    (γt : LLBCThreadId) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (xs₁ xs₂ : List H_T.HiTy), xs₁.length = xs₂.length →
      ([∗list] i ↦ x_i ∈ xs₁, assocElemOwn H_T elemSz γt (placeAt (k + i)) x_i) -∗
      ([∗list] i ↦ x_i ∈ xs₂, assocElemOwn H_T elemSz γt (placeAt (k + i)) x_i) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | _, [], [], _ => by iintro _ _; ipureintro; rfl
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp at h
  | k, x₁ :: xs₁, x₂ :: xs₂, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hz1 : assocElemOwn H_T elemSz γt (placeAt (k + 0)) x₁ =
        iprop(∃ v_i mv_i, H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x₁ v_i) := by
      unfold assocElemOwn; simp [hz]
    have hz2 : assocElemOwn H_T elemSz γt (placeAt (k + 0)) x₂ =
        iprop(∃ v_i mv_i, H_T.semInterp.concretizes v_i mv_i ∗ H_T.semInterp.ownNoAddr γt v_i ∗ H_T.ownRel γt x₂ v_i) := by
      unfold assocElemOwn; simp [hz]
    rw [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq, hz1, hz2,
      assocBigSepL_shift_succ placeAt (fun p x_i => assocElemOwn H_T elemSz γt p x_i) k xs₁,
      assocBigSepL_shift_succ placeAt (fun p x_i => assocElemOwn H_T elemSz γt p x_i) k xs₂]
    iintro ⟨⟨%v₁, %mv₁, _, _, Ho1⟩, Ht1⟩ ⟨⟨%v₂, %mv₂, _, _, Ho2⟩, Ht2⟩
    ihave %hx := hz_ag γt x₁ x₂ v₁ v₂ $$ Ho1 Ho2
    ihave %htl := assocElemZstOwnList_agree H_T elemSz hz hz_ag γt placeAt (k + 1) xs₁ xs₂ hlen $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

private theorem assocElemShr_agree (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hag : VecElemAgree H_T elemSz) (γt : LLBCThreadId) (q₁ q₂ : Qp) (p : MrPlace)
    (a₁ a₂ : H_T.HiTy) (w₁ w₂ : LLBCVal × H_T.ShrWit) :
    assocElemShr H_T elemSz γt q₁ p a₁ w₁ -∗
    assocElemShr H_T elemSz γt q₂ p a₂ w₂ -∗ (⌜a₁ = a₂⌝ : IProp GF) := by
  unfold assocElemShr
  by_cases hz : elemSz.bytesNat = 0
  · simp only [beq_iff_eq.mpr hz, ↓reduceIte]
    iintro ⟨_, Hs1⟩ ⟨_, Hs2⟩
    iapply (hag.zst_shr_agree hz γt q₁ q₂ a₁ a₂ w₁.2 w₂.2 w₁.1 w₂.1) $$ Hs1 Hs2
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact hag.nonZst_shrHiPlace_agree hz γt q₁ q₂ p a₁ a₂ w₁.2 w₂.2 w₁.1 w₂.1

private theorem assocElemShrList_agree (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hag : VecElemAgree H_T elemSz) (γt : LLBCThreadId) (q₁ q₂ : Qp) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (xs₁ xs₂ : List H_T.HiTy) (ws₁ ws₂ : List (LLBCVal × H_T.ShrWit)),
      xs₁.length = xs₂.length → ws₁.length = xs₁.length → ws₂.length = xs₂.length →
      ([∗list] i ↦ pair ∈ xs₁.zip ws₁,
        assocElemShr H_T elemSz γt q₁ (placeAt (k + i)) pair.1 pair.2) -∗
      ([∗list] i ↦ pair ∈ xs₂.zip ws₂,
        assocElemShr H_T elemSz γt q₂ (placeAt (k + i)) pair.1 pair.2) -∗
      (⌜xs₁ = xs₂⌝ : IProp GF)
  | _, [], [], _, _, _, _, _ => by iintro _ _; ipureintro; rfl
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _, _ :: _, _, [], _, _, hw1, _ => by simp at hw1
  | _, _, _ :: _, _, [], _, _, hw2 => by simp at hw2
  | k, x₁ :: xs₁, x₂ :: xs₂, w₁ :: ws₁, w₂ :: ws₂, hlen, hw1, hw2 => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen hw1 hw2
    rw [List.zip_cons_cons, List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q₁ p pair.1 pair.2) k (xs₁.zip ws₁),
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q₂ p pair.1 pair.2) k (xs₂.zip ws₂)]
    iintro ⟨Hs1, Ht1⟩ ⟨Hs2, Ht2⟩
    ihave %hx := assocElemShr_agree H_T elemSz hag γt q₁ q₂ (placeAt (k + 0)) x₁ x₂ w₁ w₂ $$ Hs1 Hs2
    ihave %htl := assocElemShrList_agree H_T elemSz hag γt q₁ q₂ placeAt (k + 1) xs₁ xs₂ ws₁ ws₂
      hlen hw1 hw2 $$ Ht1 Ht2
    ipureintro; subst hx htl; rfl

theorem assocMapHiTyRelWithSem_hiAgree (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (hlayK : H_K.semInterp.resolvedTy.ty.layout? T = some (.Sized keySz keyAl))
    (hsizedK : H_K.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeK : VecElemAgree H_K keySz)
    (hlayV : H_V.semInterp.resolvedTy.ty.layout? T = some (.Sized valSz valAl))
    (hsizedV : H_V.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeV : VecElemAgree H_V valSz) :
    HiAgree (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) := by
  refine mkNoSafePtrHiTyRel_hiAgree (List (H_K.HiTy × H_V.HiTy)) (AssocMapShrWit H_K H_V)
    mapSem br.zeroShareSteps br.noSafePtrs
    (assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingOwnRel_wf_lemma extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel_wf_lemma extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocBackingShrRel_fractional extractHeader? H_K H_V keySz keyAl valSz valAl)
    (assocMapHiUnshareMask H_K H_V mapSem)
    (assocMapHiUnshareMask_sub H_K H_V mapSem)
    (assocMap_semUnshareMask_le H_K H_V mapSem)
    (assocBacking_shareRel_step extractHeader? H_K H_V keySz keyAl valSz valAl hZstK hZstV)
    (assocBacking_unshareRel_step extractHeader? H_K H_V keySz keyAl valSz valAl mapSem hZstK hZstV)
    (assocPairDropItree H_K H_V) _ ?_ ?_
  · intro γt e₁ e₂ v
    unfold assocBackingOwnRel
    cases extractHeader? v with
    | none => iintro %hf _; cases hf
    | some hdr =>
      dsimp only
      let valOff := assocValOffset keySz valAl
      let slotBytes := assocSlotBytes keySz keyAl valSz valAl
      by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
      · simp only [hsb, ↓reduceIte]
        have hkv0 := (assocSlotBytes_eq_zero_iff keySz keyAl valSz valAl).mp (beq_iff_eq.mp hsb)
        iintro ⟨%hp1, Hk1, Hv1⟩ ⟨%hp2, Hk2, Hv2⟩
        have hlen : e₁.length = e₂.length := hp1.2.symm.trans hp2.2
        have hlenK : (e₁.map Prod.fst).length = (e₂.map Prod.fst).length := by simpa using hlen
        have hlenV : (e₁.map Prod.snd).length = (e₂.map Prod.snd).length := by simpa using hlen
        ihave %heqK := assocElemZstOwnList_agree H_K keySz hkv0.1 (hAgreeK.zst_own_agree hkv0.1) γt
          (assocKeyPlace assocDummyPtr 0) 0 (e₁.map Prod.fst) (e₂.map Prod.fst) hlenK $$ Hk1 Hk2
        ihave %heqV := assocElemZstOwnList_agree H_V valSz hkv0.2 (hAgreeV.zst_own_agree hkv0.2) γt
          (assocValPlace assocDummyPtr 0 0) 0 (e₁.map Prod.snd) (e₂.map Prod.snd) hlenV $$ Hv1 Hv2
        ipureintro; exact list_eq_of_map_fst_map_snd heqK heqV
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        cases hdr.alloc? with
        | none =>
          iintro ⟨_, %h1⟩ ⟨_, %h2⟩; ipureintro; subst h1 h2; rfl
        | some alloc =>
          rcases alloc with ⟨ptr, startIdx⟩
          iintro ⟨%hp1, %_, %_, %_, _, _, _, Hk1, Hv1⟩ ⟨%hp2, %_, %_, %_, _, _, _, Hk2, Hv2⟩
          have hlen : e₁.length = e₂.length := hp1.2.symm.trans hp2.2
          cases e₁ with
          | nil =>
            cases e₂ with
            | nil => ipureintro; rfl
            | cons _ _ => simp at hlen
          | cons p₁ e₁' =>
            cases e₂ with
            | nil => simp at hlen
            | cons p₂ e₂' =>
              by_cases hkz : keySz.bytesNat = 0
              · have hvz : valSz.bytesNat ≠ 0 := by
                  intro hv0
                  exact hsb (beq_iff_eq.mpr ((assocSlotBytes_eq_zero_iff keySz keyAl valSz valAl).mpr ⟨hkz, hv0⟩))
                have hhdV : ∀ (p : H_K.HiTy × H_V.HiTy) (es : List (H_K.HiTy × H_V.HiTy)),
                    ([∗list] i ↦ v_i ∈ (p :: es).map Prod.snd,
                      assocElemOwn H_V valSz γt (assocValPlace ptr slotBytes valOff (startIdx + i)) v_i) ⊢@{IProp GF}
                    ∃ v_0 : LLBCVal, H_V.ownHiPlace γt (assocValPlace ptr slotBytes valOff (startIdx + 0)) p.2 v_0 := by
                  intro p es; simp only [List.map_cons, BigSepL.bigSepL_cons.to_eq]
                  unfold assocElemOwn; simp only [beq_false_of_ne hvz, Bool.false_eq_true, ↓reduceIte]
                  iintro ⟨H0, _⟩; iexact H0
                icases (hhdV p₁ e₁') $$ Hv1 with ⟨%v₁, H1⟩
                icases (hhdV p₂ e₂') $$ Hv2 with ⟨%v₂, H2⟩
                icases H_V.hi_load_val_hiPlace γt (assocValPlace ptr slotBytes valOff (startIdx + 0))
                  p₁.2 v₁ hsizedV $$ H1 with ⟨%mv₁, Hpt1, _, _⟩
                icases H_V.hi_load_val_hiPlace γt (assocValPlace ptr slotBytes valOff (startIdx + 0))
                  p₂.2 v₂ hsizedV $$ H2 with ⟨%mv₂, Hpt2, _, _⟩
                ihave %hf := hm_live_place_pts_own_one_excl pc.env
                  (assocValPlace ptr slotBytes valOff (startIdx + 0)) mv₁ mv₂
                  H_V.semInterp.resolvedTy.ty valSz valAl hlayV (Nat.pos_of_ne_zero hvz) $$ Hpt1 Hpt2
                cases hf
              · have hhdK : ∀ (p : H_K.HiTy × H_V.HiTy) (es : List (H_K.HiTy × H_V.HiTy)),
                    ([∗list] i ↦ k_i ∈ (p :: es).map Prod.fst,
                      assocElemOwn H_K keySz γt (assocKeyPlace ptr slotBytes (startIdx + i)) k_i) ⊢@{IProp GF}
                    ∃ v_0 : LLBCVal, H_K.ownHiPlace γt (assocKeyPlace ptr slotBytes (startIdx + 0)) p.1 v_0 := by
                  intro p es; simp only [List.map_cons, BigSepL.bigSepL_cons.to_eq]
                  unfold assocElemOwn; simp only [beq_false_of_ne hkz, Bool.false_eq_true, ↓reduceIte]
                  iintro ⟨H0, _⟩; iexact H0
                icases (hhdK p₁ e₁') $$ Hk1 with ⟨%v₁, H1⟩
                icases (hhdK p₂ e₂') $$ Hk2 with ⟨%v₂, H2⟩
                icases H_K.hi_load_val_hiPlace γt (assocKeyPlace ptr slotBytes (startIdx + 0))
                  p₁.1 v₁ hsizedK $$ H1 with ⟨%mv₁, Hpt1, _, _⟩
                icases H_K.hi_load_val_hiPlace γt (assocKeyPlace ptr slotBytes (startIdx + 0))
                  p₂.1 v₂ hsizedK $$ H2 with ⟨%mv₂, Hpt2, _, _⟩
                ihave %hf := hm_live_place_pts_own_one_excl pc.env
                  (assocKeyPlace ptr slotBytes (startIdx + 0)) mv₁ mv₂
                  H_K.semInterp.resolvedTy.ty keySz keyAl hlayK (Nat.pos_of_ne_zero hkz) $$ Hpt1 Hpt2
                cases hf
  · intro γt q₁ q₂ e₁ e₂ w₁ w₂ u
    unfold assocBackingShrRel
    cases extractHeader? u with
    | none => iintro %hf _; cases hf
    | some hdr =>
      dsimp only
      let valOff := assocValOffset keySz valAl
      let slotBytes := assocSlotBytes keySz keyAl valSz valAl
      by_cases hsb : assocSlotBytes keySz keyAl valSz valAl == 0
      · simp only [hsb, ↓reduceIte]
        iintro ⟨%hp1, _, Hsk1, Hsv1⟩ ⟨%hp2, _, Hsk2, Hsv2⟩
        have hlen : e₁.length = e₂.length := hp1.2.1.symm.trans hp2.2.1
        have hlenK : (e₁.map Prod.fst).length = (e₂.map Prod.fst).length := by simpa using hlen
        have hlenV : (e₁.map Prod.snd).length = (e₂.map Prod.snd).length := by simpa using hlen
        have hwk1 : w₁.2.1.length = (e₁.map Prod.fst).length := by simpa using hp1.2.2.1
        have hwk2 : w₂.2.1.length = (e₂.map Prod.fst).length := by simpa using hp2.2.2.1
        have hwv1 : w₁.2.2.length = (e₁.map Prod.snd).length := by simpa using hp1.2.2.2
        have hwv2 : w₂.2.2.length = (e₂.map Prod.snd).length := by simpa using hp2.2.2.2
        ihave %heqK := assocElemShrList_agree H_K keySz hAgreeK γt q₁ q₂
          (assocKeyPlace assocDummyPtr 0) 0 (e₁.map Prod.fst) (e₂.map Prod.fst) w₁.2.1 w₂.2.1
          hlenK hwk1 hwk2 $$ Hsk1 Hsk2
        ihave %heqV := assocElemShrList_agree H_V valSz hAgreeV γt q₁ q₂
          (assocValPlace assocDummyPtr 0 0) 0 (e₁.map Prod.snd) (e₂.map Prod.snd) w₁.2.2 w₂.2.2
          hlenV hwv1 hwv2 $$ Hsv1 Hsv2
        ipureintro; exact list_eq_of_map_fst_map_snd heqK heqV
      · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        cases hdr.alloc? with
        | none =>
          iintro ⟨_, %h1⟩ ⟨_, %h2⟩; ipureintro; rw [h1.2.1, h2.2.1]
        | some alloc =>
          rcases alloc with ⟨ptr, startIdx⟩
          iintro ⟨%hp1, %_, %_, _, _, _, Hsk1, Hsv1⟩ ⟨%hp2, %_, %_, _, _, _, Hsk2, Hsv2⟩
          have hlen : e₁.length = e₂.length := hp1.2.1.symm.trans hp2.2.1
          have hlenK : (e₁.map Prod.fst).length = (e₂.map Prod.fst).length := by simpa using hlen
          have hlenV : (e₁.map Prod.snd).length = (e₂.map Prod.snd).length := by simpa using hlen
          have hwk1 : w₁.2.1.length = (e₁.map Prod.fst).length := by simpa using hp1.2.2.1
          have hwk2 : w₂.2.1.length = (e₂.map Prod.fst).length := by simpa using hp2.2.2.1
          have hwv1 : w₁.2.2.length = (e₁.map Prod.snd).length := by simpa using hp1.2.2.2
          have hwv2 : w₂.2.2.length = (e₂.map Prod.snd).length := by simpa using hp2.2.2.2
          ihave %heqK := assocElemShrList_agree H_K keySz hAgreeK γt q₁ q₂
            (assocKeyPlace ptr slotBytes) startIdx (e₁.map Prod.fst) (e₂.map Prod.fst) w₁.2.1 w₂.2.1
            hlenK hwk1 hwk2 $$ Hsk1 Hsk2
          ihave %heqV := assocElemShrList_agree H_V valSz hAgreeV γt q₁ q₂
            (assocValPlace ptr slotBytes valOff) startIdx (e₁.map Prod.snd) (e₂.map Prod.snd) w₁.2.2 w₂.2.2
            hlenV hwv1 hwv2 $$ Hsv1 Hsv2
          ipureintro; exact list_eq_of_map_fst_map_snd heqK heqV

theorem hashMapHiTyRelWithSem_hiAgree (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (hlayK : H_K.semInterp.resolvedTy.ty.layout? T = some (.Sized keySz keyAl))
    (hsizedK : H_K.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeK : VecElemAgree H_K keySz)
    (hlayV : H_V.semInterp.resolvedTy.ty.layout? T = some (.Sized valSz valAl))
    (hsizedV : H_V.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeV : VecElemAgree H_V valSz) :
    HiAgree (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  assocMapHiTyRelWithSem_hiAgree extractHashMapHeader? H_K H_V keySz keyAl valSz valAl mapSem br
    hZstK hZstV hlayK hsizedK hAgreeK hlayV hsizedV hAgreeV

theorem placeInboundsFor_assocMapHiTyRelWithSem (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (mapSz : Size) (mapAl : Align)
    (hlay_map : mapSem.resolvedTy.ty.layout? T = some (.Sized mapSz mapAl))
    (p_m : MrPlace) :
    PlaceInboundsFor
        (assocMapHiTyRelWithSem extractHeader? H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) p_m =
      iprop(⌜SizedPlaceAddrBounds T p_m mapSz mapAl⌝ ∗ live_place_inbounds T p_m mapSz) :=
  PlaceInboundsFor_sized hlay_map

theorem placeInboundsFor_hashMapHiTyRelWithSem
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : HashMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (mapSz : Size) (mapAl : Align)
    (hlay_map : mapSem.resolvedTy.ty.layout? T = some (.Sized mapSz mapAl))
    (p_m : MrPlace) :
    PlaceInboundsFor
        (hashMapHiTyRelWithSem H_K H_V keySz keyAl valSz valAl mapSem br hZstK hZstV) p_m =
      iprop(⌜SizedPlaceAddrBounds T p_m mapSz mapAl⌝ ∗ live_place_inbounds T p_m mapSz) :=
  PlaceInboundsFor_sized hlay_map

/-! ### `TypeDecl` Recognizers, `AdtCarrierMap` Overlay, `evalHiCarrier`, & `SymEraseCompat` -/

/-- Recognize Charon `0.1.341` `std::collections::hash::map::HashMap<K, V, S, A>` `TypeDecl`s. -/
def isHashMapTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.diagnosticItem? == some "HashMap")
    (td.itemMeta.name == "std::collections::hash::map::HashMap")

/-- Recognize Charon `0.1.341` `std::collections::hash::map::IntoIter<K, V, A>` `TypeDecl`s. -/
def isHashMapIntoIterTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.name == "std::collections::hash::map::IntoIter"

/-- Recognize Charon `0.1.341` `std::collections::hash::map::Entry<'a, K, V, A>` `TypeDecl`s. -/
def isHashMapEntryTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.name == "std::collections::hash::map::Entry"

/-- Layer `HashMap<K, V, ..> ↦ List (K × V)`, `hash_map::IntoIter<K, V, ..> ↦ List (K × V)`,
    and `hash_map::Entry<'a, K, V, ..> ↦ HashMapEntryVal K V` onto any base `AdtCarrierMap`. -/
def adtMapWithHashMapAll (krate : Crate)
    (base : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  fun id argCarriers cs =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      let KCar := argCarriers.getD 0 Unit
      let VCar := argCarriers.getD 1 Unit
      if isHashMapTypeDecl krate td || isHashMapIntoIterTypeDecl krate td then
        some (List (KCar × VCar))
      else if isHashMapEntryTypeDecl krate td then
        some (HashMapEntryVal KCar VCar)
      else base id argCarriers cs
    | none => base id argCarriers cs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalHiCarrier_assocMap2_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap}
    {mapId : TypeDeclId} {rs : List RegionVar} {kTy vTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {fuel : Nat}
    (hadt_map : ∀ argCarriers,
      adtMap mapId argCarriers cs = some (List (argCarriers.getD 0 Unit × argCarriers.getD 1 Unit))) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt mapId rs (kTy :: vTy :: ts_rest) cs trs) adtMap fuel =
      List (evalHiCarrier krate fd tyCarriers constVals dicts kTy adtMap fuel ×
            evalHiCarrier krate fd tyCarriers constVals dicts vTy adtMap fuel) := by
  simp only [evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only
  rw [hadt_map]
  rw [List.attach_cons, List.attach_cons, List.map_cons, List.map_cons]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem carrier_assocMap2_adt {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    {mapId : TypeDeclId} {rs : List RegionVar} {kTy vTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    (hadt_map : ∀ argCarriers,
      ctx.adtMap mapId argCarriers cs =
        some (List (argCarriers.getD 0 Unit × argCarriers.getD 1 Unit))) :
    ctx.carrier (.adt mapId rs (kTy :: vTy :: ts_rest) cs trs) =
      List (ctx.carrier kTy × ctx.carrier vTy) :=
  evalHiCarrier_assocMap2_adt hadt_map

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem evalHiCarrier_hashMapEntry_adt {krate : Crate} {fd : FunDecl}
    {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
    {layouts : Fin fd.generics.numTypes → RustLayout}
    {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
    {adtMap : AdtCarrierMap}
    {entryId : TypeDeclId} {rs : List RegionVar} {kTy vTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef} {fuel : Nat}
    (hadt_entry : ∀ argCarriers,
      adtMap entryId argCarriers cs =
        some (HashMapEntryVal (argCarriers.getD 0 Unit) (argCarriers.getD 1 Unit))) :
    evalHiCarrier krate fd tyCarriers constVals dicts
        (.adt entryId rs (kTy :: vTy :: ts_rest) cs trs) adtMap fuel =
      HashMapEntryVal
        (evalHiCarrier krate fd tyCarriers constVals dicts kTy adtMap fuel)
        (evalHiCarrier krate fd tyCarriers constVals dicts vTy adtMap fuel) := by
  simp only [evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  dsimp only
  rw [hadt_entry]
  rw [List.attach_cons, List.attach_cons, List.map_cons, List.map_cons]
  rfl

/-- Element-wise `(K, V)` `HiCarrierBridge` compatibility for `List (K × V)` map/iterator ADTs. -/
def AssocMapBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    (mapTy kTy vTy : SymTy) (H_K H_V H_map : HiTyRel T GF Eff pc)
    (hres_K : env.resolve? kTy = some H_K)
    (hres_V : env.resolve? vTy = some H_V)
    (hres_map : env.resolve? mapTy = some H_map)
    (hcar_map : ctx.carrier mapTy = List (ctx.carrier kTy × ctx.carrier vTy))
    (hHi_map : H_map.HiTy = List (H_K.HiTy × H_V.HiTy)) : Prop :=
  ∀ (a_l1 : ctx.carrier mapTy) (a_hi : H_map.HiTy),
    bridge.rel mapTy H_map hres_map a_l1 a_hi ↔
      List.Forall₂
        (fun p_l1 p_hi =>
          bridge.rel kTy H_K hres_K p_l1.1 p_hi.1 ∧
          bridge.rel vTy H_V hres_V p_l1.2 p_hi.2)
        (cast hcar_map a_l1) (cast hHi_map a_hi)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_list_forall2_heq_left {α₁ α₂ β : Type} (hα : α₁ = α₂)
    (R₁ : α₁ → β → Prop) (R₂ : α₂ → β → Prop)
    (hR : ∀ (x₁ : α₁) (x₂ : α₂) (y : β), HEq x₁ x₂ → (R₁ x₁ y ↔ R₂ x₂ y))
    (xs₁ : List α₁) (xs₂ : List α₂) (ys : List β) (hxs : HEq xs₁ xs₂) :
    List.Forall₂ R₁ xs₁ ys ↔ List.Forall₂ R₂ xs₂ ys := by
  subst hα; cases hxs
  exact ⟨fun h => h.imp (fun {a b} hab => (hR a a b HEq.rfl).mp hab),
    fun h => h.imp (fun {a b} hab => (hR a a b HEq.rfl).mpr hab)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem hm_prod_heq_casts {A₁ A₂ B₁ B₂ : Type} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (a₁ : A₁) (b₁ : B₁) (a₂ : A₂) (b₂ : B₂) (hp : HEq (a₁, b₁) (a₂, b₂)) :
    a₁ = cast hA.symm a₂ ∧ b₁ = cast hB.symm b₂ := by
  subst hA; subst hB; cases hp; exact ⟨rfl, rfl⟩

/-- Construct `SymEraseCompat env ctx bridge mapTy H_map` for Charon `0.1.341`
    `HashMap<kTy, vTy, sTy, aTy>` (`Cl = 9`), `hash_map::IntoIter<kTy, vTy, aTy>` (`Cl = 7`),
    and `BTreeMap<kTy, vTy, aTy>` (`Cl = 7`) across non-empty trait clauses. -/
theorem symEraseCompat_assocMap2_adt {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx)
    {mapId : TypeDeclId} {rs : List RegionVar} {kTy vTy : SymTy} {ts_rest : List SymTy}
    {cs : List Int} {trs : List SymTraitRef}
    {H_K H_V H_map : HiTyRel T GF Eff pc}
    (hres_K : env.resolve? kTy = some H_K)
    (hres_V : env.resolve? vTy = some H_V)
    (hres_map : env.resolve? (.adt mapId rs (kTy :: vTy :: ts_rest) cs trs) = some H_map)
    (hHi : H_map.HiTy = List (H_K.HiTy × H_V.HiTy))
    (hadt_map : ∀ argCarriers,
      ctx.adtMap mapId argCarriers cs =
        some (List (argCarriers.getD 0 Unit × argCarriers.getD 1 Unit)))
    (hbr_self : AssocMapBridgeRel env ctx bridge
      (.adt mapId rs (kTy :: vTy :: ts_rest) cs trs) kTy vTy H_K H_V H_map
      hres_K hres_V hres_map (carrier_assocMap2_adt ctx hadt_map) hHi)
    (her_K : SymEraseCompat env ctx bridge kTy H_K)
    (her_V : SymEraseCompat env ctx bridge vTy H_V)
    (hres_other : ∀ (rs' : List RegionVar) (k' v' : SymTy) (ts_r' : List SymTy)
        (trs' : List SymTraitRef)
      (_hnbK : k'.hasBorrows = false) (_hnbV : v'.hasBorrows = false)
      (_herK : k'.eraseSlotTy = kTy.eraseSlotTy) (_herV : v'.eraseSlotTy = vTy.eraseSlotTy)
      (hres_k' : env.resolve? k' = some H_K) (hres_v' : env.resolve? v' = some H_V),
      ∃ hres_m' : env.resolve? (.adt mapId rs' (k' :: v' :: ts_r') cs trs') = some H_map,
        AssocMapBridgeRel env ctx bridge
          (.adt mapId rs' (k' :: v' :: ts_r') cs trs') k' v' H_K H_V H_map
          hres_k' hres_v' hres_m' (carrier_assocMap2_adt ctx hadt_map) hHi) :
    SymEraseCompat env ctx bridge (.adt mapId rs (kTy :: vTy :: ts_rest) cs trs) H_map := by
  intro τ' hnb' her'
  cases τ' with
  | scalar _ | tuple _ | array _ _ | slice _ | box _ | rawPtr _ _
  | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ | pattern _ _ =>
    simp [SymTy.eraseSlotTy] at her'
  | ref _ _ _ =>
    simp [SymTy.hasBorrows] at hnb'
  | adt id' rs' ts' cs' trs' =>
    have hhead : id' = mapId ∧ cs' = cs ∧
        ts'.attach.map (fun ⟨x, _⟩ => x.eraseSlotTy) =
          (kTy :: vTy :: ts_rest).attach.map (fun ⟨x, _⟩ => x.eraseSlotTy) := by
      simp only [SymTy.eraseSlotTy, SymTy.adt.injEq] at her'
      exact ⟨her'.1, her'.2.2.2.1, her'.2.2.1⟩
    rcases hhead with ⟨rfl, rfl, hts_map⟩
    rcases ts' with _ | ⟨k', _ | ⟨v', ts_r'⟩⟩
    · simp [List.attach_cons] at hts_map
    · simp [List.attach_cons] at hts_map
    · simp only [List.attach_cons, List.map_cons, List.cons.injEq] at hts_map
      have hnb_kv : k'.hasBorrows = false ∧ v'.hasBorrows = false := by
        simp only [SymTy.hasBorrows, List.attach_cons, List.map_cons, List.any_cons,
          Bool.or_eq_false_iff] at hnb'
        exact ⟨hnb'.1.2.1, hnb'.1.2.2.1⟩
      obtain ⟨hres_k', hrel_k'⟩ := her_K k' hnb_kv.1 hts_map.1
      obtain ⟨hres_v', hrel_v'⟩ := her_V v' hnb_kv.2 hts_map.2.1
      obtain ⟨hres_m', hbr_m'⟩ :=
        hres_other rs' k' v' ts_r' trs' hnb_kv.1 hnb_kv.2 hts_map.1 hts_map.2.1 hres_k' hres_v'
      refine ⟨hres_m', ?_⟩
      intro a b ⟨hres_prev, hrel_ab⟩
      have hrv_eq : hres_prev = hres_map := Subsingleton.elim _ _
      subst hrv_eq
      have hf2 := (hbr_self a b).mp hrel_ab
      apply (hbr_m' _ b).mpr
      have hcarK_eq : ctx.carrier kTy = ctx.carrier k' :=
        ctx.carrier_eq_of_eraseSlotTy_eq hts_map.1.symm
      have hcarV_eq : ctx.carrier vTy = ctx.carrier v' :=
        ctx.carrier_eq_of_eraseSlotTy_eq hts_map.2.1.symm
      have hcarP_eq : (ctx.carrier kTy × ctx.carrier vTy) = (ctx.carrier k' × ctx.carrier v') := by
        rw [hcarK_eq, hcarV_eq]
      let hcar1 := carrier_assocMap2_adt ctx (kTy := kTy) (vTy := vTy) (ts_rest := ts_rest)
        (rs := rs) (trs := trs) hadt_map
      let hcar2 := carrier_assocMap2_adt ctx (kTy := k') (vTy := v') (ts_rest := ts_r')
        (rs := rs') (trs := trs') hadt_map
      have hheq : HEq (cast hcar1 a)
          (cast hcar2 (cast (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a)) :=
        (cast_heq hcar1 a).trans ((cast_heq (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a).symm.trans
          (cast_heq hcar2 _).symm)
      have hf2' : List.Forall₂
          (fun (p' : ctx.carrier k' × ctx.carrier v') (y : H_K.HiTy × H_V.HiTy) =>
            bridge.rel kTy H_K hres_K (cast hcarK_eq.symm p'.1) y.1 ∧
            bridge.rel vTy H_V hres_V (cast hcarV_eq.symm p'.2) y.2)
          (cast hcar2 (cast (ctx.carrier_eq_of_eraseSlotTy_eq her'.symm) a))
          (cast hHi b) := by
        refine (hm_list_forall2_heq_left hcarP_eq
          (fun (p : ctx.carrier kTy × ctx.carrier vTy) (y : H_K.HiTy × H_V.HiTy) =>
            bridge.rel kTy H_K hres_K p.1 y.1 ∧ bridge.rel vTy H_V hres_V p.2 y.2)
          (fun (p' : ctx.carrier k' × ctx.carrier v') (y : H_K.HiTy × H_V.HiTy) =>
            bridge.rel kTy H_K hres_K (cast hcarK_eq.symm p'.1) y.1 ∧
            bridge.rel vTy H_V hres_V (cast hcarV_eq.symm p'.2) y.2)
          (fun p₁ p₂ _ hp => ?_) _ _ _ hheq).mp hf2
        rcases p₁ with ⟨k₁, v₁⟩; rcases p₂ with ⟨k₂, v₂⟩
        dsimp only
        obtain ⟨hk12, hv12⟩ := hm_prod_heq_casts hcarK_eq hcarV_eq k₁ v₁ k₂ v₂ hp
        rw [hk12, hv12]
      exact hf2'.imp fun {p' y} hpy => by
        have hrk := hrel_k' (cast hcarK_eq.symm p'.1) y.1 ⟨hres_K, hpy.1⟩
        have hrv := hrel_v' (cast hcarV_eq.symm p'.2) y.2 ⟨hres_V, hpy.2⟩
        exact ⟨by simpa [cast_cast, cast_eq] using hrk,
               by simpa [cast_cast, cast_eq] using hrv⟩

end HashMapClassesCarriersAndEraseCompat

/-! ## Section 5: Composable `OpaqueBorrowAdtSpec.orElse`, Value Borrow Accessors, & `Entry` Spec -/

section HashMapAccessorsAndEntryOpaqueSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Left-biased composition of two `OpaqueBorrowAdtSpec`s so multiple borrow-handle ADTs
    (e.g. `hash_map::Entry`, `btree_map::Entry`, `btree_map::Iter`, `SpinMutexGuard`) can coexist
    inside a single crate's `fnEnv.opaqueSpec` with zero conflict. -/
noncomputable def OpaqueBorrowAdtSpec.orElse
    (s₁ s₂ : OpaqueBorrowAdtSpec T GF Eff pc) : OpaqueBorrowAdtSpec T GF Eff pc where
  ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur :=
    match s₁.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur with
    | some res => some res
    | none     => s₂.ownAdt? ctx γt id rs ts cs trs a_l1 mv ty_mr cur
  ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs :=
    match s₁.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs with
    | some res => some res
    | none     => s₂.ownProjSlot? ctx γt ρ id rs ts cs trs τ_slot a_slot bs
  popAdt? ctx id rs ts cs trs a_l1 cur :=
    match s₁.popAdt? ctx id rs ts cs trs a_l1 cur with
    | some res => some res
    | none     => s₂.popAdt? ctx id rs ts cs trs a_l1 cur
  ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 b cur :=
    match s₁.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 b cur with
    | some res => some res
    | none     => s₂.ownShrAdt? ctx γt ρ id rs ts cs trs a_l1 b cur

private theorem assocNonZstShrList_index_acc (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (xs : List H_T.HiTy) (ws : List (LLBCVal × H_T.ShrWit))
      (hw : ws.length = xs.length) {i : Nat} (hi : i < xs.length),
      ([∗list] j ↦ pair ∈ xs.zip ws,
        assocElemShr H_T elemSz γt q (placeAt (k + j)) pair.1 pair.2) ⊢@{IProp GF}
        H_T.shrHiPlace γt q (placeAt (k + i)) (xs[i]'hi)
          (ws[i]'(by omega)).2 (ws[i]'(by omega)).1 ∗
        (H_T.shrHiPlace γt q (placeAt (k + i)) (xs[i]'hi)
            (ws[i]'(by omega)).2 (ws[i]'(by omega)).1 -∗
          ([∗list] j ↦ pair ∈ xs.zip ws,
            assocElemShr H_T elemSz γt q (placeAt (k + j)) pair.1 pair.2))
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _ :: _, [], hw, _, _ => by simp at hw
  | k, x :: xs, w0 :: ws, hw, 0, _ => by
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
    unfold assocElemShr; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · { iexact Hh }
    iintro Hh'; iframe Hh' Ht
  | k, x :: xs, w0 :: ws, hw, i + 1, hi => by
    simp only [List.length_cons, Nat.succ.injEq] at hw
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q p pair.1 pair.2) k (xs.zip ws)]
    simp only [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega]
    iintro ⟨Hh, Ht⟩
    icases assocNonZstShrList_index_acc H_T elemSz hnz γt q placeAt (k + 1) xs ws hw hi' $$ Ht with
      ⟨Hacc, Hclose⟩
    isplitl [Hacc]; · { iexact Hacc }
    iintro Hacc'; isplitl [Hh]; · { iexact Hh }; iapply Hclose; iexact Hacc'

private theorem assocNonZstOwnList_index_acc (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
    (hnz : elemSz.bytesNat ≠ 0) (γt : LLBCThreadId) (placeAt : Nat → MrPlace) :
    ∀ (k : Nat) (xs : List H_T.HiTy) {i : Nat} (hi : i < xs.length),
      ([∗list] j ↦ x_j ∈ xs, assocElemOwn H_T elemSz γt (placeAt (k + j)) x_j) ⊢@{IProp GF}
        ∃ vv : LLBCVal,
          H_T.ownHiPlace γt (placeAt (k + i)) (xs[i]'hi) vv ∗
          (∀ (x_new : H_T.HiTy) (vv' : LLBCVal),
            H_T.ownHiPlace γt (placeAt (k + i)) x_new vv' -∗
            ([∗list] j ↦ x_j ∈ xs.set i x_new,
              assocElemOwn H_T elemSz γt (placeAt (k + j)) x_j))
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | k, x :: xs, 0, _ => by
    rw [BigSepL.bigSepL_cons.to_eq]
    unfold assocElemOwn; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_zero]
    iintro ⟨⟨%vv, Hh⟩, Ht⟩; iexists vv; isplitl [Hh]; · { iexact Hh }
    iintro %x_new %vv' Hh'
    simp only [List.set_cons_zero, BigSepL.bigSepL_cons.to_eq]
    isplitl [Hh']; · { iexists vv'; iexact Hh' }; iexact Ht
  | k, x :: xs, i + 1, hi => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p x_j => assocElemOwn H_T elemSz γt p x_j) k xs]
    simp only [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega]
    iintro ⟨Hh, Ht⟩
    icases assocNonZstOwnList_index_acc H_T elemSz hnz γt placeAt (k + 1) xs hi' $$ Ht with
      ⟨%vv, Hacc, Hclose⟩
    iexists vv; isplitl [Hacc]; · { iexact Hacc }
    iintro %x_new %vv' Hacc'
    simp only [List.set_cons_succ, BigSepL.bigSepL_cons.to_eq,
      assocBigSepL_shift_succ placeAt (fun p x_j => assocElemOwn H_T elemSz γt p x_j) k (xs.set i x_new)]
    isplitl [Hh]; · { iexact Hh }; iapply Hclose $$ %x_new %vv'; iexact Hacc'

/-- Resourceful shared-borrow value accessor on single-allocation `assocBackingShrRel` (`[P1-HM-1]`):
    for `valSz.bytesNat ≠ 0` and `i < entries.length` (`HashMap::get`, `BTreeMap::iter` / `Iter::next`),
    extracts `H_V.shrHiPlace γt q (assocValPlace ptr slotBytes valOff (startIdx + i)) (entries[i]).2`
    together with a magic wand restoring `assocBackingShrRel`! -/
theorem assocBackingShrRel_get_some_acc (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzV : valSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp)
    (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal)
    {i : Nat} (hi : i < entries.length) :
    assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (startIdx : Nat) (id : AllocId) (allocSz : Size)
        (w_vi : H_V.ShrWit) (u_vi : LLBCVal),
        ⌜extractHeader? u = some { alloc? := some (ptr, startIdx), len := entries.length } ∧
          AssocAllocPure T (assocSlotBytes keySz keyAl valSz valAl) (assocBlockAlign keyAl valAl)
            ptr startIdx entries.length w.1 id allocSz⌝ ∗
        H_V.shrHiPlace γt q
          (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
          (entries[i]'hi).2 w_vi u_vi ∗
        (H_V.shrHiPlace γt q
            (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
            (entries[i]'hi).2 w_vi u_vi -∗
          assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u) := by
  have hsb_ne : assocSlotBytes keySz keyAl valSz valAl ≠ 0 := by
    intro h0; exact hnzV ((assocSlotBytes_eq_zero_iff keySz keyAl valSz valAl).mp h0).2
  unfold assocBackingShrRel
  cases hex : extractHeader? u with
  | none => exact hm_false_entails
  | some hdr =>
    dsimp only; simp only [beq_false_of_ne hsb_ne, Bool.false_eq_true, ↓reduceIte]
    cases halloc : hdr.alloc? with
    | none =>
      iintro ⟨_, %hem⟩; exfalso; rw [hem.2.1] at hi; exact Nat.not_lt_zero _ hi
    | some alloc =>
      rcases alloc with ⟨ptr, startIdx⟩
      iintro ⟨%hp, %id, %allocSz, %hal, #Hi, Hun, Hsk, Hsv⟩
      have hhdr_eq : hdr = { alloc? := some (ptr, startIdx), len := entries.length } := by
        cases hdr; simp only [AssocBackingHeader.mk.injEq]; exact ⟨halloc, hp.2.1⟩
      have hi_snd : i < (entries.map Prod.snd).length := by simpa using hi
      have hwv : w.2.2.length = (entries.map Prod.snd).length := by simpa using hp.2.2.2
      have hacc := assocNonZstShrList_index_acc H_V valSz hnzV γt q
        (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl))
        startIdx (entries.map Prod.snd) w.2.2 hwv hi_snd
      simp only [List.getElem_map] at hacc
      icases hacc $$ Hsv with ⟨Hvi, Hclose⟩
      iexists ptr, startIdx, id, allocSz, (w.2.2[i]'(by omega)).2, (w.2.2[i]'(by omega)).1
      isplitr; · { ipureintro; exact ⟨hhdr_eq ▸ rfl, hal⟩ }
      isplitl [Hvi]; · { iexact Hvi }
      iintro Hvi'
      isplitr; · { ipureintro; exact hp }
      iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
      isplitl [Hun]; · { iexact Hun }; isplitl [Hsk]; · { iexact Hsk }
      iapply Hclose; iexact Hvi'

abbrev hashMapShrRel_get_some_acc
    (H_K H_V : HiTyRel T GF Eff pc) (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzV : valSz.bytesNat ≠ 0) (γt : LLBCThreadId) (q : Qp)
    (entries : List (H_K.HiTy × H_V.HiTy)) (w : AssocMapShrWit H_K H_V) (u : LLBCVal)
    {i : Nat} (hi : i < entries.length) :=
  assocBackingShrRel_get_some_acc extractHashMapHeader? H_K H_V keySz keyAl valSz valAl hnzV γt q entries w u hi

/-- Resourceful mutable-borrow value accessor on single-allocation `assocBackingOwnRel` (`[P1-HM-1]`):
    for `valSz.bytesNat ≠ 0` and `entries = before ++ (k₀, v₀) :: after` (`Entry::or_default`),
    extracts `H_V.ownHiPlace γt (assocValPlace ptr slotBytes valOff (startIdx + before.length)) v₀ vv`
    together with a magic wand updating `v₀` to any `v_new` in `assocBackingOwnRel`! -/
theorem assocBackingOwnRel_split_val_acc (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzV : valSz.bytesNat ≠ 0) (γt : LLBCThreadId)
    (before after : List (H_K.HiTy × H_V.HiTy))
    (k₀ : H_K.HiTy) (v₀ : H_V.HiTy) (v_map : LLBCVal) :
    assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt
        (before ++ (k₀, v₀) :: after) v_map ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (startIdx cap : Nat) (id : AllocId) (allocSz : Size) (vv : LLBCVal),
        ⌜extractHeader? v_map =
            some { alloc? := some (ptr, startIdx), len := before.length + 1 + after.length } ∧
          AssocAllocPure T (assocSlotBytes keySz keyAl valSz valAl) (assocBlockAlign keyAl valAl)
            ptr startIdx (before.length + 1 + after.length) cap id allocSz⌝ ∗
        H_V.ownHiPlace γt
          (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl)
            (startIdx + before.length)) v₀ vv ∗
        (∀ (v_new : H_V.HiTy) (vv' : LLBCVal),
          H_V.ownHiPlace γt
            (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl)
              (startIdx + before.length)) v_new vv' -∗
          assocBackingOwnRel extractHeader? H_K H_V keySz keyAl valSz valAl γt
            (before ++ (k₀, v_new) :: after) v_map) := by
  have hsb_ne : assocSlotBytes keySz keyAl valSz valAl ≠ 0 := by
    intro h0; exact hnzV ((assocSlotBytes_eq_zero_iff keySz keyAl valSz valAl).mp h0).2
  let entries := before ++ (k₀, v₀) :: after
  have hlen_e : entries.length = before.length + 1 + after.length := by simp [entries]; omega
  unfold assocBackingOwnRel
  cases hex : extractHeader? v_map with
  | none => exact hm_false_entails
  | some hdr =>
    dsimp only; simp only [beq_false_of_ne hsb_ne, Bool.false_eq_true, ↓reduceIte]
    cases halloc : hdr.alloc? with
    | none =>
      iintro ⟨_, %hem⟩
      exfalso; have := congrArg List.length hem; simp [List.length_append] at this
    | some alloc =>
      rcases alloc with ⟨ptr, startIdx⟩
      iintro ⟨%hp, %cap, %id, %allocSz, %hal, #Hi, Hun, Hok, Hov⟩
      have hhdr_eq : hdr = { alloc? := some (ptr, startIdx), len := before.length + 1 + after.length } := by
        cases hdr; simp only [AssocBackingHeader.mk.injEq]; exact ⟨halloc, hp.2.trans hlen_e⟩
      have hi_snd : before.length < (entries.map Prod.snd).length := by simp [entries]
      have hget : (entries.map Prod.snd)[before.length]'hi_snd = v₀ := by
        simp [entries, List.getElem_append_right]
      have hacc := assocNonZstOwnList_index_acc H_V valSz hnzV γt
        (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl))
        startIdx (entries.map Prod.snd) hi_snd
      rw [hget] at hacc
      icases hacc $$ Hov with ⟨%vv, Hown_v, Hclose⟩
      iexists ptr, startIdx, cap, id, allocSz, vv
      isplitr; · { ipureintro; exact ⟨hhdr_eq ▸ rfl, hlen_e ▸ hal⟩ }
      isplitl [Hown_v]; · { iexact Hown_v }
      iintro %v_new %vv' Hown_v'
      have hlen_new : (before ++ (k₀, v_new) :: after).length = entries.length := by simp [entries]
      have hfst_eq : (before ++ (k₀, v_new) :: after).map Prod.fst = entries.map Prod.fst := by
        simp [entries]
      have hsnd_set : (entries.map Prod.snd).set before.length v_new =
          (before ++ (k₀, v_new) :: after).map Prod.snd := by
        simp [entries, List.map_append, List.set_append_right]
      rw [hlen_new, hfst_eq, ← hsnd_set]
      isplitr; · { ipureintro; exact hp }
      iexists cap, id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
      isplitl [Hun]; · { iexact Hun }; isplitl [Hok]; · { iexact Hok }
      iapply Hclose $$ %v_new %vv'; iexact Hown_v'

abbrev hashMapOwnRel_split_val_acc
    (H_K H_V : HiTyRel T GF Eff pc) (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzV : valSz.bytesNat ≠ 0) (γt : LLBCThreadId)
    (before after : List (H_K.HiTy × H_V.HiTy)) (k₀ : H_K.HiTy) (v₀ : H_V.HiTy) (v_map : LLBCVal) :=
  assocBackingOwnRel_split_val_acc extractHashMapHeader? H_K H_V keySz keyAl valSz valAl hnzV γt before after k₀ v₀ v_map

/-! ### `OpaqueBorrowAdtSpec` for `hash_map::Entry<'a, K, V, A>` (`mutRegions = [0]`) -/

/-- Pop a single projected-ADT bind group from `cur.projMutBinds ρ` when `ρ ≠ .erased`. -/
noncomputable def popOneProjMutBindGroup (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (List (MutPlaceBind T GF Eff pc) × CallBindCursor T GF Eff pc) :=
  if ρ == .erased then
    some ([], cur)
  else
    match cur.projMutBinds ρ with
    | [] => none
    | bs :: rest =>
      some (bs, { cur with projMutBinds := fun r => if r == ρ then rest else cur.projMutBinds r })

/-- Live physical handle invariant for an active `Entry<'a, K, V, A>` value `(mv_e, ty_e)` tied to
    projected map borrow binding `bs = [b_map]` and Layer-1 `HashMapEntryVal`:
    tracks the split `(orig_hi, before_hi, after_hi)` of the borrowed map together with full
    ownership of `b_map.place` (`b_map.H_in.ownHiPlace`) ready either to be dropped untouched or
    consumed by `Entry::or_default` to yield `&'a mut V`! -/
noncomputable def assocEntryHandleRel
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (entryId : TypeDeclId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (decodeEntry? : ∀ (rs' : List RegionVar) (ts' : List SymTy) (cs' : List Int)
      (trs' : List SymTraitRef),
      ctx.carrier (.adt entryId rs' ts' cs' trs') →
      Option (Σ (K V : Type), HashMapEntryVal K V ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → K → V → Prop) ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → H_map.HiTy → HashMapEntryVal K V → Prop)))
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (a_l1 : ctx.carrier (.adt entryId rs ts cs trs))
    (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty)
    (bs : List (MutPlaceBind T GF Eff pc)) : IProp GF :=
  match bs, decodeEntry? rs ts cs trs a_l1 with
  | [b_map], some ⟨_K, _V, e_val, _, stepRel⟩ =>
    iprop(∃ (v_map : LLBCVal) (orig_hi cur_hi : b_map.H_in.HiTy),
      ⌜b_map.place.aligned = true ∧
        entryValValid mv_e ty_e b_map.place ∧
        stepRel b_map.H_in orig_hi cur_hi e_val⌝ ∗
      val_valid T pc.env mv_e ty_e ∗
      (b_map.loan ↦addr b_map.place) ∗
      b_map.H_in.ownHiPlace γt b_map.place cur_hi v_map ∗
      PlaceInboundsFor b_map.H_in b_map.place)
  | _, _ => iprop(⌜False⌝)

/-- Projected give-back slot ownership (`ownProjSlot?`) at `[b_map]` when `Entry<'a, K, V, A>`
    finishes its lifetime `'a` with final Layer-1 state `a_slot`:
    asserts that `b_map.place` already holds the reassembled map state `final_hi` matching `a_slot`! -/
noncomputable def assocEntryProjSlotRel
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (_entryId : TypeDeclId)
    (τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    (decodeSlot? : ∀ (τ_s : SymTy), ctx.carrier τ_s →
      Option (Σ (K V : Type), HashMapEntryVal K V ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → HashMapEntryVal K V → Prop)))
    (bs : List (MutPlaceBind T GF Eff pc)) : IProp GF :=
  match bs, decodeSlot? τ_slot a_slot with
  | [b_map], some ⟨_K, _V, e_final, slotRel⟩ =>
    iprop(∃ (v_map' : LLBCVal) (final_hi : b_map.H_in.HiTy),
      ⌜b_map.place.aligned = true ∧ slotRel b_map.H_in final_hi e_final⌝ ∗
      (b_map.loan ↦addr b_map.place) ∗
      b_map.H_in.ownHiPlace γt b_map.place final_hi v_map' ∗
      PlaceInboundsFor b_map.H_in b_map.place)
  | _, _ => iprop(⌜False⌝)

/-- Crate-parametric `OpaqueBorrowAdtSpec` for an `R = 1`, `mutRegions = [0]` map `Entry<'a, K, V, A>`
    handle (`std::collections::hash::map::Entry` or `alloc::collections::btree::map::entry::Entry`).
    Composable with other `OpaqueBorrowAdtSpec`s via `OpaqueBorrowAdtSpec.orElse`! -/
noncomputable def mkAssocEntryOpaqueBorrowAdtSpec
    (entryId : TypeDeclId)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop := fun _ _ _ => True)
    (decodeEntry? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      ctx.carrier (.adt entryId rs ts cs trs) →
      Option (Σ (K V : Type), HashMapEntryVal K V ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → K → V → Prop) ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → H_map.HiTy → HashMapEntryVal K V → Prop)))
    (decodeSlot? : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (τ_slot : SymTy), ctx.carrier τ_slot →
      Option (Σ (K V : Type), HashMapEntryVal K V ×
        (∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → HashMapEntryVal K V → Prop))) :
    OpaqueBorrowAdtSpec T GF Eff pc where
  ownAdt? {_ _} ctx γt id rs ts cs trs a_l1 mv_e ty_e cur :=
    if hid : id = entryId then
      let a_e : ctx.carrier (.adt entryId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hid) a_l1
      match rs with
      | [ρ] =>
        match popOneProjMutBindGroup cur ρ with
        | some (bs, cur₁) =>
          some (assocEntryHandleRel ctx γt entryId rs ts cs trs
            (decodeEntry? ctx) entryValValid a_e mv_e ty_e bs, cur₁)
        | none => some (iprop(⌜False⌝), cur)
      | _ => some (iprop(⌜False⌝), cur)
    else none
  ownProjSlot? {_ _} ctx γt _ρ id _rs _ts _cs _trs τ_slot a_slot bs :=
    if id == entryId then
      some (assocEntryProjSlotRel ctx γt entryId τ_slot a_slot (decodeSlot? ctx) bs)
    else none
  popAdt? {_ _} _ctx id rs _ts _cs _trs _a_l1 cur :=
    if id == entryId then
      match rs with
      | [ρ] => (popOneProjMutBindGroup cur ρ).map Prod.snd
      | _   => none
    else none

theorem mkAssocEntryOpaqueBorrowAdtSpec_popAdt_self
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (entryId : TypeDeclId)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (ρ : RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt entryId [ρ] ts cs trs))
    (cur : CallBindCursor T GF Eff pc) :
    (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?).popAdt?
        ctx entryId [ρ] ts cs trs a_l1 cur =
      (popOneProjMutBindGroup cur ρ).map Prod.snd := by
  simp [mkAssocEntryOpaqueBorrowAdtSpec]

theorem mkAssocEntryOpaqueBorrowAdtSpec_ownProjSlot_self
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (entryId : TypeDeclId)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (γt : LLBCThreadId) (ρ : RegionVar) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (τ_slot : SymTy) (a_slot : ctx.carrier τ_slot)
    (bs : List (MutPlaceBind T GF Eff pc)) :
    (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?).ownProjSlot?
        ctx γt ρ entryId rs ts cs trs τ_slot a_slot bs =
      some (assocEntryProjSlotRel ctx γt entryId τ_slot a_slot (decodeSlot? ctx) bs) := by
  simp [mkAssocEntryOpaqueBorrowAdtSpec]

end HashMapAccessorsAndEntryOpaqueSpec

/-! ## Section 6: Silent Kernel Sanity Canaries -/

section HashMapHiRelCanaries

private example :
    let eqN : Nat → Nat → Bool := (· == ·)
    let r1 := assocInsertBy eqN 10 100 ([] : List (Nat × Nat))
    let r2 := assocInsertBy eqN 20 200 r1.2
    let r3 := assocInsertBy eqN 10 150 r2.2
    r2.1 = none ∧ r3.1 = some 100 ∧
    assocLookupBy eqN 10 r3.2 = some 150 ∧
    assocLookupBy eqN 20 r3.2 = some 200 ∧
    assocLookupBy eqN 30 r3.2 = none ∧
    NoDupKeysBy eqN r3.2 := by
  have hlaw : LawfulEqBy (fun a b : Nat => a == b) := lawfulEqBy_of_lawfulBEq Nat
  have h0 : NoDupKeysBy (fun a b : Nat => a == b) ([] : List (Nat × Nat)) := noDupKeysBy_nil _
  have h1 := noDupKeysBy_assocInsertBy hlaw 10 100 h0
  have h2 := noDupKeysBy_assocInsertBy hlaw 20 200 h1
  have h3 := noDupKeysBy_assocInsertBy hlaw 10 150 h2
  exact ⟨rfl, rfl, rfl, rfl, rfl, h3⟩

end HashMapHiRelCanaries

end Aeneas.Stdlib
