/-
  Wave-6A Shared AoC Standard Library Specifications: Layer-2 `BTreeMap<K, V, A>`,
  `btree_map::entry::Entry<'a, K, V, A>`, `btree_map::Iter<'a, K, V>`, & Shared `Entry` Call Engines
  (`Aeneas.Stdlib.BTreeMapHiRel`, `M85d`, Part 3).

  Models `alloc::collections::btree::map::BTreeMap<K, V, Global>` (`Aoc2018Day03` `TD[10]`, `24B`,
  `Cl = 7`), `alloc::collections::btree::map::entry::Entry<'a, K, V, Global>` (`TD[11]`, `R = 1`,
  `mutRegions = [0]`, `Cl = 7`), and `alloc::collections::btree::map::Iter<'a, K, V>` (`TD[12]`,
  `R = 1`, `mutRegions = []`, `Cl = 4`), while exporting shared `Entry` call-packaging engines
  consumed by both `HashMapOpsWP` (`#33, #34`) and `BTreeMapOpsWP` (`#40, #41`):
  - **Section 1**: Strict key-sorted invariant `IsKeySortedBy`, `btreeLookupBy`, `btreeInsertBy`,
      `btreeSplitBy` / `btreeSplitItree` (preserving stored `k'` on `.eq`, `[P2-AOC-1]`),
      `btreeRemoveBy` / `btreeRemoveItree` (matching `AocStd.btreeRemoveM` 1-to-1),
      `btreeEntryItree`, `btreeEntryOrDefaultItree`, `btreeEntryOrInsertItree`, and sortedness /
      lookup laws under `LawfulTotalOrd`.
  - **Section 2 & 3**: Real Charon `0.1.341` `24B` `extractBTreeMapHeader?` (`Option<NodeRef>` +
      `length`, `[P1-HM-1]`), canonical `24B` `btreeMapCanonTy` / `btreeMapSemTyInterp_x86_64`, and
      0-step `btreeMapHiTyRelWithSem` / `btreeMapHiTyRel` wrapping `assocBackingOwnRel` +
      `IsKeySortedBy cmpK`.
  - **Section 4**: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, `PlaceInboundsFor`,
      `isBTreeMapTypeDecl` / `isBTreeMapEntryTypeDecl` / `isBTreeMapIterTypeDecl`,
      `adtMapWithBTreeMapAll`, `evalHiCarrier`, and `SymEraseCompat`.
  - **Section 5**: Shared key-value slice accessor `assocBackingShrRel_kv_acc` and
      `mkBTreeIterOpaqueBorrowAdtSpec` for `btree_map::Iter<'a, K, V>` (carrying `val_valid`,
      preserving `compoundShrBinds`, and supporting `ownProjSlot?` at `bs = []`).
  - **Section 6**: Shared crate-parametric `Entry` call engines (`assocMapEntry_*`,
      `assocEntryOrDefault_*`, and 2-arg `assocEntryOrInsert_*`, Mode-1 + Mode-2).
  - **Section 7**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.Stdlib.HashMapHiRel
import Proofs.Aeneas.Elab.GenTypesCodec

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
open _root_.Aeneas.Elab

/-! ## Section 1: Strict Key-Sorted `BTreeMap` Algebra & `ITree` Dictionary Operations -/

section BTreeMapSortedAlgebra

/-- Strict ascending key-sortedness under `cmpK : K → K → Ordering`:
    `List.Pairwise (fun a b => cmpK a.1 b.1 = .lt) entries`. -/
def IsKeySortedBy {K V : Type} (cmpK : K → K → Ordering) (entries : List (K × V)) : Prop :=
  List.Pairwise (fun a b => cmpK a.1 b.1 = .lt) entries

@[simp] theorem isKeySortedBy_nil {K V : Type} (cmpK : K → K → Ordering) :
    IsKeySortedBy cmpK ([] : List (K × V)) :=
  List.Pairwise.nil

theorem isKeySortedBy_cons_iff {K V : Type} {cmpK : K → K → Ordering}
    {p : K × V} {rest : List (K × V)} :
    IsKeySortedBy cmpK (p :: rest) ↔
      (∀ q ∈ rest, cmpK p.1 q.1 = .lt) ∧ IsKeySortedBy cmpK rest :=
  List.pairwise_cons

/-- Boolean key equality derived from `cmpK`: `cmpK a b == .eq`. -/
def eqOfCmp {K : Type} (cmpK : K → K → Ordering) (a b : K) : Bool :=
  cmpK a b == .eq

theorem lawfulEqBy_eqOfCmp {K : Type} {cmpK : K → K → Ordering} (hord : LawfulTotalOrd cmpK) :
    LawfulEqBy (eqOfCmp cmpK) where
  eq_iff a b := by
    unfold eqOfCmp
    rw [beq_iff_eq]
    exact hord.eq_iff a b

theorem LawfulTotalOrd.gt_iff_lt {K : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (a b : K) :
    cmpK a b = .gt ↔ cmpK b a = .lt := by
  rw [hord.flip_eq a b]
  cases cmpK a b <;> decide

theorem isKeySortedBy_implies_noDupKeysBy {K V : Type} {cmpK : K → K → Ordering} :
    ∀ {entries : List (K × V)},
      IsKeySortedBy cmpK entries → NoDupKeysBy (eqOfCmp cmpK) entries
  | [], _ => List.Pairwise.nil
  | _ :: _, h => h.imp (fun hlt => by simp [eqOfCmp, hlt])

/-- Pure sorted lookup `btreeLookupBy cmpK k entries`. -/
def btreeLookupBy {K V : Type} (cmpK : K → K → Ordering) (k : K) :
    List (K × V) → Option V
  | [] => none
  | (k', v') :: rest =>
    match cmpK k k' with
    | .lt => none
    | .eq => some v'
    | .gt => btreeLookupBy cmpK k rest

@[simp] theorem btreeLookupBy_nil {K V : Type} (cmpK : K → K → Ordering) (k : K) :
    btreeLookupBy cmpK k ([] : List (K × V)) = none := rfl

theorem btreeLookupBy_eq_assocLookupBy_of_sorted {K V : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (k : K) :
    ∀ {entries : List (K × V)},
      IsKeySortedBy cmpK entries →
      btreeLookupBy cmpK k entries = assocLookupBy (eqOfCmp cmpK) k entries
  | [], _ => rfl
  | (k', v') :: rest, hsort => by
    rw [isKeySortedBy_cons_iff] at hsort
    unfold btreeLookupBy assocLookupBy
    cases hck : cmpK k k' with
    | lt =>
      have hfalse : eqOfCmp cmpK k' k = false := by
        have hgt : cmpK k' k = .gt := (hord.gt_iff_lt k' k).mpr hck
        simp [eqOfCmp, hgt]
      rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      refine assocLookupBy_eq_none_of_forall_false (eqOfCmp cmpK) k fun q hq => ?_
      have hlt_q : cmpK k q.1 = .lt := hord.trans_lt _ _ _ hck (hsort.1 q hq)
      have hgt_q : cmpK q.1 k = .gt := (hord.gt_iff_lt q.1 k).mpr hlt_q
      simp [eqOfCmp, hgt_q]
    | eq =>
      have hkeq : k = k' := (hord.eq_iff k k').mp hck
      subst hkeq
      simp [eqOfCmp, hord.refl k]
    | gt =>
      have hlt : cmpK k' k = .lt := (hord.gt_iff_lt k k').mp hck
      have hfalse : eqOfCmp cmpK k' k = false := by simp [eqOfCmp, hlt]
      rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact btreeLookupBy_eq_assocLookupBy_of_sorted hord k hsort.2

/-- Pure sorted insertion `btreeInsertBy cmpK k v entries` preserving stored key `k'` on `.eq`
    (`[P2-AOC-1]`). -/
def btreeInsertBy {K V : Type} (cmpK : K → K → Ordering) (k : K) (v : V) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [(k, v)])
  | (k', v') :: rest =>
    match cmpK k k' with
    | .lt => (none, (k, v) :: (k', v') :: rest)
    | .eq => (some v', (k', v) :: rest)
    | .gt =>
      let (old, rest') := btreeInsertBy cmpK k v rest
      (old, (k', v') :: rest')

/-- Pure sorted split `btreeSplitBy cmpK k entries` for `BTreeMap::entry(&mut self, k)`,
    matching `AocStd.btreeSplitM` while returning `some (k', v')` on `.eq` to preserve stored `k'`
    (`[P2-AOC-1]`). -/
def btreeSplitBy {K V : Type} (cmpK : K → K → Ordering) (k : K) :
    List (K × V) → List (K × V) × Option (K × V) × List (K × V)
  | [] => ([], none, [])
  | (k', v') :: rest =>
    match cmpK k k' with
    | .lt => ([], none, (k', v') :: rest)
    | .eq => ([], some (k', v'), rest)
    | .gt =>
      let (before, cur, after) := btreeSplitBy cmpK k rest
      ((k', v') :: before, cur, after)

@[simp] theorem btreeSplitBy_nil {K V : Type} (cmpK : K → K → Ordering) (k : K) :
    btreeSplitBy cmpK k ([] : List (K × V)) = ([], none, []) := rfl

theorem btreeSplitBy_snd_fst_map_snd_eq_btreeLookupBy {K V : Type}
    (cmpK : K → K → Ordering) (k : K) :
    ∀ entries : List (K × V),
      ((btreeSplitBy cmpK k entries).2.1).map Prod.snd = btreeLookupBy cmpK k entries
  | [] => rfl
  | (k', v') :: rest => by
    unfold btreeSplitBy btreeLookupBy
    cases cmpK k k' with
    | lt => rfl
    | eq => rfl
    | gt => exact btreeSplitBy_snd_fst_map_snd_eq_btreeLookupBy cmpK k rest

theorem btreeSplitBy_spec_some {K V : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (k : K) :
    ∀ {entries before after : List (K × V)} {k₀ : K} {v₀ : V},
      btreeSplitBy cmpK k entries = (before, some (k₀, v₀), after) →
      k₀ = k ∧
        entries = before ++ (k₀, v₀) :: after ∧
        (∀ p ∈ before, cmpK p.1 k = .lt)
  | [], _, _, _, _, h => by simp [btreeSplitBy] at h
  | (k', v') :: rest, before, after, k₀, v₀, h => by
    unfold btreeSplitBy at h
    cases hck : cmpK k k' with
    | lt => rw [hck] at h; simp at h
    | eq =>
      rw [hck] at h; simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨((hord.eq_iff k _).mp hck).symm, rfl, fun _ hp => nomatch hp⟩
    | gt =>
      rw [hck] at h
      rcases hsp : btreeSplitBy cmpK k rest with ⟨b', c', a'⟩
      rw [hsp] at h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hc, rfl⟩; subst hc
      obtain ⟨rfl, hrest_eq, hbef⟩ := btreeSplitBy_spec_some hord k hsp
      refine ⟨rfl, by rw [hrest_eq]; rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact (hord.gt_iff_lt k₀ k').mp hck
      · exact hbef p htl

theorem btreeSplitBy_spec_none {K V : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (k : K) :
    ∀ {entries before after : List (K × V)},
      IsKeySortedBy cmpK entries →
      btreeSplitBy cmpK k entries = (before, none, after) →
      entries = before ++ after ∧
        (∀ p ∈ before, cmpK p.1 k = .lt) ∧
        (∀ q ∈ after, cmpK k q.1 = .lt)
  | [], before, after, _, h => by
    simp only [btreeSplitBy, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · intro _ hp; cases hp
    · intro _ hq; cases hq
  | (k', v') :: rest, before, after, hsort, h => by
    rw [isKeySortedBy_cons_iff] at hsort
    unfold btreeSplitBy at h
    cases hck : cmpK k k' with
    | lt =>
      rw [hck] at h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, rfl⟩
      refine ⟨rfl, ?_, fun q hq => ?_⟩
      · intro _ hp; cases hp
      · rcases List.mem_cons.mp hq with rfl | htl
        · exact hck
        · exact hord.trans_lt _ _ _ hck (hsort.1 q htl)
    | eq => rw [hck] at h; simp at h
    | gt =>
      rw [hck] at h
      rcases hsp : btreeSplitBy cmpK k rest with ⟨b', c', a'⟩
      rw [hsp] at h; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, hc, rfl⟩; subst hc
      obtain ⟨hrest_eq, hbef, haft⟩ := btreeSplitBy_spec_none hord k hsort.2 hsp
      refine ⟨by rw [hrest_eq]; rfl, fun p hp => ?_, haft⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact (hord.gt_iff_lt k k').mp hck
      · exact hbef p htl

theorem isKeySortedBy_replace_split {K V : Type} {cmpK : K → K → Ordering}
    {before after : List (K × V)} {k₀ : K} {v₀ : V} (v_new : V)
    (hsort : IsKeySortedBy cmpK (before ++ (k₀, v₀) :: after)) :
    IsKeySortedBy cmpK (before ++ (k₀, v_new) :: after) := by
  unfold IsKeySortedBy at hsort ⊢
  rw [List.pairwise_append] at hsort ⊢
  rcases hsort with ⟨hpb, hpa, hrel⟩
  rw [List.pairwise_cons] at hpa ⊢
  refine ⟨hpb, ⟨hpa.1, hpa.2⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | htl
  · exact hrel a ha (k₀, v₀) (.head _)
  · exact hrel a ha b (.tail _ htl)

theorem isKeySortedBy_insert_split {K V : Type} {cmpK : K → K → Ordering}
    {before after : List (K × V)} {k : K} (v_new : V)
    (hsort : IsKeySortedBy cmpK (before ++ after))
    (hbef : ∀ p ∈ before, cmpK p.1 k = .lt)
    (haft : ∀ q ∈ after, cmpK k q.1 = .lt) :
    IsKeySortedBy cmpK (before ++ (k, v_new) :: after) := by
  unfold IsKeySortedBy at hsort ⊢
  rw [List.pairwise_append] at hsort ⊢
  rcases hsort with ⟨hpb, hpa, hrel⟩
  refine ⟨hpb, List.pairwise_cons.mpr ⟨haft, hpa⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.mp hb with rfl | htl
  · exact hbef a ha
  · exact hrel a ha b htl

/-- Pure sorted removal `btreeRemoveBy borrow cmpQ q entries` (matching `AocStd.btreeRemoveM` 1-to-1). -/
def btreeRemoveBy {K V Q : Type} (borrow : K → Q) (cmpQ : Q → Q → Ordering) (q : Q) :
    List (K × V) → Option V × List (K × V)
  | [] => (none, [])
  | (k', v') :: rest =>
    match cmpQ q (borrow k') with
    | .lt => (none, (k', v') :: rest)
    | .eq => (some v', rest)
    | .gt =>
      let (old, rest') := btreeRemoveBy borrow cmpQ q rest
      (old, (k', v') :: rest')

@[simp] theorem btreeRemoveBy_nil {K V Q : Type} (borrow : K → Q) (cmpQ : Q → Q → Ordering) (q : Q) :
    btreeRemoveBy borrow cmpQ q ([] : List (K × V)) = (none, []) := rfl

theorem btreeRemoveBy_sublist {K V Q : Type} (borrow : K → Q) (cmpQ : Q → Q → Ordering) (q : Q) :
    ∀ entries : List (K × V), (btreeRemoveBy borrow cmpQ q entries).2.Sublist entries
  | [] => .slnil
  | (k', v') :: rest => by
    unfold btreeRemoveBy
    cases cmpQ q (borrow k') with
    | lt => exact List.Sublist.refl _
    | eq => exact .cons _ (List.Sublist.refl _)
    | gt => exact .cons_cons _ (btreeRemoveBy_sublist borrow cmpQ q rest)

theorem isKeySortedBy_btreeRemoveBy {K V Q : Type} {cmpK : K → K → Ordering}
    (borrow : K → Q) (cmpQ : Q → Q → Ordering) (q : Q) {entries : List (K × V)}
    (hsort : IsKeySortedBy cmpK entries) :
    IsKeySortedBy cmpK (btreeRemoveBy borrow cmpQ q entries).2 :=
  hsort.sublist (btreeRemoveBy_sublist borrow cmpQ q entries)

theorem btreeRemoveBy_id_fst_eq_btreeLookupBy {K V : Type} (cmpK : K → K → Ordering) (k : K) :
    ∀ entries : List (K × V),
      (btreeRemoveBy id cmpK k entries).1 = btreeLookupBy cmpK k entries
  | [] => rfl
  | (k', v') :: rest => by
    unfold btreeRemoveBy btreeLookupBy; dsimp only [id]
    cases cmpK k k' with
    | lt => rfl
    | eq => rfl
    | gt => exact btreeRemoveBy_id_fst_eq_btreeLookupBy cmpK k rest

theorem btreeLookupBy_btreeRemoveBy_id_self {K V : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (k : K) :
    ∀ {entries : List (K × V)},
      IsKeySortedBy cmpK entries →
      btreeLookupBy cmpK k (btreeRemoveBy id cmpK k entries).2 = none
  | [], _ => rfl
  | (k', v') :: rest, hsort => by
    rw [isKeySortedBy_cons_iff] at hsort
    unfold btreeRemoveBy; dsimp only [id]
    cases hck : cmpK k k' with
    | lt => simp [btreeLookupBy, hck]
    | eq =>
      dsimp only
      have hk_eq : k = k' := (hord.eq_iff k k').mp hck
      subst hk_eq
      rw [btreeLookupBy_eq_assocLookupBy_of_sorted hord k hsort.2]
      refine assocLookupBy_eq_none_of_forall_false (eqOfCmp cmpK) k fun q hq => ?_
      have hgt : cmpK q.1 k = .gt := (hord.gt_iff_lt q.1 k).mpr (hsort.1 q hq)
      simp [eqOfCmp, hgt]
    | gt =>
      dsimp only; unfold btreeLookupBy; rw [hck]
      exact btreeLookupBy_btreeRemoveBy_id_self hord k hsort.2

theorem btreeLookupBy_btreeRemoveBy_id_ne {K V : Type} {cmpK : K → K → Ordering}
    (hord : LawfulTotalOrd cmpK) (k q : K) (hne : q ≠ k) :
    ∀ {entries : List (K × V)},
      IsKeySortedBy cmpK entries →
      btreeLookupBy cmpK q (btreeRemoveBy id cmpK k entries).2 = btreeLookupBy cmpK q entries
  | [], _ => rfl
  | (k', v') :: rest, hsort => by
    rw [isKeySortedBy_cons_iff] at hsort
    unfold btreeRemoveBy; dsimp only [id]
    cases hck : cmpK k k' with
    | lt => rfl
    | eq =>
      dsimp only
      have hk_eq : k = k' := (hord.eq_iff k k').mp hck
      subst hk_eq
      conv => rhs; unfold btreeLookupBy
      cases hqk : cmpK q k with
      | lt =>
        dsimp only
        rw [btreeLookupBy_eq_assocLookupBy_of_sorted hord q hsort.2]
        refine assocLookupBy_eq_none_of_forall_false (eqOfCmp cmpK) q fun p hp => ?_
        have hlt_p : cmpK q p.1 = .lt := hord.trans_lt _ _ _ hqk (hsort.1 p hp)
        have hgt_p : cmpK p.1 q = .gt := (hord.gt_iff_lt p.1 q).mpr hlt_p
        simp [eqOfCmp, hgt_p]
      | eq => exact absurd ((hord.eq_iff q k).mp hqk) hne
      | gt => rfl
    | gt =>
      dsimp only; unfold btreeLookupBy
      cases cmpK q k' with
      | lt => rfl
      | eq => rfl
      | gt => exact btreeLookupBy_btreeRemoveBy_id_ne hord k q hne hsort.2

/-! ### Effectful `ITree` `BTreeMap` Operations -/

/-- Effectful `btreeSplitItree` for `BTreeMap::entry` preserving stored `(k', v')` on `.eq` (`[P2-AOC-1]`). -/
def btreeSplitItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (ordK : CoreOrdMethods Eff K) (k : K) :
    List (K × V) →
      _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V) × Option (K × V) × List (K × V))
  | [] => Pure.pure ([], none, [])
  | (k', v') :: rest =>
    ordK.cmpItree k k' >>= fun o =>
      match o with
      | .lt => Pure.pure ([], none, (k', v') :: rest)
      | .eq => Pure.pure ([], some (k', v'), rest)
      | .gt =>
        btreeSplitItree ordK k rest >>= fun (before, cur, after) =>
          Pure.pure ((k', v') :: before, cur, after)

/-- Effectful `BTreeMap::entry(&'a mut self, k)` returning `(HashMapEntryVal K V, backClosure)`
    (matching `Aoc2018Day03`'s `BTreeMap.entry` while preserving stored key `k'` on `.occupied`,
    `[P2-AOC-1]`). -/
def btreeEntryItree {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (ordK : CoreOrdMethods Eff K) (entries : List (K × V)) (k : K) :
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (HashMapEntryVal K V ×
        (HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)))) :=
  btreeSplitItree ordK k entries >>= fun (before, cur, after) =>
    let back : HashMapEntryVal K V → _root_.ITree.ITree (termE ⊕ₑ Eff) (List (K × V)) :=
      fun e' => Pure.pure e'.toList
    match cur with
    | some (k', v') => Pure.pure (.occupied before k' v' after, back)
    | none          => Pure.pure (.vacant entries before k none after, back)

/-- Effectful `btree_map::entry::Entry::or_default` (shared carrier with `hashMapEntryOrDefaultItree`). -/
abbrev btreeEntryOrDefaultItree {Eff : _root_.ITree.Effect.{0}} {K V : Type} :=
  @hashMapEntryOrDefaultItree Eff K V

/-- Effectful `btree_map::entry::Entry::or_insert`. -/
abbrev btreeEntryOrInsertItree {Eff : _root_.ITree.Effect.{0}} {K V : Type} :=
  @hashMapEntryOrInsertItree Eff K V

/-- Effectful `BTreeMap::remove` (matching `AocStd.btreeRemoveM` 1-to-1). -/
def btreeRemoveItree {Eff : _root_.ITree.Effect.{0}} {K V Q : Type}
    (bor : CoreBorrowMethods Eff K Q) (ordQ : CoreOrdMethods Eff Q) (q : Q) :
    List (K × V) → _root_.ITree.ITree (termE ⊕ₑ Eff) (Option V × List (K × V))
  | [] => Pure.pure (none, [])
  | (k', v') :: rest =>
    bor.borrowItree k' >>= fun kq =>
      ordQ.cmpItree q kq >>= fun o =>
        match o with
        | .lt => Pure.pure (none, (k', v') :: rest)
        | .eq => Pure.pure (some v', rest)
        | .gt =>
          btreeRemoveItree bor ordQ q rest >>= fun (old, rest') =>
            Pure.pure (old, (k', v') :: rest')

@[simp] theorem btreeSplitItree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {K V : Type}
    (cmpK : K → K → Ordering) (k : K) :
    ∀ entries : List (K × V),
      btreeSplitItree (CoreOrdMethods.ofTotalCmp (Eff := Eff) cmpK) k entries =
        Pure.pure (btreeSplitBy cmpK k entries)
  | [] => rfl
  | (k', v') :: rest => by
    rw [btreeSplitItree, btreeSplitBy]
    change (Pure.pure (cmpK k k') >>= _) = _
    rw [pure_bind]
    cases cmpK k k' with
    | lt => rfl
    | eq => rfl
    | gt => dsimp only; rw [btreeSplitItree_ofTotalCmp cmpK k rest, pure_bind]

@[simp] theorem btreeRemoveItree_ofTotalCmp {Eff : _root_.ITree.Effect.{0}} {K V Q : Type}
    (borrow : K → Q) (cmpQ : Q → Q → Ordering) (q : Q) :
    ∀ entries : List (K × V),
      btreeRemoveItree (Eff := Eff) ⟨fun k => Pure.pure (borrow k)⟩
          (CoreOrdMethods.ofTotalCmp cmpQ) q entries =
        Pure.pure (btreeRemoveBy borrow cmpQ q entries)
  | [] => rfl
  | (k', v') :: rest => by
    rw [btreeRemoveItree, btreeRemoveBy]
    change (Pure.pure (borrow k') >>= fun kq => Pure.pure (cmpQ q kq) >>= _) = _
    rw [pure_bind, pure_bind]
    cases cmpQ q (borrow k') with
    | lt => rfl
    | eq => rfl
    | gt => dsimp only; rw [btreeRemoveItree_ofTotalCmp borrow cmpQ q rest, pure_bind]

end BTreeMapSortedAlgebra

/-! ## Section 2 & 3: Real `24B` `extractBTreeMapHeader?`, `X86_64` `SemTyInterp`, & `btreeMapHiTyRel` -/

section BTreeMapBackingAndCombinator

/-- Extract `nodePtr` from Charon `0.1.341` `btree::node::NodeRef { height: usize, node: NonNull<LeafNode>, _marker }`
    (`Aoc2018Day03` `TD[21]`). -/
def extractBTreeNodeRefPtr? : LLBCVal → Option MrPtr
  | .tuple [_heightVal, nodeVal, .tuple []]
  | .tuple [_heightVal, nodeVal] => extractVecPtr? nodeVal
  | nodeVal => extractVecPtr? nodeVal

/-- Extract `AssocBackingHeader` from real Charon `0.1.341` `24B`
    `alloc::collections::btree::map::BTreeMap { root: Option<NodeRef>, length: usize, alloc, _marker }`
    (`Aoc2018Day03` `TD[10]`, `[P1-HM-1]`), as well as flat `(ptr, cap, len)` headers. -/
def extractBTreeMapCore? : LLBCVal → Option AssocBackingHeader
  | .tuple [rootOptVal, lenVal, _, .tuple []]
  | .tuple [rootOptVal, lenVal, .tuple []]
  | .tuple [rootOptVal, lenVal] =>
    match rootOptVal, extractVecInt? lenVal with
    | .variant 0 [], some len =>
      if len == 0 then some { alloc? := none, len := 0 } else none
    | .variant 1 [nodeRefVal], some len =>
      match extractBTreeNodeRefPtr? nodeRefVal with
      | some nodePtr =>
        if len < 0 then none else some { alloc? := some (nodePtr, 0), len := len.toNat }
      | none => none
    | _, _ => none
  | _ => none

def extractBTreeMapHeader? (v : LLBCVal) : Option AssocBackingHeader :=
  match extractBTreeMapCore? v with
  | some hdr => some hdr
  | none =>
    match extractVecFields? v with
    | some (ptr, cap, len) => assocHeaderOfPtrCapLen? ptr cap len
    | none => none

/-- Semantic bridge for `BTreeMap<K, V, A>` (`abbrev` for `VecSemBridge`). -/
abbrev BTreeMapSemBridge {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (mapSem : SemTyInterp T GF pc) : Prop :=
  VecSemBridge pc mapSem

/-- Real `24`-byte (align `8` on 64-bit) MiniRust `Ty` for Charon `0.1.341`
    `alloc::collections::btree::map::BTreeMap<K, V, Global>` (`Aoc2018Day03` `TD[10]`, `[P1-HM-1]`):
    `Option<NodeRef>` (`16B` niche-optimized `(height: usize, node: *const u8)`) + `length: usize` (`8B`). -/
def btreeMapCanonTy (T : Type) [Target T] : _root_.MiniRust.Ty :=
  let uTy : _root_.MiniRust.Ty := .Int (IntType.usizeTy T)
  let pTy : _root_.MiniRust.Ty := .Ptr (.Raw .None)
  .Tuple
    [ (Size.ZERO, uTy),
      (Target.ptrSize T, pTy),
      ((Target.ptrSize T).mulNat 2, uTy) ]
    { «end» := (Target.ptrSize T).mulNat 3, align := Target.ptrAlign T, packed_align := none }
    none

/-- Canonical `24B` `ResolvedTy` for `BTreeMap<K, V, Global>` on `T`. -/
def btreeMapResolvedTy (T : Type) [Target T] : ResolvedTy where
  ty := btreeMapCanonTy T
  pointee := {
    layout := .Sized ((Target.ptrSize T).mulNat 3) (Target.ptrAlign T)
    inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true
  }

section BTreeCanonX86_64

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
theorem btreeMapResolvedTy_wf_x86_64 (pc : ProgCtx X86_64) :
    LLBC.Poly.ResolvedTyWf X86_64 pc.env.prog (btreeMapResolvedTy X86_64) := by
  have hwf : (btreeMapCanonTy X86_64).checkWf X86_64 pc.env.prog = Except.ok () := by
    unfold btreeMapCanonTy _root_.MiniRust.Ty.checkWf; rfl
  refine ⟨by rw [btreeMapResolvedTy, _root_.MiniRust.Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  unfold btreeMapResolvedTy PointeeInfo.checkWf LayoutStrategy.checkWf UnsafeCellStrategy.checkWf; rfl

/-- Pure concretization relation for canonical `24B` `BTreeMap` on `X86_64`. -/
def BTreeMapCanonConcretizes_x86_64 (v : LLBCVal) (mv : MrValue) : Prop :=
  AssocValWf v ∧ (extractBTreeMapHeader? v).isSome = true ∧
  ∃ (h len : Int) (nodePtr : MrPtr),
    mv = .Tuple [.Int h, .Ptr nodePtr, .Int len] ∧
    (IntType.usizeTy X86_64).canRepresent h = true ∧
    SpecInt.inBounds nodePtr.thin_pointer.addr .Unsigned (Target.ptrSize X86_64) = true ∧
    nodePtr.metadata = none ∧
    (IntType.usizeTy X86_64).canRepresent len = true

omit [LLBCBaseGS GF] in
private theorem btreeMapSem_hValid_x86_64 (pc : ProgCtx X86_64) {v : LLBCVal} {mv : MrValue}
    (hp : BTreeMapCanonConcretizes_x86_64 v mv) :
    ⊢@{IProp GF} val_valid X86_64 pc.env mv (btreeMapResolvedTy X86_64).ty := by
  rcases hp with ⟨_, _, h, len, nodePtr, rfl, hh, hinb, hmeta, hlen⟩
  simp only [btreeMapResolvedTy, btreeMapCanonTy, val_valid, tuple_fields_valid, SpecList.len]
  isplitr; · ipureintro; rfl
  isplitr; · ipureintro; exact hh
  isplitr
  · simp only [ptr_valid, PtrType.metaKind, PtrType.safePointee]; rw [hmeta]; ipureintro; exact ⟨hinb, trivial, trivial⟩
  isplitr; · ipureintro; exact hlen
  itrivial

omit [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF] in
private theorem btreeMapSem_hShare_x86_64 {v : LLBCVal} {mv : MrValue}
    (hp : BTreeMapCanonConcretizes_x86_64 v mv) : ShareRel v v :=
  ShareRel.refl_of_isDeepFreezeVal hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2.2.2

/-- Canonical `24B` Layer-3 `SemTyInterp` for `BTreeMap<K, V, A>` on `X86_64`. -/
noncomputable def btreeMapSemTyInterp_x86_64 (pc : ProgCtx X86_64) : SemTyInterp X86_64 GF pc :=
  mkPrimSemTyInterp pc (btreeMapResolvedTy X86_64) (btreeMapResolvedTy_wf_x86_64 pc) rfl
    BTreeMapCanonConcretizes_x86_64 (btreeMapSem_hValid_x86_64 pc) btreeMapSem_hShare_x86_64

theorem btreeMapSemBridge_x86_64 (pc : ProgCtx X86_64) :
    BTreeMapSemBridge pc (btreeMapSemTyInterp_x86_64 (GF := GF) pc) where
  zeroShareSteps :=
    mkPrimSemTyInterp_zeroShareSteps (GF := GF) pc _ _ _ _
      (btreeMapSem_hValid_x86_64 pc) btreeMapSem_hShare_x86_64
  noSafePtrs := by
    simp [btreeMapSemTyInterp_x86_64, mkPrimSemTyInterp, btreeMapResolvedTy,
      btreeMapCanonTy, _root_.MiniRust.Ty.hasNoSafePtrs,
      _root_.MiniRust.Ty.hasNoSafePtrsFields, PtrType.safePointee]
  semSend :=
    mkPrimSemTyInterp_send (GF := GF) pc _ _ _ _
      (btreeMapSem_hValid_x86_64 pc) btreeMapSem_hShare_x86_64
  semSync :=
    mkPrimSemTyInterp_sync (GF := GF) pc _ _ _ _
      (btreeMapSem_hValid_x86_64 pc) btreeMapSem_hShare_x86_64
  shrPlace_split_timeless :=
    mkPrimSemTyInterp_shrPlace_split_timeless (GF := GF) pc _ _ _ _
      (btreeMapSem_hValid_x86_64 pc) btreeMapSem_hShare_x86_64

end BTreeCanonX86_64

section BTreeCombinator

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Layer-2 owned refinement for `BTreeMap<K, V, A>`: single-allocation `assocBackingOwnRel`
    over `extractBTreeMapHeader?` conjoined with strict key-sortedness `IsKeySortedBy cmpK`. -/
noncomputable def btreeMapOwnRel (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v : LLBCVal) : IProp GF :=
  iprop(⌜IsKeySortedBy cmpK entries⌝ ∗
    assocBackingOwnRel extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl γt entries v)

/-- Layer-2 shared refinement for `BTreeMap<K, V, A>`. -/
noncomputable def btreeMapShrRel (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (q : Qp) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) : IProp GF :=
  iprop(⌜IsKeySortedBy cmpK entries⌝ ∗
    assocBackingShrRel extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u)

theorem btreeMapShrRel_fractional (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    Fractional (PROP := IProp GF)
      (fun q => btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt q entries w u) := by
  have hf := assocBackingShrRel_fractional extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl γt entries w u
  constructor; intro q₁ q₂; unfold btreeMapShrRel; isplit
  · iintro ⟨%hs, Hb⟩
    icases (hf.fractional q₁ q₂).mp $$ Hb with ⟨H1, H2⟩
    isplitl [H1]; · { isplitr; · { ipureintro; exact hs }; iexact H1 }
    isplitr; · { ipureintro; exact hs }; iexact H2
  · iintro ⟨⟨%hs, H1⟩, ⟨_, H2⟩⟩
    isplitr; · { ipureintro; exact hs }; iapply (hf.fractional q₁ q₂).mpr; iframe H1 H2

private theorem btreeMapOwnRel_wf_lemma (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v : LLBCVal) :
    btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl γt entries v ⊢@{IProp GF}
      ⌜v.isUnshared = true ∧ v.hasNoLoans = true ∧ v.hasNoBot = true ∧
        v.hasNoOuterAdt = true ∧ v.hasNoOuterUnsafeCell = true⌝ := by
  unfold btreeMapOwnRel assocBackingOwnRel
  cases extractBTreeMapHeader? v with
  | none => iintro ⟨_, %hf⟩; cases hf
  | some _ => iintro ⟨_, %hp, _⟩; ipureintro; exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1⟩

private theorem btreeMapShrRel_wf_lemma (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (γt : LLBCThreadId) (q : Qp) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt q entries w u ⊢@{IProp GF}
      ⌜u.hasNoLoans = true ∧ u.hasNoBot = true ∧ u.hasNoOuterAdt = true⌝ := by
  unfold btreeMapShrRel assocBackingShrRel
  cases extractBTreeMapHeader? u with
  | none => iintro ⟨_, %hf⟩; cases hf
  | some _ => iintro ⟨_, %hp, _⟩; ipureintro; exact ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1⟩

private theorem btreeMap_semUnshareMask_le (H_K H_V : HiTyRel T GF Eff pc)
    (mapSem : SemTyInterp T GF pc)
    (entries : List (H_K.HiTy × H_V.HiTy)) (w : AssocMapShrWit H_K H_V) (u : LLBCVal) :
    mapSem.unshareMask u ⊆ assocMapHiUnshareMask H_K H_V mapSem entries w u :=
  fun _ hx => (LawfulSet.mem_union).mpr (Or.inl hx)

theorem btreeMap_shareRel_step (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy)) (v u : LLBCVal)
    (E F : CoPset) (hsub : ↑syncN ⊆ E) (hsh : ShareRel v u) :
    btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl γt entries v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ w : AssocMapShrWit H_K H_V,
        btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt 1 entries w u ∗ NaPool γt F := by
  unfold btreeMapOwnRel btreeMapShrRel
  iintro ⟨⟨%hs, Hb⟩, Hpool⟩
  imod (assocBacking_shareRel_step extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
      hZstK hZstV γt entries v u E F hsub hsh) $$ [Hb Hpool] with ⟨%w, Hshr, Hpool'⟩
  · iframe Hb Hpool
  imodintro; iexists w; isplitr [Hpool']
  · isplitr; · { ipureintro; exact hs }; iexact Hshr
  · iexact Hpool'

theorem btreeMap_unshareRel_step (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (γt : LLBCThreadId) (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u v' : LLBCVal) (E F : CoPset)
    (hmask : assocMapHiUnshareMask H_K H_V mapSem entries w u ⊆ E)
    (hsh : ShareRel v' u) :
    btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt 1 entries w u ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl γt entries v' ∗ NaPool γt F := by
  unfold btreeMapShrRel btreeMapOwnRel
  iintro ⟨⟨%hs, Hb⟩, Hpool⟩
  imod (assocBacking_unshareRel_step extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl mapSem
      hZstK hZstV γt entries w u v' E F hmask hsh) $$ [Hb Hpool] with ⟨Hown, Hpool'⟩
  · iframe Hb Hpool
  imodintro; isplitr [Hpool']
  · isplitr; · { ipureintro; exact hs }; iexact Hown
  · iexact Hpool'

/-- Layer-2 `HiTyRel` combinator for `alloc::collections::btree::map::BTreeMap<K, V, A>`
    (`HiTy = List (H_K.HiTy × H_V.HiTy)` carrying `IsKeySortedBy cmpK`, `shareSteps = 0`, `unshareSteps = 0`). -/
noncomputable def btreeMapHiTyRelWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel T GF Eff pc :=
  mkNoSafePtrHiTyRel (List (H_K.HiTy × H_V.HiTy)) (AssocMapShrWit H_K H_V)
    mapSem br.zeroShareSteps br.noSafePtrs
    (btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapOwnRel_wf_lemma H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapShrRel_wf_lemma H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapShrRel_fractional H_K H_V cmpK keySz keyAl valSz valAl)
    (assocMapHiUnshareMask H_K H_V mapSem)
    (assocMapHiUnshareMask_sub H_K H_V mapSem)
    (btreeMap_semUnshareMask_le H_K H_V mapSem)
    (btreeMap_shareRel_step H_K H_V cmpK keySz keyAl valSz valAl hZstK hZstV)
    (btreeMap_unshareRel_step H_K H_V cmpK keySz keyAl valSz valAl mapSem hZstK hZstV)
    (assocPairDropItree H_K H_V)

noncomputable def btreeMapHiTyRelNonZst (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hnzK : keySz.bytesNat ≠ 0) (hnzV : valSz.bytesNat ≠ 0) :
    HiTyRel T GF Eff pc :=
  btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br
    (fun h => absurd h hnzK) (fun h => absurd h hnzV)

end BTreeCombinator

section BTreeX86_64Alias

variable {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}}

/-- Ready-to-use `24B` `X86_64` `btreeMapHiTyRel` over `btreeMapSemTyInterp_x86_64`. -/
noncomputable def btreeMapHiTyRel {pc : ProgCtx X86_64} (H_K H_V : HiTyRel X86_64 GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V) :
    HiTyRel X86_64 GF Eff pc :=
  btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl
    (btreeMapSemTyInterp_x86_64 pc) (btreeMapSemBridge_x86_64 pc) hZstK hZstV

end BTreeX86_64Alias

end BTreeMapBackingAndCombinator

/-! ## Section 4: `[HiPureDrop]`, `[HiSend]`, `[HiSync]`, `[HiAgree]`, & `BTreeMap` Carriers -/

section BTreeMapClassesAndCarriers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

theorem btreeMapHiTyRelWithSem_hiPureDrop (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  ⟨fun entries => assocPairDropItree_pureDrop H_K H_V entries⟩

instance instHiPureDropBTreeMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiPureDrop H_K] [HiPureDrop H_V] :
    HiPureDrop (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  btreeMapHiTyRelWithSem_hiPureDrop H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem btreeMapHiTyRelWithSem_hiSend (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) := by
  have hsendA := (assocMapHiTyRelWithSem_hiSend extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
    mapSem br hZstK hZstV).ownRel_send
  dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel] at hsendA
  refine mkNoSafePtrHiTyRel_hiSend _ _ mapSem br.zeroShareSteps br.noSafePtrs
    (btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl) _ _ _ _ _ _ _ _
    (assocPairDropItree H_K H_V) _ br.semSend (fun γt₁ γt₂ entries v => ?_)
  unfold btreeMapOwnRel; iintro ⟨%hs, Hb⟩; isplitr; · { ipureintro; exact hs }
  iapply (hsendA γt₁ γt₂ entries v); iexact Hb

instance instHiSendBTreeMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSend H_K] [HiSend H_V] :
    HiSend (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  btreeMapHiTyRelWithSem_hiSend H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem btreeMapHiTyRelWithSem_hiSync (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) where
  sem_sync := br.semSync
  shrPlace_split_timeless := br.shrPlace_split_timeless
  shrRel_sync γt₁ γt₂ q entries w u := by
    have hsyncA := (assocMapHiTyRelWithSem_hiSync extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
      mapSem br hZstK hZstV).shrRel_sync
    dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel] at hsyncA
    dsimp only [btreeMapHiTyRelWithSem, mkNoSafePtrHiTyRel, btreeMapShrRel]
    iintro ⟨%hs, Hb⟩; isplitr; · { ipureintro; exact hs }
    iapply (hsyncA γt₁ γt₂ q entries w u); iexact Hb
  shrRel_split_timeless entries w u := by
    have hsyncA := assocMapHiTyRelWithSem_hiSync extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
      mapSem br hZstK hZstV
    obtain ⟨S, C, hP, hF, hT, hEq⟩ := hsyncA.shrRel_split_timeless entries w u
    dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel] at hEq
    dsimp only [btreeMapHiTyRelWithSem, mkNoSafePtrHiTyRel, btreeMapShrRel]
    refine ⟨iprop(⌜IsKeySortedBy cmpK entries⌝ ∗ S), C, inferInstance, hF, hT, fun γt q => ?_⟩
    isplit
    · iintro ⟨%hs, Hb⟩; icases (hEq γt q).mp $$ Hb with ⟨#HS, HC⟩
      isplitr [HC]; · { isplitr; · { ipureintro; exact hs }; iexact HS }; iexact HC
    · iintro ⟨⟨%hs, #HS⟩, HC⟩; isplitr; · { ipureintro; exact hs }
      iapply (hEq γt q).mpr; iframe HS HC

instance instHiSyncBTreeMapWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    [HiSync H_K] [HiSync H_V] :
    HiSync (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) :=
  btreeMapHiTyRelWithSem_hiSync H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV

theorem btreeMapHiTyRelWithSem_hiAgree (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (hlayK : H_K.semInterp.resolvedTy.ty.layout? T = some (.Sized keySz keyAl))
    (hsizedK : H_K.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeK : VecElemAgree H_K keySz)
    (hlayV : H_V.semInterp.resolvedTy.ty.layout? T = some (.Sized valSz valAl))
    (hsizedV : H_V.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hAgreeV : VecElemAgree H_V valSz) :
    HiAgree (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) := by
  have hagA := assocMapHiTyRelWithSem_hiAgree extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
    mapSem br hZstK hZstV hlayK hsizedK hAgreeK hlayV hsizedV hAgreeV
  have hownAg := hagA.ownRel_agree
  have hshrAg := hagA.shrRel_agree
  dsimp only [assocMapHiTyRelWithSem, mkNoSafePtrHiTyRel] at hownAg hshrAg
  refine mkNoSafePtrHiTyRel_hiAgree _ _ mapSem br.zeroShareSteps br.noSafePtrs
    (btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl)
    (btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl) _ _ _ _ _ _ _ _
    (assocPairDropItree H_K H_V) _
    (fun γt e₁ e₂ v => by
      unfold btreeMapOwnRel; iintro ⟨_, H1⟩ ⟨_, H2⟩
      iapply (hownAg γt e₁ e₂ v) $$ H1 H2)
    (fun γt q₁ q₂ e₁ e₂ w₁ w₂ u => by
      unfold btreeMapShrRel; iintro ⟨_, H1⟩ ⟨_, H2⟩
      iapply (hshrAg γt q₁ q₂ e₁ e₂ w₁ w₂ u) $$ H1 H2)

theorem placeInboundsFor_btreeMapHiTyRelWithSem (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (mapSem : SemTyInterp T GF pc) (br : BTreeMapSemBridge pc mapSem)
    (hZstK : keySz.bytesNat = 0 → VecZstShareSpec H_K)
    (hZstV : valSz.bytesNat = 0 → VecZstShareSpec H_V)
    (mapSz : Size) (mapAl : Align)
    (hlay_map : mapSem.resolvedTy.ty.layout? T = some (.Sized mapSz mapAl))
    (p_m : MrPlace) :
    PlaceInboundsFor
        (btreeMapHiTyRelWithSem H_K H_V cmpK keySz keyAl valSz valAl mapSem br hZstK hZstV) p_m =
      iprop(⌜SizedPlaceAddrBounds T p_m mapSz mapAl⌝ ∗ live_place_inbounds T p_m mapSz) :=
  PlaceInboundsFor_sized hlay_map

/-- Recognize Charon `0.1.341` `alloc::collections::btree::map::BTreeMap<K, V, A>` `TypeDecl`s. -/
def isBTreeMapTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.diagnosticItem? == some "BTreeMap")
    (Bool.or (td.itemMeta.name == "alloc::collections::btree::map::BTreeMap")
             (td.itemMeta.name == "std::collections::btree::map::BTreeMap"))

/-- Recognize Charon `0.1.341` `alloc::collections::btree::map::entry::Entry<'a, K, V, A>` `TypeDecl`s. -/
def isBTreeMapEntryTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.name == "alloc::collections::btree::map::entry::Entry")
    (td.itemMeta.name == "std::collections::btree::map::entry::Entry")

/-- Recognize Charon `0.1.341` `alloc::collections::btree::map::Iter<'a, K, V>` `TypeDecl`s. -/
def isBTreeMapIterTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  Bool.or (td.itemMeta.name == "alloc::collections::btree::map::Iter")
    (td.itemMeta.name == "std::collections::btree::map::Iter")

/-- Layer `BTreeMap<K, V, ..> ↦ List (K × V)`, `btree_map::Iter<'a, K, V> ↦ List (K × V)`,
    and `btree_map::entry::Entry<'a, K, V, ..> ↦ HashMapEntryVal K V` onto any base `AdtCarrierMap`. -/
def adtMapWithBTreeMapAll (krate : Crate)
    (base : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  fun id argCarriers cs =>
    match (krate.typeDecls[id]?).join with
    | some td =>
      let KCar := argCarriers.getD 0 Unit
      let VCar := argCarriers.getD 1 Unit
      if isBTreeMapTypeDecl krate td || isBTreeMapIterTypeDecl krate td then
        some (List (KCar × VCar))
      else if isBTreeMapEntryTypeDecl krate td then
        some (HashMapEntryVal KCar VCar)
      else base id argCarriers cs
    | none => base id argCarriers cs

/-- Combined `HashMap` + `BTreeMap` `AdtCarrierMap` overlay for crates using both map families. -/
def adtMapWithAllMaps (krate : Crate)
    (base : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  adtMapWithBTreeMapAll krate (adtMapWithHashMapAll krate base)

end BTreeMapClassesAndCarriers

/-! ## Section 5: Value Split Accessors & `mkBTreeIterOpaqueBorrowAdtSpec` (`btree_map::Iter<'a, K, V>`) -/

section BTreeMapAccessorsAndIterOpaqueSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Resourceful mutable-borrow value accessor on `btreeMapOwnRel` for `btree_map::Entry::or_default`
    / `Entry::or_insert`: preserves `IsKeySortedBy cmpK` across value updates `v₀ ↦ v_new`! -/
theorem btreeMapOwnRel_split_val_acc
    (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzV : valSz.bytesNat ≠ 0) (γt : LLBCThreadId)
    (before after : List (H_K.HiTy × H_V.HiTy))
    (k₀ : H_K.HiTy) (v₀ : H_V.HiTy) (v_map : LLBCVal) :
    btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl γt (before ++ (k₀, v₀) :: after) v_map ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (startIdx cap : Nat) (id : AllocId) (allocSz : Size) (vv : LLBCVal),
        ⌜IsKeySortedBy cmpK (before ++ (k₀, v₀) :: after) ∧
          extractBTreeMapHeader? v_map =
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
          btreeMapOwnRel H_K H_V cmpK keySz keyAl valSz valAl γt (before ++ (k₀, v_new) :: after) v_map) := by
  unfold btreeMapOwnRel
  iintro ⟨%hsort, Hb⟩
  icases assocBackingOwnRel_split_val_acc extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
    hnzV γt before after k₀ v₀ v_map $$ Hb with
    ⟨%ptr, %startIdx, %cap, %id, %allocSz, %vv, %⟨hex, hal⟩, Hown_v, Hclose⟩
  iexists ptr, startIdx, cap, id, allocSz, vv
  isplitr; · { ipureintro; exact ⟨hsort, hex, hal⟩ }
  isplitl [Hown_v]; · { iexact Hown_v }
  iintro %v_new %vv' Hown_v'
  isplitr; · { ipureintro; exact isKeySortedBy_replace_split v_new hsort }
  iapply Hclose $$ %v_new %vv'; iexact Hown_v'

/-- Pop one `ShrPlaceBind` from `cur.shrBinds ρ` when `ρ ≠ .erased`, preserving `compoundShrBinds`
    and all other cursor queues (`Batch 154` rule #2). -/
noncomputable def popOneShrBindForOpaque (cur : CallBindCursor T GF Eff pc) (ρ : RegionVar) :
    Option (ShrPlaceBind T GF Eff pc × CallBindCursor T GF Eff pc) :=
  if ρ == .erased then
    none
  else
    match cur.shrBinds ρ with
    | [] => none
    | b :: rest =>
      some (b, { cur with shrBinds := fun r => if r == ρ then rest else cur.shrBinds r })

/-- Live physical handle invariant for an active `btree_map::Iter<'a, K, V>` value `(mv_it, ty_it)`
    tied to shared map borrow `b_map : ShrPlaceBind` (`R = 1`, `mutRegions = []`):
    carries `val_valid T pc.env mv_it ty_it` (`[P2-HM-2]`), `(b_map.loan ↦addr b_map.place)`,
    `PlaceInboundsFor b_map.H_in b_map.place`, shared element access for the remaining suffix
    `rem_l1` (so `Iter::next` can carve out `(&'a K, &'a V)` + return restoration wand!), and a
    restoration wand returning `b_map.H_in.shrHiPlace` when the remaining elements are returned. -/
noncomputable def btreeIterHandleRel
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (γt : LLBCThreadId) (iterId : TypeDeclId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (iterSliceRel : ∀ (rs' : List RegionVar) (ts' : List SymTy) (cs' : List Int)
      (trs' : List SymTraitRef),
      LLBCThreadId → ctx.carrier (.adt iterId rs' ts' cs' trs') →
      MrValue → _root_.MiniRust.Ty → ShrPlaceBind T GF Eff pc → IProp GF)
    (a_l1 : ctx.carrier (.adt iterId rs ts cs trs))
    (mv_it : MrValue) (ty_it : _root_.MiniRust.Ty)
    (b_map : ShrPlaceBind T GF Eff pc) : IProp GF :=
  iprop(
    ⌜b_map.place.aligned = true⌝ ∗
    val_valid T pc.env mv_it ty_it ∗
    (b_map.loan ↦addr b_map.place) ∗
    PlaceInboundsFor b_map.H_in b_map.place ∗
    iterSliceRel rs ts cs trs γt a_l1 mv_it ty_it b_map)

/-- Crate-parametric `OpaqueBorrowAdtSpec` for `alloc::collections::btree::map::Iter<'a, K, V>`
    (`Aoc2018Day03` `TD[12]`, `R = 1`, `mutRegions = []`, arbitrary `trs : List SymTraitRef`):
    - `popAdt?`: pops `b_map` from `cur.shrBinds ρ_a` preserving `compoundShrBinds`!
    - `ownAdt?`: owns `btreeIterHandleRel` (including `val_valid T pc.env mv_it ty_it`)!
    - `ownProjSlot?`: handles `bs = []` with `some iprop(emp)` (`Pass-6 #27/#33` compatibility)!
    Composable with `mkAssocEntryOpaqueBorrowAdtSpec` via `OpaqueBorrowAdtSpec.orElse`! -/
noncomputable def mkBTreeIterOpaqueBorrowAdtSpec
    (iterId : TypeDeclId)
    (iterSliceRel : ∀ {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
      (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef),
      LLBCThreadId → ctx.carrier (.adt iterId rs ts cs trs) →
      MrValue → _root_.MiniRust.Ty → ShrPlaceBind T GF Eff pc → IProp GF) :
    OpaqueBorrowAdtSpec T GF Eff pc where
  ownAdt? {_ _} ctx γt id rs ts cs trs a_l1 mv_it ty_it cur :=
    if hid : id = iterId then
      let a_it : ctx.carrier (.adt iterId rs ts cs trs) :=
        cast (congrArg (fun d => ctx.carrier (.adt d rs ts cs trs)) hid) a_l1
      match rs with
      | [ρ] =>
        match popOneShrBindForOpaque cur ρ with
        | some (b_map, cur₁) =>
          some (btreeIterHandleRel ctx γt iterId rs ts cs trs
            (iterSliceRel ctx) a_it mv_it ty_it b_map, cur₁)
        | none => some (iprop(⌜False⌝), cur)
      | _ => some (iprop(⌜False⌝), cur)
    else none
  ownProjSlot? {_ _} _ctx _γt _ρ id _rs _ts _cs _trs _τ_slot _a_slot bs :=
    if id == iterId then
      match bs with
      | [] => some iprop(emp)
      | _  => some iprop(⌜False⌝)
    else none
  popAdt? {_ _} _ctx id rs _ts _cs _trs _a_l1 cur :=
    if id == iterId then
      match rs with
      | [ρ] => (popOneShrBindForOpaque cur ρ).map Prod.snd
      | _   => none
    else none

theorem mkBTreeIterOpaqueBorrowAdtSpec_popAdt_self
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (iterId : TypeDeclId) (iterSliceRel : _)
    (ρ : RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (a_l1 : ctx.carrier (.adt iterId [ρ] ts cs trs))
    (cur : CallBindCursor T GF Eff pc) :
    (mkBTreeIterOpaqueBorrowAdtSpec iterId iterSliceRel).popAdt?
        ctx iterId [ρ] ts cs trs a_l1 cur =
      (popOneShrBindForOpaque cur ρ).map Prod.snd := by
  simp [mkBTreeIterOpaqueBorrowAdtSpec]

end BTreeMapAccessorsAndIterOpaqueSpec


/-! ### Shared `(K, V)` Key-Value Pair Accessor on `assocBackingShrRel` (`#43/#44 BTreeMap::iter`) -/

section BTreeMapKvShrAccessor

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

omit [LLBCBaseGS GF] in
private theorem bt_bigSepL_shift_succ {A : Type} (placeAt : Nat → MrPlace)
    (P : MrPlace → A → IProp GF) (k : Nat) (xs : List A) :
    ([∗list] j ↦ x ∈ xs, P (placeAt (k + (j + 1))) x) =
      ([∗list] j ↦ x ∈ xs, P (placeAt (k + 1 + j)) x) := by
  congr 1; funext j x; congr 1; congr 1; omega

private theorem bt_nonZstShrList_index_acc (H_T : HiTyRel T GF Eff pc) (elemSz : Size)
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
  | k, _ :: xs, _ :: ws, _, 0, _ => by
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq]
    unfold assocElemShr; simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_zero]
    iintro ⟨Hh, Ht⟩; isplitl [Hh]; · { iexact Hh }
    iintro Hh'; iframe Hh' Ht
  | k, _ :: xs, _ :: ws, hw, i + 1, hi => by
    simp only [List.length_cons, Nat.succ.injEq] at hw
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    rw [List.zip_cons_cons, BigSepL.bigSepL_cons.to_eq,
      bt_bigSepL_shift_succ placeAt (fun p (pair : H_T.HiTy × (LLBCVal × H_T.ShrWit)) =>
        assocElemShr H_T elemSz γt q p pair.1 pair.2) k (xs.zip ws)]
    simp only [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega]
    iintro ⟨Hh, Ht⟩
    icases bt_nonZstShrList_index_acc H_T elemSz hnz γt q placeAt (k + 1) xs ws hw hi' $$ Ht with
      ⟨Hacc, Hclose⟩
    isplitl [Hacc]; · { iexact Hacc }
    iintro Hacc'; isplitl [Hh]; · { iexact Hh }; iapply Hclose; iexact Hacc'

/-- Simultaneous shared key + value accessor at `i < entries.length` on `assocBackingShrRel`
    (`BTreeMap::iter` / `<btree_map::Iter as Iterator>::next` yielding `(&'a K, &'a V)`!). -/
theorem assocBackingShrRel_kv_some_acc (extractHeader? : LLBCVal → Option AssocBackingHeader)
    (H_K H_V : HiTyRel T GF Eff pc)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzK : keySz.bytesNat ≠ 0) (hnzV : valSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (q : Qp)
    (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal)
    {i : Nat} (hi : i < entries.length) :
    assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (startIdx : Nat) (id : AllocId) (allocSz : Size)
        (w_ki : H_K.ShrWit) (u_ki : LLBCVal) (w_vi : H_V.ShrWit) (u_vi : LLBCVal),
        ⌜extractHeader? u = some { alloc? := some (ptr, startIdx), len := entries.length } ∧
          AssocAllocPure T (assocSlotBytes keySz keyAl valSz valAl) (assocBlockAlign keyAl valAl)
            ptr startIdx entries.length w.1 id allocSz⌝ ∗
        H_K.shrHiPlace γt q
          (assocKeyPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (startIdx + i))
          (entries[i]'hi).1 w_ki u_ki ∗
        H_V.shrHiPlace γt q
          (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
          (entries[i]'hi).2 w_vi u_vi ∗
        (H_K.shrHiPlace γt q
            (assocKeyPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (startIdx + i))
            (entries[i]'hi).1 w_ki u_ki -∗
          H_V.shrHiPlace γt q
            (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
            (entries[i]'hi).2 w_vi u_vi -∗
          assocBackingShrRel extractHeader? H_K H_V keySz keyAl valSz valAl γt q entries w u) := by
  have hsb_ne : assocSlotBytes keySz keyAl valSz valAl ≠ 0 := by
    intro h0; exact hnzV ((assocSlotBytes_eq_zero_iff keySz keyAl valSz valAl).mp h0).2
  unfold assocBackingShrRel
  cases hex : extractHeader? u with
  | none => iintro %hf; cases hf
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
      have hi_fst : i < (entries.map Prod.fst).length := by simpa using hi
      have hi_snd : i < (entries.map Prod.snd).length := by simpa using hi
      have hwk : w.2.1.length = (entries.map Prod.fst).length := by simpa using hp.2.2.1
      have hwv : w.2.2.length = (entries.map Prod.snd).length := by simpa using hp.2.2.2
      have haccK := bt_nonZstShrList_index_acc H_K keySz hnzK γt q
        (assocKeyPlace ptr (assocSlotBytes keySz keyAl valSz valAl))
        startIdx (entries.map Prod.fst) w.2.1 hwk hi_fst
      have haccV := bt_nonZstShrList_index_acc H_V valSz hnzV γt q
        (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl))
        startIdx (entries.map Prod.snd) w.2.2 hwv hi_snd
      simp only [List.getElem_map] at haccK haccV
      icases haccK $$ Hsk with ⟨Hki, HcloseK⟩
      icases haccV $$ Hsv with ⟨Hvi, HcloseV⟩
      iexists ptr, startIdx, id, allocSz, (w.2.1[i]'(by omega)).2, (w.2.1[i]'(by omega)).1,
        (w.2.2[i]'(by omega)).2, (w.2.2[i]'(by omega)).1
      isplitr; · { ipureintro; exact ⟨hhdr_eq ▸ rfl, hal⟩ }
      isplitl [Hki]; · { iexact Hki }
      isplitl [Hvi]; · { iexact Hvi }
      iintro Hki' Hvi'
      isplitr; · { ipureintro; exact hp }
      iexists id, allocSz; isplitr; · { ipureintro; exact hal }; isplitr; · { iexact Hi }
      isplitl [Hun]; · { iexact Hun }
      isplitl [HcloseK Hki']; · { iapply HcloseK; iexact Hki' }
      iapply HcloseV; iexact Hvi'

theorem btreeMapShrRel_kv_some_acc
    (H_K H_V : HiTyRel T GF Eff pc)
    (cmpK : H_K.HiTy → H_K.HiTy → Ordering)
    (keySz : Size) (keyAl : Align) (valSz : Size) (valAl : Align)
    (hnzK : keySz.bytesNat ≠ 0) (hnzV : valSz.bytesNat ≠ 0)
    (γt : LLBCThreadId) (q : Qp)
    (entries : List (H_K.HiTy × H_V.HiTy))
    (w : AssocMapShrWit H_K H_V) (u : LLBCVal)
    {i : Nat} (hi : i < entries.length) :
    btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt q entries w u ⊢@{IProp GF}
      ∃ (ptr : MrPtr) (startIdx : Nat) (id : AllocId) (allocSz : Size)
        (w_ki : H_K.ShrWit) (u_ki : LLBCVal) (w_vi : H_V.ShrWit) (u_vi : LLBCVal),
        ⌜IsKeySortedBy cmpK entries ∧
          extractBTreeMapHeader? u = some { alloc? := some (ptr, startIdx), len := entries.length } ∧
          AssocAllocPure T (assocSlotBytes keySz keyAl valSz valAl) (assocBlockAlign keyAl valAl)
            ptr startIdx entries.length w.1 id allocSz⌝ ∗
        H_K.shrHiPlace γt q
          (assocKeyPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (startIdx + i))
          (entries[i]'hi).1 w_ki u_ki ∗
        H_V.shrHiPlace γt q
          (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
          (entries[i]'hi).2 w_vi u_vi ∗
        (H_K.shrHiPlace γt q
            (assocKeyPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (startIdx + i))
            (entries[i]'hi).1 w_ki u_ki -∗
          H_V.shrHiPlace γt q
            (assocValPlace ptr (assocSlotBytes keySz keyAl valSz valAl) (assocValOffset keySz valAl) (startIdx + i))
            (entries[i]'hi).2 w_vi u_vi -∗
          btreeMapShrRel H_K H_V cmpK keySz keyAl valSz valAl γt q entries w u) := by
  unfold btreeMapShrRel; iintro ⟨%hs, Hb⟩
  icases assocBackingShrRel_kv_some_acc extractBTreeMapHeader? H_K H_V keySz keyAl valSz valAl
    hnzK hnzV γt q entries w u hi $$ Hb with
    ⟨%ptr, %startIdx, %id, %allocSz, %w_ki, %u_ki, %w_vi, %u_vi, %⟨hex, hal⟩, Hki, Hvi, Hclose⟩
  iexists ptr, startIdx, id, allocSz, w_ki, u_ki, w_vi, u_vi
  isplitr; · { ipureintro; exact ⟨hs, hex, hal⟩ }
  isplitl [Hki]; · { iexact Hki }
  isplitl [Hvi]; · { iexact Hvi }
  iintro Hki' Hvi'
  isplitr; · { ipureintro; exact hs }
  iapply Hclose $$ Hki' Hvi'

end BTreeMapKvShrAccessor

/-! ## Section 6: Shared `Entry` Call-Packaging Engines (`HashMap` `#33/#34` & `BTreeMap` `#40/#41`) -/

section SharedAssocEntryCallEngines

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Polymorphic carrier family indexed by `(tyCarriers, constVals, {layouts}, dicts)`. -/
abbrev AssocFnTyFam (Eff : _root_.ITree.Effect.{0}) (krate : Crate) (fd : FunDecl) :=
  ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout},
    TraitDictTuple Eff krate fd tyCarriers constVals layouts → Type

/-- All six region-indexed borrow queues of `cur` are empty. -/
def AssocCurEmpty (cur : CallBindCursor T GF Eff pc) : Prop :=
  ∀ ρ, cur.mutBinds ρ = [] ∧ cur.nestedMutBinds ρ = [] ∧
    cur.shrBinds ρ = [] ∧ cur.compoundShrBinds ρ = [] ∧
    cur.projMutBinds ρ = [] ∧ cur.nestedProjMutBinds ρ = []

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_wpWith_cast_eq {A B : Type}
    {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    (t : _root_.ITree.ITree (termE ⊕ₑ Eff) A) (hAB : A = B) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hAB) t) Φ =
      wpWith MSpecs M TermPost t (fun x => Φ (cast hAB x)) := by
  subst hAB; rfl

omit [Target T] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_wpWith_cast_eq2 {MSpecs : MagicSpecs GF Eff} {M : CoPset}
    {TermPost : TerminationInfo → IProp GF} {α β : Type}
    (h1 : _root_.ITree.ITree (termE ⊕ₑ Eff) α = _root_.ITree.ITree (termE ⊕ₑ Eff) β)
    (h2 : α = β) (t : _root_.ITree.ITree (termE ⊕ₑ Eff) α) (Ψ : β → IProp GF) :
    wpWith MSpecs M TermPost (cast h1 t) Ψ = wpWith MSpecs M TermPost t (fun a => Ψ (cast h2 a)) := by
  subst h2; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_cast_prod_pair_eq {A₁ A₂ B₁ B₂ γ : Type}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hγ : (A₂ × B₂) = γ) (h1 : (A₁ × B₁) = γ) (x : A₁) (y : B₁) :
    cast h1 (x, y) = cast hγ (cast hA x, cast hB y) := by
  subst hA; subst hB; subst hγ; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_popCallValBindsVal_heq {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (γt : LLBCThreadId) (cur : CallBindCursor T GF Eff pc)
    {τ₁ τ₂ : SymTy} (hτ : τ₁ = τ₂) {v₁ : ctx.carrier τ₁} {v₂ : ctx.carrier τ₂} (hv : HEq v₁ v₂) :
    popCallValBindsVal ctx opaqueSpec γt false τ₁ v₁ cur =
      popCallValBindsVal ctx opaqueSpec γt false τ₂ v₂ cur := by
  subst hτ; cases hv; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_ownCallValCore_heq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (rv : MrValue) (ty_r : _root_.MiniRust.Ty) (cur : CallBindCursor T GF Eff pc)
    {τ₁ τ₂ : SymTy} (hτ : τ₁ = τ₂) {v₁ : ctx.carrier τ₁} {v₂ : ctx.carrier τ₂} (hv : HEq v₁ v₂) :
    ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₁ v₁ rv ty_r cur =
      ownCallValCore env ctx bridge opaqueSpec γt 32 false τ₂ v₂ rv ty_r cur := by
  subst hτ; cases hv; rfl

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_drain_mutBind_free0 {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) {b : MutPlaceBind T GF Eff pc}
    {cur₁ : CallBindCursor T GF Eff pc}
    (hpop : popCallMutBind false binds.toCursor (.free 0) = (some b, cur₁))
    (hrem : AssocCurEmpty cur₁) :
    binds.shrBinds (.free 0) = [] ∧ binds.compoundShrBinds (.free 0) = [] ∧
      binds.mutBinds (.free 0) = [b] ∧ binds.nestedMutBinds (.free 0) = [] ∧
      binds.projMutBinds (.free 0) = [] ∧ binds.nestedProjMutBinds (.free 0) = [] := by
  have hf := popCallMutBind_false_fields hpop
  dsimp only [AeneasCallBinds.toCursor] at hf
  have h1 := hrem (.free 0)
  refine ⟨by rw [← hf.2.1]; exact h1.2.2.1, by rw [← hf.2.2.1]; exact h1.2.2.2.1, ?_,
    by rw [← hf.1]; exact h1.2.1, by rw [← hf.2.2.2.1]; exact h1.2.2.2.2.1,
    by rw [← hf.2.2.2.2]; exact h1.2.2.2.2.2⟩
  unfold popCallMutBind at hpop
  cases hlist : binds.toCursor.mutBinds (.free 0) with
  | nil => simp [hlist] at hpop
  | cons hd tl =>
    simp only [Bool.false_eq_true, ↓reduceIte, hlist] at hpop
    obtain ⟨h_hd, h_cur⟩ := Prod.mk.inj hpop
    cases Option.some.inj h_hd; subst h_cur
    have hm := h1.1; simp only [beq_self_eq_true, ↓reduceIte] at hm
    subst hm; exact hlist

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem assoc_shrReturnWands_free0_nil {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc}
    {info : InferredSigSlots}
    (binds : AeneasCallBinds T GF Eff pc ctx info) (retCur : CallBindCursor T GF Eff pc)
    (γt : LLBCThreadId) (hact : info.sig.activeRegions = [.free 0])
    (hshr : binds.shrBinds (.free 0) = []) (hcomp : binds.compoundShrBinds (.free 0) = []) :
    ⊢@{IProp GF} ShrReturnWands opaqueSpec binds retCur γt := by
  iapply (ShrReturnWands_of_noCompound (opaqueSpec := opaqueSpec) binds retCur γt (by
    intro ρ hρ; rw [hact, List.mem_singleton] at hρ; subst hρ; exact hcomp))
  rw [hact]
  iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
  rw [hshr]; iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_collectNestedOuter_nil_of_nb (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    exact assoc_collectNestedOuter_nil_of_nb ρ inner (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymTy.collectNestedOuterRegions.eq_def]
    have hem : (elems.attach.flatMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact assoc_collectNestedOuter_nil_of_nb ρ e (h ⟨e, he⟩)
    simp [hem]
termination_by τ => sizeOf τ

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_giveBackSlotTy?_none_of_nb (R : List RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false → τ.giveBackSlotTy? R = none
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ => by simp [SymTy.giveBackSlotTy?]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simp only [SymTy.giveBackSlotTy?]
    exact assoc_giveBackSlotTy?_none_of_nb R inner (by simpa [SymTy.hasBorrows] using h)
  | .array elem _, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [assoc_giveBackSlotTy?_none_of_nb R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .slice elem, h => by
    simp only [SymTy.giveBackSlotTy?]
    rw [assoc_giveBackSlotTy?_none_of_nb R elem (by simpa [SymTy.hasBorrows] using h)]; rfl
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (elems.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf elems := List.sizeOf_lt_of_mem he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf elems := List.sizeOf_lt_of_mem he
      exact assoc_giveBackSlotTy?_none_of_nb R e (h ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, hem, combineTupleBackTys]
  | .adt _ _ ts _ _, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hem : (ts.attach.filterMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf ts := List.sizeOf_lt_of_mem he
        e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf ts := List.sizeOf_lt_of_mem he
      exact assoc_giveBackSlotTy?_none_of_nb R e (h.1.2 ⟨e, he⟩)
    simp only [SymTy.giveBackSlotTy?, h.1.1, List.any_nil, hem, List.isEmpty_nil, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
termination_by τ => sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals try exact SymTy.mem_tuple_sizeOf_lt _
  all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_adt_types_sizeOf_lt _) (by omega)
  all_goals omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_slotLists_nil_of_nb (ρ : RegionVar) :
    ∀ τ : SymTy, τ.hasBorrows = false →
      τ.directMutSlotTysAt ρ = [] ∧ τ.projMutSlotTysAt ρ = [] ∧ τ.nestedMutInnerSlotsAt ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _ | .never, _
  | .traitType _ _, _ | .array _ _, _ | .slice _, _ => by
    simp [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box inner, h | .pattern inner _, h => by
    simpa [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt] using
      assoc_slotLists_nil_of_nb ρ inner (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.nestedMutInnerSlotsAt,
      List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
    refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩ <;>
    · have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      have ih := assoc_slotLists_nil_of_nb ρ e (h ⟨e, he⟩)
      first | exact ih.1 | exact ih.2.1 | exact ih.2.2
  | .adt id rs ts cs trs, h => by
    have hgb := assoc_giveBackSlotTy?_none_of_nb [ρ] (.adt id rs ts cs trs) h
    exact ⟨by rw [SymTy.directMutSlotTysAt.eq_def],
      by simp [SymTy.projMutSlotTysAt, hgb],
      by rw [SymTy.nestedMutInnerSlotsAt.eq_def]⟩
termination_by τ => sizeOf τ

/-! ### `OpaqueBorrowAdtSpec.AgreesOnId` Compositionality Helpers -/

/-- `op` agrees with `base` at `targetId` across `ownAdt?`, `ownProjSlot?`, and `popAdt?`,
    enabling seamless composition of `mkAssocEntryOpaqueBorrowAdtSpec` and
    `mkBTreeIterOpaqueBorrowAdtSpec` via `OpaqueBorrowAdtSpec.orElse`! -/
structure OpaqueBorrowAdtSpec.AgreesOnId
    (op base : OpaqueBorrowAdtSpec T GF Eff pc) (targetId : TypeDeclId) : Prop where
  own_eq : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt rs ts cs trs a_l1 mv ty_mr cur,
    op.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur =
      base.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur
  proj_eq : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt ρ rs ts cs trs τ_slot a_slot bs,
    op.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs =
      base.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs
  pop_eq : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) rs ts cs trs a_l1 cur,
    op.popAdt? ctx targetId rs ts cs trs a_l1 cur =
      base.popAdt? ctx targetId rs ts cs trs a_l1 cur

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem OpaqueBorrowAdtSpec.AgreesOnId.refl
    (base : OpaqueBorrowAdtSpec T GF Eff pc) (targetId : TypeDeclId) :
    OpaqueBorrowAdtSpec.AgreesOnId base base targetId :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem OpaqueBorrowAdtSpec.AgreesOnId.orElse_left
    {s₁ s₂ base : OpaqueBorrowAdtSpec T GF Eff pc} {targetId : TypeDeclId}
    (h1 : OpaqueBorrowAdtSpec.AgreesOnId s₁ base targetId)
    (hown_some : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt rs ts cs trs a_l1 mv ty_mr cur,
      (base.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur).isSome = true)
    (hproj_some : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt ρ rs ts cs trs τ_slot a_slot bs,
      (base.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs).isSome = true)
    (hpop_some : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) ρ ts cs trs a_l1 cur,
      ρ ≠ .erased → cur.projMutBinds ρ ≠ [] →
      (base.popAdt? ctx targetId [ρ] ts cs trs a_l1 cur).isSome = true) :
    (∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt rs ts cs trs a_l1 mv ty_mr cur,
      (OpaqueBorrowAdtSpec.orElse s₁ s₂).ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur =
        base.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur) ∧
    (∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt ρ rs ts cs trs τ_slot a_slot bs,
      (OpaqueBorrowAdtSpec.orElse s₁ s₂).ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs =
        base.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs) ∧
    (∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) ρ ts cs trs a_l1 cur,
      ρ ≠ .erased → cur.projMutBinds ρ ≠ [] →
      (OpaqueBorrowAdtSpec.orElse s₁ s₂).popAdt? ctx targetId [ρ] ts cs trs a_l1 cur =
        base.popAdt? ctx targetId [ρ] ts cs trs a_l1 cur) := by
  refine ⟨fun ctx γt rs ts cs trs a_l1 mv ty_mr cur => ?_,
          fun ctx γt ρ rs ts cs trs τ_slot a_slot bs => ?_,
          fun ctx ρ ts cs trs a_l1 cur hρ hne => ?_⟩
  · dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1.own_eq]
    have hs := hown_some ctx γt rs ts cs trs a_l1 mv ty_mr cur
    cases hb : base.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur <;> rw [hb] at hs <;> simp at hs ⊢
  · dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1.proj_eq]
    have hs := hproj_some ctx γt ρ rs ts cs trs τ_slot a_slot bs
    cases hb : base.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs <;> rw [hb] at hs <;> simp at hs ⊢
  · dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1.pop_eq]
    have hs := hpop_some ctx ρ ts cs trs a_l1 cur hρ hne
    cases hb : base.popAdt? ctx targetId [ρ] ts cs trs a_l1 cur <;> rw [hb] at hs <;> simp at hs ⊢

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem OpaqueBorrowAdtSpec.AgreesOnId.orElse_right
    {s₁ s₂ base : OpaqueBorrowAdtSpec T GF Eff pc} {targetId : TypeDeclId}
    (h1_own : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt rs ts cs trs a_l1 mv ty_mr cur,
      s₁.ownAdt? ctx γt targetId rs ts cs trs a_l1 mv ty_mr cur = none)
    (h1_proj : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) γt ρ rs ts cs trs τ_slot a_slot bs,
      s₁.ownProjSlot? ctx γt ρ targetId rs ts cs trs τ_slot a_slot bs = none)
    (h1_pop : ∀ {krate fd} (ctx : PolyTyCtx Eff krate fd) rs ts cs trs a_l1 cur,
      s₁.popAdt? ctx targetId rs ts cs trs a_l1 cur = none)
    (h2 : OpaqueBorrowAdtSpec.AgreesOnId s₂ base targetId) :
    OpaqueBorrowAdtSpec.AgreesOnId (OpaqueBorrowAdtSpec.orElse s₁ s₂) base targetId where
  own_eq _ _ _ _ _ _ _ _ _ _ := by dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1_own, h2.own_eq]
  proj_eq _ _ _ _ _ _ _ _ _ _ := by dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1_proj, h2.proj_eq]
  pop_eq _ _ _ _ _ _ _ := by dsimp only [OpaqueBorrowAdtSpec.orElse]; rw [h1_pop, h2.pop_eq]

/-! ### Ready-Made `hop_*` Discharge Lemmas for `mkAssocEntryOpaqueBorrowAdtSpec` -/

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_pop_ret
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
    (b_map : MutPlaceBind T GF Eff pc) :
    ∃ cur_rem : CallBindCursor T GF Eff pc,
      opaqueSpec.popAdt? ctx entryId [.free 0] entryTs entryCs entryTrs a_e
        { projMutBinds := fun r => if r == .free 0 then [[b_map]] else [] } = some cur_rem ∧
      (∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
        cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
        cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []) := by
  have hne : (RegionVar.free 0 == .erased) = false := by decide
  refine ⟨{ projMutBinds := fun r => if r == .free 0 then [] else if r == .free 0 then [[b_map]] else [] }, ?_, ?_⟩
  · rw [hagree.pop_eq, mkAssocEntryOpaqueBorrowAdtSpec_popAdt_self]
    unfold popOneProjMutBindGroup; simp [hne]
  · intro ρ; by_cases hρ : ρ == .free 0 <;> simp [hρ]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_own_ret
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {K V : Type} {H_map : HiTyRel T GF Eff pc}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = HashMapEntryVal K V)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (kvRel : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → K → V → Prop)
    (stepRelAll : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → Hm.HiTy → HashMapEntryVal K V → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (hdec : ∀ a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs),
      decodeEntry? ctx [.free 0] entryTs entryCs entryTrs a_e =
        some ⟨K, V, cast hEntryEq a_e, kvRel, stepRelAll⟩)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (γt : LLBCThreadId)
    (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
    (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty) (b_map : MutPlaceBind T GF Eff pc)
    (orig_hi cur_hi : H_map.HiTy) (v_map' : LLBCVal)
    (hH : b_map.H_in = H_map) (hal : b_map.place.aligned = true)
    (hvv : entryValValid mv_e ty_e b_map.place)
    (hstep : stepRelAll H_map orig_hi cur_hi (cast hEntryEq a_e)) :
    ∃ P_op cur₁,
      opaqueSpec.ownAdt? ctx γt entryId [.free 0] entryTs entryCs entryTrs a_e mv_e ty_e
        { projMutBinds := fun r => if r == .free 0 then [[b_map]] else [] } = some (P_op, cur₁) ∧
      (val_valid T pc.env mv_e ty_e ∗
        (b_map.loan ↦addr b_map.place) ∗
        H_map.ownHiPlace γt b_map.place cur_hi v_map' ∗
        PlaceInboundsFor H_map b_map.place ⊢@{IProp GF} P_op) := by
  have hne : (RegionVar.free 0 == .erased) = false := by decide
  let cur₀ : CallBindCursor T GF Eff pc :=
    { projMutBinds := fun r => if r == .free 0 then [[b_map]] else [] }
  have hpop : popOneProjMutBindGroup cur₀ (.free 0) =
      some ([b_map], { cur₀ with projMutBinds := fun r => if r == .free 0 then [] else cur₀.projMutBinds r }) := by
    unfold popOneProjMutBindGroup; simp [cur₀, hne]
  refine ⟨assocEntryHandleRel ctx γt entryId [.free 0] entryTs entryCs entryTrs
      (decodeEntry? ctx) entryValValid a_e mv_e ty_e [b_map],
    { cur₀ with projMutBinds := fun r => if r == .free 0 then [] else cur₀.projMutBinds r }, ?_, ?_⟩
  · rw [hagree.own_eq]; unfold mkAssocEntryOpaqueBorrowAdtSpec
    change (if hid : entryId = entryId then _ else none) = _
    simp only [↓reduceDIte, cast_eq]
    rw [hpop]
  · unfold assocEntryHandleRel; rw [hdec a_e]
    rcases b_map with ⟨inTy, H_in, pl, ln, tym⟩; dsimp only at hH hal hvv ⊢; subst hH
    iintro ⟨H1, H2, H3, H4⟩
    iexists v_map', orig_hi, cur_hi
    isplitr; · { ipureintro; exact ⟨hal, hvv, hstep⟩ }
    iframe H1 H2 H3 H4

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_proj
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {K V : Type} {H_map : HiTyRel T GF Eff pc}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = HashMapEntryVal K V)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (slotRelAll : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → HashMapEntryVal K V → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (hdecSlot : ∀ a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy,
      decodeSlot? ctx (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot =
        some ⟨K, V,
          cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
            (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot),
          slotRelAll⟩)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (γt : LLBCThreadId)
    (a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy)
    (b_map : MutPlaceBind T GF Eff pc) (hH : b_map.H_in = H_map) :
    ∃ P_slot,
      opaqueSpec.ownProjSlot? ctx γt (.free 0) entryId [.free 0] entryTs entryCs entryTrs
        (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot [b_map] =
        some P_slot ∧
      (P_slot ⊢@{IProp GF}
        ∃ (v_map' : LLBCVal) (final_hi : H_map.HiTy),
          ⌜b_map.place.aligned = true ∧
            slotRelAll H_map final_hi
              (cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
                (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot))⌝ ∗
          (b_map.loan ↦addr b_map.place) ∗
          H_map.ownHiPlace γt b_map.place final_hi v_map' ∗
          PlaceInboundsFor H_map b_map.place) := by
  refine ⟨assocEntryProjSlotRel ctx γt entryId _ a_slot (decodeSlot? ctx) [b_map], ?_, ?_⟩
  · rw [hagree.proj_eq, mkAssocEntryOpaqueBorrowAdtSpec_ownProjSlot_self]
  · unfold assocEntryProjSlotRel; rw [hdecSlot a_slot]
    rcases b_map with ⟨inTy, H_in, pl, ln, tym⟩; dsimp only at hH ⊢; subst hH
    iintro H; iexact H

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_pop_arg
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
    (cur : CallBindCursor T GF Eff pc) :
    opaqueSpec.popAdt? ctx entryId [.free 0] entryTs entryCs entryTrs a_e cur =
      (popOneProjMutBindGroup cur (.free 0)).map Prod.snd := by
  rw [hagree.pop_eq, mkAssocEntryOpaqueBorrowAdtSpec_popAdt_self]

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_own_arg
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {K V : Type}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = HashMapEntryVal K V)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (kvRel : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → K → V → Prop)
    (stepRelAll : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → Hm.HiTy → HashMapEntryVal K V → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (hdec : ∀ a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs),
      decodeEntry? ctx [.free 0] entryTs entryCs entryTrs a_e =
        some ⟨K, V, cast hEntryEq a_e, kvRel, stepRelAll⟩)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (γt : LLBCThreadId)
    (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
    (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty)
    (cur : CallBindCursor T GF Eff pc) :
    ∃ P_op cur₁,
      opaqueSpec.ownAdt? ctx γt entryId [.free 0] entryTs entryCs entryTrs a_e mv_e ty_e cur =
        some (P_op, cur₁) ∧
      (P_op ⊢@{IProp GF}
        ∃ (b_map : MutPlaceBind T GF Eff pc) (cur' : CallBindCursor T GF Eff pc)
          (v_map : LLBCVal) (orig_hi cur_hi : b_map.H_in.HiTy),
          ⌜popOneProjMutBindGroup cur (.free 0) = some ([b_map], cur') ∧
            b_map.place.aligned = true ∧
            entryValValid mv_e ty_e b_map.place ∧
            stepRelAll b_map.H_in orig_hi cur_hi (cast hEntryEq a_e)⌝ ∗
          val_valid T pc.env mv_e ty_e ∗
          (b_map.loan ↦addr b_map.place) ∗
          b_map.H_in.ownHiPlace γt b_map.place cur_hi v_map ∗
          PlaceInboundsFor b_map.H_in b_map.place) := by
  rw [hagree.own_eq]; unfold mkAssocEntryOpaqueBorrowAdtSpec; simp only [↓reduceDIte, cast_eq]
  cases hpop : popOneProjMutBindGroup cur (.free 0) with
  | none =>
    refine ⟨iprop(⌜False⌝), cur, rfl, ?_⟩
    iintro %hf; exact False.elim hf
  | some p =>
    rcases p with ⟨bs, cur₁⟩
    refine ⟨assocEntryHandleRel ctx γt entryId [.free 0] entryTs entryCs entryTrs
      (decodeEntry? ctx) entryValValid a_e mv_e ty_e bs, cur₁, rfl, ?_⟩
    unfold assocEntryHandleRel; rw [hdec a_e]
    rcases bs with _ | ⟨b_map, _ | _⟩
    · iintro %hf; exact False.elim hf
    · iintro ⟨%v_map, %orig_hi, %cur_hi, %⟨hal, hvv, hst⟩, H1, H2, H3, H4⟩
      iexists b_map, cur₁, v_map, orig_hi, cur_hi
      isplitr; · { ipureintro; exact ⟨rfl, hal, hvv, hst⟩ }
      iframe H1 H2 H3 H4
    · iintro %hf; exact False.elim hf

omit [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] in
theorem mkAssocEntry_hop_proj_out
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {K V : Type}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = HashMapEntryVal K V)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (slotRelAll : ∀ (Hm : HiTyRel T GF Eff pc), Hm.HiTy → HashMapEntryVal K V → Prop)
    (decodeEntry? : _) (decodeSlot? : _)
    (hdecSlot : ∀ a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy,
      decodeSlot? ctx (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot =
        some ⟨K, V,
          cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
            (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot),
          slotRelAll⟩)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hagree : OpaqueBorrowAdtSpec.AgreesOnId opaqueSpec
      (mkAssocEntryOpaqueBorrowAdtSpec entryId entryValValid decodeEntry? decodeSlot?) entryId)
    (γt : LLBCThreadId)
    (a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy)
    (b_map : MutPlaceBind T GF Eff pc)
    (v_map' : LLBCVal) (final_hi : b_map.H_in.HiTy)
    (hal : b_map.place.aligned = true)
    (hslot : slotRelAll b_map.H_in final_hi
      (cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
        (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot))) :
    ∃ P_slot,
      opaqueSpec.ownProjSlot? ctx γt (.free 0) entryId [.free 0] entryTs entryCs entryTrs
        (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot [b_map] =
        some P_slot ∧
      ((b_map.loan ↦addr b_map.place) ∗
        b_map.H_in.ownHiPlace γt b_map.place final_hi v_map' ∗
        PlaceInboundsFor b_map.H_in b_map.place ⊢@{IProp GF} P_slot) := by
  refine ⟨assocEntryProjSlotRel ctx γt entryId _ a_slot (decodeSlot? ctx) [b_map], ?_, ?_⟩
  · rw [hagree.proj_eq, mkAssocEntryOpaqueBorrowAdtSpec_ownProjSlot_self]
  · unfold assocEntryProjSlotRel; rw [hdecSlot a_slot]
    iintro ⟨H1, H2, H3⟩; iexists v_map', final_hi
    isplitr; · { ipureintro; exact ⟨hal, hslot⟩ }
    iframe H1 H2 H3

/-! ### 6.1 `Entry` Creation Engine (`#33 HashMap::entry` & `#40 BTreeMap::entry`, Mode-1 + Mode-2) -/

def assocMapEntrySig (mapTy kTy : SymTy) (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.ref (.free 0) mapTy .Mut, kTy]
  output   := .adt entryId [.free 0] entryTs entryCs entryTrs
  outlives := []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_entryAdt_hasBorrows (entryId : TypeDeclId) (ρ : RegionVar)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) :
    (SymTy.adt entryId [ρ] entryTs entryCs entryTrs).hasBorrows = true := by
  rw [SymTy.hasBorrows.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_entryAdt_giveBackSlotTy (entryId : TypeDeclId) (ρ : RegionVar)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) :
    (SymTy.adt entryId [ρ] entryTs entryCs entryTrs).giveBackSlotTy? [ρ] =
      some (SymTy.adt entryId [ρ] entryTs entryCs entryTrs).eraseSlotTy := by
  rw [SymTy.giveBackSlotTy?.eq_def, SymTy.eraseSlotTy.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_entryAdt_giveBackOrigProjTy (entryId : TypeDeclId) (ρ : RegionVar)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) :
    (SymTy.adt entryId [ρ] entryTs entryCs entryTrs).giveBackOrigProjTy? [ρ] =
      some (.adt entryId [ρ] entryTs entryCs entryTrs) := by
  rw [SymTy.giveBackOrigProjTy?.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocMapEntrySig_hasNonStaticMut (mapTy kTy : SymTy) (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) :
    (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature assocMapEntrySig
  simp only [SymFunSig.activeRegions, List.any_cons, List.any_nil, Bool.or_false]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocMapEntrySig_nestedInnerRegions {mapTy kTy : SymTy}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hnb_map : mapTy.hasBorrows = false) (hnb_k : kTy.hasBorrows = false) :
    (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, assocMapEntrySig, List.flatMap_cons, List.flatMap_nil]
  have h0 : (SymTy.ref (.free 0) mapTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [assoc_collectNestedOuter_nil_of_nb (.free 0) mapTy hnb_map, hnb_map]
  have hout : (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  simp [h0, assoc_collectNestedOuter_nil_of_nb (.free 0) kTy hnb_k, hout]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocMapEntrySig_outlivesDagOrder (mapTy kTy : SymTy) (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) :
    (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)).outlivesDagOrder =
      [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor assocMapEntrySig; rfl]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocMapEntrySig_mainInSlotTys {mapTy kTy : SymTy}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hnb_map : mapTy.hasBorrows = false) (hnb_k : kTy.hasBorrows = false) :
    mainInSlotTysAt
        (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)) (.free 0) =
      [(SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)).sig =
      assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs from rfl]
  rw [assocMapEntrySig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_map hnb_k]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil, assocMapEntrySig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; dsimp only
  rw [assoc_entryAdt_giveBackSlotTy]; rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocMapEntrySig_mainOutSlotTys {mapTy kTy : SymTy}
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hnb_map : mapTy.hasBorrows = false) (hnb_k : kTy.hasBorrows = false) :
    mainOutSlotTysAt
        (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)) (.free 0) =
      [mapTy.eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)).sig =
      assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs from rfl]
  rw [assocMapEntrySig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_map hnb_k]
  obtain ⟨hdk, hpk, _⟩ := assoc_slotLists_nil_of_nb (.free 0) kTy hnb_k
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, assocMapEntrySig, List.flatMap_cons]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp [hdk, hpk]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assoc_cast_gen_closure1_app {A_in A_out B_in B_out F_back : Type}
    (h1 : (B_in → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) = F_back)
    (h2 : F_back = (A_in → _root_.ITree.ITree (termE ⊕ₑ Eff) A_out))
    (hIn : B_in = A_in) (hOut : B_out = A_out)
    (f : B_in → _root_.ITree.ITree (termE ⊕ₑ Eff) B_out) (a : A_in) :
    (cast h2 (cast h1 f)) a =
      cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hOut) (f (cast hIn.symm a)) := by
  subst hIn; subst hOut; rw [cast_cast]; rfl

/-- Layer-2 `LFnSpec` for `Map::entry<'r0>(&'r0 mut Map, K) -> Entry<'r0, K, V, A>` (`#33` & `#40`). -/
noncomputable def assocMapEntryLFnSpec {MapL1 EntryL1 : Type}
    (H_map H_K : HiTyRel T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF) (toList : EntryL1 → MapL1)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (stepRel : H_map.HiTy → H_map.HiTy → EntryL1 → Prop)
    (p_map : MrPlace) (orig_hi : H_map.HiTy) (v_map : LLBCVal) (k_hi : H_K.HiTy)
    (t_entry :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (EntryL1 × (EntryL1 → _root_.ITree.ITree (termE ⊕ₑ Eff) MapL1)))
    (Ψ : (EntryL1 × (EntryL1 → _root_.ITree.ITree (termE ⊕ₑ Eff) MapL1)) → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ mv_k : MrValue,
      ⌜args = [(.Ptr p_map.ptr, .Ptr (.Ref .Mutable H_map.semInterp.resolvedTy.pointee)),
               (mv_k, H_K.semInterp.resolvedTy.ty)] ∧
        p_map.aligned = true⌝ ∗
      H_map.ownHiPlace γt p_map orig_hi v_map ∗
      PlaceInboundsFor H_map p_map ∗
      H_K.hiOwnVal γt k_hi mv_k ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost t_entry Ψ)
  Post γt rv := iprop(
    ∃ (ty_ret : _root_.MiniRust.Ty) (e_l1 : EntryL1) (cur_hi : H_map.HiTy) (v_map' : LLBCVal),
      ⌜entryValValid rv ty_ret p_map ∧ stepRel orig_hi cur_hi e_l1⌝ ∗
      val_valid T pc.env rv ty_ret ∗
      H_map.ownHiPlace γt p_map cur_hi v_map' ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (e_l1, fun e' => Pure.pure (toList e')))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def assocMapEntrySigITreeModel
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mapTy kTy : SymTy) (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hsig : info.sig = assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_map : mapTy.hasBorrows = false) (hnb_k : kTy.hasBorrows = false) {MapT KT EntryT : Type}
    (hMapEq : ctx.carrier mapTy = MapT) (hKEq : ctx.carrier kTy = KT)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = EntryT)
    (fEntry : MapT → KT →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT))) :
    rightProdType (info.sig.inputs.map ctx.carrier) →
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) :=
  fun a_args =>
    let entryTy := SymTy.adt entryId [.free 0] entryTs entryCs entryTrs
    let pair_in : MapT × KT :=
      cast (by
        rw [hsig]; dsimp only [assocMapEntrySig, List.map, rightProdType]
        rw [ctx.carrier_ref, hMapEq, hKEq]) a_args
    let hMapEr : ctx.carrier mapTy.eraseSlotTy = MapT :=
      (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem mapTy)).trans hMapEq
    let hEntryEr : ctx.carrier entryTy.eraseSlotTy = EntryT :=
      (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem entryTy)).trans hEntryEq
    cast (by
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).hasNonStaticMutSignature then
            ctx.carrier (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
              (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)) ctx.adtMap
          else ctx.carrier (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).output)
      rw [assocMapEntrySig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [assocMapEntrySig_outlivesDagOrder]; dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)).sig.nestedInnerRegions = [] from
        assocMapEntrySig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_map hnb_k]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [assocMapEntrySig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k,
        assocMapEntrySig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k]
      dsimp only [assocMapEntrySig, rightProdType]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ctx.carrier entryTy ×
           (ctx.carrier entryTy.eraseSlotTy →
             _root_.ITree.ITree (termE ⊕ₑ Eff) (ctx.carrier mapTy.eraseSlotTy)))
      rw [hEntryEq, hEntryEr, hMapEr]) (fEntry pair_in.1 pair_in.2)

/-- Core `aeneasSigFnSpec` soundness engine for `Map::entry(&'r0 mut Map, K) -> Entry<'r0, ...>`,
    covering BOTH Mode-1 (`aeneasPolyFnSpec`) and Mode-2 (`aeneasMode2FnSpec`)! -/
theorem assocMapEntry_aeneasSigFnSpec_of_core
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots) (mapTy kTy : SymTy) (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (hsig : info.sig = assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)
    (hinfo_eq : info = inferSigSlots info.sig)
    (hnb_map : mapTy.hasBorrows = false) (hnb_k : kTy.hasBorrows = false) {MapT KT EntryT : Type}
    (hMapEq : ctx.carrier mapTy = MapT) (hKEq : ctx.carrier kTy = KT)
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = EntryT)
    (toList : EntryT → MapT)
    (fEntry : MapT → KT →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT)))
    {H_map H_K : HiTyRel T GF Eff pc} (hres_map : env.resolve? mapTy = some H_map)
    (hres_K : env.resolve? kTy = some H_K) (her_map : SymEraseCompat env ctx bridge mapTy H_map)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (stepRel : H_map.HiTy → H_map.HiTy → EntryT → Prop) (slotRel : H_map.HiTy → EntryT → Prop)
    (hSlotToMap : ∀ (e_f : EntryT) (final_hi : H_map.HiTy),
      slotRel final_hi e_f →
      bridge.rel mapTy H_map hres_map (cast hMapEq.symm (toList e_f)) final_hi)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hop_pop_ret : ∀ (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
        (b_map : MutPlaceBind T GF Eff pc),
      ∃ cur_rem : CallBindCursor T GF Eff pc,
        opaqueSpec.popAdt? ctx entryId [.free 0] entryTs entryCs entryTrs a_e
          { projMutBinds := fun r => if r == .free 0 then [[b_map]] else [] } = some cur_rem ∧
        (∀ ρ, cur_rem.mutBinds ρ = [] ∧ cur_rem.nestedMutBinds ρ = [] ∧
          cur_rem.shrBinds ρ = [] ∧ cur_rem.compoundShrBinds ρ = [] ∧
          cur_rem.projMutBinds ρ = [] ∧ cur_rem.nestedProjMutBinds ρ = []))
    (hop_own_ret : ∀ (γt : LLBCThreadId)
        (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
        (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty) (b_map : MutPlaceBind T GF Eff pc)
        (orig_hi cur_hi : H_map.HiTy) (v_map' : LLBCVal),
      b_map.H_in = H_map →
      b_map.place.aligned = true →
      entryValValid mv_e ty_e b_map.place →
      stepRel orig_hi cur_hi (cast hEntryEq a_e) →
      ∃ P_op cur₁,
        opaqueSpec.ownAdt? ctx γt entryId [.free 0] entryTs entryCs entryTrs a_e mv_e ty_e
          { projMutBinds := fun r => if r == .free 0 then [[b_map]] else [] } = some (P_op, cur₁) ∧
        (val_valid T pc.env mv_e ty_e ∗
          (b_map.loan ↦addr b_map.place) ∗
          H_map.ownHiPlace γt b_map.place cur_hi v_map' ∗
          PlaceInboundsFor H_map b_map.place ⊢@{IProp GF} P_op))
    (hop_proj : ∀ (γt : LLBCThreadId)
        (a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy)
        (b_map : MutPlaceBind T GF Eff pc),
      b_map.H_in = H_map →
      ∃ P_slot,
        opaqueSpec.ownProjSlot? ctx γt (.free 0) entryId [.free 0] entryTs entryCs entryTrs
          (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot [b_map] =
          some P_slot ∧
        (P_slot ⊢@{IProp GF}
          ∃ (v_map' : LLBCVal) (final_hi : H_map.HiTy),
            ⌜b_map.place.aligned = true ∧
              slotRel final_hi
                (cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
                  (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot))⌝ ∗
            (b_map.loan ↦addr b_map.place) ∗
            H_map.ownHiPlace γt b_map.place final_hi v_map' ∗
            PlaceInboundsFor H_map b_map.place))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function) :
    (∀ (p_map : MrPlace) (m_l1 : MapT) (k_l1 : KT)
        (orig_hi : H_map.HiTy) (v_map : LLBCVal) (k_hi : H_K.HiTy)
        (_ : bridge.rel mapTy H_map hres_map (cast hMapEq.symm m_l1) orig_hi)
        (_ : bridge.rel kTy H_K hres_K (cast hKEq.symm k_l1) k_hi)
        (Ψ : (EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT)) → IProp GF),
      lfn_wp pc TermPost func
        (assocMapEntryLFnSpec H_map H_K MSpecs TermPost toList entryValValid stepRel
          p_map orig_hi v_map k_hi (fEntry m_l1 k_l1) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (assocMapEntrySigITreeModel ctx info mapTy kTy entryId entryTs entryCs entryTrs
            hsig hinfo_eq hnb_map hnb_k hMapEq hKEq hEntryEq fEntry)
          binds opaqueSpec) := by
  let entryTy := SymTy.adt entryId [.free 0] entryTs entryCs entryTrs
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact assocMapEntrySig_hasNonStaticMut mapTy kTy entryId entryTs entryCs entryTrs
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact assocMapEntrySig_outlivesDagOrder mapTy kTy entryId entryTs entryCs entryTrs
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]
    change (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs).nestedInnerRegions.contains (.free 0) = false
    rw [assocMapEntrySig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_map hnb_k]; rfl
  have hsigIn : info.sig.inputs = [.ref (.free 0) mapTy .Mut, kTy] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = entryTy := by rw [hsig]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  unfold lfn_wp live_fn_wp; iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_2 env ctx bridge opaqueSpec binds γt args
      (.ref (.free 0) mapTy .Mut) kTy hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %mv1, %ty1, %hargs_eq, %hpop_ok, Hhd, Htl⟩
  subst hargs_eq
  cases hpop : popCallMutBind false binds.toCursor (.free 0) with
  | mk ob cur₁ =>
    cases ob with
    | none =>
      icases (mem_ownCallValCore_ref_mut_none_false env ctx bridge opaqueSpec
          γt (.free 0) mapTy _ mv0 ty0 binds.toCursor cur₁ hne0 hnb_map hpop) $$ Hhd with %hf
      exact False.elim hf
    | some b =>
      icases (mem_ownCallValCore_ref_mut_elim env ctx bridge opaqueSpec
          γt (.free 0) mapTy _ mv0 ty0 binds.toCursor cur₁ b hne0 hnb_map hpop hres_map) $$ Hhd with
        ⟨%v_b, %orig_hi, %⟨hmv0, hty0, hal_b, her_b, hb_nb, hH_b, hrel_m⟩, #Haddr_b, Hown_b, #Hinb_b⟩
      subst hmv0; subst hty0
      let p_raw : ctx.carrier (.ref (.free 0) mapTy .Mut) × ctx.carrier kTy :=
        cast (by rw [hsigIn]; rfl) binds.a_args
      have hstep1 :
          popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) mapTy .Mut)
            p_raw.1 binds.toCursor = (true, cur₁) := by
        rw [popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_map, hpop]
      have hstep2 :
          popCallValBindsVal ctx opaqueSpec γt false kTy p_raw.2 cur₁ = (true, cur₁) := by
        rw [popCallValBindsVal.eq_def]; simp [hnb_k]
      rw [hstep1] at hpop_ok; rw [hstep2] at hpop_ok
      obtain ⟨_, _, hrem⟩ := hpop_ok
      have Htl_eq :
          ownCallValCore env ctx bridge opaqueSpec γt 32 false kTy p_raw.2 mv1 ty1
            (popCallValBindsVal ctx opaqueSpec γt false (.ref (.free 0) mapTy .Mut)
              p_raw.1 binds.toCursor).2 =
          OwnBorrowFreeArg env ctx bridge γt kTy p_raw.2 mv1 ty1 := by
        rw [hstep1]; exact mem_ownCallValCore_borrowFree _ _ _ _ _ _ _ _ _ _ _ hnb_k
      irevert Htl; rw [Htl_eq]; iintro Htl
      icases (mem_ownBorrowFreeArg_elim env ctx bridge γt kTy p_raw.2 mv1 ty1 hres_K) $$ Htl with
        ⟨%k_hi, %⟨hty1, hrel_k⟩, Hown_k⟩
      subst hty1
      obtain ⟨hshr_eq, hcomp_eq, hmut_eq, hnest_eq, hproj_eq, hnest_proj_eq⟩ :=
        assoc_drain_mutBind_free0 binds hpop hrem
      let pair_in : MapT × KT :=
        cast (by
          rw [hsig]; dsimp only [assocMapEntrySig, List.map, rightProdType]
          rw [ctx.carrier_ref, hMapEq, hKEq]) binds.a_args
      have hpair_eq :
          cast hMapEq.symm pair_in.1 = cast (ctx.carrier_ref (.free 0) mapTy .Mut) p_raw.1 ∧
          cast hKEq.symm pair_in.2 = p_raw.2 := by
        have hP1 : rightProdType (info.sig.inputs.map ctx.carrier) = (MapT × KT) := by
          rw [hsig]; dsimp only [assocMapEntrySig, List.map, rightProdType]
          rw [ctx.carrier_ref, hMapEq, hKEq]
        have hP2 : rightProdType (info.sig.inputs.map ctx.carrier) =
            (ctx.carrier (.ref (.free 0) mapTy .Mut) × ctx.carrier kTy) := by rw [hsigIn]; rfl
        have hB : MapT = ctx.carrier (.ref (.free 0) mapTy .Mut) := by
          rw [ctx.carrier_ref]; exact hMapEq.symm
        obtain ⟨c1, c2⟩ := mem_cast_prod_compat hP1 hP2 hB hKEq.symm binds.a_args
        constructor
        · apply eq_of_heq
          exact (cast_heq hMapEq.symm _).trans ((cast_heq hB _).symm.trans
            ((heq_of_eq c1).trans (cast_heq _ _).symm))
        · exact c2
      have hrel_m1 : bridge.rel mapTy H_map hres_map (cast hMapEq.symm pair_in.1) orig_hi := by
        rw [hpair_eq.1]; exact hrel_m
      have hrel_k1 : bridge.rel kTy H_K hres_K (cast hKEq.symm pair_in.2) k_hi := by
        rw [hpair_eq.2]; exact hrel_k
      have hMapEr : ctx.carrier mapTy.eraseSlotTy = MapT :=
        (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem mapTy)).trans hMapEq
      have hEntryEr : ctx.carrier entryTy.eraseSlotTy = EntryT :=
        (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem entryTy)).trans hEntryEq
      have h_bk_eq :
          (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT) =
          BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap := by
        rw [hinfo_eq, show info.sig = assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs from hsig]
        dsimp only [BackClosureTuple]; rw [assocMapEntrySig_outlivesDagOrder]
        dsimp only [List.map, rightProdType, BackRegionClosure]
        rw [show (inferSigSlots (assocMapEntrySig mapTy kTy entryId entryTs entryCs entryTrs)).sig.nestedInnerRegions = [] from
          assocMapEntrySig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_map hnb_k]
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
        rw [assocMapEntrySig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k,
          assocMapEntrySig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k]
        dsimp only [List.map, rightProdType]
        change (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT) =
          (ctx.carrier entryTy.eraseSlotTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (ctx.carrier mapTy.eraseSlotTy))
        rw [hEntryEr, hMapEr]
      have h_out_sig_eq : EntryT = ctx.carrier info.sig.output := by rw [hsigOut]; exact hEntryEq.symm
      have h_res_ty :
          (EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT)) =
          (if info.sig.hasNonStaticMutSignature then
            ctx.carrier info.sig.output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
          else ctx.carrier info.sig.output) := by
        rw [h_bk_eq, h_out_sig_eq]; simp [hmut_true]
      let Ψ_out : (EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT)) → IProp GF :=
        fun p => binds.Ψ (cast h_res_ty p)
      have hwp_eq :
          wpWith (MSpecs γt) ⊤ TermPost
            (assocMapEntrySigITreeModel ctx info mapTy kTy entryId entryTs entryCs entryTrs
              hsig hinfo_eq hnb_map hnb_k hMapEq hKEq hEntryEq fEntry binds.a_args) binds.Ψ =
          wpWith (MSpecs γt) ⊤ TermPost (fEntry pair_in.1 pair_in.2) Ψ_out := by
        unfold assocMapEntrySigITreeModel; dsimp only
        exact assoc_wpWith_cast_eq2 _ h_res_ty (fEntry pair_in.1 pair_in.2) binds.Ψ
      irevert Hwp; rw [hwp_eq]; iintro Hwp
      ihave Hfn := Hcore $$ %b.place %pair_in.1 %pair_in.2 %orig_hi %v_b %k_hi %hrel_m1 %hrel_k1 %Ψ_out
      iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
        %callee_fr %ret_ptr %arg_ptrs
        %([(.Ptr b.place.ptr, .Ptr (.Ref .Mutable H_map.semInterp.resolvedTy.pointee)),
           (mv1, H_K.semInterp.resolvedTy.ty)])
        %callee_ret_ty [] [Hown_b Hown_k Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
      · ipureintro; exact hp
      · isplitr [Hpool]
        · unfold assocMapEntryLFnSpec; iexists mv1
          isplitr; · ipureintro; exact ⟨rfl, hal_b⟩
          iframe Hown_b Hinb_b Hown_k Hpool_u Hwp
        · iexact Hpool
      · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
        iunfold assocMapEntryLFnSpec at Hpost
        icases Hpost with ⟨%ty_ret, %e_l1, %cur_hi, %v_map', %⟨hval_ok, hstep_ok⟩, #Hvv_ret, Hown_cur, Hpool_u', Hψ⟩
        let retCur : CallBindCursor T GF Eff pc :=
          { projMutBinds := fun r => if r == .free 0 then [[b]] else [] }
        let res_pair : EntryT × (EntryT → _root_.ITree.ITree (termE ⊕ₑ Eff) MapT) :=
          (e_l1, fun e' => Pure.pure (toList e'))
        iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_cur Hpool'] Hpts
        · ipureintro; exact hjmp
        · isplitr [Hpool']
          · iunfold aeneasSigFnSpec
            iexists (cast h_res_ty res_pair), retCur, ({} : DagWirePreds T GF Eff pc ctx)
            isplitl [Hψ]; · iexact Hψ
            isplitl [Hpool_u']; · iexact Hpool_u'
            have hres_cast :
                cast h_res_ty res_pair =
                cast (by simp [hmut_true])
                  (cast h_out_sig_eq e_l1, cast h_bk_eq (fun e' => Pure.pure (toList e'))) :=
              assoc_cast_prod_pair_eq h_out_sig_eq h_bk_eq (by simp [hmut_true]) h_res_ty
                e_l1 (fun e' => Pure.pure (toList e'))
            rw [hres_cast, ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
            isplitl [Hown_cur]
            · let a_e : ctx.carrier entryTy := cast hEntryEq.symm e_l1
              have ha_ret_eq : cast (by rw [hsigOut]) (cast h_out_sig_eq e_l1) = a_e := by
                dsimp only [a_e]; rw [cast_cast]
              have hhb_e : entryTy.hasBorrows = true :=
                assoc_entryAdt_hasBorrows entryId (.free 0) entryTs entryCs entryTrs
              obtain ⟨cur_rem, hpop_e, hrem_e⟩ := hop_pop_ret a_e b
              obtain ⟨P_op, cur_o, hown_e, hP_intro⟩ :=
                hop_own_ret γt a_e rv ty_ret b orig_hi cur_hi v_map' hH_b hal_b hval_ok
                  (by dsimp only [a_e]; rw [cast_cast, cast_eq]; exact hstep_ok)
              unfold OwnCallRet; rw [assoc_popCallValBindsVal_heq ctx opaqueSpec γt retCur hsigOut
                ((cast_heq _ _).symm.trans (heq_of_eq ha_ret_eq))]
              have hpop_top :
                  popCallValBindsVal ctx opaqueSpec γt false entryTy a_e retCur = (true, cur_rem) := by
                rw [popCallValBindsVal.eq_def]
                simp only [hhb_e, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                dsimp only [entryTy] at hpop_e ⊢; rw [hpop_e]
              rw [hpop_top]; dsimp only
              iexists ty_ret
              isplitr; · ipureintro; exact ⟨rfl, hrem_e⟩
              rw [assoc_ownCallValCore_heq env ctx bridge opaqueSpec γt rv ty_ret retCur hsigOut
                ((cast_heq _ _).symm.trans (heq_of_eq ha_ret_eq)), ownCallValCore.eq_def]
              simp only [hhb_e, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              dsimp only [entryTy] at hown_e ⊢; rw [hown_e]
              iapply hP_intro; iframe Hvv_ret Haddr_b Hown_cur Hinb_b
            isplitr
            · unfold BackTupleSpec; rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
              unfold MainBackClosureSpec; iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hslot_in Hwp_back
              have hmi : mainInSlotTysAt info (.free 0) = [entryTy.eraseSlotTy] := by
                rw [hinfo_eq, hsig]
                exact assocMapEntrySig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k
              have hmo : mainOutSlotTysAt info (.free 0) = [mapTy.eraseSlotTy] := by
                rw [hinfo_eq, hsig]
                exact assocMapEntrySig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_map hnb_k
              let a_slot : ctx.carrier entryTy.eraseSlotTy :=
                cast (by rw [hmi]; simp [rightProdType]) a_in'
              have ha_in_eq : a_in' = cast (by rw [hmi]; simp [rightProdType]) a_slot := by
                dsimp only [a_slot]; rw [cast_cast, cast_eq]
              have hunp_in : unpackRightProd ctx (mainInSlotTysAt info (.free 0)) a_in' =
                  [⟨entryTy.eraseSlotTy, a_slot⟩] := by
                rw [ha_in_eq]; exact mem_unpackRightProd_singleton_cast ctx hmi a_slot
              have h_inDir0 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 0 := by
                rw [hsigOut, SymTy.directMutSlotTysAt.eq_def]; rfl
              have h_inProj1 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 1 := by
                rw [hsigOut, SymTy.projMutSlotTysAt.eq_def]; dsimp only [entryTy]
                rw [assoc_entryAdt_giveBackSlotTy]; rfl
              have h_inProjOrig : info.sig.output.projMutOrigAdtTysAt (.free 0) = [entryTy] := by
                rw [hsigOut, SymTy.projMutOrigAdtTysAt.eq_def]; dsimp only [entryTy]
                rw [assoc_entryAdt_giveBackSlotTy]; rfl
              have h_inNest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                  info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
                rw [hno_ni]; rfl
              have h_inNestOrig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                  info.sig.output.nestedMutOrigInnerTysAt (.free 0) else []) = [] := by
                rw [hno_ni]; rfl
              obtain ⟨P_slot, hproj_slot, hP_slot_elim⟩ := hop_proj γt a_slot b hH_b
              have hret_mut : retCur.mutBinds (.free 0) = [] := rfl
              have hret_proj : retCur.projMutBinds (.free 0) = [[b]] := by simp [retCur]
              have hret_nest : retCur.nestedMutBinds (.free 0) = [] := rfl
              have hret_nproj : retCur.nestedProjMutBinds (.free 0) = [] := rfl
              iunfold OwnMainSlotTuple at Hslot_in; irevert Hslot_in
              rw [hunp_in, h_inDir0, h_inProj1, h_inNest0, h_inProjOrig, h_inNestOrig,
                hret_mut, hret_proj, hret_nest, hret_nproj]
              simp only [List.take_zero, List.drop_zero, List.take_succ_cons,
                List.drop_succ_cons, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
              dsimp only [entryTy] at hproj_slot ⊢; rw [hproj_slot]; iintro ⟨_, ⟨HPslot, _⟩, _, _⟩
              icases hP_slot_elim $$ HPslot with ⟨%v_map_f, %final_hi, %⟨_, hslot_rel⟩, Haddr_f, Hown_f, Hinb_f⟩
              let e_final : EntryT := cast hEntryEq
                (cast (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem entryTy)) a_slot)
              have hrel_final : bridge.rel mapTy H_map hres_map (cast hMapEq.symm (toList e_final)) final_hi :=
                hSlotToMap e_final final_hi hslot_rel
              let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier) :=
                cast (by rw [hmo]; simp [rightProdType]) (cast hMapEr.symm (toList e_final))
              have h_f2_ty :
                  BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap =
                  (rightProdType ((mainInSlotTysAt info (.free 0)).map ctx.carrier) →
                    _root_.ITree.ITree (termE ⊕ₑ Eff)
                      (rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier))) := by
                dsimp only [BackClosureTuple]
                rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
                simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
              have hIn_eq : EntryT = rightProdType ((mainInSlotTysAt info (.free 0)).map ctx.carrier) := by
                rw [hmi]; simp [rightProdType]; exact hEntryEr.symm
              have hOut_eq : MapT = rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier) := by
                rw [hmo]; simp [rightProdType]; exact hMapEr.symm
              have hcl_eq := assoc_cast_gen_closure1_app (Eff := Eff)
                h_bk_eq h_f2_ty hIn_eq hOut_eq (fun e' => Pure.pure (toList e')) a_in'
              have he_in_eq : cast hIn_eq.symm a_in' = e_final := by
                dsimp only [e_final, a_slot]; apply eq_of_heq
                exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans
                  ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
              have hcl_pure :
                  (cast h_f2_ty (cast h_bk_eq (fun e' => (Pure.pure (toList e') :
                      _root_.ITree.ITree (termE ⊕ₑ Eff) MapT)))) a_in' =
                  Pure.pure a_out := by
                rw [hcl_eq, he_in_eq]
                have hpc : ∀ {X Y : Type} (hXY : X = Y) (x : X),
                    cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hXY)
                      (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) X) =
                    Pure.pure (cast hXY x) := by
                  intro X Y hXY x; subst hXY; rfl
                rw [hpc hOut_eq (toList e_final)]; congr 1; dsimp only [a_out]; rw [cast_cast]
              irevert Hwp_back; rw [hcl_pure, wpWith_pure]; iintro Hψ_b
              imod Hψ_b with Hψ_b; imodintro
              iexists a_out
              isplitl [Hpool_b]; · iexact Hpool_b
              isplitr [Hψ_b]
              · have hunp_out :
                    unpackRightProd ctx (mainOutSlotTysAt info (.free 0)) a_out =
                    [⟨mapTy.eraseSlotTy, cast hMapEr.symm (toList e_final)⟩] :=
                  mem_unpackRightProd_singleton_cast ctx hmo (cast hMapEr.symm (toList e_final))
                have h_dir1 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 1 := by
                  obtain ⟨hdk, _, _⟩ := assoc_slotLists_nil_of_nb (.free 0) kTy hnb_k
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, hdk, List.append_nil]
                  rw [SymTy.directMutSlotTysAt.eq_def]; simp
                have h_proj0 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 0 := by
                  obtain ⟨_, hpk, _⟩ := assoc_slotLists_nil_of_nb (.free 0) kTy hnb_k
                  rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, hpk, List.append_nil]
                  rw [SymTy.projMutSlotTysAt.eq_def]; simp
                have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
                  rw [hno_ni]; rfl
                have h_proj_orig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [] :=
                  mem_projMutOrigAdtTysAt_flatMap_nil h_proj0
                have h_nest_orig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                    info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
                  rw [hno_ni]; rfl
                rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, hunp_out]
                iapply (ownMainSlotTuple_direct_singleton_mpr env ctx bridge opaqueSpec
                  γt (.free 0) _ _ _ _ _ h_dir1 h_proj0 h_nest0 h_proj_orig h_nest_orig b mapTy.eraseSlotTy
                  (cast hMapEr.symm (toList e_final)))
                have h_er_cast_eq :
                    cast hMapEr.symm (toList e_final) =
                    cast (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem mapTy)).symm
                      (cast hMapEq.symm (toList e_final)) := by
                  rw [cast_cast]
                rw [h_er_cast_eq]
                iapply (ownMutBindPlace_restore_eraseCompat env ctx bridge γt mapTy H_map
                  hres_map her_map b her_b hb_nb hal_b v_map_f
                  (cast hMapEq.symm (toList e_final)) final_hi hrel_final)
                iframe Haddr_f Hown_f Hinb_f
              · iexact Hψ_b
            · iapply (assoc_shrReturnWands_free0_nil binds retCur γt hact hshr_eq hcomp_eq)
          · iexact Hpool'

/-! ### 6.2 `Entry::or_default` Engine (`#34 hash_map::Entry::or_default` & `#41 btree_map::Entry::or_default`) -/

def assocEntryOrDefaultSig (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (vTy : SymTy) : SymFunSig where
  regions  := [.free 0]
  inputs   := [.adt entryId [.free 0] entryTs entryCs entryTrs]
  output   := .ref (.free 0) vTy .Mut
  outlives := []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocEntryOrDefaultSig_hasNonStaticMut (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) (vTy : SymTy) :
    (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).hasNonStaticMutSignature = true := by
  unfold SymFunSig.hasNonStaticMutSignature assocEntryOrDefaultSig; simp only [SymFunSig.activeRegions]
  rw [SymTy.hasMutBorrowIn.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocEntryOrDefaultSig_nestedInnerRegions (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    {vTy : SymTy} (hnb_v : vTy.hasBorrows = false) :
    (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).nestedInnerRegions = [] := by
  unfold SymFunSig.nestedInnerRegions SymFunSig.isNestedInnerRegion SymFunSig.outerRegionsOfInner
  rw [show (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).activeRegions = [.free 0] from rfl]
  simp only [List.filter_cons, List.filter_nil, assocEntryOrDefaultSig, List.flatMap_cons, List.flatMap_nil]
  have hin : (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
  have hout : (SymTy.ref (.free 0) vTy .Mut).collectNestedOuterRegions (.free 0) = [] := by
    rw [SymTy.collectNestedOuterRegions.eq_def]
    simp [assoc_collectNestedOuter_nil_of_nb (.free 0) vTy hnb_v, hnb_v]
  simp [hin, hout]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocEntryOrDefaultSig_outlivesDagOrder (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef) (vTy : SymTy) :
    (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)).outlivesDagOrder =
      [.free 0] := by
  dsimp only [inferSigSlots, outlivesDagOrder]
  rw [show (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).activeRegions = [.free 0] from rfl]
  rw [show outlivesChildrenFor (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy) = fun _ => [] from by
    funext r; unfold outlivesChildrenFor assocEntryOrDefaultSig; rfl]
  rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocEntryOrDefaultSig_mainInSlotTys (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    {vTy : SymTy} (hnb_v : vTy.hasBorrows = false) :
    mainInSlotTysAt
        (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)) (.free 0) =
      [vTy.eraseSlotTy] := by
  unfold mainInSlotTysAt SymTy.mutBorrowSlotTysAt outlInSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)).sig =
      assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy from rfl]
  rw [assocEntryOrDefaultSig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_v]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    assocEntryOrDefaultSig]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
theorem assocEntryOrDefaultSig_mainOutSlotTys (entryId : TypeDeclId)
    (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    {vTy : SymTy} (hnb_v : vTy.hasBorrows = false) :
    mainOutSlotTysAt
        (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)) (.free 0) =
      [(SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy] := by
  unfold mainOutSlotTysAt SymFunSig.backOutSlotTysAt outerChildSlotTysAt outlivesChildrenFor
  rw [show (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)).sig =
      assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy from rfl]
  rw [assocEntryOrDefaultSig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_v]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
    List.append_nil, assocEntryOrDefaultSig, List.flatMap_cons, List.flatMap_nil]
  rw [SymTy.directMutSlotTysAt.eq_def, SymTy.projMutSlotTysAt.eq_def]; dsimp only
  rw [assoc_entryAdt_giveBackSlotTy]; rfl

/-- Layer-2 `LFnSpec` for `Entry::or_default<'r0>(Entry<'r0, K, V, A>) -> &'r0 mut V` (`#34` & `#41`). -/
noncomputable def assocEntryOrDefaultLFnSpec {EntryL1 VL1 : Type}
    (H_map H_V : HiTyRel T GF Eff pc) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (TermPost : TerminationInfo → IProp GF)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (stepRel : H_map.HiTy → H_map.HiTy → EntryL1 → Prop) (slotRel : H_map.HiTy → EntryL1 → Prop)
    (relV : VL1 → H_V.HiTy → Prop)
    (e_l1 : EntryL1) (p_map : MrPlace) (orig_hi cur_hi : H_map.HiTy) (v_map : LLBCVal)
    (t_or_def :
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (VL1 × (VL1 → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryL1)))
    (Ψ : (VL1 × (VL1 → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryL1)) → IProp GF) : LFnSpec GF where
  Pre γt args := iprop(
    ∃ (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty),
      ⌜args = [(mv_e, ty_e)] ∧ p_map.aligned = true ∧
        entryValValid mv_e ty_e p_map ∧ stepRel orig_hi cur_hi e_l1⌝ ∗
      val_valid T pc.env mv_e ty_e ∗
      H_map.ownHiPlace γt p_map cur_hi v_map ∗
      PlaceInboundsFor H_map p_map ∗
      NaPool γt (↑unsyncN) ∗
      wpWith (MSpecs γt) ⊤ TermPost t_or_def Ψ)
  Post γt rv := iprop(
    ∃ (p_val : MrPlace) (v0_l1 : VL1) (mkFinal : VL1 → EntryL1)
      (v0_hi : H_V.HiTy) (vv : LLBCVal),
      ⌜rv = .Ptr p_val.ptr ∧ p_val.aligned = true ∧ relV v0_l1 v0_hi⌝ ∗
      H_V.ownHiPlace γt p_val v0_hi vv ∗
      PlaceInboundsFor H_V p_val ∗
      (∀ (v_new_l1 : VL1) (v_new_hi : H_V.HiTy) (vv' : LLBCVal),
        ⌜relV v_new_l1 v_new_hi⌝ -∗
        H_V.ownHiPlace γt p_val v_new_hi vv' -∗
        ∃ (final_hi : H_map.HiTy) (v_map' : LLBCVal),
          ⌜slotRel final_hi (mkFinal v_new_l1)⌝ ∗
          H_map.ownHiPlace γt p_map final_hi v_map') ∗
      NaPool γt (↑unsyncN) ∗
      Ψ (v0_l1, fun v' => Pure.pure (mkFinal v')))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
noncomputable def assocEntryOrDefaultSigITreeModel
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (vTy : SymTy) (hsig : info.sig = assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)
    (hinfo_eq : info = inferSigSlots info.sig) (hnb_v : vTy.hasBorrows = false) {EntryT VT : Type}
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = EntryT)
    (hVEq : ctx.carrier vTy = VT)
    (fOrDef : EntryT →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT))) :
    rightProdType (info.sig.inputs.map ctx.carrier) →
    _root_.ITree.ITree (termE ⊕ₑ Eff)
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) :=
  fun a_args =>
    let entryTy := SymTy.adt entryId [.free 0] entryTs entryCs entryTrs
    let e_in : EntryT :=
      cast (by rw [hsig]; dsimp only [assocEntryOrDefaultSig, List.map, rightProdType]; exact hEntryEq) a_args
    let hVEr : ctx.carrier vTy.eraseSlotTy = VT :=
      (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem vTy)).trans hVEq
    let hEntryEr : ctx.carrier entryTy.eraseSlotTy = EntryT :=
      (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem entryTy)).trans hEntryEq
    cast (by
      rw [hinfo_eq, hsig]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).hasNonStaticMutSignature then
            ctx.carrier (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).output ×
            BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts
              (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)) ctx.adtMap
          else ctx.carrier (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).output)
      rw [assocEntryOrDefaultSig_hasNonStaticMut]; dsimp only [↓reduceIte, BackClosureTuple]
      rw [assocEntryOrDefaultSig_outlivesDagOrder]
      dsimp only [List.map, rightProdType, BackRegionClosure]
      rw [show (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)).sig.nestedInnerRegions = [] from
        assocEntryOrDefaultSig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_v]
      simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
      rw [assocEntryOrDefaultSig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_v,
        assocEntryOrDefaultSig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_v]
      dsimp only [assocEntryOrDefaultSig, rightProdType]
      change _root_.ITree.ITree (termE ⊕ₑ Eff) _ =
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (ctx.carrier (.ref (.free 0) vTy .Mut) ×
           (ctx.carrier vTy.eraseSlotTy →
             _root_.ITree.ITree (termE ⊕ₑ Eff) (ctx.carrier entryTy.eraseSlotTy)))
      rw [ctx.carrier_ref, hVEq, hVEr, hEntryEr]) (fOrDef e_in)

/-- Core `aeneasSigFnSpec` soundness engine for `Entry::or_default(Entry<'r0, ...>) -> &'r0 mut V`,
    covering BOTH Mode-1 (`aeneasPolyFnSpec`) and Mode-2 (`aeneasMode2FnSpec`)! -/
theorem assocEntryOrDefault_aeneasSigFnSpec_of_core
    {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (info : InferredSigSlots)
    (entryId : TypeDeclId) (entryTs : List SymTy) (entryCs : List Int) (entryTrs : List SymTraitRef)
    (vTy : SymTy) (hsig : info.sig = assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)
    (hinfo_eq : info = inferSigSlots info.sig) (hnb_v : vTy.hasBorrows = false) {EntryT VT : Type}
    (hEntryEq : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs) = EntryT)
    (hVEq : ctx.carrier vTy = VT)
    (fOrDef : EntryT →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT)))
    {H_V : HiTyRel T GF Eff pc} (hres_V : env.resolve? vTy = some H_V)
    (entryValValid : MrValue → _root_.MiniRust.Ty → MrPlace → Prop)
    (stepRel : ∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → H_map.HiTy → EntryT → Prop)
    (slotRel : ∀ (H_map : HiTyRel T GF Eff pc), H_map.HiTy → EntryT → Prop)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (hop_pop_arg : ∀ (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
        (cur : CallBindCursor T GF Eff pc),
      opaqueSpec.popAdt? ctx entryId [.free 0] entryTs entryCs entryTrs a_e cur =
        (popOneProjMutBindGroup cur (.free 0)).map Prod.snd)
    (hop_own_arg : ∀ (γt : LLBCThreadId)
        (a_e : ctx.carrier (.adt entryId [.free 0] entryTs entryCs entryTrs))
        (mv_e : MrValue) (ty_e : _root_.MiniRust.Ty)
        (cur : CallBindCursor T GF Eff pc),
      ∃ P_op cur₁,
        opaqueSpec.ownAdt? ctx γt entryId [.free 0] entryTs entryCs entryTrs a_e mv_e ty_e cur =
          some (P_op, cur₁) ∧
        (P_op ⊢@{IProp GF}
          ∃ (b_map : MutPlaceBind T GF Eff pc) (cur' : CallBindCursor T GF Eff pc)
            (v_map : LLBCVal) (orig_hi cur_hi : b_map.H_in.HiTy),
            ⌜popOneProjMutBindGroup cur (.free 0) = some ([b_map], cur') ∧
              b_map.place.aligned = true ∧
              entryValValid mv_e ty_e b_map.place ∧
              stepRel b_map.H_in orig_hi cur_hi (cast hEntryEq a_e)⌝ ∗
            val_valid T pc.env mv_e ty_e ∗
            (b_map.loan ↦addr b_map.place) ∗
            b_map.H_in.ownHiPlace γt b_map.place cur_hi v_map ∗
            PlaceInboundsFor b_map.H_in b_map.place))
    (hop_proj_out : ∀ (γt : LLBCThreadId)
        (a_slot : ctx.carrier (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy)
        (b_map : MutPlaceBind T GF Eff pc)
        (v_map' : LLBCVal) (final_hi : b_map.H_in.HiTy),
      b_map.place.aligned = true →
      slotRel b_map.H_in final_hi
        (cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
          (sio_symTy_eraseSlotTy_idem (.adt entryId [.free 0] entryTs entryCs entryTrs))) a_slot)) →
      ∃ P_slot,
        opaqueSpec.ownProjSlot? ctx γt (.free 0) entryId [.free 0] entryTs entryCs entryTrs
          (SymTy.adt entryId [.free 0] entryTs entryCs entryTrs).eraseSlotTy a_slot [b_map] =
          some P_slot ∧
        ((b_map.loan ↦addr b_map.place) ∗
          b_map.H_in.ownHiPlace γt b_map.place final_hi v_map' ∗
          PlaceInboundsFor b_map.H_in b_map.place ⊢@{IProp GF} P_slot))
    (binds : AeneasCallBinds T GF Eff pc ctx info) (func : Function) :
    (∀ (H_map : HiTyRel T GF Eff pc) (e_l1 : EntryT)
        (p_map : MrPlace) (orig_hi cur_hi : H_map.HiTy) (v_map : LLBCVal)
        (Ψ : (VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT)) → IProp GF),
      lfn_wp pc TermPost func
        (assocEntryOrDefaultLFnSpec H_map H_V MSpecs TermPost
          entryValValid (stepRel H_map) (slotRel H_map)
          (fun v_l1 v_hi => bridge.rel vTy H_V hres_V (cast hVEq.symm v_l1) v_hi)
          e_l1 p_map orig_hi cur_hi v_map (fOrDef e_l1) Ψ)) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasSigFnSpec env ctx bridge MSpecs TermPost info
          (assocEntryOrDefaultSigITreeModel ctx info entryId entryTs entryCs entryTrs vTy
            hsig hinfo_eq hnb_v hEntryEq hVEq fOrDef)
          binds opaqueSpec) := by
  let entryTy := SymTy.adt entryId [.free 0] entryTs entryCs entryTrs
  have hmut_true : info.sig.hasNonStaticMutSignature = true := by
    rw [hsig]; exact assocEntryOrDefaultSig_hasNonStaticMut entryId entryTs entryCs entryTrs vTy
  have hact : info.sig.activeRegions = [.free 0] := by rw [hsig]; rfl
  have hdag_eq : info.outlivesDagOrder = [.free 0] := by
    rw [hinfo_eq, hsig]; exact assocEntryOrDefaultSig_outlivesDagOrder entryId entryTs entryCs entryTrs vTy
  have hno_ni : info.sig.nestedInnerRegions.contains (.free 0) = false := by
    rw [hsig]
    change (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy).nestedInnerRegions.contains (.free 0) = false
    rw [assocEntryOrDefaultSig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_v]; rfl
  have hsigIn : info.sig.inputs = [entryTy] := by rw [hsig]; rfl
  have hsigOut : info.sig.output = .ref (.free 0) vTy .Mut := by rw [hsig]; rfl
  have hne0 : RegionVar.free 0 ≠ .erased := by decide
  have hhb_e : entryTy.hasBorrows = true :=
    assoc_entryAdt_hasBorrows entryId (.free 0) entryTs entryCs entryTrs
  unfold lfn_wp live_fn_wp; iintro Hcore %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty %hp ⟨Hpre, Hpool⟩ Hret Hargs Hdst Hcont
  iunfold aeneasSigFnSpec at Hpre
  icases Hpre with ⟨HownArgs, Hpool_u, Hwp⟩
  icases (mem_ownCallArgs_1 env ctx bridge opaqueSpec binds γt args entryTy hsigIn) $$ HownArgs with
    ⟨%mv0, %ty0, %hargs_eq, %hpop_ok, Hhd⟩
  subst hargs_eq
  let a_e : ctx.carrier entryTy := cast (by rw [hsigIn]; rfl) binds.a_args
  obtain ⟨P_op, cur_o, hown_e, hP_elim⟩ := hop_own_arg γt a_e mv0 ty0 binds.toCursor
  have Hhd_eq :
      ownCallValCore env ctx bridge opaqueSpec γt 32 false entryTy a_e mv0 ty0 binds.toCursor = P_op := by
    rw [ownCallValCore.eq_def]
    simp only [hhb_e, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    dsimp only [entryTy] at hown_e ⊢; rw [hown_e]
  irevert Hhd; rw [Hhd_eq]; iintro Hhd
  icases hP_elim $$ Hhd with
    ⟨%b_map, %cur₁, %v_map, %orig_hi, %cur_hi, %⟨hpop_proj, hal_map, hval_ok, hstep_ok⟩,
      #Hvv_arg, #Haddr_map, Hown_map, #Hinb_map⟩
  have hstep1 :
      popCallValBindsVal ctx opaqueSpec γt false entryTy a_e binds.toCursor = (true, cur₁) := by
    rw [popCallValBindsVal.eq_def]
    simp only [hhb_e, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    dsimp only [entryTy] at hop_pop_arg ⊢; rw [hop_pop_arg a_e binds.toCursor, hpop_proj]; rfl
  rw [hstep1] at hpop_ok
  obtain ⟨_, hrem⟩ := hpop_ok
  have hproj_fields :
      cur₁.mutBinds = binds.mutBinds ∧ cur₁.nestedMutBinds = binds.nestedMutBinds ∧
      cur₁.shrBinds = binds.shrBinds ∧ cur₁.compoundShrBinds = binds.compoundShrBinds ∧
      cur₁.nestedProjMutBinds = binds.nestedProjMutBinds ∧
      binds.projMutBinds (.free 0) = [[b_map]] := by
    unfold popOneProjMutBindGroup AeneasCallBinds.toCursor at hpop_proj
    have hne_b : (RegionVar.free 0 == .erased) = false := by decide
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at hpop_proj
    cases hl : binds.projMutBinds (.free 0) with
    | nil => rw [hl] at hpop_proj; cases hpop_proj
    | cons bs rest =>
      rw [hl] at hpop_proj; simp only [Option.some.injEq, Prod.mk.injEq] at hpop_proj
      obtain ⟨hbs, hcur1⟩ := hpop_proj
      subst hbs
      have hr := (hrem (.free 0)).2.2.2.2.1
      rw [← hcur1] at hr; simp only [beq_self_eq_true, ↓reduceIte] at hr
      subst hr; subst hcur1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmut_eq : binds.mutBinds (.free 0) = [] := by
    have h1 := (hrem (.free 0)).1; rwa [hproj_fields.1] at h1
  have hnest_eq : binds.nestedMutBinds (.free 0) = [] := by
    have h1 := (hrem (.free 0)).2.1; rwa [hproj_fields.2.1] at h1
  have hshr_eq : binds.shrBinds (.free 0) = [] := by
    have h1 := (hrem (.free 0)).2.2.1; rwa [hproj_fields.2.2.1] at h1
  have hcomp_eq : binds.compoundShrBinds (.free 0) = [] := by
    have h1 := (hrem (.free 0)).2.2.2.1; rwa [hproj_fields.2.2.2.1] at h1
  have hnest_proj_eq : binds.nestedProjMutBinds (.free 0) = [] := by
    have h1 := (hrem (.free 0)).2.2.2.2.2; rwa [hproj_fields.2.2.2.2.1] at h1
  have hproj_eq : binds.projMutBinds (.free 0) = [[b_map]] := hproj_fields.2.2.2.2.2
  let e_in : EntryT :=
    cast (by rw [hsig]; dsimp only [assocEntryOrDefaultSig, List.map, rightProdType]; exact hEntryEq) binds.a_args
  have he_in_eq : e_in = cast hEntryEq a_e := by dsimp only [e_in, a_e]; rw [cast_cast]
  have hVEr : ctx.carrier vTy.eraseSlotTy = VT :=
    (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem vTy)).trans hVEq
  have hEntryEr : ctx.carrier entryTy.eraseSlotTy = EntryT :=
    (ctx.carrier_eq_of_eraseSlotTy_eq (sio_symTy_eraseSlotTy_idem entryTy)).trans hEntryEq
  have h_bk_eq :
      (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT) =
      BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap := by
    rw [hinfo_eq, show info.sig = assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy from hsig]
    dsimp only [BackClosureTuple]; rw [assocEntryOrDefaultSig_outlivesDagOrder]
    dsimp only [List.map, rightProdType, BackRegionClosure]
    rw [show (inferSigSlots (assocEntryOrDefaultSig entryId entryTs entryCs entryTrs vTy)).sig.nestedInnerRegions = [] from
      assocEntryOrDefaultSig_nestedInnerRegions entryId entryTs entryCs entryTrs hnb_v]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
    rw [assocEntryOrDefaultSig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_v,
      assocEntryOrDefaultSig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_v]
    dsimp only [List.map, rightProdType]
    change (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT) =
      (ctx.carrier vTy.eraseSlotTy → _root_.ITree.ITree (termE ⊕ₑ Eff) (ctx.carrier entryTy.eraseSlotTy))
    rw [hVEr, hEntryEr]
  have h_out_sig_eq : VT = ctx.carrier info.sig.output := by
    rw [hsigOut, ctx.carrier_ref]; exact hVEq.symm
  have h_res_ty :
      (VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT)) =
      (if info.sig.hasNonStaticMutSignature then
        ctx.carrier info.sig.output ×
        BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap
      else ctx.carrier info.sig.output) := by
    rw [h_bk_eq, h_out_sig_eq]; simp [hmut_true]
  let Ψ_out : (VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT)) → IProp GF :=
    fun p => binds.Ψ (cast h_res_ty p)
  have hwp_eq :
      wpWith (MSpecs γt) ⊤ TermPost
        (assocEntryOrDefaultSigITreeModel ctx info entryId entryTs entryCs entryTrs vTy
          hsig hinfo_eq hnb_v hEntryEq hVEq fOrDef binds.a_args) binds.Ψ =
      wpWith (MSpecs γt) ⊤ TermPost (fOrDef e_in) Ψ_out := by
    unfold assocEntryOrDefaultSigITreeModel; dsimp only
    exact assoc_wpWith_cast_eq2 _ h_res_ty (fOrDef e_in) binds.Ψ
  irevert Hwp; rw [hwp_eq]; iintro Hwp
  ihave Hfn := Hcore $$ %b_map.H_in %e_in %b_map.place %orig_hi %cur_hi %v_map %Ψ_out
  iapply Hfn $$ %γt %F %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %([(mv0, ty0)])
    %callee_ret_ty [] [Hown_map Hpool_u Hwp Hpool] Hret Hargs Hdst [Hcont]
  · ipureintro; exact hp
  · isplitr [Hpool]
    · unfold assocEntryOrDefaultLFnSpec; iexists mv0, ty0
      isplitr
      · ipureintro; rw [he_in_eq]; exact ⟨rfl, hal_map, hval_ok, hstep_ok⟩
      iframe Hvv_arg Hown_map Hinb_map Hpool_u Hwp
    · iexact Hpool
  · iintro %rv %cth %hjmp ⟨Hpost, Hpool'⟩ Hpts
    iunfold assocEntryOrDefaultLFnSpec at Hpost
    icases Hpost with
      ⟨%p_val, %v0_l1, %mkFinal, %v0_hi, %vv, %⟨hrv, hal_val, hrel_v0⟩,
        Hown_v0, #Hinb_v, Hwand_map, Hpool_u', Hψ⟩
    iapply threadWP_fupd
    imod (loanAddrTok_alloc p_val) with ⟨%ℓ_val, #Haddr_val⟩
    imodintro
    let b_val : MutPlaceBind T GF Eff pc :=
      { innerTy := vTy, H_in := H_V, place := p_val, loan := ℓ_val,
        ty_mr := H_V.semInterp.resolvedTy.ty }
    let retCur : CallBindCursor T GF Eff pc :=
      { mutBinds := fun r => if r == .free 0 then [b_val] else [] }
    let res_pair : VT × (VT → _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT) :=
      (v0_l1, fun v' => Pure.pure (mkFinal v'))
    iapply Hcont $$ %rv %cth [] [Hψ Hpool_u' Hown_v0 Hwand_map Hpool'] Hpts
    · ipureintro; exact hjmp
    · isplitr [Hpool']
      · iunfold aeneasSigFnSpec
        iexists (cast h_res_ty res_pair), retCur, ({} : DagWirePreds T GF Eff pc ctx)
        isplitl [Hψ]; · iexact Hψ
        isplitl [Hpool_u']; · iexact Hpool_u'
        have hres_cast :
            cast h_res_ty res_pair =
            cast (by simp [hmut_true])
              (cast h_out_sig_eq v0_l1, cast h_bk_eq (fun v' => Pure.pure (mkFinal v'))) :=
          assoc_cast_prod_pair_eq h_out_sig_eq h_bk_eq (by simp [hmut_true]) h_res_ty
            v0_l1 (fun v' => Pure.pure (mkFinal v'))
        rw [hres_cast, ownCallRetAndBacks_true _ _ _ _ _ _ _ _ _ _ hmut_true]
        isplitl [Hown_v0]
        · unfold OwnCallRet
          let a_ref : ctx.carrier (.ref (.free 0) vTy .Mut) :=
            cast (by rw [hsigOut]) (cast h_out_sig_eq v0_l1)
          let curAfter : CallBindCursor T GF Eff pc :=
            { retCur with mutBinds := fun r => if r == .free 0 then [] else retCur.mutBinds r }
          have hpop_mb : popCallMutBind false retCur (.free 0) = (some b_val, curAfter) := by
            unfold popCallMutBind; simp [retCur, curAfter]
          have hcurAfter_emp : AssocCurEmpty curAfter := by
            intro ρ; by_cases hρ : ρ == .free 0 <;> simp [curAfter, retCur, hρ]
          rw [assoc_popCallValBindsVal_heq ctx opaqueSpec γt retCur hsigOut (v₂ := a_ref)
            (cast_heq (by rw [hsigOut]) (cast h_out_sig_eq v0_l1)).symm,
            popCallValBindsVal_ref_mut_borrowFree _ _ _ _ _ _ _ _ hne0 hnb_v, hpop_mb]; dsimp only
          iexists (.Ptr (.Ref .Mutable H_V.semInterp.resolvedTy.pointee))
          isplitr; · ipureintro; exact ⟨rfl, hcurAfter_emp⟩
          rw [assoc_ownCallValCore_heq env ctx bridge opaqueSpec γt rv _ retCur hsigOut (v₂ := a_ref)
            (cast_heq (by rw [hsigOut]) (cast h_out_sig_eq v0_l1)).symm,
            ownCallValCore.eq_def]
          have href_hb : (SymTy.ref (.free 0) vTy .Mut).hasBorrows = true := by rw [SymTy.hasBorrows.eq_def]
          have hne_b : (RegionVar.free 0 == .erased) = false := by decide
          simp only [href_hb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            hne_b, hpop_mb, hnb_v, Bool.not_false]
          split
          · rename_i hn; rw [hres_V] at hn; cases hn
          · rename_i H_V' hv'
            have hHV : H_V' = H_V := Option.some.inj (hv'.symm.trans hres_V)
            subst hHV
            iexists vv, v0_hi
            have ha_ref_eq : cast (ctx.carrier_ref (.free 0) vTy .Mut) a_ref = cast hVEq.symm v0_l1 := by
              dsimp only [a_ref]; apply eq_of_heq
              exact (cast_heq _ _).trans ((cast_heq _ _).trans
                ((cast_heq h_out_sig_eq _).trans (cast_heq hVEq.symm _).symm))
            isplitr
            · ipureintro; exact ⟨hrv, rfl, hal_val, rfl, hnb_v, rfl, by rw [ha_ref_eq]; exact hrel_v0⟩
            iframe Haddr_val Hown_v0 Hinb_v
        isplitl [Hwand_map]
        · unfold BackTupleSpec; rw [backTupleSpecAux_single _ _ _ _ _ _ _ _ _ _ _ hdag_eq hno_ni]
          unfold MainBackClosureSpec; iintro %_TermPost' %a_in' %Ψ_back Hpool_b Hslot_in Hwp_back
          have hmi : mainInSlotTysAt info (.free 0) = [vTy.eraseSlotTy] := by
            rw [hinfo_eq, hsig]
            exact assocEntryOrDefaultSig_mainInSlotTys entryId entryTs entryCs entryTrs hnb_v
          have hmo : mainOutSlotTysAt info (.free 0) = [entryTy.eraseSlotTy] := by
            rw [hinfo_eq, hsig]
            exact assocEntryOrDefaultSig_mainOutSlotTys entryId entryTs entryCs entryTrs hnb_v
          let v_slot : ctx.carrier vTy.eraseSlotTy := cast (by rw [hmi]; simp [rightProdType]) a_in'
          have ha_in_eq : a_in' = cast (by rw [hmi]; simp [rightProdType]) v_slot := by
            dsimp only [v_slot]; rw [cast_cast, cast_eq]
          have hunp_in : unpackRightProd ctx (mainInSlotTysAt info (.free 0)) a_in' =
              [⟨vTy.eraseSlotTy, v_slot⟩] := by
            rw [ha_in_eq]; exact mem_unpackRightProd_singleton_cast ctx hmi v_slot
          have h_inDir1 : (info.sig.output.directMutSlotTysAt (.free 0)).length = 1 := by
            rw [hsigOut]; rw [SymTy.directMutSlotTysAt.eq_def]; simp
          have h_inProj0 : (info.sig.output.projMutSlotTysAt (.free 0)).length = 0 := by
            rw [hsigOut, SymTy.projMutSlotTysAt.eq_def]; rfl
          have h_inProjOrig : info.sig.output.projMutOrigAdtTysAt (.free 0) = [] := by
            rw [hsigOut, SymTy.projMutOrigAdtTysAt.eq_def]
          have h_inNest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
              info.sig.output.nestedMutInnerSlotsAt (.free 0) else []).length = 0 := by
            rw [hno_ni]; rfl
          have h_inNestOrig : (if info.sig.nestedInnerRegions.contains (.free 0) then
              info.sig.output.nestedMutOrigInnerTysAt (.free 0) else []) = [] := by
            rw [hno_ni]; rfl
          have hret_mut : retCur.mutBinds (.free 0) = [b_val] := by simp [retCur]
          have hret_proj : retCur.projMutBinds (.free 0) = [] := rfl
          have hret_nest : retCur.nestedMutBinds (.free 0) = [] := rfl
          have hret_nproj : retCur.nestedProjMutBinds (.free 0) = [] := rfl
          irevert Hslot_in
          rw [hunp_in, h_inDir1, h_inProj0, h_inNest0, h_inProjOrig, h_inNestOrig,
            hret_mut, hret_proj, hret_nest, hret_nproj]
          simp only [OwnMainSlotTuple, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
          iintro ⟨⟨Hmut_v, _⟩, _, _, _⟩
          have hv_idem : vTy.eraseSlotTy.eraseSlotTy = vTy.eraseSlotTy := sio_symTy_eraseSlotTy_idem vTy
          have Hmut_v_elim :
              OwnMutBindPlace env ctx bridge γt b_val vTy.eraseSlotTy v_slot
                (fun _ => []) (fun _ _ _ _ => iprop(emp)) opaqueSpec ⊢@{IProp GF}
              ∃ (vv' : LLBCVal) (v_new_hi : H_V.HiTy),
                ⌜bridge.rel vTy H_V hres_V (cast (ctx.carrier_eq_of_eraseSlotTy_eq hv_idem) v_slot) v_new_hi⌝ ∗
                H_V.ownHiPlace γt p_val v_new_hi vv' := by
            unfold OwnMutBindPlace; dsimp only [b_val]
            split
            · rename_i H_V' hv'
              have hHV : H_V' = H_V := Option.some.inj (hv'.symm.trans hres_V)
              subst hHV; simp only [hv_idem, ↓reduceDIte]
              iintro ⟨%vv', %v_new_hi, %⟨_, hrel_new⟩, _, Hown_new, _⟩
              iexists vv', v_new_hi
              isplitr; · ipureintro; exact hrel_new
              iexact Hown_new
            · rename_i hn; rw [hres_V] at hn; cases hn
          icases Hmut_v_elim $$ Hmut_v with ⟨%vv', %v_new_hi, %hrel_v_new, Hown_v_new⟩
          let v_new_l1 : VT := cast hVEr v_slot
          have hv_new_cast : cast hVEq.symm v_new_l1 = cast (ctx.carrier_eq_of_eraseSlotTy_eq hv_idem) v_slot := by
            dsimp only [v_new_l1]; rw [cast_cast]
          ihave Hmap_closed := Hwand_map $$ %v_new_l1 %v_new_hi %vv' [] Hown_v_new
          · ipureintro; rw [hv_new_cast]; exact hrel_v_new
          icases Hmap_closed with ⟨%final_hi, %v_map', %hslot_final, Hown_map'⟩
          let e_final_slot : ctx.carrier entryTy.eraseSlotTy := cast hEntryEr.symm (mkFinal v_new_l1)
          let a_out : rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier) :=
            cast (by rw [hmo]; simp [rightProdType]) e_final_slot
          have h_f2_ty :
              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ctx.adtMap =
              (rightProdType ((mainInSlotTysAt info (.free 0)).map ctx.carrier) →
                _root_.ITree.ITree (termE ⊕ₑ Eff)
                  (rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier))) := by
            dsimp only [BackClosureTuple]
            rw [hdag_eq]; dsimp only [List.map, rightProdType, BackRegionClosure]
            simp only [hno_ni, Bool.false_eq_true, ↓reduceIte, BackSlotClosure]
          have hIn_eq : VT = rightProdType ((mainInSlotTysAt info (.free 0)).map ctx.carrier) := by
            rw [hmi]; simp [rightProdType]; exact hVEr.symm
          have hOut_eq : EntryT = rightProdType ((mainOutSlotTysAt info (.free 0)).map ctx.carrier) := by
            rw [hmo]; simp [rightProdType]; exact hEntryEr.symm
          have hcl_eq := assoc_cast_gen_closure1_app (Eff := Eff)
            h_bk_eq h_f2_ty hIn_eq hOut_eq (fun v' => Pure.pure (mkFinal v')) a_in'
          have hv_in_eq : cast hIn_eq.symm a_in' = v_new_l1 := by
            dsimp only [v_new_l1, v_slot]; apply eq_of_heq
            exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
          have hcl_pure :
              (cast h_f2_ty (cast h_bk_eq (fun v' => (Pure.pure (mkFinal v') :
                  _root_.ITree.ITree (termE ⊕ₑ Eff) EntryT)))) a_in' =
              Pure.pure a_out := by
            rw [hcl_eq, hv_in_eq]
            have hpc : ∀ {X Y : Type} (hXY : X = Y) (x : X),
                cast (congrArg (_root_.ITree.ITree (termE ⊕ₑ Eff)) hXY)
                  (Pure.pure x : _root_.ITree.ITree (termE ⊕ₑ Eff) X) =
                Pure.pure (cast hXY x) := by
              intro X Y hXY x; subst hXY; rfl
            rw [hpc hOut_eq (mkFinal v_new_l1)]; congr 1; dsimp only [a_out, e_final_slot]; rw [cast_cast]
          irevert Hwp_back; rw [hcl_pure, wpWith_pure]; iintro Hψ_b
          imod Hψ_b with Hψ_b; imodintro
          iexists a_out
          isplitl [Hpool_b]; · iexact Hpool_b
          isplitr [Hψ_b]
          · have hunp_out :
                unpackRightProd ctx (mainOutSlotTysAt info (.free 0)) a_out =
                [⟨entryTy.eraseSlotTy, e_final_slot⟩] :=
              mem_unpackRightProd_singleton_cast ctx hmo e_final_slot
            have h_dir0 : (info.sig.inputs.flatMap (SymTy.directMutSlotTysAt (.free 0))).length = 0 := by
              rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rw [SymTy.directMutSlotTysAt.eq_def]; rfl
            have h_proj1 : (info.sig.inputs.flatMap (SymTy.projMutSlotTysAt (.free 0))).length = 1 := by
              rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rw [SymTy.projMutSlotTysAt.eq_def]; dsimp only [entryTy]
              rw [assoc_entryAdt_giveBackSlotTy]; rfl
            have h_projOrig : info.sig.inputs.flatMap (SymTy.projMutOrigAdtTysAt (.free 0)) = [entryTy] := by
              rw [hsigIn]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              rw [SymTy.projMutOrigAdtTysAt.eq_def]; dsimp only [entryTy]
              rw [assoc_entryAdt_giveBackSlotTy]; rfl
            have h_nest0 : (if info.sig.nestedInnerRegions.contains (.free 0) then
                info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt (.free 0)) else []).length = 0 := by
              rw [hno_ni]; rfl
            have h_nestOrig : (if info.sig.nestedInnerRegions.contains (.free 0) then
                info.sig.inputs.flatMap (SymTy.nestedMutOrigInnerTysAt (.free 0)) else []) = [] := by
              rw [hno_ni]; rfl
            have he_slot_cast :
                cast hEntryEq (cast (ctx.carrier_eq_of_eraseSlotTy_eq
                  (sio_symTy_eraseSlotTy_idem entryTy)) e_final_slot) = mkFinal v_new_l1 := by
              dsimp only [e_final_slot]; apply eq_of_heq
              exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq hEntryEr.symm _))
            obtain ⟨P_slot, hproj_out, hP_slot_intro⟩ :=
              hop_proj_out γt e_final_slot b_map v_map' final_hi hal_map (by rw [he_slot_cast]; exact hslot_final)
            rw [hmut_eq, hproj_eq, hnest_eq, hnest_proj_eq, hunp_out,
              h_dir0, h_proj1, h_nest0, h_projOrig, h_nestOrig]
            simp only [List.take_zero, List.drop_zero, List.take_succ_cons,
              List.drop_succ_cons, OwnMutBindSlotsExact, OwnProjAdtSlotsExact, OwnNestedMutSlotsExact]
            dsimp only [entryTy] at hproj_out ⊢; rw [hproj_out]
            isplitr; · itrivial
            isplitl [Hown_map']
            · isplitl [Hown_map']
              · iapply hP_slot_intro; iframe Haddr_map Hown_map' Hinb_map
              · itrivial
            isplitr; · itrivial
            iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          · iexact Hψ_b
        · iapply (assoc_shrReturnWands_free0_nil binds retCur γt hact hshr_eq hcomp_eq)
      · iexact Hpool'

/-! ### 6.3 Universal Mode-1 (`aeneasPolyFnSpec`) & Mode-2 (`aeneasMode2FnSpec`) Lifters -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [LLBCBaseGS GF] in
/-- Lift a signature-indexed `CrateMode2FnEntry.fModel`-style family `fFam` directly into a Mode-1
    `PolyFnITreeModel` whenever `inferSigSlots? krate aliasFuel fd = some info`. -/
noncomputable def assocSigFamToPolyITreeModel
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (fFam :
      ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
        (constVals : Fin fd.generics.numConsts → Int)
        (layouts : Fin fd.generics.numTypes → RustLayout)
        (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
        rightProdType (info.sig.inputs.map (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64)) →
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if info.sig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap 64 ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap 64)) :
    PolyFnITreeModel Eff krate fd adtMap aliasFuel :=
  fun tyCarriers constVals layouts dicts param =>
    cast (by simp only [ReturnAndBackTuple, hinf])
      (fFam tyCarriers constVals layouts dicts
        (cast (by simp only [ParamTuple, hinf]) param))

/-- Universal Mode-1 bridge: any `lfn_wp` proof for `aeneasSigFnSpec ... fCtx` lifts directly to
    `aeneasPolyFnSpec ... (assocSigFamToPolyITreeModel info hinf fFam)` once `fFam` agrees with
    `fCtx` up to `hadt : hvalid.ctx.adtMap = adtMap`. -/
theorem assoc_aeneasPolyFnSpec_of_sigFnSpec
    {krate : Crate} {fd : FunDecl} {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    {l1Env : CrateL1Env Eff krate fd adtMap aliasFuel}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate fd adtMap aliasFuel l1Env)
    (info : InferredSigSlots) (hinf : inferSigSlots? krate aliasFuel fd = some info)
    (hadt : hvalid.ctx.adtMap = adtMap)
    (fFam :
      ∀ (tyCarriers : Fin fd.generics.numTypes → Type)
        (constVals : Fin fd.generics.numConsts → Int)
        (layouts : Fin fd.generics.numTypes → RustLayout)
        (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
        rightProdType (info.sig.inputs.map (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64)) →
        _root_.ITree.ITree (termE ⊕ₑ Eff)
          (if info.sig.hasNonStaticMutSignature then
            evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap 64 ×
            BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap
          else evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap 64))
    (fCtx :
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (hModelEq :
      ∀ a_args : rightProdType (info.sig.inputs.map hvalid.ctx.carrier),
        HEq (fFam hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (by
                have hc : hvalid.ctx.carrier =
                    (fun τ => evalHiCarrier krate fd hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ adtMap 64) := by
                  funext τ; unfold PolyTyCtx.carrier; rw [hadt]
                rw [hc]) a_args))
            (fCtx a_args))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx info) (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    lfn_wp pc TermPost func
        (aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost info fCtx binds opaqueSpec) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasPolyFnSpec MSpecs TermPost hvalid info hinf
          (assocSigFamToPolyITreeModel info hinf fFam) binds hadt opaqueSpec) := by
  unfold aeneasPolyFnSpec
  suffices h_eq :
      (fun a_args =>
        cast _
          (assocSigFamToPolyITreeModel info hinf fFam
            hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
            (cast _ a_args))) = fCtx by
    rw [h_eq]
  funext a_args
  dsimp only [assocSigFamToPolyITreeModel]
  apply eq_of_heq
  refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
  rw [cast_cast]
  exact hModelEq a_args

/-- Universal Mode-2 bridge: any `lfn_wp` proof for `aeneasSigFnSpec ... fCtx` at
    `info = mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives`
    lifts directly to `aeneasMode2FnSpec ... (e.evalWith pc hvalid hadt)`! -/
theorem assoc_aeneasMode2FnSpec_of_sigFnSpec
    {krate : Crate} (e : CrateMode2FnEntry Eff krate)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (TermPost : TerminationInfo → IProp GF)
    (hvalid : ValidHiInst T GF Eff pc krate e.fd_inst e.adtMap e.aliasFuel e.l1Env)
    (hadt : hvalid.ctx.adtMap = e.adtMap)
    (fCtx :
      let info := mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives
      rightProdType (info.sig.inputs.map hvalid.ctx.carrier) →
      _root_.ITree.ITree (termE ⊕ₑ Eff)
        (if info.sig.hasNonStaticMutSignature then
          hvalid.ctx.carrier info.sig.output ×
          BackClosureTuple Eff krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts info hvalid.ctx.adtMap
        else hvalid.ctx.carrier info.sig.output))
    (hModelEq :
      let info := mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives
      ∀ a_args : rightProdType (info.sig.inputs.map hvalid.ctx.carrier),
        HEq (e.fModel hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.layouts hvalid.ctx.dicts
              (cast (by
                have hc : hvalid.ctx.carrier =
                    (fun τ => evalHiCarrier krate e.fd_inst hvalid.ctx.tyCarriers hvalid.ctx.constVals hvalid.ctx.dicts τ e.adtMap 64) := by
                  funext τ; unfold PolyTyCtx.carrier; rw [hadt]
                rw [hc]) a_args))
            (fCtx a_args))
    (binds : AeneasCallBinds T GF Eff pc hvalid.ctx
      (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives))
    (func : Function)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc := OpaqueBorrowAdtSpec.empty) :
    lfn_wp pc TermPost func
        (aeneasSigFnSpec hvalid.env hvalid.ctx hvalid.bridge MSpecs TermPost
          (mode2SigInfo e.sig_poly e.gs e.fd_poly.generics.numTraitClauses e.callerOutlives)
          fCtx binds opaqueSpec) ⊢@{IProp GF}
      lfn_wp pc TermPost func
        (aeneasMode2FnSpec MSpecs TermPost hvalid e.sig_poly e.gs e.fd_poly.generics.numTraitClauses
          e.callerOutlives (e.evalWith pc hvalid hadt) binds opaqueSpec) := by
  have heval_eq : e.evalWith pc hvalid hadt = fCtx := by
    funext a_args
    unfold CrateMode2FnEntry.evalWith
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    exact hModelEq a_args
  unfold aeneasMode2FnSpec
  rw [heval_eq]

end SharedAssocEntryCallEngines

/-! ## Section 7: Silent Kernel Sanity Canaries -/

section BTreeMapHiRelCanaries

private example :
    let cmpN : Nat → Nat → Ordering := compare
    let entries : List (Nat × Nat) := [(10, 100), (20, 200), (30, 300)]
    IsKeySortedBy cmpN entries ∧
    btreeLookupBy cmpN 20 entries = some 200 ∧
    btreeLookupBy cmpN 25 entries = none ∧
    btreeSplitBy cmpN 20 entries = ([(10, 100)], some (20, 200), [(30, 300)]) ∧
    btreeSplitBy cmpN 25 entries = ([(10, 100), (20, 200)], none, [(30, 300)]) ∧
    btreeRemoveBy id cmpN 20 entries = (some 200, [(10, 100), (30, 300)]) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold IsKeySortedBy
  decide

end BTreeMapHiRelCanaries

end Aeneas.Stdlib
