import PolyMiniRust.MonoSpec
import PolyMiniRust.HasRepr
import Proofs.PolyMiniRust.MonoCertBeq
import Proofs.PolyMiniRust.Proofs

/-!
# Relational Monomorphization Compatibility Shim (`LLBC.Poly.MonoSound`)

Zero-`MonoState`, `Std.HashMap`-free relational monomorphization judgments for LLBC
verification over `PolyMiniRust.MonoSpec` (`MiniRust.Poly.MonoTables` / `MiniRust.Poly.ListRel`)
and `PolyMiniRust.Resolve`:

1. **Section 1 (`Ord`, `SpecMap`, `LawfulBEq`, Loop & Cycle-Stub Invariants)**:
   `Std.OrientedOrd` / `Std.LawfulEqOrd` and `SpecMap` lookup lemmas, `LawfulBEq` instances
   for `MiniRust` and `MiniRust.Poly` key/AST types, `forIn` loop invariants, and
   `OracleNoCycleStubs` / `EnvNoCycleStubs` / `EnvDynKeysNorm` invariants.
2. **Section 2 (Relational Instantiation Judgments & `MonoSpec` Bridge)**:
   Unpromoted 6/7/8-argument LLBC relational judgments (`CalleeInst`, `ConstInst`,
   `PlaceInstCore`, `PlaceInst`, `ValueListInst`, `ValueInst`, `ArgInst`, `StmtInst`,
   `TermInst`, `StmtListInst`, `BlockInst`, `StandardFunInst`, `FunInst`) plus bridge
   helpers to `MiniRust.Poly` (`MonoSpec`).
-/

namespace LLBC.Poly

open Specr
open MiniRust.Poly
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

export MiniRust.Poly (ListRel DynTrampKey MonoTables)

theorem _root_.MiniRust.Poly.ListRel.append {α β : Type} {R : α → β → Prop}
    {as1 as2 : List α} {bs1 bs2 : List β}
    (h1 : ListRel R as1 bs1) (h2 : ListRel R as2 bs2) :
    ListRel R (as1 ++ as2) (bs1 ++ bs2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact ListRel.cons ha ih

theorem _root_.MiniRust.Poly.ListRel.mem_left {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β}
    (h : ListRel R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · rcases ih hmem with ⟨b, hb, hr⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-! ## Section 1: Ordering, `SpecMap`, `LawfulBEq`, Loop, and Cycle-Stub Helpers -/

section OrdAndSpecMap

private theorem ord_then_eq (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd FnName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd FnName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd GlobalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd GlobalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd VTableName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd VTableName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd BbName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]; exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd BbName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private theorem specMap_insertOnly_nil {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons {K V : Type} [Ord K] (k : K) (v : V)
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

theorem specMap_get_empty {K V : Type} [Ord K] (k : K) :
    (SpecMap.empty : SpecMap K V).get k = none := rfl

theorem specMap_get_insertOnly_self {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil, List.find?, Std.ReflCmp.compare_self, beq_self_eq_true]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, Std.ReflCmp.compare_self]
    | eq => simp [List.find?, Std.ReflCmp.compare_self]
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        have hswap : compare ek k = .lt := by
          have := Std.OrientedOrd.eq_swap (a := ek) (b := k)
          rw [hcmp] at this; cases h : compare ek k <;> simp_all
        simp [hswap]
      simp only [List.find?, hne]
      exact ih

theorem specMap_get_insertOnly_ne {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) :
    (m.insertOnly k v).get k' = m.get k' := by
  cases m with | mk entries =>
  have hncmp : (compare k k' == .eq) = false := by
    cases h : compare k k' <;> simp
    exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
  induction entries with
  | nil => simp only [SpecMap.get, specMap_insertOnly_nil, List.find?, hncmp]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, hncmp]
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq; simp [List.find?, hncmp]
    | gt =>
      simp only [SpecMap.get, List.find?] at ih ⊢
      cases compare ek k' <;> simp [ih]

theorem specMap_get_insert_self {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    (m.insert k v).2.get k = some v :=
  specMap_get_insertOnly_self m k v

theorem specMap_get_insert_ne {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) :
    (m.insert k v).2.get k' = m.get k' :=
  specMap_get_insertOnly_ne m hne v

theorem specMap_get_mem_entries {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (h : m.get k = some v) :
    (k, v) ∈ m.entries := by
  cases m with | mk entries =>
  simp only [SpecMap.get] at h
  split at h
  · rename_i ek ev hfind
    cases h
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    have heq := Std.LawfulEqOrd.eq_of_compare hpred
    subst heq; exact hmem
  · cases h

theorem specMap_mem_insert_entries {K V : Type} [Ord K]
    (m : SpecMap K V) (k : K) (v : V) (a : K) (b : V)
    (h : (a, b) ∈ (m.insert k v).2.entries) :
    (a = k ∧ b = v) ∨ (a, b) ∈ m.entries := by
  change (a, b) ∈ (m.insertOnly k v).entries at h
  cases m with | mk entries =>
  induction entries with
  | nil =>
    rw [specMap_insertOnly_nil] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_insertOnly_cons] at h
    cases hcmp : compare k ek with
    | lt =>
      rw [hcmp] at h
      rcases List.mem_cons.mp h with h1 | h2
      · exact Or.inl (Prod.mk.inj h1)
      · exact Or.inr h2
    | eq =>
      rw [hcmp] at h
      rcases List.mem_cons.mp h with h1 | h2
      · exact Or.inl (Prod.mk.inj h1)
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    | gt =>
      rw [hcmp] at h
      rcases List.mem_cons.mp h with h1 | h2
      · exact Or.inr (by rw [h1]; exact List.mem_cons_self ..)
      · rcases ih h2 with ha | hb
        · exact Or.inl ha
        · exact Or.inr (List.mem_cons_of_mem _ hb)

theorem specMap_get_insert_isSome {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k k' : K) (v : V) (v' : V)
    (h : (m.insert k v).2.get k' = some v') :
    k' = k ∨ (m.get k').isSome := by
  by_cases hkk' : k' = k
  · exact Or.inl hkk'
  · rw [specMap_get_insert_ne m (Ne.symm hkk') v] at h
    exact Or.inr (by simp [h])

end OrdAndSpecMap

section LawfulBEqInstances

private theorem bool_rec_false_self {x y : Bool} (hx : x = true) (hy : y = true) :
    Bool.rec false y x = true := by
  subst hx; subst hy; rfl

instance : LawfulBEq Signedness where
  eq_of_beq h := signedness_eq_of_beq h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Mutability where
  eq_of_beq h := mutability_eq_of_beq h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq CallingConvention where
  eq_of_beq h := callingConvention_eq_of_beq h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Name where
  eq_of_beq h := name_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq TraitName where
  eq_of_beq h := traitName_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq FnName where
  eq_of_beq h := fnName_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq VTableName where
  eq_of_beq h := vtableName_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq LocalName where
  eq_of_beq h := localName_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq BbName where
  eq_of_beq h := bbName_eq_of_beq h
  rfl {a} := by cases a with | mk r => change (r == r) = true; exact beq_self_eq_true r

instance : LawfulBEq TupleHeadLayout where
  eq_of_beq h := tupleHeadLayout_eq_of_beq h
  rfl {a} := by
    cases a with | mk e al p =>
    change Bool.rec false (Bool.rec false (p == p) (al == al)) (e == e) = true
    exact bool_rec_false_self (beq_self_eq_true e)
      (bool_rec_false_self (beq_self_eq_true al) (beq_self_eq_true p))

instance : LawfulBEq PointerMetaKind where
  eq_of_beq h := pointerMetaKind_eq_of_beq h
  rfl {a} := by
    cases a with
    | None | ElementCount => rfl
    | VTablePointer n => change (n == n) = true; exact beq_self_eq_true n

private theorem layoutStrategy_beq_self : ∀ (l : LayoutStrategy), (l == l) = true
  | .Sized s a => by
    change Bool.rec false (a == a) (s == s) = true
    exact bool_rec_false_self (beq_self_eq_true s) (beq_self_eq_true a)
  | .Slice s a => by
    change Bool.rec false (a == a) (s == s) = true
    exact bool_rec_false_self (beq_self_eq_true s) (beq_self_eq_true a)
  | .TraitObject n => by change (n == n) = true; exact beq_self_eq_true n
  | .Tuple h t => by
    change Bool.rec false (t == t) (h == h) = true
    exact bool_rec_false_self (beq_self_eq_true h) (layoutStrategy_beq_self t)

instance : LawfulBEq LayoutStrategy where
  eq_of_beq h := layoutStrategy_eq_of_beq h
  rfl {a} := layoutStrategy_beq_self a

private theorem unsafeCellStrategy_beq_self : ∀ (u : UnsafeCellStrategy), (u == u) = true
  | .Sized c => by change (c == c) = true; exact beq_self_eq_true c
  | .Slice c => by change (c == c) = true; exact beq_self_eq_true c
  | .TraitObject => rfl
  | .Tuple hc tc => by
    change Bool.rec false (tc == tc) (hc == hc) = true
    exact bool_rec_false_self (beq_self_eq_true hc) (unsafeCellStrategy_beq_self tc)

instance : LawfulBEq UnsafeCellStrategy where
  eq_of_beq h := unsafeCellStrategy_eq_of_beq h
  rfl {a} := unsafeCellStrategy_beq_self a

instance : LawfulBEq PointeeInfo where
  eq_of_beq h := pointeeInfo_eq_of_beq h
  rfl {a} := by
    cases a with | mk l i u f p =>
    change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (p == p) (f == f)) (u == u)) (i == i)) (l == l) = true
    exact bool_rec_false_self (beq_self_eq_true l)
      (bool_rec_false_self (beq_self_eq_true i)
        (bool_rec_false_self (beq_self_eq_true u)
          (bool_rec_false_self (beq_self_eq_true f) (beq_self_eq_true p))))

instance : LawfulBEq PtrType where
  eq_of_beq h := ptrType_eq_of_beq h
  rfl {a} := by
    cases a with
    | Ref m p =>
      change Bool.rec false (p == p) (m == m) = true
      exact bool_rec_false_self (beq_self_eq_true m) (beq_self_eq_true p)
    | Box p => change (p == p) = true; exact beq_self_eq_true p
    | Raw m => change (m == m) = true; exact beq_self_eq_true m
    | FnPtr => rfl
    | VTablePtr t => change (t == t) = true; exact beq_self_eq_true t

instance {K V : Type} [BEq K] [BEq V] [LawfulBEq K] [LawfulBEq V] : LawfulBEq (SpecMap K V) where
  eq_of_beq {a b} h := by
    cases a with | mk e1 => cases b with | mk e2 =>
    change (e1 == e2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk e =>
    change (e == e) = true; exact beq_self_eq_true e

mutual
  private theorem discriminator_beq_self : ∀ (d : Discriminator), Discriminator.beq d d = true
    | .Known _ | .Invalid => by simp [Discriminator.beq]
    | .Branch o t f ⟨e⟩ => by
      simp [Discriminator.beq, discriminator_beq_self f, discriminator_beqChildren_self e]

  private theorem discriminator_beqChildren_self :
      ∀ (xs : List ((Int × Int) × Discriminator)), Discriminator.beqChildren xs xs = true
    | [] => by simp [Discriminator.beqChildren]
    | (_, d) :: r => by
      simp [Discriminator.beqChildren, discriminator_beq_self d, discriminator_beqChildren_self r]
end

mutual
  private theorem discriminator_eq_of_beq :
      ∀ {d1 d2 : Discriminator}, Discriminator.beq d1 d2 = true → d1 = d2
    | .Known a, .Known b, h => by simp [Discriminator.beq] at h; subst h; rfl
    | .Invalid, .Invalid, _ => rfl
    | .Branch o1 t1 f1 ⟨e1⟩, .Branch o2 t2 f2 ⟨e2⟩, h => by
      simp only [Discriminator.beq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨h1, h2⟩, hf⟩, he⟩
      rw [h1, h2, discriminator_eq_of_beq hf, discriminator_eq_of_beqChildren he]
    | .Known _, .Invalid, h | .Known _, .Branch .., h
    | .Invalid, .Known _, h | .Invalid, .Branch .., h
    | .Branch .., .Known _, h | .Branch .., .Invalid, h => by simp [Discriminator.beq] at h

  private theorem discriminator_eq_of_beqChildren :
      ∀ {xs ys : List ((Int × Int) × Discriminator)}, Discriminator.beqChildren xs ys = true → xs = ys
    | [], [], _ => rfl
    | (k1, d1) :: r1, (k2, d2) :: r2, h => by
      simp only [Discriminator.beqChildren, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hk, hd⟩, hr⟩
      rw [hk, discriminator_eq_of_beq hd, discriminator_eq_of_beqChildren hr]
    | [], _ :: _, h | _ :: _, [], h => by simp [Discriminator.beqChildren] at h
end

instance : LawfulBEq Discriminator where
  eq_of_beq h := discriminator_eq_of_beq h
  rfl := discriminator_beq_self _

mutual
  private theorem ty_beq_self : ∀ (t : Ty), Ty.beq t t = true
    | .Int _ | .Bool | .Ptr _ | .TraitObject _ => by simp [Ty.beq]
    | .PatternedPrim t _ | .Array t _ | .Slice t => by simp [Ty.beq, ty_beq_self t]
    | .Tuple f _ u => by simp [Ty.beq, ty_beqFields_self f, ty_beqOpt_self u]
    | .Union f _ _ _ => by simp [Ty.beq, ty_beqFields_self f]
    | .Enum ⟨v⟩ _ disc _ _ => by
      have hd : (disc == disc) = true := beq_self_eq_true disc
      simp [Ty.beq, ty_beqVariantEntries_self v]

  private theorem variant_beq_self : ∀ (v : Variant), Variant.beq v v = true
    | ⟨t, _⟩ => by simp [Variant.beq, ty_beq_self t]

  private theorem ty_beqFields_self : ∀ (fs : List (Offset × Ty)), Ty.beqFields fs fs = true
    | [] => by simp [Ty.beqFields]
    | (_, t) :: r => by simp [Ty.beqFields, ty_beq_self t, ty_beqFields_self r]

  private theorem ty_beqOpt_self : ∀ (o : Option Ty), Ty.beqOpt o o = true
    | none => by simp [Ty.beqOpt]
    | some t => by simp [Ty.beqOpt, ty_beq_self t]

  private theorem ty_beqVariantEntries_self :
      ∀ (vs : List (Int × Variant)), Ty.beqVariantEntries vs vs = true
    | [] => by simp [Ty.beqVariantEntries]
    | (_, v) :: r => by simp [Ty.beqVariantEntries, variant_beq_self v, ty_beqVariantEntries_self r]
end

mutual
  private theorem ty_eq_of_beq : ∀ {t1 t2 : Ty}, Ty.beq t1 t2 = true → t1 = t2
    | .Int a, .Int b, h => by simp [Ty.beq] at h; rw [h]
    | .Bool, .Bool, _ => rfl
    | .Ptr a, .Ptr b, h => by simp [Ty.beq] at h; rw [h]
    | .PatternedPrim t1 p1, .PatternedPrim t2 p2, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beq h.1, h.2]
    | .Tuple f1 l1 u1, .Tuple f2 l2 u2, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beqFields h.1.1, h.1.2, ty_eq_of_beqOpt h.2]
    | .Array e1 c1, .Array e2 c2, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beq h.1, h.2]
    | .Slice e1, .Slice e2, h => by
      simp only [Ty.beq] at h; rw [ty_eq_of_beq h]
    | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beqFields h.1.1.1, h.1.1.2, h.1.2, h.2]
    | .Enum ⟨v1⟩ dt1 disc1 s1 a1, .Enum ⟨v2⟩ dt2 disc2 s2 a2, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hv, hdt⟩, hdisc⟩, hs⟩, ha⟩
      rw [ty_eq_of_beqVariantEntries hv, hdt, hdisc, hs, ha]
    | .TraitObject n1, .TraitObject n2, h => by simp [Ty.beq] at h; rw [h]
    | .Int _, .Bool, h | .Int _, .Ptr _, h | .Int _, .PatternedPrim .., h | .Int _, .Tuple .., h
    | .Int _, .Array .., h | .Int _, .Slice _, h | .Int _, .Union .., h | .Int _, .Enum .., h | .Int _, .TraitObject _, h
    | .Bool, .Int _, h | .Bool, .Ptr _, h | .Bool, .PatternedPrim .., h | .Bool, .Tuple .., h
    | .Bool, .Array .., h | .Bool, .Slice _, h | .Bool, .Union .., h | .Bool, .Enum .., h | .Bool, .TraitObject _, h
    | .Ptr _, .Int _, h | .Ptr _, .Bool, h | .Ptr _, .PatternedPrim .., h | .Ptr _, .Tuple .., h
    | .Ptr _, .Array .., h | .Ptr _, .Slice _, h | .Ptr _, .Union .., h | .Ptr _, .Enum .., h | .Ptr _, .TraitObject _, h
    | .PatternedPrim .., .Int _, h | .PatternedPrim .., .Bool, h | .PatternedPrim .., .Ptr _, h | .PatternedPrim .., .Tuple .., h
    | .PatternedPrim .., .Array .., h | .PatternedPrim .., .Slice _, h | .PatternedPrim .., .Union .., h | .PatternedPrim .., .Enum .., h | .PatternedPrim .., .TraitObject _, h
    | .Tuple .., .Int _, h | .Tuple .., .Bool, h | .Tuple .., .Ptr _, h | .Tuple .., .PatternedPrim .., h
    | .Tuple .., .Array .., h | .Tuple .., .Slice _, h | .Tuple .., .Union .., h | .Tuple .., .Enum .., h | .Tuple .., .TraitObject _, h
    | .Array .., .Int _, h | .Array .., .Bool, h | .Array .., .Ptr _, h | .Array .., .PatternedPrim .., h | .Array .., .Tuple .., h
    | .Array .., .Slice _, h | .Array .., .Union .., h | .Array .., .Enum .., h | .Array .., .TraitObject _, h
    | .Slice _, .Int _, h | .Slice _, .Bool, h | .Slice _, .Ptr _, h | .Slice _, .PatternedPrim .., h | .Slice _, .Tuple .., h
    | .Slice _, .Array .., h | .Slice _, .Union .., h | .Slice _, .Enum .., h | .Slice _, .TraitObject _, h
    | .Union .., .Int _, h | .Union .., .Bool, h | .Union .., .Ptr _, h | .Union .., .PatternedPrim .., h | .Union .., .Tuple .., h
    | .Union .., .Array .., h | .Union .., .Slice _, h | .Union .., .Enum .., h | .Union .., .TraitObject _, h
    | .Enum .., .Int _, h | .Enum .., .Bool, h | .Enum .., .Ptr _, h | .Enum .., .PatternedPrim .., h | .Enum .., .Tuple .., h
    | .Enum .., .Array .., h | .Enum .., .Slice _, h | .Enum .., .Union .., h | .Enum .., .TraitObject _, h
    | .TraitObject _, .Int _, h | .TraitObject _, .Bool, h | .TraitObject _, .Ptr _, h | .TraitObject _, .PatternedPrim .., h | .TraitObject _, .Tuple .., h
    | .TraitObject _, .Array .., h | .TraitObject _, .Slice _, h | .TraitObject _, .Union .., h | .TraitObject _, .Enum .., h =>
      by simp [Ty.beq] at h

  private theorem variant_eq_of_beq : ∀ {v1 v2 : Variant}, Variant.beq v1 v2 = true → v1 = v2
    | ⟨t1, tag1⟩, ⟨t2, tag2⟩, h => by
      simp only [Variant.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beq h.1, h.2]

  private theorem ty_eq_of_beqFields :
      ∀ {xs ys : List (Offset × Ty)}, Ty.beqFields xs ys = true → xs = ys
    | [], [], _ => rfl
    | (o1, t1) :: r1, (o2, t2) :: r2, h => by
      simp only [Ty.beqFields, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨ho, ht⟩, hr⟩
      rw [ho, ty_eq_of_beq ht, ty_eq_of_beqFields hr]
    | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqFields] at h

  private theorem ty_eq_of_beqOpt : ∀ {o1 o2 : Option Ty}, Ty.beqOpt o1 o2 = true → o1 = o2
    | none, none, _ => rfl
    | some t1, some t2, h => by simp only [Ty.beqOpt] at h; rw [ty_eq_of_beq h]
    | none, some _, h | some _, none, h => by simp [Ty.beqOpt] at h

  private theorem ty_eq_of_beqVariantEntries :
      ∀ {xs ys : List (Int × Variant)}, Ty.beqVariantEntries xs ys = true → xs = ys
    | [], [], _ => rfl
    | (d1, v1) :: r1, (d2, v2) :: r2, h => by
      simp only [Ty.beqVariantEntries, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hd, hv⟩, hr⟩
      rw [hd, variant_eq_of_beq hv, ty_eq_of_beqVariantEntries hr]
    | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqVariantEntries] at h
end

instance : LawfulBEq Ty where
  eq_of_beq h := ty_eq_of_beq h
  rfl := ty_beq_self _

instance : LawfulBEq Variant where
  eq_of_beq h := variant_eq_of_beq h
  rfl := variant_beq_self _

instance : LawfulBEq AssocDestructInfo where
  eq_of_beq {a b} h := fastEqAssocDestructInfo_eq (by
    cases a <;> cases b <;> first | exact h | cases h)
  rfl {a} := by
    cases a with
    | noop | unknown => rfl
    | concreteImpl n => exact beq_self_eq_true n

end LawfulBEqInstances

section NameAndLoopHelpers

theorem mkName_inj {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (heq : mkName n1 = mkName n2) : n1 = n2 := by
  have hraw : UInt32.ofNat n1 = UInt32.ofNat n2 := congrArg Name.raw heq
  have hto : (UInt32.ofNat n1).toNat = (UInt32.ofNat n2).toNat := congrArg UInt32.toNat hraw
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at hto
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hto

theorem fnName_mkName_ne {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (hne : n1 ≠ n2) : (⟨mkName n1⟩ : FnName) ≠ ⟨mkName n2⟩ :=
  fun h => hne (mkName_inj h1 h2 (congrArg FnName.raw h))

theorem vtableName_mkName_ne {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (hne : n1 ≠ n2) : (⟨mkName n1⟩ : VTableName) ≠ ⟨mkName n2⟩ :=
  fun h => hne (mkName_inj h1 h2 (congrArg VTableName.raw h))

theorem globalName_mkName_ne {n1 n2 : Nat} (h1 : n1 < UInt32.size) (h2 : n2 < UInt32.size)
    (hne : n1 ≠ n2) : (⟨mkName n1⟩ : GlobalName) ≠ ⟨mkName n2⟩ :=
  fun h => hne (mkName_inj h1 h2 (congrArg GlobalName.raw h))

theorem list_forIn_except_inv {α β : Type} (xs : List α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (P : β → Prop)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∀ step, f a b = .ok step →
      match step with | .done b' => P b' | .yield b' => P b')
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    P bFinal := by
  induction xs generalizing init with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hRun
    subst hRun; exact hInit
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun
    cases hf : f x init with
    | error e => simp [hf, bind, Except.bind] at hRun
    | ok step =>
      have hP := hStep x (List.mem_cons_self ..) init hInit step hf
      simp only [hf, bind, Except.bind] at hRun
      cases step with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hRun
        subst hRun; exact hP
      | yield b' =>
        exact ih b' hP (fun a ha b hb s hs => hStep a (List.mem_cons_of_mem _ ha) b hb s hs) hRun

theorem range_forIn_except_inv {β : Type} (range : Std.Legacy.Range) (init bFinal : β)
    (f : Nat → β → Except String (ForInStep β))
    (P : β → Prop)
    (hInit : P init)
    (hStep : ∀ i ∈ range, ∀ b, P b → ∀ step, f i b = .ok step →
      match step with | .done b' => P b' | .yield b' => P b')
    (hRun : ForIn.forIn range init f = .ok bFinal) :
    P bFinal := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hRun
  exact list_forIn_except_inv _ init bFinal f P hInit
    (fun i hi b hb step hs => hStep i (Std.Legacy.Range.mem_of_mem_range' hi) b hb step hs) hRun

theorem array_forIn_except_inv {α β : Type} (xs : Array α) (init bFinal : β)
    (f : α → β → Except String (ForInStep β))
    (P : β → Prop)
    (hInit : P init)
    (hStep : ∀ a ∈ xs.toList, ∀ b, P b → ∀ step, f a b = .ok step →
      match step with | .done b' => P b' | .yield b' => P b')
    (hRun : ForIn.forIn xs init f = .ok bFinal) :
    P bFinal := by
  rw [← Array.forIn_toList] at hRun
  exact list_forIn_except_inv xs.toList init bFinal f P hInit hStep hRun

end NameAndLoopHelpers

section CycleStubAndDynKeyPreds

/-- Every oracle entry in `bundle` is finalized (neither a Pass-1 cycle stub nor scratch entry). -/
def OracleNoCycleStubs (bundle : PolyBundle) : Prop :=
  ∀ e ∈ bundle.oracle.entries, e.isCycleStub = false ∧ e.isCycleScratch = false

/-- Lift a `ResolvedTy` predicate structurally across every `ResolvedTy` embedded in a
    `ResolvedTraitRef`. -/
def TraitRefAllTy (P : ResolvedTy → Prop) : ResolvedTraitRef → Prop
  | .Impl _ tArgs _ trArgs =>
    (∀ r ∈ tArgs, P r) ∧ (∀ tr ∈ trArgs, TraitRefAllTy P tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, P p.2
  | .Dyn _ tArgs _ _ _ _ _ _ =>
    ∀ r ∈ tArgs, P r
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

/-- Every `ResolvedTy` reachable from `env` is finalized (`isCycleStub = false`). -/
def EnvNoCycleStubs (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, r.isCycleStub = false) ∧
  (∀ tr ∈ env.traitArgs, TraitRefAllTy (fun r => r.isCycleStub = false) tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr)

theorem EnvNoCycleStubs.of_empty_parents {env : MonoEnv}
    (_ : ([] : List Unit) = [])
    (h1 : ∀ r ∈ env.tyArgs, r.isCycleStub = false)
    (h2 : ∀ tr ∈ env.traitArgs, TraitRefAllTy (fun r => r.isCycleStub = false) tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) :
    EnvNoCycleStubs env :=
  ⟨h1, h2, h3⟩

/-- Canonical `dynAssocTraitArgs` and `rawUnpin?` / `rawUnsafeUnpin?` invariant on a `ResolvedTy`. -/
def ResolvedTyDynKeysNorm (r : ResolvedTy) : Prop :=
  normDynAssocArgKeys r.dynAssocTraitArgs = r.dynAssocTraitArgs ∧
  r.rawUnpin? ≠ some r.pointee.unpin ∧
  r.rawUnsafeUnpin? ≠ some r.pointee.unpin

/-- Lift `ResolvedTyDynKeysNorm` (and canonical `assocTraitArgs` on `.Dyn`) structurally
    across a `ResolvedTraitRef`. -/
def TraitRefDynKeysNorm : ResolvedTraitRef → Prop
  | .Impl _ tArgs _ trArgs =>
    (∀ r ∈ tArgs, ResolvedTyDynKeysNorm r) ∧ (∀ tr ∈ trArgs, TraitRefDynKeysNorm tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, ResolvedTyDynKeysNorm p.2
  | .Dyn _ tArgs _ _ _ _ ak _ =>
    (∀ r ∈ tArgs, ResolvedTyDynKeysNorm r) ∧
    normDynAssocArgKeys ak = ak
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

/-- Every `ResolvedTy` and `ResolvedTraitRef` reachable from `env` has canonical
    `dynAssocTraitArgs` and `rawUnpin?`/`rawUnsafeUnpin?`. -/
def EnvDynKeysNorm (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, ResolvedTyDynKeysNorm r) ∧
  (∀ tr ∈ env.traitArgs, TraitRefDynKeysNorm tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefDynKeysNorm tr)

theorem EnvDynKeysNorm.of_empty_parents {env : MonoEnv}
    (_ : ([] : List Unit) = [])
    (h1 : ∀ r ∈ env.tyArgs, ResolvedTyDynKeysNorm r)
    (h2 : ∀ tr ∈ env.traitArgs, TraitRefDynKeysNorm tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → TraitRefDynKeysNorm tr) :
    EnvDynKeysNorm env :=
  ⟨h1, h2, h3⟩

end CycleStubAndDynKeyPreds

/-! ## Section 2: Relational Instantiation Judgments (Zero-`MonoState`) -/

section RelationalJudgments

/-- Relational judgment for resolved callees (`resolveCalleeFull?` + table lookup). -/
inductive CalleeInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyCallee → Option FnName → Prop where
  | noopDestruct (callee : PolyCallee) :
      resolveCalleeFull? T bundle env callee = .ok .noopDestruct →
      CalleeInst T bundle prog tbl env callee none
  | mono (callee : PolyCallee) (key : MonoKey) (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.mono key) →
      tbl.fnOfKey key = some fnName →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)
  | dynDispatch (callee : PolyCallee) (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
      (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat)
      (dynAssocTraitArgs : List (Option DynTraitArgKey))
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (cacheKey : DynTrampKey) (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) →
      buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocTraitArgs dynNonSelfArgKey? = .ok (cacheKey, none, fn) →
      tbl.dynTrampoline cacheKey = some fnName →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)
  | builtinCopyClone (callee : PolyCallee) (isCloneFrom : Bool) (rSelf : ResolvedTy)
      (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.builtinCopyClone isCloneFrom rSelf) →
      tbl.builtinCopyClone isCloneFrom rSelf = some fnName →
      fn = buildBuiltinCopyCloneFn isCloneFrom rSelf →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)
  | staticGlobalGetter (callee : PolyCallee) (gid : Nat) (gTy : Ty)
      (fnName : FnName) (fn : Function) (gName : GlobalName) :
      resolveCalleeFull? T bundle env callee = .ok (.staticGlobalGetter gid gTy) →
      tbl.staticGetter gid gTy = some fnName →
      tbl.globalOfId gid = some gName →
      gName = ⟨mkName gid⟩ →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)
  | staticInitAddr (callee : PolyCallee) (gid : Nat) (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.staticInitAddr gid) →
      tbl.staticInitAddr gid false = some fnName →
      MiniRust.Poly.StaticInitAddrInst T bundle prog tbl gid false fn →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)

theorem CalleeInst.of_monoSpec {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {callee : PolyCallee} {resFn? : Option FnName}
    (h : MiniRust.Poly.CalleeInst T bundle prog tbl env false callee resFn?) :
    CalleeInst T bundle prog tbl env callee resFn? := by
  cases h with
  | noopDestruct hres =>
    exact .noopDestruct callee hres
  | mono baseKey effKey fnName fn hres _ _ heq htbl hprog =>
    rw [heq rfl] at htbl
    exact .mono callee baseKey fnName fn hres htbl hprog
  | dynDispatch tid dt dc mid mt mc mtr da dad dsp data dnsa ck fnName fn hres hb htbl hprog =>
    exact .dynDispatch callee tid dt dc mid mt mc mtr da dad dsp data dnsa ck fnName fn hres hb htbl hprog
  | builtinCopyClone ic rSelf fnName hres htbl hprog =>
    exact .builtinCopyClone callee ic rSelf fnName _ hres htbl rfl hprog
  | staticGlobalGetter gid gTy fnName gName hres htbl hg hgn hprog =>
    exact .staticGlobalGetter callee gid gTy fnName _ gName hres htbl hg hgn hprog
  | staticInitAddr gid fnName fn hres htbl hprog hsi =>
    exact .staticInitAddr callee gid fnName fn hres htbl hsi hprog

/-- Relational judgment for lowered `PolyConst` (`lowerConst?`). -/
inductive ConstInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyConst → Ty → ValueExpr → Prop where
  | bool (b : Bool) (ty : Ty) :
      ConstInst T bundle prog tbl env (.Bool b) ty (.Constant (.Bool b) .Bool)
  | intPlain (v : Int) (it : IntType) (ty : Ty) :
      (∀ t p, ty ≠ .PatternedPrim t p) →
      ConstInst T bundle prog tbl env (.Int v it) ty (.Constant (.Int v) ty)
  | intPatterned (v : Int) (it : IntType) (baseTy : Ty) (pat : PrimPattern) (innerTy : IntType) :
      innerTy = (match baseTy with | .Int it' => it' | _ => { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 }) →
      ConstInst T bundle prog tbl env (.Int v it) (.PatternedPrim baseTy pat)
        (.UnOp (.Cast (.Transmute (.PatternedPrim baseTy pat))) (.Constant (.Int v) (.Int innerTy)))
  | varBool (vid : Nat) (n : Int) :
      env.constArgs[vid]? = some n →
      ConstInst T bundle prog tbl env (.Var 0 vid) .Bool (.Constant (.Bool (n != 0)) .Bool)
  | varNonBool (vid : Nat) (n : Int) (ty : Ty) :
      ty ≠ .Bool →
      (∀ t p, ty ≠ .PatternedPrim t p) →
      env.constArgs[vid]? = some n →
      ConstInst T bundle prog tbl env (.Var 0 vid) ty (.Constant (.Int n) ty)
  | varPatterned (vid : Nat) (n : Int) (baseTy : Ty) (pat : PrimPattern) (innerTy : IntType) :
      innerTy = (match baseTy with | .Int it' => it' | _ => { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 }) →
      env.constArgs[vid]? = some n →
      ConstInst T bundle prog tbl env (.Var 0 vid) (.PatternedPrim baseTy pat)
        (.UnOp (.Cast (.Transmute (.PatternedPrim baseTy pat))) (.Constant (.Int n) (.Int innerTy)))
  | sizeOf (pty : PolyTyId) (sz : Int) (ty : Ty) :
      resolveConstInt? T bundle env (.SizeOf pty) = .ok sz →
      ConstInst T bundle prog tbl env (.SizeOf pty) ty (.Constant (.Int sz) ty)
  | alignOf (pty : PolyTyId) (al : Int) (ty : Ty) :
      resolveConstInt? T bundle env (.AlignOf pty) = .ok al →
      ConstInst T bundle prog tbl env (.AlignOf pty) ty (.Constant (.Int al) ty)
  | offsetOf (adtTy : PolyTyId) (vIdx? : Option Nat) (fIdx : Nat) (off : Int) (ty : Ty) :
      resolveConstInt? T bundle env (.OffsetOf adtTy vIdx? fIdx) = .ok off →
      ConstInst T bundle prog tbl env (.OffsetOf adtTy vIdx? fIdx) ty (.Constant (.Int off) ty)
  | fnPtr (funId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (ty : Ty) (fnName : FnName) :
      CalleeInst T bundle prog tbl env
        (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) (some fnName) →
      ConstInst T bundle prog tbl env (.FnPtr funId tArgs cArgs trArgs) ty (.Constant (.FnPointer fnName) ty)
  | traitFnPtr (tr mid : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (selfTy? : Option PolyTyId) (ty : Ty) (fnName : FnName) :
      CalleeInst T bundle prog tbl env (.Trait tr mid tArgs cArgs trArgs selfTy?) (some fnName) →
      ConstInst T bundle prog tbl env (.TraitFnPtr tr mid tArgs cArgs trArgs selfTy?) ty (.Constant (.FnPointer fnName) ty)
  | ptrNoProv (addr : Int) (ty : Ty) :
      ConstInst T bundle prog tbl env (.PtrNoProvenance addr) ty (.Constant (.PointerWithoutProvenance addr) ty)
  | globalRef (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (ty : Ty) (gName : GlobalName) :
      ty.metaKind = .None →
      tbl.globalOfId declId = some gName →
      gName = ⟨mkName declId⟩ →
      ConstInst T bundle prog tbl env (.GlobalRef declId tArgs cArgs) ty
        (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))
  | vtablePtr (globalId tid : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
      (vtEnv : MonoEnv) (ty : Ty) (vtName : VTableName) (vt : VTable) :
      (∃ rTys mConsts rTrs,
        tArgs.mapM (resolvePoly? T bundle env · true) = .ok rTys ∧
        cArgs.mapM (resolveConstInt? T bundle env) = .ok mConsts ∧
        trArgs.mapM (resolveTraitRef? T bundle env) = .ok rTrs ∧
        vtEnv.tyArgs = rTys ∧ vtEnv.constArgs = mConsts ∧ vtEnv.traitArgs = rTrs) →
      tbl.vtOfKey { globalId, env := vtEnv } = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.VTablePtr globalId tid tArgs cArgs trArgs) ty
        (.Constant (.VTablePointer vtName) ty)
  | traitVtablePtrImpl (trId tid implId : Nat) (vtEnv : MonoEnv) (ty : Ty)
      (vtGid : Nat) (vtName : VTableName) (vt : VTable) :
      resolveTraitRef? T bundle env trId = .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) →
      (∃ timpl, findTraitImpl? bundle implId = .ok timpl ∧ timpl.vtableGlobalId = some vtGid) →
      tbl.vtOfKey { globalId := vtGid, env := vtEnv } = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.TraitVTablePtr trId tid) ty (.Constant (.VTablePointer vtName) ty)
  | traitVtablePtrSynth (trId tid implId : Nat) (vtEnv : MonoEnv) (ty : Ty)
      (vtName : VTableName) (vt : VTable) :
      resolveTraitRef? T bundle env trId = .ok (.Impl implId vtEnv.tyArgs vtEnv.constArgs vtEnv.traitArgs) →
      (∃ timpl, findTraitImpl? bundle implId = .ok timpl ∧ timpl.vtableGlobalId = none) →
      tbl.synthVtOf implId vtEnv = some vtName →
      prog.vtables.get vtName = some vt →
      ConstInst T bundle prog tbl env (.TraitVTablePtr trId tid) ty (.Constant (.VTablePointer vtName) ty)
  | traitConstEvalBool (trId cid : Nat) (n : Int) :
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes = none ∧
        g.isLocal = false ∧
        g.isStdSizedTypeProp = true ∧
        evalSizedTypePropInt? T g.name implTys .Bool = some n) →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) .Bool (.Constant (.Bool (n != 0)) .Bool)
  | traitConstEvalNonBool (trId cid : Nat) (ty : Ty) (n : Int) :
      ty ≠ .Bool →
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes = none ∧
        g.isLocal = false ∧
        g.isStdSizedTypeProp = true ∧
        evalSizedTypePropInt? T g.name implTys ty = some n) →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) ty (.Constant (.Int n) ty)
  | traitConstGlobal (trId cid : Nat) (ty : Ty) (grefId : Nat) (gName : GlobalName) :
      (∃ implId implTys implConsts implTrs timpl gref g,
        resolveTraitRef? T bundle env trId = .ok (.Impl implId implTys implConsts implTrs) ∧
        findTraitImpl? bundle implId = .ok timpl ∧
        timpl.consts.find? (fun p => p.1 == cid) = some gref ∧
        bundle.globals.find? (·.id == gref.2.declId) = some g ∧
        g.bytes.isSome = true ∧
        grefId = gref.2.declId) →
      ty.metaKind = .None →
      tbl.globalOfId grefId = some gName →
      gName = ⟨mkName grefId⟩ →
      ConstInst T bundle prog tbl env (.TraitConst trId cid) ty
        (.Load (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) ty))

mutual
  /-- Relational judgment for lowered `PolyPlaceExpr` (`lowerPlaceCore?` without promoted substitution),
      parameterized by `allowPo : Bool` (`false` for normal places, `true` under `AddrOf`). -/
  inductive PlaceInstCore (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) : Bool → PolyPlaceExpr → PlaceExpr → Prop where
    | local {allowPo : Bool} (id : Nat) :
        PlaceInstCore T bundle prog tbl env allowPo (.Local id) (.Local ⟨mkName id⟩)
    | global {allowPo : Bool} (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName) :
        bundle.globals.find? (·.id == declId) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
        gty.metaKind = .None →
        tbl.globalOfId declId = some gName →
        gName = ⟨mkName declId⟩ →
        PlaceInstCore T bundle prog tbl env allowPo
          (.Global declId tArgs cArgs)
          (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) gty)
    | globalWide {allowPo : Bool} (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
        (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName)
        (pm : PolyConst) (metaVal : ValueExpr) :
        bundle.globals.find? (·.id == declId) = some g →
        resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
        gty.metaKind ≠ .None →
        g.ptrMetadata? = some pm →
        ConstInst T bundle prog tbl { tyArgs := [], constArgs := [], traitArgs := [] }
          pm (gty.metaKind.ty T) metaVal →
        tbl.globalOfId declId = some gName →
        gName = ⟨mkName declId⟩ →
        PlaceInstCore T bundle prog tbl env allowPo
          (.Global declId tArgs cArgs)
          (.Deref (.BinOp (.ConstructWidePointer (.Raw gty.metaKind))
            (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None)))
            metaVal) gty)
    | deref {allowPo : Bool} (operand : PolyValueExpr) (pty : PolyTyId) (mOperand : ValueExpr) (mTy : Ty) :
        ValueInst T bundle prog tbl env operand mOperand →
        (if allowPo then (resolvePoly? T bundle env pty true).map (·.ty)
         else resolvePolyTy? T bundle env pty) = .ok mTy →
        PlaceInstCore T bundle prog tbl env allowPo (.Deref operand pty) (.Deref mOperand mTy)
    | field {allowPo : Bool} (root : PolyPlaceExpr) (field : Nat) (mRoot : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env allowPo root mRoot →
        PlaceInstCore T bundle prog tbl env allowPo (.Field root field) (.Field mRoot (Int.ofNat field))
    | index {allowPo : Bool} (root : PolyPlaceExpr) (index : PolyValueExpr) (mRoot : PlaceExpr) (mIdx : ValueExpr) :
        PlaceInstCore T bundle prog tbl env allowPo root mRoot →
        ValueInst T bundle prog tbl env index mIdx →
        PlaceInstCore T bundle prog tbl env allowPo (.Index root index) (.Index mRoot mIdx)
    | downcast {allowPo : Bool} (root : PolyPlaceExpr) (adtId variantIdx : Nat) (mRoot : PlaceExpr) (disc : Int) :
        PlaceInstCore T bundle prog tbl env allowPo root mRoot →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        PlaceInstCore T bundle prog tbl env allowPo (.Downcast root adtId variantIdx) (.Downcast mRoot disc)

  /-- Mutual list version of `ValueInst` (`lowerValueList?`). -/
  inductive ValueListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) : List PolyValueExpr → List ValueExpr → Prop where
    | nil : ValueListInst T bundle prog tbl env [] []
    | cons (v : PolyValueExpr) (vs : List PolyValueExpr) (mv : ValueExpr) (mvs : List ValueExpr) :
        ValueInst T bundle prog tbl env v mv →
        ValueListInst T bundle prog tbl env vs mvs →
        ValueListInst T bundle prog tbl env (v :: vs) (mv :: mvs)

  /-- Relational judgment for lowered `PolyValueExpr` (`lowerValue?` without promoted substitution). -/
  inductive ValueInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
      (tbl : MonoTables) (env : MonoEnv) : PolyValueExpr → ValueExpr → Prop where
    | constantEnumInt (disc : Int) (it : IntType) (pty : PolyTyId)
        (variants : SpecMap Int Variant) (dt : IntType) (d : Discriminator) (sz : Size) (al : Align)
        (var : Variant) :
        resolvePolyTy? T bundle env pty = .ok (.Enum variants dt d sz al) →
        variants.get disc = some var →
        ValueInst T bundle prog tbl env (.Constant (.Int disc it) pty)
          (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
    | constantEnumVar (vid : Nat) (disc : Int) (pty : PolyTyId)
        (variants : SpecMap Int Variant) (dt : IntType) (d : Discriminator) (sz : Size) (al : Align)
        (var : Variant) :
        resolvePolyTy? T bundle env pty = .ok (.Enum variants dt d sz al) →
        env.constArgs[vid]? = some disc →
        variants.get disc = some var →
        ValueInst T bundle prog tbl env (.Constant (.Var 0 vid) pty)
          (.Variant disc (.Tuple [] var.ty) (.Enum variants dt d sz al))
    | constantUnitInt (v : Int) (it : IntType) (pty : PolyTyId) (hl : TupleHeadLayout) (ut : Option Ty) :
        resolvePolyTy? T bundle env pty = .ok (.Tuple [] hl ut) →
        ValueInst T bundle prog tbl env (.Constant (.Int v it) pty) (.Tuple [] (.Tuple [] hl ut))
    | constantUnitVar (depth vid : Nat) (pty : PolyTyId) (hl : TupleHeadLayout) (ut : Option Ty) :
        resolvePolyTy? T bundle env pty = .ok (.Tuple [] hl ut) →
        ValueInst T bundle prog tbl env (.Constant (.Var depth vid) pty) (.Tuple [] (.Tuple [] hl ut))
    | constant (c : PolyConst) (pty : PolyTyId) (mTy : Ty) (mv : ValueExpr) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        (((∀ variants dt d sz al, mTy ≠ .Enum variants dt d sz al) ∧
          (∀ hl ut, mTy ≠ .Tuple [] hl ut)) ∨
         ((∀ v it, c ≠ .Int v it) ∧ (∀ depth vid, c ≠ .Var depth vid))) →
        ConstInst T bundle prog tbl env c mTy mv →
        ValueInst T bundle prog tbl env (.Constant c pty) mv
    | tuple (elems : List PolyValueExpr) (pty : PolyTyId) (mElems : List ValueExpr) (mTy : Ty) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        ValueListInst T bundle prog tbl env elems mElems →
        ValueInst T bundle prog tbl env (.Tuple elems pty) (.Tuple mElems mTy)
    | repeat (val : PolyValueExpr) (count : PolyConst) (pty : PolyTyId)
        (mVal : ValueExpr) (n : Int) (mTy : Ty) :
        resolvePolyTy? T bundle env pty = .ok mTy →
        resolveConstInt? T bundle env count = .ok n →
        0 ≤ n →
        ValueInst T bundle prog tbl env val mVal →
        ValueInst T bundle prog tbl env (.Repeat val count pty)
          (.Tuple (List.replicate n.toNat mVal) mTy)
    | union (field : Nat) (expr : PolyValueExpr) (unionTy : PolyTyId) (mExpr : ValueExpr) (mTy : Ty) :
        resolvePolyTy? T bundle env unionTy = .ok mTy →
        ValueInst T bundle prog tbl env expr mExpr →
        ValueInst T bundle prog tbl env (.Union field expr unionTy) (.Union (Int.ofNat field) mExpr mTy)
    | variantTuple (adtId variantIdx : Nat) (elems : List PolyValueExpr) (enumTy pty : PolyTyId)
        (mEnumTy variantTy : Ty) (disc : Int) (mElems : List ValueExpr) :
        resolvePolyTy? T bundle env enumTy = .ok mEnumTy →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧
          variants.get disc = some var ∧ variantTy = var.ty) →
        ValueListInst T bundle prog tbl env elems mElems →
        ValueInst T bundle prog tbl env (.Variant adtId variantIdx (.Tuple elems pty) enumTy)
          (.Variant disc (.Tuple mElems variantTy) mEnumTy)
    | variantOther (adtId variantIdx : Nat) (data : PolyValueExpr) (enumTy : PolyTyId)
        (mEnumTy : Ty) (disc : Int) (mData : ValueExpr) :
        (∀ elems pty, data ≠ .Tuple elems pty) →
        resolvePolyTy? T bundle env enumTy = .ok mEnumTy →
        variantDiscriminant? bundle adtId variantIdx = .ok disc →
        (∃ variants dt d sz al var, mEnumTy = .Enum variants dt d sz al ∧
          variants.get disc = some var) →
        ValueInst T bundle prog tbl env data mData →
        ValueInst T bundle prog tbl env (.Variant adtId variantIdx data enumTy)
          (.Variant disc mData mEnumTy)
    | getDiscriminant (place : PolyPlaceExpr) (placeTy? : Option PolyTyId) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env false place mPlace →
        (placeTy? = none ∨ ∃ ptId variants dt d sz al,
          placeTy? = some ptId ∧ resolvePolyTy? T bundle env ptId = .ok (.Enum variants dt d sz al)) →
        ValueInst T bundle prog tbl env (.GetDiscriminant place placeTy?) (.GetDiscriminant mPlace)
    | getDiscriminantNonEnum (place : PolyPlaceExpr) (ptId : PolyTyId) (mPt : Ty) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env false place mPlace →
        resolvePolyTy? T bundle env ptId = .ok mPt →
        (∀ variants dt d sz al, mPt ≠ .Enum variants dt d sz al) →
        ValueInst T bundle prog tbl env (.GetDiscriminant place (some ptId))
          (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }))
    | load (place : PolyPlaceExpr) (mPlace : PlaceExpr) :
        PlaceInstCore T bundle prog tbl env false place mPlace →
        ValueInst T bundle prog tbl env (.Load place) (.Load mPlace)
    | addrOf (target : PolyPlaceExpr) (ptrTy : PolyTyId) (mTarget : PlaceExpr) (pt : PtrType) :
        PlaceInstCore T bundle prog tbl env true target mTarget →
        resolvePolyTy? T bundle env ptrTy = .ok (.Ptr pt) →
        ValueInst T bundle prog tbl env (.AddrOf target ptrTy) (.AddrOf mTarget pt)
    | unOp (op : PolyUnOp) (operand : PolyValueExpr) (mOperand res : ValueExpr) :
        ValueInst T bundle prog tbl env operand mOperand →
        lowerUnOpExpr? T bundle env op mOperand = .ok res →
        ValueInst T bundle prog tbl env (.UnOp op operand) res
    | binOp (op : PolyBinOp) (left right : PolyValueExpr) (mLeft mRight res : ValueExpr) :
        ValueInst T bundle prog tbl env left mLeft →
        ValueInst T bundle prog tbl env right mRight →
        lowerBinOpExpr? T bundle env op mLeft mRight = .ok res →
        ValueInst T bundle prog tbl env (.BinOp op left right) res
    | sizeOf (pty : PolyTyId) (sz : Int) :
        resolveConstInt? T bundle env (.SizeOf pty) = .ok sz →
        ValueInst T bundle prog tbl env (.SizeOf pty) (.Constant (.Int sz) (.Int (IntType.usizeTy T)))
    | alignOf (pty : PolyTyId) (al : Int) :
        resolveConstInt? T bundle env (.AlignOf pty) = .ok al →
        ValueInst T bundle prog tbl env (.AlignOf pty) (.Constant (.Int al) (.Int (IntType.usizeTy T)))
end

/-- Relational judgment for lowered `PolyPlaceExpr` (`lowerPlace?` without promoted substitution,
    i.e., `allowPo = false`). -/
abbrev PlaceInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) :=
  PlaceInstCore T bundle prog tbl env false

namespace PlaceInst

abbrev «local» {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} (id : Nat) :
    PlaceInst T bundle prog tbl env (.Local id) (.Local ⟨mkName id⟩) :=
  PlaceInstCore.local (allowPo := false) id

abbrev «global» {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
    (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName) :
    bundle.globals.find? (·.id == declId) = some g →
    resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
    gty.metaKind = .None →
    tbl.globalOfId declId = some gName →
    gName = ⟨mkName declId⟩ →
    PlaceInst T bundle prog tbl env
      (.Global declId tArgs cArgs)
      (.Deref (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None))) gty) :=
  PlaceInstCore.global (allowPo := false) declId tArgs cArgs g gty gName

abbrev globalWide {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (declId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst)
    (g : PolyGlobalDecl) (gty : Ty) (gName : GlobalName)
    (pm : PolyConst) (metaVal : ValueExpr) :
    bundle.globals.find? (·.id == declId) = some g →
    resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gty →
    gty.metaKind ≠ .None →
    g.ptrMetadata? = some pm →
    ConstInst T bundle prog tbl { tyArgs := [], constArgs := [], traitArgs := [] }
      pm (gty.metaKind.ty T) metaVal →
    tbl.globalOfId declId = some gName →
    gName = ⟨mkName declId⟩ →
    PlaceInst T bundle prog tbl env
      (.Global declId tArgs cArgs)
      (.Deref (.BinOp (.ConstructWidePointer (.Raw gty.metaKind))
        (.Constant (.GlobalPointer { name := gName, offset := Size.ZERO }) (.Ptr (.Raw .None)))
        metaVal) gty) :=
  PlaceInstCore.globalWide (allowPo := false) declId tArgs cArgs g gty gName pm metaVal

abbrev deref {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (operand : PolyValueExpr) (pty : PolyTyId) (mOperand : ValueExpr) (mTy : Ty) :
    ValueInst T bundle prog tbl env operand mOperand →
    resolvePolyTy? T bundle env pty = .ok mTy →
    PlaceInst T bundle prog tbl env (.Deref operand pty) (.Deref mOperand mTy) :=
  PlaceInstCore.deref (allowPo := false) operand pty mOperand mTy

abbrev field {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (root : PolyPlaceExpr) (field : Nat) (mRoot : PlaceExpr) :
    PlaceInst T bundle prog tbl env root mRoot →
    PlaceInst T bundle prog tbl env (.Field root field) (.Field mRoot (Int.ofNat field)) :=
  PlaceInstCore.field (allowPo := false) root field mRoot

abbrev index {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (root : PolyPlaceExpr) (index : PolyValueExpr) (mRoot : PlaceExpr) (mIdx : ValueExpr) :
    PlaceInst T bundle prog tbl env root mRoot →
    ValueInst T bundle prog tbl env index mIdx →
    PlaceInst T bundle prog tbl env (.Index root index) (.Index mRoot mIdx) :=
  PlaceInstCore.index (allowPo := false) root index mRoot mIdx

abbrev downcast {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (root : PolyPlaceExpr) (adtId variantIdx : Nat) (mRoot : PlaceExpr) (disc : Int) :
    PlaceInst T bundle prog tbl env root mRoot →
    variantDiscriminant? bundle adtId variantIdx = .ok disc →
    PlaceInst T bundle prog tbl env (.Downcast root adtId variantIdx) (.Downcast mRoot disc) :=
  PlaceInstCore.downcast (allowPo := false) root adtId variantIdx mRoot disc

end PlaceInst

theorem PlaceInstCore.deref_ok_ty {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {allowPo : Bool}
    {operand : PolyValueExpr} {pty : PolyTyId} {mOperand : ValueExpr} {r : ResolvedTy} {mTy : Ty}
    (hv : ValueInst T bundle prog tbl env operand mOperand)
    (hr : resolvePoly? T bundle env pty allowPo = .ok r)
    (hty : r.ty = mTy) :
    PlaceInstCore T bundle prog tbl env allowPo (.Deref operand pty) (.Deref mOperand mTy) := by
  refine PlaceInstCore.deref operand pty mOperand mTy hv ?_
  cases allowPo <;> simp [resolvePolyTy?, Functor.map, Except.map, hr, hty]

theorem PlaceInstCore.deref_false {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    {operand : PolyValueExpr} {pty : PolyTyId} {mOperand : ValueExpr} {mTy : Ty}
    (hv : ValueInst T bundle prog tbl env operand mOperand)
    (hr : resolvePolyTy? T bundle env pty = .ok mTy) :
    PlaceInstCore T bundle prog tbl env false (.Deref operand pty) (.Deref mOperand mTy) :=
  PlaceInstCore.deref operand pty mOperand mTy hv hr

theorem PlaceInstCore.deref_inv {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {allowPo : Bool}
    {operand : PolyValueExpr} {pty : PolyTyId} {mPlace : PlaceExpr}
    (h : PlaceInstCore T bundle prog tbl env allowPo (.Deref operand pty) mPlace) :
    ∃ mOperand r, mPlace = .Deref mOperand r.ty ∧
      ValueInst T bundle prog tbl env operand mOperand ∧
      resolvePoly? T bundle env pty allowPo = .ok r := by
  cases h with
  | deref _ _ mOperand mTy hv hr =>
    have hmap : (resolvePoly? T bundle env pty allowPo).map (·.ty) = .ok mTy := by
      cases allowPo
      · simpa [resolvePolyTy?, Functor.map, Except.map] using hr
      · exact hr
    cases hres : resolvePoly? T bundle env pty allowPo with
    | error _ => simp [hres, Except.map] at hmap
    | ok r =>
      simp only [hres, Except.map, Except.ok.injEq] at hmap
      subst hmap
      exact ⟨mOperand, r, rfl, hv, rfl⟩

theorem PlaceInstCore.of_false_to_true_with {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv}
    (hmono : ∀ pty mTy,
      resolvePolyTy? T bundle env pty = .ok mTy →
      (resolvePoly? T bundle env pty true).map (·.ty) = .ok mTy) :
    ∀ {p : PolyPlaceExpr} {mp : PlaceExpr},
      PlaceInstCore T bundle prog tbl env false p mp →
      PlaceInstCore T bundle prog tbl env true p mp
  | .Local id, _, h => by cases h with | «local» _ => exact PlaceInstCore.local id
  | .Global declId tArgs cArgs, _, h => by
    cases h with
    | «global» _ _ _ g gty gName h1 h2 h3 h4 h5 =>
      exact PlaceInstCore.global declId tArgs cArgs g gty gName h1 h2 h3 h4 h5
    | globalWide _ _ _ g gty gName pm metaVal h1 h2 h3 h4 h5 h6 h7 =>
      exact PlaceInstCore.globalWide declId tArgs cArgs g gty gName pm metaVal h1 h2 h3 h4 h5 h6 h7
  | .Deref operand pty, _, h => by
    cases h with | deref _ _ mOperand mTy hv hr =>
      exact PlaceInstCore.deref operand pty mOperand mTy hv (hmono pty mTy hr)
  | .Field root f, _, h => by
    cases h with | field _ _ mRoot hroot =>
      exact PlaceInstCore.field root f mRoot (PlaceInstCore.of_false_to_true_with hmono hroot)
  | .Index root idx, _, h => by
    cases h with | index _ _ mRoot mIdx hroot hv =>
      exact PlaceInstCore.index root idx mRoot mIdx (PlaceInstCore.of_false_to_true_with hmono hroot) hv
  | .Downcast root adtId vIdx, _, h => by
    cases h with | downcast _ _ _ mRoot disc hroot hdisc =>
      exact PlaceInstCore.downcast root adtId vIdx mRoot disc (PlaceInstCore.of_false_to_true_with hmono hroot) hdisc

theorem valueListInst_iff_listRel {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {vs : List PolyValueExpr} {mvs : List ValueExpr} :
    ValueListInst T bundle prog tbl env vs mvs ↔
      ListRel (ValueInst T bundle prog tbl env) vs mvs := by
  constructor
  · intro h
    induction vs generalizing mvs with
    | nil => cases h; exact ListRel.nil
    | cons v rest ih =>
      cases h with
      | cons _ _ _ _ hv hrest => exact ListRel.cons hv (ih hrest)
  · intro h
    induction h with
    | nil => exact ValueListInst.nil
    | cons hv _ ih => exact ValueListInst.cons _ _ _ _ hv ih

/-- Relational judgment for lowered `PolyArgumentExpr` (`lowerArg?`). -/
inductive ArgInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyArgumentExpr → ArgumentExpr → Prop where
  | byValue (v : PolyValueExpr) (mv : ValueExpr) :
      ValueInst T bundle prog tbl env v mv →
      ArgInst T bundle prog tbl env (.ByValue v) (.ByValue mv)
  | inPlace (p : PolyPlaceExpr) (mp : PlaceExpr) :
      PlaceInst T bundle prog tbl env p mp →
      ArgInst T bundle prog tbl env (.InPlace p) (.InPlace mp)

/-- Relational judgment for lowered `PolyStatement` (`lowerStmt?`). -/
inductive StmtInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyStatement → Statement → Prop where
  | assign (dest : PolyPlaceExpr) (src : PolyValueExpr) (mDest : PlaceExpr) (mSrc : ValueExpr) :
      PlaceInst T bundle prog tbl env dest mDest →
      ValueInst T bundle prog tbl env src mSrc →
      StmtInst T bundle prog tbl env (.Assign dest src) (.Assign mDest mSrc)
  | placeMention (p : PolyPlaceExpr) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env p mP →
      StmtInst T bundle prog tbl env (.PlaceMention p) (.PlaceMention mP)
  | setDiscriminant (dest : PolyPlaceExpr) (adtId variantIdx : Nat) (mDest : PlaceExpr) (disc : Int) :
      PlaceInst T bundle prog tbl env dest mDest →
      variantDiscriminant? bundle adtId variantIdx = .ok disc →
      StmtInst T bundle prog tbl env (.SetDiscriminant dest adtId variantIdx) (.SetDiscriminant mDest disc)
  | validate (p : PolyPlaceExpr) (fnEntry : Bool) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env p mP →
      StmtInst T bundle prog tbl env (.Validate p fnEntry) (.Validate mP fnEntry)
  | deinit (p : PolyPlaceExpr) (mP : PlaceExpr) :
      PlaceInst T bundle prog tbl env p mP →
      StmtInst T bundle prog tbl env (.Deinit p) (.Deinit mP)
  | storageLive (loc : Nat) :
      StmtInst T bundle prog tbl env (.StorageLive loc) (.StorageLive ⟨mkName loc⟩)
  | storageDead (loc : Nat) :
      StmtInst T bundle prog tbl env (.StorageDead loc) (.StorageDead ⟨mkName loc⟩)

/-- Relational judgment for lowered `PolyTerminator` (`lowerTerm?`). -/
inductive TermInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) : PolyTerminator → Terminator → Prop where
  | goto (bid : Nat) :
      TermInst T bundle prog tbl env (.Goto bid) (.Goto ⟨mkName bid⟩)
  | switch (val : PolyValueExpr) (cases : List (Int × Nat)) (fb : Nat)
      (mVal : ValueExpr) (cmap : SpecMap Int BbName) :
      ValueInst T bundle prog tbl env val mVal →
      cmap = cases.foldl (fun m (k, bid) => (m.insert k ⟨mkName bid⟩).2) SpecMap.empty →
      TermInst T bundle prog tbl env (.Switch val cases fb) (.Switch mVal cmap ⟨mkName fb⟩)
  | unreachable :
      TermInst T bundle prog tbl env .Unreachable .Unreachable
  | intrinsic (intr : PolyIntrinsicOp) (args : List PolyValueExpr) (ret : PolyPlaceExpr)
      (nextOpt : Option Nat) (mArgs : List ValueExpr) (mRet : PlaceExpr) :
      ListRel (ValueInst T bundle prog tbl env) args mArgs →
      PlaceInst T bundle prog tbl env ret mRet →
      TermInst T bundle prog tbl env
        (.Intrinsic intr args ret nextOpt)
        (.Intrinsic intr.toMini mArgs mRet (nextOpt.map (fun b => ⟨mkName b⟩)))
  | callNoopDestruct (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat) (t : Terminator) :
      CalleeInst T bundle prog tbl env callee none →
      t = (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable) →
      TermInst T bundle prog tbl env (.Call callee cc args ret nextOpt unwindOpt) t
  | callElidedDestructGoto (callee : PolyCallee) (cc : CallingConvention)
      (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
      (nb : Nat) (unwindOpt : Option Nat) :
      (∃ p ptrTy resolvedCallee,
        args = [.ByValue (.AddrOf p ptrTy)] ∧
        resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok false) →
      TermInst T bundle prog tbl env (.Call callee cc args ret (some nb) unwindOpt) (.Goto ⟨mkName nb⟩)
  | callElidedDestructUnreachable (callee : PolyCallee) (cc : CallingConvention)
      (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
      (unwindOpt : Option Nat) :
      (∃ p ptrTy resolvedCallee,
        args = [.ByValue (.AddrOf p ptrTy)] ∧
        resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok false) →
      TermInst T bundle prog tbl env (.Call callee cc args ret none unwindOpt) .Unreachable
  | dropNoop (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat) :
      (∃ resolvedCallee,
        resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok false) →
      TermInst T bundle prog tbl env
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
        (.Goto ⟨mkName nextBlock⟩)
  | dropCall (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat) (packAlign? : Option Nat)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat)) (placeDeads : List Nat)
      (fnName : FnName) (argPlace : PlaceExpr) (rawPtrTy : PtrType)
      (retLoc : LocalName) (afterBb : BbName) (uwBb? : Option BbName) :
      (∃ resolvedCallee,
        resolveCalleeFull? T bundle env callee = .ok resolvedCallee ∧
        dropCalleeNeedsDrop? T bundle env callee resolvedCallee = .ok true) →
      CalleeInst T bundle prog tbl env callee (some fnName) →
      TermInst T bundle prog tbl env
        (.Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads)
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) .Rust
          [.ByValue (.AddrOf argPlace rawPtrTy)] (.Local retLoc) (some afterBb) uwBb?)
  | call (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (fnName : FnName) (mArgs : List ArgumentExpr) (mRet : PlaceExpr) :
      CalleeInst T bundle prog tbl env callee (some fnName) →
      ListRel (ArgInst T bundle prog tbl env) args mArgs →
      PlaceInst T bundle prog tbl env ret mRet →
      TermInst T bundle prog tbl env
        (.Call callee cc args ret nextOpt unwindOpt)
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc mArgs mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | callDynByVal (callee : PolyCallee) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int)
      (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat)
      (dynAssocTraitArgs : List (Option DynTraitArgKey))
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (cacheKey : DynTrampKey) (fnName : FnName) (rawRecvTy : PtrType) (fn : Function)
      (recvPlace : PlaceExpr) (rest : List ArgumentExpr) (mRet : PlaceExpr) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?) →
      buildDynTrampolineSpec? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
        dynAssocTraitArgs dynNonSelfArgKey? = .ok (cacheKey, some rawRecvTy, fn) →
      tbl.dynTrampoline cacheKey = some fnName →
      prog.functions.get fnName = some fn →
      ListRel (ArgInst T bundle prog tbl env) args (.InPlace recvPlace :: rest) →
      PlaceInst T bundle prog tbl env ret mRet →
      TermInst T bundle prog tbl env
        (.Call callee cc args ret nextOpt unwindOpt)
        (.Call (.Constant (.FnPointer fnName) (.Ptr .FnPtr)) cc
          (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest) mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | callIndirect (fnVal : PolyValueExpr) (cc : CallingConvention) (args : List PolyArgumentExpr)
      (ret : PolyPlaceExpr) (nextOpt unwindOpt : Option Nat)
      (mFnVal : ValueExpr) (mArgs : List ArgumentExpr) (mRet : PlaceExpr) :
      ValueInst T bundle prog tbl env fnVal mFnVal →
      ListRel (ArgInst T bundle prog tbl env) args mArgs →
      PlaceInst T bundle prog tbl env ret mRet →
      TermInst T bundle prog tbl env
        (.CallIndirect fnVal cc args ret nextOpt unwindOpt)
        (.Call mFnVal cc mArgs mRet
          (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)))
  | «return» :
      TermInst T bundle prog tbl env .Return .Return
  | startUnwind (payload : PolyValueExpr) (ub : Nat) (mPay : ValueExpr) :
      ValueInst T bundle prog tbl env payload mPay →
      TermInst T bundle prog tbl env (.StartUnwind payload ub) (.StartUnwind mPay ⟨mkName ub⟩)
  | stopUnwind (nb : Nat) :
      TermInst T bundle prog tbl env (.StopUnwind nb) (.StopUnwind ⟨mkName nb⟩)
  | resumeUnwind :
      TermInst T bundle prog tbl env .ResumeUnwind .ResumeUnwind

/-- Relational judgment for lowered statement lists (`instantiatePolyFunction?`),
    allowing skipped non-entry `.Validate (.Local lid) false` statements when the local
    type has no safe pointers. -/
inductive StmtListInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty) :
    List PolyStatement → List Statement → Prop where
  | nil : StmtListInst T bundle prog tbl env fnLocals [] []
  | cons (s : PolyStatement) (ss : List PolyStatement) (ms : Statement) (mss : List Statement) :
      StmtInst T bundle prog tbl env s ms →
      StmtListInst T bundle prog tbl env fnLocals ss mss →
      StmtListInst T bundle prog tbl env fnLocals (s :: ss) (ms :: mss)
  | skipNoSafePtrValidate (lid : Nat) (lty : Ty) (ss : List PolyStatement) (mss : List Statement) :
      fnLocals.get ⟨mkName lid⟩ = some lty →
      (!tyHasSafePtr lty) = true →
      StmtListInst T bundle prog tbl env fnLocals ss mss →
      StmtListInst T bundle prog tbl env fnLocals (.Validate (.Local lid) false :: ss) mss

theorem StmtListInst.of_listRel
    {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {mss : List Statement}
    (h : ListRel (StmtInst T bundle prog tbl env) ss mss) :
    StmtListInst T bundle prog tbl env fnLocals ss mss := by
  induction h with
  | nil => exact StmtListInst.nil
  | cons hst _ ih => exact StmtListInst.cons _ _ _ _ hst ih

theorem StmtListInst.to_listRel_of_no_local_nonEntry_validate
    {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss : List PolyStatement} {mss : List Statement}
    (h : StmtListInst T bundle prog tbl env fnLocals ss mss)
    (hno : ∀ lid, .Validate (.Local lid) false ∉ ss) :
    ListRel (StmtInst T bundle prog tbl env) ss mss := by
  induction h with
  | nil => exact ListRel.nil
  | cons _ _ _ _ hst _ ih =>
    exact ListRel.cons hst (ih (fun lid hm => hno lid (List.mem_cons_of_mem _ hm)))
  | skipNoSafePtrValidate lid _ _ _ _ _ _ =>
    exact absurd (List.mem_cons_self ..) (hno lid)

theorem StmtListInst.append
    {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss1 ss2 : List PolyStatement} {mss1 mss2 : List Statement}
    (h1 : StmtListInst T bundle prog tbl env fnLocals ss1 mss1)
    (h2 : StmtListInst T bundle prog tbl env fnLocals ss2 mss2) :
    StmtListInst T bundle prog tbl env fnLocals (ss1 ++ ss2) (mss1 ++ mss2) := by
  induction h1 with
  | nil => exact h2
  | cons s ss ms mss hst _ ih => exact StmtListInst.cons s (ss ++ ss2) ms (mss ++ mss2) hst ih
  | skipNoSafePtrValidate lid lty ss mss hloc hno _ ih =>
    exact StmtListInst.skipNoSafePtrValidate lid lty (ss ++ ss2) (mss ++ mss2) hloc hno ih

theorem StmtListInst.split_append
    {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {fnLocals : SpecMap LocalName Ty}
    {ss1 ss2 : List PolyStatement} {mss : List Statement}
    (h : StmtListInst T bundle prog tbl env fnLocals (ss1 ++ ss2) mss) :
    ∃ mss1 mss2, mss = mss1 ++ mss2 ∧
      StmtListInst T bundle prog tbl env fnLocals ss1 mss1 ∧
      StmtListInst T bundle prog tbl env fnLocals ss2 mss2 := by
  induction ss1 generalizing mss with
  | nil => exact ⟨[], mss, rfl, StmtListInst.nil, h⟩
  | cons s ss1' ih =>
    cases h with
    | cons _ _ ms mss' hst hrest =>
      obtain ⟨mss1, mss2, hmss', h1, h2⟩ := ih hrest
      exact ⟨ms :: mss1, mss2, by rw [hmss']; rfl, StmtListInst.cons s ss1' ms mss1 hst h1, h2⟩
    | skipNoSafePtrValidate lid lty _ _ hloc hno hrest =>
      obtain ⟨mss1, mss2, hmss, h1, h2⟩ := ih hrest
      exact ⟨mss1, mss2, hmss, StmtListInst.skipNoSafePtrValidate lid lty ss1' mss1 hloc hno h1, h2⟩

/-- Relational judgment for lowered `PolyBasicBlock`. -/
structure BlockInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (env : MonoEnv) (fnLocals : SpecMap LocalName Ty)
    (pbb : PolyBasicBlock) (bb : BasicBlock) : Prop where
  stmts_ok : StmtListInst T bundle prog tbl env fnLocals pbb.statements bb.statements
  term_ok  : TermInst T bundle prog tbl env pbb.terminator bb.terminator
  kind_eq  : bb.kind = pbb.kind

/-- Structural instantiation judgment for standard LLBC polymorphic functions
    (with `specialOp? = none`, `promotedLocals = []`, and `constInitKind = .None`). -/
structure StandardFunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) : Prop where
  args_eq   : fn.args = pf.args.map (fun id => ⟨mkName id⟩)
  ret_eq    : fn.ret = ⟨mkName pf.ret⟩
  start_eq  : fn.start = ⟨mkName pf.start⟩
  cc_eq     : fn.calling_convention = pf.callingConvention
  iw_eq     : fn.implicit_writes = pf.implicitWrites
  locals_ok : ∀ (lid : Nat) (pty : PolyTyId), (lid, pty) ∈ pf.locals → ∃ rty,
    resolvePoly? T bundle env pty false = .ok rty ∧
    fn.locals.get ⟨mkName lid⟩ = some rty.ty
  blocks_ok : ∀ (bid : Nat) (pbb : PolyBasicBlock), (bid, pbb) ∈ pf.blocks → ∃ bb,
    fn.blocks.get ⟨mkName bid⟩ = some bb ∧
    BlockInst T bundle prog tbl env fn.locals pbb bb

/-- Full per-key instantiation judgment covering standard LLBC functions plus
    `specialOp?` intrinsics and `promotedLocals`/`constInitKind` functions via `MonoSpec`. -/
inductive FunInst (T : Type) [Target T] (bundle : PolyBundle) (prog : Program)
    (tbl : MonoTables) (pf : PolyFunction) (env : MonoEnv) (fn : Function) : Prop where
  | standard :
      pf.specialOp? = none →
      pf.promotedLocals = [] →
      pf.constInitKind = .None →
      StandardFunInst T bundle prog tbl pf env fn →
      FunInst T bundle prog tbl pf env fn
  | specialOp (sop : String) :
      pf.specialOp? = some sop →
      MiniRust.Poly.SpecialOpFunInst T bundle prog tbl pf env fn sop →
      FunInst T bundle prog tbl pf env fn
  | promoted (key : MonoKey) :
      pf.specialOp? = none →
      (pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None) →
      key.funId = pf.id →
      key.env = env →
      MiniRust.Poly.FunInst T bundle prog tbl pf key fn →
      FunInst T bundle prog tbl pf env fn

theorem FunInst.asStandard {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : FunInst T bundle prog tbl pf env fn)
    (hsop : pf.specialOp? = none) (hprom : pf.promotedLocals = [])
    (hcik : pf.constInitKind = .None) :
    StandardFunInst T bundle prog tbl pf env fn := by
  cases h with
  | standard _ _ _ hs => exact hs
  | specialOp sop h1 _ => rw [hsop] at h1; cases h1
  | promoted _ _ h2 _ _ _ =>
    rcases h2 with hne | hne
    · exact absurd hprom hne
    · exact absurd hcik hne

/-- Bridge `MiniRust.Poly.StandardFunInst` (with `promotedSubs := []`, `inStaticInit := false`)
    to `LLBC.Poly.StandardFunInst` when each block satisfies `LLBC.Poly.BlockInst`. -/
theorem StandardFunInst.of_monoSpec {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {pf : PolyFunction} {env : MonoEnv} {fn : Function}
    (h : MiniRust.Poly.StandardFunInst T bundle prog tbl pf env [] false fn)
    (hblocks : ∀ bid pbb bb, (bid, pbb) ∈ pf.blocks → fn.blocks.get ⟨mkName bid⟩ = some bb →
      MiniRust.Poly.BlockInst T bundle prog tbl env [] pf.locals false fn.blocks fn.locals pbb bb →
      BlockInst T bundle prog tbl env fn.locals pbb bb) :
    StandardFunInst T bundle prog tbl pf env fn where
  args_eq := h.args_eq
  ret_eq := h.ret_eq
  start_eq := h.start_eq
  cc_eq := h.cc_eq
  iw_eq := h.iw_eq
  locals_ok := h.locals_ok
  blocks_ok bid pbb hmem :=
    let ⟨bb, hget, hb⟩ := h.blocks_ok bid pbb hmem
    ⟨bb, hget, hblocks bid pbb bb hmem hget hb⟩

end RelationalJudgments

end LLBC.Poly
