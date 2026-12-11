import PolyMiniRust.Monomorphize
import PolyMiniRust.HasRepr
import Tools.LayoutCompute
import Proofs.PolyMiniRust.Proofs

/-!
# Relational Monomorphization Specification and `RawSub` Monotonicity (`LLBC.Poly.MonoSound`)

Defines the ordering/LawfulBEq/EquivBEq/loop infrastructure, `MonoTables`, `MonoState.RawSub`,
`MonoState.Sub`, `MonoTables.Embedded`, relational per-key monomorphization judgments
(`FunInst`, `StandardFunInst`, `BlockInst`, `StmtListInst`, `StmtInst`, `TermInst`, `ArgInst`,
`PlaceInstCore`, `PlaceInst`, `ValueListInst`, `ValueInst`, `ConstInst`, `CalleeInst`), and
`MonoState.RawSub` preservation through `instantiateFunction?_rawSub`.
-/

namespace LLBC.Poly

open MiniRust.Poly
open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName VTableName TraitName TraitMethodName
  LocalName BbName Offset Target)

/-! ## Section 1: Ordering, `SpecMap`, `LawfulBEq`, and Loop Invariant Helpers -/

section OrdAndSpecMap

private theorem ord_then_eq (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd FnName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd FnName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd GlobalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd GlobalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd VTableName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd VTableName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

instance : Std.OrientedOrd BbName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq, ord_then_eq]
    exact Std.OrientedOrd.eq_swap

instance : Std.LawfulEqOrd BbName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq]
    exact Std.ReflOrd.compare_self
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
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil, List.find?, hncmp]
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
    subst heq
    exact hmem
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

private theorem bool_rec_false_eq_true {x y : Bool} (h : Bool.rec false y x = true) :
    x = true ∧ y = true := by
  cases x <;> simp_all

private theorem bool_rec_false_self {x y : Bool} (hx : x = true) (hy : y = true) :
    Bool.rec false y x = true := by
  subst hx; subst hy; rfl

instance : LawfulBEq Signedness where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Mutability where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq CallingConvention where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

instance : LawfulBEq Name where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq Size where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq Align where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq TraitName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq FnName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq GlobalName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq VTableName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq LocalName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq BbName where
  eq_of_beq {a b} h := by
    cases a with | mk r1 => cases b with | mk r2 =>
    change (r1 == r2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with | mk r =>
    change (r == r) = true
    exact beq_self_eq_true r

instance : LawfulBEq IntType where
  eq_of_beq {a b} h := by
    cases a with | mk s1 z1 => cases b with | mk s2 z2 =>
    change Bool.rec false (z1 == z2) (s1 == s2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
    rw [beq_iff_eq] at h1 h2; rw [h1, h2]
  rfl {a} := by
    cases a with | mk s z =>
    change Bool.rec false (z == z) (s == s) = true
    exact bool_rec_false_self (beq_self_eq_true s) (beq_self_eq_true z)

instance : LawfulBEq PrimPattern where
  eq_of_beq {a b} h := by
    cases a with
    | PatternedInt n1 =>
      cases b with
      | PatternedInt n2 =>
        change (n1 == n2) = true at h
        rw [beq_iff_eq] at h; rw [h]
      | PatternedPtrNonNull => cases h
    | PatternedPtrNonNull =>
      cases b with
      | PatternedInt _ => cases h
      | PatternedPtrNonNull => rfl
  rfl {a} := by
    cases a with
    | PatternedInt n => change (n == n) = true; exact beq_self_eq_true n
    | PatternedPtrNonNull => rfl

instance : LawfulBEq TupleHeadLayout where
  eq_of_beq {a b} h := by
    cases a with | mk e1 a1 p1 => cases b with | mk e2 a2 p2 =>
    change Bool.rec false (Bool.rec false (p1 == p2) (a1 == a2)) (e1 == e2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h23⟩
    rcases bool_rec_false_eq_true h23 with ⟨h2, h3⟩
    rw [beq_iff_eq] at h1 h2 h3; rw [h1, h2, h3]
  rfl {a} := by
    cases a with | mk e al p =>
    change Bool.rec false (Bool.rec false (p == p) (al == al)) (e == e) = true
    exact bool_rec_false_self (beq_self_eq_true e)
      (bool_rec_false_self (beq_self_eq_true al) (beq_self_eq_true p))

instance : LawfulBEq PointerMetaKind where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · rfl
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rfl
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rename_i n1 n2
      change (n1 == n2) = true at h
      rw [beq_iff_eq] at h; rw [h]
  rfl {a} := by
    cases a with
    | None => rfl
    | ElementCount => rfl
    | VTablePointer n => change (n == n) = true; exact beq_self_eq_true n

private theorem layoutStrategy_beq_self (l : LayoutStrategy) : (l == l) = true := by
  induction l with
  | Sized s a =>
    change Bool.rec false (a == a) (s == s) = true
    exact bool_rec_false_self (beq_self_eq_true s) (beq_self_eq_true a)
  | Slice s a =>
    change Bool.rec false (a == a) (s == s) = true
    exact bool_rec_false_self (beq_self_eq_true s) (beq_self_eq_true a)
  | TraitObject n =>
    change (n == n) = true; exact beq_self_eq_true n
  | Tuple h t ih =>
    change Bool.rec false (t == t) (h == h) = true
    exact bool_rec_false_self (beq_self_eq_true h) ih

private theorem layoutStrategy_eq_of_beq :
    ∀ {l1 l2 : LayoutStrategy}, (l1 == l2) = true → l1 = l2
  | .Sized s1 a1, .Sized s2 a2, h => by
    change Bool.rec false (a1 == a2) (s1 == s2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
    rw [beq_iff_eq] at h1 h2; rw [h1, h2]
  | .Slice s1 a1, .Slice s2 a2, h => by
    change Bool.rec false (a1 == a2) (s1 == s2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
    rw [beq_iff_eq] at h1 h2; rw [h1, h2]
  | .TraitObject n1, .TraitObject n2, h => by
    change (n1 == n2) = true at h
    rw [beq_iff_eq] at h; rw [h]
  | .Tuple h1 t1, .Tuple h2 t2, h => by
    change Bool.rec false (t1 == t2) (h1 == h2) = true at h
    rcases bool_rec_false_eq_true h with ⟨ha, hb⟩
    rw [beq_iff_eq] at ha; rw [ha, layoutStrategy_eq_of_beq hb]
  | .Sized .., .Slice .., h | .Sized .., .TraitObject .., h | .Sized .., .Tuple .., h
  | .Slice .., .Sized .., h | .Slice .., .TraitObject .., h | .Slice .., .Tuple .., h
  | .TraitObject .., .Sized .., h | .TraitObject .., .Slice .., h | .TraitObject .., .Tuple .., h
  | .Tuple .., .Sized .., h | .Tuple .., .Slice .., h | .Tuple .., .TraitObject .., h => by
    cases h

instance : LawfulBEq LayoutStrategy where
  eq_of_beq h := layoutStrategy_eq_of_beq h
  rfl := layoutStrategy_beq_self _

private theorem unsafeCellStrategy_beq_self (u : UnsafeCellStrategy) : (u == u) = true := by
  induction u with
  | Sized c => change (c == c) = true; exact beq_self_eq_true c
  | Slice c => change (c == c) = true; exact beq_self_eq_true c
  | TraitObject => rfl
  | Tuple hc tc ih =>
    change Bool.rec false (tc == tc) (hc == hc) = true
    exact bool_rec_false_self (beq_self_eq_true hc) ih

private theorem unsafeCellStrategy_eq_of_beq :
    ∀ {u1 u2 : UnsafeCellStrategy}, (u1 == u2) = true → u1 = u2
  | .Sized c1, .Sized c2, h => by change (c1 == c2) = true at h; rw [beq_iff_eq] at h; rw [h]
  | .Slice c1, .Slice c2, h => by change (c1 == c2) = true at h; rw [beq_iff_eq] at h; rw [h]
  | .TraitObject, .TraitObject, _ => rfl
  | .Tuple h1 t1, .Tuple h2 t2, h => by
    change Bool.rec false (t1 == t2) (h1 == h2) = true at h
    rcases bool_rec_false_eq_true h with ⟨ha, hb⟩
    rw [beq_iff_eq] at ha; rw [ha, unsafeCellStrategy_eq_of_beq hb]
  | .Sized .., .Slice .., h | .Sized .., .TraitObject, h | .Sized .., .Tuple .., h
  | .Slice .., .Sized .., h | .Slice .., .TraitObject, h | .Slice .., .Tuple .., h
  | .TraitObject, .Sized .., h | .TraitObject, .Slice .., h | .TraitObject, .Tuple .., h
  | .Tuple .., .Sized .., h | .Tuple .., .Slice .., h | .Tuple .., .TraitObject, h => by
    cases h

instance : LawfulBEq UnsafeCellStrategy where
  eq_of_beq h := unsafeCellStrategy_eq_of_beq h
  rfl := unsafeCellStrategy_beq_self _

instance : LawfulBEq PointeeInfo where
  eq_of_beq {a b} h := by
    cases a with | mk l1 i1 u1 f1 p1 => cases b with | mk l2 i2 u2 f2 p2 =>
    change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (p1 == p2) (f1 == f2)) (u1 == u2)) (i1 == i2)) (l1 == l2) = true at h
    rcases bool_rec_false_eq_true h with ⟨h1, h2345⟩
    rcases bool_rec_false_eq_true h2345 with ⟨h2, h345⟩
    rcases bool_rec_false_eq_true h345 with ⟨h3, h45⟩
    rcases bool_rec_false_eq_true h45 with ⟨h4, h5⟩
    rw [beq_iff_eq] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  rfl {a} := by
    cases a with | mk l i u f p =>
    change Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (p == p) (f == f)) (u == u)) (i == i)) (l == l) = true
    exact bool_rec_false_self (beq_self_eq_true l)
      (bool_rec_false_self (beq_self_eq_true i)
        (bool_rec_false_self (beq_self_eq_true u)
          (bool_rec_false_self (beq_self_eq_true f) (beq_self_eq_true p))))

instance : LawfulBEq PtrType where
  eq_of_beq {a b} h := by
    cases a <;> cases b
    · rename_i m1 p1 m2 p2
      change Bool.rec false (p1 == p2) (m1 == m2) = true at h
      rcases bool_rec_false_eq_true h with ⟨h1, h2⟩
      rw [beq_iff_eq] at h1 h2; rw [h1, h2]
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rename_i p1 p2
      change (p1 == p2) = true at h; rw [beq_iff_eq] at h; rw [h]
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rename_i m1 m2
      change (m1 == m2) = true at h; rw [beq_iff_eq] at h; rw [h]
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rfl
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · change false = true at h; cases h
    · rename_i t1 t2
      change (t1 == t2) = true at h; rw [beq_iff_eq] at h; rw [h]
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
    change (e == e) = true
    exact beq_self_eq_true e

mutual
  private theorem discriminator_beq_self : ∀ (d : Discriminator), Discriminator.beq d d = true
    | .Known _ => by simp [Discriminator.beq]
    | .Invalid => by simp [Discriminator.beq]
    | .Branch o t f ⟨e⟩ => by
      simp [Discriminator.beq, discriminator_beq_self f, discriminator_beqChildren_self e]

  private theorem discriminator_beqChildren_self :
      ∀ (xs : List ((Int × Int) × Discriminator)), Discriminator.beqChildren xs xs = true
    | [] => by simp [Discriminator.beqChildren]
    | (k, d) :: r => by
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
    | .PatternedPrim t p => by simp [Ty.beq, ty_beq_self t]
    | .Tuple f l u => by simp [Ty.beq, ty_beqFields_self f, ty_beqOpt_self u]
    | .Array e c => by simp [Ty.beq, ty_beq_self e]
    | .Slice e => by simp [Ty.beq, ty_beq_self e]
    | .Union f c s a => by simp [Ty.beq, ty_beqFields_self f]
    | .Enum ⟨v⟩ dt disc s a => by
      have hd : (disc == disc) = true := beq_self_eq_true disc
      simp [Ty.beq, ty_beqVariantEntries_self v]

  private theorem variant_beq_self : ∀ (v : Variant), Variant.beq v v = true
    | ⟨t, tag⟩ => by simp [Variant.beq, ty_beq_self t]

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
      simp only [Ty.beq] at h
      rw [ty_eq_of_beq h]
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
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq] at h
    · rfl
    · cases h
    · cases h
    · cases h
    · congr 1; exact Nat.eq_of_beq_eq_true h
    · cases h
    · cases h
    · cases h
    · rfl
  rfl {a} := by
    cases a with
    | noop | unknown => rfl
    | concreteImpl n => exact beq_self_eq_true n

mutual
  private theorem pointeeOnlyTree_beq_self :
      ∀ (t : PointeeOnlyTree), PointeeOnlyTree.beq t t = true
    | .plain | .pointeeOnly => rfl
    | .array a => pointeeOnlyTree_beq_self a
    | .fields fs => pointeeOnlyTree_beqList_self fs
    | .variants vs => pointeeOnlyTree_beqVarList_self vs

  private theorem pointeeOnlyTree_beqList_self :
      ∀ (ts : List PointeeOnlyTree), PointeeOnlyTree.beqList ts ts = true
    | [] => rfl
    | t :: ts => by
      simp [PointeeOnlyTree.beqList, pointeeOnlyTree_beq_self t, pointeeOnlyTree_beqList_self ts]

  private theorem pointeeOnlyTree_beqVarList_self :
      ∀ (vs : List (Int × List PointeeOnlyTree)), PointeeOnlyTree.beqVarList vs vs = true
    | [] => rfl
    | (d, fs) :: vs => by
      simp [PointeeOnlyTree.beqVarList, pointeeOnlyTree_beqList_self fs,
        pointeeOnlyTree_beqVarList_self vs]
end

mutual
  private theorem pointeeOnlyTree_eq_of_beq :
      ∀ {t1 t2 : PointeeOnlyTree}, PointeeOnlyTree.beq t1 t2 = true → t1 = t2
    | .plain, .plain, _ | .pointeeOnly, .pointeeOnly, _ => rfl
    | .array a1, .array a2, h => congrArg PointeeOnlyTree.array (pointeeOnlyTree_eq_of_beq h)
    | .fields f1, .fields f2, h => congrArg PointeeOnlyTree.fields (pointeeOnlyTree_eq_of_beqList h)
    | .variants v1, .variants v2, h => congrArg PointeeOnlyTree.variants (pointeeOnlyTree_eq_of_beqVarList h)
    | .plain, .pointeeOnly, h | .plain, .array _, h | .plain, .fields _, h | .plain, .variants _, h
    | .pointeeOnly, .plain, h | .pointeeOnly, .array _, h | .pointeeOnly, .fields _, h | .pointeeOnly, .variants _, h
    | .array _, .plain, h | .array _, .pointeeOnly, h | .array _, .fields _, h | .array _, .variants _, h
    | .fields _, .plain, h | .fields _, .pointeeOnly, h | .fields _, .array _, h | .fields _, .variants _, h
    | .variants _, .plain, h | .variants _, .pointeeOnly, h | .variants _, .array _, h | .variants _, .fields _, h => by
      simp [PointeeOnlyTree.beq] at h

  private theorem pointeeOnlyTree_eq_of_beqList :
      ∀ {xs ys : List PointeeOnlyTree}, PointeeOnlyTree.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [PointeeOnlyTree.beqList, Bool.and_eq_true] at h
      rw [pointeeOnlyTree_eq_of_beq h.1, pointeeOnlyTree_eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [PointeeOnlyTree.beqList] at h

  private theorem pointeeOnlyTree_eq_of_beqVarList :
      ∀ {xs ys : List (Int × List PointeeOnlyTree)}, PointeeOnlyTree.beqVarList xs ys = true → xs = ys
    | [], [], _ => rfl
    | (d1, f1) :: xs, (d2, f2) :: ys, h => by
      simp only [PointeeOnlyTree.beqVarList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, pointeeOnlyTree_eq_of_beqList h.1.2, pointeeOnlyTree_eq_of_beqVarList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [PointeeOnlyTree.beqVarList] at h
end

instance : LawfulBEq PointeeOnlyTree where
  eq_of_beq h := pointeeOnlyTree_eq_of_beq h
  rfl := pointeeOnlyTree_beq_self _

mutual
  private theorem reprCNicheTree_beq_self :
      ∀ (t : ReprCNicheTree), ReprCNicheTree.beq t t = true
    | .none => rfl
    | .enumTag o s ivs => by simp [ReprCNicheTree.beq]
    | .array a => reprCNicheTree_beq_self a
    | .fields fs => reprCNicheTree_beqFieldList_self fs
    | .singlePayload a => reprCNicheTree_beq_self a
    | .nicheEnum o s ivs => by simp [ReprCNicheTree.beq]

  private theorem reprCNicheTree_beqFieldList_self :
      ∀ (fs : List (Int × Int × ReprCNicheTree)), ReprCNicheTree.beqFieldList fs fs = true
    | [] => rfl
    | (o, s, t) :: fs => by
      simp [ReprCNicheTree.beqFieldList, reprCNicheTree_beq_self t, reprCNicheTree_beqFieldList_self fs]
end

mutual
  private theorem reprCNicheTree_eq_of_beq :
      ∀ {t1 t2 : ReprCNicheTree}, ReprCNicheTree.beq t1 t2 = true → t1 = t2
    | .none, .none, _ => rfl
    | .enumTag o1 s1 i1, .enumTag o2 s2 i2, h => by
      simp only [ReprCNicheTree.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, h.2]
    | .array a1, .array a2, h => congrArg ReprCNicheTree.array (reprCNicheTree_eq_of_beq h)
    | .fields f1, .fields f2, h => congrArg ReprCNicheTree.fields (reprCNicheTree_eq_of_beqFieldList h)
    | .singlePayload a1, .singlePayload a2, h =>
      congrArg ReprCNicheTree.singlePayload (reprCNicheTree_eq_of_beq h)
    | .nicheEnum o1 s1 i1, .nicheEnum o2 s2 i2, h => by
      simp only [ReprCNicheTree.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, h.2]
    | .none, .enumTag .., h | .none, .array _, h | .none, .fields _, h | .none, .singlePayload _, h | .none, .nicheEnum .., h
    | .enumTag .., .none, h | .enumTag .., .array _, h | .enumTag .., .fields _, h | .enumTag .., .singlePayload _, h | .enumTag .., .nicheEnum .., h
    | .array _, .none, h | .array _, .enumTag .., h | .array _, .fields _, h | .array _, .singlePayload _, h | .array _, .nicheEnum .., h
    | .fields _, .none, h | .fields _, .enumTag .., h | .fields _, .array _, h | .fields _, .singlePayload _, h | .fields _, .nicheEnum .., h
    | .singlePayload _, .none, h | .singlePayload _, .enumTag .., h | .singlePayload _, .array _, h | .singlePayload _, .fields _, h | .singlePayload _, .nicheEnum .., h
    | .nicheEnum .., .none, h | .nicheEnum .., .enumTag .., h | .nicheEnum .., .array _, h | .nicheEnum .., .fields _, h | .nicheEnum .., .singlePayload _, h => by
      simp [ReprCNicheTree.beq] at h

  private theorem reprCNicheTree_eq_of_beqFieldList :
      ∀ {xs ys : List (Int × Int × ReprCNicheTree)}, ReprCNicheTree.beqFieldList xs ys = true → xs = ys
    | [], [], _ => rfl
    | (o1, s1, t1) :: xs, (o2, s2, t2) :: ys, h => by
      simp only [ReprCNicheTree.beqFieldList, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, reprCNicheTree_eq_of_beq h.1.2, reprCNicheTree_eq_of_beqFieldList h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [ReprCNicheTree.beqFieldList] at h
end

instance : LawfulBEq ReprCNicheTree where
  eq_of_beq h := reprCNicheTree_eq_of_beq h
  rfl := reprCNicheTree_beq_self _

mutual
  private theorem nominalTyKey_beq_self :
      ∀ (k : NominalTyKey), NominalTyKey.beq k k = true
    | .int _ | .bool | .char | .rawByte | .never | .unknown => by simp [NominalTyKey.beq]
    | .ref _ p => by simp [NominalTyKey.beq, nominalTyKey_beq_self p]
    | .box p a? => by
      simp [NominalTyKey.beq, nominalTyKey_beq_self p, nominalTyKey_beqOpt_self a?]
    | .nonNull p | .dynMetadata p | .slice p | .ptrMetadata p =>
      nominalTyKey_beq_self p
    | .array e _ | .pattern e _ => by simp [NominalTyKey.beq, nominalTyKey_beq_self e]
    | .adt _ ts _ => by simp [NominalTyKey.beq, nominalTyKey_beqList_self ts]

  private theorem nominalTyKey_beqOpt_self :
      ∀ (a? : Option NominalTyKey), NominalTyKey.beqOpt a? a? = true
    | none => rfl
    | some a => nominalTyKey_beq_self a

  private theorem nominalTyKey_beqList_self :
      ∀ (ts : List NominalTyKey), NominalTyKey.beqList ts ts = true
    | [] => rfl
    | t :: ts => by
      simp [NominalTyKey.beqList, nominalTyKey_beq_self t, nominalTyKey_beqList_self ts]
end

mutual
  private theorem nominalTyKey_eq_of_beq :
      ∀ {k1 k2 : NominalTyKey}, NominalTyKey.beq k1 k2 = true → k1 = k2
    | .int a, k2, h => by
      cases k2 with
      | int b => simp only [NominalTyKey.beq, beq_iff_eq] at h; rw [h]
      | _ => cases h
    | .bool, k2, h => by cases k2 <;> first | rfl | cases h
    | .char, k2, h => by cases k2 <;> first | rfl | cases h
    | .rawByte, k2, h => by cases k2 <;> first | rfl | cases h
    | .never, k2, h => by cases k2 <;> first | rfl | cases h
    | .unknown, k2, h => by cases k2 <;> first | rfl | cases h
    | .ref m1 p1, k2, h => by
      cases k2 with
      | ref m2 p2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => cases h
    | .box p1 a1, k2, h => by
      cases k2 with
      | box p2 a2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true] at h
        rw [nominalTyKey_eq_of_beq h.1, nominalTyKey_eq_of_beqOpt h.2]
      | _ => cases h
    | .nonNull p1, k2, h => by
      cases k2 with
      | nonNull p2 => exact congrArg NominalTyKey.nonNull (nominalTyKey_eq_of_beq h)
      | _ => cases h
    | .dynMetadata p1, k2, h => by
      cases k2 with
      | dynMetadata p2 => exact congrArg NominalTyKey.dynMetadata (nominalTyKey_eq_of_beq h)
      | _ => cases h
    | .array e1 l1, k2, h => by
      cases k2 with
      | array e2 l2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => cases h
    | .slice e1, k2, h => by
      cases k2 with
      | slice e2 => exact congrArg NominalTyKey.slice (nominalTyKey_eq_of_beq h)
      | _ => cases h
    | .pattern b1 p1, k2, h => by
      cases k2 with
      | pattern b2 p2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, nominalTyKey_eq_of_beq h.2]
      | _ => cases h
    | .ptrMetadata p1, k2, h => by
      cases k2 with
      | ptrMetadata p2 => exact congrArg NominalTyKey.ptrMetadata (nominalTyKey_eq_of_beq h)
      | _ => cases h
    | .adt d1 ts1 cs1, k2, h => by
      cases k2 with
      | adt d2 ts2 cs2 =>
        simp only [NominalTyKey.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1, h.1.2, nominalTyKey_eq_of_beqList h.2]
      | _ => cases h

  private theorem nominalTyKey_eq_of_beqOpt :
      ∀ {a1 a2 : Option NominalTyKey}, NominalTyKey.beqOpt a1 a2 = true → a1 = a2
    | none, none, _ => rfl
    | some a1, some a2, h => congrArg some (nominalTyKey_eq_of_beq h)
    | none, some _, h | some _, none, h => by cases h

  private theorem nominalTyKey_eq_of_beqList :
      ∀ {xs ys : List NominalTyKey}, NominalTyKey.beqList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [NominalTyKey.beqList, Bool.and_eq_true] at h
      rw [nominalTyKey_eq_of_beq h.1, nominalTyKey_eq_of_beqList h.2]
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

instance : LawfulBEq NominalTyKey where
  eq_of_beq h := nominalTyKey_eq_of_beq h
  rfl := nominalTyKey_beq_self _

/-! ### `ReflBEq` / `EquivBEq` for `ResolvedTy`, `ResolvedTraitRef`, `MonoEnv`, `MonoKey`, `VTableMonoKey`
(Note: `LawfulBEq` does not hold for these types because `BEq ResolvedTy` omits `isCycleStub`,
`poTree`, and `dynAssocDestructs`; `ResolvedTy.beqExact` omits `isCycleStub`;
`ResolvedTraitRef.beq` omits `assocDestructs` and compares `ResolvedTy` via `BEq`;
and `dynAssocArgKeysMatch`/`dynAssocValKeysMatch` normalize all-`none`/all-`.unknown` lists.) -/

mutual
  private theorem dynAssocVal_beq_self :
      ∀ (a : DynAssocVal), DynAssocVal.beq a a = true
    | .val t p po nt pt da dd ak vk nk ru ruu => by
      change (t == t && p == p && po == po && nt == nt && DynAssocVal.beqList da da &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) &&
        (normDynAssocValKeys vk == normDynAssocValKeys vk) && nk == nk &&
        ru.getD p.unpin == ru.getD p.unpin && ruu.getD p.unpin == ruu.getD p.unpin) = true
      simp [dynAssocVal_beqList_self da]

  private theorem dynAssocVal_beqOpt_self :
      ∀ (a : Option DynAssocVal), DynAssocVal.beqOpt a a = true
    | none => rfl
    | some a => dynAssocVal_beq_self a

  private theorem dynAssocVal_beqList_self :
      ∀ (xs : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqList xs xs = true
    | [] => rfl
    | (a, b, sp, v) :: rest => by
      simp [DynAssocVal.beqList, dynAssocVal_beqOpt_self v, dynAssocVal_beqList_self rest]
end

mutual
  private theorem dynAssocVal_beq_symm :
      ∀ (a b : DynAssocVal), DynAssocVal.beq a b = true → DynAssocVal.beq b a = true
    | .val t1 p1 po1 nt1 _ da1 _ ak1 vk1 nk1 ru1 ruu1,
      .val t2 p2 po2 nt2 _ da2 _ ak2 vk2 nk2 ru2 ruu2, h => by
      change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && DynAssocVal.beqList da1 da2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
        ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at h
      change (t2 == t1 && p2 == p1 && po2 == po1 && nt2 == nt1 && DynAssocVal.beqList da2 da1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk1) && nk2 == nk1 &&
        ru2.getD p2.unpin == ru1.getD p1.unpin && ruu2.getD p2.unpin == ruu1.getD p1.unpin) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.symm, h.1.1.1.1.1.1.1.1.2.symm⟩,
        h.1.1.1.1.1.1.1.2.symm⟩, h.1.1.1.1.1.1.2.symm⟩,
        dynAssocVal_beqList_symm da1 da2 h.1.1.1.1.1.2⟩,
        h.1.1.1.1.2.symm⟩, h.1.1.1.2.symm⟩, h.1.1.2.symm⟩, h.1.2.symm⟩, h.2.symm⟩

  private theorem dynAssocVal_beqOpt_symm :
      ∀ (a b : Option DynAssocVal), DynAssocVal.beqOpt a b = true → DynAssocVal.beqOpt b a = true
    | none, none, _ => rfl
    | some a, some b, h => dynAssocVal_beq_symm a b h
    | none, some _, h | some _, none, h => by cases h

  private theorem dynAssocVal_beqList_symm :
      ∀ (xs ys : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqList xs ys = true → DynAssocVal.beqList ys xs = true
    | [], [], _ => rfl
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2, h => by
      simp only [DynAssocVal.beqList, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, h.1.1.2.symm⟩,
        dynAssocVal_beqOpt_symm v1 v2 h.1.2⟩, dynAssocVal_beqList_symm r1 r2 h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem dynAssocVal_beq_trans :
      ∀ (a b c : DynAssocVal),
        DynAssocVal.beq a b = true → DynAssocVal.beq b c = true → DynAssocVal.beq a c = true
    | .val t1 p1 po1 nt1 _ da1 _ ak1 vk1 nk1 ru1 ruu1,
      .val t2 p2 po2 nt2 _ da2 _ ak2 vk2 nk2 ru2 ruu2,
      .val t3 p3 po3 nt3 _ da3 _ ak3 vk3 nk3 ru3 ruu3, hab, hbc => by
      change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && DynAssocVal.beqList da1 da2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
        ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at hab
      change (t2 == t3 && p2 == p3 && po2 == po3 && nt2 == nt3 && DynAssocVal.beqList da2 da3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk3) && nk2 == nk3 &&
        ru2.getD p2.unpin == ru3.getD p3.unpin && ruu2.getD p2.unpin == ruu3.getD p3.unpin) = true at hbc
      change (t1 == t3 && p1 == p3 && po1 == po3 && nt1 == nt3 && DynAssocVal.beqList da1 da3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk3) && nk1 == nk3 &&
        ru1.getD p1.unpin == ru3.getD p3.unpin && ruu1.getD p1.unpin == ruu3.getD p3.unpin) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab.1.1.1.1.1.1.1.1.1.trans hbc.1.1.1.1.1.1.1.1.1,
        hab.1.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.2⟩,
        dynAssocVal_beqList_trans da1 da2 da3 hab.1.1.1.1.1.2 hbc.1.1.1.1.1.2⟩,
        hab.1.1.1.1.2.trans hbc.1.1.1.1.2⟩,
        hab.1.1.1.2.trans hbc.1.1.1.2⟩,
        hab.1.1.2.trans hbc.1.1.2⟩,
        hab.1.2.trans hbc.1.2⟩,
        hab.2.trans hbc.2⟩

  private theorem dynAssocVal_beqOpt_trans :
      ∀ (a b c : Option DynAssocVal),
        DynAssocVal.beqOpt a b = true → DynAssocVal.beqOpt b c = true → DynAssocVal.beqOpt a c = true
    | none, none, none, _, _ => rfl
    | some a, some b, some c, hab, hbc => dynAssocVal_beq_trans a b c hab hbc
    | none, some _, _, hab, _ | some _, none, _, hab, _ => by cases hab
    | none, none, some _, _, hbc | some _, some _, none, _, hbc => by cases hbc

  private theorem dynAssocVal_beqList_trans :
      ∀ (xs ys zs : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqList xs ys = true → DynAssocVal.beqList ys zs = true →
        DynAssocVal.beqList xs zs = true
    | [], [], [], _, _ => rfl
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2, (a3, b3, sp3, v3) :: r3, hab, hbc => by
      simp only [DynAssocVal.beqList, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨⟨hab.1.1.1.1.trans hbc.1.1.1.1, hab.1.1.1.2.trans hbc.1.1.1.2⟩,
        hab.1.1.2.trans hbc.1.1.2⟩, dynAssocVal_beqOpt_trans v1 v2 v3 hab.1.2 hbc.1.2⟩,
        dynAssocVal_beqList_trans r1 r2 r3 hab.2 hbc.2⟩
    | [], _ :: _, _, hab, _ | _ :: _, [], _, hab, _ => by cases hab
    | [], [], _ :: _, _, hbc | _ :: _, _ :: _, [], _, hbc => by cases hbc
end

mutual
  private theorem dynAssocVal_beqExact_self :
      ∀ (a : DynAssocVal), DynAssocVal.beqExact a a = true
    | .val t p po nt pt da dd ak vk nk ru ruu => by
      change (t == t && p == p && po == po && nt == nt && pt == pt &&
        DynAssocVal.beqListExact da da && dd == dd &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) &&
        (normDynAssocValKeys vk == normDynAssocValKeys vk) && nk == nk &&
        ru.getD p.unpin == ru.getD p.unpin && ruu.getD p.unpin == ruu.getD p.unpin) = true
      simp [dynAssocVal_beqListExact_self da]

  private theorem dynAssocVal_beqOptExact_self :
      ∀ (a : Option DynAssocVal), DynAssocVal.beqOptExact a a = true
    | none => rfl
    | some a => dynAssocVal_beqExact_self a

  private theorem dynAssocVal_beqListExact_self :
      ∀ (xs : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqListExact xs xs = true
    | [] => rfl
    | (a, b, sp, v) :: rest => by
      simp [DynAssocVal.beqListExact, dynAssocVal_beqOptExact_self v,
        dynAssocVal_beqListExact_self rest]
end

private theorem resolvedTy_beq_self (a : ResolvedTy) : (a == a) = true := by
  change (a.ty == a.ty && a.pointee == a.pointee && a.isPointeeOnly == a.isPointeeOnly &&
    a.nicheTree == a.nicheTree && DynAssocVal.beqList a.dynAssocs a.dynAssocs &&
    (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys a.dynAssocArgKeys) &&
    (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys a.dynAssocValKeys) &&
    a.nominalKey == a.nominalKey &&
    a.isRawUnpin == a.isRawUnpin && a.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
  simp [dynAssocVal_beqList_self]

instance : ReflBEq ResolvedTy where
  rfl {a} := resolvedTy_beq_self a

instance : EquivBEq ResolvedTy where
  symm {a b} h := by
    have h' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
      a.nicheTree == b.nicheTree && DynAssocVal.beqList a.dynAssocs b.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys b.dynAssocArgKeys) &&
      (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys b.dynAssocValKeys) &&
      a.nominalKey == b.nominalKey &&
      a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    change (b.ty == a.ty && b.pointee == a.pointee && b.isPointeeOnly == a.isPointeeOnly &&
      b.nicheTree == a.nicheTree && DynAssocVal.beqList b.dynAssocs a.dynAssocs &&
      (normDynAssocArgKeys b.dynAssocArgKeys == normDynAssocArgKeys a.dynAssocArgKeys) &&
      (normDynAssocValKeys b.dynAssocValKeys == normDynAssocValKeys a.dynAssocValKeys) &&
      b.nominalKey == a.nominalKey &&
      b.isRawUnpin == a.isRawUnpin && b.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h'.1.1.1.1.1.1.1.1.1.symm, h'.1.1.1.1.1.1.1.1.2.symm⟩,
      h'.1.1.1.1.1.1.1.2.symm⟩, h'.1.1.1.1.1.1.2.symm⟩,
      dynAssocVal_beqList_symm _ _ h'.1.1.1.1.1.2⟩,
      h'.1.1.1.1.2.symm⟩, h'.1.1.1.2.symm⟩, h'.1.1.2.symm⟩, h'.1.2.symm⟩, h'.2.symm⟩
  trans {a b c} hab hbc := by
    have hab' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
      a.nicheTree == b.nicheTree && DynAssocVal.beqList a.dynAssocs b.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys b.dynAssocArgKeys) &&
      (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys b.dynAssocValKeys) &&
      a.nominalKey == b.nominalKey &&
      a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := hab
    have hbc' : (b.ty == c.ty && b.pointee == c.pointee && b.isPointeeOnly == c.isPointeeOnly &&
      b.nicheTree == c.nicheTree && DynAssocVal.beqList b.dynAssocs c.dynAssocs &&
      (normDynAssocArgKeys b.dynAssocArgKeys == normDynAssocArgKeys c.dynAssocArgKeys) &&
      (normDynAssocValKeys b.dynAssocValKeys == normDynAssocValKeys c.dynAssocValKeys) &&
      b.nominalKey == c.nominalKey &&
      b.isRawUnpin == c.isRawUnpin && b.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true := hbc
    simp only [Bool.and_eq_true, beq_iff_eq] at hab' hbc'
    change (a.ty == c.ty && a.pointee == c.pointee && a.isPointeeOnly == c.isPointeeOnly &&
      a.nicheTree == c.nicheTree && DynAssocVal.beqList a.dynAssocs c.dynAssocs &&
      (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys c.dynAssocArgKeys) &&
      (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys c.dynAssocValKeys) &&
      a.nominalKey == c.nominalKey &&
      a.isRawUnpin == c.isRawUnpin && a.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab'.1.1.1.1.1.1.1.1.1.trans hbc'.1.1.1.1.1.1.1.1.1,
      hab'.1.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.1.2⟩,
      hab'.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.2⟩,
      hab'.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.2⟩,
      dynAssocVal_beqList_trans _ _ _ hab'.1.1.1.1.1.2 hbc'.1.1.1.1.1.2⟩,
      hab'.1.1.1.1.2.trans hbc'.1.1.1.1.2⟩,
      hab'.1.1.1.2.trans hbc'.1.1.1.2⟩,
      hab'.1.1.2.trans hbc'.1.1.2⟩,
      hab'.1.2.trans hbc'.1.2⟩,
      hab'.2.trans hbc'.2⟩

theorem resolvedTy_beqExact_self (a : ResolvedTy) : a.beqExact a = true := by
  change (a.ty == a.ty && a.pointee == a.pointee && a.isPointeeOnly == a.isPointeeOnly &&
    a.nicheTree == a.nicheTree && a.poTree == a.poTree &&
    DynAssocVal.beqListExact a.dynAssocs a.dynAssocs && a.dynAssocDestructs == a.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys a.dynAssocArgKeys) &&
    (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys a.dynAssocValKeys) &&
    a.nominalKey == a.nominalKey &&
    a.isRawUnpin == a.isRawUnpin && a.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
  simp [dynAssocVal_beqListExact_self]

mutual
  private theorem resolvedTraitRef_beq_self :
      ∀ (r : ResolvedTraitRef), ResolvedTraitRef.beq r r = true
    | .Impl i ts cs trs => by
      simp [ResolvedTraitRef.beq, resolvedTraitRef_beqList_self trs]
    | .NoopDestruct | .UnknownDestruct => rfl
    | .UnsupportedDynAssocBound tid => by simp [ResolvedTraitRef.beq]
    | .Builtin tid as cc => by simp [ResolvedTraitRef.beq]
    | .Dyn tid ts cs as ad sp ak vk nsk => by
      change (tid == tid && ts == ts && cs == cs && as == as && sp == sp &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) &&
        (normDynAssocValKeys vk == normDynAssocValKeys vk) && nsk == nsk) = true
      simp

  private theorem resolvedTraitRef_beqList_self :
      ∀ (rs : List ResolvedTraitRef), ResolvedTraitRef.beqList rs rs = true
    | [] => rfl
    | x :: xs => by
      simp [ResolvedTraitRef.beqList, resolvedTraitRef_beq_self x,
        resolvedTraitRef_beqList_self xs]
end

instance : ReflBEq ResolvedTraitRef where
  rfl {a} := resolvedTraitRef_beq_self a

private theorem prod_beq_symm {α β : Type} [BEq α] [BEq β]
    (ha : ∀ {x y : α}, (x == y) = true → (y == x) = true)
    (hb : ∀ {x y : β}, (x == y) = true → (y == x) = true)
    {p q : α × β} (h : (p == q) = true) : (q == p) = true := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  change (a1 == a2 && b1 == b2) = true at h
  simp only [Bool.and_eq_true] at h
  change (a2 == a1 && b2 == b1) = true
  simp only [Bool.and_eq_true]
  exact ⟨ha h.1, hb h.2⟩

private theorem prod_beq_trans {α β : Type} [BEq α] [BEq β]
    (ha : ∀ {x y z : α}, (x == y) = true → (y == z) = true → (x == z) = true)
    (hb : ∀ {x y z : β}, (x == y) = true → (y == z) = true → (x == z) = true)
    {p q r : α × β} (hpq : (p == q) = true) (hqr : (q == r) = true) : (p == r) = true := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩; rcases r with ⟨a3, b3⟩
  change (a1 == a2 && b1 == b2) = true at hpq
  change (a2 == a3 && b2 == b3) = true at hqr
  simp only [Bool.and_eq_true] at hpq hqr
  change (a1 == a3 && b1 == b3) = true
  simp only [Bool.and_eq_true]
  exact ⟨ha hpq.1 hqr.1, hb hpq.2 hqr.2⟩

private theorem opt_beq_symm {α : Type} [BEq α]
    (ha : ∀ {x y : α}, (x == y) = true → (y == x) = true)
    {o1 o2 : Option α} (h : (o1 == o2) = true) : (o2 == o1) = true := by
  cases o1 <;> cases o2
  · rfl
  · cases h
  · cases h
  · exact ha h

private theorem opt_beq_trans {α : Type} [BEq α]
    (ha : ∀ {x y z : α}, (x == y) = true → (y == z) = true → (x == z) = true)
    {o1 o2 o3 : Option α} (h12 : (o1 == o2) = true) (h23 : (o2 == o3) = true) :
    (o1 == o3) = true := by
  cases o1 <;> cases o2 <;> cases o3
  · rfl
  · simp at h23
  · simp at h12
  · simp at h12
  · simp at h12
  · simp at h12
  · simp at h23
  · exact ha h12 h23

private theorem list_beq_symm {α : Type} [BEq α]
    (ha : ∀ {x y : α}, (x == y) = true → (y == x) = true) :
    ∀ {xs ys : List α}, (xs == ys) = true → (ys == xs) = true
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    change (x == y && xs == ys) = true at h
    simp only [Bool.and_eq_true] at h
    change (y == x && ys == xs) = true
    simp only [Bool.and_eq_true]
    exact ⟨ha h.1, list_beq_symm ha h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem list_beq_trans {α : Type} [BEq α]
    (ha : ∀ {x y z : α}, (x == y) = true → (y == z) = true → (x == z) = true) :
    ∀ {xs ys zs : List α}, (xs == ys) = true → (ys == zs) = true → (xs == zs) = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, hxy, hyz => by
    change (x == y && xs == ys) = true at hxy
    change (y == z && ys == zs) = true at hyz
    simp only [Bool.and_eq_true] at hxy hyz
    change (x == z && xs == zs) = true
    simp only [Bool.and_eq_true]
    exact ⟨ha hxy.1 hyz.1, list_beq_trans ha hxy.2 hyz.2⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz

mutual
  private theorem resolvedTraitRef_beq_symm :
      ∀ (a b : ResolvedTraitRef), ResolvedTraitRef.beq a b = true → ResolvedTraitRef.beq b a = true
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2, h => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨BEq.symm h.1.1.1, list_beq_symm (fun hx => BEq.symm hx) h.1.1.2⟩,
        BEq.symm h.1.2⟩, resolvedTraitRef_beqList_symm trs1 trs2 h.2⟩
    | .NoopDestruct, .NoopDestruct, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, h => by
      simp only [ResolvedTraitRef.beq] at h ⊢; exact BEq.symm h
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, h => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true] at h ⊢
      exact ⟨⟨BEq.symm h.1.1,
        list_beq_symm (prod_beq_symm (fun hx => BEq.symm hx) (fun hx => BEq.symm hx)) h.1.2⟩,
        BEq.symm h.2⟩
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 vk1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 vk2 nsk2, h => by
      change (tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nsk1 == nsk2) = true at h
      change (tid2 == tid1 && ts2 == ts1 && cs2 == cs1 && as2 == as1 && sp2 == sp1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk1) && nsk2 == nsk1) = true
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨⟨⟨⟨⟨⟨BEq.symm h.1.1.1.1.1.1.1,
        list_beq_symm (fun hx => BEq.symm hx) h.1.1.1.1.1.1.2⟩,
        BEq.symm h.1.1.1.1.1.2⟩, ?_⟩, BEq.symm h.1.1.1.2⟩,
        BEq.symm h.1.1.2⟩, BEq.symm h.1.2⟩, BEq.symm h.2⟩
      exact list_beq_symm
        (prod_beq_symm (fun hx => BEq.symm hx)
          (prod_beq_symm (fun hx => BEq.symm hx)
            (prod_beq_symm (fun hx => BEq.symm hx)
              (opt_beq_symm (fun hx => BEq.symm hx))))) h.1.1.1.1.2
    | .Impl .., .NoopDestruct, h | .Impl .., .UnknownDestruct, h
    | .Impl .., .UnsupportedDynAssocBound _, h | .Impl .., .Builtin .., h | .Impl .., .Dyn .., h
    | .NoopDestruct, .Impl .., h | .NoopDestruct, .UnknownDestruct, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, h | .NoopDestruct, .Builtin .., h | .NoopDestruct, .Dyn .., h
    | .UnknownDestruct, .Impl .., h | .UnknownDestruct, .NoopDestruct, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, h | .UnknownDestruct, .Builtin .., h | .UnknownDestruct, .Dyn .., h
    | .UnsupportedDynAssocBound _, .Impl .., h | .UnsupportedDynAssocBound _, .NoopDestruct, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, h | .UnsupportedDynAssocBound _, .Builtin .., h
    | .UnsupportedDynAssocBound _, .Dyn .., h
    | .Builtin .., .Impl .., h | .Builtin .., .NoopDestruct, h | .Builtin .., .UnknownDestruct, h
    | .Builtin .., .UnsupportedDynAssocBound _, h | .Builtin .., .Dyn .., h
    | .Dyn .., .Impl .., h | .Dyn .., .NoopDestruct, h | .Dyn .., .UnknownDestruct, h
    | .Dyn .., .UnsupportedDynAssocBound _, h | .Dyn .., .Builtin .., h => by cases h

  private theorem resolvedTraitRef_beqList_symm :
      ∀ (xs ys : List ResolvedTraitRef),
        ResolvedTraitRef.beqList xs ys = true → ResolvedTraitRef.beqList ys xs = true
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [ResolvedTraitRef.beqList, Bool.and_eq_true] at h ⊢
      exact ⟨resolvedTraitRef_beq_symm x y h.1, resolvedTraitRef_beqList_symm xs ys h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem resolvedTraitRef_beq_trans :
      ∀ (a b c : ResolvedTraitRef),
        ResolvedTraitRef.beq a b = true → ResolvedTraitRef.beq b c = true →
        ResolvedTraitRef.beq a c = true
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2, .Impl id3 ts3 cs3 trs3, hab, hbc => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true] at hab hbc ⊢
      exact ⟨⟨⟨BEq.trans hab.1.1.1 hbc.1.1.1,
        list_beq_trans (fun h1 h2 => BEq.trans h1 h2) hab.1.1.2 hbc.1.1.2⟩,
        BEq.trans hab.1.2 hbc.1.2⟩,
        resolvedTraitRef_beqList_trans trs1 trs2 trs3 hab.2 hbc.2⟩
    | .NoopDestruct, .NoopDestruct, .NoopDestruct, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, .UnknownDestruct, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, .UnsupportedDynAssocBound t3, hab, hbc => by
      simp only [ResolvedTraitRef.beq] at hab hbc ⊢; exact BEq.trans hab hbc
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, .Builtin tid3 as3 cc3, hab, hbc => by
      simp only [ResolvedTraitRef.beq, Bool.and_eq_true] at hab hbc ⊢
      exact ⟨⟨BEq.trans hab.1.1 hbc.1.1,
        list_beq_trans (prod_beq_trans (fun h1 h2 => BEq.trans h1 h2) (fun h1 h2 => BEq.trans h1 h2))
          hab.1.2 hbc.1.2⟩,
        BEq.trans hab.2 hbc.2⟩
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 vk1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 vk2 nsk2,
        .Dyn tid3 ts3 cs3 as3 _ sp3 ak3 vk3 nsk3, hab, hbc => by
      change (tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nsk1 == nsk2) = true at hab
      change (tid2 == tid3 && ts2 == ts3 && cs2 == cs3 && as2 == as3 && sp2 == sp3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk3) && nsk2 == nsk3) = true at hbc
      change (tid1 == tid3 && ts1 == ts3 && cs1 == cs3 && as1 == as3 && sp1 == sp3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk3) && nsk1 == nsk3) = true
      simp only [Bool.and_eq_true] at hab hbc ⊢
      refine ⟨⟨⟨⟨⟨⟨⟨BEq.trans hab.1.1.1.1.1.1.1 hbc.1.1.1.1.1.1.1,
        list_beq_trans (fun h1 h2 => BEq.trans h1 h2) hab.1.1.1.1.1.1.2 hbc.1.1.1.1.1.1.2⟩,
        BEq.trans hab.1.1.1.1.1.2 hbc.1.1.1.1.1.2⟩, ?_⟩,
        BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩,
        BEq.trans hab.1.1.2 hbc.1.1.2⟩,
        BEq.trans hab.1.2 hbc.1.2⟩,
        BEq.trans hab.2 hbc.2⟩
      exact list_beq_trans
        (prod_beq_trans (fun h1 h2 => BEq.trans h1 h2)
          (prod_beq_trans (fun h1 h2 => BEq.trans h1 h2)
            (prod_beq_trans (fun h1 h2 => BEq.trans h1 h2)
              (opt_beq_trans (fun h1 h2 => BEq.trans h1 h2)))))
        hab.1.1.1.1.2 hbc.1.1.1.1.2
    | .Impl .., .NoopDestruct, _, hab, _ | .Impl .., .UnknownDestruct, _, hab, _
    | .Impl .., .UnsupportedDynAssocBound _, _, hab, _ | .Impl .., .Builtin .., _, hab, _ | .Impl .., .Dyn .., _, hab, _
    | .NoopDestruct, .Impl .., _, hab, _ | .NoopDestruct, .UnknownDestruct, _, hab, _
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .NoopDestruct, .Builtin .., _, hab, _ | .NoopDestruct, .Dyn .., _, hab, _
    | .UnknownDestruct, .Impl .., _, hab, _ | .UnknownDestruct, .NoopDestruct, _, hab, _
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .UnknownDestruct, .Builtin .., _, hab, _ | .UnknownDestruct, .Dyn .., _, hab, _
    | .UnsupportedDynAssocBound _, .Impl .., _, hab, _ | .UnsupportedDynAssocBound _, .NoopDestruct, _, hab, _
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, hab, _ | .UnsupportedDynAssocBound _, .Builtin .., _, hab, _
    | .UnsupportedDynAssocBound _, .Dyn .., _, hab, _
    | .Builtin .., .Impl .., _, hab, _ | .Builtin .., .NoopDestruct, _, hab, _ | .Builtin .., .UnknownDestruct, _, hab, _
    | .Builtin .., .UnsupportedDynAssocBound _, _, hab, _ | .Builtin .., .Dyn .., _, hab, _
    | .Dyn .., .Impl .., _, hab, _ | .Dyn .., .NoopDestruct, _, hab, _ | .Dyn .., .UnknownDestruct, _, hab, _
    | .Dyn .., .UnsupportedDynAssocBound _, _, hab, _ | .Dyn .., .Builtin .., _, hab, _ => by cases hab
    | .Impl .., .Impl .., .NoopDestruct, _, hbc | .Impl .., .Impl .., .UnknownDestruct, _, hbc
    | .Impl .., .Impl .., .UnsupportedDynAssocBound _, _, hbc | .Impl .., .Impl .., .Builtin .., _, hbc | .Impl .., .Impl .., .Dyn .., _, hbc
    | .NoopDestruct, .NoopDestruct, .Impl .., _, hbc | .NoopDestruct, .NoopDestruct, .UnknownDestruct, _, hbc
    | .NoopDestruct, .NoopDestruct, .UnsupportedDynAssocBound _, _, hbc | .NoopDestruct, .NoopDestruct, .Builtin .., _, hbc | .NoopDestruct, .NoopDestruct, .Dyn .., _, hbc
    | .UnknownDestruct, .UnknownDestruct, .Impl .., _, hbc | .UnknownDestruct, .UnknownDestruct, .NoopDestruct, _, hbc
    | .UnknownDestruct, .UnknownDestruct, .UnsupportedDynAssocBound _, _, hbc | .UnknownDestruct, .UnknownDestruct, .Builtin .., _, hbc | .UnknownDestruct, .UnknownDestruct, .Dyn .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Impl .., _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .NoopDestruct, _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .UnknownDestruct, _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Builtin .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Dyn .., _, hbc
    | .Builtin .., .Builtin .., .Impl .., _, hbc | .Builtin .., .Builtin .., .NoopDestruct, _, hbc | .Builtin .., .Builtin .., .UnknownDestruct, _, hbc
    | .Builtin .., .Builtin .., .UnsupportedDynAssocBound _, _, hbc | .Builtin .., .Builtin .., .Dyn .., _, hbc
    | .Dyn .., .Dyn .., .Impl .., _, hbc | .Dyn .., .Dyn .., .NoopDestruct, _, hbc | .Dyn .., .Dyn .., .UnknownDestruct, _, hbc
    | .Dyn .., .Dyn .., .UnsupportedDynAssocBound _, _, hbc | .Dyn .., .Dyn .., .Builtin .., _, hbc => by cases hbc

  private theorem resolvedTraitRef_beqList_trans :
      ∀ (xs ys zs : List ResolvedTraitRef),
        ResolvedTraitRef.beqList xs ys = true → ResolvedTraitRef.beqList ys zs = true →
        ResolvedTraitRef.beqList xs zs = true
    | [], [], [], _, _ => rfl
    | x :: xs, y :: ys, z :: zs, hxy, hyz => by
      simp only [ResolvedTraitRef.beqList, Bool.and_eq_true] at hxy hyz ⊢
      exact ⟨resolvedTraitRef_beq_trans x y z hxy.1 hyz.1,
        resolvedTraitRef_beqList_trans xs ys zs hxy.2 hyz.2⟩
    | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
    | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz
end

instance : EquivBEq ResolvedTraitRef where
  symm h := resolvedTraitRef_beq_symm _ _ h
  trans hab hbc := resolvedTraitRef_beq_trans _ _ _ hab hbc

mutual
  private theorem dynAssocVal_beqExact_symm :
      ∀ (a b : DynAssocVal), DynAssocVal.beqExact a b = true → DynAssocVal.beqExact b a = true
    | .val t1 p1 po1 nt1 pt1 da1 dd1 ak1 vk1 nk1 ru1 ruu1,
        .val t2 p2 po2 nt2 pt2 da2 dd2 ak2 vk2 nk2 ru2 ruu2, h => by
      change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && pt1 == pt2 &&
        DynAssocVal.beqListExact da1 da2 && dd1 == dd2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
        ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at h
      change (t2 == t1 && p2 == p1 && po2 == po1 && nt2 == nt1 && pt2 == pt1 &&
        DynAssocVal.beqListExact da2 da1 && dd2 == dd1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk1) && nk2 == nk1 &&
        ru2.getD p2.unpin == ru1.getD p1.unpin && ruu2.getD p2.unpin == ruu1.getD p1.unpin) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.symm, h.1.1.1.1.1.1.1.1.1.1.2.symm⟩,
        h.1.1.1.1.1.1.1.1.1.2.symm⟩, h.1.1.1.1.1.1.1.1.2.symm⟩, h.1.1.1.1.1.1.1.2.symm⟩,
        dynAssocVal_beqListExact_symm da1 da2 h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2.symm⟩,
        h.1.1.1.1.2.symm⟩, h.1.1.1.2.symm⟩, h.1.1.2.symm⟩, h.1.2.symm⟩, h.2.symm⟩

  private theorem dynAssocVal_beqOptExact_symm :
      ∀ (a b : Option DynAssocVal),
        DynAssocVal.beqOptExact a b = true → DynAssocVal.beqOptExact b a = true
    | none, none, _ => rfl
    | some a, some b, h => dynAssocVal_beqExact_symm a b h
    | none, some _, h | some _, none, h => by cases h

  private theorem dynAssocVal_beqListExact_symm :
      ∀ (xs ys : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqListExact xs ys = true → DynAssocVal.beqListExact ys xs = true
    | [], [], _ => rfl
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2, h => by
      simp only [DynAssocVal.beqListExact, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, h.1.1.2.symm⟩,
        dynAssocVal_beqOptExact_symm v1 v2 h.1.2⟩, dynAssocVal_beqListExact_symm r1 r2 h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  private theorem dynAssocVal_beqExact_trans :
      ∀ (a b c : DynAssocVal),
        DynAssocVal.beqExact a b = true → DynAssocVal.beqExact b c = true →
        DynAssocVal.beqExact a c = true
    | .val t1 p1 po1 nt1 pt1 da1 dd1 ak1 vk1 nk1 ru1 ruu1,
        .val t2 p2 po2 nt2 pt2 da2 dd2 ak2 vk2 nk2 ru2 ruu2,
        .val t3 p3 po3 nt3 pt3 da3 dd3 ak3 vk3 nk3 ru3 ruu3, hab, hbc => by
      change (t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && pt1 == pt2 &&
        DynAssocVal.beqListExact da1 da2 && dd1 == dd2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nk1 == nk2 &&
        ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin) = true at hab
      change (t2 == t3 && p2 == p3 && po2 == po3 && nt2 == nt3 && pt2 == pt3 &&
        DynAssocVal.beqListExact da2 da3 && dd2 == dd3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk3) && nk2 == nk3 &&
        ru2.getD p2.unpin == ru3.getD p3.unpin && ruu2.getD p2.unpin == ruu3.getD p3.unpin) = true at hbc
      change (t1 == t3 && p1 == p3 && po1 == po3 && nt1 == nt3 && pt1 == pt3 &&
        DynAssocVal.beqListExact da1 da3 && dd1 == dd3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk3) && nk1 == nk3 &&
        ru1.getD p1.unpin == ru3.getD p3.unpin && ruu1.getD p1.unpin == ruu3.getD p3.unpin) = true
      simp only [Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab.1.1.1.1.1.1.1.1.1.1.1.trans hbc.1.1.1.1.1.1.1.1.1.1.1,
        hab.1.1.1.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.1.1.2.trans hbc.1.1.1.1.1.1.1.2⟩,
        dynAssocVal_beqListExact_trans da1 da2 da3 hab.1.1.1.1.1.1.2 hbc.1.1.1.1.1.1.2⟩,
        hab.1.1.1.1.1.2.trans hbc.1.1.1.1.1.2⟩,
        hab.1.1.1.1.2.trans hbc.1.1.1.1.2⟩,
        hab.1.1.1.2.trans hbc.1.1.1.2⟩,
        hab.1.1.2.trans hbc.1.1.2⟩,
        hab.1.2.trans hbc.1.2⟩,
        hab.2.trans hbc.2⟩

  private theorem dynAssocVal_beqOptExact_trans :
      ∀ (a b c : Option DynAssocVal),
        DynAssocVal.beqOptExact a b = true → DynAssocVal.beqOptExact b c = true →
        DynAssocVal.beqOptExact a c = true
    | none, none, none, _, _ => rfl
    | some a, some b, some c, hab, hbc => dynAssocVal_beqExact_trans a b c hab hbc
    | none, some _, _, hab, _ | some _, none, _, hab, _ => by cases hab
    | none, none, some _, _, hbc | some _, some _, none, _, hbc => by cases hbc

  private theorem dynAssocVal_beqListExact_trans :
      ∀ (xs ys zs : List (Nat × Nat × List Nat × Option DynAssocVal)),
        DynAssocVal.beqListExact xs ys = true → DynAssocVal.beqListExact ys zs = true →
        DynAssocVal.beqListExact xs zs = true
    | [], [], [], _, _ => rfl
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2, (a3, b3, sp3, v3) :: r3, hab, hbc => by
      simp only [DynAssocVal.beqListExact, Bool.and_eq_true, beq_iff_eq] at hab hbc ⊢
      exact ⟨⟨⟨⟨hab.1.1.1.1.trans hbc.1.1.1.1, hab.1.1.1.2.trans hbc.1.1.1.2⟩,
        hab.1.1.2.trans hbc.1.1.2⟩, dynAssocVal_beqOptExact_trans v1 v2 v3 hab.1.2 hbc.1.2⟩,
        dynAssocVal_beqListExact_trans r1 r2 r3 hab.2 hbc.2⟩
    | [], _ :: _, _, hab, _ | _ :: _, [], _, hab, _ => by cases hab
    | [], [], _ :: _, _, hbc | _ :: _, _ :: _, [], _, hbc => by cases hbc
end

theorem resolvedTy_beqExact_symm {a b : ResolvedTy} (h : a.beqExact b = true) :
    b.beqExact a = true := by
  have h' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.nicheTree == b.nicheTree && a.poTree == b.poTree &&
    DynAssocVal.beqListExact a.dynAssocs b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys b.dynAssocArgKeys) &&
    (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys b.dynAssocValKeys) &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  change (b.ty == a.ty && b.pointee == a.pointee && b.isPointeeOnly == a.isPointeeOnly &&
    b.nicheTree == a.nicheTree && b.poTree == a.poTree &&
    DynAssocVal.beqListExact b.dynAssocs a.dynAssocs && b.dynAssocDestructs == a.dynAssocDestructs &&
    (normDynAssocArgKeys b.dynAssocArgKeys == normDynAssocArgKeys a.dynAssocArgKeys) &&
    (normDynAssocValKeys b.dynAssocValKeys == normDynAssocValKeys a.dynAssocValKeys) &&
    b.nominalKey == a.nominalKey &&
    b.isRawUnpin == a.isRawUnpin && b.isRawUnsafeUnpin == a.isRawUnsafeUnpin) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h'.1.1.1.1.1.1.1.1.1.1.1.symm, h'.1.1.1.1.1.1.1.1.1.1.2.symm⟩,
    h'.1.1.1.1.1.1.1.1.1.2.symm⟩, h'.1.1.1.1.1.1.1.1.2.symm⟩, h'.1.1.1.1.1.1.1.2.symm⟩,
    dynAssocVal_beqListExact_symm _ _ h'.1.1.1.1.1.1.2⟩, h'.1.1.1.1.1.2.symm⟩,
    h'.1.1.1.1.2.symm⟩, h'.1.1.1.2.symm⟩, h'.1.1.2.symm⟩, h'.1.2.symm⟩, h'.2.symm⟩

theorem resolvedTy_beqExact_trans {a b c : ResolvedTy}
    (hab : a.beqExact b = true) (hbc : b.beqExact c = true) :
    a.beqExact c = true := by
  have hab' : (a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.nicheTree == b.nicheTree && a.poTree == b.poTree &&
    DynAssocVal.beqListExact a.dynAssocs b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys b.dynAssocArgKeys) &&
    (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys b.dynAssocValKeys) &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin) = true := hab
  have hbc' : (b.ty == c.ty && b.pointee == c.pointee && b.isPointeeOnly == c.isPointeeOnly &&
    b.nicheTree == c.nicheTree && b.poTree == c.poTree &&
    DynAssocVal.beqListExact b.dynAssocs c.dynAssocs && b.dynAssocDestructs == c.dynAssocDestructs &&
    (normDynAssocArgKeys b.dynAssocArgKeys == normDynAssocArgKeys c.dynAssocArgKeys) &&
    (normDynAssocValKeys b.dynAssocValKeys == normDynAssocValKeys c.dynAssocValKeys) &&
    b.nominalKey == c.nominalKey &&
    b.isRawUnpin == c.isRawUnpin && b.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true := hbc
  simp only [Bool.and_eq_true, beq_iff_eq] at hab' hbc'
  change (a.ty == c.ty && a.pointee == c.pointee && a.isPointeeOnly == c.isPointeeOnly &&
    a.nicheTree == c.nicheTree && a.poTree == c.poTree &&
    DynAssocVal.beqListExact a.dynAssocs c.dynAssocs && a.dynAssocDestructs == c.dynAssocDestructs &&
    (normDynAssocArgKeys a.dynAssocArgKeys == normDynAssocArgKeys c.dynAssocArgKeys) &&
    (normDynAssocValKeys a.dynAssocValKeys == normDynAssocValKeys c.dynAssocValKeys) &&
    a.nominalKey == c.nominalKey &&
    a.isRawUnpin == c.isRawUnpin && a.isRawUnsafeUnpin == c.isRawUnsafeUnpin) = true
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab'.1.1.1.1.1.1.1.1.1.1.1.trans hbc'.1.1.1.1.1.1.1.1.1.1.1,
    hab'.1.1.1.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.1.1.2⟩,
    dynAssocVal_beqListExact_trans _ _ _ hab'.1.1.1.1.1.1.2 hbc'.1.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.1.2.trans hbc'.1.1.1.1.1.2⟩,
    hab'.1.1.1.1.2.trans hbc'.1.1.1.1.2⟩,
    hab'.1.1.1.2.trans hbc'.1.1.1.2⟩,
    hab'.1.1.2.trans hbc'.1.1.2⟩,
    hab'.1.2.trans hbc'.1.2⟩,
    hab'.2.trans hbc'.2⟩

private theorem resolvedTyListBeqExactAux_eq_true :
    ∀ (xs : List ResolvedTy),
      (ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 xs [] [])) = true
  | [] => rfl
  | x :: xs => by
    have ih := resolvedTyListBeqExactAux_eq_true xs
    change (true && (x.beqExact x && _)) && decide True && true = true
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self x, ih]

private theorem assocListBeqExactAux_eq_true :
    ∀ (as : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 as false) (.Builtin 0 as false) = true
  | [] => rfl
  | (k, v) :: rest => by
    have ih := assocListBeqExactAux_eq_true rest
    change (true && (k == k && v.beqExact v && _)) && decide True = true
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self v, ih]

private theorem dynAssocListBeqExactAux_eq_true :
    ∀ (as : List (Nat × Nat × List Nat × Option ResolvedTy)),
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] as [] [] [] [] none) (.Dyn 0 [] [] as [] [] [] [] none) = true
  | [] => rfl
  | (a, b, sp, v?) :: rest => by
    have ih := dynAssocListBeqExactAux_eq_true rest
    change true && true && decide True && (a == a && b == b && sp == sp && _ && _) && decide True && decide True && true && true && true = true
    change true && true && decide True && _ && decide True && decide True && true && true && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih ⊢
    cases v? with
    | none =>
      change (a == a && b == b && sp == sp && true && _) = true
      simp [ih]
    | some x =>
      change (a == a && b == b && sp == sp && x.beqExact x && _) = true
      simp [resolvedTy_beqExact_self x, ih]

mutual
  theorem resolvedTraitRef_beqExact_self :
      ∀ (r : ResolvedTraitRef), ResolvedTraitRef.beqExact r r = true
    | .Impl i ts cs trs => by
      have hts := resolvedTyListBeqExactAux_eq_true ts
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i == i && _) && (cs == cs) && ResolvedTraitRef.beqListExact trs trs = true
      simp [hts, resolvedTraitRef_beqListExact_self trs]
    | .NoopDestruct | .UnknownDestruct => rfl
    | .UnsupportedDynAssocBound tid => by simp [ResolvedTraitRef.beqExact]
    | .Builtin tid as cc => by
      have has := assocListBeqExactAux_eq_true as
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, decide_true] at has
      change (tid == tid && _) && (cc == cc) = true
      simp [has]
    | .Dyn tid ts cs as ad sp ak vk nsk => by
      have hts := resolvedTyListBeqExactAux_eq_true ts
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      have has := dynAssocListBeqExactAux_eq_true as
      change true && true && decide True && _ && decide True && decide True && true && true && true = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid == tid && _ && cs == cs && _ && ad == ad && sp == sp &&
        (normDynAssocArgKeys ak == normDynAssocArgKeys ak) &&
        (normDynAssocValKeys vk == normDynAssocValKeys vk) && nsk == nsk) = true
      simp [hts, has]

  theorem resolvedTraitRef_beqListExact_self :
      ∀ (rs : List ResolvedTraitRef), ResolvedTraitRef.beqListExact rs rs = true
    | [] => rfl
    | x :: xs => by
      simp [ResolvedTraitRef.beqListExact, resolvedTraitRef_beqExact_self x,
        resolvedTraitRef_beqListExact_self xs]
end

private theorem resolvedTyListBeqExactAux_symm :
    ∀ (xs ys : List ResolvedTy),
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 ys [] []) (.Impl 0 xs [] []) = true
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    change (true && (x.beqExact y && _)) && decide True && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := resolvedTyListBeqExactAux_symm xs ys (by
      change (true && _) && decide True && true = true
      simp [h.2])
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (y.beqExact x && _)) && decide True && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_symm h.1, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change (true && false) && decide True && true = true at h
    cases h

private theorem resolvedTyListBeqExactAux_trans :
    ∀ (xs ys zs : List ResolvedTy),
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 ys [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 ys [] []) (.Impl 0 zs [] []) = true →
      ResolvedTraitRef.beqExact (.Impl 0 xs [] []) (.Impl 0 zs [] []) = true
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, hxy, hyz => by
    change (true && (x.beqExact y && _)) && decide True && true = true at hxy
    change (true && (y.beqExact z && _)) && decide True && true = true at hyz
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at hxy hyz
    have ih := resolvedTyListBeqExactAux_trans xs ys zs
      (by change (true && _) && decide True && true = true; simp [hxy.2])
      (by change (true && _) && decide True && true = true; simp [hyz.2])
    change (true && _) && decide True && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (x.beqExact z && _)) && decide True && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_trans hxy.1 hyz.1, ih⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by
    change (true && false) && decide True && true = true at hxy; cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by
    change (true && false) && decide True && true = true at hyz; cases hyz

private theorem assocListBeqExactAux_symm :
    ∀ (xs ys : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 ys false) (.Builtin 0 xs false) = true
  | [], [], _ => rfl
  | (k1, v1) :: r1, (k2, v2) :: r2, h => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := assocListBeqExactAux_symm r1 r2 (by
      change (true && _) && decide True = true
      simp [h.2])
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (k2 == k1 && v2.beqExact v1 && _)) && decide True = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨⟨BEq.symm h.1.1, resolvedTy_beqExact_symm h.1.2⟩, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change (true && false) && decide True = true at h; cases h

private theorem assocListBeqExactAux_trans :
    ∀ (xs ys zs : List (Nat × ResolvedTy)),
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 ys false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 ys false) (.Builtin 0 zs false) = true →
      ResolvedTraitRef.beqExact (.Builtin 0 xs false) (.Builtin 0 zs false) = true
  | [], [], [], _, _ => rfl
  | (k1, v1) :: r1, (k2, v2) :: r2, (k3, v3) :: r3, hxy, hyz => by
    change (true && (k1 == k2 && v1.beqExact v2 && _)) && decide True = true at hxy
    change (true && (k2 == k3 && v2.beqExact v3 && _)) && decide True = true at hyz
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at hxy hyz
    have ih := assocListBeqExactAux_trans r1 r2 r3
      (by change (true && _) && decide True = true; simp [hxy.2])
      (by change (true && _) && decide True = true; simp [hyz.2])
    change (true && _) && decide True = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change (true && (k1 == k3 && v1.beqExact v3 && _)) && decide True = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨⟨BEq.trans hxy.1.1 hyz.1.1, resolvedTy_beqExact_trans hxy.1.2 hyz.1.2⟩, ih⟩
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by
    change (true && false) && decide True = true at hxy; cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by
    change (true && false) && decide True = true at hyz; cases hyz

private theorem dynAssocListBeqExactAux_symm :
    ∀ (xs ys : List (Nat × Nat × List Nat × Option ResolvedTy)),
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] xs [] [] [] [] none) (.Dyn 0 [] [] ys [] [] [] [] none) = true →
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] ys [] [] [] [] none) (.Dyn 0 [] [] xs [] [] [] [] none) = true
  | [], [], _ => rfl
  | (a1, b1, sp1, v1?) :: r1, (a2, b2, sp2, v2?) :: r2, h => by
    change true && true && decide True && (a1 == a2 && b1 == b2 && sp1 == sp2 && _ && _) && decide True && decide True && true && true && true = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨ha, hb⟩, hsp⟩, hv⟩, hr⟩
    have ih := dynAssocListBeqExactAux_symm r1 r2 (by
      change true && true && decide True && _ && decide True && decide True && true && true && true = true
      simp [hr])
    change true && true && decide True && _ && decide True && decide True && true && true && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change true && true && decide True && (a2 == a1 && b2 == b1 && sp2 == sp1 && _ && _) && decide True && decide True && true && true && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨BEq.symm ha, BEq.symm hb⟩, BEq.symm hsp⟩, ?_⟩, ih⟩
    cases v1? <;> cases v2?
    · rfl
    · cases hv
    · cases hv
    · exact resolvedTy_beqExact_symm hv
  | [], _ :: _, h | _ :: _, [], h => by
    change true && true && decide True && false && decide True && decide True && true && true && true = true at h; cases h

private theorem dynAssocListBeqExactAux_trans :
    ∀ (xs ys zs : List (Nat × Nat × List Nat × Option ResolvedTy)),
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] xs [] [] [] [] none) (.Dyn 0 [] [] ys [] [] [] [] none) = true →
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] ys [] [] [] [] none) (.Dyn 0 [] [] zs [] [] [] [] none) = true →
      ResolvedTraitRef.beqExact (.Dyn 0 [] [] xs [] [] [] [] none) (.Dyn 0 [] [] zs [] [] [] [] none) = true
  | [], [], [], _, _ => rfl
  | (a1, b1, sp1, v1?) :: r1, (a2, b2, sp2, v2?) :: r2, (a3, b3, sp3, v3?) :: r3, hxy, hyz => by
    change true && true && decide True && (a1 == a2 && b1 == b2 && sp1 == sp2 && _ && _) && decide True && decide True && true && true && true = true at hxy
    change true && true && decide True && (a2 == a3 && b2 == b3 && sp2 == sp3 && _ && _) && decide True && decide True && true && true && true = true at hyz
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true] at hxy hyz
    rcases hxy with ⟨⟨⟨⟨ha1, hb1⟩, hsp1⟩, hv1⟩, hr1⟩
    rcases hyz with ⟨⟨⟨⟨ha2, hb2⟩, hsp2⟩, hv2⟩, hr2⟩
    have ih := dynAssocListBeqExactAux_trans r1 r2 r3
      (by change true && true && decide True && _ && decide True && decide True && true && true && true = true; simp [hr1])
      (by change true && true && decide True && _ && decide True && decide True && true && true && true = true; simp [hr2])
    change true && true && decide True && _ && decide True && decide True && true && true && true = true at ih
    simp only [Bool.true_and, Bool.and_true, decide_true] at ih
    change true && true && decide True && (a1 == a3 && b1 == b3 && sp1 == sp3 && _ && _) && decide True && decide True && true && true && true = true
    simp only [Bool.true_and, Bool.and_true, decide_true, Bool.and_eq_true]
    refine ⟨⟨⟨⟨BEq.trans ha1 ha2, BEq.trans hb1 hb2⟩, BEq.trans hsp1 hsp2⟩, ?_⟩, ih⟩
    cases v1? <;> cases v2? <;> cases v3?
    · rfl
    · change false = true at hv2; cases hv2
    · change false = true at hv1; cases hv1
    · change false = true at hv1; cases hv1
    · change false = true at hv1; cases hv1
    · change false = true at hv1; cases hv1
    · change false = true at hv2; cases hv2
    · exact resolvedTy_beqExact_trans hv1 hv2
  | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by
    change true && true && decide True && false && decide True && decide True && true && true && true = true at hxy; cases hxy
  | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by
    change true && true && decide True && false && decide True && decide True && true && true && true = true at hyz; cases hyz

mutual
  theorem resolvedTraitRef_beqExact_symm :
      ∀ (a b : ResolvedTraitRef), ResolvedTraitRef.beqExact a b = true → ResolvedTraitRef.beqExact b a = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, h => by
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at h
      simp only [Bool.and_eq_true] at h
      have hts := resolvedTyListBeqExactAux_symm ts1 ts2 (by
        change (true && _) && decide True && true = true
        simp [h.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i2 == i1 && _) && (cs2 == cs1) && ResolvedTraitRef.beqListExact trs2 trs1 = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨BEq.symm h.1.1.1, hts⟩, BEq.symm h.1.2⟩,
        resolvedTraitRef_beqListExact_symm trs1 trs2 h.2⟩
    | .NoopDestruct, .NoopDestruct, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, h => by
      simp only [ResolvedTraitRef.beqExact] at h ⊢; exact BEq.symm h
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, h => by
      change (tid1 == tid2 && _ && cc1 == cc2) = true at h
      simp only [Bool.and_eq_true] at h
      have has := assocListBeqExactAux_symm as1 as2 (by
        change (true && _) && decide True = true
        simp [h.1.2])
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid2 == tid1 && _ && cc2 == cc1) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨BEq.symm h.1.1, has⟩, BEq.symm h.2⟩
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 vk1 nsk1,
        .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 vk2 nsk2, h => by
      change (tid1 == tid2 && _ && cs1 == cs2 && _ && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nsk1 == nsk2) = true at h
      simp only [Bool.and_eq_true] at h
      have hts := resolvedTyListBeqExactAux_symm ts1 ts2 (by
        change (true && _) && decide True && true = true
        simp [h.1.1.1.1.1.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      have has := dynAssocListBeqExactAux_symm as1 as2 (by
        change true && true && decide True && _ && decide True && decide True && true && true && true = true
        simp [h.1.1.1.1.1.2])
      change true && true && decide True && _ && decide True && decide True && true && true && true = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid2 == tid1 && _ && cs2 == cs1 && _ && ad2 == ad1 && sp2 == sp1 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak1) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk1) && nsk2 == nsk1) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨BEq.symm h.1.1.1.1.1.1.1.1, hts⟩, BEq.symm h.1.1.1.1.1.1.2⟩, has⟩,
        BEq.symm h.1.1.1.1.2⟩, BEq.symm h.1.1.1.2⟩, BEq.symm h.1.1.2⟩,
        BEq.symm h.1.2⟩, BEq.symm h.2⟩
    | .Impl .., .NoopDestruct, h | .Impl .., .UnknownDestruct, h
    | .Impl .., .UnsupportedDynAssocBound _, h | .Impl .., .Builtin .., h | .Impl .., .Dyn .., h
    | .NoopDestruct, .Impl .., h | .NoopDestruct, .UnknownDestruct, h
    | .NoopDestruct, .UnsupportedDynAssocBound _, h | .NoopDestruct, .Builtin .., h | .NoopDestruct, .Dyn .., h
    | .UnknownDestruct, .Impl .., h | .UnknownDestruct, .NoopDestruct, h
    | .UnknownDestruct, .UnsupportedDynAssocBound _, h | .UnknownDestruct, .Builtin .., h | .UnknownDestruct, .Dyn .., h
    | .UnsupportedDynAssocBound _, .Impl .., h | .UnsupportedDynAssocBound _, .NoopDestruct, h
    | .UnsupportedDynAssocBound _, .UnknownDestruct, h | .UnsupportedDynAssocBound _, .Builtin .., h
    | .UnsupportedDynAssocBound _, .Dyn .., h
    | .Builtin .., .Impl .., h | .Builtin .., .NoopDestruct, h | .Builtin .., .UnknownDestruct, h
    | .Builtin .., .UnsupportedDynAssocBound _, h | .Builtin .., .Dyn .., h
    | .Dyn .., .Impl .., h | .Dyn .., .NoopDestruct, h | .Dyn .., .UnknownDestruct, h
    | .Dyn .., .UnsupportedDynAssocBound _, h | .Dyn .., .Builtin .., h => by cases h

  theorem resolvedTraitRef_beqListExact_symm :
      ∀ (xs ys : List ResolvedTraitRef),
        ResolvedTraitRef.beqListExact xs ys = true → ResolvedTraitRef.beqListExact ys xs = true
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at h ⊢
      exact ⟨resolvedTraitRef_beqExact_symm x y h.1, resolvedTraitRef_beqListExact_symm xs ys h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h
end

mutual
  theorem resolvedTraitRef_beqExact_trans :
      ∀ (a b c : ResolvedTraitRef),
        ResolvedTraitRef.beqExact a b = true → ResolvedTraitRef.beqExact b c = true →
        ResolvedTraitRef.beqExact a c = true
    | .Impl i1 ts1 cs1 trs1, .Impl i2 ts2 cs2 trs2, .Impl i3 ts3 cs3 trs3, hab, hbc => by
      change (i1 == i2 && _) && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 = true at hab
      change (i2 == i3 && _) && (cs2 == cs3) && ResolvedTraitRef.beqListExact trs2 trs3 = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have hts := resolvedTyListBeqExactAux_trans ts1 ts2 ts3
        (by change (true && _) && decide True && true = true; simp [hab.1.1.2])
        (by change (true && _) && decide True && true = true; simp [hbc.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      change (i1 == i3 && _) && (cs1 == cs3) && ResolvedTraitRef.beqListExact trs1 trs3 = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨BEq.trans hab.1.1.1 hbc.1.1.1, hts⟩, BEq.trans hab.1.2 hbc.1.2⟩,
        resolvedTraitRef_beqListExact_trans trs1 trs2 trs3 hab.2 hbc.2⟩
    | .NoopDestruct, .NoopDestruct, .NoopDestruct, _, _ => rfl
    | .UnknownDestruct, .UnknownDestruct, .UnknownDestruct, _, _ => rfl
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2, .UnsupportedDynAssocBound t3, hab, hbc => by
      simp only [ResolvedTraitRef.beqExact] at hab hbc ⊢; exact BEq.trans hab hbc
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2, .Builtin tid3 as3 cc3, hab, hbc => by
      change (tid1 == tid2 && _ && cc1 == cc2) = true at hab
      change (tid2 == tid3 && _ && cc2 == cc3) = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have has := assocListBeqExactAux_trans as1 as2 as3
        (by change (true && _) && decide True = true; simp [hab.1.2])
        (by change (true && _) && decide True = true; simp [hbc.1.2])
      change (true && _) && decide True = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid1 == tid3 && _ && cc1 == cc3) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨BEq.trans hab.1.1 hbc.1.1, has⟩, BEq.trans hab.2 hbc.2⟩
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 vk1 nsk1,
        .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 vk2 nsk2,
        .Dyn tid3 ts3 cs3 as3 ad3 sp3 ak3 vk3 nsk3, hab, hbc => by
      change (tid1 == tid2 && _ && cs1 == cs2 && _ && ad1 == ad2 && sp1 == sp2 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak2) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk2) && nsk1 == nsk2) = true at hab
      change (tid2 == tid3 && _ && cs2 == cs3 && _ && ad2 == ad3 && sp2 == sp3 &&
        (normDynAssocArgKeys ak2 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk2 == normDynAssocValKeys vk3) && nsk2 == nsk3) = true at hbc
      simp only [Bool.and_eq_true] at hab hbc
      have hts := resolvedTyListBeqExactAux_trans ts1 ts2 ts3
        (by change (true && _) && decide True && true = true; simp [hab.1.1.1.1.1.1.1.2])
        (by change (true && _) && decide True && true = true; simp [hbc.1.1.1.1.1.1.1.2])
      change (true && _) && decide True && true = true at hts
      simp only [Bool.true_and, Bool.and_true, decide_true] at hts
      have has := dynAssocListBeqExactAux_trans as1 as2 as3
        (by change true && true && decide True && _ && decide True && decide True && true && true && true = true; simp [hab.1.1.1.1.1.2])
        (by change true && true && decide True && _ && decide True && decide True && true && true && true = true; simp [hbc.1.1.1.1.1.2])
      change true && true && decide True && _ && decide True && decide True && true && true && true = true at has
      simp only [Bool.true_and, Bool.and_true, decide_true] at has
      change (tid1 == tid3 && _ && cs1 == cs3 && _ && ad1 == ad3 && sp1 == sp3 &&
        (normDynAssocArgKeys ak1 == normDynAssocArgKeys ak3) &&
        (normDynAssocValKeys vk1 == normDynAssocValKeys vk3) && nsk1 == nsk3) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨BEq.trans hab.1.1.1.1.1.1.1.1 hbc.1.1.1.1.1.1.1.1, hts⟩,
        BEq.trans hab.1.1.1.1.1.1.2 hbc.1.1.1.1.1.1.2⟩, has⟩,
        BEq.trans hab.1.1.1.1.2 hbc.1.1.1.1.2⟩,
        BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩,
        BEq.trans hab.1.1.2 hbc.1.1.2⟩,
        BEq.trans hab.1.2 hbc.1.2⟩,
        BEq.trans hab.2 hbc.2⟩
    | .Impl .., .NoopDestruct, _, hab, _ | .Impl .., .UnknownDestruct, _, hab, _
    | .Impl .., .UnsupportedDynAssocBound _, _, hab, _ | .Impl .., .Builtin .., _, hab, _ | .Impl .., .Dyn .., _, hab, _
    | .NoopDestruct, .Impl .., _, hab, _ | .NoopDestruct, .UnknownDestruct, _, hab, _
    | .NoopDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .NoopDestruct, .Builtin .., _, hab, _ | .NoopDestruct, .Dyn .., _, hab, _
    | .UnknownDestruct, .Impl .., _, hab, _ | .UnknownDestruct, .NoopDestruct, _, hab, _
    | .UnknownDestruct, .UnsupportedDynAssocBound _, _, hab, _ | .UnknownDestruct, .Builtin .., _, hab, _ | .UnknownDestruct, .Dyn .., _, hab, _
    | .UnsupportedDynAssocBound _, .Impl .., _, hab, _ | .UnsupportedDynAssocBound _, .NoopDestruct, _, hab, _
    | .UnsupportedDynAssocBound _, .UnknownDestruct, _, hab, _ | .UnsupportedDynAssocBound _, .Builtin .., _, hab, _
    | .UnsupportedDynAssocBound _, .Dyn .., _, hab, _
    | .Builtin .., .Impl .., _, hab, _ | .Builtin .., .NoopDestruct, _, hab, _ | .Builtin .., .UnknownDestruct, _, hab, _
    | .Builtin .., .UnsupportedDynAssocBound _, _, hab, _ | .Builtin .., .Dyn .., _, hab, _
    | .Dyn .., .Impl .., _, hab, _ | .Dyn .., .NoopDestruct, _, hab, _ | .Dyn .., .UnknownDestruct, _, hab, _
    | .Dyn .., .UnsupportedDynAssocBound _, _, hab, _ | .Dyn .., .Builtin .., _, hab, _ => by cases hab
    | .Impl .., .Impl .., .NoopDestruct, _, hbc | .Impl .., .Impl .., .UnknownDestruct, _, hbc
    | .Impl .., .Impl .., .UnsupportedDynAssocBound _, _, hbc | .Impl .., .Impl .., .Builtin .., _, hbc | .Impl .., .Impl .., .Dyn .., _, hbc
    | .NoopDestruct, .NoopDestruct, .Impl .., _, hbc | .NoopDestruct, .NoopDestruct, .UnknownDestruct, _, hbc
    | .NoopDestruct, .NoopDestruct, .UnsupportedDynAssocBound _, _, hbc | .NoopDestruct, .NoopDestruct, .Builtin .., _, hbc | .NoopDestruct, .NoopDestruct, .Dyn .., _, hbc
    | .UnknownDestruct, .UnknownDestruct, .Impl .., _, hbc | .UnknownDestruct, .UnknownDestruct, .NoopDestruct, _, hbc
    | .UnknownDestruct, .UnknownDestruct, .UnsupportedDynAssocBound _, _, hbc | .UnknownDestruct, .UnknownDestruct, .Builtin .., _, hbc | .UnknownDestruct, .UnknownDestruct, .Dyn .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Impl .., _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .NoopDestruct, _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .UnknownDestruct, _, hbc | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Builtin .., _, hbc
    | .UnsupportedDynAssocBound _, .UnsupportedDynAssocBound _, .Dyn .., _, hbc
    | .Builtin .., .Builtin .., .Impl .., _, hbc | .Builtin .., .Builtin .., .NoopDestruct, _, hbc | .Builtin .., .Builtin .., .UnknownDestruct, _, hbc
    | .Builtin .., .Builtin .., .UnsupportedDynAssocBound _, _, hbc | .Builtin .., .Builtin .., .Dyn .., _, hbc
    | .Dyn .., .Dyn .., .Impl .., _, hbc | .Dyn .., .Dyn .., .NoopDestruct, _, hbc | .Dyn .., .Dyn .., .UnknownDestruct, _, hbc
    | .Dyn .., .Dyn .., .UnsupportedDynAssocBound _, _, hbc | .Dyn .., .Dyn .., .Builtin .., _, hbc => by cases hbc

  theorem resolvedTraitRef_beqListExact_trans :
      ∀ (xs ys zs : List ResolvedTraitRef),
        ResolvedTraitRef.beqListExact xs ys = true → ResolvedTraitRef.beqListExact ys zs = true →
        ResolvedTraitRef.beqListExact xs zs = true
    | [], [], [], _, _ => rfl
    | x :: xs, y :: ys, z :: zs, hxy, hyz => by
      simp only [ResolvedTraitRef.beqListExact, Bool.and_eq_true] at hxy hyz ⊢
      exact ⟨resolvedTraitRef_beqExact_trans x y z hxy.1 hyz.1,
        resolvedTraitRef_beqListExact_trans xs ys zs hxy.2 hyz.2⟩
    | [], _ :: _, _, hxy, _ | _ :: _, [], _, hxy, _ => by cases hxy
    | [], [], _ :: _, _, hyz | _ :: _, _ :: _, [], _, hyz => by cases hyz
end

mutual
  private theorem traitParentWitness_beqExact_self :
      ∀ (w : TraitParentWitness), w.beqExact w = true
    | .empty => rfl
    | .mk bp ia => by
      simp only [TraitParentWitness.beqExact, Bool.and_eq_true]
      exact ⟨traitParentWitness_beqBuiltinList_self bp, traitParentWitness_beqListExact_self ia⟩

  private theorem traitParentWitness_beqBuiltinList_self :
      ∀ (bp : List (ResolvedTraitRef × TraitParentWitness)),
        TraitParentWitness.beqBuiltinList bp bp = true
    | [] => rfl
    | (r, w) :: rest => by
      simp only [TraitParentWitness.beqBuiltinList, Bool.and_eq_true]
      exact ⟨⟨resolvedTraitRef_beqExact_self r, traitParentWitness_beqExact_self w⟩,
        traitParentWitness_beqBuiltinList_self rest⟩

  private theorem traitParentWitness_beqListExact_self :
      ∀ (ws : List TraitParentWitness), TraitParentWitness.beqListExact ws ws = true
    | [] => rfl
    | w :: ws => by
      simp only [TraitParentWitness.beqListExact, Bool.and_eq_true]
      exact ⟨traitParentWitness_beqExact_self w, traitParentWitness_beqListExact_self ws⟩
end

mutual
  private theorem traitParentWitness_beqExact_symm :
      ∀ (w1 w2 : TraitParentWitness), w1.beqExact w2 = true → w2.beqExact w1 = true
    | .empty, .empty, _ => rfl
    | .empty, .mk _ _, h => h
    | .mk _ _, .empty, h => h
    | .mk bp1 ia1, .mk bp2 ia2, h => by
      simp only [TraitParentWitness.beqExact, Bool.and_eq_true] at h ⊢
      exact ⟨traitParentWitness_beqBuiltinList_symm bp1 bp2 h.1,
        traitParentWitness_beqListExact_symm ia1 ia2 h.2⟩

  private theorem traitParentWitness_beqBuiltinList_symm :
      ∀ (bp1 bp2 : List (ResolvedTraitRef × TraitParentWitness)),
        TraitParentWitness.beqBuiltinList bp1 bp2 = true →
        TraitParentWitness.beqBuiltinList bp2 bp1 = true
    | [], [], _ => rfl
    | (r1, w1) :: rest1, (r2, w2) :: rest2, h => by
      simp only [TraitParentWitness.beqBuiltinList, Bool.and_eq_true] at h ⊢
      exact ⟨⟨resolvedTraitRef_beqExact_symm r1 r2 h.1.1,
        traitParentWitness_beqExact_symm w1 w2 h.1.2⟩,
        traitParentWitness_beqBuiltinList_symm rest1 rest2 h.2⟩
    | [], _ :: _, h | _ :: _, [], h => by cases h

  private theorem traitParentWitness_beqListExact_symm :
      ∀ (ws1 ws2 : List TraitParentWitness),
        TraitParentWitness.beqListExact ws1 ws2 = true →
        TraitParentWitness.beqListExact ws2 ws1 = true
    | [], [], _ => rfl
    | [], _ :: _, h => h
    | _ :: _, [], h => h
    | w1 :: ws1, w2 :: ws2, h => by
      simp only [TraitParentWitness.beqListExact, Bool.and_eq_true] at h ⊢
      exact ⟨traitParentWitness_beqExact_symm w1 w2 h.1,
        traitParentWitness_beqListExact_symm ws1 ws2 h.2⟩
end

mutual
  private theorem traitParentWitness_beqExact_of_isEmpty :
      ∀ (w1 w2 : TraitParentWitness), w1.isEmpty = true → w2.isEmpty = true → w1.beqExact w2 = true
    | .empty, _, _, h2 => h2
    | .mk _ _, .empty, h1, _ => h1
    | .mk bp1 ia1, .mk bp2 ia2, h1, h2 => by
      simp only [TraitParentWitness.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at h1 h2
      rcases h1 with ⟨rfl, hia1⟩
      rcases h2 with ⟨rfl, hia2⟩
      simp only [TraitParentWitness.beqExact, TraitParentWitness.beqBuiltinList, Bool.true_and]
      exact traitParentWitness_beqListExact_of_isEmpty ia1 ia2 hia1 hia2

  private theorem traitParentWitness_beqListExact_of_isEmpty :
      ∀ (ws1 ws2 : List TraitParentWitness),
        TraitParentWitness.listIsEmpty ws1 = true →
        TraitParentWitness.listIsEmpty ws2 = true →
        TraitParentWitness.beqListExact ws1 ws2 = true
    | [], _, _, h2 => h2
    | _ :: _, [], h1, _ => h1
    | w1 :: ws1, w2 :: ws2, h1, h2 => by
      simp only [TraitParentWitness.listIsEmpty, TraitParentWitness.beqListExact, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨traitParentWitness_beqExact_of_isEmpty w1 w2 h1.1 h2.1,
        traitParentWitness_beqListExact_of_isEmpty ws1 ws2 h1.2 h2.2⟩
end

private theorem traitParentWitness_beqBuiltinList_isEmpty :
    ∀ (bp1 bp2 : List (ResolvedTraitRef × TraitParentWitness)),
      TraitParentWitness.beqBuiltinList bp1 bp2 = true → bp1.isEmpty = bp2.isEmpty
  | [], [], _ => rfl
  | _ :: _, _ :: _, _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h

mutual
  private theorem traitParentWitness_beqExact_isEmpty :
      ∀ (w1 w2 : TraitParentWitness), w1.beqExact w2 = true → w1.isEmpty = w2.isEmpty
    | .empty, _, h => h.symm
    | .mk _ _, .empty, h => h
    | .mk bp1 ia1, .mk bp2 ia2, h => by
      simp only [TraitParentWitness.beqExact, Bool.and_eq_true] at h
      simp only [TraitParentWitness.isEmpty,
        traitParentWitness_beqBuiltinList_isEmpty bp1 bp2 h.1,
        traitParentWitness_beqListExact_isEmpty ia1 ia2 h.2]

  private theorem traitParentWitness_beqListExact_isEmpty :
      ∀ (ws1 ws2 : List TraitParentWitness),
        TraitParentWitness.beqListExact ws1 ws2 = true →
        TraitParentWitness.listIsEmpty ws1 = TraitParentWitness.listIsEmpty ws2
    | [], _, h => h.symm
    | _ :: _, [], h => h
    | w1 :: ws1, w2 :: ws2, h => by
      simp only [TraitParentWitness.beqListExact, Bool.and_eq_true] at h
      simp only [TraitParentWitness.listIsEmpty,
        traitParentWitness_beqExact_isEmpty w1 w2 h.1,
        traitParentWitness_beqListExact_isEmpty ws1 ws2 h.2]
end

mutual
  private theorem traitParentWitness_beqExact_trans :
      ∀ (w1 w2 w3 : TraitParentWitness),
        w1.beqExact w2 = true → w2.beqExact w3 = true → w1.beqExact w3 = true
    | .empty, w2, w3, h12, h23 =>
      (traitParentWitness_beqExact_isEmpty w2 w3 h23).symm.trans h12
    | .mk bp1 ia1, .empty, w3, h12, h23 =>
      traitParentWitness_beqExact_of_isEmpty (.mk bp1 ia1) w3 h12 h23
    | .mk bp1 ia1, .mk bp2 ia2, .empty, h12, h23 =>
      (traitParentWitness_beqExact_isEmpty (.mk bp1 ia1) (.mk bp2 ia2) h12).trans h23
    | .mk bp1 ia1, .mk bp2 ia2, .mk bp3 ia3, h12, h23 => by
      simp only [TraitParentWitness.beqExact, Bool.and_eq_true] at h12 h23 ⊢
      exact ⟨traitParentWitness_beqBuiltinList_trans bp1 bp2 bp3 h12.1 h23.1,
        traitParentWitness_beqListExact_trans ia1 ia2 ia3 h12.2 h23.2⟩

  private theorem traitParentWitness_beqBuiltinList_trans :
      ∀ (bp1 bp2 bp3 : List (ResolvedTraitRef × TraitParentWitness)),
        TraitParentWitness.beqBuiltinList bp1 bp2 = true →
        TraitParentWitness.beqBuiltinList bp2 bp3 = true →
        TraitParentWitness.beqBuiltinList bp1 bp3 = true
    | [], [], [], _, _ => rfl
    | (r1, w1) :: rest1, (r2, w2) :: rest2, (r3, w3) :: rest3, h12, h23 => by
      simp only [TraitParentWitness.beqBuiltinList, Bool.and_eq_true] at h12 h23 ⊢
      exact ⟨⟨resolvedTraitRef_beqExact_trans r1 r2 r3 h12.1.1 h23.1.1,
        traitParentWitness_beqExact_trans w1 w2 w3 h12.1.2 h23.1.2⟩,
        traitParentWitness_beqBuiltinList_trans rest1 rest2 rest3 h12.2 h23.2⟩
    | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by cases h12
    | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => by cases h23

  private theorem traitParentWitness_beqListExact_trans :
      ∀ (ws1 ws2 ws3 : List TraitParentWitness),
        TraitParentWitness.beqListExact ws1 ws2 = true →
        TraitParentWitness.beqListExact ws2 ws3 = true →
        TraitParentWitness.beqListExact ws1 ws3 = true
    | [], ws2, ws3, h12, h23 =>
      (traitParentWitness_beqListExact_isEmpty ws2 ws3 h23).symm.trans h12
    | w1 :: ws1, [], ws3, h12, h23 =>
      traitParentWitness_beqListExact_of_isEmpty (w1 :: ws1) ws3 h12 h23
    | w1 :: ws1, w2 :: ws2, [], h12, h23 =>
      (traitParentWitness_beqListExact_isEmpty (w1 :: ws1) (w2 :: ws2) h12).trans h23
    | w1 :: ws1, w2 :: ws2, w3 :: ws3, h12, h23 => by
      simp only [TraitParentWitness.beqListExact, Bool.and_eq_true] at h12 h23 ⊢
      exact ⟨traitParentWitness_beqExact_trans w1 w2 w3 h12.1 h23.1,
        traitParentWitness_beqListExact_trans ws1 ws2 ws3 h12.2 h23.2⟩
end

private theorem monoEnv_tyArgs_beq_self :
    ∀ (ts : List ResolvedTy), ({ tyArgs := ts, constArgs := [], traitArgs := [] } : MonoEnv) ==
      { tyArgs := ts, constArgs := [], traitArgs := [] }
  | [] => rfl
  | t :: ts => by
    have ih := monoEnv_tyArgs_beq_self ts
    change ((((t.beqExact t && _) && decide True) && true) && true) && true = true
    change (((_ && decide True) && true) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih ⊢
    simp [resolvedTy_beqExact_self t, ih]

private theorem monoEnv_tyArgs_beq_symm :
    ∀ (ts1 ts2 : List ResolvedTy),
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts2, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts1, constArgs := [], traitArgs := [] }) = true
  | [], [], _ => rfl
  | t1 :: ts1, t2 :: ts2, h => by
    change ((((t1.beqExact t2 && _) && decide True) && true) && true) && true = true at h
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h
    have ih := monoEnv_tyArgs_beq_symm ts1 ts2 (by
      change (((_ && decide True) && true) && true) && true = true
      simp [h.2])
    change (((_ && decide True) && true) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih
    change ((((t2.beqExact t1 && _) && decide True) && true) && true) && true = true
    simp only [Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_symm h.1, ih⟩
  | [], _ :: _, h | _ :: _, [], h => by
    change (((false && decide True) && true) && true) && true = true at h; cases h

private theorem monoEnv_tyArgs_beq_trans :
    ∀ (ts1 ts2 ts3 : List ResolvedTy),
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts2, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts2, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts3, constArgs := [], traitArgs := [] }) = true →
      (({ tyArgs := ts1, constArgs := [], traitArgs := [] } : MonoEnv) ==
        { tyArgs := ts3, constArgs := [], traitArgs := [] }) = true
  | [], [], [], _, _ => rfl
  | t1 :: ts1, t2 :: ts2, t3 :: ts3, h12, h23 => by
    change ((((t1.beqExact t2 && _) && decide True) && true) && true) && true = true at h12
    change ((((t2.beqExact t3 && _) && decide True) && true) && true) && true = true at h23
    simp only [Bool.and_true, decide_true, Bool.and_eq_true] at h12 h23
    have ih := monoEnv_tyArgs_beq_trans ts1 ts2 ts3
      (by change (((_ && decide True) && true) && true) && true = true; simp [h12.2])
      (by change (((_ && decide True) && true) && true) && true = true; simp [h23.2])
    change (((_ && decide True) && true) && true) && true = true at ih
    simp only [Bool.and_true, decide_true] at ih
    change ((((t1.beqExact t3 && _) && decide True) && true) && true) && true = true
    simp only [Bool.and_true, decide_true, Bool.and_eq_true]
    exact ⟨resolvedTy_beqExact_trans h12.1 h23.1, ih⟩
  | [], _ :: _, _, h12, _ | _ :: _, [], _, h12, _ => by
    change (((false && decide True) && true) && true) && true = true at h12; cases h12
  | [], [], _ :: _, _, h23 | _ :: _, _ :: _, [], _, h23 => by
    change (((false && decide True) && true) && true) && true = true at h23; cases h23

private theorem monoEnv_selfTraitRef_beq_self :
    ∀ (s : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s }) = true
  | none => rfl
  | some r => by
    change ((((true && decide True) && true) && r.beqExact r) && true) = true
    simp [resolvedTraitRef_beqExact_self r]

private theorem monoEnv_selfTraitRef_beq_symm :
    ∀ (s1 s2 : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 }) = true
  | none, none, _ => rfl
  | some r1, some r2, h => by
    change ((((true && decide True) && true) && r1.beqExact r2) && true) = true at h
    simp only [Bool.true_and, Bool.and_true, decide_true] at h
    change ((((true && decide True) && true) && r2.beqExact r1) && true) = true
    simp [resolvedTraitRef_beqExact_symm r1 r2 h]
  | none, some _, h | some _, none, h => by
    change ((((true && decide True) && true) && false) && true) = true at h
    simp at h

private theorem monoEnv_selfTraitRef_beq_trans :
    ∀ (s1 s2 s3 : Option ResolvedTraitRef),
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s2 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s3 }) = true →
      (({ tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s1 } : MonoEnv) ==
        { tyArgs := [], constArgs := [], traitArgs := [], selfTraitRef? := s3 }) = true
  | none, none, none, _, _ => rfl
  | some r1, some r2, some r3, h12, h23 => by
    change ((((true && decide True) && true) && r1.beqExact r2) && true) = true at h12
    change ((((true && decide True) && true) && r2.beqExact r3) && true) = true at h23
    simp only [Bool.true_and, Bool.and_true, decide_true] at h12 h23
    change ((((true && decide True) && true) && r1.beqExact r3) && true) = true
    simp [resolvedTraitRef_beqExact_trans r1 r2 r3 h12 h23]
  | none, some _, _, h12, _ | some _, none, _, h12, _ => by
    change ((((true && decide True) && true) && false) && true) = true at h12; simp at h12
  | none, none, some _, _, h23 | some _, some _, none, _, h23 => by
    change ((((true && decide True) && true) && false) && true) = true at h23; simp at h23

instance : ReflBEq MonoEnv where
  rfl {a} := by
    cases a with | mk ts cs trs str ps =>
    have hts := monoEnv_tyArgs_beq_self ts
    change ((((_ && decide True) && true) && true) && true) = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hstr := monoEnv_selfTraitRef_beq_self str
    change ((((true && decide True) && true) && _) && true) = true at hstr
    simp only [Bool.true_and, Bool.and_true, decide_true] at hstr
    change (_ && (cs == cs) && ResolvedTraitRef.beqListExact trs trs && _ &&
      TraitParentWitness.beqListExact ps ps) = true
    simp [hts, resolvedTraitRef_beqListExact_self trs, hstr, traitParentWitness_beqListExact_self ps]

instance : EquivBEq MonoEnv where
  symm {a b} h := by
    cases a with | mk ts1 cs1 trs1 str1 ps1 =>
    cases b with | mk ts2 cs2 trs2 str2 ps2 =>
    change (_ && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 && _ &&
      TraitParentWitness.beqListExact ps1 ps2) = true at h
    simp only [Bool.and_eq_true] at h
    have hts := monoEnv_tyArgs_beq_symm ts1 ts2 (by
      change ((((_ && decide True) && true) && true) && true) = true
      simp [h.1.1.1.1])
    change ((((_ && decide True) && true) && true) && true) = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hstr := monoEnv_selfTraitRef_beq_symm str1 str2 (by
      change ((((true && decide True) && true) && _) && true) = true
      simp [h.1.2])
    change ((((true && decide True) && true) && _) && true) = true at hstr
    simp only [Bool.true_and, Bool.and_true, decide_true] at hstr
    change (_ && (cs2 == cs1) && ResolvedTraitRef.beqListExact trs2 trs1 && _ &&
      TraitParentWitness.beqListExact ps2 ps1) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hts, BEq.symm h.1.1.1.2⟩, resolvedTraitRef_beqListExact_symm trs1 trs2 h.1.1.2⟩, hstr⟩,
      traitParentWitness_beqListExact_symm ps1 ps2 h.2⟩
  trans {a b c} hab hbc := by
    cases a with | mk ts1 cs1 trs1 str1 ps1 =>
    cases b with | mk ts2 cs2 trs2 str2 ps2 =>
    cases c with | mk ts3 cs3 trs3 str3 ps3 =>
    change (_ && (cs1 == cs2) && ResolvedTraitRef.beqListExact trs1 trs2 && _ &&
      TraitParentWitness.beqListExact ps1 ps2) = true at hab
    change (_ && (cs2 == cs3) && ResolvedTraitRef.beqListExact trs2 trs3 && _ &&
      TraitParentWitness.beqListExact ps2 ps3) = true at hbc
    simp only [Bool.and_eq_true] at hab hbc
    have hts := monoEnv_tyArgs_beq_trans ts1 ts2 ts3
      (by change ((((_ && decide True) && true) && true) && true) = true; simp [hab.1.1.1.1])
      (by change ((((_ && decide True) && true) && true) && true) = true; simp [hbc.1.1.1.1])
    change ((((_ && decide True) && true) && true) && true) = true at hts
    simp only [Bool.and_true, decide_true] at hts
    have hstr := monoEnv_selfTraitRef_beq_trans str1 str2 str3
      (by change ((((true && decide True) && true) && _) && true) = true; simp [hab.1.2])
      (by change ((((true && decide True) && true) && _) && true) = true; simp [hbc.1.2])
    change ((((true && decide True) && true) && _) && true) = true at hstr
    simp only [Bool.true_and, Bool.and_true, decide_true] at hstr
    change (_ && (cs1 == cs3) && ResolvedTraitRef.beqListExact trs1 trs3 && _ &&
      TraitParentWitness.beqListExact ps1 ps3) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hts, BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩,
      resolvedTraitRef_beqListExact_trans trs1 trs2 trs3 hab.1.1.2 hbc.1.1.2⟩, hstr⟩,
      traitParentWitness_beqListExact_trans ps1 ps2 ps3 hab.2 hbc.2⟩

instance : ReflBEq MonoKey where
  rfl {a} := by
    cases a with | mk f e s cg ca =>
    change (f == f && e == e && s == s && cg == cg && ca == ca) = true
    simp

instance : EquivBEq MonoKey where
  symm {a b} h := by
    cases a with | mk f1 e1 s1 cg1 ca1 =>
    cases b with | mk f2 e2 s2 cg2 ca2 =>
    change (f1 == f2 && e1 == e2 && s1 == s2 && cg1 == cg2 && ca1 == ca2) = true at h
    change (f2 == f1 && e2 == e1 && s2 == s1 && cg2 == cg1 && ca2 == ca1) = true
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨BEq.symm h.1.1.1.1, BEq.symm h.1.1.1.2⟩, BEq.symm h.1.1.2⟩, BEq.symm h.1.2⟩,
      BEq.symm h.2⟩
  trans {a b c} hab hbc := by
    cases a with | mk f1 e1 s1 cg1 ca1 =>
    cases b with | mk f2 e2 s2 cg2 ca2 =>
    cases c with | mk f3 e3 s3 cg3 ca3 =>
    change (f1 == f2 && e1 == e2 && s1 == s2 && cg1 == cg2 && ca1 == ca2) = true at hab
    change (f2 == f3 && e2 == e3 && s2 == s3 && cg2 == cg3 && ca2 == ca3) = true at hbc
    change (f1 == f3 && e1 == e3 && s1 == s3 && cg1 == cg3 && ca1 == ca3) = true
    simp only [Bool.and_eq_true] at hab hbc ⊢
    exact ⟨⟨⟨⟨BEq.trans hab.1.1.1.1 hbc.1.1.1.1, BEq.trans hab.1.1.1.2 hbc.1.1.1.2⟩,
      BEq.trans hab.1.1.2 hbc.1.1.2⟩, BEq.trans hab.1.2 hbc.1.2⟩,
      BEq.trans hab.2 hbc.2⟩

instance : ReflBEq VTableMonoKey where
  rfl {a} := by
    cases a with | mk g e =>
    change (g == g && e == e) = true
    simp

instance : EquivBEq VTableMonoKey where
  symm {a b} h := by
    cases a with | mk g1 e1 =>
    cases b with | mk g2 e2 =>
    change (g1 == g2 && e1 == e2) = true at h
    change (g2 == g1 && e2 == e1) = true
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨BEq.symm h.1, BEq.symm h.2⟩
  trans {a b c} hab hbc := by
    cases a with | mk g1 e1 =>
    cases b with | mk g2 e2 =>
    cases c with | mk g3 e3 =>
    change (g1 == g2 && e1 == e2) = true at hab
    change (g2 == g3 && e2 == e3) = true at hbc
    change (g1 == g3 && e1 == e3) = true
    simp only [Bool.and_eq_true] at hab hbc ⊢
    exact ⟨BEq.trans hab.1 hbc.1, BEq.trans hab.2 hbc.2⟩

end LawfulBEqInstances

section NameAndListHelpers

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

theorem list_find?_reverse_cons {K V : Type} [BEq K] [LawfulBEq K]
    (l : List (K × V)) (k : K) (v : V) (hnone : l.find? (fun p => p.1 == k) = none) :
    ((k, v) :: l).reverse.find? (fun p => p.1 == k) = some (k, v) := by
  rw [List.reverse_cons, List.find?_append]
  have hrev : l.reverse.find? (fun p => p.1 == k) = none := by
    cases h : l.reverse.find? (fun p => p.1 == k) with
    | none => rfl
    | some p =>
      have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
      have hpred := List.find?_some h
      have hsome := List.find?_eq_none.mp hnone p hmem
      exact absurd hpred hsome
  rw [hrev]
  simp

private theorem mem_nodup_fst_eq {K V : Type} {l : List (K × V)}
    (hnodup : (l.map Prod.fst).Nodup) {k : K} {v1 v2 : V}
    (h1 : (k, v1) ∈ l) (h2 : (k, v2) ∈ l) : v1 = v2 := by
  induction l with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h1 with h1hd | h1tl <;> rcases List.mem_cons.mp h2 with h2hd | h2tl
    · rw [← h1hd] at h2hd; exact (Prod.mk.inj h2hd).2.symm
    · have hk : hd.fst = k := congrArg Prod.fst h1hd.symm
      rw [hk] at hnodup; exact absurd (List.mem_map_of_mem (f := Prod.fst) h2tl) hnodup.1
    · have hk : hd.fst = k := congrArg Prod.fst h2hd.symm
      rw [hk] at hnodup; exact absurd (List.mem_map_of_mem (f := Prod.fst) h1tl) hnodup.1
    · exact ih hnodup.2 h1tl h2tl

theorem list_find?_reverse_of_find? {K V : Type} [BEq K] [LawfulBEq K]
    (l : List (K × V)) (hnodup : (l.map Prod.fst).Nodup) (k : K) (v : V) :
    l.find? (fun p => p.1 == k) = some (k, v) ↔
      l.reverse.find? (fun p => p.1 == k) = some (k, v) := by
  constructor
  · intro h
    have hmem := List.mem_of_find?_eq_some h
    have hmemRev : (k, v) ∈ l.reverse := List.mem_reverse.mpr hmem
    cases hr : l.reverse.find? (fun p => p.1 == k) with
    | none =>
      exact absurd (beq_self_eq_true k) (List.find?_eq_none.mp hr (k, v) hmemRev)
    | some p =>
      have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hr)
      have hp_pred := List.find?_some hr
      simp only [beq_iff_eq] at hp_pred
      rcases p with ⟨pk, pv⟩
      dsimp only at hp_pred
      subst hp_pred
      rw [mem_nodup_fst_eq hnodup hp_mem hmem]
  · intro h
    have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    cases hf : l.find? (fun p => p.1 == k) with
    | none =>
      exact absurd (beq_self_eq_true k) (List.find?_eq_none.mp hf (k, v) hmem)
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_pred := List.find?_some hf
      simp only [beq_iff_eq] at hp_pred
      rcases p with ⟨pk, pv⟩
      dsimp only at hp_pred
      subst hp_pred
      rw [mem_nodup_fst_eq hnodup hp_mem hmem]

theorem list_find?_reverse_append_left {K V : Type} [BEq K]
    (pref l : List (K × V)) (k : K) (v : V)
    (h : (l.reverse.find? (fun p => p.1 == k)).map Prod.snd = some v) :
    (((pref ++ l).reverse).find? (fun p => p.1 == k)).map Prod.snd = some v := by
  rw [List.reverse_append, List.find?_append]
  cases hf : l.reverse.find? (fun p => p.1 == k) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; simpa using h

theorem list_find?_reverse_append_left_pred {α V : Type}
    (pref l : List (α × V)) (pred : α × V → Bool) (v : V)
    (h : (l.reverse.find? pred).map Prod.snd = some v) :
    (((pref ++ l).reverse).find? pred).map Prod.snd = some v := by
  rw [List.reverse_append, List.find?_append]
  cases hf : l.reverse.find? pred with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; simpa using h

theorem list_find?_reverse_map_snd_of_beq_mem_eqv {K V : Type} [BEq K] [EquivBEq K]
    (l : List (K × V)) (k k' : K) (v : V)
    (hpw : l.Pairwise (fun a b => (a.1 == b.1) = false))
    (hmem : (k', v) ∈ l) (hbeq : (k' == k) = true) :
    (l.reverse.find? (fun p => p.1 == k)).map Prod.snd = some v := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhd, htl⟩
    rw [List.reverse_cons, List.find?_append]
    rcases List.mem_cons.mp hmem with hhead | htail
    · subst hhead
      have hnone : tl.reverse.find? (fun p => p.1 == k) = none := by
        cases hf : tl.reverse.find? (fun p => p.1 == k) with
        | none => rfl
        | some p =>
          have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
          have hp_pred : (p.1 == k) = true := by simpa using List.find?_some hf
          have hfalse : (k' == p.1) = false := hhd p hp_mem
          have htrue : (k' == p.1) = true := BEq.trans hbeq (BEq.symm hp_pred)
          rw [hfalse] at htrue; cases htrue
      rw [hnone]
      simp [hbeq]
    · have hrec := ih htl htail
      cases hf : tl.reverse.find? (fun p => p.1 == k) with
      | none => rw [hf] at hrec; cases hrec
      | some p => rw [hf] at hrec; simpa using hrec

theorem list_find?_reverse_map_snd_of_beq_mem {K V : Type} [BEq K] [EquivBEq K]
    (l : List (K × V)) (k : K) (v : V)
    (hpw : l.Pairwise (fun a b => (a.1 == b.1) = false))
    (hmem : (k, v) ∈ l) :
    (l.reverse.find? (fun p => p.1 == k)).map Prod.snd = some v :=
  list_find?_reverse_map_snd_of_beq_mem_eqv l k k v hpw hmem (beq_self_eq_true k)

theorem list_find?_reverse_map_snd_of_mem_unique {K V : Type} [BEq K] [ReflBEq K]
    (l : List (K × V)) (k : K) (v : V)
    (hmem : (k, v) ∈ l)
    (huniq : ∀ p ∈ l, (p.1 == k) = true → p.2 = v) :
    (l.reverse.find? (fun p => p.1 == k)).map Prod.snd = some v := by
  cases hr : l.reverse.find? (fun p => p.1 == k) with
  | none =>
    exact absurd (beq_self_eq_true k)
      (List.find?_eq_none.mp hr (k, v) (List.mem_reverse.mpr hmem))
  | some p =>
    have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hr)
    have hp_pred : (p.1 == k) = true := by simpa using List.find?_some hr
    simp [huniq p hp_mem hp_pred]

theorem list_find?_eq_some_iff_mem_of_nodup {K V : Type} [BEq K] [LawfulBEq K]
    (l : List (K × V)) (hnodup : (l.map Prod.fst).Nodup) (k : K) (v : V) :
    l.find? (fun p => p.1 == k) = some (k, v) ↔ (k, v) ∈ l := by
  constructor
  · exact List.mem_of_find?_eq_some
  · intro hmem
    cases hf : l.find? (fun p => p.1 == k) with
    | none =>
      exact absurd (beq_self_eq_true k) (List.find?_eq_none.mp hf (k, v) hmem)
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_pred := List.find?_some hf
      simp only [beq_iff_eq] at hp_pred
      rcases p with ⟨pk, pv⟩
      dsimp only at hp_pred
      subst hp_pred
      rw [mem_nodup_fst_eq hnodup hp_mem hmem]

theorem list_find?_reverse_map_snd_iff {K V : Type} [BEq K] [LawfulBEq K]
    (l : List (K × V)) (hnodup : (l.map Prod.fst).Nodup) (k : K) (v : V) :
    (l.reverse.find? (fun p => p.1 == k)).map Prod.snd = some v ↔ (k, v) ∈ l := by
  constructor
  · intro h
    cases hr : l.reverse.find? (fun p => p.1 == k) with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have hp_pred := List.find?_some hr
      simp only [beq_iff_eq] at hp_pred
      have hp_mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hr)
      rcases p with ⟨pk, pv⟩
      dsimp only at h hp_pred
      subst h; subst hp_pred
      exact hp_mem
  · intro hmem
    have hfind := (list_find?_eq_some_iff_mem_of_nodup l hnodup k v).mpr hmem
    have hrev := (list_find?_reverse_of_find? l hnodup k v).mp hfind
    simp [hrev]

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
    subst hRun
    exact hInit
  | cons x rest ih =>
    rw [List.forIn_cons] at hRun
    cases hf : f x init with
    | error e =>
      simp [hf, bind, Except.bind] at hRun
    | ok step =>
      have hP := hStep x (List.mem_cons_self ..) init hInit step hf
      simp only [hf, bind, Except.bind] at hRun
      cases step with
      | done b' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hRun
        subst hRun
        exact hP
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

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

theorem ListRel.append {α β : Type} {R : α → β → Prop} {as1 as2 : List α} {bs1 bs2 : List β}
    (h1 : ListRel R as1 bs1) (h2 : ListRel R as2 bs2) :
    ListRel R (as1 ++ as2) (bs1 ++ bs2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact ListRel.cons ha ih

theorem ListRel.mem_left {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hab htl ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · rcases ih hmem with ⟨b, hb, hr⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

end NameAndListHelpers

/-! ## Section 2: `MonoTables`, State Monotonicity, and Embedding -/

section MonoTablesSection

/-- Exact `BEq` on `Option ResolvedTraitRef` matching `internBuiltinSizedVTable?` in `Monomorphize.lean`. -/
def optTrBeqExact : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | some a, some b => a.beqExact b
  | none, none => true
  | _, _ => false

theorem optTrBeqExact_self (o : Option ResolvedTraitRef) :
    optTrBeqExact o o = true := by
  cases o with
  | none => rfl
  | some a => exact resolvedTraitRef_beqExact_self a

theorem optTrBeqExact_symm :
    ∀ {a b : Option ResolvedTraitRef},
      optTrBeqExact a b = true → optTrBeqExact b a = true
  | none, none, _ => rfl
  | some a, some b, h => resolvedTraitRef_beqExact_symm a b h
  | none, some _, h | some _, none, h => by cases h

theorem optTrBeqExact_trans :
    ∀ {a b c : Option ResolvedTraitRef},
      optTrBeqExact a b = true → optTrBeqExact b c = true → optTrBeqExact a c = true
  | none, none, none, _, _ => rfl
  | some a, some b, some c, hab, hbc => resolvedTraitRef_beqExact_trans a b c hab hbc
  | none, some _, _, hab, _ | some _, none, _, hab, _ => by cases hab
  | none, none, some _, _, hbc | some _, some _, none, _, hbc => by cases hbc

/-- Read-only lookup tables extracted from a monomorphized `MonoState` and reachable globals. -/
structure MonoTables where
  fnOfKey          : MonoKey → Option FnName
  vtOfKey          : VTableMonoKey → Option VTableName
  synthVtOf        : Nat → MonoEnv → Option VTableName
  builtinVtOf      : Nat → PointeeInfo → Option ResolvedTraitRef → Option VTableName
  dropShim         : Nat → Ty → ResolvedTraitRef → Option FnName
  vtableMethodShim : Nat → FnName → Ty → CallingConvention → Bool → Option FnName
  dynTrampoline    : Nat → Nat → Nat → List (Nat × Nat) → List Ty → Ty → Option FnName
  superGetter      : VTableName → Nat → Option FnName
  staticGetter     : Nat → Ty → Option FnName
  builtinCopyClone : Bool → ResolvedTy → Option FnName
  staticInitAddr   : Nat → Bool → Option FnName
  staticInitLock   : Option GlobalName
  constInitCache   : Nat → MonoEnv → Option (GlobalName × GlobalName)
  staticInitData   : Nat → Option (GlobalName × GlobalName)
  globalOfId       : Nat → Option GlobalName

/-- Extract `MonoTables` from the final `MonoState` and `reachGlobals` of `monomorphize?`. -/
def MonoTables.ofState (st : MonoState) (reachGlobals : List Nat) : MonoTables where
  fnOfKey k := (st.assigned.reverse.find? (fun p => p.1 == k)).map Prod.snd
  vtOfKey k := (st.vtableAssigned.reverse.find? (fun p => p.1 == k)).map Prod.snd
  synthVtOf implId env := (st.synthVTables.reverse.find? (fun p => p.1 == (implId, env))).map Prod.snd
  builtinVtOf tid pi dRef? :=
    (st.builtinSizedVTables.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == pi && optTrBeqExact p.1.2.2 dRef?)).map Prod.snd
  dropShim tid selfTy dRef :=
    (st.dropShims.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == selfTy && p.1.2.2.beqExact dRef)).map Prod.snd
  vtableMethodShim tid concreteFn dynRecvTy shimAbi isByValueSelf :=
    (st.vtableMethodShims.reverse.find? (fun p => p.1 == (tid, concreteFn, dynRecvTy, shimAbi, isByValueSelf))).map Prod.snd
  dynTrampoline vtTid tid slotIdx superSlotPath argTys retTy :=
    (st.dynTrampolines.reverse.find? (fun p => p.1 == (vtTid, tid, slotIdx, superSlotPath, argTys, retTy))).map Prod.snd
  superGetter vtName superTid :=
    (st.superGetters.reverse.find? (fun p => p.1 == (vtName, superTid))).map Prod.snd
  staticGetter gid ty :=
    (st.staticGlobalGetters.reverse.find? (fun p => p.1 == (gid, ty))).map Prod.snd
  builtinCopyClone isCloneFrom rSelf :=
    (st.builtinCopyClones.reverse.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf)).map Prod.snd
  staticInitAddr gid inStaticInit :=
    (st.staticInitAddrs.reverse.find? (fun p => p.1 == (gid, inStaticInit))).map Prod.snd
  staticInitLock := st.staticInitLockGlobal?
  constInitCache funId env :=
    (st.constInitCaches.reverse.find? (fun p => p.1 == (funId, env))).map Prod.snd
  staticInitData gid :=
    (st.staticInitData.reverse.find? (fun p => p.1 == gid)).map Prod.snd
  globalOfId gid :=
    if reachGlobals.contains gid then some ⟨mkName gid⟩ else none

/-- Pure list-prefix and ID-counter monotonicity of `MonoState` (requires no `UInt32` bounds). -/
structure MonoState.RawSub (st1 st2 : MonoState) : Prop where
  nextFn_le            : st1.nextFnId ≤ st2.nextFnId
  nextVt_le            : st1.nextVTableId ≤ st2.nextVTableId
  nextProm_le          : st1.nextPromotedGlobalId ≤ st2.nextPromotedGlobalId
  assigned_ext         : ∃ pref, st2.assigned = pref ++ st1.assigned
  vt_ext               : ∃ pref, st2.vtableAssigned = pref ++ st1.vtableAssigned
  synth_ext            : ∃ pref, st2.synthVTables = pref ++ st1.synthVTables
  builtin_ext          : ∃ pref, st2.builtinSizedVTables = pref ++ st1.builtinSizedVTables
  dropShims_ext        : ∃ pref, st2.dropShims = pref ++ st1.dropShims
  vtableMethodShims_ext : ∃ pref, st2.vtableMethodShims = pref ++ st1.vtableMethodShims
  super_ext            : ∃ pref, st2.superGetters = pref ++ st1.superGetters
  dyn_ext              : ∃ pref, st2.dynTrampolines = pref ++ st1.dynTrampolines
  static_ext           : ∃ pref, st2.staticGlobalGetters = pref ++ st1.staticGlobalGetters
  builtinCopyClones_ext : ∃ pref, st2.builtinCopyClones = pref ++ st1.builtinCopyClones
  staticInitAddrs_ext  : ∃ pref, st2.staticInitAddrs = pref ++ st1.staticInitAddrs
  staticInitLock_ext   : ∀ lockName, st1.staticInitLockGlobal? = some lockName → st2.staticInitLockGlobal? = some lockName
  constInitCaches_ext  : ∃ pref, st2.constInitCaches = pref ++ st1.constInitCaches
  staticInitData_ext   : ∃ pref, st2.staticInitData = pref ++ st1.staticInitData
  globals_ext          : ∃ pref, st2.usedGlobals = pref ++ st1.usedGlobals
  promoted_ext         : ∃ pref, st2.promotedGlobals = pref ++ st1.promotedGlobals
  promoted_new         : ∀ p ∈ st2.promotedGlobals, p ∈ st1.promotedGlobals ∨
    ∃ pid, st1.nextPromotedGlobalId ≤ pid ∧ pid < st2.nextPromotedGlobalId ∧ p.1 = ⟨mkName pid⟩

theorem MonoState.RawSub.refl (st : MonoState) : MonoState.RawSub st st where
  nextFn_le := Nat.le_refl _
  nextVt_le := Nat.le_refl _
  nextProm_le := Nat.le_refl _
  assigned_ext := ⟨[], rfl⟩
  vt_ext := ⟨[], rfl⟩
  synth_ext := ⟨[], rfl⟩
  builtin_ext := ⟨[], rfl⟩
  dropShims_ext := ⟨[], rfl⟩
  vtableMethodShims_ext := ⟨[], rfl⟩
  super_ext := ⟨[], rfl⟩
  dyn_ext := ⟨[], rfl⟩
  static_ext := ⟨[], rfl⟩
  builtinCopyClones_ext := ⟨[], rfl⟩
  staticInitAddrs_ext := ⟨[], rfl⟩
  staticInitLock_ext _ h := h
  constInitCaches_ext := ⟨[], rfl⟩
  staticInitData_ext := ⟨[], rfl⟩
  globals_ext := ⟨[], rfl⟩
  promoted_ext := ⟨[], rfl⟩
  promoted_new _ h := Or.inl h

theorem MonoState.RawSub.trans {st1 st2 st3 : MonoState}
    (h12 : MonoState.RawSub st1 st2) (h23 : MonoState.RawSub st2 st3) :
    MonoState.RawSub st1 st3 where
  nextFn_le := Nat.le_trans h12.nextFn_le h23.nextFn_le
  nextVt_le := Nat.le_trans h12.nextVt_le h23.nextVt_le
  nextProm_le := Nat.le_trans h12.nextProm_le h23.nextProm_le
  assigned_ext :=
    let ⟨p1, e1⟩ := h12.assigned_ext
    let ⟨p2, e2⟩ := h23.assigned_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  vt_ext :=
    let ⟨p1, e1⟩ := h12.vt_ext
    let ⟨p2, e2⟩ := h23.vt_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  synth_ext :=
    let ⟨p1, e1⟩ := h12.synth_ext
    let ⟨p2, e2⟩ := h23.synth_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  builtin_ext :=
    let ⟨p1, e1⟩ := h12.builtin_ext
    let ⟨p2, e2⟩ := h23.builtin_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  dropShims_ext :=
    let ⟨p1, e1⟩ := h12.dropShims_ext
    let ⟨p2, e2⟩ := h23.dropShims_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  vtableMethodShims_ext :=
    let ⟨p1, e1⟩ := h12.vtableMethodShims_ext
    let ⟨p2, e2⟩ := h23.vtableMethodShims_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  super_ext :=
    let ⟨p1, e1⟩ := h12.super_ext
    let ⟨p2, e2⟩ := h23.super_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  dyn_ext :=
    let ⟨p1, e1⟩ := h12.dyn_ext
    let ⟨p2, e2⟩ := h23.dyn_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  static_ext :=
    let ⟨p1, e1⟩ := h12.static_ext
    let ⟨p2, e2⟩ := h23.static_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  builtinCopyClones_ext :=
    let ⟨p1, e1⟩ := h12.builtinCopyClones_ext
    let ⟨p2, e2⟩ := h23.builtinCopyClones_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  staticInitAddrs_ext :=
    let ⟨p1, e1⟩ := h12.staticInitAddrs_ext
    let ⟨p2, e2⟩ := h23.staticInitAddrs_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  staticInitLock_ext lockName h :=
    h23.staticInitLock_ext lockName (h12.staticInitLock_ext lockName h)
  constInitCaches_ext :=
    let ⟨p1, e1⟩ := h12.constInitCaches_ext
    let ⟨p2, e2⟩ := h23.constInitCaches_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  staticInitData_ext :=
    let ⟨p1, e1⟩ := h12.staticInitData_ext
    let ⟨p2, e2⟩ := h23.staticInitData_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  globals_ext :=
    let ⟨p1, e1⟩ := h12.globals_ext
    let ⟨p2, e2⟩ := h23.globals_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  promoted_ext :=
    let ⟨p1, e1⟩ := h12.promoted_ext
    let ⟨p2, e2⟩ := h23.promoted_ext
    ⟨p2 ++ p1, by rw [e2, e1, List.append_assoc]⟩
  promoted_new p hp := by
    rcases h23.promoted_new p hp with h2 | ⟨pid, hlo, hhi, hnm⟩
    · rcases h12.promoted_new p h2 with h1 | ⟨pid, hlo, hhi, hnm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨pid, hlo, Nat.lt_of_lt_of_le hhi h23.nextProm_le, hnm⟩
    · exact Or.inr ⟨pid, Nat.le_trans h12.nextProm_le hlo, hhi, hnm⟩

/-- Full `MonoState` monotonicity including compiled `functions` and `vtables` maps. -/
structure MonoState.Sub (st1 st2 : MonoState) : Prop extends MonoState.RawSub st1 st2 where
  funs_ext    : ∀ fnName fn, st1.functions.get fnName = some fn → st2.functions.get fnName = some fn
  vtables_ext : ∀ vtName vt, st1.vtables.get vtName = some vt → st2.vtables.get vtName = some vt

theorem MonoState.Sub.refl (st : MonoState) : MonoState.Sub st st where
  toRawSub := MonoState.RawSub.refl st
  funs_ext _ _ h := h
  vtables_ext _ _ h := h

theorem MonoState.Sub.trans {st1 st2 st3 : MonoState}
    (h12 : MonoState.Sub st1 st2) (h23 : MonoState.Sub st2 st3) :
    MonoState.Sub st1 st3 where
  toRawSub := MonoState.RawSub.trans h12.toRawSub h23.toRawSub
  funs_ext fnName fn h := h23.funs_ext fnName fn (h12.funs_ext fnName fn h)
  vtables_ext vtName vt h := h23.vtables_ext vtName vt (h12.vtables_ext vtName vt h)

/-- Embedding of an intermediate `MonoState` into the final `(prog, tbl)`. -/
structure MonoTables.Embedded (st : MonoState) (prog : Program) (tbl : MonoTables) : Prop where
  fn_sub : ∀ k nm, (st.assigned.reverse.find? (fun p => p.1 == k)).map Prod.snd = some nm →
    tbl.fnOfKey k = some nm
  vt_sub : ∀ k nm, (st.vtableAssigned.reverse.find? (fun p => p.1 == k)).map Prod.snd = some nm →
    tbl.vtOfKey k = some nm
  synth_sub : ∀ implId env nm,
    (st.synthVTables.reverse.find? (fun p => p.1 == (implId, env))).map Prod.snd = some nm →
    tbl.synthVtOf implId env = some nm
  builtin_sub : ∀ tid pi dRef? nm,
    (st.builtinSizedVTables.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == pi && optTrBeqExact p.1.2.2 dRef?)).map Prod.snd = some nm →
    tbl.builtinVtOf tid pi dRef? = some nm
  dropShim_sub : ∀ tid selfTy dRef nm,
    (st.dropShims.reverse.find? (fun p => p.1.1 == tid && p.1.2.1 == selfTy && p.1.2.2.beqExact dRef)).map Prod.snd = some nm →
    tbl.dropShim tid selfTy dRef = some nm
  vtableMethodShim_sub : ∀ tid concreteFn dynRecvTy shimAbi isByValueSelf nm,
    (st.vtableMethodShims.reverse.find?
      (fun p => p.1 == (tid, concreteFn, dynRecvTy, shimAbi, isByValueSelf))).map Prod.snd = some nm →
    tbl.vtableMethodShim tid concreteFn dynRecvTy shimAbi isByValueSelf = some nm
  dyn_sub : ∀ vtTid tid slotIdx superSlotPath argTys retTy nm,
    (st.dynTrampolines.reverse.find? (fun p => p.1 == (vtTid, tid, slotIdx, superSlotPath, argTys, retTy))).map Prod.snd = some nm →
    tbl.dynTrampoline vtTid tid slotIdx superSlotPath argTys retTy = some nm
  super_sub : ∀ vtName superTid nm,
    (st.superGetters.reverse.find? (fun p => p.1 == (vtName, superTid))).map Prod.snd = some nm →
    tbl.superGetter vtName superTid = some nm
  static_sub : ∀ gid ty nm,
    (st.staticGlobalGetters.reverse.find? (fun p => p.1 == (gid, ty))).map Prod.snd = some nm →
    tbl.staticGetter gid ty = some nm
  builtinCopyClone_sub : ∀ isCloneFrom rSelf nm,
    (st.builtinCopyClones.reverse.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf)).map Prod.snd = some nm →
    tbl.builtinCopyClone isCloneFrom rSelf = some nm
  staticInitAddr_sub : ∀ gid inStaticInit nm,
    (st.staticInitAddrs.reverse.find? (fun p => p.1 == (gid, inStaticInit))).map Prod.snd = some nm →
    tbl.staticInitAddr gid inStaticInit = some nm
  staticInitLock_sub : ∀ lockName,
    st.staticInitLockGlobal? = some lockName →
    tbl.staticInitLock = some lockName
  constInitCaches_sub : ∀ funId env pair,
    (st.constInitCaches.reverse.find? (fun p => p.1 == (funId, env))).map Prod.snd = some pair →
    tbl.constInitCache funId env = some pair
  staticInitData_sub : ∀ gid pair,
    (st.staticInitData.reverse.find? (fun p => p.1 == gid)).map Prod.snd = some pair →
    tbl.staticInitData gid = some pair
  used_globals_sub : ∀ gid, gid ∈ st.usedGlobals →
    ∃ gName, tbl.globalOfId gid = some gName ∧ gName = ⟨mkName gid⟩
  promoted_sub : ∀ gName g, (gName, g) ∈ st.promotedGlobals → prog.globals.get gName = some g
  funs_sub : ∀ fnName fn, st.functions.get fnName = some fn → prog.functions.get fnName = some fn
  vtables_sub : ∀ vtName vt, st.vtables.get vtName = some vt → prog.vtables.get vtName = some vt

theorem MonoTables.Embedded.of_sub {st1 st2 : MonoState} {prog : Program} {tbl : MonoTables}
    (hsub : MonoState.Sub st1 st2) (hemb : MonoTables.Embedded st2 prog tbl) :
    MonoTables.Embedded st1 prog tbl where
  fn_sub k nm h := by
    rcases hsub.assigned_ext with ⟨pref, hp⟩
    apply hemb.fn_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  vt_sub k nm h := by
    rcases hsub.vt_ext with ⟨pref, hp⟩
    apply hemb.vt_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  synth_sub implId env nm h := by
    rcases hsub.synth_ext with ⟨pref, hp⟩
    apply hemb.synth_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  builtin_sub tid pi dRef? nm h := by
    rcases hsub.builtin_ext with ⟨pref, hp⟩
    apply hemb.builtin_sub
    rw [hp]
    exact list_find?_reverse_append_left_pred pref _ _ _ h
  dropShim_sub tid selfTy dRef nm h := by
    rcases hsub.dropShims_ext with ⟨pref, hp⟩
    apply hemb.dropShim_sub
    rw [hp]
    exact list_find?_reverse_append_left_pred pref _ _ _ h
  vtableMethodShim_sub tid concreteFn dynRecvTy shimAbi isByValueSelf nm h := by
    rcases hsub.vtableMethodShims_ext with ⟨pref, hp⟩
    apply hemb.vtableMethodShim_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  dyn_sub vtTid tid slotIdx superSlotPath argTys retTy nm h := by
    rcases hsub.dyn_ext with ⟨pref, hp⟩
    apply hemb.dyn_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  super_sub vtName superTid nm h := by
    rcases hsub.super_ext with ⟨pref, hp⟩
    apply hemb.super_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  static_sub gid ty nm h := by
    rcases hsub.static_ext with ⟨pref, hp⟩
    apply hemb.static_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  builtinCopyClone_sub isCloneFrom rSelf nm h := by
    rcases hsub.builtinCopyClones_ext with ⟨pref, hp⟩
    apply hemb.builtinCopyClone_sub
    rw [hp]
    exact list_find?_reverse_append_left_pred pref _ _ _ h
  staticInitAddr_sub gid inStaticInit nm h := by
    rcases hsub.staticInitAddrs_ext with ⟨pref, hp⟩
    apply hemb.staticInitAddr_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  staticInitLock_sub lockName h :=
    hemb.staticInitLock_sub lockName (hsub.staticInitLock_ext lockName h)
  constInitCaches_sub funId env pair h := by
    rcases hsub.constInitCaches_ext with ⟨pref, hp⟩
    apply hemb.constInitCaches_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  staticInitData_sub gid pair h := by
    rcases hsub.staticInitData_ext with ⟨pref, hp⟩
    apply hemb.staticInitData_sub
    rw [hp]
    exact list_find?_reverse_append_left pref _ _ _ h
  used_globals_sub gid h := by
    rcases hsub.globals_ext with ⟨pref, hp⟩
    apply hemb.used_globals_sub
    rw [hp]
    exact List.mem_append.mpr (Or.inr h)
  promoted_sub gName g h := by
    rcases hsub.promoted_ext with ⟨pref, hp⟩
    apply hemb.promoted_sub
    rw [hp]
    exact List.mem_append.mpr (Or.inr h)
  funs_sub fnName fn h := hemb.funs_sub fnName fn (hsub.funs_ext fnName fn h)
  vtables_sub vtName vt h := hemb.vtables_sub vtName vt (hsub.vtables_ext vtName vt h)

/-- Minimum fresh global ID guaranteed disjoint from all `bundle.globals`.
    Matches the initial `nextPromotedGlobalId` set in `monomorphize?` (`Monomorphize.lean:5493`). -/
def bundleBasePromId (bundle : PolyBundle) : Nat :=
  1 + bundle.globals.foldl (fun m g => max m g.id) 0

def PromGlobalsBounded (basePromId : Nat) (st : MonoState) : Prop :=
  basePromId ≤ st.nextPromotedGlobalId ∧
  ∀ p ∈ st.promotedGlobals, ∃ pid, basePromId ≤ pid ∧ pid < st.nextPromotedGlobalId ∧ p.1 = ⟨mkName pid⟩

theorem promGlobalsBounded_mono {basePromId : Nat} {st1 st2 : MonoState}
    (hb : PromGlobalsBounded basePromId st1)
    (hsub : MonoState.RawSub st1 st2) :
    PromGlobalsBounded basePromId st2 := by
  refine ⟨Nat.le_trans hb.1 hsub.nextProm_le, fun p hp => ?_⟩
  rcases hsub.promoted_new p hp with h1 | ⟨pid, hlo, hhi, hnm⟩
  · rcases hb.2 p h1 with ⟨pid, hlo, hhi, hnm⟩
    exact ⟨pid, hlo, Nat.lt_of_lt_of_le hhi hsub.nextProm_le, hnm⟩
  · exact ⟨pid, Nat.le_trans hb.1 hlo, hhi, hnm⟩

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
  | .Dyn _ tArgs _ assocs _ _ _ _ _ =>
    (∀ r ∈ tArgs, P r) ∧ (∀ p ∈ assocs, ∀ r, p.2.2.2 = some r → P r)
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

mutual
  /-- Lift a `ResolvedTraitRef` predicate structurally across every `ResolvedTraitRef`
      embedded inside a `TraitParentWitness`. -/
  def TraitParentWitnessAll (P : ResolvedTraitRef → Prop) : TraitParentWitness → Prop
    | .empty => True
    | .mk bp ia => TraitParentBuiltinListAll P bp ∧ TraitParentListAll P ia

  def TraitParentBuiltinListAll (P : ResolvedTraitRef → Prop) :
      List (ResolvedTraitRef × TraitParentWitness) → Prop
    | [] => True
    | (tr, w) :: rest => P tr ∧ TraitParentWitnessAll P w ∧ TraitParentBuiltinListAll P rest

  def TraitParentListAll (P : ResolvedTraitRef → Prop) :
      List TraitParentWitness → Prop
    | [] => True
    | w :: rest => TraitParentWitnessAll P w ∧ TraitParentListAll P rest
end

theorem traitParentBuiltinListAll_iff {P : ResolvedTraitRef → Prop} :
    ∀ {bp : List (ResolvedTraitRef × TraitParentWitness)},
      TraitParentBuiltinListAll P bp ↔ ∀ p ∈ bp, P p.1 ∧ TraitParentWitnessAll P p.2
  | [] => by simp [TraitParentBuiltinListAll]
  | (tr, w) :: rest => by
    simp only [TraitParentBuiltinListAll, List.mem_cons, forall_eq_or_imp,
      traitParentBuiltinListAll_iff (bp := rest)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem traitParentListAll_iff {P : ResolvedTraitRef → Prop} :
    ∀ {ws : List TraitParentWitness},
      TraitParentListAll P ws ↔ ∀ w ∈ ws, TraitParentWitnessAll P w
  | [] => by simp [TraitParentListAll]
  | w :: rest => by
    simp only [TraitParentListAll, List.mem_cons, forall_eq_or_imp,
      traitParentListAll_iff (ws := rest)]

mutual
  /-- Canonical structural shape linking a `ResolvedTraitRef` to its `TraitParentWitness`. -/
  def TraitWitnessShape (tr : ResolvedTraitRef) : TraitParentWitness → Prop
    | .empty => True
    | .mk bp ia =>
      (bp ≠ [] ∧ ia = [] ∧ (∃ tid assocs cc, tr = .Builtin tid assocs cc) ∧
        TraitWitnessBuiltinListShape bp) ∨
      (bp = [] ∧ TraitParentWitness.listIsEmpty ia = false ∧
        ∃ implId ts cs trArgs, tr = .Impl implId ts cs trArgs ∧
          TraitWitnessZipShape trArgs ia)

  def TraitWitnessBuiltinListShape : List (ResolvedTraitRef × TraitParentWitness) → Prop
    | [] => True
    | (tr, w) :: rest => TraitWitnessShape tr w ∧ TraitWitnessBuiltinListShape rest

  def TraitWitnessZipShape : List ResolvedTraitRef → List TraitParentWitness → Prop
    | [], [] => True
    | tr :: trs, w :: ws => TraitWitnessShape tr w ∧ TraitWitnessZipShape trs ws
    | _, _ => False
end

theorem traitWitnessBuiltinListShape_iff :
    ∀ {bp : List (ResolvedTraitRef × TraitParentWitness)},
      TraitWitnessBuiltinListShape bp ↔ ∀ p ∈ bp, TraitWitnessShape p.1 p.2
  | [] => by simp [TraitWitnessBuiltinListShape]
  | (tr, w) :: rest => by
    simp only [TraitWitnessBuiltinListShape, List.mem_cons, forall_eq_or_imp,
      traitWitnessBuiltinListShape_iff (bp := rest)]

theorem traitWitnessZipShape_iff :
    ∀ {trs : List ResolvedTraitRef} {ws : List TraitParentWitness},
      TraitWitnessZipShape trs ws ↔
        ws.length = trs.length ∧ ∀ p ∈ trs.zip ws, TraitWitnessShape p.1 p.2
  | [], [] => by simp [TraitWitnessZipShape]
  | [], _ :: _ => by simp [TraitWitnessZipShape]
  | _ :: _, [] => by simp [TraitWitnessZipShape]
  | tr :: trs, w :: ws => by
    simp only [TraitWitnessZipShape, List.length_cons, Nat.add_right_cancel_iff,
      List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
      traitWitnessZipShape_iff (trs := trs) (ws := ws)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Canonicality invariant on `(env.traitArgs, env.traitArgParents)`: either `ws = []` or
    `ws` is non-empty-normalized (`listIsEmpty ws = false`), has length `trs.length`, and
    matches `trs` entrywise under `TraitWitnessShape`. -/
def EnvTraitParentsCanonical (trs : List ResolvedTraitRef) (ws : List TraitParentWitness) : Prop :=
  ws = [] ∨
    (TraitParentWitness.listIsEmpty ws = false ∧ ws.length = trs.length ∧
      ∀ p ∈ trs.zip ws, TraitWitnessShape p.1 p.2)

theorem EnvTraitParentsCanonical.nil (trs : List ResolvedTraitRef) :
    EnvTraitParentsCanonical trs [] :=
  Or.inl rfl

theorem envTraitParentsCanonical_iff_zip {trs : List ResolvedTraitRef} {ws : List TraitParentWitness} :
    EnvTraitParentsCanonical trs ws ↔
      ws = [] ∨ (TraitParentWitness.listIsEmpty ws = false ∧ TraitWitnessZipShape trs ws) := by
  simp only [EnvTraitParentsCanonical, traitWitnessZipShape_iff]

/-- Every `ResolvedTy` reachable from `env` is finalized (`isCycleStub = false`). -/
def EnvNoCycleStubs (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, r.isCycleStub = false) ∧
  (∀ tr ∈ env.traitArgs, TraitRefAllTy (fun r => r.isCycleStub = false) tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) ∧
  (∀ w ∈ env.traitArgParents,
    TraitParentWitnessAll (TraitRefAllTy (fun r => r.isCycleStub = false)) w)

theorem EnvNoCycleStubs.of_empty_parents {env : MonoEnv}
    (hEmpty : env.traitArgParents = [])
    (h1 : ∀ r ∈ env.tyArgs, r.isCycleStub = false)
    (h2 : ∀ tr ∈ env.traitArgs, TraitRefAllTy (fun r => r.isCycleStub = false) tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → TraitRefAllTy (fun r => r.isCycleStub = false) tr) :
    EnvNoCycleStubs env :=
  ⟨h1, h2, h3, fun _ hw => by rw [hEmpty] at hw; cases hw⟩

mutual
  /-- Every nested `dynAssocArgKeys` / `dynAssocValKeys` list and `rawUnpin?` / `rawUnsafeUnpin?`
      marker inside a `DynAssocVal` is canonical under `normDynAssocArgKeys` /
      `normDynAssocValKeys` / `normRawMarker?`. -/
  def DynAssocValDynKeysNorm : DynAssocVal → Prop
    | .val _ p _ _ _ da _ ak vk _ ru ruu =>
      normDynAssocArgKeys ak = ak ∧
      normDynAssocValKeys vk = vk ∧
      ru ≠ some p.unpin ∧
      ruu ≠ some p.unpin ∧
      DynAssocListDynKeysNorm da

  def DynAssocOptDynKeysNorm : Option DynAssocVal → Prop
    | none => True
    | some v => DynAssocValDynKeysNorm v

  def DynAssocListDynKeysNorm : List (Nat × Nat × List Nat × Option DynAssocVal) → Prop
    | [] => True
    | p :: rest => DynAssocOptDynKeysNorm p.2.2.2 ∧ DynAssocListDynKeysNorm rest
end

/-- Canonical `dynAssocArgKeys` / `dynAssocValKeys` and `rawUnpin?` / `rawUnsafeUnpin?`
    invariant on a `ResolvedTy`. -/
def ResolvedTyDynKeysNorm (r : ResolvedTy) : Prop :=
  normDynAssocArgKeys r.dynAssocArgKeys = r.dynAssocArgKeys ∧
  normDynAssocValKeys r.dynAssocValKeys = r.dynAssocValKeys ∧
  r.rawUnpin? ≠ some r.pointee.unpin ∧
  r.rawUnsafeUnpin? ≠ some r.pointee.unpin ∧
  DynAssocListDynKeysNorm r.dynAssocs

/-- Lift `ResolvedTyDynKeysNorm` (and canonical `assocArgKeys` / `assocValKeys` on `.Dyn`)
    structurally across a `ResolvedTraitRef`. -/
def TraitRefDynKeysNorm : ResolvedTraitRef → Prop
  | .Impl _ tArgs _ trArgs =>
    (∀ r ∈ tArgs, ResolvedTyDynKeysNorm r) ∧ (∀ tr ∈ trArgs, TraitRefDynKeysNorm tr)
  | .Builtin _ assocs _ =>
    ∀ p ∈ assocs, ResolvedTyDynKeysNorm p.2
  | .Dyn _ tArgs _ assocs _ _ ak vk _ =>
    (∀ r ∈ tArgs, ResolvedTyDynKeysNorm r) ∧
    (∀ p ∈ assocs, ∀ r, p.2.2.2 = some r → ResolvedTyDynKeysNorm r) ∧
    normDynAssocArgKeys ak = ak ∧
    normDynAssocValKeys vk = vk
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => True

/-- Every `ResolvedTy` and `ResolvedTraitRef` reachable from `env` has canonical
    `dynAssocArgKeys` and `dynAssocValKeys`, and `env.traitArgParents` has canonical
    shape relative to `env.traitArgs`. -/
def EnvDynKeysNorm (env : MonoEnv) : Prop :=
  (∀ r ∈ env.tyArgs, ResolvedTyDynKeysNorm r) ∧
  (∀ tr ∈ env.traitArgs, TraitRefDynKeysNorm tr) ∧
  (∀ tr, env.selfTraitRef? = some tr → TraitRefDynKeysNorm tr) ∧
  (∀ w ∈ env.traitArgParents, TraitParentWitnessAll TraitRefDynKeysNorm w) ∧
  EnvTraitParentsCanonical env.traitArgs env.traitArgParents

theorem EnvDynKeysNorm.of_empty_parents {env : MonoEnv}
    (hEmpty : env.traitArgParents = [])
    (h1 : ∀ r ∈ env.tyArgs, ResolvedTyDynKeysNorm r)
    (h2 : ∀ tr ∈ env.traitArgs, TraitRefDynKeysNorm tr)
    (h3 : ∀ tr, env.selfTraitRef? = some tr → TraitRefDynKeysNorm tr) :
    EnvDynKeysNorm env :=
  ⟨h1, h2, h3, fun _ hw => (by rw [hEmpty] at hw; cases hw), Or.inl hEmpty⟩

/-- Coherence, key-uniqueness, and promoted-global backing invariant across `MonoState` caches,
    matching exact lookup predicates in `Monomorphize.lean` and field shapes of `MonoState.WfPending`. -/
structure MonoState.CachesCoherent (T : Type) [Target T] (bundle : PolyBundle) (st : MonoState) : Prop where
  assignedByFun_sub        : ∀ fid p, p ∈ st.assignedByFun.getD fid [] → p ∈ st.assigned ∧ p.1.funId = fid
  assignedByFun_compl      : ∀ p ∈ st.assigned, p ∈ st.assignedByFun.getD p.1.funId []
  assigned_beq_pw          : st.assigned.Pairwise (fun a b => (a.1 == b.1) = false)
  vtAssigned_beq_pw        : st.vtableAssigned.Pairwise (fun a b => (a.1 == b.1) = false)
  synthVt_beq_pw           : st.synthVTables.Pairwise (fun a b => (a.1 == b.1) = false)
  builtinVt_beq_pw         : st.builtinSizedVTables.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && optTrBeqExact a.1.2.2 b.1.2.2) = false)
  dropShims_beq_pw         : st.dropShims.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.1 == b.1.2.1 && a.1.2.2.beqExact b.1.2.2) = false)
  vtableMethodShims_nodup  : (st.vtableMethodShims.map Prod.fst).Nodup
  superGetters_nodup       : (st.superGetters.map Prod.fst).Nodup
  dynTramp_nodup           : (st.dynTrampolines.map Prod.fst).Nodup
  builtinCopyClones_beq_pw : st.builtinCopyClones.Pairwise
    (fun a b => (a.1.1 == b.1.1 && a.1.2.beqExact b.1.2) = false)
  staticGetters_nodup      : (st.staticGlobalGetters.map Prod.fst).Nodup
  staticInitAddrs_nodup    : (st.staticInitAddrs.map Prod.fst).Nodup
  constInitCaches_beq_pw   : st.constInitCaches.Pairwise (fun a b => (a.1 == b.1) = false)
  staticInitData_nodup     : (st.staticInitData.map Prod.fst).Nodup
  promoted_ids             : ∀ p ∈ st.promotedGlobals, ∃ n < st.nextPromotedGlobalId, p.1 = ⟨mkName n⟩
  promoted_nodup           : (st.promotedGlobals.map Prod.fst).Nodup
  staticInitLock_prom      : ∀ lockName, st.staticInitLockGlobal? = some lockName →
    (lockName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals
  staticInitData_prom      : ∀ gid bufName flagName, (gid, bufName, flagName) ∈ st.staticInitData →
    (∃ bufG, (bufName, bufG) ∈ st.promotedGlobals) ∧
    (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals ∧
    ∀ g gTy sz al, bundle.globals.find? (·.id == gid) = some g →
      resolvePolyTy? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty = .ok gTy →
      gTy.layout? T = some (.Sized sz al) →
      (bufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := if g.align.bytes > al.bytes then g.align else al }) ∈ st.promotedGlobals
  constInitCaches_prom     : ∀ fid env' retBufName flagName, ((fid, env'), retBufName, flagName) ∈ st.constInitCaches →
    EnvNoCycleStubs env' ∧
    EnvDynKeysNorm env' ∧
    (∃ bufG, (retBufName, bufG) ∈ st.promotedGlobals) ∧
    (flagName, { bytes := [some 0], relocations := [], align := Align.ONE }) ∈ st.promotedGlobals ∧
    ∀ env, (env' == env) = true → EnvNoCycleStubs env → EnvDynKeysNorm env →
      ∀ pf id' retPoly retTy sz al, findFun? bundle fid = .ok pf →
        pf.locals.reverse.find? (fun p => mkName p.1 == mkName pf.ret) = some (id', retPoly) →
        resolvePolyTy? T bundle env retPoly = .ok retTy →
        retTy.layout? T = some (.Sized sz al) →
        (retBufName, { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }) ∈ st.promotedGlobals
  promoted_cache_disj      :
    (st.staticInitLockGlobal?.toList ++
     st.staticInitData.flatMap (fun p => [p.2.1, p.2.2]) ++
     st.constInitCaches.flatMap (fun p => [p.2.1, p.2.2])).Nodup

end MonoTablesSection

/-! ## Section 3: Relational Instantiation Judgments -/

section RelationalJudgments

/-- Relational judgment for resolved callees (`resolveCalleeFull?` + interning). -/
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
      (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat)
      (dynAssocArgKeys : List (Option DynTraitArgKey))
      (dynAssocValKeys : List NominalTyKey)
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?) →
      (∃ st0 st1,
        (st0.dynTrampolines.map Prod.fst).Nodup ∧
        internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
          mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, none, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)
  | builtinCopyClone (callee : PolyCallee) (isCloneFrom : Bool) (rSelf : ResolvedTy)
      (fnName : FnName) (fn : Function) :
      resolveCalleeFull? T bundle env callee = .ok (.builtinCopyClone isCloneFrom rSelf) →
      tbl.builtinCopyClone isCloneFrom rSelf = some fnName →
      (∃ st0 st1,
        st0.builtinCopyClones.Pairwise (fun a b => (a.1.1 == b.1.1 && a.1.2.beqExact b.1.2) = false) ∧
        internBuiltinCopyClone? isCloneFrom rSelf st0 = (fnName, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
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
      (∃ st0 st1,
        MonoState.CachesCoherent T bundle st0 ∧
        PromGlobalsBounded (bundleBasePromId bundle) st0 ∧
        st1.nextPromotedGlobalId < UInt32.size ∧
        internStaticInitAddr? T bundle gid false st0 = .ok (fnName, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
      prog.functions.get fnName = some fn →
      CalleeInst T bundle prog tbl env callee (some fnName)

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
        (trArgs.mapM (resolveTraitRef? T bundle env) = .ok rTrs ∨
          ∃ rTrParents, resolveTraitRefsWithParents? T bundle env trArgs = .ok (rTrs, rTrParents)) ∧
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
    | error e => simp [hres, Except.map] at hmap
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
  | .Local id, _, h => by
    cases h with
    | «local» _ => exact PlaceInstCore.local id
  | .Global declId tArgs cArgs, _, h => by
    cases h with
    | «global» _ _ _ g gty gName h1 h2 h3 h4 h5 =>
      exact PlaceInstCore.global declId tArgs cArgs g gty gName h1 h2 h3 h4 h5
    | globalWide _ _ _ g gty gName pm metaVal h1 h2 h3 h4 h5 h6 h7 =>
      exact PlaceInstCore.globalWide declId tArgs cArgs g gty gName pm metaVal h1 h2 h3 h4 h5 h6 h7
  | .Deref operand pty, _, h => by
    cases h with
    | deref _ _ mOperand mTy hv hr =>
      exact PlaceInstCore.deref operand pty mOperand mTy hv (hmono pty mTy hr)
  | .Field root f, _, h => by
    cases h with
    | field _ _ mRoot hroot =>
      exact PlaceInstCore.field root f mRoot (PlaceInstCore.of_false_to_true_with hmono hroot)
  | .Index root idx, _, h => by
    cases h with
    | index _ _ mRoot mIdx hroot hv =>
      exact PlaceInstCore.index root idx mRoot mIdx (PlaceInstCore.of_false_to_true_with hmono hroot) hv
  | .Downcast root adtId vIdx, _, h => by
    cases h with
    | downcast _ _ _ mRoot disc hroot hdisc =>
      exact PlaceInstCore.downcast root adtId vIdx mRoot disc (PlaceInstCore.of_false_to_true_with hmono hroot) hdisc

theorem valueListInst_iff_listRel {T : Type} [Target T] {bundle : PolyBundle} {prog : Program}
    {tbl : MonoTables} {env : MonoEnv} {vs : List PolyValueExpr} {mvs : List ValueExpr} :
    ValueListInst T bundle prog tbl env vs mvs ↔
      ListRel (ValueInst T bundle prog tbl env) vs mvs := by
  constructor
  · intro h
    induction vs generalizing mvs with
    | nil =>
      cases h
      exact ListRel.nil
    | cons v rest ih =>
      cases h with
      | cons _ _ _ _ hv hrest =>
        exact ListRel.cons hv (ih hrest)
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
      (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynSuperPath : List Nat)
      (dynAssocArgKeys : List (Option DynTraitArgKey))
      (dynAssocValKeys : List NominalTyKey)
      (dynNonSelfArgKey? : Option DynTraitArgKey)
      (fnName : FnName) (rawRecvTy : PtrType) (fn : Function)
      (recvPlace : PlaceExpr) (rest : List ArgumentExpr) (mRet : PlaceExpr) :
      resolveCalleeFull? T bundle env callee =
        .ok (.dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
          dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?) →
      (∃ st0 st1,
        (st0.dynTrampolines.map Prod.fst).Nodup ∧
        internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
          mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
          dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st0 = .ok (fnName, some rawRecvTy, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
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
    type has no safe pointers (`Monomorphize.lean:5254-5259`). -/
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
  | cons s ss ms mss hst _ ih =>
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
  | nil =>
    exact ⟨[], mss, rfl, StmtListInst.nil, h⟩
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
    `specialOp?` intrinsics and out-of-scope-for-MVP `promotedLocals`/`constInitKind` functions. -/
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
      (∃ st0 st1,
        instantiatePolyFunction? T bundle pf { funId := pf.id, env } st0 = .ok (fn, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
      FunInst T bundle prog tbl pf env fn
  | promoted :
      pf.specialOp? = none →
      (pf.promotedLocals ≠ [] ∨ pf.constInitKind ≠ .None) →
      findFun? bundle pf.id = .ok pf →
      OracleNoCycleStubs bundle →
      EnvNoCycleStubs env →
      EnvDynKeysNorm env →
      (∃ st0 st1 inStaticInit,
        MonoState.CachesCoherent T bundle st0 ∧
        PromGlobalsBounded (bundleBasePromId bundle) st0 ∧
        st1.nextPromotedGlobalId < UInt32.size ∧
        instantiatePolyFunction? T bundle pf { funId := pf.id, env, inStaticInit } st0 = .ok (fn, st1) ∧
        MonoTables.Embedded st1 prog tbl) →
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
  | promoted _ h2 _ _ _ _ _ =>
    rcases h2 with hne | hne
    · exact absurd hprom hne
    · exact absurd hcik hne

end RelationalJudgments

/-! ## Section 4: State Monotonicity (`RawSub`), `MonoState.Wf`, and Preservation -/

section RawSubPreservation

theorem addWarning_rawSub (st : MonoState) (msg : String) :
    MonoState.RawSub st (addWarning st msg) := by
  unfold addWarning
  split
  · exact MonoState.RawSub.refl st
  · exact {
      MonoState.RawSub.refl st with
      nextFn_le := Nat.le_refl _
    }

theorem markGlobalUsed_rawSub (st : MonoState) (gid : Nat) :
    MonoState.RawSub st (markGlobalUsed st gid) := by
  unfold markGlobalUsed
  split
  · exact MonoState.RawSub.refl st
  · exact {
      MonoState.RawSub.refl st with
      globals_ext := ⟨[gid], rfl⟩
    }

theorem internInst_rawSub (st : MonoState) (key : MonoKey) :
    MonoState.RawSub st (internInst st key).2 := by
  unfold internInst
  dsimp only
  split
  · exact MonoState.RawSub.refl st
  · split
    · exact MonoState.RawSub.refl st
    · exact {
        MonoState.RawSub.refl st with
        nextFn_le := Nat.le_succ _
        assigned_ext := ⟨[(key, ⟨mkName st.nextFnId⟩)], rfl⟩
      }

theorem internStaticGlobalGetter?_rawSub (gid : Nat) (ty : Ty) (st : MonoState) :
    MonoState.RawSub st (internStaticGlobalGetter? gid ty st).2 := by
  unfold internStaticGlobalGetter?
  dsimp only
  split
  · exact MonoState.RawSub.refl st
  · refine MonoState.RawSub.trans (markGlobalUsed_rawSub st gid) ?_
    exact {
      MonoState.RawSub.refl _ with
      nextFn_le := Nat.le_succ _
      static_ext := ⟨[((gid, ty), ⟨mkName st.nextFnId⟩)], rfl⟩
    }

theorem internSuperVTableGetter?_rawSub (superVtName : VTableName) (superTraitId : Nat) (st : MonoState) :
    MonoState.RawSub st (internSuperVTableGetter? superVtName superTraitId st).2 := by
  unfold internSuperVTableGetter?
  dsimp only
  split
  · exact MonoState.RawSub.refl st
  · exact {
      MonoState.RawSub.refl st with
      nextFn_le := Nat.le_succ _
      super_ext := ⟨[((superVtName, superTraitId), ⟨mkName st.nextFnId⟩)], rfl⟩
    }

theorem internDropShimForDestruct?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef)
    (st st' : MonoState) (fnName : FnName)
    (h : internDropShimForDestruct? T bundle traitId rSelf destructRef st = .ok (fnName, st')) :
    MonoState.RawSub st st' := by
  unfold internDropShimForDestruct? at h
  dsimp only at h
  split at h
  · cases h; exact MonoState.RawSub.refl st
  · cases destructRef with
    | NoopDestruct =>
      dsimp only at h
      cases h
      exact {
        MonoState.RawSub.refl st with
        nextFn_le := Nat.le_succ _
        dropShims_ext := ⟨[((traitId, rSelf.ty, .NoopDestruct), ⟨mkName st.nextFnId⟩)], rfl⟩
      }
    | UnknownDestruct | UnsupportedDynAssocBound _ =>
      cases h
    | Impl destructImplId dTys dConsts dTrs =>
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      cases hti : findTraitImpl? bundle destructImplId with
      | error e => rw [hti] at h; cases h
      | ok destructImpl =>
        rw [hti] at h; dsimp only at h
        cases hmf : destructImpl.methods.find? (fun p => p.1 == 0) with
        | none => rw [hmf] at h; cases h
        | some p0 =>
          rw [hmf] at h; dsimp only at h
          cases hf1 : p0.2.typeArgs.mapM (resolvePoly? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } · true) with
          | error e => rw [hf1] at h; cases h
          | ok fTys =>
            rw [hf1] at h; dsimp only at h
            cases hf2 : p0.2.constArgs.mapM (resolveConstInt? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }) with
            | error e => rw [hf2] at h; cases h
            | ok fConsts =>
              rw [hf2] at h; dsimp only at h
              cases hf3 : resolveTraitRefsWithParents? T bundle { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs } p0.2.traitRefs with
              | error e => rw [hf3] at h; cases h
              | ok fTrPair =>
                rw [hf3] at h; dsimp only at h
                cases h
                let key : MonoKey := {
                  funId := p0.2.funId,
                  env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrPair.1, traitArgParents := fTrPair.2 }
                }
                refine MonoState.RawSub.trans (internInst_rawSub st key) ?_
                exact {
                  MonoState.RawSub.refl _ with
                  nextFn_le := Nat.le_succ _
                  dropShims_ext := ⟨[((traitId, rSelf.ty, .Impl destructImplId dTys dConsts dTrs),
                    ⟨mkName (internInst st key).2.nextFnId⟩)], rfl⟩
                }
    | Builtin _ _ _ | Dyn _ _ _ _ _ _ _ _ _ =>
      cases h

private theorem except_match_ok {α β : Type} {e : Except String α} {k : α → Except String β} {b : β}
    (h : (match e with | .error err => Except.error err | .ok v => k v) = .ok b) :
    ∃ v, e = .ok v ∧ k v = .ok b := by
  cases e with
  | error err => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem except_bind_ok {α β : Type} {e : Except String α} {k : α → Except String β} {b : β}
    (h : (e >>= k) = .ok b) : ∃ v, e = .ok v ∧ k v = .ok b := by
  cases e with
  | error err => cases h
  | ok v => exact ⟨v, rfl, h⟩

theorem ensureStaticInitLock_rawSub (st : MonoState) :
    MonoState.RawSub st (ensureStaticInitLock st).2 := by
  unfold ensureStaticInitLock
  dsimp only
  cases hlock : st.staticInitLockGlobal? with
  | some nm => exact MonoState.RawSub.refl st
  | none =>
    exact {
      MonoState.RawSub.refl st with
      nextProm_le := Nat.le_succ _
      staticInitLock_ext := fun lockName h => by rw [hlock] at h; cases h
      promoted_ext := ⟨[_], rfl⟩
      promoted_new := fun p hp => by
        dsimp only at hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Or.inr ⟨st.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
        · exact Or.inl hp
    }

local macro "close_static_init_buf" s0:term : tactic => `(tactic| (
  intro hBuf
  conv at hBuf => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at hBuf
  repeat' (split at hBuf <;> try (cases hBuf; done))
  · cases hBuf
    exact MonoState.RawSub.refl $s0
  all_goals
    cases hBuf
    exact {
      MonoState.RawSub.refl $s0 with
      nextProm_le := by dsimp only; omega
      staticInitData_ext := ⟨[(_, _, _)], rfl⟩
      promoted_ext := ⟨[_, _], rfl⟩
      promoted_new := fun p hp => by
        dsimp only at hp ⊢
        simp only [List.mem_cons] at hp
        rcases hp with h0 | h0 | hp
        · exact Or.inr ⟨($s0).nextPromotedGlobalId, Nat.le_refl _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inr ⟨($s0).nextPromotedGlobalId + 1, Nat.le_succ _, by omega, congrArg Prod.fst h0⟩
        · exact Or.inl hp
    }))

local macro "close_static_init_entry" s0:term : tactic => `(tactic| (
  intro hEntry
  conv at hEntry => lhs; whnf
  simp only [bind, Except.bind, pure, Except.pure] at hEntry
  split at hEntry <;> try (cases hEntry; done)
  rename_i resBuf hBuf
  cases hEntry
  refine MonoState.RawSub.trans ?_ (internInst_rawSub resBuf.2.2.2.2.2.2 _)
  revert hBuf; close_static_init_buf $s0))

theorem internStaticInitAddr?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (gid : Nat) (inStaticInit : Bool) (st st' : MonoState) (fnName : FnName)
    (h : internStaticInitAddr? T bundle gid inStaticInit st = .ok (fnName, st')) :
    MonoState.RawSub st st' := by
  unfold internStaticInitAddr? at h
  split at h
  · simp (config := { zeta := false }) only [pure, Except.pure] at h
    cases h; exact MonoState.RawSub.refl st
  · dsimp only at h
    by_cases hIn : inStaticInit = true
    · simp (config := { zeta := false }) only [hIn, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i resBuf hBuf
      cases h
      refine MonoState.RawSub.trans ?_ {
        MonoState.RawSub.refl resBuf.2.2.2.2.2.2 with
        nextFn_le := Nat.le_succ _
        staticInitAddrs_ext := ⟨[_], rfl⟩
      }
      revert hBuf; close_static_init_buf st
    · simp (config := { zeta := false }) only [hIn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
        pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i resEntries hforEntries
      split at h <;> try (cases h; done)
      cases h
      refine MonoState.RawSub.trans (ensureStaticInitLock_rawSub st) ?_
      refine MonoState.RawSub.trans ?_ {
        MonoState.RawSub.refl resEntries.1 with
        nextFn_le := Nat.le_succ _
        staticInitAddrs_ext := ⟨[_], rfl⟩
      }
      refine list_forIn_except_inv _ _ resEntries _ (fun p => MonoState.RawSub (ensureStaticInitLock st).2 p.1)
        (MonoState.RawSub.refl _) ?_ hforEntries
      intro sgid _hx p hp step hstep
      try dsimp only at hstep
      split at hstep <;> try (cases hstep; done)
      rename_i resEntry hEntry
      cases hstep
      refine MonoState.RawSub.trans hp ?_
      revert hEntry; close_static_init_entry p.1

local macro "vtable_shim_leaf" st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  split at h
  · cases h
    have h_inst := internInst_rawSub $st $concreteKey
    have h_eq := $heq_inst
    rw [h_eq] at h_inst
    exact h_inst
  · split at h <;> try (cases h; done)
    cases h
    have h_inst := internInst_rawSub $st $concreteKey
    have h_eq := $heq_inst
    rw [h_eq] at h_inst
    exact MonoState.RawSub.trans h_inst {
      MonoState.RawSub.refl _ with
      nextFn_le := Nat.le_succ _
      vtableMethodShims_ext := ⟨[(_, _)], rfl⟩
    }))

local macro "vtable_self_tail2" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    revert h; vtable_shim_leaf $st, $concreteKey, $heq_inst))

local macro "vtable_self_tail1" bundle:ident "," selfId:ident "," st:ident "," concreteKey:ident "," heq_inst:term : tactic => `(tactic| (
  intro h
  cases hgp : getPolyTy? $bundle $selfId with
  | error _ =>
    simp (config := { zeta := false }) only [hgp] at h
    cases h
  | ok ptd =>
    simp (config := { zeta := false }) only [hgp] at h
    clear hgp
    cases ptd <;> try (cases h; done)
    rename_i d v
    cases d <;> try (cases h; done)
    cases v <;> try (cases h; done)
    try dsimp (config := { zeta := false }) at h
    split at h <;> try (cases h; done)
    revert h; vtable_shim_leaf $st, $concreteKey, $heq_inst))

theorem internVTableMethodShim?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) (st st' : MonoState) (fnName : FnName)
    (h : internVTableMethodShim? T bundle td methodId vtEnv methodFun st = .ok (fnName, st')) :
    MonoState.RawSub st st' := by
  unfold internVTableMethodShim? at h
  split at h <;> try (cases h; done)
  have h1 := except_bind_ok h; clear h; obtain ⟨res, _, h⟩ := h1
  dsimp only at h
  split at h <;> try (cases h; done)
  rename_i concreteKey _
  cases heq_inst : internInst st concreteKey with
  | mk concreteFn st1 =>
    rw [heq_inst] at h
    dsimp only at h
    have h2 := except_bind_ok h; clear h; obtain ⟨pf, _, h⟩ := h2
    have h3 := except_bind_ok h; clear h; obtain ⟨concreteArgTys, _, h⟩ := h3
    have h4 := except_bind_ok h; clear h; obtain ⟨retLidTy, _, h⟩ := h4
    have h5 := except_bind_ok h; clear h; obtain ⟨concreteRetTy, _, h⟩ := h5
    split at h <;>
      (try (simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
        throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h; cases h; done))
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    have h6 := except_bind_ok h; clear h; obtain ⟨msigRecvDef, hgp_recv, h⟩ := h6
    clear hgp_recv
    simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    · rename_i rk selfId
      revert h; vtable_self_tail2 bundle, selfId, st, concreteKey, heq_inst
    · rename_i selfId _
      revert h; vtable_self_tail2 bundle, selfId, st, concreteKey, heq_inst
    · rename_i selfId
      revert h; vtable_self_tail1 bundle, selfId, st, concreteKey, heq_inst
    · split at h <;> try (cases h; done)
      revert h; vtable_shim_leaf st, concreteKey, heq_inst

local macro "dyn_tramp_tail" st:ident : tactic => `(tactic| (
  intro h
  split at h <;> try (cases h; done)
  split at h
  all_goals
    try dsimp only at h
    try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
      MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    have h2 := except_bind_ok h; clear h; obtain ⟨argTys, _, h⟩ := h2
    have h3 := except_bind_ok h; clear h; obtain ⟨retTy, _, h⟩ := h3
    split at h <;> try (cases h; done)
    split at h
    · try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h; exact MonoState.RawSub.refl $st
      · have h5 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h5
        have h6 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h6
        split at h
        · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hst; rw [hst]
          exact { MonoState.RawSub.refl $st with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hst; rw [hst]
             exact { MonoState.RawSub.refl $st with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ })
    · split at h <;> try (cases h; done)
      try dsimp only at h
      try simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h; exact MonoState.RawSub.refl $st
      · have h5 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h5
        have h6 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h6
        split at h
        · have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
          dsimp only at hst; rw [hst]
          exact { MonoState.RawSub.refl $st with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ }
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          all_goals
            (split at h <;> try (cases h; done)
             have hst := (congrArg (fun p => p.2.2) (Except.ok.inj h)).symm
             dsimp only at hst; rw [hst]
             exact { MonoState.RawSub.refl $st with nextFn_le := Nat.le_succ _, dyn_ext := ⟨[_], rfl⟩ })))

private theorem internDynDispatchTrampoline?_destruct_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : (td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    MonoState.RawSub st st' := by
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  have h1 := except_bind_ok h; clear h; obtain ⟨td', htd', h⟩ := h1
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)), jp x = .ok (fnName, rawRecvTy?, st') → MonoState.RawSub st st' := by
    intro x hx
    dsimp only [jp] at hx
    revert hx; dyn_tramp_tail st
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, ↓reduceIte] at h
  cases h0 : dynTys[0]? with
  | none => simp (config := { zeta := false }) only [h0] at h; cases h
  | some dyn0 =>
    simp (config := { zeta := false }) only [h0] at h
    cases h1 : dyn0.pointee.layout <;>
      simp (config := { zeta := false }) only [h1] at h <;> try (cases h; done)
    rename_i tn
    cases h2 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
    | none => simp (config := { zeta := false }) only [h2] at h; cases h
    | some vtd =>
      simp (config := { zeta := false }) only [h2] at h
      cases h3 : vtd.dropSlot? with
      | none => simp (config := { zeta := false }) only [h3] at h; cases h
      | some dSlot =>
        simp (config := { zeta := false }) only [h3] at h
        cases h4 : vtd.vtableMethodSlots with
        | some slots =>
          simp (config := { zeta := false }) only [h4] at h
          by_cases h5 : (!slots.contains dSlot) = true
          · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
          · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
            exact hjp _ h
        | none =>
          simp (config := { zeta := false }) only [h4] at h
          by_cases h5 : (!(List.range vtd.methods.length).contains dSlot) = true
          · simp (config := { zeta := false }) only [h5, ↓reduceIte] at h; cases h
          · simp (config := { zeta := false }) only [h5, Bool.false_eq_true, ↓reduceIte] at h
            exact hjp _ h

private theorem internDynDispatchTrampoline?_method_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynSuperPath : List Nat)
    (dynAssocArgKeys : List (Option DynTraitArgKey))
    (dynAssocValKeys : List NominalTyKey)
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (td : PolyTraitDecl)
    (htd : findTraitDecl? bundle tid = .ok td)
    (hcond : ¬(td.langItem == some "Destruct" && methodId == 0) = true)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    MonoState.RawSub st st' := by
  unfold internDynDispatchTrampoline? at h
  rw [htd] at h
  have h1 := except_bind_ok h; clear h; obtain ⟨td', htd', h⟩ := h1
  cases htd'
  dsimp (config := { zeta := false }) only at h
  extract_lets _ _ _ _ _ _ jp at h
  have hjp : ∀ (x : Nat × Nat × List (Nat × Nat)), jp x = .ok (fnName, rawRecvTy?, st') → MonoState.RawSub st st' := by
    intro x hx
    dsimp only [jp] at hx
    revert hx; dyn_tramp_tail st
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, hcond, Bool.false_eq_true, ↓reduceIte] at h
  cases h0 : td.vtableMethodMap.find? (fun p => p.1 == methodId) with
  | none => simp (config := { zeta := false }) only [h0] at h; cases h
  | some p =>
    simp (config := { zeta := false }) only [h0] at h
    cases h1 : dynTys[0]? with
    | none =>
      simp (config := { zeta := false }) only [h1] at h
      exact hjp _ h
    | some dyn0 =>
      simp (config := { zeta := false }) only [h1] at h
      cases h2 : dyn0.pointee.layout <;>
        simp (config := { zeta := false }) only [h2] at h <;>
        try exact hjp _ h
      rename_i tn
      by_cases h3 : (tn == ({ raw := mkName tid } : TraitName) && dynSuperPath.isEmpty) = true
      · simp (config := { zeta := false }) only [h3, ↓reduceIte] at h
        exact hjp _ h
      · simp (config := { zeta := false }) only [h3, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn) with
        | none => simp (config := { zeta := false }) only [h4] at h; cases h
        | some vtd =>
          simp (config := { zeta := false }) only [h4] at h
          cases h5 : (if (!dynSuperPath.isEmpty) = true then
              resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
            else
              findSuperTraitSlotPath? bundle vtd.id tid) with
          | none => simp (config := { zeta := false }) only [h5] at h; cases h
          | some spath =>
            simp (config := { zeta := false }) only [h5] at h
            exact hjp _ h

theorem internDynDispatchTrampoline?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
    (dynSuperPath : List Nat := [])
    (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
    (dynAssocValKeys : List NominalTyKey := [])
    (dynNonSelfArgKey? : Option DynTraitArgKey := none)
    (st st' : MonoState) (fnName : FnName) (rawRecvTy? : Option PtrType)
    (h : internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st = .ok (fnName, rawRecvTy?, st')) :
    MonoState.RawSub st st' := by
  have htd_ex : ∃ td, findTraitDecl? bundle tid = .ok td := by
    unfold internDynDispatchTrampoline? at h
    exact let ⟨td, htd, _⟩ := except_bind_ok h; ⟨td, htd⟩
  obtain ⟨td, htd⟩ := htd_ex
  by_cases hcond : (td.langItem == some "Destruct" && methodId == 0) = true
  · exact internDynDispatchTrampoline?_destruct_rawSub T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st' fnName rawRecvTy? td htd hcond h
  · exact internDynDispatchTrampoline?_method_rawSub T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st st' fnName rawRecvTy? td htd hcond h

theorem internBuiltinSizedVTable?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (st st' : MonoState) (vtName : VTableName)
    (h : internBuiltinSizedVTable? T bundle traitId rSelf selfDestructRef? st = .ok (vtName, st')) :
    MonoState.RawSub st st' := by
  unfold internBuiltinSizedVTable? at h
  dsimp only at h
  split at h
  · cases h; exact MonoState.RawSub.refl st
  · simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    cases hlay : rSelf.pointee.layout with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at h; cases h
    | Sized sz al =>
      rw [hlay] at h; dsimp only at h
      cases hcells : rSelf.pointee.unsafe_cells with
      | Slice _ | TraitObject | Tuple _ _ => rw [hcells] at h; cases h
      | Sized cells =>
        rw [hcells] at h; dsimp only at h
        cases htd : findTraitDecl? bundle traitId with
        | error e => rw [htd] at h; cases h
        | ok td =>
          rw [htd] at h; dsimp only at h
          split at h
          · cases h
          · rename_i res hfor
            cases h
            have hcur0 : MonoState.RawSub st
                { st with
                  builtinSizedVTables := ((traitId, rSelf.pointee, selfDestructRef?), ⟨mkName st.nextVTableId⟩) :: st.builtinSizedVTables
                  nextVTableId := st.nextVTableId + 1 } := {
              MonoState.RawSub.refl st with
              nextVt_le := Nat.le_succ _
              builtin_ext := ⟨[_], rfl⟩
            }
            have hsub := list_forIn_except_inv _ _ res _
              (fun (p : MonoState × SpecMap TraitMethodName FnName) => MonoState.RawSub st p.1) hcur0
              (fun slotIdx _ p hp step hstep => by
                split at hstep
                · cases selfDestructRef? with
                  | none => cases hstep
                  | some dRef =>
                    dsimp only at hstep
                    cases hd : internDropShimForDestruct? T bundle traitId rSelf dRef p.1 with
                    | error e => rw [hd] at hstep; cases hstep
                    | ok res2 =>
                      rw [hd] at hstep; cases hstep
                      exact MonoState.RawSub.trans hp
                        (internDropShimForDestruct?_rawSub T bundle traitId rSelf dRef p.1 res2.2 res2.1 hd)
                · cases hstep)
              hfor
            exact { hsub with }

theorem internBuiltinCopyClone?_rawSub (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState) :
    MonoState.RawSub st (internBuiltinCopyClone? isCloneFrom rSelf st).2 := by
  unfold internBuiltinCopyClone?
  dsimp only
  split
  · exact MonoState.RawSub.refl st
  · exact {
      MonoState.RawSub.refl st with
      nextFn_le := Nat.le_succ _
      builtinCopyClones_ext := ⟨[((isCloneFrom, rSelf), ⟨mkName st.nextFnId⟩)], rfl⟩
    }

theorem resolveCallee?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (st st' : MonoState) (fnName : FnName)
    (h : resolveCallee? T bundle env callee st = .ok (fnName, st')) :
    MonoState.RawSub st st' := by
  unfold resolveCallee? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  split at h
  · have hst : st' = (internInst st _).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [hst]; exact internInst_rawSub st _
  · split at h <;> try (cases h; done)
    rename_i r _
    split at h <;> cases h
    exact internDynDispatchTrampoline?_rawSub T bundle _ _ _ _ _ _ _ _ _ _ _ _ _ st r.2.2 r.1 r.2.1 ‹_›
  · have hst : st' = (internBuiltinCopyClone? _ _ st).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [hst]; exact internBuiltinCopyClone?_rawSub _ _ st
  · have hst : st' = (internStaticGlobalGetter? _ _ st).2 := (congrArg Prod.snd (Except.ok.inj h)).symm
    rw [hst]; exact internStaticGlobalGetter?_rawSub _ _ st
  · exact internStaticInitAddr?_rawSub T bundle _ false st st' fnName h
  · cases h

private def internVTableTail (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel' : Nat)
    (vt : PolyVTableDecl) (sz : Size) (al : Align) (cells : SpecList (Offset × Size))
    (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef) :
    Except String (VTableName × MonoState) := do
  let key : VTableMonoKey := { globalId, env := vtEnv }
  let vtName : VTableName := ⟨mkName st.nextVTableId⟩
  let mut curSt : MonoState := {
    st with
      vtableAssigned := (key, vtName) :: st.vtableAssigned
      nextVTableId := st.nextVTableId + 1
  }
  let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
  for (slotIdx, mFun) in vt.methods do
    let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
    curSt := nxtSt
    methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
  for ss in vt.superSlots do
    let (superVtName, nxtSt) ← match ss.target with
      | .Global gid tArgs cArgs trArgs =>
        let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
        let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
        let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
        let subEnv : MonoEnv := { tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents }
        internVTable? T bundle gid subEnv curSt fuel'
      | .TraitRef trId =>
        match ← resolveTraitRef? T bundle vtEnv trId with
        | .Impl sImplId sImplTys sImplConsts sImplTrs =>
          let sTimpl ← findTraitImpl? bundle sImplId
          let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
          match sTimpl.vtableGlobalId with
          | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
          | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
        | .Builtin sTid _ _ =>
          internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
        | other =>
          throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
    curSt := nxtSt
    let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId curSt
    curSt := nxtSt2
    methodsMap := (methodsMap.insert ⟨mkName ss.slotIdx⟩ getterFn).2
  let vtable : VTable := {
    trait_name := ⟨mkName vt.traitId⟩
    size := sz
    align := al
    cells
    methods := methodsMap
  }
  return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

private theorem internVTableTail_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel' : Nat)
    (vt : PolyVTableDecl) (sz : Size) (al : Align) (cells : SpecList (Offset × Size))
    (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (vtName : VTableName) (st' : MonoState)
    (hiv : ∀ gid env s s' vn, internVTable? T bundle gid env s fuel' = .ok (vn, s') → MonoState.RawSub s s')
    (hisv : ∀ iid env s s' vn, internSynthesizedVTable? T bundle iid env s fuel' = .ok (vn, s') → MonoState.RawSub s s')
    (h : internVTableTail T bundle globalId vtEnv st fuel' vt sz al cells rSelf selfDestructRef? = .ok (vtName, st')) :
    MonoState.RawSub st st' := by
  unfold internVTableTail at h
  dsimp only at h
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
    MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  rename_i res1 hfor1
  split at h <;> try (cases h; done)
  rename_i res2 hfor2
  have hst := (congrArg Prod.snd (Except.ok.inj h)).symm
  dsimp only at hst
  have hcur0 : MonoState.RawSub st
      { st with
        vtableAssigned := ({ globalId := globalId, env := vtEnv }, ⟨mkName st.nextVTableId⟩) :: st.vtableAssigned
        nextVTableId := st.nextVTableId + 1 } := {
    MonoState.RawSub.refl st with
    nextVt_le := Nat.le_succ _
    vt_ext := ⟨[_], rfl⟩
  }
  have hres1 : MonoState.RawSub st res1.1 :=
    list_forIn_except_inv _ _ res1 _ (fun p => MonoState.RawSub st p.1) hcur0
      (fun item _ p hp step hstep => by
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        rename_i r _
        cases hstep
        exact MonoState.RawSub.trans hp (resolveCallee?_rawSub T bundle vtEnv (.Fun item.2) p.1 r.2 r.1 ‹_›))
      hfor1
  have hres2 : MonoState.RawSub st res2.1 :=
    list_forIn_except_inv _ _ res2 _ (fun p => MonoState.RawSub st p.1) hres1
      (fun ss _ p hp step hstep => by
        try dsimp only at hstep
        split at hstep
        · split at hstep <;> try (cases hstep; done)
          split at hstep <;> try (cases hstep; done)
          split at hstep <;> try (cases hstep; done)
          split at hstep <;> try (cases hstep; done)
          rename_i r _
          cases hstep
          exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
            (hiv _ _ p.1 r.2 r.1 ‹_›))
            (internSuperVTableGetter?_rawSub r.1 ss.superTraitId r.2)
        · split at hstep <;> try (cases hstep; done)
          split at hstep
          · split at hstep <;> try (cases hstep; done)
            split at hstep
            · split at hstep <;> try (cases hstep; done)
              rename_i r _
              cases hstep
              exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
                (hiv _ _ p.1 r.2 r.1 ‹_›))
                (internSuperVTableGetter?_rawSub r.1 ss.superTraitId r.2)
            · split at hstep <;> try (cases hstep; done)
              rename_i r _
              cases hstep
              exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
                (hisv _ _ p.1 r.2 r.1 ‹_›))
                (internSuperVTableGetter?_rawSub r.1 ss.superTraitId r.2)
          · split at hstep <;> try (cases hstep; done)
            rename_i r _
            cases hstep
            exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
              (internBuiltinSizedVTable?_rawSub T bundle _ _ _ p.1 r.2 r.1 ‹_›))
              (internSuperVTableGetter?_rawSub r.1 ss.superTraitId r.2)
          · cases hstep)
      hfor2
  rw [hst]
  exact { hres2 with }

private def internSynthesizedVTableTail (T : Type) [Target T] (bundle : PolyBundle)
    (implId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel' : Nat)
    (timpl : PolyTraitImpl) (td : PolyTraitDecl) (sz : Size) (al : Align)
    (cells : SpecList (Offset × Size)) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef) :
    Except String (VTableName × MonoState) := do
  let key := (implId, vtEnv)
  let vtName : VTableName := ⟨mkName st.nextVTableId⟩
  let mut curSt : MonoState := {
    st with
      synthVTables := (key, vtName) :: st.synthVTables
      nextVTableId := st.nextVTableId + 1
  }
  let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
  let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
  for slotIdx in slots do
    let fnName ←
      match td.vtableMethodMap.find? (fun p => p.2 == slotIdx) with
      | some (methodId, _) =>
        let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId)
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
        let (nm, nxtSt) ← internVTableMethodShim? T bundle td methodId vtEnv methodFun curSt
        curSt := nxtSt
        pure nm
      | none =>
        if td.vtableMethodSlots.isNone then
          let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == slotIdx)
            | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
          let (nm, nxtSt) ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun curSt
          curSt := nxtSt
          pure nm
        else if td.dropSlot? == some slotIdx then
          let some dRef := selfDestructRef?
            | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
          let (nm, nxtSt) ← internDropShimForDestruct? T bundle td.id rSelf dRef curSt
          curSt := nxtSt
          pure nm
        else if let some (_, impIdx, superTraitId) := td.superTraitSlots.find? (fun p => p.1 == slotIdx) then
          let some superTrId := timpl.impliedTraitRefs[impIdx]?
            | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
          let (superVtName, nxtSt) ← match ← resolveTraitRef? T bundle vtEnv superTrId with
            | .Impl sImplId sImplTys sImplConsts sImplTrs =>
              let sTimpl ← findTraitImpl? bundle sImplId
              let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
              match sTimpl.vtableGlobalId with
              | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
              | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
            | .Builtin sTid _ _ =>
              internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
            | other =>
              throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
          curSt := nxtSt
          let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName superTraitId curSt
          curSt := nxtSt2
          pure getterFn
        else
          throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}"
    methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
  let vtable : VTable := {
    trait_name := ⟨mkName td.id⟩
    size := sz
    align := al
    cells
    methods := methodsMap
  }
  return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

private theorem internSynthesizedVTableTail_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (implId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel' : Nat)
    (timpl : PolyTraitImpl) (td : PolyTraitDecl) (sz : Size) (al : Align)
    (cells : SpecList (Offset × Size)) (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef)
    (vtName : VTableName) (st' : MonoState)
    (hiv : ∀ gid env s s' vn, internVTable? T bundle gid env s fuel' = .ok (vn, s') → MonoState.RawSub s s')
    (hisv : ∀ iid env s s' vn, internSynthesizedVTable? T bundle iid env s fuel' = .ok (vn, s') → MonoState.RawSub s s')
    (h : internSynthesizedVTableTail T bundle implId vtEnv st fuel' timpl td sz al cells rSelf selfDestructRef? = .ok (vtName, st')) :
    MonoState.RawSub st st' := by
  unfold internSynthesizedVTableTail at h
  dsimp only at h
  simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
    MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  rename_i res hfor
  have hst := (congrArg Prod.snd (Except.ok.inj h)).symm
  dsimp only at hst
  have hcur0 : MonoState.RawSub st
      { st with
        synthVTables := ((implId, vtEnv), ⟨mkName st.nextVTableId⟩) :: st.synthVTables
        nextVTableId := st.nextVTableId + 1 } := {
    MonoState.RawSub.refl st with
    nextVt_le := Nat.le_succ _
    synth_ext := ⟨[_], rfl⟩
  }
  have hres : MonoState.RawSub st res.1 :=
    list_forIn_except_inv _ _ res _ (fun p => MonoState.RawSub st p.1) hcur0
      (fun slotIdx _ p hp step hstep => by
        try dsimp only at hstep
        split at hstep
        · split at hstep <;> try (cases hstep; done)
          split at hstep <;> try (cases hstep; done)
          cases hstep
          exact MonoState.RawSub.trans hp (internVTableMethodShim?_rawSub T bundle _ _ vtEnv _ p.1 _ _ ‹_›)
        · split at hstep
          · split at hstep <;> try (cases hstep; done)
            split at hstep <;> try (cases hstep; done)
            cases hstep
            exact MonoState.RawSub.trans hp (internVTableMethodShim?_rawSub T bundle _ _ vtEnv _ p.1 _ _ ‹_›)
          · split at hstep
            · cases selfDestructRef? with
              | none => cases hstep
              | some dRef =>
                dsimp only at hstep
                split at hstep <;> try (cases hstep; done)
                cases hstep
                exact MonoState.RawSub.trans hp (internDropShimForDestruct?_rawSub T bundle _ _ _ p.1 _ _ ‹_›)
            · split at hstep
              · split at hstep <;> try (cases hstep; done)
                split at hstep <;> try (cases hstep; done)
                split at hstep
                · split at hstep <;> try (cases hstep; done)
                  split at hstep
                  · split at hstep <;> try (cases hstep; done)
                    rename_i r _
                    cases hstep
                    exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
                      (hiv _ _ p.1 r.2 r.1 ‹_›))
                      (internSuperVTableGetter?_rawSub r.1 _ r.2)
                  · split at hstep <;> try (cases hstep; done)
                    rename_i r _
                    cases hstep
                    exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
                      (hisv _ _ p.1 r.2 r.1 ‹_›))
                      (internSuperVTableGetter?_rawSub r.1 _ r.2)
                · split at hstep <;> try (cases hstep; done)
                  rename_i r _
                  cases hstep
                  exact MonoState.RawSub.trans (MonoState.RawSub.trans hp
                    (internBuiltinSizedVTable?_rawSub T bundle _ _ _ p.1 r.2 r.1 ‹_›))
                    (internSuperVTableGetter?_rawSub r.1 _ r.2)
                · cases hstep
              · cases hstep)
      hfor
  rw [hst]
  exact { hres with }

mutual
  theorem internVTable?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (h : internVTable? T bundle globalId vtEnv st fuel = .ok (vtName, st')) :
      MonoState.RawSub st st' := by
    cases fuel with
    | zero => unfold internVTable? at h; cases h
    | succ fuel' =>
      unfold internVTable? at h
      simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      extract_lets key at h
      dsimp only [key] at h
      split at h
      · cases h; exact MonoState.RawSub.refl st
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h
        · split at h <;> try (cases h; done)
          split at h
          · split at h
            · split at h <;> try (cases h; done)
              exact internVTableTail_rawSub T bundle globalId vtEnv st fuel' _ _ _ _ _ _ vtName st'
                (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
                (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h
            · exact internVTableTail_rawSub T bundle globalId vtEnv st fuel' _ _ _ _ _ _ vtName st'
                (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
                (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h
          · exact internVTableTail_rawSub T bundle globalId vtEnv st fuel' _ _ _ _ _ _ vtName st'
              (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
              (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h
        · exact internVTableTail_rawSub T bundle globalId vtEnv st fuel' _ _ _ _ _ _ vtName st'
            (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
            (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h

  theorem internSynthesizedVTable?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
      (implId : Nat) (vtEnv : MonoEnv) (st st' : MonoState) (vtName : VTableName) (fuel : Nat)
      (h : internSynthesizedVTable? T bundle implId vtEnv st fuel = .ok (vtName, st')) :
      MonoState.RawSub st st' := by
    cases fuel with
    | zero => unfold internSynthesizedVTable? at h; cases h
    | succ fuel' =>
      unfold internSynthesizedVTable? at h
      simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      extract_lets key at h
      dsimp only [key] at h
      split at h
      · cases h; exact MonoState.RawSub.refl st
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h
        · split at h <;> try (cases h; done)
          split at h <;> try (cases h; done)
          exact internSynthesizedVTableTail_rawSub T bundle implId vtEnv st fuel' _ _ _ _ _ _ _ vtName st'
            (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
            (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h
        · exact internSynthesizedVTableTail_rawSub T bundle implId vtEnv st fuel' _ _ _ _ _ _ _ vtName st'
            (fun gid env s s' vn hrec => internVTable?_rawSub T bundle gid env s s' vn fuel' hrec)
            (fun iid env s s' vn hrec => internSynthesizedVTable?_rawSub T bundle iid env s s' vn fuel' hrec) h
end

theorem lowerConst?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (expectedTy : Ty) (st st' : MonoState) (ve : ValueExpr)
    (h : lowerConst? T bundle env c expectedTy st = .ok (ve, st')) :
    MonoState.RawSub st st' := by
  cases c with
  | Bool _ | PtrNoProvenance _ => unfold lowerConst? at h; cases h; exact MonoState.RawSub.refl st
  | TypeId _ | Unsupported _ => unfold lowerConst? at h; cases h
  | Int _ _ =>
    unfold lowerConst? at h; dsimp only at h
    split at h <;> (cases h; exact MonoState.RawSub.refl st)
  | Var _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> (cases h; exact MonoState.RawSub.refl st)
  | SizeOf _ | AlignOf _ | OffsetOf _ _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    cases h; exact MonoState.RawSub.refl st
  | FnPtr _ _ _ _ | TraitFnPtr _ _ _ _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _
    cases h
    exact resolveCallee?_rawSub T bundle env _ st r.2 r.1 ‹_›
  | GlobalRef declId _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact markGlobalUsed_rawSub st declId
    · split at h
      · cases h
      · cases h; exact markGlobalUsed_rawSub st declId
  | VTablePtr globalId _ _ _ _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    rename_i r _
    cases h
    exact internVTable?_rawSub T bundle globalId _ st r.2 r.1 _ ‹_›
  | TraitVTablePtr trId _ =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> try (cases h; done)
      split at h
      · split at h <;> try (cases h; done)
        rename_i r _
        cases h; exact internVTable?_rawSub T bundle _ _ st r.2 r.1 _ ‹_›
      · split at h <;> try (cases h; done)
        rename_i r _
        cases h; exact internSynthesizedVTable?_rawSub T bundle _ _ st r.2 r.1 _ ‹_›
    · cases h
    · cases h
  | TraitConst trId cid =>
    unfold lowerConst? at h
    simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · split at h
        · split at h
          · cases h; exact MonoState.RawSub.refl st
          · cases h; exact MonoState.RawSub.refl st
        · cases h
      · split at h
        · cases h
        · cases h; exact markGlobalUsed_rawSub st _
    · cases h
    · cases h

mutual
  theorem lowerPlaceCore?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr) (tree : PointeeOnlyTree)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (allowPointeeOnly : Bool := false)
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals allowPointeeOnly localTrees = .ok (pe, tree, st')) :
      MonoState.RawSub st st' := by
    cases p with
    | Local id =>
      unfold lowerPlaceCore? at h; dsimp only at h
      split at h <;> (cases h; exact MonoState.RawSub.refl st)
    | Global declId _ _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · cases h; exact markGlobalUsed_rawSub st declId
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        rename_i r _
        cases h
        exact MonoState.RawSub.trans
          (lowerConst?_rawSub T bundle { tyArgs := [], constArgs := [], traitArgs := [] } _ _ st r.2 r.1 ‹_›)
          (markGlobalUsed_rawSub r.2 declId)
    | Deref operand ty =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      cases h; exact lowerValue?_rawSub T bundle env operand st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Field root _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      all_goals (split at h <;> try (cases h; done))
      all_goals (cases h; exact lowerPlaceCore?_rawSub T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
    | Index root index =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r1 _
      split at h <;> try (cases h; done)
      rename_i r2 _
      split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals
        (cases h
         exact MonoState.RawSub.trans
           (lowerPlaceCore?_rawSub T bundle env root st r1.2.2 r1.1 r1.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
           (lowerValue?_rawSub T bundle env index r1.2.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›))
    | Downcast root _ _ =>
      unfold lowerPlaceCore? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      all_goals (try (split at h <;> try (cases h; done)))
      all_goals (cases h; exact lowerPlaceCore?_rawSub T bundle env root st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals allowPointeeOnly localTrees ‹_›)
  termination_by structural p

  theorem lowerValueList?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (st st' : MonoState) (ves : List ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerValueList? T bundle env vs st promotedSubs noRetagLocals localTrees = .ok (ves, st')) :
      MonoState.RawSub st st' := by
    cases vs with
    | nil => unfold lowerValueList? at h; cases h; exact MonoState.RawSub.refl st
    | cons v rest =>
      unfold lowerValueList? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r1 _
      split at h <;> try (cases h; done)
      rename_i r2 _
      cases h
      exact MonoState.RawSub.trans
        (lowerValue?_rawSub T bundle env v st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerValueList?_rawSub T bundle env rest r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  termination_by structural vs

  theorem lowerValue?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (st st' : MonoState) (ve : ValueExpr)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := [])
      (h : lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees = .ok (ve, st')) :
      MonoState.RawSub st st' := by
    cases v with
    | Constant c pty =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i mTy _
      split at h
      · split at h
        · cases h; exact MonoState.RawSub.refl st
        · cases h
      · split at h <;> try (cases h; done)
        split at h <;> try (cases h; done)
        split at h
        · cases h; exact MonoState.RawSub.refl st
        · cases h
      · cases h; exact MonoState.RawSub.refl st
      · cases h; exact MonoState.RawSub.refl st
      · exact lowerConst?_rawSub T bundle env c mTy st st' ve h
    | Tuple elems pty =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i r _
      cases h; exact lowerValueList?_rawSub T bundle env elems st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Repeat val count pty =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h
      · cases h
      · split at h <;> try (cases h; done)
        rename_i r _
        cases h; exact lowerValue?_rawSub T bundle env val st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Union field expr unionTy =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i r _
      cases h; exact lowerValue?_rawSub T bundle env expr st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | Variant adtId variantIdx data enumTy =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      cases data with
      | Tuple elems _ =>
        dsimp only at h
        split at h <;> try (cases h; done)
        rename_i r1 _
        have hsub := lowerValueList?_rawSub T bundle env elems st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
        have hst : st' = r1.2 := (congrArg Prod.snd (Except.ok.inj h)).symm
        rw [hst]; exact hsub
      | _ =>
        try dsimp only at h
        split at h <;> try (cases h; done)
        rename_i r1 _
        have hsub := lowerValue?_rawSub T bundle env _ st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
        have hst : st' = r1.2 := (congrArg Prod.snd (Except.ok.inj h)).symm
        rw [hst]; exact hsub
    | GetDiscriminant place placeTy? =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h
      · split at h <;> try (cases h; done)
        split at h <;> (cases h; exact lowerPlaceCore?_rawSub T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›)
      · split at h <;> (cases h; exact lowerPlaceCore?_rawSub T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›)
    | Load place =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _
      cases h; exact lowerPlaceCore?_rawSub T bundle env place st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›
    | AddrOf target ptrTy =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> (cases h; exact lowerPlaceCore?_rawSub T bundle env target st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals true localTrees ‹_›)
    | UnOp op operand =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r _
      split at h <;> try (cases h; done)
      cases h; exact lowerValue?_rawSub T bundle env operand st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
    | BinOp op left right =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      rename_i r1 _
      split at h <;> try (cases h; done)
      rename_i r2 _
      split at h <;> try (cases h; done)
      cases h
      exact MonoState.RawSub.trans
        (lowerValue?_rawSub T bundle env left st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerValue?_rawSub T bundle env right r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
    | SizeOf _ | AlignOf _ =>
      unfold lowerValue? at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h <;> try (cases h; done)
      cases h; exact MonoState.RawSub.refl st
  termination_by structural v
end

theorem lowerPlace?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (p : PolyPlaceExpr) (st st' : MonoState) (pe : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees = .ok (pe, st')) :
    MonoState.RawSub st st' := by
  unfold lowerPlace? at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try (cases h; done)
  rename_i r _
  cases h
  exact lowerPlaceCore?_rawSub T bundle env p st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals false localTrees ‹_›

theorem lowerStmt?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st st' : MonoState) (ms : Statement)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerStmt? T bundle env stmt st promotedSubs noRetagLocals localTrees = .ok (ms, st')) :
    MonoState.RawSub st st' := by
  cases stmt with
  | Assign dest src =>
    unfold lowerStmt? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    split at h <;> try (cases h; done)
    rename_i r2 _
    cases h
    exact MonoState.RawSub.trans
      (lowerPlace?_rawSub T bundle env dest st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerValue?_rawSub T bundle env src r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  | PlaceMention p | Validate p _ | Deinit p =>
    unfold lowerStmt? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _
    cases h; exact lowerPlace?_rawSub T bundle env p st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | SetDiscriminant dest _ _ =>
    unfold lowerStmt? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _
    split at h <;> try (cases h; done)
    cases h; exact lowerPlace?_rawSub T bundle env dest st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | StorageLive _ | StorageDead _ =>
    unfold lowerStmt? at h; cases h; exact MonoState.RawSub.refl st

theorem lowerArg?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st st' : MonoState) (ma : ArgumentExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerArg? T bundle env arg st promotedSubs noRetagLocals localTrees = .ok (ma, st')) :
    MonoState.RawSub st st' := by
  cases arg with
  | ByValue v =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerValue?_rawSub T bundle env v st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›
  | InPlace p =>
    unfold lowerArg? at h; simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _; cases h
    exact lowerPlace?_rawSub T bundle env p st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›

theorem lowerArgsAndRet?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (args : List PolyArgumentExpr) (ret : PolyPlaceExpr)
    (st st' : MonoState) (mArgs : List ArgumentExpr) (mRet : PlaceExpr)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees = .ok (mArgs, mRet, st')) :
    MonoState.RawSub st st' := by
  unfold lowerArgsAndRet? at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try (cases h; done)
  rename_i res hfor
  split at h <;> try (cases h; done)
  rename_i r _
  have h1 : MonoState.RawSub st res.1 :=
    list_forIn_except_inv _ _ res _ (fun p => MonoState.RawSub st p.1) (MonoState.RawSub.refl st)
      (fun a _ p hp step hstep => by
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        rename_i r0 _; cases hstep
        exact MonoState.RawSub.trans hp (lowerArg?_rawSub T bundle env a p.1 r0.2 r0.1 promotedSubs noRetagLocals localTrees ‹_›))
      hfor
  have h2 := MonoState.RawSub.trans h1 (lowerPlace?_rawSub T bundle env ret res.1 r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›)
  cases h; exact h2

theorem lowerResolvedCall?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt unwindOpt : Option BbName) (st st' : MonoState) (mt : Terminator)
    (inStaticInit : Bool := false) (calleeCyclicArgs : List Nat := [])
    (cyclicGids : List Nat := []) (cyclicGraph? : Option StaticDepGraph := none)
    (h : lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet nextOpt unwindOpt st
      inStaticInit calleeCyclicArgs cyclicGids cyclicGraph? = .ok (mt, st')) :
    MonoState.RawSub st st' := by
  cases resolvedCallee with
  | noopDestruct =>
    unfold lowerResolvedCall? at h
    dsimp only at h
    split at h <;> (cases h; exact MonoState.RawSub.refl st)
  | mono key =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internInst_rawSub st _
  | dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
      dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    unfold lowerResolvedCall? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    have hsub := internDynDispatchTrampoline?_rawSub T bundle _ _ _ _ _ _ _ _ _ _ _ _ _ st r1.2.2 r1.1 r1.2.1 ‹_›
    simp only [throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h; exact hsub
    · split at h
      · cases h; exact hsub
      · cases h
  | builtinCopyClone isCloneFrom rSelf =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internBuiltinCopyClone?_rawSub _ _ st
  | staticGlobalGetter gid gTy =>
    unfold lowerResolvedCall? at h
    simp only [pure, Except.pure] at h
    cases h; exact internStaticGlobalGetter?_rawSub _ _ st
  | staticInitAddr gid =>
    unfold lowerResolvedCall? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    cases h; exact internStaticInitAddr?_rawSub T bundle _ inStaticInit st r1.2 r1.1 ‹_›

theorem lowerTerm?_rawSub (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st st' : MonoState) (mt : Terminator)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (inStaticInit : Bool := false)
    (noRetagLocals : Std.HashSet Nat := {})
    (cyclicGids : List Nat := [])
    {cyclicGraph?}
    (localTrees : List (Nat × PointeeOnlyTree) := [])
    (h : lowerTerm? T bundle env term st promotedSubs inStaticInit noRetagLocals cyclicGids cyclicGraph? localTrees = .ok (mt, st')) :
    MonoState.RawSub st st' := by
  cases term with
  | Goto _ | Return | Unreachable | StopUnwind _ | ResumeUnwind =>
    unfold lowerTerm? at h; cases h; exact MonoState.RawSub.refl st
  | Drop _ _ _ _ _ _ _ _ =>
    unfold lowerTerm? at h; cases h
  | Switch val cases _ =>
    unfold lowerTerm? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    try dsimp only at h
    split at h <;> try (cases h; done)
    cases h
    exact lowerValue?_rawSub T bundle env val st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›
  | Intrinsic _ args ret _ =>
    unfold lowerTerm? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    split at h <;> try (cases h; done)
    rename_i r2 _
    cases h
    exact MonoState.RawSub.trans
      (lowerValueList?_rawSub T bundle env args st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerPlace?_rawSub T bundle env ret r1.2 r2.2 r2.1 promotedSubs noRetagLocals localTrees ‹_›)
  | Call callee _ args ret _ _ =>
    unfold lowerTerm? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    split at h
    · split at h <;> (cases h; exact MonoState.RawSub.refl st)
    · try dsimp only at h
      split at h <;> try (cases h; done)
      rename_i r _
      exact MonoState.RawSub.trans
        (lowerArgsAndRet?_rawSub T bundle env args ret st r.2.2 r.1 r.2.1 promotedSubs noRetagLocals localTrees ‹_›)
        (lowerResolvedCall?_rawSub T bundle _ _ _ _ _ _ r.2.2 st' mt inStaticInit _ cyclicGids cyclicGraph? h)
  | CallIndirect fnVal _ args ret _ _ =>
    unfold lowerTerm? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r1 _
    split at h <;> try (cases h; done)
    rename_i r2 _
    have hsub := MonoState.RawSub.trans
      (lowerValue?_rawSub T bundle env fnVal st r1.2 r1.1 promotedSubs noRetagLocals localTrees ‹_›)
      (lowerArgsAndRet?_rawSub T bundle env args ret r1.2 r2.2.2 r2.1 r2.2.1 promotedSubs noRetagLocals localTrees ‹_›)
    cases h; exact hsub
  | StartUnwind payload _ =>
    unfold lowerTerm? at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try (cases h; done)
    rename_i r _
    cases h; exact lowerValue?_rawSub T bundle env payload st r.2 r.1 promotedSubs noRetagLocals localTrees ‹_›

theorem instantiateSpecialOp?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String)
    (st st' : MonoState) (fn : Function)
    (h : instantiateSpecialOp? T bundle pfun key localsMap sop st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiateSpecialOp? at h
  try dsimp (config := { zeta := false }) only at h
  have h0 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h0
  have h1 := except_bind_ok h; clear h; obtain ⟨argTys, _, h⟩ := h1
  cases hret : localsMap.get { raw := mkName pfun.ret } with
  | none =>
    simp only [hret] at h
    cases h
  | some retTy =>
    simp only [hret] at h
    try dsimp only at h
    by_cases hivsk : (sop == "is_val_statically_known") = true
    · simp only [hivsk, ↓reduceIte, pure, Except.pure] at h
      cases h; exact addWarning_rawSub st _
    · simp only [hivsk, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hnd : (sop == "needs_drop" || sop.startsWith "needs_drop:") = true
      · simp only [hnd, ↓reduceIte, bind, Except.bind, pure, Except.pure, throw,
          MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
        cases hta : key.env.tyArgs.head? with
        | none => simp only [hta] at h; cases h
        | some tyArg =>
          simp only [hta] at h
          split at h
          · split at h
            · cases h; exact MonoState.RawSub.refl st
            · split at h
              · split at h <;> (cases h; try exact MonoState.RawSub.refl st)
              · cases h
          · split at h <;> (cases h; try exact MonoState.RawSub.refl st)
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        all_goals
          simp (config := { zeta := false }) only [bind, Except.bind, pure, Except.pure, throw,
            MonadExcept.throw, throwThe, MonadExceptOf.throw] at h
          repeat' (first
            | (cases h; done)
            | (have hst := (congrArg Prod.snd (Except.ok.inj h)).symm
               dsimp only at hst
               rw [hst]
               repeat' (first
                 | exact MonoState.RawSub.refl st
                 | exact addWarning_rawSub st _
                 | (refine MonoState.RawSub.trans ?_ (addWarning_rawSub _ _))
                 | split)
               done)
            | (split at h <;> try (cases h; done)))

theorem ensureConstInitCache?_rawSub (T : Type) [Target T] (pfun : PolyFunction)
    (key : MonoKey) (retTy : Ty) (st st' : MonoState)
    (retBufName flagName lockName : GlobalName)
    (h : ensureConstInitCache? T pfun key retTy st = .ok (retBufName, flagName, lockName, st')) :
    MonoState.RawSub st st' := by
  unfold ensureConstInitCache? at h
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  split at h <;> try (cases h; done)
  split at h <;> try (cases h; done)
  have hfinish : ∀ {sz : Size} {al : Align}
      (h0 : (match (ensureStaticInitLock st).2.constInitCaches.find? (fun p => p.1 == (key.funId, key.env)) with
        | some (_, rbn, fn) =>
          (Except.ok (rbn, fn, (ensureStaticInitLock st).1, (ensureStaticInitLock st).2) : Except String _)
        | none =>
          let retBufId := (ensureStaticInitLock st).2.nextPromotedGlobalId
          let flagId := retBufId + 1
          let rbn : GlobalName := ⟨mkName retBufId⟩
          let fn : GlobalName := ⟨mkName flagId⟩
          let retBufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
          let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
          Except.ok (rbn, fn, (ensureStaticInitLock st).1, { (ensureStaticInitLock st).2 with
            nextPromotedGlobalId := flagId + 1
            constInitCaches := ((key.funId, key.env), rbn, fn) :: (ensureStaticInitLock st).2.constInitCaches
            promotedGlobals := (rbn, retBufGlobal) :: (fn, flagGlobal) :: (ensureStaticInitLock st).2.promotedGlobals
          })) = .ok (retBufName, flagName, lockName, st')),
      MonoState.RawSub st st' := by
    intro sz al h0
    split at h0
    · cases h0; exact ensureStaticInitLock_rawSub st
    · cases h0
      refine MonoState.RawSub.trans (ensureStaticInitLock_rawSub st) ?_
      exact {
        MonoState.RawSub.refl _ with
        nextProm_le := by dsimp only; omega
        constInitCaches_ext := ⟨[_], rfl⟩
        promoted_ext := ⟨[_, _], rfl⟩
        promoted_new := fun p hp => by
          dsimp only at hp ⊢
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact Or.inr ⟨(ensureStaticInitLock st).2.nextPromotedGlobalId, Nat.le_refl _, by omega, rfl⟩
          · exact Or.inr ⟨(ensureStaticInitLock st).2.nextPromotedGlobalId + 1, Nat.le_succ _, by omega, rfl⟩
          · exact Or.inl hp
      }
  split at h
  · split at h
    · split at h
      · cases h
      · exact hfinish h
    · exact hfinish h
  · exact hfinish h

private theorem ite_except_elim {α : Type} {c : Prop} {hdec : Decidable c}
    {t e : Except String α} {x : α}
    (h : @ite (Except String α) c hdec t e = .ok x) :
    t = .ok x ∨ e = .ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact Or.inl h
  · rw [ite_eq_right hc] at h; exact Or.inr h

private theorem ite_except_error_elim {α : Type} {c : Prop} [Decidable c]
    {msg : String} {k : Except String α} {x : α}
    (h : (if c then Except.error msg else k) = .ok x) :
    k = .ok x := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact h

local macro "disc_places_rawSub" T:term "," bundle:term "," env:term "," cur0:term "," hq:term "," hforDp:ident : tactic => `(tactic| (
  refine MonoState.RawSub.trans $hq
    (list_forIn_except_inv _ _ _ _ (fun q => MonoState.RawSub $cur0 q.1) (MonoState.RawSub.refl $cur0)
      (fun dp _ q hq' _ hstep' => by
        have hlp := except_bind_ok hstep'
        obtain ⟨r, hlp', hstep'⟩ := hlp
        cases hstep'
        exact MonoState.RawSub.trans hq'
          (lowerPlace?_rawSub $T $bundle $env dp q.1 r.2 r.1 _ _ _ hlp'))
      $hforDp)))

local macro "poly_fn_drop_need_stage_tail" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbTy := except_bind_ok hs0; clear hs0; obtain ⟨mTy, _, hs0⟩ := hbTy
  cases hlay : mTy.layout? $T with
  | none => rw [hlay] at hs0; cases hs0
  | some lay =>
    cases lay with
    | Slice _ _ | TraitObject _ | Tuple _ _ => rw [hlay] at hs0; cases hs0
    | Sized _ _ =>
      rw [hlay] at hs0
      dsimp only at hs0
      split at hs0
      · have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
        have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
        have hDp : MonoState.RawSub $st resDp.1 := by
          disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
        have hbP := except_bind_ok hs0; clear hs0; obtain ⟨rPlace, hlp, hs0⟩ := hbP
        have hStageSub := MonoState.RawSub.trans hDp
          (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 rPlace.2 rPlace.1 _ _ _ hlp)
        split at hs0
        · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          cases hs0
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
        · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          cases hs0
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
      · have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
        have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
        have hDp : MonoState.RawSub $st resDp.1 := by
          disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
        have hbP := except_bind_ok hs0; clear hs0; obtain ⟨rPlace, hlp, hs0⟩ := hbP
        have hStageSub := MonoState.RawSub.trans hDp
          (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 rPlace.2 rPlace.1 _ _ _ hlp)
        split at hs0
        · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          cases hs0
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
        · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
          cases hs0
          exact MonoState.RawSub.trans hStageSub
            (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)))

local macro "poly_fn_drop_no_stage_tail" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbMk := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbMk
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  have hCore := MonoState.RawSub.trans hDp
    (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc)
  split at hs0
  · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
    cases hs0
    exact MonoState.RawSub.trans hCore
      (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)
  · have hbRc := except_bind_ok hs0; clear hs0; obtain ⟨rt, hrc, hs0⟩ := hbRc
    cases hs0
    exact MonoState.RawSub.trans hCore
      (lowerResolvedCall?_rawSub $T $bundle _ _ _ _ _ _ _ rt.2 rt.1 _ _ _ _ hrc)))

local macro "poly_fn_elide_some_place" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  cases hs0
  exact MonoState.RawSub.trans hDp
    (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc)))

local macro "poly_fn_elide_ret_tail" T:term "," bundle:term "," key:term "," st:term "," hCur:ident "," curSt:term "," hs:ident : tactic => `(tactic| (
  revert $hs
  intro hsRet
  have hbRetD := except_bind_ok hsRet; clear hsRet; obtain ⟨_, _, hsRet⟩ := hbRetD
  have hbRetDp := except_bind_ok hsRet; clear hsRet; obtain ⟨resRetDp, hforRetDp, hsRet⟩ := hbRetDp
  have hRetDp : MonoState.RawSub $st resRetDp.1 := by
    disc_places_rawSub $T, $bundle, ($key).env, $curSt, $hCur, hforRetDp
  have hbRetP := except_bind_ok hsRet; clear hsRet; obtain ⟨rRet, hlpRet, hsRet⟩ := hbRetP
  have hRet := MonoState.RawSub.trans hRetDp
    (lowerPlace?_rawSub $T $bundle ($key).env _ resRetDp.1 rRet.2 rRet.1 _ _ _ hlpRet)
  split at hsRet <;> cases hsRet <;> exact hRet))

local macro "poly_fn_elide_call_some_place" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbCore := except_bind_ok hs0; clear hs0; obtain ⟨rCore, hlc, hs0⟩ := hbCore
  have hCore := MonoState.RawSub.trans hDp
    (lowerPlaceCore?_rawSub $T $bundle ($key).env _ resDp.1 rCore.2.2 rCore.1 rCore.2.1 _ _ _ _ hlc)
  poly_fn_elide_ret_tail $T, $bundle, $key, $st, hCore, rCore.2.2, hs0))

local macro "poly_fn_elide_none" T:term "," bundle:term "," key:term "," st:term "," hIn:ident "," curIn:term "," hstep:ident : tactic => `(tactic| (
  revert $hstep
  intro hs0
  have hbD := except_bind_ok hs0; clear hs0; obtain ⟨_, _, hs0⟩ := hbD
  have hbDp := except_bind_ok hs0; clear hs0; obtain ⟨resDp, hforDp, hs0⟩ := hbDp
  have hDp : MonoState.RawSub $st resDp.1 := by
    disc_places_rawSub $T, $bundle, ($key).env, $curIn, $hIn, hforDp
  have hbLt := except_bind_ok hs0; clear hs0; obtain ⟨rt, hlt, hs0⟩ := hbLt
  cases hs0
  exact MonoState.RawSub.trans hDp
    (lowerTerm?_rawSub $T $bundle ($key).env _ resDp.1 rt.2 rt.1 _ _ _ _ _ hlt)))

local macro "poly_fn_blk_loop" T:term "," bundle:term "," pfun:term "," key:term "," st:term "," _st':term "," hp0:term : tactic => `(tactic| (
  intro h
  split at h <;> try (cases h; done)
  rename_i resOuter hforOuter
  have hres : MonoState.RawSub $st resOuter.2.1 :=
    list_forIn_except_inv _ _ resOuter _ (fun p => MonoState.RawSub $st p.2.1) $hp0
      (fun x _hx p hp step hstep => by
        split at hstep <;> try (cases hstep; done)
        rename_i resIn hforIn
        have hIn : MonoState.RawSub $st resIn.1 :=
          list_forIn_except_inv _ _ resIn _ (fun q => MonoState.RawSub $st q.1) hp
            (fun st_s _hmem q hq sstep hsstep => by
              rcases ite_except_elim hsstep with hs | hs
              · split at hs <;> try (cases hs; done)
                rename_i _discList _hdisc
                split at hs <;> try (cases hs; done)
                rename_i resDp hforDp
                have hDp : MonoState.RawSub $st resDp.1 := by
                  disc_places_rawSub $T, $bundle, ($key).env, q.1, hq, hforDp
                split at hs
                · split at hs <;> try (cases hs; done)
                  split at hs
                  · split at hs <;> try (cases hs; done)
                    rename_i v1 hlp1
                    have hDest := MonoState.RawSub.trans hDp
                      (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 v1.2 v1.1 _ _ _ hlp1)
                    split at hs
                    · split at hs
                      · split at hs <;> try (cases hs; done)
                        rename_i v2 hlp2
                        cases hs
                        exact MonoState.RawSub.trans hDest
                          (lowerPlace?_rawSub $T $bundle ($key).env _ v1.2 v2.2 v2.1 _ _ _ hlp2)
                      · split at hs <;> try (cases hs; done)
                        rename_i v2 hls
                        cases hs
                        exact MonoState.RawSub.trans hDp
                          (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v2.2 v2.1 _ _ _ hls)
                    · split at hs <;> try (cases hs; done)
                      rename_i v2 hls
                      cases hs
                      exact MonoState.RawSub.trans hDp
                        (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v2.2 v2.1 _ _ _ hls)
                  · split at hs <;> try (cases hs; done)
                    rename_i v hls
                    split at hs <;> cases hs <;> exact MonoState.RawSub.trans hDp
                      (lowerPlace?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hls)
                · split at hs <;> try (cases hs; done)
                  rename_i v hls
                  cases hs
                  exact MonoState.RawSub.trans hDp
                    (lowerStmt?_rawSub $T $bundle ($key).env _ resDp.1 v.2 v.1 _ _ _ hls)
              · cases hs; exact hq)
            hforIn
        split at hstep
        · have hbRc := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbRc
          have hbNd := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbNd
          rcases ite_except_elim hstep with hstep | hstep
          · poly_fn_elide_some_place $T, $bundle, $key, $st, hIn, resIn.1, hstep
          · split at hstep
            · have hbRp := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbRp
              split at hstep <;> try (cases hstep; done)
              rcases ite_except_elim hstep with hstep | hstep
              · poly_fn_drop_need_stage_tail $T, $bundle, $key, $st, hIn, resIn.1, hstep
              · poly_fn_drop_no_stage_tail $T, $bundle, $key, $st, hIn, resIn.1, hstep
            · poly_fn_drop_no_stage_tail $T, $bundle, $key, $st, hIn, resIn.1, hstep
        · have hbRc := except_bind_ok hstep; clear hstep; obtain ⟨_, _, hstep⟩ := hbRc
          split at hstep
          · split at hstep
            · poly_fn_elide_call_some_place $T, $bundle, $key, $st, hIn, resIn.1, hstep
            · poly_fn_elide_ret_tail $T, $bundle, $key, $st, hIn, resIn.1, hstep
          · poly_fn_elide_none $T, $bundle, $key, $st, hIn, resIn.1, hstep
        · poly_fn_elide_none $T, $bundle, $key, $st, hIn, resIn.1, hstep)
      hforOuter
  by_cases hCop : (($pfun).constInitKind == .ConstOrPromoted) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCop)] at h
    split at h <;> try (cases h; done)
    split at h <;> try (cases h; done)
    rename_i rc2 hrc2
    cases h
    exact MonoState.RawSub.trans hres (ensureConstInitCache?_rawSub $T $pfun $key _ resOuter.2.1 _ _ _ _ hrc2)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCop)] at h
    cases h; exact hres))

private theorem list_foldl_rawSub {α : Type} (xs : List α)
    (f : MonoState → α → MonoState)
    (hf : ∀ s a, MonoState.RawSub s (f s a))
    (init : MonoState) :
    MonoState.RawSub init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact MonoState.RawSub.refl init
  | cons x xs ih => exact MonoState.RawSub.trans (hf init x) (ih (f init x))

local macro "poly_fn_taint_body_cyc" T:term "," bundle:term "," pfun:term "," key:term "," st:term "," st':term "," cur0:term "," hcur0:ident : tactic => `(tactic| (
  intro h
  have h1 := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := h1
  have h2 := except_bind_ok h; clear h; obtain ⟨resLC, _, h⟩ := h2
  by_cases hConv : (!resLC.2) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hConv)] at h
    cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hConv)] at h
    by_cases hEmpty : (!resLC.1.isEmpty) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hEmpty)] at h
      revert h; poly_fn_blk_loop $T, $bundle, $pfun, $key, $st, $st',
        (MonoState.RawSub.trans $hcur0 (addWarning_rawSub $cur0 _))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hEmpty)] at h
      revert h; poly_fn_blk_loop $T, $bundle, $pfun, $key, $st, $st', $hcur0))

local macro "poly_fn_taint_body_nocyc" T:term "," bundle:term "," pfun:term "," key:term "," st:term "," st':term "," hcur0:ident : tactic => `(tactic| (
  intro h
  revert h; poly_fn_blk_loop $T, $bundle, $pfun, $key, $st, $st', $hcur0))

private theorem ite_error_bind_elim {α : Type} {c1 c2 : Prop}
    {hd1 : Decidable c1} {hd2 : Decidable c2}
    {msg : String} {k : Unit → Except String α} {x : α}
    (h : @ite (Except String α) c1 hd1
      (@ite (Except String α) c2 hd2 (Except.bind (Except.error msg) k) (k ()))
      (k ()) = .ok x) :
    k () = .ok x := by
  by_cases h1 : c1
  · rw [ite_eq_left h1] at h
    by_cases h2 : c2
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h; exact h
  · rw [ite_eq_right h1] at h; exact h

local macro "poly_fn_locals_rawSub" st:ident "," resLocals:ident "," hforLocals:ident : tactic => `(tactic| (
  exact list_forIn_except_inv _ _ $resLocals _ (fun p => MonoState.RawSub $st p.2.2)
    (MonoState.RawSub.refl $st)
    (fun x _hx p hp step hstep => by
      try dsimp only at hstep
      split at hstep <;> try (cases hstep; done)
      split at hstep <;>
      · cases hstep
        dsimp only
        refine MonoState.RawSub.trans hp ?_
        generalize (8 : Nat) = fuel
        generalize x.snd = pid
        generalize p.2.2 = s0
        revert pid s0
        induction fuel with
        | zero =>
          intro pid s0
          conv => rhs; whnf
          exact MonoState.RawSub.refl s0
        | succ fuel' ih =>
          intro pid s0
          conv => rhs; whnf
          split
          · exact MonoState.RawSub.refl s0
          · split
            all_goals try exact MonoState.RawSub.refl s0
            all_goals try exact ih _ s0
            · rename_i pt alloc? _
              refine MonoState.RawSub.trans (ih pt s0) ?_
              cases alloc? with
              | none => exact MonoState.RawSub.refl _
              | some a => exact ih a _
            · rename_i declId tArgs _ _ _
              refine MonoState.RawSub.trans ?_ (list_foldl_rawSub tArgs _ (fun s t => ih t s) _)
              split
              · split
                · exact addWarning_rawSub s0 _
                · exact MonoState.RawSub.refl s0
              · exact MonoState.RawSub.refl s0)
    $hforLocals))

private theorem instantiatePolyFunction?_prom_cg_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (hConst : ¬(pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (hProm : (pfun.constInitKind != .None) = true)
    (hCG : (!key.cyclicGids.isEmpty) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiatePolyFunction? at h
  simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; dsimp only at h
  have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
  simp only [Except.bind] at h hforLocals
  have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
  rw [ite_eq_right_of_eq_false _ _ (eq_false hConst)] at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hProm)] at h
  split at h <;> try (cases h; done)
  rename_i resProm hforProm
  have hcur0 : MonoState.RawSub st resProm.1 :=
    list_forIn_except_inv _ _ resProm _ (fun p => MonoState.RawSub st p.1) hloc
      (fun x _hx p hp step hstep => by
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        split at hstep <;> try (cases hstep; done)
        cases hstep
        refine MonoState.RawSub.trans hp {
          MonoState.RawSub.refl _ with
          nextProm_le := Nat.le_succ _
          promoted_ext := ⟨[_], rfl⟩
          promoted_new := fun q hq => by
            dsimp only at hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact Or.inr ⟨p.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl hq
        })
      hforProm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hCG)] at h
  split at h <;> try (cases h; done)
  by_cases hCyc : (!key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    revert h; poly_fn_taint_body_cyc T, bundle, pfun, key, st, st', resProm.1, hcur0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    revert h; poly_fn_taint_body_nocyc T, bundle, pfun, key, st, st', hcur0

private theorem instantiatePolyFunction?_prom_nocg_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (hConst : ¬(pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (hProm : (pfun.constInitKind != .None) = true)
    (hCG : ¬(!key.cyclicGids.isEmpty) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiatePolyFunction? at h
  simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; dsimp only at h
  have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
  simp only [Except.bind] at h hforLocals
  have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
  rw [ite_eq_right_of_eq_false _ _ (eq_false hConst)] at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hProm)] at h
  split at h <;> try (cases h; done)
  rename_i resProm hforProm
  have hcur0 : MonoState.RawSub st resProm.1 :=
    list_forIn_except_inv _ _ resProm _ (fun p => MonoState.RawSub st p.1) hloc
      (fun x _hx p hp step hstep => by
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        split at hstep <;> try (cases hstep; done)
        cases hstep
        refine MonoState.RawSub.trans hp {
          MonoState.RawSub.refl _ with
          nextProm_le := Nat.le_succ _
          promoted_ext := ⟨[_], rfl⟩
          promoted_new := fun q hq => by
            dsimp only at hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact Or.inr ⟨p.1.nextPromotedGlobalId, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
            · exact Or.inl hq
        })
      hforProm
  rw [ite_eq_right_of_eq_false _ _ (eq_false hCG)] at h
  try dsimp only at h
  by_cases hCyc : (!key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    revert h; poly_fn_taint_body_cyc T, bundle, pfun, key, st, st', resProm.1, hcur0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    revert h; poly_fn_taint_body_nocyc T, bundle, pfun, key, st, st', hcur0

private theorem instantiatePolyFunction?_noprom_cg_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (hConst : ¬(pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (hProm : ¬(pfun.constInitKind != .None) = true)
    (hCG : (!key.cyclicGids.isEmpty) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiatePolyFunction? at h
  simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; dsimp only at h
  have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
  simp only [Except.bind] at h hforLocals
  have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
  rw [ite_eq_right_of_eq_false _ _ (eq_false hConst)] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hProm)] at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hCG)] at h
  split at h <;> try (cases h; done)
  have hcur0 := hloc
  by_cases hCyc : (!key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    revert h; poly_fn_taint_body_cyc T, bundle, pfun, key, st, st', resLocals.2.2, hcur0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    revert h; poly_fn_taint_body_nocyc T, bundle, pfun, key, st, st', hcur0

private theorem instantiatePolyFunction?_noprom_nocg_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (hsp : pfun.specialOp? = none)
    (hConst : ¬(pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true)
    (hProm : ¬(pfun.constInitKind != .None) = true)
    (hCG : ¬(!key.cyclicGids.isEmpty) = true)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiatePolyFunction? at h
  simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
    throwThe, MonadExceptOf.throw] at h
  replace h := ite_error_bind_elim h
  rw [hsp] at h; dsimp only at h
  have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
  simp only [Except.bind] at h hforLocals
  have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
  rw [ite_eq_right_of_eq_false _ _ (eq_false hConst)] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hProm)] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hCG)] at h
  try dsimp only at h
  have hcur0 := hloc
  by_cases hCyc : (!key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hCyc)] at h
    revert h; poly_fn_taint_body_cyc T, bundle, pfun, key, st, st', resLocals.2.2, hcur0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hCyc)] at h
    revert h; poly_fn_taint_body_nocyc T, bundle, pfun, key, st, st', hcur0

theorem instantiatePolyFunction?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st st' : MonoState) (fn : Function)
    (h : instantiatePolyFunction? T bundle pfun key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  by_cases hConst : (pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit) = true
  · unfold instantiatePolyFunction? at h
    simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
      throwThe, MonadExceptOf.throw] at h
    replace h := ite_error_bind_elim h
    cases hsp : pfun.specialOp? with
    | some sop =>
      rw [hsp] at h
      dsimp only at h
      have hsop := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := hsop
      have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
      simp only [Except.bind] at h hforLocals
      have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
      exact MonoState.RawSub.trans hloc (instantiateSpecialOp?_rawSub T bundle pfun key resLocals.fst sop resLocals.2.2 st' fn h)
    | none =>
      rw [hsp] at h
      dsimp only at h
      have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
      simp only [Except.bind] at h hforLocals
      have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
      rw [ite_eq_left_of_eq_true _ _ (eq_true hConst)] at h
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i rc1 hrc1
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      split at h <;> try (cases h; done)
      rename_i resPre hforPre
      split at h <;> try (cases h; done)
      rename_i resPost hforPost
      cases h
      have hPre : MonoState.RawSub rc1.2.2.2 resPre.1 := by
        refine list_forIn_except_inv _ _ resPre _ (fun p => MonoState.RawSub rc1.2.2.2 p.1)
          (MonoState.RawSub.refl _) ?_ hforPre
        intro sgid _hx p hp step hstep
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        rename_i resEntry hEntry
        cases hstep
        refine MonoState.RawSub.trans hp ?_
        revert hEntry; close_static_init_entry p.1
      have hPost : MonoState.RawSub resPre.1 resPost.1 := by
        refine list_forIn_except_inv _ (resPre.1, []) resPost _ (fun p => MonoState.RawSub resPre.1 p.1)
          (MonoState.RawSub.refl _) ?_ hforPost
        intro sgid _hx p hp step hstep
        try dsimp only at hstep
        split at hstep <;> try (cases hstep; done)
        rename_i resEntry hEntry
        cases hstep
        refine MonoState.RawSub.trans hp ?_
        revert hEntry; close_static_init_entry p.1
      exact MonoState.RawSub.trans hloc
        (MonoState.RawSub.trans
          (ensureConstInitCache?_rawSub T pfun key _ resLocals.2.2 rc1.2.2.2 rc1.1 rc1.2.1 rc1.2.2.1 hrc1)
          (MonoState.RawSub.trans hPre (MonoState.RawSub.trans hPost (internInst_rawSub _ _))))
  · cases hsp : pfun.specialOp? with
    | some sop =>
      unfold instantiatePolyFunction? at h
      rw [hsp] at h
      simp only [bind, pure, Except.pure, throw, MonadExcept.throw,
        throwThe, MonadExceptOf.throw] at h
      replace h := ite_error_bind_elim h
      try dsimp only at h
      have hsop := except_bind_ok h; clear h; obtain ⟨_, _, h⟩ := hsop
      have hfor := except_bind_ok h; clear h; obtain ⟨resLocals, hforLocals, h⟩ := hfor
      simp only [Except.bind] at h hforLocals
      have hloc : MonoState.RawSub st resLocals.2.2 := by poly_fn_locals_rawSub st, resLocals, hforLocals
      exact MonoState.RawSub.trans hloc (instantiateSpecialOp?_rawSub T bundle pfun key resLocals.fst sop resLocals.2.2 st' fn h)
    | none =>
      by_cases hProm : (pfun.constInitKind != .None) = true
      · by_cases hCG : (!key.cyclicGids.isEmpty) = true
        · exact instantiatePolyFunction?_prom_cg_rawSub T bundle pfun key st st' fn hsp hConst hProm hCG h
        · exact instantiatePolyFunction?_prom_nocg_rawSub T bundle pfun key st st' fn hsp hConst hProm hCG h
      · by_cases hCG : (!key.cyclicGids.isEmpty) = true
        · exact instantiatePolyFunction?_noprom_cg_rawSub T bundle pfun key st st' fn hsp hConst hProm hCG h
        · exact instantiatePolyFunction?_noprom_nocg_rawSub T bundle pfun key st st' fn hsp hConst hProm hCG h

theorem instantiateFunction?_rawSub (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st st' : MonoState) (fn : Function)
    (h : instantiateFunction? T bundle key st = .ok (fn, st')) :
    MonoState.RawSub st st' := by
  unfold instantiateFunction? at h
  simp only [bind, Except.bind] at h
  split at h <;> try (cases h; done)
  exact instantiatePolyFunction?_rawSub T bundle _ key st st' fn h

end RawSubPreservation

end LLBC.Poly
