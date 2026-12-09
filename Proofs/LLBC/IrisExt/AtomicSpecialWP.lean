import Proofs.LLBC.IrisExt.AtomicExtWP
import Proofs.LLBC.IrisExt.DivergingCallWP
import Proofs.MiniRust.Iris.AtomicWP
import Proofs.MiniRust.Iris.CfgWP
import Proofs.MiniRust.Iris.CallWP
import Proofs.MiniRust.Iris.ExprWP
import Proofs.MiniRust.Iris.LangWP

/-! # Reusable MiniRust `fn_spec` / `diverging_fn_spec` Theorems for `instantiateSpecialOp?`

Provides stack- and thread-polymorphic `fn_spec` and `diverging_fn_spec` theorems matching the
exact `Function` / `BasicBlock` shapes emitted by `instantiateSpecialOp?`
(`MiniRust/Poly/Monomorphize.lean`), supporting both empty and non-empty `valStmts`:

1. **Section 1 — Shared Frame Entry / `valStmts` / Return Scaffolding:**
   `LocalName` ordering & `SpecMap` insert/remove commutation helpers, ABI-compatible
   scalar/raw-pointer `place_pts` casting, `iwp_stepStmts_validate_args`, and 1-block / 2-block
   scaffolding lemmas (`fn_spec_specialOp_one_block_assign`,
   `fn_spec_specialOp_two_block_intrinsic`).
2. **Section 2 — Non-Atomic SpecialOps:**
   `fn_spec_specialOp_needsDrop`, `fn_spec_specialOp_assertZeroValid_ok`,
   `fn_spec_specialOp_assertInhabited_ok`, `fn_spec_specialOp_atomicFence`,
   `diverging_fn_spec_specialOp_abort`, and `diverging_fn_spec_specialOp_abort_of_term`.
3. **Section 3 — Single-Step Atomic SpecialOps (Invariant-Opening & Direct):**
   `fn_spec_specialOp_atomicLoad_{int,bool,ptr}` (+ `*_direct`),
   `fn_spec_specialOp_atomicStore_{int,bool,ptr}` (+ `*_direct`), and
   `fn_spec_specialOp_atomicFetchAndOp` (+ `*_direct`, covering `.Add` and `.Sub`).
4. **Section 4 — Multi-Block Atomic SpecialOps:**
   `fn_spec_specialOp_atomicCompareExchange` (+ `*_direct`, both tuple orderings) and
   `fn_spec_specialOp_atomicCasLoop` (+ `*_direct`, Löb-inductive 5-block CAS loop for
   `atomic:xadd`, `atomic:xsub`, `atomic:xchg`, `atomic:or`, `atomic:and`, `atomic:xor`).
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

local stepindex Nat

/-! ## Section 1: Shared Frame Entry, `valStmts`, & Return Scaffolding -/

section OrdAndSpecMapHelpers

private theorem ord_then_eq_aswp (o : Ordering) : o.then .eq = o := by cases o <;> rfl

private instance instOrientedOrdNameLocal : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a; cases b
    change (compare _ _).then .eq = ((compare _ _).then .eq).swap
    rw [ord_then_eq_aswp, ord_then_eq_aswp]; exact Std.OrientedOrd.eq_swap

private instance instLawfulEqOrdNameLocal : Std.LawfulEqOrd Name where
  compare_self {a} := by cases a; change (compare _ _).then .eq = .eq; rw [ord_then_eq_aswp]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a; cases b; change (compare _ _).then .eq = .eq at h; rw [ord_then_eq_aswp] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance instTransOrdNameLocal : Std.TransOrd Name where
  isLE_trans {a b c} h1 h2 := by
    cases a; cases b; cases c
    change ((compare _ _).then .eq).isLE at h1 h2; change ((compare _ _).then .eq).isLE
    rw [ord_then_eq_aswp] at h1 h2 ⊢; exact Std.TransOrd.isLE_trans h1 h2

private instance instOrientedOrdLocalNameLocal : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a; cases b
    change (compare _ _).then .eq = ((compare _ _).then .eq).swap
    rw [ord_then_eq_aswp, ord_then_eq_aswp]; exact Std.OrientedOrd.eq_swap

private instance instLawfulEqOrdLocalNameLocal : Std.LawfulEqOrd LocalName where
  compare_self {a} := by cases a; change (compare _ _).then .eq = .eq; rw [ord_then_eq_aswp]; exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a; cases b; change (compare _ _).then .eq = .eq at h; rw [ord_then_eq_aswp] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance instTransOrdLocalNameLocal : Std.TransOrd LocalName where
  isLE_trans {a b c} h1 h2 := by
    cases a; cases b; cases c
    change ((compare _ _).then .eq).isLE at h1 h2; change ((compare _ _).then .eq).isLE
    rw [ord_then_eq_aswp] at h1 h2 ⊢; exact Std.TransOrd.isLE_trans h1 h2

private theorem specMap_insertOnly_nil_aswp {K V : Type} [Ord K] (k : K) (v : V) :
    ((SpecMap.mk ([] : List (K × V))).insertOnly k v).entries = [(k, v)] := rfl

private theorem specMap_insertOnly_cons_aswp {K V : Type} [Ord K] (k : K) (v : V) (ek : K) (ev : V)
    (tl : List (K × V)) :
    ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries =
      match compare k ek with
      | .lt => (k, v) :: (ek, ev) :: tl
      | .eq => (k, v) :: tl
      | .gt => (ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries := by
  unfold SpecMap.insertOnly SpecMap.insert; dsimp only; conv => lhs; arg 1; whnf
  cases compare k ek <;> rfl

private theorem specMap_remove_nil_aswp {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).remove k = (none, ⟨[]⟩) := rfl

private theorem specMap_remove_cons_aswp {K V : Type} [Ord K] (k : K) (ek : K) (ev : V)
    (tl : List (K × V)) :
    (SpecMap.mk ((ek, ev) :: tl)).remove k =
      match compare k ek with
      | .lt => (none, ⟨(ek, ev) :: tl⟩)
      | .eq => (some ev, ⟨tl⟩)
      | .gt => let res := (SpecMap.mk tl).remove k; (res.1, ⟨(ek, ev) :: res.2.entries⟩) := by
  unfold SpecMap.remove; dsimp only
  conv => lhs; arg 1; arg 1; whnf
  conv => lhs; arg 2; arg 1; arg 1; whnf
  cases compare k ek <;> rfl

theorem specMap_get_insertOnly_self {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) : (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil => simp only [SpecMap.get, specMap_insertOnly_nil_aswp, List.find?, Std.ReflCmp.compare_self, beq_self_eq_true]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; simp only [SpecMap.get, specMap_insertOnly_cons_aswp]
    cases hcmp : compare k ek with
    | lt | eq => simp [List.find?, Std.ReflCmp.compare_self]
    | gt =>
      have hswap : compare ek k = .lt := by
        have := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at this; cases h : compare ek k <;> simp_all
      simp only [List.find?, show (compare ek k == .eq) = false from by simp [hswap]]; exact ih

theorem specMap_get_insertOnly_ne {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) : (m.insertOnly k v).get k' = m.get k' := by
  cases m with | mk entries =>
  have hncmp : (compare k k' == .eq) = false := by
    cases h : compare k k' <;> simp
    exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
  induction entries with
  | nil => simp only [SpecMap.get, specMap_insertOnly_nil_aswp, List.find?, hncmp]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩; simp only [SpecMap.get, specMap_insertOnly_cons_aswp]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, hncmp]
    | eq => have := Std.LawfulEqOrd.eq_of_compare hcmp; subst this; simp [List.find?, hncmp]
    | gt => simp only [SpecMap.get, List.find?] at ih ⊢; cases compare ek k' <;> simp [ih]

theorem specMap_remove_not_mem {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) : m.remove k = (none, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil => exact specMap_remove_nil_aswp k
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    rw [specMap_remove_cons_aswp]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt => dsimp only; rw [ih (fun p hp => hnot p (by simp [hp]))]

theorem specMap_insertOnly_remove_self {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) :
    (m.insertOnly k v).remove k = (some v, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    change (SpecMap.mk [(k, v)]).remove k = (some v, SpecMap.mk [])
    rw [specMap_remove_cons_aswp, Std.ReflOrd.compare_self (a := k)]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    change (SpecMap.mk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries).remove k = _
    rw [specMap_insertOnly_cons_aswp]
    cases hcmp : compare k ek with
    | lt => rw [specMap_remove_cons_aswp, Std.ReflOrd.compare_self (a := k)]
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      rw [specMap_remove_cons_aswp, hcmp]; dsimp only
      have ih' := ih (fun p hp => hnot p (by simp [hp]))
      change (SpecMap.mk ((SpecMap.mk tl).insertOnly k v).entries).remove k = _ at ih'
      rw [ih']

private theorem compare_gt_iff_lt {K : Type} [Ord K] [Std.OrientedOrd K] {a b : K} :
    compare a b = .gt ↔ compare b a = .lt := by
  have := Std.OrientedOrd.eq_swap (a := a) (b := b)
  cases h1 : compare a b <;> cases h2 : compare b a <;> simp_all [Ordering.swap]

private theorem compare_lt_trans {K : Type} [Ord K] [Std.OrientedOrd K] [Std.TransOrd K]
    {a b c : K} (h1 : compare a b = .lt) (h2 : compare b c = .lt) : compare a c = .lt := by
  have hle3 : (compare a c).isLE := Std.TransOrd.isLE_trans (by rw [h1]; rfl) (by rw [h2]; rfl)
  cases hac : compare a c with
  | lt => rfl
  | gt => rw [hac] at hle3; cases hle3
  | eq =>
    have hswap : compare c a = .eq := by
      have := Std.OrientedOrd.eq_swap (a := a) (b := c); rw [hac] at this
      cases h : compare c a
      · rw [h] at this; cases this
      · rfl
      · rw [h] at this; cases this
    have hle_cb : (compare c b).isLE := Std.TransOrd.isLE_trans (by rw [hswap]; rfl) (by rw [h1]; rfl)
    have hswap2 := Std.OrientedOrd.eq_swap (a := b) (b := c); rw [h2] at hswap2
    cases hcb : compare c b <;> rw [hcb] at hle_cb hswap2
    · cases hswap2
    · cases hswap2
    · cases hle_cb

theorem specMap_insertOnly_comm {K V : Type} [Ord K] [Std.OrientedOrd K] [Std.LawfulEqOrd K] [Std.TransOrd K]
    (m : SpecMap K V) {k1 k2 : K} (hne : k1 ≠ k2) (v1 v2 : V) :
    (m.insertOnly k1 v1).insertOnly k2 v2 = (m.insertOnly k2 v2).insertOnly k1 v1 := by
  cases m with | mk entries =>
  apply congrArg SpecMap.mk
  induction entries with
  | nil =>
    change ((SpecMap.mk ((SpecMap.mk []).insertOnly k1 v1).entries).insertOnly k2 v2).entries =
      ((SpecMap.mk ((SpecMap.mk []).insertOnly k2 v2).entries).insertOnly k1 v1).entries
    rw [specMap_insertOnly_nil_aswp, specMap_insertOnly_nil_aswp,
      specMap_insertOnly_cons_aswp, specMap_insertOnly_cons_aswp]
    cases hc12 : compare k2 k1 with
    | lt => rw [compare_gt_iff_lt.mpr hc12]; rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hc12).symm hne
    | gt => rw [compare_gt_iff_lt.mp hc12]; rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    change ((SpecMap.mk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k1 v1).entries).insertOnly k2 v2).entries =
      ((SpecMap.mk ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k2 v2).entries).insertOnly k1 v1).entries
    rw [specMap_insertOnly_cons_aswp k1 v1 ek ev tl, specMap_insertOnly_cons_aswp k2 v2 ek ev tl]
    cases hc1 : compare k1 ek <;> cases hc2 : compare k2 ek <;> dsimp only
    · rw [specMap_insertOnly_cons_aswp k2 v2 k1 v1 ((ek, ev) :: tl),
        specMap_insertOnly_cons_aswp k1 v1 k2 v2 ((ek, ev) :: tl)]
      cases hc21 : compare k2 k1 with
      | lt => rw [compare_gt_iff_lt.mpr hc21]; dsimp only; rw [specMap_insertOnly_cons_aswp, hc1]
      | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hc21).symm hne
      | gt => rw [compare_gt_iff_lt.mp hc21]; dsimp only; rw [specMap_insertOnly_cons_aswp, hc2]
    · have heq2 := Std.LawfulEqOrd.eq_of_compare hc2; subst heq2
      rw [specMap_insertOnly_cons_aswp k2 v2 k1 v1 ((k2, ev) :: tl),
        specMap_insertOnly_cons_aswp k1 v1 k2 v2 tl, compare_gt_iff_lt.mpr hc1, hc1]
      dsimp only; rw [specMap_insertOnly_cons_aswp, Std.ReflOrd.compare_self (a := k2)]
    · have hc12 := compare_lt_trans hc1 (compare_gt_iff_lt.mp hc2)
      rw [specMap_insertOnly_cons_aswp k2 v2 k1 v1 ((ek, ev) :: tl), compare_gt_iff_lt.mpr hc12]; dsimp only
      rw [specMap_insertOnly_cons_aswp k2 v2 ek ev tl, hc2, specMap_insertOnly_cons_aswp k1 v1 ek ev _, hc1]
    · have heq1 := Std.LawfulEqOrd.eq_of_compare hc1; subst heq1
      rw [specMap_insertOnly_cons_aswp k2 v2 k1 v1 tl,
        specMap_insertOnly_cons_aswp k1 v1 k2 v2 ((k1, ev) :: tl), compare_gt_iff_lt.mpr hc2, hc2]
      dsimp only; rw [specMap_insertOnly_cons_aswp, Std.ReflOrd.compare_self (a := k1)]
    · exact absurd ((Std.LawfulEqOrd.eq_of_compare hc1).trans (Std.LawfulEqOrd.eq_of_compare hc2).symm) hne
    · have heq1 := Std.LawfulEqOrd.eq_of_compare hc1; subst heq1
      rw [specMap_insertOnly_cons_aswp k2 v2 k1 v1 tl, hc2,
        specMap_insertOnly_cons_aswp k1 v1 k1 ev _, Std.ReflOrd.compare_self (a := k1)]
    · have hc21 := compare_lt_trans hc2 (compare_gt_iff_lt.mp hc1)
      rw [specMap_insertOnly_cons_aswp k2 v2 ek ev _, hc2,
        specMap_insertOnly_cons_aswp k1 v1 k2 v2 ((ek, ev) :: tl), compare_gt_iff_lt.mpr hc21]
      dsimp only; rw [specMap_insertOnly_cons_aswp, hc1]
    · have heq2 := Std.LawfulEqOrd.eq_of_compare hc2; subst heq2
      rw [specMap_insertOnly_cons_aswp k2 v2 k2 ev _, Std.ReflOrd.compare_self (a := k2),
        specMap_insertOnly_cons_aswp k1 v1 k2 v2 tl, hc1]
    · rw [specMap_insertOnly_cons_aswp k2 v2 ek ev _, hc2,
        specMap_insertOnly_cons_aswp k1 v1 ek ev _, hc1]
      exact congrArg ((ek, ev) :: ·) ih

theorem specMap_insertOnly_mem_iff {K V : Type} [Ord K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hnot : ∀ p ∈ m.entries, p.1 ≠ k) (p : K × V) :
    p ∈ (m.insertOnly k v).entries ↔ p = (k, v) ∨ p ∈ m.entries := by
  cases m with | mk entries =>
  induction entries with
  | nil => rw [specMap_insertOnly_nil_aswp]; simp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hne : ek ≠ k := hnot (ek, ev) (by simp)
    rw [specMap_insertOnly_cons_aswp]
    cases hcmp : compare k ek with
    | lt => simp [List.mem_cons]
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare hcmp).symm hne
    | gt =>
      rw [List.mem_cons, List.mem_cons, ih (fun q hq => hnot q (by simp [hq]))]
      exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
        fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩

theorem list_perm_not_mem_fst {α β : Type} {xs ys : List (α × β)}
    (hperm : List.Perm xs ys) {k : α} (hnot : ∀ p ∈ ys, p.1 ≠ k) :
    ∀ p ∈ xs, p.1 ≠ k := fun p hp => hnot p (hperm.mem_iff.mp hp)

theorem list_perm_split_ret {α β : Type} {xs rest : List (α × β)} {r : α × β}
    (hperm : List.Perm xs (r :: rest)) :
    ∃ pref suff, xs = pref ++ r :: suff ∧ List.Perm (pref ++ suff) rest := by
  have hmem : r ∈ xs := hperm.mem_iff.mpr (by simp)
  obtain ⟨pref, suff, hxs⟩ := List.append_of_mem hmem
  exact ⟨pref, suff, hxs, List.Perm.cons_inv (List.perm_middle.symm.trans (hxs ▸ hperm))⟩

end OrdAndSpecMapHelpers

section AbiAndPlaceHelpers

/-- ABI-cast target types supported by `instantiateSpecialOp?` arguments:
    integers, booleans, and raw thin pointers (or exact type equality). -/
def IsAbiThinTarget : Ty → Prop
  | .Int _ => True
  | .Bool => True
  | .Ptr (.Raw .None) => True
  | _ => False

theorem place_pts_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts T env p dq v ty ⊢@{IProp GF} iprop(val_valid T env v ty ∗ place_pts T env p dq v ty) := by
  unfold place_pts; iintro ⟨%bs, %hdec, Hraw, #Hv⟩
  isplitr; · iexact Hv
  iexists bs; isplitr; · (ipureintro; exact hdec)
  isplitl [Hraw]; · iexact Hraw
  iexact Hv

private theorem ty_decode_thin_ptr_eq_aswp (T : Type) [Target T] {Prov : Type} [BEq Prov]
    (pt1 pt2 : PtrType) (hm1 : pt1.metaKind = .None) (hm2 : pt2.metaKind = .None)
    (bs : SpecList (AbstractByte Prov)) :
    OptionT.run (Ty.decode T (.Ptr pt1) bs) = OptionT.run (Ty.decode T (.Ptr pt2) bs) := by
  have h1 : ∀ pt : PtrType, pt.metaKind = .None → OptionT.run (Ty.decode T (.Ptr pt) bs) =
      OptionT.run (do let ptr ← decodePtr T bs; return Value.Ptr (ptr.widen none)) := fun pt hmk => by
    have hw : pt.asWidePair T = .ret none := by unfold PtrType.asWidePair; simp only [hmk]; rfl
    unfold Ty.decode; rw [OptionT.run_bind]
    change (ITree.bind (Functor.map some (pt.asWidePair T)) _) = _; rw [hw]; rfl
  rw [h1 pt1 hm1, h1 pt2 hm2]

private theorem ty_decode_patterned_inv {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (inner : Ty) (pat : PrimPattern) (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hdec : OptionT.run (Ty.decode T (.PatternedPrim inner pat) bs) = .ret (some v)) :
    OptionT.run (Ty.decode T inner bs) = .ret (some v) := by
  unfold Ty.decode at hdec; rw [OptionT.run_bind] at hdec
  cases hx : OptionT.run (Ty.decode T inner bs) with
  | vis _ _ => rw [hx] at hdec; cases hdec
  | ret opt =>
    rw [hx] at hdec
    cases opt with
    | none => cases hdec
    | some v0 =>
      unfold Option.elimM Option.elim at hdec; dsimp only [Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure] at hdec
      cases v0 with
      | Int i =>
        cases pat with
        | PatternedInt niches =>
          dsimp only at hdec
          by_cases hc : (niches.any (fun (s, e) => s ≤ i && i < e)) = true
          · simp only [hc] at hdec; cases hdec
          · simp only [hc] at hdec; cases hdec; rfl
        | PatternedPtrNonNull => cases hdec
      | Ptr ptr =>
        cases pat with
        | PatternedInt _ => cases hdec
        | PatternedPtrNonNull =>
          dsimp only at hdec
          by_cases hc : (ptr.thin_pointer.addr == 0) = true
          · simp only [hc] at hdec; cases hdec
          · simp only [hc] at hdec; cases hdec; rfl
      | Bool _ | Tuple _ | Union _ | Variant _ _ => cases pat <;> cases hdec

private def PatternedMatchValid {Prov : Type} : Value Prov → PrimPattern → Prop
  | .Int i, .PatternedInt niches => niches.any (fun (s, e) => s ≤ i && i < e) = false
  | .Ptr ptr, .PatternedPtrNonNull => ptr.thin_pointer.addr ≠ 0
  | _, _ => False

private theorem ty_decode_of_patterned {T : Type} [Target T] {Prov : Type} [BEq Prov]
    (inner : Ty) (pat : PrimPattern) (bs : SpecList (AbstractByte Prov)) (v : Value Prov)
    (hdec : OptionT.run (Ty.decode T inner bs) = .ret (some v)) (hpat : PatternedMatchValid v pat) :
    OptionT.run (Ty.decode T (.PatternedPrim inner pat) bs) = .ret (some v) := by
  unfold Ty.decode; rw [OptionT.run_bind, hdec]; unfold Option.elimM Option.elim
  dsimp only [Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure]
  cases v with
  | Int i => cases pat with
    | PatternedInt _ => dsimp only [PatternedMatchValid] at hpat; simp [hpat]; rfl
    | PatternedPtrNonNull => cases hpat
  | Ptr ptr => cases pat with
    | PatternedInt _ => cases hpat
    | PatternedPtrNonNull =>
      dsimp only [PatternedMatchValid] at hpat
      have hbeq : (ptr.thin_pointer.addr == 0) = false := beq_false_of_ne hpat
      simp [hbeq]; rfl
  | Bool _ | Tuple _ | Union _ | Variant _ _ => cases pat <;> cases hpat

private theorem checkAbiCompatibility_patterned_left_aswp (inner ty2 : Ty) (pat : PrimPattern) :
    checkAbiCompatibility (.PatternedPrim inner pat) ty2 = checkAbiCompatibility inner ty2 := by
  rw [checkAbiCompatibility.eq_def]

private theorem checkAbiCompatibility_int_of_nonpat {ty1 : Ty} {it : IntType}
    (hnot : ∀ inner pat, ty1 ≠ .PatternedPrim inner pat)
    (hcompat : checkAbiCompatibility ty1 (.Int it) = .ret true) : ty1 = .Int it := by
  cases ty1 with
  | Int it1 =>
    rw [checkAbiCompatibility.eq_def] at hcompat
    have hbeq : (it1 == it) = true := Specr.ITree.ret.inj hcompat
    cases it1 with | mk s1 sz1 => cases it with | mk s2 sz2 =>
    cases sz1; cases sz2
    cases s1 <;> cases s2 <;>
      simp only [BEq.beq, instBEqIntType.beq, instBEqSignedness.beq, instBEqSize.beq,
        Signedness.ctorIdx, Bool.and_eq_true, decide_eq_true_eq] at hbeq
    · rcases hbeq with ⟨_, hsz⟩; subst hsz; rfl
    · exact absurd hbeq.1 (by decide)
    · exact absurd hbeq.1 (by decide)
    · rcases hbeq with ⟨_, hsz⟩; subst hsz; rfl
  | PatternedPrim inner pat => exact absurd rfl (hnot inner pat)
  | Bool | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ _ _ _ | Enum _ _ _ _ _
  | Slice _ | TraitObject _ => rw [checkAbiCompatibility.eq_def] at hcompat; cases hcompat

private theorem checkAbiCompatibility_bool_of_nonpat {ty1 : Ty}
    (hnot : ∀ inner pat, ty1 ≠ .PatternedPrim inner pat)
    (hcompat : checkAbiCompatibility ty1 .Bool = .ret true) : ty1 = .Bool := by
  cases ty1 with
  | Bool => rfl
  | PatternedPrim inner pat => exact absurd rfl (hnot inner pat)
  | Int _ | Ptr _ | Tuple _ _ _ | Array _ _ | Union _ _ _ _ | Enum _ _ _ _ _
  | Slice _ | TraitObject _ => rw [checkAbiCompatibility.eq_def] at hcompat; cases hcompat

private theorem checkAbiCompatibility_rawPtr_of_nonpat {ty1 : Ty}
    (hnot : ∀ inner pat, ty1 ≠ .PatternedPrim inner pat)
    (hcompat : checkAbiCompatibility ty1 (.Ptr (.Raw .None)) = .ret true) :
    ∃ pt1, ty1 = .Ptr pt1 ∧ pt1.metaKind = .None := by
  cases ty1 with
  | Ptr pt1 =>
    rw [checkAbiCompatibility.eq_def] at hcompat
    have hmk : (pt1.metaKind == .None) = true := Specr.ITree.ret.inj hcompat
    refine ⟨pt1, rfl, ?_⟩; cases h : pt1.metaKind <;> simp_all [BEq.beq, instBEqPointerMetaKind.beq]
  | PatternedPrim inner pat => exact absurd rfl (hnot inner pat)
  | Int _ | Bool | Tuple _ _ _ | Array _ _ | Union _ _ _ _ | Enum _ _ _ _ _
  | Slice _ | TraitObject _ => rw [checkAbiCompatibility.eq_def] at hcompat; cases hcompat

private theorem val_valid_ptr_to_rawPtr {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (v : Value (BasicProvenance Unit)) (pt1 : PtrType) (hmk : pt1.metaKind = .None) :
    val_valid T env v (.Ptr pt1) ⊢@{IProp GF} val_valid T env v (.Ptr (.Raw .None)) := by
  cases v with
  | Ptr ptr =>
    unfold val_valid ptr_valid; simp only [hmk, PtrType.safePointee]
    iintro ⟨%hinb, %hmeta, _⟩
    isplitr; · (ipureintro; exact hinb)
    isplitr; · (ipureintro; exact hmeta)
    itrivial
  | _ => unfold val_valid; iintro %hf; exact absurd hf id

private theorem checkAbi_thin_cast_nonpat {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty1 ty2 : Ty)
    (hnot : ∀ inner pat, ty1 ≠ .PatternedPrim inner pat)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) (htgt : IsAbiThinTarget ty2)
    (hdec : OptionT.run (Ty.decode T ty1 bs) = .ret (some v)) :
    val_valid T env v ty1 ⊢@{IProp GF} (⌜OptionT.run (Ty.decode T ty2 bs) = .ret (some v)⌝ ∗ val_valid T env v ty2) := by
  cases ty2 with
  | Int it =>
    have heq := checkAbiCompatibility_int_of_nonpat hnot hcompat; subst heq
    iintro Hv; isplitr; · (ipureintro; exact hdec)
    iexact Hv
  | Bool =>
    have heq := checkAbiCompatibility_bool_of_nonpat hnot hcompat; subst heq
    iintro Hv; isplitr; · (ipureintro; exact hdec)
    iexact Hv
  | Ptr pt2 => cases pt2 with
    | Raw mk2 => cases mk2 with
      | None =>
        obtain ⟨pt1, rfl, hmk1⟩ := checkAbiCompatibility_rawPtr_of_nonpat hnot hcompat
        have hdec2 : OptionT.run (Ty.decode T (.Ptr (.Raw .None)) bs) = .ret (some v) := by
          rw [← hdec, ty_decode_thin_ptr_eq_aswp T pt1 (.Raw .None) hmk1 rfl bs]
        iintro Hv; isplitr; · (ipureintro; exact hdec2)
        iapply (val_valid_ptr_to_rawPtr env v pt1 hmk1) $$ Hv
      | _ => cases htgt
    | _ => cases htgt
  | _ => cases htgt

private theorem checkAbi_thin_cast_aux {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (bs : SpecList (AbstractByte (BasicProvenance Unit))) (v : Value (BasicProvenance Unit)) :
    ∀ (ty1 ty2 : Ty), checkAbiCompatibility ty1 ty2 = .ret true → IsAbiThinTarget ty2 →
      OptionT.run (Ty.decode T ty1 bs) = .ret (some v) →
      val_valid T env v ty1 ⊢@{IProp GF} (⌜OptionT.run (Ty.decode T ty2 bs) = .ret (some v)⌝ ∗ val_valid T env v ty2)
  | .PatternedPrim inner pat, ty2, hcompat, htgt, hdec => by
    rw [checkAbiCompatibility_patterned_left_aswp] at hcompat
    have hdec' := ty_decode_patterned_inv inner pat bs v hdec
    conv => lhs; unfold val_valid
    iintro ⟨Hv_inner, _⟩; iapply (checkAbi_thin_cast_aux env bs v inner ty2 hcompat htgt hdec') $$ Hv_inner
  | .Int _, ty2, hcompat, htgt, hdec | .Bool, ty2, hcompat, htgt, hdec | .Ptr _, ty2, hcompat, htgt, hdec
  | .Tuple _ _ _, ty2, hcompat, htgt, hdec | .Array _ _, ty2, hcompat, htgt, hdec
  | .Union _ _ _ _, ty2, hcompat, htgt, hdec | .Enum _ _ _ _ _, ty2, hcompat, htgt, hdec
  | .Slice _, ty2, hcompat, htgt, hdec | .TraitObject _, ty2, hcompat, htgt, hdec =>
    checkAbi_thin_cast_nonpat env bs v _ ty2 (fun _ _ h => by cases h) hcompat htgt hdec

private theorem checkAbi_thin_uncast_nonpat {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (v : Value (BasicProvenance Unit)) (ty1 ty2 : Ty)
    (hnot : ∀ inner pat, ty1 ≠ .PatternedPrim inner pat)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) (htgt : IsAbiThinTarget ty2)
    (hdec : OptionT.run (Ty.decode T ty2 bs) = .ret (some v)) :
    val_valid T env v ty1 ⊢@{IProp GF} ⌜OptionT.run (Ty.decode T ty1 bs) = .ret (some v)⌝ := by
  cases ty2 with
  | Int it => have heq := checkAbiCompatibility_int_of_nonpat hnot hcompat; subst heq; iintro _; ipureintro; exact hdec
  | Bool => have heq := checkAbiCompatibility_bool_of_nonpat hnot hcompat; subst heq; iintro _; ipureintro; exact hdec
  | Ptr pt2 => cases pt2 with
    | Raw mk2 => cases mk2 with
      | None =>
        obtain ⟨pt1, rfl, hmk1⟩ := checkAbiCompatibility_rawPtr_of_nonpat hnot hcompat
        iintro _; ipureintro; rw [ty_decode_thin_ptr_eq_aswp T pt1 (.Raw .None) hmk1 rfl bs]; exact hdec
      | _ => cases htgt
    | _ => cases htgt
  | _ => cases htgt

private theorem checkAbi_thin_uncast_aux {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (bs : SpecList (AbstractByte (BasicProvenance Unit))) (v : Value (BasicProvenance Unit)) :
    ∀ (ty1 ty2 : Ty), checkAbiCompatibility ty1 ty2 = .ret true → IsAbiThinTarget ty2 →
      OptionT.run (Ty.decode T ty2 bs) = .ret (some v) →
      val_valid T env v ty1 ⊢@{IProp GF} ⌜OptionT.run (Ty.decode T ty1 bs) = .ret (some v)⌝
  | .PatternedPrim inner pat, ty2, hcompat, htgt, hdec => by
    rw [checkAbiCompatibility_patterned_left_aswp] at hcompat
    conv => lhs; rw [val_valid.eq_def]
    iintro ⟨#Hv_inner, %hpat⟩
    ihave %hdec_inner := checkAbi_thin_uncast_aux env bs v inner ty2 hcompat htgt hdec $$ Hv_inner
    have hpat' : PatternedMatchValid v pat := by cases v <;> cases pat <;> exact hpat
    ipureintro; exact ty_decode_of_patterned inner pat bs v hdec_inner hpat'
  | .Int _, ty2, hcompat, htgt, hdec | .Bool, ty2, hcompat, htgt, hdec | .Ptr _, ty2, hcompat, htgt, hdec
  | .Tuple _ _ _, ty2, hcompat, htgt, hdec | .Array _ _, ty2, hcompat, htgt, hdec
  | .Union _ _ _ _, ty2, hcompat, htgt, hdec | .Enum _ _ _ _ _, ty2, hcompat, htgt, hdec
  | .Slice _, ty2, hcompat, htgt, hdec | .TraitObject _, ty2, hcompat, htgt, hdec =>
    checkAbi_thin_uncast_nonpat env bs v _ ty2 (fun _ _ h => by cases h) hcompat htgt hdec

private theorem place_pts_raw_cast_layout {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (bs : SpecList (AbstractByte (BasicProvenance Unit))) (ty1 ty2 : Ty)
    (hopt : ty1.layout? T = ty2.layout? T) (hret : ty1.layout T = ty2.layout T) :
    place_pts_raw T env p dq bs ty1 ⊢@{IProp GF} place_pts_raw T env p dq bs ty2 := by
  unfold place_pts_raw
  iintro ⟨%id, %kind, %ba, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7⟩, Hinfo, Hsl⟩
  iexists id, kind, ba, asz, aal, off, sz, al
  isplitr [Hinfo Hsl]; · (ipureintro; exact ⟨h1, h2, h3, hopt.symm.trans h4, hret.symm.trans h5, h6, h7⟩)
  isplitl [Hinfo]; · iexact Hinfo
  iexact Hsl

/-- Cast `place_pts` along `checkAbiCompatibility ty1 ty2 = .ret true` when `ty1 = ty2` or
    `ty2` is a thin scalar/raw-pointer type, retaining persistent `val_valid ... ty1`. -/
theorem place_pts_cast_abi_thin {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty1 ty2 : Ty)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) (htgt : ty1 = ty2 ∨ IsAbiThinTarget ty2) :
    place_pts T env p dq v ty1 ⊢@{IProp GF} iprop(val_valid T env v ty1 ∗ place_pts T env p dq v ty2) := by
  rcases htgt with rfl | htgt
  · exact place_pts_val_valid env p dq v ty1
  · have hl := checkAbiCompatibility_layout T ty1 ty2 hcompat; unfold place_pts
    iintro ⟨%bs, %hdec1, Hraw1, #Hv1⟩
    ihave ⟨%hdec2, Hv2⟩ := checkAbi_thin_cast_aux env bs v ty1 ty2 hcompat htgt hdec1 $$ Hv1
    isplitr; · iexact Hv1
    iexists bs; isplitr; · (ipureintro; exact hdec2)
    isplitl [Hraw1]; · (iapply (place_pts_raw_cast_layout env p dq bs ty1 ty2 hl.1 hl.2) $$ Hraw1)
    iexact Hv2

/-- Uncast `place_pts` back from `ty2` to `ty1` using the retained `val_valid ... ty1`. -/
theorem place_pts_uncast_abi_thin {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : Place (BasicProvenance Unit)) (dq : DFrac)
    (v : Value (BasicProvenance Unit)) (ty1 ty2 : Ty)
    (hcompat : checkAbiCompatibility ty1 ty2 = .ret true) (htgt : ty1 = ty2 ∨ IsAbiThinTarget ty2) :
    val_valid T env v ty1 ∗ place_pts T env p dq v ty2 ⊢@{IProp GF} place_pts T env p dq v ty1 := by
  rcases htgt with rfl | htgt
  · iintro ⟨_, Hp⟩; iexact Hp
  · have hl := checkAbiCompatibility_layout T ty1 ty2 hcompat; unfold place_pts
    iintro ⟨#Hv1, ⟨%bs, %hdec2, Hraw2, _⟩⟩
    ihave %hdec1 := checkAbi_thin_uncast_aux env bs v ty1 ty2 hcompat htgt hdec2 $$ Hv1
    iexists bs; isplitr; · (ipureintro; exact hdec1)
    isplitl [Hraw2]; · (iapply (place_pts_raw_cast_layout env p dq bs ty2 ty1 hl.1.symm hl.2.symm) $$ Hraw2)
    iexact Hv1

end AbiAndPlaceHelpers

section FrameAndValidateScaffolding

theorem frame_ret_pts_ext {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (ret_ptr : ThinPointer (BasicProvenance Unit)) (ret_ty : Ty)
    (hf : fr1.func = fr2.func) (hl : fr1.locals = fr2.locals) :
    @frame_ret_pts T _ GF _ env fr1 ret_ptr ret_ty =
      @frame_ret_pts T _ GF _ env fr2 ret_ptr ret_ty := by
  unfold frame_ret_pts; rw [hf, hl]

theorem frame_args_pts_ext {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hf : fr1.func = fr2.func) (hl : fr1.locals = fr2.locals) :
    @frame_args_pts T _ GF _ env fr1 arg_locs arg_ptrs args =
      @frame_args_pts T _ GF _ env fr2 arg_locs arg_ptrs args := by
  unfold frame_args_pts frame_arg_pts; rw [hf, hl]

theorem frame_args_pts_to_locals_res {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hlen1 : arg_locs.length = arg_ptrs.length) (hlen2 : arg_ptrs.length = args.length) :
    frame_args_pts T env fr arg_locs arg_ptrs args ⊢@{IProp GF}
      listSep (local_slot_res T env fr.func) (arg_locs.zip arg_ptrs) := by
  induction arg_locs generalizing arg_ptrs args with
  | nil =>
    cases arg_ptrs with
    | nil => (cases args with | nil => exact .rfl | cons _ _ => cases hlen2)
    | cons _ _ => cases hlen1
  | cons al al_rest ih =>
    cases arg_ptrs with
    | nil => cases hlen1
    | cons ap ap_rest =>
      cases args with
      | nil => cases hlen2
      | cons a a_rest =>
        simp only [frame_args_pts, List.zip_cons_cons, listSep]; iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]; · iapply (frame_arg_pts_to_local_slot_res env fr (al, ap, a)) $$ Hhd
        · have ih' := ih ap_rest a_rest (Nat.succ.inj hlen1) (Nat.succ.inj hlen2)
          unfold frame_args_pts at ih'; iapply ih' $$ Htl

private theorem list_zip3_split_mem {α β γ : Type} (xs : List α) (ys : List β) (zs : List γ) (x : α)
    (hmem : x ∈ xs) (hlen1 : xs.length = ys.length) (hlen2 : ys.length = zs.length) :
    ∃ (pref suff : List (α × β × γ)) (y : β) (z : γ),
      xs.zip (ys.zip zs) = pref ++ (x, (y, z)) :: suff ∧ (x, z) ∈ xs.zip zs := by
  induction xs generalizing ys zs with
  | nil => cases hmem
  | cons hd tl ih =>
    cases ys with | nil => cases hlen1 | cons yhd ytl => cases zs with | nil => cases hlen2 | cons zhd ztl =>
      rw [List.mem_cons] at hmem; rcases hmem with rfl | htl
      · exact ⟨[], tl.zip (ytl.zip ztl), yhd, zhd, rfl, by simp⟩
      · obtain ⟨pref, suff, y, z, hsplit, hxz⟩ := ih ytl ztl htl (Nat.succ.inj hlen1) (Nat.succ.inj hlen2)
        exact ⟨(hd, (yhd, zhd)) :: pref, suff, y, z, by simp [hsplit], by simp [hxz]⟩

private theorem indexAtM_nat_eq {α : Type} (xs : List α) (n : Nat) (x : α) (hget : xs[n]? = some x) :
    SpecList.indexAtM xs (Int.ofNat n) = .ret x := by
  unfold SpecList.indexAtM
  have hge : decide (Int.ofNat n ≥ 0) = true := decide_eq_true (Int.natCast_nonneg n)
  simp only [assertM, hge, ↓reduceIte, Option.unwrapM, Bind.bind, Specr.ITree.bind, Pure.pure, Specr.ITree.pure]
  change (match xs[n]? with | some a => Specr.ITree.ret a | none => _) = _; rw [hget]

private theorem list_append_getElem_nat {α : Type} (pref suff : List α) :
    (pref ++ suff)[pref.length]? = suff[0]? := by
  induction pref with | nil => rfl | cons _ _ ih => exact ih

/-- Predicate capturing that every statement in `valStmts` validates an argument local of `func`
    whose callee type has no safe pointers and either is an `IsAbiThinTarget` or equals the
    caller-supplied argument type in `args`. -/
def ValidatableSpecialArgs (func : Function) (valStmts : List Statement)
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) : Prop :=
  ∀ s ∈ valStmts, ∃ l ∈ func.args, s = .Validate (.Local l) true ∧
    ∃ cty, func.locals.get l = some cty ∧ cty.hasNoSafePtrs = true ∧
      (IsAbiThinTarget cty ∨ ∀ p ∈ func.args.zip args, p.1 = l → p.2.2 = cty)

/-- Predicate capturing that every statement in `valStmts` validates an argument local of `func`
    whose callee type has no safe pointers and is an `IsAbiThinTarget`. -/
def ValidatableThinSpecialArgs (func : Function) (valStmts : List Statement) : Prop :=
  ∀ s ∈ valStmts, ∃ l ∈ func.args, s = .Validate (.Local l) true ∧
    ∃ cty, func.locals.get l = some cty ∧ cty.hasNoSafePtrs = true ∧ IsAbiThinTarget cty

theorem validatableSpecialArgs_of_thin (func : Function) (valStmts : List Statement)
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (h : ValidatableThinSpecialArgs func valStmts) :
    ValidatableSpecialArgs func valStmts args := fun s hs => by
  obtain ⟨l, hl, hs_eq, cty, hfty, hno, hthin⟩ := h s hs; exact ⟨l, hl, hs_eq, cty, hfty, hno, Or.inl hthin⟩

/-- Step a prefix `valStmts` consisting of `.Validate (.Local l) true` statements where
    `ValidatableSpecialArgs fr.func valStmts args`, preserving `frame_args_pts`. -/
theorem iwp_stepStmts_validate_args {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock)
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) (valStmts restStmts : List Statement)
    (hwf_fn : fr.func.Wf T env.prog) (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hstmts : blk.statements = valStmts ++ restStmts) (hns : fr.next_stmt = 0)
    (hlen1 : fr.func.args.length = arg_ptrs.length) (hlen2 : arg_ptrs.length = args.length)
    (hval : ValidatableSpecialArgs fr.func valStmts args) :
    (frame_args_pts T env fr fr.func.args arg_ptrs args ∗
      (frame_args_pts T env fr fr.func.args arg_ptrs args -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := Int.ofNat valStmts.length }]
            state := .Enabled, unwind_payloads := up })) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hloop : ∀ (pref suff : List Statement) (fr0 : StackFrame (BasicMem T)),
      fr0.func = fr.func → fr0.locals = fr.locals → fr0.next_block = fr.next_block →
      blk.statements = pref ++ suff ++ restStmts → fr0.next_stmt = Int.ofNat pref.length →
      ValidatableSpecialArgs fr.func suff args →
      (frame_args_pts T env fr0 fr.func.args arg_ptrs args ∗
        (frame_args_pts T env fr0 fr.func.args arg_ptrs args -∗
          cfg_region_wp env TermPost tid exits
            { stack := callers ++ [{ fr0 with next_stmt := Int.ofNat (pref.length + suff.length) }]
              state := .Enabled, unwind_payloads := up })) ⊢
        cfg_region_wp env TermPost tid exits { stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up } := by
    intro pref suff; induction suff generalizing pref with
    | nil =>
      intro fr0 _ _ _ _ hns0 _; iintro ⟨Hargs, Hcont⟩; simp only [List.length_nil, Nat.add_zero]
      have hfr_eq : ({ fr0 with next_stmt := Int.ofNat pref.length } : StackFrame (BasicMem T)) = fr0 := by
        cases fr0; simp only at hns0; simp [hns0]
      rw [hfr_eq]; iapply Hcont $$ Hargs
    | cons s stl ih =>
      intro fr0 hfunc0 hloc0 hnb0 hstmts0 hns0 hval0
      obtain ⟨l, hl_mem, rfl, cty, hfty, hno, hthin⟩ := hval0 s (by simp)
      have hval_tl : ValidatableSpecialArgs fr.func stl args := fun s' hs' => hval0 s' (by simp [hs'])
      have hblk0 : fr0.func.blocks.get fr0.next_block = some blk := by rw [hfunc0, hnb0]; exact hblk
      have hne0 : (fr0.next_stmt == blk.statements.len) = false := by
        rw [hns0, hstmts0]; apply beq_false_of_ne
        simp only [SpecList.len, List.length_append, List.length_cons]
        intro heq_len; have := Int.ofNat.inj heq_len; omega
      have hstmt0 : blk.statements.indexAtM fr0.next_stmt = .ret (.Validate (.Local l) true) := by
        rw [hns0]; apply indexAtM_nat_eq; rw [hstmts0, List.append_assoc]
        exact list_append_getElem_nat pref (.Validate (.Local l) true :: (stl ++ restStmts))
      have hwf_cty : cty.Wf T env.prog := (Function.wf_locals_get hwf_fn hfty).1
      obtain ⟨zpref, zsuff, ptr, val_pair, hzsplit, hxmem⟩ :=
        list_zip3_split_mem fr.func.args arg_ptrs args l hl_mem hlen1 hlen2
      have hcast_cond : val_pair.2 = cty ∨ IsAbiThinTarget cty :=
        hthin.elim Or.inr (fun hall => Or.inl (hall (l, val_pair) hxmem rfl))
      iintro ⟨Hargs, Hcont⟩
      iapply (cfg_region_wp_stmt_wp env TermPost tid exits callers fr0 up blk (.Validate (.Local l) true) hblk0 hne0 hstmt0)
      inext
      iapply (iwp_evalStatement_validate (threadWP env TermPost) NoErrPost tid
        ({ stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) env (.Local l) true _ _ .rfl)
      unfold frame_args_pts frame_arg_pts; rw [hzsplit]
      icases (listSep_split_at _ zpref zsuff (l, (ptr, val_pair))).mp $$ Hargs with
        ⟨⟨%id, %sz, %al, %callee_ty, ⟨%hl_ptr, %hl_fty, %hcompat, %hprov, %hpos, %hal, %hlay⟩, #Hinfo, Halive, Hpts⟩, Hrest⟩
      have hfty0 : fr0.func.locals.get l = some cty := by rw [hfunc0]; exact hfty
      have hcty_eq : callee_ty = cty := Option.some.inj (hl_fty.symm.trans hfty0); subst callee_ty
      ihave ⟨#Hv1, Hpts_callee⟩ := place_pts_cast_abi_thin env { ptr := ptr.widen none, aligned := true } (.own 1)
        val_pair.1 val_pair.2 cty hcompat hcast_cond $$ Hpts
      ihave ⟨#Hv2, Hpts_callee'⟩ := place_pts_val_valid env { ptr := ptr.widen none, aligned := true } (.own 1)
        val_pair.1 cty $$ Hpts_callee
      iapply wpi_wand
      · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
          ({ stack := callers ++ [fr0], state := .Enabled, unwind_payloads := up }) env l fr0 cty ptr
          (Thread.curFrame_append_singleton _ _ _ _) hl_fty hl_ptr); itrivial
      iintro %res %hres; rcases res with ⟨⟨p', ty'⟩, th1⟩
      rcases Prod.mk.inj hres with ⟨hp', rfl⟩; rcases Prod.mk.inj hp' with ⟨rfl, hty'⟩; subst ty'
      iexists val_pair.1, val_valid T env val_pair.1 cty
      isplitr [Hpts_callee' Hrest Hcont Halive]
      · ipureintro; refine ⟨hwf_cty, hwide, ⟨callers, fr0, rfl⟩, ?_⟩
        iintro #Hv; ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid env
          val_pair.1 cty hno $$ Hv
        iapply wpi_wand $$ Hcd; iintro %_ _; iexact Hv
      isplitl [Hpts_callee']; · iexact Hpts_callee'
      isplitr [Hrest Hcont Halive]; · iexact Hv2
      iintro ⟨Hpts_back, _⟩
      ihave Hpts_orig := place_pts_uncast_abi_thin env { ptr := ptr.widen none, aligned := true } (.own 1)
        val_pair.1 val_pair.2 cty hcompat hcast_cond $$ [Hpts_back]
      · isplitr; · iexact Hv1
        · iexact Hpts_back
      iexists callers, fr0; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      let fr1 : StackFrame (BasicMem T) := { fr0 with next_stmt := fr0.next_stmt + 1 }
      have hns1 : fr1.next_stmt = Int.ofNat (pref ++ [Statement.Validate (.Local l) true]).length := by
        simp only [fr1, hns0, List.length_append, List.length_singleton]; rfl
      have hstmts1 : blk.statements = (pref ++ [Statement.Validate (.Local l) true]) ++ stl ++ restStmts := by
        simpa [List.append_assoc] using hstmts0
      iapply (ih (pref ++ [Statement.Validate (.Local l) true]) fr1 hfunc0 hloc0 hnb0 hstmts1 hns1 hval_tl)
      isplitl [Hpts_orig Hrest Halive]
      · unfold frame_args_pts frame_arg_pts; rw [hzsplit]
        iapply (listSep_split_at _ zpref zsuff (l, (ptr, val_pair))).mpr
        isplitr [Hrest]
        · iexists id, sz, al, cty; isplitr; · ipureintro; exact ⟨hl_ptr, hl_fty, hcompat, hprov, hpos, hal, hlay⟩
          isplitr; · iexact Hinfo
          isplitl [Halive]; · iexact Halive
          iexact Hpts_orig
        · iexact Hrest
      · iintro Hargs_done
        have hadd : (pref ++ [Statement.Validate (.Local l) true]).length + stl.length = pref.length + (stl.length + 1) := by
          simp; omega
        rw [hadd, frame_args_pts_ext env fr1 fr0 _ _ _ rfl rfl]; unfold frame_args_pts frame_arg_pts; rw [hzsplit]
        iapply Hcont $$ Hargs_done
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using
    (hloop [] valStmts fr rfl rfl rfl (by simpa using hstmts) (by simpa using hns) hval)

/-- Standard exit predicate for `cfg_region_wp` proofs of returning specialOps. -/
def specialOp_exits {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (caller_fr : StackFrame (BasicMem T)) (nb : BbName) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (Post : Value (BasicProvenance Unit) → IProp GF) (bb : BbName) (th : Thread (BasicMem T)) : IProp GF :=
  iprop(⌜bb = nb ∧ th = { stack := callers ++ [caller_fr.jumpToBlock nb], state := .Enabled, unwind_payloads := up }⌝ ∗
    ∃ ret_val, Post ret_val ∗
      place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy)

/-- Lift a `cfg_region_wp` over `specialOp_exits` back to `threadWP` using `fn_wp`'s continuation. -/
theorem cfg_region_wp_specialOp_adequacy {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (callers : SpecList (StackFrame (BasicMem T))) (caller_fr callee_fr : StackFrame (BasicMem T))
    (nb : BbName) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (caller_ret_ptr : ThinPointer (BasicProvenance Unit)) (retTy : Ty)
    (Post : Value (BasicProvenance Unit) → IProp GF) :
    cfg_region_wp env TermPost tid (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post)
        { stack := (callers ++ [caller_fr]) ++ [callee_fr], state := .Enabled, unwind_payloads := up } ∗
      (∀ ret_val caller_th',
        ⌜({ stack := callers ++ [caller_fr], state := .Enabled, unwind_payloads := up } :
          Thread (BasicMem T)).jumpToBlock nb = .ret caller_th'⌝ -∗
        Post ret_val -∗
        place_pts T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) ret_val retTy -∗
        threadWP env TermPost tid caller_th') ⊢
      threadWP env TermPost tid { stack := callers ++ [caller_fr, callee_fr], state := .Enabled, unwind_payloads := up } := by
  rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] from by simp]
  iintro ⟨Hreg, Hcont⟩
  iapply (cfg_region_wp_adequacy env TermPost tid (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post))
  isplitl [Hreg]; · iexact Hreg
  unfold specialOp_exits; iintro %bb %th' %_ ⟨⟨%hbb, %hth⟩, %ret_val, Hpost, Hcret⟩; subst bb hth
  iapply Hcont $$ [] Hpost Hcret; ipureintro; exact Thread.jumpToBlock_append_singleton callers caller_fr .Enabled up nb

/-- Shared `.Return` step helper for specialOps whose return type has no safe pointers. -/
theorem cfg_region_wp_specialOp_return {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (caller_fr fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (blk : BasicBlock) (nb : BbName) (ub : Option BbName)
    (caller_ret_ptr ret_ptr : ThinPointer (BasicProvenance Unit))
    (callee_ty : Ty) (ret_val : Value (BasicProvenance Unit))
    (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty)) (Post : Value (BasicProvenance Unit) → IProp GF)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Return) (hpop : fr.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr)
    (hret : fr.func.locals.get fr.func.ret = some callee_ty) (hloc : fr.locals.get fr.func.ret = some ret_ptr)
    (hperm : List.Perm fr.locals.entries ((fr.func.ret, ret_ptr) :: fr.func.args.zip arg_ptrs))
    (hlen1 : fr.func.args.length = arg_ptrs.length) (hlen2 : arg_ptrs.length = args.length)
    (hwf : callee_ty.Wf T env.prog) (hno : callee_ty.hasNoSafePtrs = true) :
    Post ret_val ∗ val_valid T env ret_val callee_ty ∗
      (∃ ret_id ret_sz ret_al,
        ⌜ret_ptr.provenance = some (ret_id, ()) ∧ callee_ty.layout? T = some (.Sized ret_sz ret_al)⌝ ∗
        alloc_info (T := T) ret_id .Stack ret_ptr.addr ret_sz ret_al ∗ alloc_alive (T := T) ret_id .Stack ret_sz (.own 1)) ∗
      place_pts T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) ret_val callee_ty ∗
      frame_args_pts T env fr fr.func.args arg_ptrs args ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) callee_ty ⊢
      cfg_region_wp env TermPost tid (specialOp_exits env callers caller_fr nb up caller_ret_ptr callee_ty Post)
        { stack := callers ++ [caller_fr, fr], state := .Enabled, unwind_payloads := up } := by
  obtain ⟨pref, suff, hentries, hperm_rest⟩ := list_perm_split_ret hperm
  have hDeref : val_valid T env ret_val callee_ty ⊢@{IProp GF}
      WPi (embedLangStep tid (env.checkValueDerefLang ret_val callee_ty).run) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤ {{ fun () => val_valid T env ret_val callee_ty }} := by
    iintro #Hv
    ihave Hcd := iwp_checkValueDerefLang_of_noSafePtrs (threadWP env TermPost) NoErrPost tid env ret_val callee_ty hno $$ Hv
    iapply wpi_wand $$ Hcd; iintro %_ _; iexact Hv
  iintro ⟨Hpost, #Hv, Hret_alloc, Hr_pts, Hargs, Hcret⟩
  iapply (cfg_region_wp_return_backToCaller hwide env TermPost tid
    (specialOp_exits env callers caller_fr nb up caller_ret_ptr callee_ty Post)
    caller_fr fr callers up blk nb ub caller_ret_ptr ret_ptr callee_ty ret_val pref suff
    (val_valid T env ret_val callee_ty) hblk heq hterm hpop hret hloc hentries hwf hDeref)
  isplitr; · iexact Hv
  isplitl [Hret_alloc]; · iexact Hret_alloc
  isplitl [Hr_pts]; · iexact Hr_pts
  isplitl [Hargs]
  · iapply (listSep_perm (local_slot_res T env fr.func) hperm_rest.symm).mp
    iapply (frame_args_pts_to_locals_res env fr fr.func.args arg_ptrs args hlen1 hlen2) $$ Hargs
  isplitl [Hcret]; · iexact Hcret
  iintro _ Hcret'
  iapply (cfg_region_wp_exit env TermPost tid (specialOp_exits env callers caller_fr nb up caller_ret_ptr callee_ty Post) nb)
  unfold specialOp_exits
  isplitr; · ipureintro; exact Thread.curBlock?_append_singleton callers (caller_fr.jumpToBlock nb) .Enabled up
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  iexists ret_val; isplitl [Hpost]; · iexact Hpost
  iexact Hcret'

/-- Direct-WP `.Intrinsic intr argExprs (.Local dst) (some bb_next)` step inside `cfg_region_wp`. -/
theorem cfg_region_wp_specialOp_intrinsic {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF) (callers : SpecList (StackFrame (BasicMem T)))
    (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (intr : IntrinsicOp) (argExprs : SpecList ValueExpr)
    (dst : LocalName) (dstPtr : ThinPointer (BasicProvenance Unit)) (dstTy : Ty) (bb_next : BbName)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (heq : (fr.next_stmt == blk.statements.len) = true)
    (hterm : blk.terminator = .Intrinsic intr argExprs (.Local dst) (some bb_next))
    (hfty : fr.func.locals.get dst = some dstTy) (hloc : fr.locals.get dst = some dstPtr) (hwf_dst : dstTy.Wf T env.prog) :
    ▷ WPi (embedLangStep tid
      (SpecList.mapStateM argExprs
        ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
        fun arg th => th.evalValueLang env arg).run) @>
      langH T (threadWP env TermPost) NoErrPost; ⊤
      {{ fun (evalArgs, th2) =>
        WPi (embedLangStep tid (th2.evalIntrinsicLang env intr evalArgs dstTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (value, th3) =>
            iprop(⌜th3 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
              val_valid T env value dstTy ∗
              place_pts_uninit T env { ptr := dstPtr.widen none, aligned := true } (.own 1) dstTy ∗
              (place_pts T env { ptr := dstPtr.widen none, aligned := true } (.own 1) value dstTy -∗
                cfg_region_wp env TermPost tid exits
                  { stack := callers ++ [fr.jumpToBlock bb_next], state := .Enabled, unwind_payloads := up })) }} }} ⊢
      cfg_region_wp env TermPost tid exits { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iintro Hstep; iapply (cfg_region_wp_step env TermPost tid exits th0); inext
  iapply (iwp_stepLang_terminator (threadWP env TermPost) TermPost tid callers fr .Enabled up env blk hblk heq)
  rw [hterm]
  iapply (iwp_evalTerminator_intrinsic hwide (threadWP env TermPost) TermPost tid th0 env intr argExprs (.Local dst) bb_next _ _ .rfl)
  iapply wpi_wand
  · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th0 env dst fr dstTy dstPtr
      (Thread.curFrame_append_singleton _ _ _ _) hfty hloc); itrivial
  iintro %res1 %hres1; rcases res1 with ⟨⟨rp, rty⟩, th1'⟩
  rcases Prod.mk.inj hres1 with ⟨hrp, rfl⟩; rcases Prod.mk.inj hrp with ⟨rfl, rfl⟩
  iapply wpi_wand $$ Hstep; iintro %res2 Hintr; rcases res2 with ⟨evalArgs, th2⟩
  iapply wpi_wand $$ Hintr; iintro %res3 ⟨%hth3, #Hv, Hdst_u, Hwand⟩; rcases res3 with ⟨value, th3⟩; subst hth3
  iexists ({ stack := callers ++ [fr.jumpToBlock bb_next], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
  isplitr; · ipureintro; exact ⟨hwf_dst, Thread.jumpToBlock_append_singleton callers fr .Enabled up bb_next⟩
  isplitr; · iexact Hv
  isplitl [Hdst_u]; · iexact Hdst_u
  iintro Hdst_pts; isplitr; · ipureintro; rfl
  iapply Hwand $$ Hdst_pts

/-- Reusable 1-block `fn_spec` for specialOps whose `bb0` executes `valStmts`, assigns
    `expr` into `func.ret`, and returns (`needs_drop`, `assert_zero_valid` ok,
    `assert_inhabited` ok, `atomic_fence`). -/
theorem fn_spec_specialOp_one_block_assign {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function) (retTy : Ty)
    (valStmts : List Statement) (expr : ValueExpr) (b0 : BasicBlock)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (Post : Value (BasicProvenance Unit) → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy) (hret_no : retTy.hasNoSafePtrs = true)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) expr])
    (hb0_term : b0.terminator = .Return) (hval : ∀ args, Pre args ⊢ Pre args ∗ ⌜ValidatableSpecialArgs func valStmts args⌝)
    (hexpr : ∀ (tid : ThreadId) (th : Thread (BasicMem T)) (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      Pre args ⊢ WPi (embedLangStep tid (th.evalValueLang env expr).run) @>
        langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ fun ((v, ty), th1) => iprop(⌜ty = retTy ∧ th1 = th⌝ ∗ val_valid T env v retTy ∗ Post v) }}) :
    ⊢ fn_spec env TermPost func Pre Post := by
  have hwf_ret : retTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hret_ty).1
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_eq, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩ Hpre Hret Hargs Hcret Hcont
  subst st; have hret_same : callee_ret_ty = retTy := Option.some.inj (hret_eq.symm.trans hret_ty); subst callee_ret_ty
  ihave ⟨Hpre, %hval_args⟩ := hval args $$ Hpre
  iapply (cfg_region_wp_specialOp_adequacy env TermPost tid callers caller_fr callee_fr nb up caller_ret_ptr retTy Post)
  isplitr [Hcont]
  · iapply (iwp_stepStmts_validate_args hwide env TermPost tid
      (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post)
      (callers ++ [caller_fr]) callee_fr up b0 arg_ptrs args valStmts [.Assign (.Local func.ret) expr]
      (by rw [hfunc]; exact hwf_fn) (by rw [hfunc, hnb]; exact hblk0) hb0_stmts hns
      (by rw [hfunc, hlen_args, hlen_ptrs]) hlen_ptrs (by rw [hfunc]; exact hval_args))
    isplitl [Hargs]; · rw [show @frame_args_pts T _ GF _ env callee_fr callee_fr.func.args arg_ptrs args =
        @frame_args_pts T _ GF _ env callee_fr func.args arg_ptrs args by rw [hfunc]]; iexact Hargs
    iintro Hargs
    let fr1 : StackFrame (BasicMem T) := { callee_fr with next_stmt := Int.ofNat valStmts.length }
    have hne1 : (fr1.next_stmt == b0.statements.len) = false := by
      simp only [fr1, hb0_stmts]; apply beq_false_of_ne
      simp only [SpecList.len, List.length_append, List.length_singleton]; intro heq; have := Int.ofNat.inj heq; omega
    have hstmt1 : b0.statements.indexAtM fr1.next_stmt = .ret (.Assign (.Local func.ret) expr) := by
      simp only [fr1]; apply indexAtM_nat_eq; rw [hb0_stmts]; exact list_append_getElem_nat valStmts _
    let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
    iapply (cfg_region_wp_stmt_wp env TermPost tid (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post)
      (callers ++ [caller_fr]) fr1 up b0 (.Assign (.Local func.ret) expr) (by simp only [fr1, hfunc, hnb]; exact hblk0) hne1 hstmt1)
    inext
    iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid th1 env (.Local func.ret) expr _ _ .rfl)
    irevert Hret; unfold frame_ret_pts
    iintro ⟨%rid, %rsz, %ral, ⟨%hr_loc, %hr_prov, %hr_pos, %hr_al, %hr_lay, %_hr_inb⟩, #Hr_info, Hr_alive, Hr_u⟩
    have hr_loc' : fr1.locals.get func.ret = some ret_ptr := by simp only [fr1, hfunc] at hr_loc ⊢; exact hr_loc
    iapply wpi_wand
    · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th1 env func.ret fr1 retTy ret_ptr
        (Thread.curFrame_append_singleton _ _ _ _) (by simp only [fr1, hfunc]; exact hret_ty) hr_loc'); itrivial
    iintro %res1 %hres1; rcases res1 with ⟨⟨rp, rty⟩, th1'⟩
    rcases Prod.mk.inj hres1 with ⟨hrp, rfl⟩; rcases Prod.mk.inj hrp with ⟨rfl, hrty⟩; subst rty
    ihave Hval_w := hexpr tid th1 args $$ Hpre; iapply wpi_wand $$ Hval_w
    iintro %res2 ⟨⟨%hty, %hth2⟩, #Hv, Hpost⟩; rcases res2 with ⟨⟨ret_val, src_ty⟩, th2⟩
    dsimp only at hty hth2; subst src_ty th2
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_ret⟩
    isplitl [Hr_u]; · iexact Hr_u
    isplitr; · iexact Hv
    iintro Hr_pts; iexists (callers ++ [caller_fr]), fr1; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    let fr2 : StackFrame (BasicMem T) := { fr1 with next_stmt := fr1.next_stmt + 1 }
    have hfn2 : fr2.func = func := by simp only [fr2, fr1, hfunc]
    rw [show (callers ++ [caller_fr]) ++ [fr2] = callers ++ [caller_fr, fr2] from by simp]
    iapply (cfg_region_wp_specialOp_return hwide env TermPost tid caller_fr fr2 callers up b0 nb ub
      caller_ret_ptr ret_ptr retTy ret_val arg_ptrs args Post
      (by simp only [fr2, fr1, hfunc, hnb]; exact hblk0)
      (by simp only [fr2, fr1, hb0_stmts, SpecList.len, List.length_append, List.length_singleton, beq_iff_eq]; rfl)
      hb0_term (by simp only [fr2, fr1, hspa]) (by rw [hfn2]; exact hret_ty)
      (by rw [hfn2]; exact hr_loc') (by rw [hfn2]; simpa only [fr2, fr1] using hperm)
      (by rw [hfn2, hlen_args, hlen_ptrs]) hlen_ptrs hwf_ret hret_no)
    isplitl [Hpost]; · iexact Hpost
    isplitr; · iexact Hv
    isplitl [Hr_alive]
    · iexists rid, rsz, ral
      isplitr; · ipureintro; exact ⟨hr_prov, hr_lay⟩
      isplitr; · iexact Hr_info
      iexact Hr_alive
    isplitl [Hr_pts]; · iexact Hr_pts
    isplitl [Hargs]; · rw [frame_args_pts_ext env fr2 callee_fr _ _ _ (by simp [fr2, fr1]) (by simp [fr2, fr1]), hfn2]; iexact Hargs
    iexact Hcret
  · iexact Hcont

/-- Reusable 2-block `fn_spec` for single-step atomic specialOps (`bb0` runs `valStmts` then
    `.Intrinsic intr argExprs (.Local func.ret) (some bb1)`, and `bb1` returns). -/
theorem fn_spec_specialOp_two_block_intrinsic {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (intr : IntrinsicOp)
    (argExprs : SpecList ValueExpr) (b0 b1 : BasicBlock)
    (Pre : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF) (Post : Value (BasicProvenance Unit) → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy) (hret_no : retTy.hasNoSafePtrs = true)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic intr argExprs (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, Pre args ⊢ Pre args ∗ ⌜ValidatableSpecialArgs func valStmts args⌝)
    (hintr : ∀ (tid : ThreadId) (callers : SpecList (StackFrame (BasicMem T)))
        (fr : StackFrame (BasicMem T)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
        (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit))) (args : SpecList (Value (BasicProvenance Unit) × Ty)),
      fr.func = func → fr.next_block = func.start → fr.next_stmt = Int.ofNat valStmts.length →
      func.args.length = args.length → arg_ptrs.length = args.length →
      Pre args ∗ frame_args_pts T env fr func.args arg_ptrs args ⊢
        WPi (embedLangStep tid
          (SpecList.mapStateM argExprs
            ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
            fun arg th => th.evalValueLang env arg).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ fun (evalArgs, th2) =>
            WPi (embedLangStep tid (th2.evalIntrinsicLang env intr evalArgs retTy).run) @>
              langH T (threadWP env TermPost) NoErrPost; ⊤
              {{ fun (value, th3) =>
                iprop(⌜th3 = { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }⌝ ∗
                  val_valid T env value retTy ∗ Post value ∗ frame_args_pts T env fr func.args arg_ptrs args) }} }}) :
    ⊢ fn_spec env TermPost func Pre Post := by
  have hwf_ret : retTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hret_ty).1
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_eq, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩ Hpre Hret Hargs Hcret Hcont
  subst st; have hret_same : callee_ret_ty = retTy := Option.some.inj (hret_eq.symm.trans hret_ty); subst callee_ret_ty
  ihave ⟨Hpre, %hval_args⟩ := hval args $$ Hpre
  iapply (cfg_region_wp_specialOp_adequacy env TermPost tid callers caller_fr callee_fr nb up caller_ret_ptr retTy Post)
  isplitr [Hcont]
  · iapply (iwp_stepStmts_validate_args hwide env TermPost tid
      (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post)
      (callers ++ [caller_fr]) callee_fr up b0 arg_ptrs args valStmts []
      (by rw [hfunc]; exact hwf_fn) (by rw [hfunc, hnb]; exact hblk0) (by simp [hb0_stmts]) hns
      (by rw [hfunc, hlen_args, hlen_ptrs]) hlen_ptrs (by rw [hfunc]; exact hval_args))
    isplitl [Hargs]; · rw [show @frame_args_pts T _ GF _ env callee_fr callee_fr.func.args arg_ptrs args =
        @frame_args_pts T _ GF _ env callee_fr func.args arg_ptrs args by rw [hfunc]]; iexact Hargs
    iintro Hargs
    let fr1 : StackFrame (BasicMem T) := { callee_fr with next_stmt := Int.ofNat valStmts.length }
    have hfunc1 : fr1.func = func := by simp only [fr1, hfunc]
    have hnb1 : fr1.next_block = func.start := by simp only [fr1, hnb]
    irevert Hret; unfold frame_ret_pts
    iintro ⟨%rid, %rsz, %ral, ⟨%hr_loc, %hr_prov, %hr_pos, %hr_al, %hr_lay, %_hr_inb⟩, #Hr_info, Hr_alive, Hr_u⟩
    have hloc1 : fr1.locals.get func.ret = some ret_ptr := by simp only [fr1, hfunc] at hr_loc ⊢; exact hr_loc
    iapply (cfg_region_wp_specialOp_intrinsic hwide env TermPost tid
      (specialOp_exits env callers caller_fr nb up caller_ret_ptr retTy Post)
      (callers ++ [caller_fr]) fr1 up b0 intr argExprs func.ret ret_ptr retTy bb1
      (by rw [hfunc1, hnb1]; exact hblk0) (by simp only [fr1, hb0_stmts, SpecList.len, beq_iff_eq])
      hb0_term (by rw [hfunc1]; exact hret_ty) hloc1 hwf_ret)
    inext
    ihave Hstep := hintr tid (callers ++ [caller_fr]) fr1 up arg_ptrs args hfunc1 hnb1 rfl hlen_args hlen_ptrs $$ [Hpre Hargs]
    · isplitl [Hpre]; · iexact Hpre
      · rw [frame_args_pts_ext env fr1 callee_fr _ _ _ rfl rfl, ← hfunc]; iexact Hargs
    iapply wpi_wand $$ Hstep; iintro %res2 Hintr; rcases res2 with ⟨evalArgs, th2⟩
    iapply wpi_wand $$ Hintr; iintro %res3 ⟨%hth3, #Hv, Hpost, Hargs'⟩; rcases res3 with ⟨value, th3⟩
    isplitr; · ipureintro; exact hth3
    isplitr; · iexact Hv
    isplitl [Hr_u]; · iexact Hr_u
    iintro Hr_pts
    let fr2 := fr1.jumpToBlock bb1
    have hfn2 : fr2.func = func := by simp only [fr2, StackFrame.jumpToBlock, hfunc1]
    rw [show (callers ++ [caller_fr]) ++ [fr2] = callers ++ [caller_fr, fr2] from by simp]
    iapply (cfg_region_wp_specialOp_return hwide env TermPost tid caller_fr fr2 callers up b1 nb ub
      caller_ret_ptr ret_ptr retTy value arg_ptrs args Post
      (by simp only [fr2, StackFrame.jumpToBlock, hfunc1]; exact hblk1)
      (by simp only [fr2, StackFrame.jumpToBlock, hb1_stmts, SpecList.len, beq_iff_eq]; rfl)
      hb1_term (by simp only [fr2, StackFrame.jumpToBlock, fr1, hspa]) (by rw [hfn2]; exact hret_ty)
      (by rw [hfn2]; exact hloc1) (by rw [hfn2]; simpa only [fr2, StackFrame.jumpToBlock, fr1] using hperm)
      (by rw [hfn2, hlen_args, hlen_ptrs]) hlen_ptrs hwf_ret hret_no)
    isplitl [Hpost]; · iexact Hpost
    isplitr; · iexact Hv
    isplitl [Hr_alive]
    · iexists rid, rsz, ral
      isplitr; · ipureintro; exact ⟨hr_prov, hr_lay⟩
      isplitr; · iexact Hr_info
      iexact Hr_alive
    isplitl [Hr_pts]; · iexact Hr_pts
    isplitl [Hargs']; · rw [frame_args_pts_ext env fr2 fr1 _ _ _ rfl rfl, hfn2]; iexact Hargs'
    iexact Hcret
  · iexact Hcont

end FrameAndValidateScaffolding

/-! ## Section 2: Non-Atomic SpecialOps -/

section NonAtomicSpecialOps

/-- Specification for `needs_drop::<T>()`: validates `valStmts`, stores `b : Bool`, returns `(.Bool b)`. -/
theorem fn_spec_specialOp_needsDrop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (valStmts : List Statement) (b : Bool) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Constant (.Bool b) .Bool)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = .Bool b⌝)) := by
  refine fn_spec_specialOp_one_block_assign hwide env TermPost func .Bool
    valStmts (.Constant (.Bool b) .Bool) b0 (fun _ => iprop(emp)) (fun v => iprop(⌜v = .Bool b⌝))
    hwf_fn hret_ty (by unfold Ty.hasNoSafePtrs; rfl) hblk0 hb0_stmts hb0_term
    (fun args => by
      iintro Hemp; isplitl [Hemp]; · iexact Hemp
      ipureintro; exact validatableSpecialArgs_of_thin func valStmts args hval)
    (fun tid th _ => by
      iintro Hemp
      ihave Hc := iwp_evalValue_constant_bool (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env b .Bool $$ Hemp
      iapply wpi_wand $$ Hc; iintro %res %hres
      rcases res with ⟨⟨v, ty⟩, th1⟩; rcases Prod.mk.inj hres with ⟨hvt, rfl⟩; rcases Prod.mk.inj hvt with ⟨rfl, rfl⟩
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      isplitr; · unfold val_valid; itrivial
      ipureintro; rfl)

/-- Shared specification for no-op unit-returning specialOps whose `bb0` executes `valStmts`
    then `.Assign (.Local func.ret) (.Tuple [] retTy)` and returns `(unitValue, unitTy)`. -/
theorem fn_spec_specialOp_unit_nop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) := by
  subst hret_unit
  refine fn_spec_specialOp_one_block_assign hwide env TermPost func unitTy
    valStmts (.Tuple [] unitTy) b0 (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝))
    hwf_fn hret_ty (by unfold unitTy Ty.hasNoSafePtrs Ty.hasNoSafePtrsFields; rfl) hblk0 hb0_stmts hb0_term
    (fun args => by
      iintro Hemp; isplitl [Hemp]; · iexact Hemp
      ipureintro; exact validatableSpecialArgs_of_thin func valStmts args hval)
    (fun tid th _ => by
      iintro Hemp
      iapply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env [] unitTy
        (fun ((v, ty), th1) => iprop(⌜ty = unitTy ∧ th1 = th⌝ ∗ val_valid T env v unitTy ∗ ⌜v = unitValue⌝))
        (iprop(emp)))
      · iintro _; iapply wpi_wand
        · iapply (iwp_evalValueList_nil (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th env); itrivial
        iintro %res %hres; rcases res with ⟨vals, th1⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
        isplitr; · ipureintro; exact ⟨rfl, rfl⟩
        isplitr
        · unfold unitTy val_valid tuple_fields_valid; isplitr; · ipureintro; rfl
          itrivial
        ipureintro; rfl
      · iexact Hemp)

/-- Specification for `assert_zero_valid::<T>()` when `zeroValid = true`. -/
theorem fn_spec_specialOp_assertZeroValid_ok {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Specification for `assert_inhabited::<T>()` when `inhabited = true`. -/
theorem fn_spec_specialOp_assertInhabited_ok {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Specification for `atomic:fence` (no-op under SC-DRF model). -/
theorem fn_spec_specialOp_atomicFence {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.Assign (.Local func.ret) (.Tuple [] retTy)])
    (hb0_term : b0.terminator = .Return) (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ fn_spec env TermPost func (fun _ => iprop(emp)) (fun v => iprop(⌜v = unitValue⌝)) :=
  fn_spec_specialOp_unit_nop hwide env TermPost func retTy valStmts b0 hwf_fn hret_unit hret_ty hblk0 hb0_stmts hb0_term hval

/-- Diverging specification for aborting specialOps (`assert_zero_valid` with `zeroValid = false`,
    `assert_inhabited` with `inhabited = false`), parameterized by `TermPost .Abort` in `Pre`. -/
theorem diverging_fn_spec_specialOp_abort {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .Abort [] (.Local func.ret) none)
    (hval : ValidatableThinSpecialArgs func valStmts) :
    ⊢ diverging_fn_spec env TermPost func (fun _ => TermPost .Abort) := by
  unfold diverging_fn_spec diverging_fn_wp; imodintro
  iintro %tid %callers %caller_fr %next_block %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_eq, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩ Hterm Hret Hargs
  subst st; have hret_same : callee_ret_ty = retTy := Option.some.inj (hret_eq.symm.trans hret_ty); subst callee_ret_ty
  rw [show callers ++ [caller_fr, callee_fr] = (callers ++ [caller_fr]) ++ [callee_fr] from by simp]
  iapply (cfg_region_wp_diverging_adequacy env TermPost tid)
  iapply (iwp_stepStmts_validate_args hwide env TermPost tid (fun _ _ => iprop(False))
    (callers ++ [caller_fr]) callee_fr up b0 arg_ptrs args valStmts []
    (by rw [hfunc]; exact hwf_fn) (by rw [hfunc, hnb]; exact hblk0) (by simp [hb0_stmts]) hns
    (by rw [hfunc, hlen_args, hlen_ptrs]) hlen_ptrs (by rw [hfunc]; exact validatableSpecialArgs_of_thin func valStmts args hval))
  isplitl [Hargs]; · rw [show @frame_args_pts T _ GF _ env callee_fr callee_fr.func.args arg_ptrs args =
      @frame_args_pts T _ GF _ env callee_fr func.args arg_ptrs args by rw [hfunc]]; iexact Hargs
  iintro _
  let fr1 : StackFrame (BasicMem T) := { callee_fr with next_stmt := Int.ofNat valStmts.length }
  irevert Hret; unfold frame_ret_pts
  iintro ⟨%rid, %rsz, %ral, ⟨%hr_loc, %hr_prov, %hr_pos, %hr_al, %hr_lay, %_hr_inb⟩, #Hr_info, Hr_alive, Hr_u⟩
  let th1 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr1], state := .Enabled, unwind_payloads := up }
  iapply (cfg_region_wp_abort env TermPost tid (fun _ _ => iprop(False)) (callers ++ [caller_fr]) fr1 up b0
    [] (.Local func.ret) none (by simp only [fr1, hfunc, hnb]; exact hblk0)
    (by simp only [fr1, hb0_stmts, SpecList.len, beq_iff_eq]) hb0_term (TermPost .Abort))
  · iintro Hterm'; iapply wpi_wand
    · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th1 env func.ret fr1 retTy ret_ptr
        (Thread.curFrame_append_singleton _ _ _ _) (by simp only [fr1, hfunc]; exact hret_ty)
        (by simp only [fr1, hfunc] at hr_loc ⊢; exact hr_loc)); itrivial
    iintro %res1 %hres1; rcases res1 with ⟨⟨rp, rty⟩, th1'⟩; rcases Prod.mk.inj hres1 with ⟨hrp, hth1'⟩; subst th1'; dsimp only
    have hmap : (SpecList.mapStateM ([] : SpecList ValueExpr) th1 fun arg th => th.evalValueLang env arg).run =
        .ret (.ok ([], th1)) := rfl
    rw [hmap, embedLangStep_ret_ok]; iapply wpi_pure; iexact Hterm'
  · inext; iexact Hterm

/-- Corollary of `diverging_fn_spec_specialOp_abort` when `⊢ TermPost .Abort`. -/
theorem diverging_fn_spec_specialOp_abort_of_term {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (retTy : Ty) (valStmts : List Statement) (b0 : BasicBlock)
    (hwf_fn : func.Wf T env.prog) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .Abort [] (.Local func.ret) none)
    (hval : ValidatableThinSpecialArgs func valStmts) (hterm_abort : ⊢ TermPost .Abort) :
    ⊢ diverging_fn_spec env TermPost func (fun _ => iprop(emp)) := by
  iapply (diverging_fn_spec_mono_pre env TermPost func (fun _ => TermPost .Abort) (fun _ => iprop(emp)))
  · iintro %_ _; iapply hterm_abort
  · iapply (diverging_fn_spec_specialOp_abort hwide env TermPost func retTy valStmts b0
      hwf_fn hret_ty hblk0 hb0_stmts hb0_term hval)

end NonAtomicSpecialOps

/-! ## Section 3: Single-Step Atomic SpecialOps (Invariant-Opening & Direct) -/

section ArgLoadHelpers

/-- Load the `l`-th argument directly when given `(val, cty)` and exact `zip` split. -/
theorem iwp_evalValue_load_frame_arg_split {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (pref suff : List (LocalName × ThinPointer (BasicProvenance Unit) × (Value (BasicProvenance Unit) × Ty)))
    (l : LocalName) (ptr : ThinPointer (BasicProvenance Unit))
    (val : Value (BasicProvenance Unit)) (caller_ty callee_ty : Ty)
    (hfty : fr.func.locals.get l = some callee_ty) (hwf : callee_ty.Wf T env.prog) (hno : callee_ty.hasNoSafePtrs = true)
    (hcast : caller_ty = callee_ty ∨ IsAbiThinTarget callee_ty) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    listSep (frame_arg_pts T env fr) (pref ++ (l, (ptr, (val, caller_ty))) :: suff) ⊢
      WPi (embedLangStep tid (th.evalValueLang env (.Load (.Local l))).run) @> langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((val, callee_ty), th)⌝ ∗ val_valid T env val callee_ty ∗
          listSep (frame_arg_pts T env fr) (pref ++ (l, (ptr, (val, caller_ty))) :: suff) }} := by
  intro th; iintro Hargs
  icases (listSep_split_at (frame_arg_pts T env fr) pref suff (l, (ptr, (val, caller_ty)))).mp $$ Hargs with ⟨Hslot, Hrest⟩
  unfold frame_arg_pts
  icases Hslot with ⟨%id, %sz, %al, %cty, ⟨%hl_ptr, %hl_fty, %hcompat, %hprov, %hpos, %hal, %hlay⟩, #Hinfo, Halive, Hpts⟩
  have hcty : cty = callee_ty := Option.some.inj (hl_fty.symm.trans hfty); subst cty
  ihave ⟨#Hv1, Hpts_c⟩ := place_pts_cast_abi_thin env { ptr := ptr.widen none, aligned := true } (.own 1)
    val caller_ty callee_ty hcompat hcast $$ Hpts
  ihave ⟨#Hv2, Hpts_c'⟩ := place_pts_val_valid env { ptr := ptr.widen none, aligned := true } (.own 1) val callee_ty $$ Hpts_c
  ihave Hld := iwp_evalValue_load_local_noSafePtrs SpawnOblig TermPost tid th env fr l callee_ty ptr (.own 1) val
    (Thread.curFrame_append_singleton _ _ _ _) hfty hl_ptr hwf hno $$ Hpts_c'
  iapply wpi_wand $$ Hld; iintro %res ⟨%hres, Hpts_back⟩
  ihave Hpts_orig := place_pts_uncast_abi_thin env { ptr := ptr.widen none, aligned := true } (.own 1)
    val caller_ty callee_ty hcompat hcast $$ [Hpts_back]
  · isplitr; · iexact Hv1
    · iexact Hpts_back
  isplitr; · ipureintro; exact hres
  isplitr; · iexact Hv2
  iapply (listSep_split_at _ pref suff (l, (ptr, (val, caller_ty)))).mpr
  isplitr [Hrest]
  · iexists id, sz, al, callee_ty; isplitr; · ipureintro; exact ⟨hl_ptr, hl_fty, hcompat, hprov, hpos, hal, hlay⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hpts_orig
  · iexact Hrest

private theorem iwp_evalValueMap_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {Ms : CoPset} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      WPi (embedLangStep tid (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  dsimp only [SpecList.mapStateM]; rw [embedLangStep_pure]; iintro H; iapply wpi_pure; iexact H

private theorem iwp_evalValueMap_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    {Ms : CoPset} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T)) (e : ValueExpr) (es : List ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    WPi (embedLangStep tid (th.evalValueLang env e).run) @> langH T SpawnOblig NoErrPost; Ms
      {{ fun (v, th1) =>
        WPi (embedLangStep tid (SpecList.mapStateM es th1 fun arg t => t.evalValueLang env arg).run) @>
          langH T SpawnOblig NoErrPost; Ms {{ fun (vs, th2) => Φ (v :: vs, th2) }} }} ⊢
      WPi (embedLangStep tid (SpecList.mapStateM (e :: es) th fun arg t => t.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; Ms {{ Φ }} := by
  have hcons : SpecList.mapStateM (e :: es) th (fun arg t => t.evalValueLang env arg) = (do
      let (b, s1) ← th.evalValueLang env e
      let (bs, s2) ← SpecList.mapStateM es s1 fun arg t => t.evalValueLang env arg; Pure.pure (b :: bs, s2)) := rfl
  rw [hcons]; iintro H1
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms); iapply wpi_wand $$ H1; iintro %res1 H2; rcases res1 with ⟨v, th1⟩
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms); iapply wpi_wand $$ H2; iintro %res2 HΦ; rcases res2 with ⟨vs, th2⟩
  rw [embedLangStep_pure]; iapply wpi_pure; iexact HΦ

/-- Load a 1-arg list `[.Load (.Local ptrLoc)]` from `frame_args_pts`. -/
theorem iwp_evalArgLoad_1 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc : LocalName) (ptrTy argPtrTy : Ty) (p0 : ThinPointer (BasicProvenance Unit))
    (argPtrVal : Value (BasicProvenance Unit))
    (hargs_eq : fr.func.args = [ptrLoc]) (hfty : fr.func.locals.get ptrLoc = some ptrTy)
    (hwf : ptrTy.Wf T env.prog) (hno : ptrTy.hasNoSafePtrs = true) (hcast : argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    frame_args_pts T env fr fr.func.args [p0] [(argPtrVal, argPtrTy)] ⊢
      WPi (embedLangStep tid (SpecList.mapStateM [.Load (.Local ptrLoc)] th fun arg th => th.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ([(argPtrVal, ptrTy)], th)⌝ ∗ val_valid T env argPtrVal ptrTy ∗
          frame_args_pts T env fr fr.func.args [p0] [(argPtrVal, argPtrTy)] }} := by
  intro th; unfold frame_args_pts; rw [hargs_eq]
  have hsplit : [ptrLoc].zip ([p0].zip [(argPtrVal, argPtrTy)]) = [] ++ (ptrLoc, (p0, (argPtrVal, argPtrTy))) :: [] := rfl
  rw [hsplit]; iintro Hargs
  iapply (iwp_evalValueMap_cons SpawnOblig TermPost tid env th (.Load (.Local ptrLoc)) [])
  ihave Hld := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [] [] ptrLoc p0 argPtrVal argPtrTy ptrTy hfty hwf hno hcast $$ Hargs
  iapply wpi_wand $$ Hld; iintro %res ⟨%hres, #Hv, Hargs'⟩; rcases res with ⟨v, th1⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
  iapply (iwp_evalValueMap_nil SpawnOblig NoErrPost tid env th)
  isplitr; · ipureintro; rfl
  isplitr; · iexact Hv
  iexact Hargs'

/-- Load a 2-arg list `[.Load (.Local ptrLoc), .Load (.Local valLoc)]` from `frame_args_pts`. -/
theorem iwp_evalArgLoad_2 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc valLoc : LocalName) (ptrTy valTy argPtrTy argValTy : Ty) (p0 p1 : ThinPointer (BasicProvenance Unit))
    (argPtrVal argVal : Value (BasicProvenance Unit))
    (hargs_eq : fr.func.args = [ptrLoc, valLoc]) (hfty0 : fr.func.locals.get ptrLoc = some ptrTy)
    (hfty1 : fr.func.locals.get valLoc = some valTy) (hwf0 : ptrTy.Wf T env.prog) (hno0 : ptrTy.hasNoSafePtrs = true)
    (hwf1 : valTy.Wf T env.prog) (hno1 : valTy.hasNoSafePtrs = true)
    (hcast0 : argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) (hcast1 : argValTy = valTy ∨ IsAbiThinTarget valTy) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    frame_args_pts T env fr fr.func.args [p0, p1] [(argPtrVal, argPtrTy), (argVal, argValTy)] ⊢
      WPi (embedLangStep tid (SpecList.mapStateM [.Load (.Local ptrLoc), .Load (.Local valLoc)] th
        fun arg th => th.evalValueLang env arg).run) @> langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ([(argPtrVal, ptrTy), (argVal, valTy)], th)⌝ ∗
          val_valid T env argPtrVal ptrTy ∗ val_valid T env argVal valTy ∗
          frame_args_pts T env fr fr.func.args [p0, p1] [(argPtrVal, argPtrTy), (argVal, argValTy)] }} := by
  intro th; unfold frame_args_pts; rw [hargs_eq]
  have hsplit0 : [ptrLoc, valLoc].zip ([p0, p1].zip [(argPtrVal, argPtrTy), (argVal, argValTy)]) =
      [] ++ (ptrLoc, (p0, (argPtrVal, argPtrTy))) :: [(valLoc, (p1, (argVal, argValTy)))] := rfl
  have hsplit1 : [ptrLoc, valLoc].zip ([p0, p1].zip [(argPtrVal, argPtrTy), (argVal, argValTy)]) =
      [(ptrLoc, (p0, (argPtrVal, argPtrTy)))] ++ (valLoc, (p1, (argVal, argValTy))) :: [] := rfl
  rw [hsplit0]; iintro Hargs
  iapply (iwp_evalValueMap_cons SpawnOblig TermPost tid env th (.Load (.Local ptrLoc)) [.Load (.Local valLoc)])
  ihave Hld0 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [] [(valLoc, (p1, (argVal, argValTy)))] ptrLoc p0 argPtrVal argPtrTy ptrTy hfty0 hwf0 hno0 hcast0 $$ Hargs
  iapply wpi_wand $$ Hld0; iintro %res0 ⟨%hres0, #Hv0, Hargs1⟩
  rcases res0 with ⟨v0, th1⟩; rcases Prod.mk.inj hres0 with ⟨hvt0, hth1⟩; subst hvt0 hth1
  iapply (iwp_evalValueMap_cons SpawnOblig NoErrPost tid env th (.Load (.Local valLoc)) [])
  ihave Hld1 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [(ptrLoc, (p0, (argPtrVal, argPtrTy)))] [] valLoc p1 argVal argValTy valTy hfty1 hwf1 hno1 hcast1 $$ [Hargs1]
  · rw [← hsplit0, hsplit1]; iexact Hargs1
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, #Hv1, Hargs2⟩
  rcases res1 with ⟨v1, th2⟩; rcases Prod.mk.inj hres1 with ⟨hvt1, hth2⟩; subst hvt1 hth2
  iapply (iwp_evalValueMap_nil SpawnOblig NoErrPost tid env th)
  isplitr; · ipureintro; rfl
  isplitr; · iexact Hv0
  isplitr; · iexact Hv1
  rw [← hsplit0, hsplit1]; iexact Hargs2

/-- Load a 3-arg list `[.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)]`
    from `frame_args_pts`. -/
theorem iwp_evalArgLoad_3 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc oldLoc newLoc : LocalName) (ptrTy valTy argPtrTy argOldTy argNewTy : Ty)
    (p0 p1 p2 : ThinPointer (BasicProvenance Unit)) (argPtrVal argOldVal argNewVal : Value (BasicProvenance Unit))
    (hargs_eq : fr.func.args = [ptrLoc, oldLoc, newLoc]) (hfty0 : fr.func.locals.get ptrLoc = some ptrTy)
    (hfty1 : fr.func.locals.get oldLoc = some valTy) (hfty2 : fr.func.locals.get newLoc = some valTy)
    (hwf0 : ptrTy.Wf T env.prog) (hno0 : ptrTy.hasNoSafePtrs = true)
    (hwf1 : valTy.Wf T env.prog) (hno1 : valTy.hasNoSafePtrs = true)
    (hcast0 : argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) (hcast1 : argOldTy = valTy ∨ IsAbiThinTarget valTy)
    (hcast2 : argNewTy = valTy ∨ IsAbiThinTarget valTy) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    frame_args_pts T env fr fr.func.args [p0, p1, p2]
        [(argPtrVal, argPtrTy), (argOldVal, argOldTy), (argNewVal, argNewTy)] ⊢
      WPi (embedLangStep tid (SpecList.mapStateM [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)] th
        fun arg th => th.evalValueLang env arg).run) @> langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ([(argPtrVal, ptrTy), (argOldVal, valTy), (argNewVal, valTy)], th)⌝ ∗
          val_valid T env argPtrVal ptrTy ∗ val_valid T env argOldVal valTy ∗ val_valid T env argNewVal valTy ∗
          frame_args_pts T env fr fr.func.args [p0, p1, p2]
            [(argPtrVal, argPtrTy), (argOldVal, argOldTy), (argNewVal, argNewTy)] }} := by
  intro th; unfold frame_args_pts; rw [hargs_eq]
  have hsplit0 : [ptrLoc, oldLoc, newLoc].zip ([p0, p1, p2].zip
      [(argPtrVal, argPtrTy), (argOldVal, argOldTy), (argNewVal, argNewTy)]) =
      [] ++ (ptrLoc, (p0, (argPtrVal, argPtrTy))) ::
        [(oldLoc, (p1, (argOldVal, argOldTy))), (newLoc, (p2, (argNewVal, argNewTy)))] := rfl
  have hsplit1 : [ptrLoc, oldLoc, newLoc].zip ([p0, p1, p2].zip
      [(argPtrVal, argPtrTy), (argOldVal, argOldTy), (argNewVal, argNewTy)]) =
      [(ptrLoc, (p0, (argPtrVal, argPtrTy)))] ++ (oldLoc, (p1, (argOldVal, argOldTy))) ::
        [(newLoc, (p2, (argNewVal, argNewTy)))] := rfl
  have hsplit2 : [ptrLoc, oldLoc, newLoc].zip ([p0, p1, p2].zip
      [(argPtrVal, argPtrTy), (argOldVal, argOldTy), (argNewVal, argNewTy)]) =
      [(ptrLoc, (p0, (argPtrVal, argPtrTy))), (oldLoc, (p1, (argOldVal, argOldTy)))] ++
        (newLoc, (p2, (argNewVal, argNewTy))) :: [] := rfl
  rw [hsplit0]; iintro Hargs
  iapply (iwp_evalValueMap_cons SpawnOblig TermPost tid env th (.Load (.Local ptrLoc))
    [.Load (.Local oldLoc), .Load (.Local newLoc)])
  ihave Hld0 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [] [(oldLoc, (p1, (argOldVal, argOldTy))), (newLoc, (p2, (argNewVal, argNewTy)))]
    ptrLoc p0 argPtrVal argPtrTy ptrTy hfty0 hwf0 hno0 hcast0 $$ Hargs
  iapply wpi_wand $$ Hld0; iintro %res0 ⟨%hres0, #Hv0, Hargs1⟩
  rcases res0 with ⟨v0, th1⟩; rcases Prod.mk.inj hres0 with ⟨hvt0, hth1⟩; subst hvt0 hth1
  iapply (iwp_evalValueMap_cons SpawnOblig NoErrPost tid env th (.Load (.Local oldLoc)) [.Load (.Local newLoc)])
  ihave Hld1 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [(ptrLoc, (p0, (argPtrVal, argPtrTy)))] [(newLoc, (p2, (argNewVal, argNewTy)))]
    oldLoc p1 argOldVal argOldTy valTy hfty1 hwf1 hno1 hcast1 $$ [Hargs1]
  · rw [← hsplit0, hsplit1]; iexact Hargs1
  iapply wpi_wand $$ Hld1; iintro %res1 ⟨%hres1, #Hv1, Hargs2⟩
  rcases res1 with ⟨v1, th2⟩; rcases Prod.mk.inj hres1 with ⟨hvt1, hth2⟩; subst hvt1 hth2
  iapply (iwp_evalValueMap_cons SpawnOblig NoErrPost tid env th (.Load (.Local newLoc)) [])
  ihave Hld2 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [(ptrLoc, (p0, (argPtrVal, argPtrTy))), (oldLoc, (p1, (argOldVal, argOldTy)))] []
    newLoc p2 argNewVal argNewTy valTy hfty2 hwf1 hno1 hcast2 $$ [Hargs2]
  · rw [← hsplit1, hsplit2]; iexact Hargs2
  iapply wpi_wand $$ Hld2; iintro %res2 ⟨%hres2, #Hv2, Hargs3⟩
  rcases res2 with ⟨v2, th3⟩; rcases Prod.mk.inj hres2 with ⟨hvt2, hth3⟩; subst hvt2 hth3
  iapply (iwp_evalValueMap_nil SpawnOblig NoErrPost tid env th)
  isplitr; · ipureintro; rfl
  isplitr; · iexact Hv0
  isplitr; · iexact Hv1
  isplitr; · iexact Hv2
  rw [← hsplit0, hsplit2]; iexact Hargs3

/-- Strengthen pre / weaken post for any `fn_spec`. -/
theorem fn_spec_of_mono {T : Type} [Target T] {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (func : Function)
    (P1 P2 : SpecList (Value (BasicProvenance Unit) × Ty) → IProp GF)
    (Q1 Q2 : Value (BasicProvenance Unit) → IProp GF)
    (hspec : ⊢ fn_spec env TermPost func P1 Q1)
    (hpre : ∀ args, P2 args ⊢ P1 args) (hpost : ∀ v, Q1 v ⊢ Q2 v) :
    ⊢ fn_spec env TermPost func P2 Q2 := by
  ihave #H := hspec; unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
    %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty Hmeta HP2 Hret Hargs Hcret Hcont
  ihave HP1 := hpre args $$ HP2
  iapply H $$ Hmeta HP1 Hret Hargs Hcret [Hcont]
  iintro %rv %cth Hjmp HQ1 Hcret'; ihave HQ2 := hpost rv $$ HQ1; iapply Hcont $$ Hjmp HQ2 Hcret'

end ArgLoadHelpers

section AtomicLoadSpecs

private theorem fn_spec_specialOp_atomicLoad_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy retTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock) (ptr : ThinPointer (BasicProvenance Unit))
    {α : Type} (mkVal : α → Value (BasicProvenance Unit)) (OpenPre : IProp GF) (Q : α → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some retTy) (hno_ret : retTy.hasNoSafePtrs = true)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hstep : ∀ tid callers (fr : StackFrame (BasicMem T)) up, fr.func = func →
      let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      OpenPre ⊢ WPi (embedLangStep tid (th0.evalIntrinsicLang env .AtomicLoad
        [(.Ptr (ptr.widen none), ptrTy)] retTy).run) @> langH T (threadWP env TermPost) NoErrPost; ⊤
        {{ res, ⌜res.2 = th0⌝ ∗ ∃ (a : α), ⌜res.1 = mkVal a⌝ ∗ val_valid T env (mkVal a) retTy ∗ Q a }}) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗ OpenPre))
      (fun v => iprop(∃ a, ⌜v = mkVal a⌝ ∗ Q a)) := by
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  refine fn_spec_specialOp_two_block_intrinsic hwide env TermPost func retTy bb1
    valStmts .AtomicLoad [.Load (.Local ptrLoc)] b0 b1 _ _
    hwf_fn hret_ty hno_ret hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term ?_ ?_
  · intro args; iintro ⟨%ap, %⟨hv, hc⟩, Ho⟩
    isplitl [Ho]
    · iexists ap; isplitr
      · ipureintro; exact ⟨hv, hc⟩
      iexact Ho
    · ipureintro; apply hval; intro p hp _
      rw [hargs, hv] at hp; cases hp with | head => exact hc | tail _ h => cases h
  · intro tid callers fr up arg_ptrs args hfunc hnb _ hlen_args hlen_ptrs
    rcases arg_ptrs with _ | ⟨p0, _ | _⟩
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · iintro ⟨⟨%ap, %⟨_, hc⟩, Ho⟩, Hargs⟩; subst args
      have Hld := iwp_evalArgLoad_1 (threadWP env TermPost) NoErrPost tid fr callers up env
        ptrLoc ptrTy ap p0 (.Ptr (ptr.widen none)) (hfunc ▸ hargs) (hfunc ▸ hptr_ty) hwf_ptr hptr_no hc
      rw [← hfunc]; ihave Hld' := Hld $$ Hargs; iapply wpi_wand $$ Hld'
      iintro %res ⟨%hres, #_, Hargs'⟩; rcases res with ⟨evalArgs, th2⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
      ihave Hs := hstep tid callers fr up hfunc $$ Ho
      iapply wpi_wand $$ Hs; iintro %r ⟨%hr2, %a, %hr1, #Hv, Hq⟩
      rcases r with ⟨rv, th3⟩; dsimp only at hr1 hr2; subst hr1 hr2
      isplitr; · (ipureintro; rfl)
      isplitr; · iexact Hv
      isplitl [Hq]
      · iexists a; isplitr; · (ipureintro; rfl)
        iexact Hq
      · iexact Hargs'
    · simp [hargs] at hlen_args hlen_ptrs; omega

/-- Invariant-opening `fn_spec` for `atomic:load` at an integer type `Ty.Int int_ty`. -/
theorem fn_spec_specialOp_atomicLoad_int {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (int_ty : IntType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock) (ptr : ThinPointer (BasicProvenance Unit))
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  refine fn_spec_specialOp_atomicLoad_gen hwide env TermPost func ptrLoc ptrTy (.Int int_ty) bb1 valStmts
    b0 b1 ptr Value.Int _ Q hwf_fn hargs hptr_ty hptr_no hret_ty (by unfold Ty.hasNoSafePtrs; rfl)
    hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval fun tid callers fr up _ => ?_
  iintro ⟨%E, Ho⟩
  iapply (iwp_evalIntrinsic_atomicLoad_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    _ env ptr ptrTy int_ty size tyAlign atomicAlign hlay hab hmax hal _)
  iexists E; imod Ho with ⟨%dq, %ov, Hp, Hc⟩; imodintro
  ihave ⟨#Hv, Hp'⟩ := place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq (.Int ov) (.Int int_ty) $$ Hp
  iexists dq, ov; isplitl [Hp']; · iexact Hp'
  iintro Hp''; ihave Hupd := Hc $$ Hp''; imod Hupd with Hq; imodintro
  isplitr; · (ipureintro; rfl)
  iexists ov; isplitr; · (ipureintro; rfl)
  isplitr; · iexact Hv
  iexact Hq

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicLoad_int`. -/
theorem fn_spec_specialOp_atomicLoad_int_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (int_ty : IntType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (oldVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_int hwide env TermPost func ptrLoc ptrTy int_ty bb1 valStmts b0 b1 ptr size
      tyAlign atomicAlign (fun v => iprop(⌜v = oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · (ipureintro; exact h)
    iexists ⊤; imodintro; iexists dq, oldVal; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · (ipureintro; rfl)
    iexact Hp'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hp'⟩; subst hov; isplitr; · (ipureintro; exact hrv)
    iexact Hp'

/-- Invariant-opening `fn_spec` for `atomic:load` at `Ty.Bool`. -/
theorem fn_spec_specialOp_atomicLoad_bool {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (Q : Bool → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq b,
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool
              ={E, ⊤}=∗ Q b)))
      (fun v => iprop(∃ b, ⌜v = .Bool b⌝ ∗ Q b)) := by
  refine fn_spec_specialOp_atomicLoad_gen hwide env TermPost func ptrLoc ptrTy .Bool bb1 valStmts
    b0 b1 ptr Value.Bool _ Q hwf_fn hargs hptr_ty hptr_no hret_ty (by unfold Ty.hasNoSafePtrs; rfl)
    hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval fun tid callers fr up _ => ?_
  iintro ⟨%E, Ho⟩
  iapply (iwp_evalIntrinsic_atomicLoad_bool_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    _ env ptr ptrTy hmax _)
  iexists E; imod Ho with ⟨%dq, %b, Hp, Hc⟩; imodintro
  ihave ⟨#Hv, Hp'⟩ := place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool $$ Hp
  iexists dq, b; isplitl [Hp']; · iexact Hp'
  iintro Hp''; ihave Hupd := Hc $$ Hp''; imod Hupd with Hq; imodintro
  isplitr; · (ipureintro; rfl)
  iexists b; isplitr; · (ipureintro; rfl)
  isplitr; · iexact Hv
  iexact Hq

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicLoad_bool`. -/
theorem fn_spec_specialOp_atomicLoad_bool_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (b : Bool)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hret_ty : func.locals.get func.ret = some .Bool)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool))
      (fun v => iprop(⌜v = .Bool b⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool)) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_bool hwide env TermPost func ptrLoc ptrTy bb1 valStmts b0 b1 ptr
      (fun v => iprop(⌜v = b⌝ ∗ place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Bool b) .Bool))
      hwf_fn hargs hptr_ty hptr_no hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax) ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · (ipureintro; exact h)
    iexists ⊤; imodintro; iexists dq, b; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · (ipureintro; rfl)
    iexact Hp'
  · intro v; iintro ⟨%bv, %hrv, %hbv, Hp'⟩; subst hbv; isplitr; · (ipureintro; exact hrv)
    iexact Hp'

/-- Invariant-opening `fn_spec` for `atomic:load` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem fn_spec_specialOp_atomicLoad_ptr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (pt : PtrType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (Q : ThinPointer (BasicProvenance Unit) → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hret_ty : func.locals.get func.ret = some (.Ptr pt))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq valPtr,
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q valPtr)))
      (fun v => iprop(∃ valPtr, ⌜v = .Ptr (valPtr.widen none)⌝ ∗ Q valPtr)) := by
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  refine fn_spec_specialOp_two_block_intrinsic hwide env TermPost func (.Ptr pt) bb1 valStmts .AtomicLoad
    [.Load (.Local ptrLoc)] b0 b1 _ _ hwf_fn hret_ty (by unfold Ty.hasNoSafePtrs; simp [hsafe])
    hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term ?_ ?_
  · intro args; iintro ⟨%ap, %⟨hv, hc⟩, Ho⟩
    isplitl [Ho]
    · iexists ap; isplitr
      · ipureintro; exact ⟨hv, hc⟩
      iexact Ho
    · ipureintro; apply hval; intro p hp _
      rw [hargs, hv] at hp; cases hp with | head => exact hc | tail _ h => cases h
  · intro tid callers fr up arg_ptrs args hfunc hnb _ hlen_args hlen_ptrs
    rcases arg_ptrs with _ | ⟨p0, _ | _⟩
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · iintro ⟨⟨%ap, %⟨_, hc⟩, Ho⟩, Hargs⟩; subst args
      have Hld := iwp_evalArgLoad_1 (threadWP env TermPost) NoErrPost tid fr callers up env
        ptrLoc ptrTy ap p0 (.Ptr (ptr.widen none)) (hfunc ▸ hargs) (hfunc ▸ hptr_ty) hwf_ptr hptr_no hc
      rw [← hfunc]; ihave Hld' := Hld $$ Hargs; iapply wpi_wand $$ Hld'
      iintro %res ⟨%hres, #_, Hargs'⟩; rcases res with ⟨evalArgs, th2⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
      iapply (iwp_evalIntrinsic_atomicLoad_ptr_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
        env ptr ptrTy pt atomicAlign hmeta hsafe hab hmax hal _)
      icases Ho with ⟨%E, Ho⟩; iexists E; imod Ho with ⟨%dq, %vp, Hp, Hc⟩; imodintro
      ihave ⟨#Hv, Hp'⟩ := place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq
        (.Ptr (vp.widen none)) (.Ptr pt) $$ Hp
      iexists dq, vp; isplitl [Hp']; · iexact Hp'
      iintro Hp''; ihave Hupd := Hc $$ Hp''; imod Hupd with Hq; imodintro
      isplitr; · (ipureintro; rfl)
      isplitr; · iexact Hv
      isplitl [Hq]
      · iexists vp; isplitr; · (ipureintro; rfl)
        iexact Hq
      · iexact Hargs'
    · simp [hargs] at hlen_args hlen_ptrs; omega

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicLoad_ptr`. -/
theorem fn_spec_specialOp_atomicLoad_ptr_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc : LocalName) (ptrTy : Ty) (pt : PtrType) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr valPtr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hret_ty : func.locals.get func.ret = some (.Ptr pt))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args, p.1 = ptrLoc →
      p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) → ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy)] ∧ (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy)⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)))
      (fun v => iprop(⌜v = .Ptr (valPtr.widen none)⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicLoad_ptr hwide env TermPost func ptrLoc ptrTy pt bb1 valStmts b0 b1 ptr atomicAlign
      (fun vp => iprop(⌜vp = valPtr⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Ptr (valPtr.widen none)) (.Ptr pt)))
      hwf_fn hargs hptr_ty hptr_no hmeta hsafe hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term
      hval hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %h, Hp⟩; iexists ap; isplitr; · (ipureintro; exact h)
    iexists ⊤; imodintro; iexists dq, valPtr; isplitl [Hp]; · iexact Hp
    iintro Hp'; imodintro; isplitr; · (ipureintro; rfl)
    iexact Hp'
  · intro v; iintro ⟨%vp, %hrv, %hvp, Hp'⟩; subst hvp; isplitr; · (ipureintro; exact hrv)
    iexact Hp'

end AtomicLoadSpecs

section AtomicStoreSpecs

private theorem unit_val_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) : ⊢ (val_valid T env unitValue unitTy : IProp GF) := by
  unfold unitTy unitValue val_valid tuple_fields_valid
  isplitr; · (ipureintro; rfl)
  itrivial

private theorem val_valid_int_elim {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (v : Int) (it : IntType) :
    val_valid T env (.Int v) (.Int it) ⊢ (⌜it.canRepresent v = true⌝ : IProp GF) := by
  unfold val_valid; iintro %h; ipureintro; exact h

private theorem val_valid_ptr_elim {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (p : ThinPointer (BasicProvenance Unit)) (pt : PtrType) :
    val_valid T env (.Ptr (p.widen none)) (.Ptr pt) ⊢ (ptr_valid T env (p.widen none) pt : IProp GF) := by
  unfold val_valid; iintro H; iexact H

private theorem val_valid_2args_cast {l0 l1 : LocalName} {t0 t1 c0 c1 : Ty}
    {v0 v1 : Value (BasicProvenance Unit)} (hnodup : ([l0, l1] : List LocalName).Nodup)
    (hc0 : c0 = t0 ∨ IsAbiThinTarget t0) (hc1 : c1 = t1 ∨ IsAbiThinTarget t1) :
    ∀ p ∈ ([l0, l1] : List LocalName).zip [(v0, c0), (v1, c1)],
      (p.1 = l0 → p.2.2 = t0 ∨ IsAbiThinTarget t0) ∧
      (p.1 = l1 → p.2.2 = t1 ∨ IsAbiThinTarget t1) := by
  have hne : l0 ≠ l1 := by
    rw [List.nodup_cons] at hnodup
    intro heq; subst heq; exact hnodup.1 (by simp)
  intro p hp
  cases hp with
  | head => exact ⟨fun _ => hc0, fun h => absurd h hne⟩
  | tail _ hp2 => cases hp2 with
    | head => exact ⟨fun h => absurd h.symm hne, fun _ => hc1⟩
    | tail _ h => cases h

private theorem fn_spec_specialOp_atomicStore_gen {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy valTy retTy : Ty) (bb1 : BbName)
    (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (storeVal : Value (BasicProvenance Unit))
    (OpenPre Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some valTy) (hval_no : valTy.hasNoSafePtrs = true)
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = []) (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = valTy ∨ IsAbiThinTarget valTy)) →
      ValidatableSpecialArgs func valStmts args)
    (hstep : ∀ tid callers (fr : StackFrame (BasicMem T)) up, fr.func = func →
      let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      val_valid T env storeVal valTy ∗ OpenPre ⊢
        WPi (embedLangStep tid (th0.evalIntrinsicLang env .AtomicStore
          [(.Ptr (ptr.widen none), ptrTy), (storeVal, valTy)] unitTy).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ⌜res = (unitValue, th0)⌝ ∗ Q }}) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (storeVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = valTy ∨ IsAbiThinTarget valTy)⌝ ∗ OpenPre))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  subst retTy
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  have hwf_val : valTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hval_ty).1
  have hnodup : ([ptrLoc, valLoc] : List LocalName).Nodup := by
    rw [← hargs]; exact (Function.wf_args_nodup_and_ret hwf_fn).1
  refine fn_spec_specialOp_two_block_intrinsic hwide env TermPost func unitTy bb1
    valStmts .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] b0 b1 _ _
    hwf_fn hret_ty (by unfold unitTy Ty.hasNoSafePtrs Ty.hasNoSafePtrsFields; rfl)
    hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term ?_ ?_
  · intro args; iintro ⟨%ap, %av, %⟨hv, hc0, hc1⟩, Ho⟩
    isplitl [Ho]
    · iexists ap, av; isplitr
      · ipureintro; exact ⟨hv, hc0, hc1⟩
      iexact Ho
    · ipureintro; apply hval; rw [hargs, hv]; exact val_valid_2args_cast hnodup hc0 hc1
  · intro tid callers fr up arg_ptrs args hfunc hnb _ hlen_args hlen_ptrs
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · iintro ⟨⟨%ap, %av, %⟨_, hc0, hc1⟩, Ho⟩, Hargs⟩; subst args
      have Hld := iwp_evalArgLoad_2 (threadWP env TermPost) NoErrPost tid fr callers up env
        ptrLoc valLoc ptrTy valTy ap av p0 p1 (.Ptr (ptr.widen none)) storeVal
        (hfunc ▸ hargs) (hfunc ▸ hptr_ty) (hfunc ▸ hval_ty) hwf_ptr hptr_no hwf_val hval_no hc0 hc1
      rw [← hfunc]; ihave Hld' := Hld $$ Hargs; iapply wpi_wand $$ Hld'
      iintro %res ⟨%hres, #_, #Hv_val, Hargs'⟩; rcases res with ⟨evalArgs, th2⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
      ihave Hs := hstep tid callers fr up hfunc $$ [Ho]
      · isplitr; · iexact Hv_val
        iexact Ho
      iapply wpi_wand $$ Hs; iintro %r ⟨%hr, Hq⟩; rcases r with ⟨rv, th3⟩; rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
      isplitr; · (ipureintro; rfl)
      isplitr; · iapply (unit_val_valid env)
      isplitl [Hq]
      · isplitr; · (ipureintro; rfl)
        iexact Hq
      · iexact Hargs'
    · simp [hargs] at hlen_args hlen_ptrs; omega

/-- Invariant-opening `fn_spec` for `atomic:store` at an integer type `Ty.Int int_ty`. -/
theorem fn_spec_specialOp_atomicStore_int {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (val : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int val, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty)
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  let OpenPre : IProp GF := iprop(∃ (E : CoPset), |={⊤, E}=> ∃ oldVal,
    place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty) ∗
    (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty) ={E, ⊤}=∗ Q))
  refine fn_spec_specialOp_atomicStore_gen hwide env TermPost func ptrLoc valLoc ptrTy (.Int int_ty) retTy
    bb1 valStmts b0 b1 ptr (.Int val) OpenPre Q hwf_fn hargs hptr_ty hptr_no hval_ty
    (by unfold Ty.hasNoSafePtrs; rfl) hret_unit hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval
    fun tid callers fr up _ => ?_
  iintro ⟨#Hv, ⟨%E, Ho⟩⟩; ihave %hrep := val_valid_int_elim env val int_ty $$ Hv
  iapply (iwp_evalIntrinsic_atomicStore_int_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    _ env ptr ptrTy val int_ty size tyAlign atomicAlign hlay hab hmax hal hrep _)
  iexists E; imod Ho with ⟨%ov, Hp, Hc⟩; imodintro; iexists ov; isplitl [Hp]; · iexact Hp
  iintro Hp'; ihave Hupd := Hc $$ Hp'; imod Hupd with Hq; imodintro; isplitr; · (ipureintro; rfl)
  iexact Hq

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicStore_int`. -/
theorem fn_spec_specialOp_atomicStore_int_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit)) (val : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int val, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Int int_ty)))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_int hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      retTy bb1 valStmts b0 b1 ptr val size tyAlign atomicAlign
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int val) (.Int int_ty))
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · (ipureintro; exact h)
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

/-- Invariant-opening `fn_spec` for `atomic:store` at `Ty.Bool`. -/
theorem fn_spec_specialOp_atomicStore_bool {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (b : Bool) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some .Bool)
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Bool ∨ IsAbiThinTarget .Bool)) →
      ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Bool b, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Bool ∨ IsAbiThinTarget .Bool)⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  let OpenPre : IProp GF := iprop(∃ (E : CoPset), |={⊤, E}=> ∃ oldVal,
    place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool ∗
    (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool ={E, ⊤}=∗ Q))
  refine fn_spec_specialOp_atomicStore_gen hwide env TermPost func ptrLoc valLoc ptrTy .Bool retTy
    bb1 valStmts b0 b1 ptr (.Bool b) OpenPre Q hwf_fn hargs hptr_ty hptr_no hval_ty
    (by unfold Ty.hasNoSafePtrs; rfl) hret_unit hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval
    fun tid callers fr up _ => ?_
  iintro ⟨#_, ⟨%E, Ho⟩⟩
  iapply (iwp_evalIntrinsic_atomicStore_bool_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    _ env ptr ptrTy b hmax _)
  iexists E; imod Ho with ⟨%ov, Hp, Hc⟩; imodintro; iexists ov; isplitl [Hp]; · iexact Hp
  iintro Hp'; ihave Hupd := Hc $$ Hp'; imod Hupd with Hq; imodintro; isplitr; · (ipureintro; rfl)
  iexact Hq

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicStore_bool`. -/
theorem fn_spec_specialOp_atomicStore_bool_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit)) (b : Bool)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some .Bool)
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Bool ∨ IsAbiThinTarget .Bool)) →
      ValidatableSpecialArgs func valStmts args)
    (hmax : ¬ (Size.fromBytesConst 1 > Target.maxAtomicSize T)) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Bool b, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Bool ∨ IsAbiThinTarget .Bool)⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal .Bool))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool)) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_bool hwide env TermPost func ptrLoc valLoc ptrTy
      retTy bb1 valStmts b0 b1 ptr b
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Bool b) .Bool)
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hmax) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · (ipureintro; exact h)
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

/-- Invariant-opening `fn_spec` for `atomic:store` at any thin non-safe pointer `Ty.Ptr pt`. -/
theorem fn_spec_specialOp_atomicStore_ptr {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (pt : PtrType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align) (Q : IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hval_ty : func.locals.get valLoc = some (.Ptr pt))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))) →
      ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Ptr (valPtr.widen none), argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal,
            place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
              ={E, ⊤}=∗ Q)))
      (fun v => iprop(⌜v = unitValue⌝ ∗ Q)) := by
  let OpenPre : IProp GF := iprop(∃ (E : CoPset), |={⊤, E}=> ∃ oldVal,
    place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt) ∗
    (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt)
      ={E, ⊤}=∗ Q))
  refine fn_spec_specialOp_atomicStore_gen hwide env TermPost func ptrLoc valLoc ptrTy (.Ptr pt) retTy
    bb1 valStmts b0 b1 ptr (.Ptr (valPtr.widen none)) OpenPre Q hwf_fn hargs hptr_ty hptr_no hval_ty
    (by unfold Ty.hasNoSafePtrs; simp [hsafe]) hret_unit hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval
    fun tid callers fr up _ => ?_
  iintro ⟨#Hv, ⟨%E, Ho⟩⟩
  iapply (iwp_evalIntrinsic_atomicStore_ptr_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    _ env ptr ptrTy valPtr pt atomicAlign hmeta hab hmax hal _)
  isplitr; · (iapply (val_valid_ptr_elim env valPtr pt); iexact Hv)
  iexists E; imod Ho with ⟨%ov, Hp, Hc⟩; imodintro; iexists ov; isplitl [Hp]; · iexact Hp
  iintro Hp'; ihave Hupd := Hc $$ Hp'; imod Hupd with Hq; imodintro; isplitr; · (ipureintro; rfl)
  iexact Hq

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicStore_ptr`. -/
theorem fn_spec_specialOp_atomicStore_ptr_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (pt : PtrType)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal : Value (BasicProvenance Unit))
    (valPtr : ThinPointer (BasicProvenance Unit)) (atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hmeta : pt.metaKind = .None) (hsafe : pt.safePointee = none)
    (hval_ty : func.locals.get valLoc = some (.Ptr pt))
    (hret_unit : retTy = unitTy) (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))) →
      ValidatableSpecialArgs func valStmts args)
    (hab : Align.fromBytes (Target.ptrSize T).bytes = some atomicAlign)
    (hmax : ¬ (Target.ptrSize T > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Ptr (valPtr.widen none), argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Ptr pt ∨ IsAbiThinTarget (.Ptr pt))⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) oldVal (.Ptr pt)))
      (fun v => iprop(⌜v = unitValue⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicStore_ptr hwide env TermPost func ptrLoc valLoc ptrTy pt
      retTy bb1 valStmts b0 b1 ptr valPtr atomicAlign
      (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Ptr (valPtr.widen none)) (.Ptr pt))
      hwf_fn hargs hptr_ty hptr_no hmeta hsafe hval_ty hret_unit hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hab hmax hal) ?_ (fun _ => .rfl)
  intro args; iintro ⟨%ap, %av, %h, Hpts⟩
  iexists ap, av; isplitr; · (ipureintro; exact h)
  iexists ⊤; imodintro; iexists oldVal; isplitl [Hpts]; · iexact Hpts
  iintro Hpts'; imodintro; iexact Hpts'

end AtomicStoreSpecs

section AtomicFetchAndOpSpecs

/-- Invariant-opening `fn_spec` for `atomic:xadd` / `atomic:xsub` (`AtomicFetchAndOp op`). -/
theorem fn_spec_specialOp_atomicFetchAndOp {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (op : IntBinOp) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp op) [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ oldVal newVal,
            ⌜GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal) ∧
              int_ty.canRepresent newVal = true⌝ ∗
            place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  have hwf_val : (Ty.Int int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hval_ty).1
  have hno_val : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  have hnodup : ([ptrLoc, valLoc] : List LocalName).Nodup := by
    rw [← hargs]; exact (Function.wf_args_nodup_and_ret hwf_fn).1
  refine fn_spec_specialOp_two_block_intrinsic hwide env TermPost func (.Int int_ty) bb1
    valStmts (.AtomicFetchAndOp op) [.Load (.Local ptrLoc), .Load (.Local valLoc)] b0 b1 _ _
    hwf_fn hret_ty hno_val hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term ?_ ?_
  · intro args; iintro ⟨%ap, %av, %⟨hargs_v, hc0, hc1⟩, Hopen⟩
    isplitl [Hopen]
    · iexists ap, av; isplitr; · (ipureintro; exact ⟨hargs_v, hc0, hc1⟩)
      iexact Hopen
    · ipureintro; apply hval; rw [hargs, hargs_v]; exact val_valid_2args_cast hnodup hc0 hc1
  · intro tid callers fr up arg_ptrs args hfunc hnb _ hlen_args hlen_ptrs
    rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · simp [hargs] at hlen_args hlen_ptrs; omega
    · iintro ⟨⟨%ap, %av, %⟨hargs_v, hc0, hc1⟩, Hopen⟩, Hargs⟩; subst args
      have hfty0 : fr.func.locals.get ptrLoc = some ptrTy := by rw [hfunc]; exact hptr_ty
      have hfty1 : fr.func.locals.get valLoc = some (.Int int_ty) := by rw [hfunc]; exact hval_ty
      have hargs_fr : fr.func.args = [ptrLoc, valLoc] := by rw [hfunc]; exact hargs
      have Hld := iwp_evalArgLoad_2 (threadWP env TermPost) NoErrPost tid fr callers up env
        ptrLoc valLoc ptrTy (.Int int_ty) ap av p0 p1 (.Ptr (ptr.widen none)) (.Int deltaVal)
        hargs_fr hfty0 hfty1 hwf_ptr hptr_no hwf_val hno_val hc0 hc1
      rw [← hfunc]; ihave Hld' := Hld $$ Hargs; iapply wpi_wand $$ Hld'
      iintro %res ⟨%hres, #Hv_ptr, #Hv_val, Hargs'⟩
      rcases res with ⟨evalArgs, th2⟩; rcases Prod.mk.inj hres with ⟨rfl, rfl⟩
      let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
      iapply (iwp_evalIntrinsic_atomicFetchAndOp_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        th0 env op ptr ptrTy int_ty deltaVal size tyAlign atomicAlign hlay hab hmax hal _)
      icases Hopen with ⟨%E, Hopen⟩; iexists E
      imod Hopen with ⟨%oldVal, %newVal, %hneval, Hpts, Hclose⟩; imodintro
      ihave ⟨#Hv_old, Hpts'⟩ :=
        place_pts_val_valid env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty) $$ Hpts
      iexists oldVal, newVal; isplitr; · ipureintro; exact hneval
      isplitl [Hpts']; · iexact Hpts'
      iintro Hpts''; ihave Hupd := Hclose $$ Hpts''; imod Hupd with Hq; imodintro
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hv_old
      isplitl [Hq]
      · iexists oldVal; isplitr; · (ipureintro; rfl)
        iexact Hq
      · iexact Hargs'
    · simp [hargs] at hlen_args hlen_ptrs; omega

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicFetchAndOp`. -/
theorem fn_spec_specialOp_atomicFetchAndOp_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc : LocalName) (ptrTy : Ty) (int_ty : IntType)
    (op : IntBinOp) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal deltaVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hblk0 : func.blocks.get func.start = some b0) (hb0_stmts : b0.statements = valStmts)
    (hb0_term : b0.terminator =
      .Intrinsic (.AtomicFetchAndOp op) [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local func.ret) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1) (hb1_stmts : b1.statements = [])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true)
    (heval : GlobalEnv.evalIntBinOp op oldVal deltaVal int_ty = .ret (.ok newVal))
    (hnew_rep : int_ty.canRepresent newVal = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicFetchAndOp hwide env TermPost func ptrLoc valLoc ptrTy int_ty
      op bb1 valStmts b0 b1 ptr deltaVal size tyAlign atomicAlign
      (fun ov => iprop(⌜ov = oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int newVal) (.Int int_ty)))
      hwf_fn hargs hptr_ty hptr_no hval_ty hret_ty
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Hpts⟩
    iexists ap, av; isplitr; · (ipureintro; exact h)
    iexists ⊤; imodintro; iexists oldVal, newVal
    isplitr; · (ipureintro; exact ⟨heval, hnew_rep⟩)
    isplitl [Hpts]; · iexact Hpts
    iintro Hpts'; imodintro; isplitr; · (ipureintro; rfl)
    iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov; isplitr; · (ipureintro; exact hrv)
    iexact Hpts'

end AtomicFetchAndOpSpecs

/-! ## Section 4: Multi-Block Atomic SpecialOps (CompareExchange & CAS Loop) -/

section TempLocalHelpers

private theorem listSep_mono_mem {α : Type} {GF : BundledGFunctors}
    (P Q : α → IProp GF) (xs : List α) (h : ∀ x ∈ xs, P x ⊢ Q x) :
    listSep P xs ⊢ listSep Q xs := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    unfold listSep
    iintro ⟨Hp, Hxs⟩
    isplitl [Hp]; · iapply (h x (by simp)); iexact Hp
    · iapply (ih (fun y hy => h y (by simp [hy]))); iexact Hxs

private theorem frame_args_pts_locals_congr {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (hf : fr1.func = fr2.func) (hl : ∀ l ∈ arg_locs, fr2.locals.get l = fr1.locals.get l) :
    frame_args_pts T env fr1 arg_locs arg_ptrs args ⊢@{IProp GF}
      frame_args_pts T env fr2 arg_locs arg_ptrs args := by
  unfold frame_args_pts; refine listSep_mono_mem _ _ _ fun entry hentry => ?_
  unfold frame_arg_pts
  iintro ⟨%id, %sz, %al, %cty, ⟨%hloc, %hfty, %hcom, %hpr, %hpo, %hal, %hlay⟩, #Hi, Ha, Hp⟩
  iexists id, sz, al, cty
  isplitr; · (ipureintro; exact ⟨(hl entry.1 (List.of_mem_zip hentry).1).trans hloc, hf ▸ hfty, hcom, hpr, hpo, hal, hlay⟩)
  isplitr; · iexact Hi
  isplitl [Ha]; · iexact Ha
  iexact Hp

private theorem frame_args_pts_insertOnly_fresh {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (k : LocalName) (v : ThinPointer (BasicProvenance Unit))
    (hf : fr1.func = fr2.func) (hl : fr2.locals = fr1.locals.insertOnly k v) (hk : k ∉ arg_locs) :
    frame_args_pts T env fr1 arg_locs arg_ptrs args ⊢@{IProp GF}
      frame_args_pts T env fr2 arg_locs arg_ptrs args :=
  frame_args_pts_locals_congr env fr1 fr2 arg_locs arg_ptrs args hf fun l hl_mem => by
    rw [hl, specMap_get_insertOnly_ne _ (fun heq : k = l => hk (heq.symm ▸ hl_mem)) _]

private theorem frame_args_pts_uninsertOnly_fresh {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (fr1 fr2 : StackFrame (BasicMem T))
    (arg_locs : SpecList LocalName) (arg_ptrs : SpecList (ThinPointer (BasicProvenance Unit)))
    (args : SpecList (Value (BasicProvenance Unit) × Ty))
    (k : LocalName) (v : ThinPointer (BasicProvenance Unit))
    (hf : fr1.func = fr2.func) (hl : fr1.locals = fr2.locals.insertOnly k v) (hk : k ∉ arg_locs) :
    frame_args_pts T env fr1 arg_locs arg_ptrs args ⊢@{IProp GF}
      frame_args_pts T env fr2 arg_locs arg_ptrs args :=
  frame_args_pts_locals_congr env fr1 fr2 arg_locs arg_ptrs args hf fun l hl_mem => by
    rw [hl, specMap_get_insertOnly_ne _ (fun heq : k = l => hk (heq.symm ▸ hl_mem)) _]

private theorem storageLive_place_uninit_with_info {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay_opt : ty.layout? T = some (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ id addr,
          ⌜addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          place_pts_uninit T env
            { ptr := ({ addr := addr, provenance := some (id, ()) } : ThinPointer (BasicProvenance Unit)).widen none,
              aligned := true }
            (.own 1) ty }} := by
  have hlay : ty.layout T = .ret (.Sized size align) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized size align) hlay_opt
  iintro Hemp
  ihave Hsl := iwp_evalStatement_storageLive SpawnOblig TermPost tid (Ms := Ms) self env init frame loc ty size align locals'
    hstack hfty hlay hrem hsz $$ Hemp
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hgt, %hal, %hinb, %hth⟩, #Hinfo, Hfree, Hslice⟩
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hgt, hal, hinb, hth⟩
  isplitr; · iexact Hinfo
  isplitl [Hfree]; · iexact Hfree
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate size.bytesNat .Uninit), id, .Stack, addr, size, align, ⟨0⟩, size, align
  isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
  isplitr; · iexact Hinfo
  iexact Hslice

private theorem storageDead_place_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (aid : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Stack ptr.addr size align ∗
      alloc_alive (T := T) aid .Stack size (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  iintro ⟨#Hinfo, Halive, Hu⟩
  unfold place_pts_uninit place_pts_raw
  icases Hu with ⟨%bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', _, %hlay', _, %hlen'⟩, #Hinfo', Hsl⟩
  have hid : id' = aid := by
    have : some (id', ()) = some (aid, ()) := by
      simpa [ThinPointer.widen] using hprov'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  ihave ⟨_, %hba, _, _⟩ :=
    alloc_info_agree aid .Stack kind' ptr.addr ba' size asz' align aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1; have hob : (ob : Int) = 0 := by simpa [Size.bytes, ThinPointer.widen] using hoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hsz : sz' = size := by
    rw [hlay] at hlay'; exact (LayoutStrategy.Sized.inj (ITree.ret.inj hlay')).1.symm
  subst sz'
  iapply (iwp_evalStatement_storageDead SpawnOblig TermPost tid self env init frame loc ty size align ptr
    locals' aid bs hstack hfty hlay hrem hprov hlen')
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hsl

private theorem storageDead_place {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (id : AllocId) (v : Value (BasicProvenance Unit))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := T) id .Stack ptr.addr size align ∗
      alloc_alive (T := T) id .Stack size (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) v ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageDead loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ⌜th = { self with stack := init ++ [{ frame with locals := locals' }] }⌝ }} := by
  iintro ⟨#Hinfo, Halive, Hpts⟩
  iapply (storageDead_place_uninit SpawnOblig TermPost tid self env init frame loc ty size align ptr
    locals' id hstack hfty hlay hrem hprov)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_to_uninit T env _ (.own 1) v ty) $$ Hpts

private theorem evalRelOp_eq_int (l r : Int) :
    @GlobalEnv.evalRelOp (BasicProvenance Unit) .Eq (compare l r) = (.Bool (decide (r = l)), .Bool) := by
  unfold GlobalEnv.evalRelOp
  by_cases h : r = l
  · subst h; simp [compare, compareOfLessAndEq]
  · have hne : compare l r ≠ .eq := fun hc => h (Int.compare_eq_eq.mp hc).symm
    cases hcmp : compare l r <;> simp_all

private theorem cfg_step_storageLive_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (int_ty : IntType) (psz : Size) (pal : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageLive loc))
    (hfty : fr.func.locals.get loc = some (.Int int_ty))
    (hlay_opt : (Ty.Int int_ty).layout? T = some (.Sized psz pal))
    (hsz : Target.validSize T psz = true) (hnot : ∀ p ∈ fr.locals.entries, p.1 ≠ loc) :
    ▷ (∀ (aid : AllocId) (ptr : ThinPointer (BasicProvenance Unit)),
      ⌜ptr.provenance = some (aid, ())⌝ -∗
      alloc_info (T := T) aid .Stack ptr.addr psz pal -∗
      alloc_alive (T := T) aid .Stack psz (.own 1) -∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int int_ty) -∗
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [{ fr with locals := fr.locals.insertOnly loc ptr, next_stmt := fr.next_stmt + 1 }]
          state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro Hk
  have hfty_m : fr.func.locals.indexAtM loc = .ret (.Int int_ty) := by unfold SpecMap.indexAtM; rw [hfty]; rfl
  have hrem : fr.locals.remove loc = (none, fr.locals) := specMap_remove_not_mem _ _ hnot
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits callers fr up blk (.StorageLive loc) hblk hne hstmt)
  inext
  ihave Hsl := storageLive_place_uninit_with_info (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc (.Int int_ty) psz pal fr.locals rfl hfty_m hlay_opt hrem hsz $$ []
  · itrivial
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%aid, %addr, ⟨_, _, _, %hth⟩, #Hi, Ha, Hu⟩; subst th
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (aid, ()) }
  iexists callers, { fr with locals := fr.locals.insertOnly loc ptr }
  isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ %aid %ptr [] Hi Ha Hu; ipureintro; rfl

private theorem cfg_step_storageDead_int_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (int_ty : IntType) (psz : Size) (pal : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (aid : AllocId)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some (.Int int_ty))
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized psz pal))
    (hrem : fr.locals.remove loc = (some ptr, locals')) (hprov : ptr.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Stack ptr.addr psz pal ∗
      alloc_alive (T := T) aid .Stack psz (.own 1) ∗
      place_pts_uninit T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
      ▷ cfg_region_wp env TermPost tid exits
        { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }]
          state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨#Hi, Ha, Hu, Hk⟩
  have hfty_m : fr.func.locals.indexAtM loc = .ret (.Int int_ty) := by unfold SpecMap.indexAtM; rw [hfty]; rfl
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits callers fr up blk (.StorageDead loc) hblk hne hstmt)
  inext
  ihave Hsd := storageDead_place_uninit (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
    { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
    env callers fr loc (.Int int_ty) psz pal ptr locals' aid rfl hfty_m hlay hrem hprov $$ [Ha Hu]
  · isplitr; · iexact Hi
    isplitl [Ha]; · iexact Ha
    iexact Hu
  iapply wpi_wand $$ Hsd; iintro %th %hth; subst th
  iexists callers, { fr with locals := locals' }
  isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iexact Hk

private theorem cfg_step_storageDead_int {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (loc : LocalName) (int_ty : IntType) (psz : Size) (pal : Align)
    (ptr : ThinPointer (BasicProvenance Unit))
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit))) (aid : AllocId) (v : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.StorageDead loc))
    (hfty : fr.func.locals.get loc = some (.Int int_ty))
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized psz pal))
    (hrem : fr.locals.remove loc = (some ptr, locals')) (hprov : ptr.provenance = some (aid, ())) :
    alloc_info (T := T) aid .Stack ptr.addr psz pal ∗
      alloc_alive (T := T) aid .Stack psz (.own 1) ∗
      place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int v) (.Int int_ty) ∗
      ▷ cfg_region_wp env TermPost tid exits
        { stack := callers ++ [{ fr with locals := locals', next_stmt := fr.next_stmt + 1 }]
          state := .Enabled, unwind_payloads := up } ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  iintro ⟨#Hi, Ha, Hp, Hk⟩
  iapply (cfg_step_storageDead_int_uninit env TermPost tid exits callers fr up blk loc int_ty psz pal
    ptr locals' aid hblk hne hstmt hfty hlay hrem hprov)
  isplitr; · iexact Hi
  isplitl [Ha]; · iexact Ha
  isplitl [Hp]; · iapply (place_pts_to_uninit T env _ (.own 1) (.Int v) (.Int int_ty)) $$ Hp
  iexact Hk

private theorem cfg_step_assign_int_local {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (exits : BbName → Thread (BasicMem T) → IProp GF)
    (callers : SpecList (StackFrame (BasicMem T))) (fr : StackFrame (BasicMem T))
    (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (blk : BasicBlock) (dst src : LocalName) (int_ty : IntType)
    (dstPtr srcPtr : ThinPointer (BasicProvenance Unit)) (v : Int)
    (hblk : fr.func.blocks.get fr.next_block = some blk) (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = .ret (.Assign (.Local dst) (.Load (.Local src))))
    (hfty_dst : fr.func.locals.get dst = some (.Int int_ty))
    (hfty_src : fr.func.locals.get src = some (.Int int_ty))
    (hloc_dst : fr.locals.get dst = some dstPtr) (hloc_src : fr.locals.get src = some srcPtr)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog) :
    place_pts_uninit T env { ptr := dstPtr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
      place_pts T env { ptr := srcPtr.widen none, aligned := true } (.own 1) (.Int v) (.Int int_ty) ∗
      ▷ (place_pts T env { ptr := dstPtr.widen none, aligned := true } (.own 1) (.Int v) (.Int int_ty) -∗
        place_pts T env { ptr := srcPtr.widen none, aligned := true } (.own 1) (.Int v) (.Int int_ty) -∗
        cfg_region_wp env TermPost tid exits
          { stack := callers ++ [{ fr with next_stmt := fr.next_stmt + 1 }]
            state := .Enabled, unwind_payloads := up }) ⊢
      cfg_region_wp env TermPost tid exits
        { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } := by
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  iintro ⟨Hdst_u, Hsrc, Hk⟩
  iapply (cfg_region_wp_stmt_wp env TermPost tid exits callers fr up blk
    (.Assign (.Local dst) (.Load (.Local src))) hblk hne hstmt)
  inext
  let th0 : Thread (BasicMem T) := { stack := callers ++ [fr], state := .Enabled, unwind_payloads := up }
  iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid th0 env _ _ _ _ .rfl)
  iapply wpi_wand
  · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th0 env
      dst fr (.Int int_ty) dstPtr (Thread.curFrame_append_singleton _ _ _ _) hfty_dst hloc_dst)
    itrivial
  iintro %r1 %hr1; rcases r1 with ⟨⟨dp, dt⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hr1', rfl⟩
  rcases Prod.mk.inj hr1' with ⟨rfl, rfl⟩
  ihave Hlds := iwp_evalValue_load_local_noSafePtrs (threadWP env TermPost) NoErrPost tid th0 env fr
    src (.Int int_ty) srcPtr (.own 1) (.Int v)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_src hloc_src hwf_int hno_int $$ Hsrc
  iapply wpi_wand $$ Hlds
  iintro %r2 ⟨%hr2, Hsrc'⟩; rcases r2 with ⟨⟨sv, st⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hr2', rfl⟩
  rcases Prod.mk.inj hr2' with ⟨rfl, rfl⟩
  ihave ⟨#Hv, Hsrc''⟩ :=
    place_pts_val_valid env { ptr := srcPtr.widen none, aligned := true } (.own 1) (.Int v) (.Int int_ty) $$ Hsrc'
  isplitr; · (ipureintro; exact ⟨rfl, hwide, hwf_int⟩)
  isplitl [Hdst_u]; · iexact Hdst_u
  isplitr; · iexact Hv
  iintro Hdst'
  iexists callers, fr; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  iapply Hk $$ Hdst' Hsrc''

end TempLocalHelpers

section AtomicCompareExchangeSpecs

/-- Return type of `atomic:cxchg` / `atomic:cxchgweak` (`(bool, T)` if `boolFirst`, `(T, bool)` otherwise). -/
def cxchgRetTy (int_ty : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool) : Ty :=
  if boolFirst then .Tuple [(o0, .Bool), (o1, .Int int_ty)] hl none
  else .Tuple [(o0, .Int int_ty), (o1, .Bool)] hl none

/-- Tuple element expressions generated by `instantiateSpecialOp?` for `atomic:cxchg` / `atomic:cxchgweak`. -/
def cxchgTupElems (prevLoc oldLoc : LocalName) (boolFirst : Bool) : List ValueExpr :=
  let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local oldLoc))
  if boolFirst then [okExpr, .Load (.Local prevLoc)] else [.Load (.Local prevLoc), okExpr]

/-- Return value of `atomic:cxchg` / `atomic:cxchgweak` (`(ok, prev)` if `boolFirst`, `(prev, ok)` otherwise). -/
def cxchgRetVal (ok : Bool) (prev : Int) (boolFirst : Bool) : Value (BasicProvenance Unit) :=
  if boolFirst then .Tuple [.Bool ok, .Int prev] else .Tuple [.Int prev, .Bool ok]

private theorem cxchgRetTy_noSafePtrs (it : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (bf : Bool) :
    (cxchgRetTy it o0 o1 hl bf).hasNoSafePtrs = true := by
  cases bf <;> simp [cxchgRetTy, Ty.hasNoSafePtrs, Ty.hasNoSafePtrsFields]

private theorem cxchgRetVal_valid {T : Type} [Target T] {GF : BundledGFunctors} [BasicMemGS T GF]
    (env : GlobalEnv (BasicMem T)) (it : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout)
    (bf ok : Bool) (prev : Int) :
    val_valid T env (.Int prev) (.Int it) ⊢
      (val_valid T env (cxchgRetVal ok prev bf) (cxchgRetTy it o0 o1 hl bf) : IProp GF) := by
  cases bf
  · simp only [cxchgRetVal, cxchgRetTy, Bool.false_eq_true, ↓reduceIte]
    unfold val_valid; dsimp only
    iintro #Hv
    isplitr; · (ipureintro; rfl)
    unfold tuple_fields_valid; isplitr; · (unfold val_valid; dsimp only; iexact Hv)
    unfold tuple_fields_valid; isplitr; · (unfold val_valid; dsimp only; itrivial)
    unfold tuple_fields_valid; itrivial
  · simp only [cxchgRetVal, cxchgRetTy, ↓reduceIte]
    unfold val_valid; dsimp only
    iintro #Hv
    isplitr; · (ipureintro; rfl)
    unfold tuple_fields_valid; isplitr; · (unfold val_valid; dsimp only; itrivial)
    unfold tuple_fields_valid; isplitr; · (unfold val_valid; dsimp only; iexact Hv)
    unfold tuple_fields_valid; itrivial

private theorem iwp_evalCxchgOk {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc oldLoc newLoc prevLoc : LocalName) (int_ty : IntType) (ap ao an : Ty)
    (p0 p1 p2 prevPtr : ThinPointer (BasicProvenance Unit))
    (ptrVal : Value (BasicProvenance Unit)) (currVal newVal oldVal : Int)
    (hargs_eq : fr.func.args = [ptrLoc, oldLoc, newLoc])
    (hfty_old : fr.func.locals.get oldLoc = some (.Int int_ty))
    (hfty_prev : fr.func.locals.get prevLoc = some (.Int int_ty))
    (hloc_prev : fr.locals.get prevLoc = some prevPtr)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog)
    (hcast1 : ao = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    let p_prev : Place (BasicProvenance Unit) := { ptr := prevPtr.widen none, aligned := true }
    place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
      frame_args_pts T env fr fr.func.args [p0, p1, p2] [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)] ⊢
      WPi (embedLangStep tid (th.evalValueLang env (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local oldLoc)))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((.Bool (decide (currVal = oldVal)), .Bool), th)⌝ ∗
          place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
          frame_args_pts T env fr fr.func.args [p0, p1, p2] [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)] }} := by
  intro th p_prev
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  iintro ⟨Hprev, Hargs⟩
  iapply (iwp_evalValue_binOp_rel_int SpawnOblig TermPost tid th env .Eq
    (.Load (.Local prevLoc)) (.Load (.Local oldLoc)) _ _ .rfl)
  ihave Hldp := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
    prevLoc (.Int int_ty) prevPtr (.own 1) (.Int oldVal)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_prev hloc_prev hwf_int hno_int $$ Hprev
  iapply wpi_wand $$ Hldp
  iintro %r1 ⟨%hr1, Hprev'⟩
  rcases r1 with ⟨⟨lv, lty⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hvl, rfl⟩
  rcases Prod.mk.inj hvl with ⟨rfl, rfl⟩
  unfold frame_args_pts; rw [hargs_eq]
  have hsplit : [ptrLoc, oldLoc, newLoc].zip ([p0, p1, p2].zip
      [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)]) =
      [(ptrLoc, (p0, (ptrVal, ap)))] ++
        (oldLoc, (p1, (.Int currVal, ao))) :: [(newLoc, (p2, (.Int newVal, an)))] := rfl
  rw [hsplit]
  ihave Hldo := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [(ptrLoc, (p0, (ptrVal, ap)))] [(newLoc, (p2, (.Int newVal, an)))]
    oldLoc p1 (.Int currVal) ao (.Int int_ty) hfty_old hwf_int hno_int hcast1 $$ Hargs
  iapply wpi_wand $$ Hldo
  iintro %r2 ⟨%hr2, _, Hargs'⟩
  rcases r2 with ⟨⟨rv, rty⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hvr, rfl⟩
  rcases Prod.mk.inj hvr with ⟨rfl, rfl⟩
  iexists int_ty, oldVal, currVal
  isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
  rw [evalRelOp_eq_int]
  isplitr; · (ipureintro; rfl)
  isplitl [Hprev']; · iexact Hprev'
  rw [← hsplit]; iexact Hargs'

private theorem iwp_evalCxchgTupElems {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc oldLoc newLoc prevLoc : LocalName) (int_ty : IntType) (ap ao an : Ty)
    (p0 p1 p2 prevPtr : ThinPointer (BasicProvenance Unit))
    (ptrVal : Value (BasicProvenance Unit)) (currVal newVal oldVal : Int) (bf : Bool)
    (hargs_eq : fr.func.args = [ptrLoc, oldLoc, newLoc])
    (hfty_old : fr.func.locals.get oldLoc = some (.Int int_ty))
    (hfty_prev : fr.func.locals.get prevLoc = some (.Int int_ty))
    (hloc_prev : fr.locals.get prevLoc = some prevPtr)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog)
    (hcast1 : ao = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    let p_prev : Place (BasicProvenance Unit) := { ptr := prevPtr.widen none, aligned := true }
    place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
      frame_args_pts T env fr fr.func.args [p0, p1, p2] [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)] ⊢
      WPi (embedLangStep tid (th.evalValueListLang env (cxchgTupElems prevLoc oldLoc bf)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = (if bf then [.Bool (decide (currVal = oldVal)), .Int oldVal]
                              else [.Int oldVal, .Bool (decide (currVal = oldVal))], th)⌝ ∗
          place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
          frame_args_pts T env fr fr.func.args [p0, p1, p2] [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)] }} := by
  intro th p_prev
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  cases bf <;> unfold cxchgTupElems <;> dsimp only
  · refine iwp_evalValueList_cons SpawnOblig TermPost tid th env (.Load (.Local prevLoc)) _ _ _ ?_
    iintro ⟨Hprev0, Hargs0⟩
    ihave Hldp := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
      prevLoc (.Int int_ty) prevPtr (.own 1) (.Int oldVal)
      (Thread.curFrame_append_singleton _ _ _ _) hfty_prev hloc_prev hwf_int hno_int $$ Hprev0
    iapply wpi_wand $$ Hldp
    iintro %r1 ⟨%hr1, Hprev1⟩
    rcases r1 with ⟨⟨v1, t1⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hv1, rfl⟩
    rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
    iapply (iwp_evalValueList_cons SpawnOblig NoErrPost tid th env _ [] _
      (iprop(place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
        frame_args_pts T env fr fr.func.args [p0, p1, p2]
          [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)])) _) $$ [Hprev1 Hargs0]
    · iintro H01
      ihave Hok := iwp_evalCxchgOk SpawnOblig NoErrPost tid fr callers up env ptrLoc oldLoc newLoc prevLoc
        int_ty ap ao an p0 p1 p2 prevPtr ptrVal currVal newVal oldVal
        hargs_eq hfty_old hfty_prev hloc_prev hwf_int hcast1 $$ H01
      iapply wpi_wand $$ Hok
      iintro %r2 ⟨%hr2, Hprev2, Hargs2⟩
      rcases r2 with ⟨⟨v2, t2⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hv2, rfl⟩
      rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
      iapply wpi_wand
      · iapply (iwp_evalValueList_nil SpawnOblig NoErrPost tid th env); itrivial
      iintro %r3 %hr3; rcases r3 with ⟨vs, th3⟩; rcases Prod.mk.inj hr3 with ⟨rfl, rfl⟩
      isplitr; · ipureintro; rfl
      isplitl [Hprev2]; · iexact Hprev2
      iexact Hargs2
    · isplitl [Hprev1]; · iexact Hprev1
      iexact Hargs0
  · refine iwp_evalValueList_cons SpawnOblig TermPost tid th env _ [.Load (.Local prevLoc)] _ _ ?_
    iintro H01
    ihave Hok := iwp_evalCxchgOk SpawnOblig NoErrPost tid fr callers up env ptrLoc oldLoc newLoc prevLoc
      int_ty ap ao an p0 p1 p2 prevPtr ptrVal currVal newVal oldVal
      hargs_eq hfty_old hfty_prev hloc_prev hwf_int hcast1 $$ H01
    iapply wpi_wand $$ Hok
    iintro %r1 ⟨%hr1, Hprev1, Hargs1⟩
    rcases r1 with ⟨⟨v1, t1⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hv1, rfl⟩
    rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
    iapply (iwp_evalValueList_cons SpawnOblig NoErrPost tid th env (.Load (.Local prevLoc)) [] _
      (iprop(place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
        frame_args_pts T env fr fr.func.args [p0, p1, p2]
          [(ptrVal, ap), (.Int currVal, ao), (.Int newVal, an)])) _) $$ [Hprev1 Hargs1]
    · iintro ⟨Hprev1', Hargs1'⟩
      ihave Hldp := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
        prevLoc (.Int int_ty) prevPtr (.own 1) (.Int oldVal)
        (Thread.curFrame_append_singleton _ _ _ _) hfty_prev hloc_prev hwf_int hno_int $$ Hprev1'
      iapply wpi_wand $$ Hldp
      iintro %r2 ⟨%hr2, Hprev2⟩
      rcases r2 with ⟨⟨v2, t2⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hv2, rfl⟩
      rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
      iapply wpi_wand
      · iapply (iwp_evalValueList_nil SpawnOblig NoErrPost tid th env); itrivial
      iintro %r3 %hr3; rcases r3 with ⟨vs, th3⟩; rcases Prod.mk.inj hr3 with ⟨rfl, rfl⟩
      isplitr; · ipureintro; rfl
      isplitl [Hprev2]; · iexact Hprev2
      iexact Hargs1'
    · isplitl [Hprev1]; · iexact Hprev1
      iexact Hargs1

/-- Invariant-opening `fn_spec` for `atomic:cxchg` / `atomic:cxchgweak` (supports both `(Bool, Int)`
    and `(Int, Bool)` return tuple layouts via `boolFirst`). -/
theorem fn_spec_specialOp_atomicCompareExchange {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc oldLoc newLoc prevLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (currVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, oldLoc, newLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hold_ty : func.locals.get oldLoc = some (.Int int_ty))
    (hnew_ty : func.locals.get newLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hprev_ne_ret : prevLoc ≠ func.ret) (hprev_notin_args : prevLoc ∉ func.args)
    (hret_eq : retTy = cxchgRetTy int_ty o0 o1 hl boolFirst)
    (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive prevLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)] (.Local prevLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements =
      [.Assign (.Local func.ret) (.Tuple (cxchgTupElems prevLoc oldLoc boolFirst) retTy), .StorageDead prevLoc])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = oldLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
        (p.1 = newLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argOldTy argNewTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int currVal, argOldTy), (.Int newVal, argNewTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argOldTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
          (argNewTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜currVal = oldVal → dq = .own 1⌝ ∗
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)
              ={E, ⊤}=∗ Q oldVal)))
      (fun v => iprop(∃ oldVal, ⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗ Q oldVal)) := by
  subst retTy
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  have hwf_int : (Ty.Int int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hold_ty).1
  have hwf_ret : (cxchgRetTy int_ty o0 o1 hl boolFirst).Wf T env.prog :=
    (Function.wf_locals_get hwf_fn hret_ty).1
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  have hno_ret := cxchgRetTy_noSafePtrs int_ty o0 o1 hl boolFirst
  have hnodup : ([ptrLoc, oldLoc, newLoc] : List LocalName).Nodup := by
    rw [← hargs]; exact (Function.wf_args_nodup_and_ret hwf_fn).1
  have ⟨_, psz, pal, hplay_opt, hplay_ret⟩ := Function.wf_locals_get hwf_fn hprev_ty
  have hprev_vsz : Target.validSize T psz = true := func.localsValidSize_spec hvalid_sz hprev_ty hplay_opt
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_eq_c, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩
    ⟨%ap, %ao, %an, %⟨hargs_v, hc0, hc1, hc2⟩, Hopen⟩ Hret Hargs Hcret Hcont
  subst st args
  have hret_same : callee_ret_ty = cxchgRetTy int_ty o0 o1 hl boolFirst :=
    Option.some.inj (hret_eq_c.symm.trans hret_ty)
  subst callee_ret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩
  · simp [hargs] at hlen_args hlen_ptrs
  · simp [hargs] at hlen_args hlen_ptrs
  · simp [hargs] at hlen_args hlen_ptrs
  case cons.cons.cons.cons => simp [hargs] at hlen_args hlen_ptrs
  have hval_args : ValidatableSpecialArgs func valStmts
      [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] := by
    apply hval; rw [hargs]
    have hne01 : ptrLoc ≠ oldLoc := by
      rw [List.nodup_cons] at hnodup; intro h; exact hnodup.1 (by simp [h])
    have hne02 : ptrLoc ≠ newLoc := by
      rw [List.nodup_cons] at hnodup; intro h; exact hnodup.1 (by simp [h])
    have hne12 : oldLoc ≠ newLoc := by
      rw [List.nodup_cons, List.nodup_cons] at hnodup; intro h; exact hnodup.2.1 (by simp [h])
    intro p hp
    cases hp with
    | head => exact ⟨fun _ => hc0, fun h => absurd h hne01, fun h => absurd h hne02⟩
    | tail _ hp2 => cases hp2 with
      | head => exact ⟨fun h => absurd h.symm hne01, fun _ => hc1, fun h => absurd h hne12⟩
      | tail _ hp3 => cases hp3 with
        | head => exact ⟨fun h => absurd h.symm hne02, fun h => absurd h.symm hne12, fun _ => hc2⟩
        | tail _ h => cases h
  let Post : Value (BasicProvenance Unit) → IProp GF := fun v =>
    iprop(∃ oldVal, ⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗ Q oldVal)
  iapply (cfg_region_wp_specialOp_adequacy env TermPost tid callers caller_fr callee_fr nb up
    caller_ret_ptr (cxchgRetTy int_ty o0 o1 hl boolFirst) Post); isplitr [Hcont]
  · have hwf_cf : callee_fr.func.Wf T env.prog := by rw [hfunc]; exact hwf_fn
    have hblk_cf : callee_fr.func.blocks.get callee_fr.next_block = some b0 := by rw [hfunc, hnb]; exact hblk0
    have hval_cf : ValidatableSpecialArgs callee_fr.func valStmts
        [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] := by
      rw [hfunc]; exact hval_args
    have hlen1_cf : callee_fr.func.args.length = [p0, p1, p2].length := by rw [hfunc, hlen_args, hlen_ptrs]
    iapply (iwp_stepStmts_validate_args hwide env TermPost tid
      (specialOp_exits env callers caller_fr nb up caller_ret_ptr (cxchgRetTy int_ty o0 o1 hl boolFirst) Post)
      (callers ++ [caller_fr]) callee_fr up b0 [p0, p1, p2]
      [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] valStmts [.StorageLive prevLoc]
      hwf_cf hblk_cf hb0_stmts hns hlen1_cf hlen_ptrs hval_cf)
    have hargs_eq0 : @frame_args_pts T _ GF _ env callee_fr callee_fr.func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] =
        @frame_args_pts T _ GF _ env callee_fr func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] := by rw [hfunc]
    isplitl [Hargs]; · rw [hargs_eq0]; iexact Hargs
    iintro Hargs
    -- Step `.StorageLive prevLoc`
    let fr1 : StackFrame (BasicMem T) := { callee_fr with next_stmt := Int.ofNat valStmts.length }
    have hblk0_s : fr1.func.blocks.get fr1.next_block = some b0 := by simp [fr1, hfunc, hnb]; exact hblk0
    have hne1 : (fr1.next_stmt == b0.statements.len) = false := by
      simp only [fr1, hb0_stmts, SpecList.len, List.length_append, List.length_singleton]
      exact beq_false_of_ne (fun h => by simp only [Int.ofNat_eq_natCast] at h; omega)
    have hstmt1 : b0.statements.indexAtM fr1.next_stmt = .ret (.StorageLive prevLoc) := by
      simpa only [fr1] using indexAtM_nat_eq _ _ _ (hb0_stmts ▸ list_append_getElem_nat valStmts [.StorageLive prevLoc])
    have hnot_mem : ∀ p ∈ fr1.locals.entries, p.1 ≠ prevLoc :=
      list_perm_not_mem_fst (by simpa [fr1] using hperm) fun p hp => by
        cases hp with
        | head => exact hprev_ne_ret.symm
        | tail _ hmem => intro h; exact hprev_notin_args (h ▸ (List.of_mem_zip hmem).1)
    iapply (cfg_step_storageLive_int env TermPost tid _ (callers ++ [caller_fr]) fr1 up b0
      prevLoc int_ty psz pal hblk0_s hne1 hstmt1 (by simp [fr1, hfunc]; exact hprev_ty)
      hplay_opt hprev_vsz hnot_mem)
    inext; iintro %pid %prevPtr %hpprov #Hp_info Halive_p Hprev_u
    let fr2 : StackFrame (BasicMem T) :=
      { fr1 with locals := fr1.locals.insertOnly prevLoc prevPtr, next_stmt := fr1.next_stmt + 1 }
    -- Step `.Intrinsic .AtomicCompareExchange`
    have hblk2 : fr2.func.blocks.get fr2.next_block = some b0 := by simp [fr2, fr1, hfunc, hnb]; exact hblk0
    have heq2 : (fr2.next_stmt == b0.statements.len) = true := by
      simp only [fr2, fr1, hb0_stmts, SpecList.len, List.length_append, List.length_singleton, beq_iff_eq]; rfl
    have hfty_prev2 : fr2.func.locals.get prevLoc = some (.Int int_ty) := by simp [fr2, fr1, hfunc]; exact hprev_ty
    have hloc_prev2 : fr2.locals.get prevLoc = some prevPtr := specMap_get_insertOnly_self _ _ _
    iapply (cfg_region_wp_specialOp_intrinsic hwide env TermPost tid _ (callers ++ [caller_fr]) fr2 up
      b0 .AtomicCompareExchange _ prevLoc prevPtr (.Int int_ty) bb1 hblk2 heq2 hb0_term hfty_prev2 hloc_prev2 hwf_int)
    inext
    have hargs_fr2 : fr2.func.args = [ptrLoc, oldLoc, newLoc] := by simp [fr2, fr1, hfunc]; exact hargs
    have hfty0 : fr2.func.locals.get ptrLoc = some ptrTy := by simp [fr2, fr1, hfunc]; exact hptr_ty
    have hfty1 : fr2.func.locals.get oldLoc = some (.Int int_ty) := by simp [fr2, fr1, hfunc]; exact hold_ty
    have hfty2 : fr2.func.locals.get newLoc = some (.Int int_ty) := by simp [fr2, fr1, hfunc]; exact hnew_ty
    have hargs2_l : frame_args_pts T env callee_fr callee_fr.func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] ⊢@{IProp GF}
        frame_args_pts T env fr2 fr2.func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] := by
      rw [show fr2.func.args = callee_fr.func.args from by simp [fr2, fr1]]
      refine frame_args_pts_insertOnly_fresh env callee_fr fr2 callee_fr.func.args [p0, p1, p2] _
        prevLoc prevPtr (by simp [fr2, fr1]) rfl ?_
      rw [hfunc]; exact hprev_notin_args
    ihave Hargs2 := hargs2_l $$ Hargs
    ihave Hld3 := iwp_evalArgLoad_3 (threadWP env TermPost) NoErrPost tid fr2 (callers ++ [caller_fr]) up env
      ptrLoc oldLoc newLoc ptrTy (.Int int_ty) ap ao an p0 p1 p2
      (.Ptr (ptr.widen none)) (.Int currVal) (.Int newVal)
      hargs_fr2 hfty0 hfty1 hfty2 hwf_ptr hptr_no hwf_int hno_int hc0 hc1 hc2 $$ Hargs2
    iapply wpi_wand $$ Hld3
    iintro %res3 ⟨%hres3, #Hv_ptr, #Hv_old_arg, #Hv_new_arg, Hargs3⟩
    rcases res3 with ⟨evalArgs, th3⟩; rcases Prod.mk.inj hres3 with ⟨rfl, rfl⟩
    ihave %hnew_rep := val_valid_int_elim env newVal int_ty $$ Hv_new_arg
    let th2 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr2], state := .Enabled, unwind_payloads := up }
    iapply (iwp_evalIntrinsic_atomicCompareExchange_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      th2 env ptr ptrTy int_ty currVal newVal size tyAlign atomicAlign hlay hab hmax hal hnew_rep _)
    icases Hopen with ⟨%E, Hopen⟩; iexists E
    imod Hopen with ⟨%dq, %oldVal, %hdq, Hpts, Hclose⟩; imodintro
    ihave ⟨#Hv_old, Hpts'⟩ :=
      place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) $$ Hpts
    iexists dq, oldVal; isplitr; · ipureintro; exact hdq
    isplitl [Hpts']; · iexact Hpts'
    iintro Hpts''; ihave Hupd := Hclose $$ Hpts''; imod Hupd with Hq; imodintro
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hv_old
    isplitl [Hprev_u]; · iexact Hprev_u
    iintro Hprev_pts
    -- Enter `bb1`
    let fr3 : StackFrame (BasicMem T) := fr2.jumpToBlock bb1
    have hblk3 : fr3.func.blocks.get fr3.next_block = some b1 := by simp [fr3, StackFrame.jumpToBlock, fr2, fr1, hfunc]; exact hblk1
    have hne3 : (fr3.next_stmt == b1.statements.len) = false := by
      simp [fr3, StackFrame.jumpToBlock, hb1_stmts, SpecList.len]
    have hstmt3 : b1.statements.indexAtM fr3.next_stmt =
        .ret (.Assign (.Local func.ret) (.Tuple (cxchgTupElems prevLoc oldLoc boolFirst) (cxchgRetTy int_ty o0 o1 hl boolFirst))) := by
      simp [fr3, StackFrame.jumpToBlock, hb1_stmts]; rfl
    iapply (cfg_region_wp_stmt_wp env TermPost tid _ (callers ++ [caller_fr]) fr3 up b1 _ hblk3 hne3 hstmt3)
    inext
    let th3' : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr3], state := .Enabled, unwind_payloads := up }
    iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid th3' env _ _ _ _ .rfl)
    irevert Hret; unfold frame_ret_pts
    iintro ⟨%rid, %rsz, %ral, ⟨%hr_loc, %hr_prov, %hr_pos, %hr_al, %hr_lay, %_hr_inb⟩, #Hr_info, Hr_alive, Hr_u⟩
    have hfty_r3 : fr3.func.locals.get func.ret = some (cxchgRetTy int_ty o0 o1 hl boolFirst) := by
      simp [fr3, fr2, fr1, hfunc]; exact hret_ty
    have hloc_r3 : fr3.locals.get func.ret = some ret_ptr := by
      change (fr1.locals.insertOnly prevLoc prevPtr).get func.ret = some ret_ptr
      rw [specMap_get_insertOnly_ne _ hprev_ne_ret _]
      simpa [fr1, hfunc] using hr_loc
    iapply wpi_wand
    · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th3' env func.ret fr3
        (cxchgRetTy int_ty o0 o1 hl boolFirst) ret_ptr (Thread.curFrame_append_singleton _ _ _ _) hfty_r3 hloc_r3)
      itrivial
    iintro %r_pl %hr_pl
    rcases r_pl with ⟨⟨rp, rty⟩, th_pl⟩; rcases Prod.mk.inj hr_pl with ⟨hrp, rfl⟩
    rcases Prod.mk.inj hrp with ⟨rfl, rfl⟩
    iapply (iwp_evalValue_tuple (threadWP env TermPost) NoErrPost tid th3' env
      (cxchgTupElems prevLoc oldLoc boolFirst) (cxchgRetTy int_ty o0 o1 hl boolFirst) _ _ .rfl)
    have hargs_fr3 : fr3.func.args = [ptrLoc, oldLoc, newLoc] := by simp [fr3, fr2, fr1, hfunc]; exact hargs
    have hfty_old3 : fr3.func.locals.get oldLoc = some (.Int int_ty) := by simp [fr3, fr2, fr1, hfunc]; exact hold_ty
    have hfty_prev3 : fr3.func.locals.get prevLoc = some (.Int int_ty) := by simp [fr3, fr2, fr1, hfunc]; exact hprev_ty
    have hloc_prev3 : fr3.locals.get prevLoc = some prevPtr := specMap_get_insertOnly_self _ _ _
    have hargs3_l : frame_args_pts T env fr2 fr2.func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] ⊢@{IProp GF}
        frame_args_pts T env fr3 fr3.func.args [p0, p1, p2]
          [(.Ptr (ptr.widen none), ap), (.Int currVal, ao), (.Int newVal, an)] := by
      rw [show fr3.func.args = fr2.func.args from rfl]
      rw [frame_args_pts_ext env fr3 fr2 _ _ _ rfl rfl]
    ihave Hargs3' := hargs3_l $$ Hargs3
    ihave Htup := iwp_evalCxchgTupElems (threadWP env TermPost) NoErrPost tid fr3 (callers ++ [caller_fr]) up env
      ptrLoc oldLoc newLoc prevLoc int_ty ap ao an p0 p1 p2 prevPtr (.Ptr (ptr.widen none)) currVal newVal oldVal boolFirst
      hargs_fr3 hfty_old3 hfty_prev3 hloc_prev3 hwf_int hc1 $$ [Hprev_pts Hargs3']
    · isplitl [Hprev_pts]; · iexact Hprev_pts
      iexact Hargs3'
    iapply wpi_wand $$ Htup
    iintro %r_tup ⟨%hr_tup, Hprev_pts', Hargs4⟩
    rcases r_tup with ⟨tvals, th_tup⟩; rcases Prod.mk.inj hr_tup with ⟨rfl, rfl⟩
    have hrv_eq : Value.Tuple (if boolFirst then [.Bool (decide (currVal = oldVal)), .Int oldVal]
        else [.Int oldVal, .Bool (decide (currVal = oldVal))]) =
        cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst := by
      cases boolFirst <;> rfl
    dsimp only
    rw [hrv_eq]
    isplitr; · ipureintro; exact ⟨rfl, hwide, hwf_ret⟩
    isplitl [Hr_u]; · iexact Hr_u
    isplitr; · (iapply (cxchgRetVal_valid env int_ty o0 o1 hl boolFirst _ oldVal); iexact Hv_old)
    iintro Hr_pts
    let fr4 : StackFrame (BasicMem T) := { fr3 with next_stmt := fr3.next_stmt + 1 }
    iexists (callers ++ [caller_fr]), fr3; isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    -- Step `.StorageDead prevLoc`
    have hblk4 : fr4.func.blocks.get fr4.next_block = some b1 := by simp [fr4, fr3, fr2, fr1, hfunc]; exact hblk1
    have hne4 : (fr4.next_stmt == b1.statements.len) = false := by
      simp [fr4, fr3, StackFrame.jumpToBlock, hb1_stmts, SpecList.len]
    have hstmt4 : b1.statements.indexAtM fr4.next_stmt = .ret (.StorageDead prevLoc) := by
      simp [fr4, fr3, StackFrame.jumpToBlock, hb1_stmts]; rfl
    have hlay_prev : (Ty.Int int_ty).layout T = .ret (.Sized psz pal) :=
      Ty.layout_eq_ret_of_layout? T (.Int int_ty) (.Sized psz pal) hplay_opt
    have hrem4 : fr4.locals.remove prevLoc = (some prevPtr, fr1.locals) := by
      change (fr1.locals.insertOnly prevLoc prevPtr).remove prevLoc = (some prevPtr, fr1.locals)
      exact specMap_insertOnly_remove_self _ _ _ hnot_mem
    iapply (cfg_step_storageDead_int env TermPost tid _ (callers ++ [caller_fr]) fr4 up b1
      prevLoc int_ty psz pal prevPtr fr1.locals pid oldVal hblk4 hne4 hstmt4 hfty_prev3 hlay_prev hrem4 hpprov)
    isplitr; · iexact Hp_info
    isplitl [Halive_p]; · iexact Halive_p
    isplitl [Hprev_pts']; · iexact Hprev_pts'
    inext
    let fr5 : StackFrame (BasicMem T) := { fr4 with locals := fr1.locals, next_stmt := fr4.next_stmt + 1 }
    -- Return from `bb1`
    have hblk5 : fr5.func.blocks.get fr5.next_block = some b1 := by simp [fr5, fr4, fr3, fr2, fr1, hfunc]; exact hblk1
    have heq5 : (fr5.next_stmt == b1.statements.len) = true := by
      simp [fr5, fr4, fr3, StackFrame.jumpToBlock, hb1_stmts, SpecList.len]
    have hpop5 : fr5.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := by
      simp only [fr5, fr4, fr3, StackFrame.jumpToBlock, fr2, fr1, hspa]
    have hfty5 : fr5.func.locals.get fr5.func.ret = some (cxchgRetTy int_ty o0 o1 hl boolFirst) := by
      simp [fr5, fr4, fr3, fr2, fr1, hfunc]; exact hret_ty
    have hloc5 : fr5.locals.get fr5.func.ret = some ret_ptr := by
      simp only [fr5, fr4, fr3, StackFrame.jumpToBlock, fr2, fr1, hfunc] at hr_loc ⊢; exact hr_loc
    have hperm5 : List.Perm fr5.locals.entries ((fr5.func.ret, ret_ptr) :: fr5.func.args.zip [p0, p1, p2]) := by
      have hfn5 : fr5.func = func := by simp [fr5, fr4, fr3, StackFrame.jumpToBlock, fr2, fr1, hfunc]
      rw [hfn5]; simpa [fr5, fr4, fr1] using hperm
    have hlen1_5 : fr5.func.args.length = [p0, p1, p2].length := by
      have hfn5 : fr5.func = func := by simp [fr5, fr4, fr3, StackFrame.jumpToBlock, fr2, fr1, hfunc]
      rw [hfn5, hlen_args, hlen_ptrs]
    rw [show (callers ++ [caller_fr]) ++ [fr5] = callers ++ [caller_fr, fr5] from by simp]
    iapply (cfg_region_wp_specialOp_return hwide env TermPost tid caller_fr fr5 callers up
      b1 nb ub caller_ret_ptr ret_ptr (cxchgRetTy int_ty o0 o1 hl boolFirst)
      (cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst) [p0, p1, p2] _ Post
      hblk5 heq5 hb1_term hpop5 hfty5 hloc5 hperm5 hlen1_5 hlen_ptrs hwf_ret hno_ret)
    isplitl [Hq]
    · iexists oldVal; isplitr; · (ipureintro; rfl)
      iexact Hq
    isplitr; · (iapply (cxchgRetVal_valid env int_ty o0 o1 hl boolFirst _ oldVal); iexact Hv_old)
    isplitl [Hr_alive]
    · iexists rid, rsz, ral; isplitr; · (ipureintro; exact ⟨hr_prov, hr_lay⟩)
      isplitr; · iexact Hr_info
      iexact Hr_alive
    isplitl [Hr_pts]; · iexact Hr_pts
    isplitl [Hargs4]
    · rw [show fr5.func.args = fr4.func.args from rfl]
      iapply (frame_args_pts_uninsertOnly_fresh env fr4 fr5 fr4.func.args [p0, p1, p2] _
        prevLoc prevPtr rfl (by simp [fr5, fr4, fr3, StackFrame.jumpToBlock, fr2])
        (by simp [fr4, fr3, StackFrame.jumpToBlock, fr2, fr1, hfunc]; exact hprev_notin_args))
      rw [frame_args_pts_ext env fr4 fr3 _ _ _ rfl rfl, show fr3.func.args = fr4.func.args from rfl]
      iexact Hargs4
    iexact Hcret
  · iexact Hcont

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicCompareExchange`. -/
theorem fn_spec_specialOp_atomicCompareExchange_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc oldLoc newLoc prevLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (o0 o1 : Offset) (hl : TupleHeadLayout) (boolFirst : Bool)
    (retTy : Ty) (bb1 : BbName) (valStmts : List Statement) (b0 b1 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (dq : DFrac) (oldVal currVal newVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, oldLoc, newLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hold_ty : func.locals.get oldLoc = some (.Int int_ty))
    (hnew_ty : func.locals.get newLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hprev_ne_ret : prevLoc ≠ func.ret) (hprev_notin_args : prevLoc ∉ func.args)
    (hret_eq : retTy = cxchgRetTy int_ty o0 o1 hl boolFirst)
    (hret_ty : func.locals.get func.ret = some retTy)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive prevLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)] (.Local prevLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements =
      [.Assign (.Local func.ret) (.Tuple (cxchgTupElems prevLoc oldLoc boolFirst) retTy), .StorageDead prevLoc])
    (hb1_term : b1.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = oldLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
        (p.1 = newLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true)
    (hdq : currVal = oldVal → dq = .own 1) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argOldTy argNewTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int currVal, argOldTy), (.Int newVal, argNewTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argOldTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) ∧
          (argNewTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = cxchgRetVal (decide (currVal = oldVal)) oldVal boolFirst⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty))) := by
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicCompareExchange hwide env TermPost func ptrLoc oldLoc newLoc prevLoc
      ptrTy int_ty o0 o1 hl boolFirst retTy bb1 valStmts b0 b1 ptr currVal newVal size tyAlign atomicAlign
      (fun ov => iprop(⌜ov = oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } dq
          (.Int (if currVal = oldVal then newVal else oldVal)) (.Int int_ty)))
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hold_ty hnew_ty hprev_ty hprev_ne_ret hprev_notin_args
      hret_eq hret_ty hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %ao, %an, %h, Hpts⟩
    iexists ap, ao, an; isplitr; · (ipureintro; exact h)
    iexists ⊤; imodintro; iexists dq, oldVal; isplitr; · (ipureintro; exact hdq)
    isplitl [Hpts]; · iexact Hpts
    iintro Hpts'; imodintro; isplitr; · (ipureintro; rfl)
    iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov; isplitr; · (ipureintro; exact hrv)
    iexact Hpts'

end AtomicCompareExchangeSpecs

section AtomicCasLoopSpecs

/-- Operation kinds lowered to a 5-block CAS loop in `instantiateSpecialOp?`. -/
inductive CasLoopOp
  | Xchg
  | BitOr
  | BitAnd
  | BitXor
  | Add
  | Sub
  deriving DecidableEq, Repr

/-- RHS expression of `.Assign (.Local nextLoc) _` in `bb1` of the CAS loop. -/
def casLoopNextValExpr (op : CasLoopOp) (curLoc valLoc : LocalName) : ValueExpr :=
  match op with
  | .Xchg => .Load (.Local valLoc)
  | .BitOr => .BinOp (.Int .BitOr) (.Load (.Local curLoc)) (.Load (.Local valLoc))
  | .BitAnd => .BinOp (.Int .BitAnd) (.Load (.Local curLoc)) (.Load (.Local valLoc))
  | .BitXor => .BinOp (.Int .BitXor) (.Load (.Local curLoc)) (.Load (.Local valLoc))
  | .Add => .BinOp (.Int .Add) (.Load (.Local curLoc)) (.Load (.Local valLoc))
  | .Sub => .BinOp (.Int .Sub) (.Load (.Local curLoc)) (.Load (.Local valLoc))

/-- Pure integer result of one CAS loop operation step. -/
def evalCasLoopOp (op : CasLoopOp) (curVal deltaVal : Int) (int_ty : IntType) : Int :=
  match op with
  | .Xchg => deltaVal
  | .BitOr => int_ty.bringInBounds (SpecInt.bitOr curVal deltaVal)
  | .BitAnd => int_ty.bringInBounds (SpecInt.bitAnd curVal deltaVal)
  | .BitXor => int_ty.bringInBounds (SpecInt.bitXor curVal deltaVal)
  | .Add => int_ty.bringInBounds (curVal + deltaVal)
  | .Sub => int_ty.bringInBounds (curVal - deltaVal)

private theorem int_ty_size_pos_of_layout_align (T : Type) [Target T] (int_ty : IntType)
    (size : Size) (tyAlign atomicAlign : Align)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign) :
    0 < int_ty.size.raw := by
  have hnz : size.isZero = false := by
    unfold Align.fromBytes SpecInt.isPowerOfTwo Size.bytes Size.isZero at *
    cases h : size.raw with
    | zero => simp [h] at hab
    | succ _ => simp
  have hsz : size = int_ty.size := by
    unfold Ty.layout at hlay
    cases ha : int_ty.align T with
    | ret _ =>
      change Specr.ITree.bind (int_ty.align T) _ = _ at hlay
      rw [ha] at hlay
      simp only [Specr.ITree.bind, Pure.pure, Specr.ITree.pure, Specr.ITree.ret.injEq,
        LayoutStrategy.Sized.injEq] at hlay
      exact hlay.1.symm
    | vis _ _ =>
      change Specr.ITree.bind (int_ty.align T) _ = _ at hlay
      rw [ha] at hlay; cases hlay
  rw [← hsz]; unfold Size.isZero at hnz; simp only [beq_eq_false_iff_ne] at hnz; omega

private theorem val_valid_int_of_canRepresent {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] (env : GlobalEnv (BasicMem T)) (v : Int) (it : IntType)
    (h : it.canRepresent v = true) :
    (emp : IProp GF) ⊢ val_valid T env (.Int v) (.Int it) := by
  iintro _; unfold val_valid; ipureintro; exact h

private theorem evalCasLoopOp_canRepresent (op : CasLoopOp) (curVal deltaVal : Int) (int_ty : IntType)
    (hdelta : int_ty.canRepresent deltaVal = true) (hpos : 0 < int_ty.size.raw) :
    int_ty.canRepresent (evalCasLoopOp op curVal deltaVal int_ty) = true := by
  cases op <;> simp only [evalCasLoopOp]
  · exact hdelta
  all_goals exact specInt_inBounds_bringInBounds _ int_ty.signed int_ty.size hpos

private theorem iwp_evalCasLoopNextVal {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (op : CasLoopOp) (ptrLoc valLoc curLoc : LocalName) (int_ty : IntType) (ap av : Ty)
    (p0 p1 curPtr : ThinPointer (BasicProvenance Unit))
    (ptrVal : Value (BasicProvenance Unit)) (curVal deltaVal : Int)
    (hargs_eq : fr.func.args = [ptrLoc, valLoc])
    (hfty_val : fr.func.locals.get valLoc = some (.Int int_ty))
    (hfty_cur : fr.func.locals.get curLoc = some (.Int int_ty))
    (hloc_cur : fr.locals.get curLoc = some curPtr)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog)
    (hcast1 : av = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty)) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    let p_cur : Place (BasicProvenance Unit) := { ptr := curPtr.widen none, aligned := true }
    place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) ∗
      frame_args_pts T env fr fr.func.args [p0, p1] [(ptrVal, ap), (.Int deltaVal, av)] ⊢
      WPi (embedLangStep tid (th.evalValueLang env (casLoopNextValExpr op curLoc valLoc)).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((.Int (evalCasLoopOp op curVal deltaVal int_ty), .Int int_ty), th) ∧
            int_ty.canRepresent deltaVal = true⌝ ∗
          place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) ∗
          frame_args_pts T env fr fr.func.args [p0, p1] [(ptrVal, ap), (.Int deltaVal, av)] }} := by
  intro th p_cur
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  have hsplit : [ptrLoc, valLoc].zip ([p0, p1].zip [(ptrVal, ap), (.Int deltaVal, av)]) =
      [(ptrLoc, (p0, (ptrVal, ap)))] ++ (valLoc, (p1, (.Int deltaVal, av))) :: [] := rfl
  iintro ⟨Hcur, Hargs⟩
  cases op <;> unfold casLoopNextValExpr evalCasLoopOp
  · unfold frame_args_pts; rw [hargs_eq, hsplit]
    ihave Hldv := iwp_evalValue_load_frame_arg_split SpawnOblig TermPost tid fr callers up env
      [(ptrLoc, (p0, (ptrVal, ap)))] [] valLoc p1 (.Int deltaVal) av (.Int int_ty)
      hfty_val hwf_int hno_int hcast1 $$ Hargs
    iapply wpi_wand $$ Hldv
    iintro %r ⟨%hr, #Hv_d, Hargs'⟩
    ihave %hdrep := val_valid_int_elim env deltaVal int_ty $$ Hv_d
    isplitr; · (ipureintro; exact ⟨hr, hdrep⟩)
    isplitl [Hcur]; · iexact Hcur
    rw [← hsplit]; iexact Hargs'
  all_goals
    iapply (iwp_evalValue_binOp_int SpawnOblig TermPost tid th env _
      (.Load (.Local curLoc)) (.Load (.Local valLoc)) _ _ .rfl)
    ihave Hldc := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
      curLoc (.Int int_ty) curPtr (.own 1) (.Int curVal)
      (Thread.curFrame_append_singleton _ _ _ _) hfty_cur hloc_cur hwf_int hno_int $$ Hcur
    iapply wpi_wand $$ Hldc
    iintro %r1 ⟨%hr1, Hcur'⟩
    rcases r1 with ⟨⟨v1, t1⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hv1, rfl⟩
    rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
    unfold frame_args_pts; rw [hargs_eq, hsplit]
    ihave Hldv := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
      [(ptrLoc, (p0, (ptrVal, ap)))] [] valLoc p1 (.Int deltaVal) av (.Int int_ty)
      hfty_val hwf_int hno_int hcast1 $$ Hargs
    iapply wpi_wand $$ Hldv
    iintro %r2 ⟨%hr2, #Hv_d, Hargs'⟩
    rcases r2 with ⟨⟨v2, t2⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hv2, rfl⟩
    rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
    ihave %hdrep := val_valid_int_elim env deltaVal int_ty $$ Hv_d
    iexists curVal, deltaVal, _, int_ty
    isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩)
    isplitr; · (ipureintro; exact ⟨rfl, hdrep⟩)
    isplitl [Hcur']; · iexact Hcur'
    rw [← hsplit]; iexact Hargs'

private theorem iwp_evalCasArgs {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (ptrLoc valLoc curLoc nextLoc : LocalName) (ptrTy : Ty) (int_ty : IntType) (ap av : Ty)
    (p0 p1 curPtr nextPtr : ThinPointer (BasicProvenance Unit))
    (ptr : ThinPointer (BasicProvenance Unit)) (curVal deltaVal nextVal : Int)
    (hargs_eq : fr.func.args = [ptrLoc, valLoc])
    (hfty_ptr : fr.func.locals.get ptrLoc = some ptrTy)
    (hfty_cur : fr.func.locals.get curLoc = some (.Int int_ty))
    (hfty_next : fr.func.locals.get nextLoc = some (.Int int_ty))
    (hloc_cur : fr.locals.get curLoc = some curPtr)
    (hloc_next : fr.locals.get nextLoc = some nextPtr)
    (hwf_ptr : ptrTy.Wf T env.prog) (hno_ptr : ptrTy.hasNoSafePtrs = true)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog) (hcast0 : ap = ptrTy ∨ IsAbiThinTarget ptrTy) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    let p_cur : Place (BasicProvenance Unit) := { ptr := curPtr.widen none, aligned := true }
    let p_next : Place (BasicProvenance Unit) := { ptr := nextPtr.widen none, aligned := true }
    place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) ∗
      place_pts T env p_next (.own 1) (.Int nextVal) (.Int int_ty) ∗
      frame_args_pts T env fr fr.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] ⊢
      WPi (embedLangStep tid (SpecList.mapStateM
        [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] th
        fun arg t => t.evalValueLang env arg).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ([(.Ptr (ptr.widen none), ptrTy), (.Int curVal, .Int int_ty), (.Int nextVal, .Int int_ty)], th)⌝ ∗
          place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) ∗
          place_pts T env p_next (.own 1) (.Int nextVal) (.Int int_ty) ∗
          frame_args_pts T env fr fr.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] }} := by
  intro th p_cur p_next
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  have hsplit : [ptrLoc, valLoc].zip ([p0, p1].zip
        ([(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] : SpecList (Value (BasicProvenance Unit) × Ty))) =
      [] ++ (ptrLoc, (p0, (.Ptr (ptr.widen none), ap))) :: [(valLoc, (p1, (.Int deltaVal, av)))] := rfl
  iintro ⟨Hcur, Hnext, Hargs⟩
  iapply (iwp_evalValueMap_cons SpawnOblig TermPost tid env th (.Load (.Local ptrLoc))
    [.Load (.Local curLoc), .Load (.Local nextLoc)])
  unfold frame_args_pts; rw [hargs_eq, hsplit]
  ihave Hld0 := iwp_evalValue_load_frame_arg_split SpawnOblig NoErrPost tid fr callers up env
    [] [(valLoc, (p1, (.Int deltaVal, av)))] ptrLoc p0 (.Ptr (ptr.widen none)) ap ptrTy
    hfty_ptr hwf_ptr hno_ptr hcast0 $$ Hargs
  iapply wpi_wand $$ Hld0
  iintro %r0 ⟨%hr0, _, Hargs'⟩; rcases r0 with ⟨v0, th0⟩; rcases Prod.mk.inj hr0 with ⟨rfl, rfl⟩
  iapply (iwp_evalValueMap_cons SpawnOblig NoErrPost tid env th (.Load (.Local curLoc)) [.Load (.Local nextLoc)])
  ihave Hldc := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
    curLoc (.Int int_ty) curPtr (.own 1) (.Int curVal)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_cur hloc_cur hwf_int hno_int $$ Hcur
  iapply wpi_wand $$ Hldc
  iintro %r1 ⟨%hr1, Hcur'⟩; rcases r1 with ⟨v1, th1⟩; rcases Prod.mk.inj hr1 with ⟨rfl, rfl⟩
  iapply (iwp_evalValueMap_cons SpawnOblig NoErrPost tid env th (.Load (.Local nextLoc)) [])
  ihave Hldn := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
    nextLoc (.Int int_ty) nextPtr (.own 1) (.Int nextVal)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_next hloc_next hwf_int hno_int $$ Hnext
  iapply wpi_wand $$ Hldn
  iintro %r2 ⟨%hr2, Hnext'⟩; rcases r2 with ⟨v2, th2⟩; rcases Prod.mk.inj hr2 with ⟨rfl, rfl⟩
  iapply (iwp_evalValueMap_nil SpawnOblig NoErrPost tid env th)
  isplitr; · (ipureintro; rfl)
  isplitl [Hcur']; · iexact Hcur'
  isplitl [Hnext']; · iexact Hnext'
  rw [← hsplit]; iexact Hargs'

private theorem iwp_evalCasEqU8 {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId)
    (fr : StackFrame (BasicMem T)) (callers : SpecList (StackFrame (BasicMem T)))
    (up : SpecList (ThinPointer (BasicProvenance Unit))) (env : GlobalEnv (BasicMem T))
    (prevLoc curLoc : LocalName) (int_ty : IntType)
    (prevPtr curPtr : ThinPointer (BasicProvenance Unit)) (oldVal curVal : Int)
    (hfty_prev : fr.func.locals.get prevLoc = some (.Int int_ty))
    (hfty_cur : fr.func.locals.get curLoc = some (.Int int_ty))
    (hloc_prev : fr.locals.get prevLoc = some prevPtr)
    (hloc_cur : fr.locals.get curLoc = some curPtr)
    (hwf_int : (Ty.Int int_ty).Wf T env.prog) :
    let th := ({ stack := callers ++ [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem T))
    let p_prev : Place (BasicProvenance Unit) := { ptr := prevPtr.widen none, aligned := true }
    let p_cur : Place (BasicProvenance Unit) := { ptr := curPtr.widen none, aligned := true }
    let u8Ty : IntType := ⟨.Unsigned, Size.fromBytesConst 1⟩
    place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
      place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) ⊢
      WPi (embedLangStep tid (th.evalValueLang env
        (.UnOp (.Cast (.Transmute (.Int u8Ty))) (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc))))).run) @>
        langH T SpawnOblig TermPost; ⊤
        {{ res, ⌜res = ((.Int (if decide (curVal = oldVal) then 1 else 0), .Int u8Ty), th)⌝ ∗
          place_pts T env p_prev (.own 1) (.Int oldVal) (.Int int_ty) ∗
          place_pts T env p_cur (.own 1) (.Int curVal) (.Int int_ty) }} := by
  intro th p_prev p_cur u8Ty
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  iintro ⟨Hprev, Hcur⟩
  iapply (iwp_evalValue_unOp_cast_transmute_bool_to_u8 SpawnOblig TermPost tid th env _ _ _ .rfl)
  iapply (iwp_evalValue_binOp_rel_int SpawnOblig NoErrPost tid th env .Eq
    (.Load (.Local prevLoc)) (.Load (.Local curLoc)) _ _ .rfl)
  ihave Hldp := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
    prevLoc (.Int int_ty) prevPtr (.own 1) (.Int oldVal)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_prev hloc_prev hwf_int hno_int $$ Hprev
  iapply wpi_wand $$ Hldp
  iintro %r1 ⟨%hr1, Hprev'⟩; rcases r1 with ⟨⟨v1, t1⟩, th1⟩; rcases Prod.mk.inj hr1 with ⟨hv1, rfl⟩
  rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
  ihave Hldc := iwp_evalValue_load_local_noSafePtrs SpawnOblig NoErrPost tid th env fr
    curLoc (.Int int_ty) curPtr (.own 1) (.Int curVal)
    (Thread.curFrame_append_singleton _ _ _ _) hfty_cur hloc_cur hwf_int hno_int $$ Hcur
  iapply wpi_wand $$ Hldc
  iintro %r2 ⟨%hr2, Hcur'⟩; rcases r2 with ⟨⟨v2, t2⟩, th2⟩; rcases Prod.mk.inj hr2 with ⟨hv2, rfl⟩
  rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
  iexists int_ty, oldVal, curVal
  isplitr; · (ipureintro; exact ⟨rfl, rfl, rfl⟩)
  rw [evalRelOp_eq_int]
  iexists decide (curVal = oldVal)
  isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
  isplitr; · (ipureintro; rfl)
  isplitl [Hprev']; · iexact Hprev'
  iexact Hcur'

/-- Invariant-opening `fn_spec` for the 5-block CAS loop (`atomic:xadd`, `atomic:xsub`, `atomic:xchg`, `atomic:or`, `atomic:and`, `atomic:xor`).
    Uses Löb induction (`cfg_region_wp_loop`) on `bb1`, opening invariants on every load/CAS attempt. -/
theorem fn_spec_specialOp_atomicCasLoop {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (op : CasLoopOp)
    (bb1 bb2 bb3 bb4 : BbName) (cases : SpecMap Int BbName)
    (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align) (R : IProp GF) (Q : Int → IProp GF)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hcur_ty : func.locals.get curLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hnext_ty : func.locals.get nextLoc = some (.Int int_ty))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc)
    (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret)
    (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)])
    (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = [])
    (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3)
    (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3)
    (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))])
    (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4)
    (hb4_stmts : b4.statements =
      [.Assign (.Local func.ret) (.Load (.Local prevLoc)),
       .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc])
    (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        R ∗
        (□ (R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq c0,
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty)
              ={E, ⊤}=∗ R))) ∗
        (□ (∀ curVal : Int, R -∗ ∃ (E : CoPset), |={⊤, E}=>
          ∃ dq oldVal,
            ⌜curVal = oldVal → dq = .own 1⌝ ∗
            place_pts T env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) ∗
            (place_pts T env { ptr := ptr.widen none, aligned := true } dq
              (.Int (if curVal = oldVal then evalCasLoopOp op curVal deltaVal int_ty else oldVal))
              (.Int int_ty)
              ={E, ⊤}=∗ if curVal = oldVal then Q oldVal else R)))))
      (fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)) := by
  have hwf_ptr : ptrTy.Wf T env.prog := (Function.wf_locals_get hwf_fn hptr_ty).1
  have hwf_int : (Ty.Int int_ty).Wf T env.prog := (Function.wf_locals_get hwf_fn hval_ty).1
  have hno_int : (Ty.Int int_ty).hasNoSafePtrs = true := by unfold Ty.hasNoSafePtrs; rfl
  have hnodup : ([ptrLoc, valLoc] : List LocalName).Nodup := by
    rw [← hargs]; exact (Function.wf_args_nodup_and_ret hwf_fn).1
  have ⟨_, psz, pal, hlay_opt, hlay_ret⟩ := Function.wf_locals_get hwf_fn hcur_ty
  have hvsz : Target.validSize T psz = true := func.localsValidSize_spec hvalid_sz hcur_ty hlay_opt
  have hfty_c : func.locals.indexAtM curLoc = .ret (.Int int_ty) := by
    unfold SpecMap.indexAtM; rw [hcur_ty]; rfl
  have hfty_p : func.locals.indexAtM prevLoc = .ret (.Int int_ty) := by
    unfold SpecMap.indexAtM; rw [hprev_ty]; rfl
  have hfty_n : func.locals.indexAtM nextLoc = .ret (.Int int_ty) := by
    unfold SpecMap.indexAtM; rw [hnext_ty]; rfl
  unfold fn_spec fn_wp; imodintro
  iintro %tid %callers %caller_fr %nb %ub %caller_ret_ptr %st %up
  iintro %callee_fr %ret_ptr %arg_ptrs %args %callee_ret_ty
    ⟨%hst, %hret_eq_c, %hfunc, %hspa, %hnb, %hns, %hextra, %hperm, %hlen_args, %hlen_ptrs⟩
    ⟨%ap, %av, %⟨hargs_v, hc0, hc1⟩, HR, #HloadVS, #HcasVS⟩ Hret Hargs Hcret Hcont
  subst st args
  have hret_same : callee_ret_ty = .Int int_ty := Option.some.inj (hret_eq_c.symm.trans hret_ty)
  subst callee_ret_ty
  rcases arg_ptrs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩
  · simp [hargs] at hlen_args hlen_ptrs
  · simp [hargs] at hlen_args hlen_ptrs
  case cons.cons.cons => simp [hargs] at hlen_args hlen_ptrs
  have hint_pos : 0 < int_ty.size.raw :=
    int_ty_size_pos_of_layout_align T int_ty size tyAlign atomicAlign hlay hab
  have hnot_mem_ins : ∀ {m : SpecMap LocalName (ThinPointer (BasicProvenance Unit))} {k x : LocalName}
      {v : ThinPointer (BasicProvenance Unit)},
      (∀ p ∈ m.entries, p.1 ≠ k) → k ≠ x → (∀ p ∈ m.entries, p.1 ≠ x) →
      ∀ p ∈ (m.insertOnly k v).entries, p.1 ≠ x := fun {m k x v} hk hne hx p hp => by
    rcases (specMap_insertOnly_mem_iff m k v hk p).mp hp with rfl | hpm
    · exact hne
    · exact hx p hpm
  have hval_args : ValidatableSpecialArgs func valStmts [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
    apply hval; rw [hargs]; exact val_valid_2args_cast hnodup hc0 hc1
  let Post : Value (BasicProvenance Unit) → IProp GF := fun v => iprop(∃ oldVal, ⌜v = .Int oldVal⌝ ∗ Q oldVal)
  let exits := specialOp_exits env callers caller_fr nb up caller_ret_ptr (.Int int_ty) Post
  iapply (cfg_region_wp_specialOp_adequacy env TermPost tid callers caller_fr callee_fr nb up
    caller_ret_ptr (.Int int_ty) Post)
  isplitr [Hcont]
  · have hwf_cf : callee_fr.func.Wf T env.prog := by rw [hfunc]; exact hwf_fn
    have hblk_cf : callee_fr.func.blocks.get callee_fr.next_block = some b0 := by rw [hfunc, hnb]; exact hblk0
    have hval_cf : ValidatableSpecialArgs callee_fr.func valStmts
        [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by rw [hfunc]; exact hval_args
    have hlen1_cf : callee_fr.func.args.length = [p0, p1].length := by rw [hfunc, hlen_args, hlen_ptrs]
    iapply (iwp_stepStmts_validate_args hwide env TermPost tid exits (callers ++ [caller_fr])
      callee_fr up b0 [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)]
      valStmts [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]
      hwf_cf hblk_cf hb0_stmts hns hlen1_cf hlen_ptrs hval_cf)
    have hargs_eq0 : @frame_args_pts T _ GF _ env callee_fr callee_fr.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] =
        @frame_args_pts T _ GF _ env callee_fr func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by rw [hfunc]
    isplitl [Hargs]; · rw [hargs_eq0]; iexact Hargs
    iintro Hargs
    irevert Hret; unfold frame_ret_pts
    iintro ⟨%rid, %rsz, %ral, ⟨%hr_loc, %hr_prov, %hr_pos, %hr_al, %hr_lay, %_hr_inb⟩, #Hr_info, Hr_alive, Hr_u⟩
    let L0 := callee_fr.locals
    have hnot_c : ∀ p ∈ L0.entries, p.1 ≠ curLoc := list_perm_not_mem_fst hperm fun p hp => by
      cases hp with
      | head => exact hcr.symm
      | tail _ hm => intro h; exact hca (h ▸ (List.of_mem_zip hm).1)
    have hnot_p : ∀ p ∈ L0.entries, p.1 ≠ prevLoc := list_perm_not_mem_fst hperm fun p hp => by
      cases hp with
      | head => exact hpr.symm
      | tail _ hm => intro h; exact hpa (h ▸ (List.of_mem_zip hm).1)
    have hnot_n : ∀ p ∈ L0.entries, p.1 ≠ nextLoc := list_perm_not_mem_fst hperm fun p hp => by
      cases hp with
      | head => exact hnr.symm
      | tail _ hm => intro h; exact hna (h ▸ (List.of_mem_zip hm).1)
    let fr1 : StackFrame (BasicMem T) := { callee_fr with next_stmt := Int.ofNat valStmts.length }
    have hblk0_1 : fr1.func.blocks.get fr1.next_block = some b0 := by simp [fr1, hfunc, hnb]; exact hblk0
    have hne1 : (fr1.next_stmt == b0.statements.len) = false := by
      simp only [fr1, hb0_stmts, SpecList.len, List.length_append, List.length_cons, List.length_nil]
      exact beq_false_of_ne (fun h => by simp only [Int.ofNat_eq_natCast] at h; omega)
    have hstmt1 : b0.statements.indexAtM fr1.next_stmt = .ret (.StorageLive curLoc) := by
      apply indexAtM_nat_eq; rw [hb0_stmts]; simp
    iapply (cfg_step_storageLive_int env TermPost tid exits (callers ++ [caller_fr]) fr1 up b0
      curLoc int_ty psz pal hblk0_1 hne1 hstmt1 (by simp [fr1, hfunc]; exact hcur_ty) hlay_opt hvsz hnot_c)
    inext; iintro %cid %curPtr %hcprov #Hc_info Halive_c Hcur_u
    let L1 := L0.insertOnly curLoc curPtr
    let fr2 : StackFrame (BasicMem T) := { fr1 with locals := L1, next_stmt := fr1.next_stmt + 1 }
    have hblk0_2 : fr2.func.blocks.get fr2.next_block = some b0 := by simp [fr2, fr1, hfunc, hnb]; exact hblk0
    have hne2 : (fr2.next_stmt == b0.statements.len) = false := by
      simp only [fr2, fr1, hb0_stmts, SpecList.len, List.length_append, List.length_cons, List.length_nil]
      exact beq_false_of_ne (fun h => by simp only [Int.ofNat_eq_natCast] at h; omega)
    have hstmt2 : b0.statements.indexAtM fr2.next_stmt = .ret (.StorageLive prevLoc) := by
      simp only [fr2, fr1]
      rw [show Int.ofNat valStmts.length + 1 = Int.ofNat (valStmts.length + 1) from by
        simp only [Int.ofNat_eq_natCast]; omega]
      apply indexAtM_nat_eq; rw [hb0_stmts]; simp
    have hnot_p1 : ∀ p ∈ L1.entries, p.1 ≠ prevLoc := hnot_mem_ins hnot_c hcp hnot_p
    iapply (cfg_step_storageLive_int env TermPost tid exits (callers ++ [caller_fr]) fr2 up b0
      prevLoc int_ty psz pal hblk0_2 hne2 hstmt2 (by simp [fr2, fr1, hfunc]; exact hprev_ty) hlay_opt hvsz hnot_p1)
    inext; iintro %pid %prevPtr %hpprov #Hp_info Halive_p Hprev_u
    let L2 := L1.insertOnly prevLoc prevPtr
    let fr3 : StackFrame (BasicMem T) := { fr2 with locals := L2, next_stmt := fr2.next_stmt + 1 }
    have hblk0_3 : fr3.func.blocks.get fr3.next_block = some b0 := by simp [fr3, fr2, fr1, hfunc, hnb]; exact hblk0
    have hne3 : (fr3.next_stmt == b0.statements.len) = false := by
      simp only [fr3, fr2, fr1, hb0_stmts, SpecList.len, List.length_append, List.length_cons, List.length_nil]
      exact beq_false_of_ne (fun h => by simp only [Int.ofNat_eq_natCast] at h; omega)
    have hstmt3 : b0.statements.indexAtM fr3.next_stmt = .ret (.StorageLive nextLoc) := by
      simp only [fr3, fr2, fr1]
      rw [show Int.ofNat valStmts.length + 1 + 1 = Int.ofNat (valStmts.length + 2) from by
        simp only [Int.ofNat_eq_natCast]; omega]
      apply indexAtM_nat_eq; rw [hb0_stmts]; simp
    have hnot_n1 : ∀ p ∈ L1.entries, p.1 ≠ nextLoc := hnot_mem_ins hnot_c hcn hnot_n
    have hnot_n2 : ∀ p ∈ L2.entries, p.1 ≠ nextLoc := hnot_mem_ins hnot_p1 hpn hnot_n1
    iapply (cfg_step_storageLive_int env TermPost tid exits (callers ++ [caller_fr]) fr3 up b0
      nextLoc int_ty psz pal hblk0_3 hne3 hstmt3 (by simp [fr3, fr2, fr1, hfunc]; exact hnext_ty) hlay_opt hvsz hnot_n2)
    inext; iintro %nid %nextPtr %hnprov #Hn_info Halive_n Hnext_u
    let L3 := L2.insertOnly nextLoc nextPtr
    let fr4 : StackFrame (BasicMem T) := { fr3 with locals := L3, next_stmt := fr3.next_stmt + 1 }
    -- Lift `frame_args_pts` from `callee_fr` to `fr4` (`L3`)
    have hargs4_l : frame_args_pts T env callee_fr callee_fr.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] ⊢@{IProp GF}
        frame_args_pts T env fr4 fr4.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
      have h1 := frame_args_pts_insertOnly_fresh (GF := GF) env callee_fr { callee_fr with locals := L1 }
        callee_fr.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)]
        curLoc curPtr rfl rfl (by rw [hfunc]; exact hca)
      have h2 := frame_args_pts_insertOnly_fresh (GF := GF) env { callee_fr with locals := L1 }
        { callee_fr with locals := L2 } callee_fr.func.args [p0, p1]
        [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] prevLoc prevPtr rfl rfl (by rw [hfunc]; exact hpa)
      have h3 := frame_args_pts_insertOnly_fresh (GF := GF) env { callee_fr with locals := L2 } fr4
        callee_fr.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)]
        nextLoc nextPtr rfl rfl (by rw [hfunc]; exact hna)
      exact h1.trans (h2.trans h3)
    ihave Hargs4 := hargs4_l $$ Hargs
    -- Step `bb0.terminator`: `.Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1)`
    have hblk0_4 : fr4.func.blocks.get fr4.next_block = some b0 := by simp [fr4, fr3, fr2, fr1, hfunc, hnb]; exact hblk0
    have heq4 : (fr4.next_stmt == b0.statements.len) = true := by
      simp only [fr4, fr3, fr2, fr1, hb0_stmts, SpecList.len, List.length_append, List.length_cons,
        List.length_nil, beq_iff_eq, Int.ofNat_eq_natCast]; omega
    have hfty_cur4 : fr4.func.locals.get curLoc = some (.Int int_ty) := by
      simp [fr4, fr3, fr2, fr1, hfunc]; exact hcur_ty
    have hloc_cur4 : fr4.locals.get curLoc = some curPtr := by
      change L3.get curLoc = some curPtr
      rw [specMap_get_insertOnly_ne _ hcn.symm _, specMap_get_insertOnly_ne _ hcp.symm _, specMap_get_insertOnly_self]
    iapply (cfg_region_wp_specialOp_intrinsic hwide env TermPost tid exits (callers ++ [caller_fr]) fr4 up
      b0 .AtomicLoad [.Load (.Local ptrLoc)] curLoc curPtr (.Int int_ty) bb1 hblk0_4 heq4 hb0_term
      hfty_cur4 hloc_cur4 hwf_int)
    inext
    have hargs_fr4 : fr4.func.args = [ptrLoc, valLoc] := by simp [fr4, fr3, fr2, fr1, hfunc]; exact hargs
    have hfty_ptr4 : fr4.func.locals.get ptrLoc = some ptrTy := by simp [fr4, fr3, fr2, fr1, hfunc]; exact hptr_ty
    have hfty_val4 : fr4.func.locals.get valLoc = some (.Int int_ty) := by simp [fr4, fr3, fr2, fr1, hfunc]; exact hval_ty
    have hsplit0 : [ptrLoc, valLoc].zip ([p0, p1].zip
          ([(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] : SpecList (Value (BasicProvenance Unit) × Ty))) =
        [] ++ (ptrLoc, (p0, (.Ptr (ptr.widen none), ap))) :: [(valLoc, (p1, (.Int deltaVal, av)))] := rfl
    let th4 : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr4], state := .Enabled, unwind_payloads := up }
    iapply (iwp_evalValueMap_cons (threadWP env TermPost) NoErrPost tid env th4 (.Load (.Local ptrLoc)) [])
    have Hld0 : frame_args_pts T env fr4 fr4.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] ⊢
        WPi (embedLangStep tid (th4.evalValueLang env (.Load (.Local ptrLoc))).run) @>
          langH T (threadWP env TermPost) NoErrPost; ⊤
          {{ res, ⌜res = ((.Ptr (ptr.widen none), ptrTy), th4)⌝ ∗
            val_valid T env (.Ptr (ptr.widen none)) ptrTy ∗
            frame_args_pts T env fr4 fr4.func.args [p0, p1] [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] }} := by
      unfold frame_args_pts; rw [hargs_fr4, hsplit0]
      exact iwp_evalValue_load_frame_arg_split (threadWP env TermPost) NoErrPost tid fr4
        (callers ++ [caller_fr]) up env [] [(valLoc, (p1, (.Int deltaVal, av)))] ptrLoc p0
        (.Ptr (ptr.widen none)) ap ptrTy hfty_ptr4 hwf_ptr hptr_no hc0
    ihave Hld0' := Hld0 $$ Hargs4
    iapply wpi_wand $$ Hld0'
    iintro %r_p ⟨%hr_p, #Hv_ptr, Hargs5⟩; rcases r_p with ⟨vp, thp⟩; rcases Prod.mk.inj hr_p with ⟨rfl, rfl⟩
    iapply (iwp_evalValueMap_nil (threadWP env TermPost) NoErrPost tid env th4)
    iapply (iwp_evalIntrinsic_atomicLoad_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
      th4 env ptr ptrTy int_ty size tyAlign atomicAlign hlay hab hmax hal _)
    ihave Hopen0 := HloadVS $$ HR
    icases Hopen0 with ⟨%E, Hopen0⟩; iexists E
    imod Hopen0 with ⟨%dq, %c0, Hpts0, Hclose0⟩; imodintro
    ihave ⟨#Hv_c0, Hpts0'⟩ :=
      place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq (.Int c0) (.Int int_ty) $$ Hpts0
    iexists dq, c0; isplitl [Hpts0']; · iexact Hpts0'
    iintro Hpts0''; ihave Hupd0 := Hclose0 $$ Hpts0''; imod Hupd0 with HR0; imodintro
    isplitr; · (ipureintro; rfl)
    isplitr; · iexact Hv_c0
    isplitl [Hcur_u]; · iexact Hcur_u
    iintro Hcur_pts0
    -- Loop invariant on `bb1`
    let fr_loop : StackFrame (BasicMem T) := { callee_fr with next_block := bb1, next_stmt := 0, locals := L3 }
    let th_loop : Thread (BasicMem T) := { stack := (callers ++ [caller_fr]) ++ [fr_loop], state := .Enabled, unwind_payloads := up }
    have hfr_jump1 : fr4.jumpToBlock bb1 = fr_loop := rfl
    rw [hfr_jump1]
    let StaticRes : IProp GF := iprop(
      place_pts_uninit T env { ptr := ret_ptr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
      place_pts_uninit T env { ptr := caller_ret_ptr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
      alloc_alive (T := T) rid .Stack rsz (.own 1) ∗
      alloc_alive (T := T) cid .Stack psz (.own 1) ∗
      alloc_alive (T := T) pid .Stack psz (.own 1) ∗
      alloc_alive (T := T) nid .Stack psz (.own 1))
    let Inv : Thread (BasicMem T) → IProp GF := fun th => iprop(
      ∃ curVal : Int,
        ⌜th = th_loop⌝ ∗
        R ∗
        place_pts T env { ptr := curPtr.widen none, aligned := true } (.own 1) (.Int curVal) (.Int int_ty) ∗
        place_pts_uninit T env { ptr := prevPtr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
        place_pts_uninit T env { ptr := nextPtr.widen none, aligned := true } (.own 1) (.Int int_ty) ∗
        frame_args_pts T env fr_loop fr_loop.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] ∗
        StaticRes)
    have hargs_loop0 : @frame_args_pts T _ GF _ env fr4 fr4.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] =
        @frame_args_pts T _ GF _ env fr_loop fr_loop.func.args [p0, p1]
          [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
      rw [show fr4.func.args = fr_loop.func.args from rfl]
      exact frame_args_pts_ext (GF := GF) env fr4 fr_loop _ _ _ rfl rfl
    iapply (cfg_region_wp_loop env TermPost tid bb1 Inv exits)
    · imodintro
      iintro %th_l %_ ⟨%curVal, %hth_l, HR_l, Hcur_l, Hprev_ul, Hnext_ul, Hargs_l, Hstat_l⟩ IH
      subst th_l
      -- `bb1` stmt 0: `nextLoc := casLoopNextValExpr op curLoc valLoc`
      have hblk_b1 : fr_loop.func.blocks.get fr_loop.next_block = some b1 := by simp [fr_loop, hfunc]; exact hblk1
      have hne_b1 : (fr_loop.next_stmt == b1.statements.len) = false := by
        simp [fr_loop, hb1_stmts, SpecList.len]
      have hstmt_b1 : b1.statements.indexAtM fr_loop.next_stmt =
          .ret (.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)) := by
        simp [fr_loop, hb1_stmts]; rfl
      iapply (cfg_region_wp_stmt_wp env TermPost tid exits (callers ++ [caller_fr]) fr_loop up b1
        (.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)) hblk_b1 hne_b1 hstmt_b1)
      inext
      iapply (iwp_evalStatement_assign (threadWP env TermPost) NoErrPost tid th_loop env _ _ _ _ .rfl)
      have hfty_next_l : fr_loop.func.locals.get nextLoc = some (.Int int_ty) := by
        simp [fr_loop, hfunc]; exact hnext_ty
      have hloc_next_l : fr_loop.locals.get nextLoc = some nextPtr := specMap_get_insertOnly_self _ _ _
      iapply wpi_wand
      · iapply (iwp_evalPlace_local (threadWP env TermPost) NoErrPost tid (Ms := ⊤) th_loop env
          nextLoc fr_loop (.Int int_ty) nextPtr (Thread.curFrame_append_singleton _ _ _ _) hfty_next_l hloc_next_l)
        itrivial
      iintro %r_np %hr_np; rcases r_np with ⟨⟨np, nty⟩, th_np⟩; rcases Prod.mk.inj hr_np with ⟨hrnp, rfl⟩
      rcases Prod.mk.inj hrnp with ⟨rfl, rfl⟩
      have hargs_frl : fr_loop.func.args = [ptrLoc, valLoc] := by simp [fr_loop, hfunc]; exact hargs
      have hfty_val_l : fr_loop.func.locals.get valLoc = some (.Int int_ty) := by
        simp [fr_loop, hfunc]; exact hval_ty
      have hfty_cur_l : fr_loop.func.locals.get curLoc = some (.Int int_ty) := by
        simp [fr_loop, hfunc]; exact hcur_ty
      have hloc_cur_l : fr_loop.locals.get curLoc = some curPtr := hloc_cur4
      ihave Hnv := iwp_evalCasLoopNextVal (threadWP env TermPost) NoErrPost tid fr_loop
        (callers ++ [caller_fr]) up env op ptrLoc valLoc curLoc int_ty ap av p0 p1 curPtr
        (.Ptr (ptr.widen none)) curVal deltaVal hargs_frl hfty_val_l hfty_cur_l hloc_cur_l
        hwf_int hc1 $$ [Hcur_l Hargs_l]
      · isplitl [Hcur_l]; · iexact Hcur_l
        iexact Hargs_l
      iapply wpi_wand $$ Hnv
      iintro %r_nv ⟨⟨%hr_nv, %hdrep⟩, Hcur_l', Hargs_l'⟩
      rcases r_nv with ⟨⟨nv, nvt⟩, th_nv⟩; rcases Prod.mk.inj hr_nv with ⟨hrnv, rfl⟩
      rcases Prod.mk.inj hrnv with ⟨rfl, rfl⟩
      let nextVal := evalCasLoopOp op curVal deltaVal int_ty
      isplitr; · (ipureintro; exact ⟨rfl, hwide, hwf_int⟩)
      isplitl [Hnext_ul]; · iexact Hnext_ul
      isplitr
      · iapply (val_valid_int_of_canRepresent env _ int_ty
          (evalCasLoopOp_canRepresent op curVal deltaVal int_ty hdrep hint_pos))
        itrivial
      iintro Hnext_l
      let fr_b1_1 : StackFrame (BasicMem T) := { fr_loop with next_stmt := fr_loop.next_stmt + 1 }
      iexists (callers ++ [caller_fr]), fr_loop; isplitr; · (ipureintro; exact ⟨rfl, rfl⟩)
      -- `bb1.terminator`: `AtomicCompareExchange`
      have hblk_b1_1 : fr_b1_1.func.blocks.get fr_b1_1.next_block = some b1 := by
        simp [fr_b1_1, fr_loop, hfunc]; exact hblk1
      have heq_b1_1 : (fr_b1_1.next_stmt == b1.statements.len) = true := by
        simp [fr_b1_1, fr_loop, hb1_stmts, SpecList.len]
      have hfty_prev_1 : fr_b1_1.func.locals.get prevLoc = some (.Int int_ty) := by
        simp [fr_b1_1, fr_loop, hfunc]; exact hprev_ty
      have hloc_prev_1 : fr_b1_1.locals.get prevLoc = some prevPtr := by
        change L3.get prevLoc = some prevPtr
        rw [specMap_get_insertOnly_ne _ hpn.symm _, specMap_get_insertOnly_self]
      iapply (cfg_region_wp_specialOp_intrinsic hwide env TermPost tid exits (callers ++ [caller_fr]) fr_b1_1 up
        b1 .AtomicCompareExchange [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)]
        prevLoc prevPtr (.Int int_ty) bb2 hblk_b1_1 heq_b1_1 hb1_term hfty_prev_1 hloc_prev_1 hwf_int)
      inext
      have hargs_b1_1 : fr_b1_1.func.args = [ptrLoc, valLoc] := hargs_frl
      have hfty_ptr_1 : fr_b1_1.func.locals.get ptrLoc = some ptrTy := by
        simp [fr_b1_1, fr_loop, hfunc]; exact hptr_ty
      have hfty_cur_1 : fr_b1_1.func.locals.get curLoc = some (.Int int_ty) := hfty_cur_l
      have hfty_next_1 : fr_b1_1.func.locals.get nextLoc = some (.Int int_ty) := hfty_next_l
      have hloc_cur_1 : fr_b1_1.locals.get curLoc = some curPtr := hloc_cur_l
      have hloc_next_1 : fr_b1_1.locals.get nextLoc = some nextPtr := hloc_next_l
      have hargs_1_eq : @frame_args_pts T _ GF _ env fr_loop fr_loop.func.args [p0, p1]
            [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] =
          @frame_args_pts T _ GF _ env fr_b1_1 fr_b1_1.func.args [p0, p1]
            [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
        rw [show fr_loop.func.args = fr_b1_1.func.args from rfl]
        exact frame_args_pts_ext (GF := GF) env fr_loop fr_b1_1 _ _ _ rfl rfl
      ihave Hcas_args := iwp_evalCasArgs (threadWP env TermPost) NoErrPost tid fr_b1_1
        (callers ++ [caller_fr]) up env ptrLoc valLoc curLoc nextLoc ptrTy int_ty ap av
        p0 p1 curPtr nextPtr ptr curVal deltaVal nextVal
        hargs_b1_1 hfty_ptr_1 hfty_cur_1 hfty_next_1 hloc_cur_1 hloc_next_1
        hwf_ptr hptr_no hwf_int hc0 $$ [Hcur_l' Hnext_l Hargs_l']
      · isplitl [Hcur_l']; · iexact Hcur_l'
        isplitl [Hnext_l]; · iexact Hnext_l
        rw [← hargs_1_eq]; iexact Hargs_l'
      iapply wpi_wand $$ Hcas_args
      iintro %r_ca ⟨%hr_ca, Hcur_l2, Hnext_l2, Hargs_l2⟩
      rcases r_ca with ⟨ca_args, th_ca⟩; rcases Prod.mk.inj hr_ca with ⟨rfl, rfl⟩
      let th_b1_1 : Thread (BasicMem T) :=
        { stack := (callers ++ [caller_fr]) ++ [fr_b1_1], state := .Enabled, unwind_payloads := up }
      iapply (iwp_evalIntrinsic_atomicCompareExchange_place (threadWP env TermPost) NoErrPost tid (Ms := ⊤)
        th_b1_1 env ptr ptrTy int_ty curVal nextVal size tyAlign atomicAlign hlay hab hmax hal
        (evalCasLoopOp_canRepresent op curVal deltaVal int_ty hdrep hint_pos) _)
      ihave Hopen_cas := HcasVS $$ %curVal HR_l
      icases Hopen_cas with ⟨%E, Hopen_cas⟩; iexists E
      imod Hopen_cas with ⟨%dq, %oldVal, %hdq, Hpts_cas, Hclose_cas⟩; imodintro
      ihave ⟨#Hv_old, Hpts_cas'⟩ :=
        place_pts_val_valid env { ptr := ptr.widen none, aligned := true } dq (.Int oldVal) (.Int int_ty) $$ Hpts_cas
      iexists dq, oldVal; isplitr; · (ipureintro; exact hdq)
      isplitl [Hpts_cas']; · iexact Hpts_cas'
      iintro Hpts_cas''; ihave Hupd_cas := Hclose_cas $$ Hpts_cas''; imod Hupd_cas with Hres_vs; imodintro
      isplitr; · (ipureintro; rfl)
      isplitr; · iexact Hv_old
      isplitl [Hprev_ul]; · iexact Hprev_ul
      iintro Hprev_l
      -- `bb2`: switch on `prevLoc == curLoc`
      let fr_b2 : StackFrame (BasicMem T) := fr_b1_1.jumpToBlock bb2
      have hblk_b2 : fr_b2.func.blocks.get fr_b2.next_block = some b2 := by
        simp [fr_b2, StackFrame.jumpToBlock, fr_b1_1, fr_loop, hfunc]; exact hblk2
      have heq_b2 : (fr_b2.next_stmt == b2.statements.len) = true := by
        simp [fr_b2, StackFrame.jumpToBlock, hb2_stmts, SpecList.len]
      iapply (cfg_region_wp_switch_wp env TermPost tid exits (callers ++ [caller_fr]) fr_b2 up b2 _ cases bb3
        hblk_b2 heq_b2 hb2_term)
      inext
      have hfty_prev_2 : fr_b2.func.locals.get prevLoc = some (.Int int_ty) := hfty_prev_1
      have hfty_cur_2 : fr_b2.func.locals.get curLoc = some (.Int int_ty) := hfty_cur_l
      have hloc_prev_2 : fr_b2.locals.get prevLoc = some prevPtr := hloc_prev_1
      have hloc_cur_2 : fr_b2.locals.get curLoc = some curPtr := hloc_cur_l
      ihave Heq_u8 := iwp_evalCasEqU8 (threadWP env TermPost) NoErrPost tid fr_b2
        (callers ++ [caller_fr]) up env prevLoc curLoc int_ty prevPtr curPtr oldVal curVal
        hfty_prev_2 hfty_cur_2 hloc_prev_2 hloc_cur_2 hwf_int $$ [Hprev_l Hcur_l2]
      · isplitl [Hprev_l]; · iexact Hprev_l
        iexact Hcur_l2
      iapply wpi_wand $$ Heq_u8
      iintro %r_sw ⟨%hr_sw, Hprev_l2, Hcur_l3⟩
      rcases r_sw with ⟨⟨sw_v, sw_t⟩, th_sw⟩; rcases Prod.mk.inj hr_sw with ⟨hrsw, rfl⟩
      rcases Prod.mk.inj hrsw with ⟨rfl, rfl⟩
      by_cases hdec : curVal = oldVal
      · -- Success branch (`curVal = oldVal`) -> `bb4`
        have hq_cast : (if curVal = oldVal then Q oldVal else R) ⊢ Q oldVal := by
          simp only [hdec, ↓reduceIte]; exact .rfl
        ihave HQ := hq_cast $$ Hres_vs
        let fr_b4 : StackFrame (BasicMem T) := fr_b2.jumpToBlock bb4
        have hjump_b4 : ({ stack := (callers ++ [caller_fr]) ++ [fr_b2], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((cases.get (if decide (curVal = oldVal) then 1 else 0)).getD bb3) =
            .ret { stack := (callers ++ [caller_fr]) ++ [fr_b4], state := .Enabled, unwind_payloads := up } := by
          simp only [decide_eq_true hdec, ↓reduceIte, hcases1, Option.getD_some]
          exact Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_b2 .Enabled up bb4
        iexists (if decide (curVal = oldVal) then 1 else 0),
          { stack := (callers ++ [caller_fr]) ++ [fr_b4], state := .Enabled, unwind_payloads := up }
        isplitr; · (ipureintro; exact ⟨rfl, hjump_b4, rfl⟩)
        icases Hstat_l with ⟨Hr_ul, Hcret_l, Halive_r_l, Halive_c_l, Halive_p_l, Halive_n_l⟩
        -- `bb4` stmt 0: `ret := *prevLoc`
        have hblk_b4_0 : fr_b4.func.blocks.get fr_b4.next_block = some b4 := by
          simp [fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]; exact hblk4
        have hfty_ret_4 : fr_b4.func.locals.get func.ret = some (.Int int_ty) := by
          simp [fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]; exact hret_ty
        have hloc_ret_4 : fr_b4.locals.get func.ret = some ret_ptr := by
          change L3.get func.ret = some ret_ptr
          rw [specMap_get_insertOnly_ne _ hnr _, specMap_get_insertOnly_ne _ hpr _, specMap_get_insertOnly_ne _ hcr _]
          simpa [L0, hfunc] using hr_loc
        iapply (cfg_step_assign_int_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr_b4 up b4
          func.ret prevLoc int_ty ret_ptr prevPtr oldVal hblk_b4_0
          (by simp [fr_b4, StackFrame.jumpToBlock, hb4_stmts, SpecList.len])
          (by simp [fr_b4, StackFrame.jumpToBlock, hb4_stmts]; rfl)
          hfty_ret_4 hfty_prev_2 hloc_ret_4 hloc_prev_2 hwf_int)
        isplitl [Hr_ul]; · iexact Hr_ul
        isplitl [Hprev_l2]; · iexact Hprev_l2
        inext; iintro Hr_pts Hprev_l3
        let fr_b4_1 : StackFrame (BasicMem T) := { fr_b4 with next_stmt := fr_b4.next_stmt + 1 }
        -- `bb4` stmt 1..3: `StorageDead curLoc, prevLoc, nextLoc`
        let L_np := (L0.insertOnly prevLoc prevPtr).insertOnly nextLoc nextPtr
        have hL3_c : L3 = L_np.insertOnly curLoc curPtr := by
          show ((L0.insertOnly curLoc curPtr).insertOnly prevLoc prevPtr).insertOnly nextLoc nextPtr = _
          rw [specMap_insertOnly_comm L0 hcp curPtr prevPtr,
            specMap_insertOnly_comm (L0.insertOnly prevLoc prevPtr) hcn curPtr nextPtr]
        have hnot_pn_p := hnot_mem_ins (v := prevPtr) hnot_p hpn hnot_n
        have hnot_p_c := hnot_mem_ins (v := prevPtr) hnot_p hcp.symm hnot_c
        have hrem_c : fr_b4_1.locals.remove curLoc = (some curPtr, L_np) := by
          change L3.remove curLoc = (some curPtr, L_np)
          rw [hL3_c]; exact specMap_insertOnly_remove_self L_np curLoc curPtr (hnot_mem_ins hnot_pn_p hcn.symm hnot_p_c)
        iapply (cfg_step_storageDead_int env TermPost tid exits (callers ++ [caller_fr]) fr_b4_1 up b4
          curLoc int_ty psz pal curPtr L_np cid curVal hblk_b4_0
          (by simp [fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts, SpecList.len])
          (by simp [fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts]; rfl)
          hfty_cur_2 hlay_ret hrem_c hcprov)
        isplitr; · iexact Hc_info
        isplitl [Halive_c_l]; · iexact Halive_c_l
        isplitl [Hcur_l3]; · iexact Hcur_l3
        inext
        let fr_b4_2 : StackFrame (BasicMem T) := { fr_b4_1 with locals := L_np, next_stmt := fr_b4_1.next_stmt + 1 }
        let L_n := L0.insertOnly nextLoc nextPtr
        have hrem_p : fr_b4_2.locals.remove prevLoc = (some prevPtr, L_n) := by
          change L_np.remove prevLoc = (some prevPtr, L_n)
          dsimp only [L_np, L_n]
          rw [specMap_insertOnly_comm L0 hpn prevPtr nextPtr]
          exact specMap_insertOnly_remove_self (L0.insertOnly nextLoc nextPtr) prevLoc prevPtr
            (hnot_mem_ins hnot_n hpn.symm hnot_p)
        iapply (cfg_step_storageDead_int env TermPost tid exits (callers ++ [caller_fr]) fr_b4_2 up b4
          prevLoc int_ty psz pal prevPtr L_n pid oldVal hblk_b4_0
          (by simp [fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts, SpecList.len])
          (by simp [fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts]; rfl)
          hfty_prev_2 hlay_ret hrem_p hpprov)
        isplitr; · iexact Hp_info
        isplitl [Halive_p_l]; · iexact Halive_p_l
        isplitl [Hprev_l3]; · iexact Hprev_l3
        inext
        let fr_b4_3 : StackFrame (BasicMem T) := { fr_b4_2 with locals := L_n, next_stmt := fr_b4_2.next_stmt + 1 }
        iapply (cfg_step_storageDead_int env TermPost tid exits (callers ++ [caller_fr]) fr_b4_3 up b4
          nextLoc int_ty psz pal nextPtr L0 nid nextVal hblk_b4_0
          (by simp [fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts, SpecList.len])
          (by simp [fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts]; rfl)
          hfty_next_1 hlay_ret (specMap_insertOnly_remove_self L0 nextLoc nextPtr hnot_n) hnprov)
        isplitr; · iexact Hn_info
        isplitl [Halive_n_l]; · iexact Halive_n_l
        isplitl [Hnext_l2]; · iexact Hnext_l2
        inext
        let fr_b4_4 : StackFrame (BasicMem T) := { fr_b4_3 with locals := L0, next_stmt := fr_b4_3.next_stmt + 1 }
        -- `bb4.terminator`: `.Return`
        have hblk_b4_4 : fr_b4_4.func.blocks.get fr_b4_4.next_block = some b4 := hblk_b4_0
        have heq_b4_4 : (fr_b4_4.next_stmt == b4.statements.len) = true := by
          simp [fr_b4_4, fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, hb4_stmts, SpecList.len]
        have hpop_4 : fr_b4_4.stack_pop_action = .BackToCaller (some nb) ub caller_ret_ptr := hspa
        have hfty_ret4 : fr_b4_4.func.locals.get fr_b4_4.func.ret = some (.Int int_ty) := by
          simp [fr_b4_4, fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]
          exact hret_ty
        have hloc_ret4 : fr_b4_4.locals.get fr_b4_4.func.ret = some ret_ptr := by
          simpa [fr_b4_4, fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc, L0] using hr_loc
        have hperm4 : List.Perm fr_b4_4.locals.entries ((fr_b4_4.func.ret, ret_ptr) :: fr_b4_4.func.args.zip [p0, p1]) := by
          have hfn4 : fr_b4_4.func = func := by
            simp [fr_b4_4, fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]
          rw [hfn4]; exact hperm
        have hlen1_4 : fr_b4_4.func.args.length = [p0, p1].length := by
          have hfn4 : fr_b4_4.func = func := by
            simp [fr_b4_4, fr_b4_3, fr_b4_2, fr_b4_1, fr_b4, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]
          rw [hfn4, hlen_args, hlen_ptrs]
        have hargs_b4_l : frame_args_pts T env fr_b1_1 fr_b1_1.func.args [p0, p1]
              [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] ⊢@{IProp GF}
            frame_args_pts T env fr_b4_4 fr_b4_4.func.args [p0, p1]
              [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
          have h1 := frame_args_pts_uninsertOnly_fresh (GF := GF) env fr_b1_1
            { fr_b1_1 with locals := L2 } fr_b1_1.func.args [p0, p1]
            [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] nextLoc nextPtr rfl rfl
            (by simp [fr_b1_1, fr_loop, hfunc]; exact hna)
          have h2 := frame_args_pts_uninsertOnly_fresh (GF := GF) env { fr_b1_1 with locals := L2 }
            { fr_b1_1 with locals := L1 } fr_b1_1.func.args [p0, p1]
            [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] prevLoc prevPtr rfl rfl
            (by simp [fr_b1_1, fr_loop, hfunc]; exact hpa)
          have h3 := frame_args_pts_uninsertOnly_fresh (GF := GF) env { fr_b1_1 with locals := L1 }
            fr_b4_4 fr_b1_1.func.args [p0, p1]
            [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] curLoc curPtr rfl rfl
            (by simp [fr_b1_1, fr_loop, hfunc]; exact hca)
          exact h1.trans (h2.trans (by rw [show fr_b4_4.func.args = fr_b1_1.func.args from rfl]; exact h3))
        ihave Hargs_ret := hargs_b4_l $$ Hargs_l2
        rw [show (callers ++ [caller_fr]) ++ [fr_b4_4] = callers ++ [caller_fr, fr_b4_4] from by simp]
        iapply (cfg_region_wp_specialOp_return hwide env TermPost tid caller_fr fr_b4_4 callers up
          b4 nb ub caller_ret_ptr ret_ptr (.Int int_ty) (.Int oldVal) [p0, p1] _ Post
          hblk_b4_4 heq_b4_4 hb4_term hpop_4 hfty_ret4 hloc_ret4 hperm4 hlen1_4 hlen_ptrs hwf_int hno_int)
        isplitl [HQ]
        · iexists oldVal; isplitr; · (ipureintro; rfl)
          iexact HQ
        isplitr; · iexact Hv_old
        isplitl [Halive_r_l]
        · iexists rid, rsz, ral; isplitr; · (ipureintro; exact ⟨hr_prov, hr_lay⟩)
          isplitr; · iexact Hr_info
          iexact Halive_r_l
        isplitl [Hr_pts]; · iexact Hr_pts
        isplitl [Hargs_ret]; · iexact Hargs_ret
        iexact Hcret_l
      · -- Retry branch (`curVal ≠ oldVal`) -> `bb3` -> `bb1`
        have hr_cast : (if curVal = oldVal then Q oldVal else R) ⊢ R := by
          simp only [hdec, ↓reduceIte]; exact .rfl
        ihave HR_back := hr_cast $$ Hres_vs
        let fr_b3 : StackFrame (BasicMem T) := fr_b2.jumpToBlock bb3
        have hjump_b3 : ({ stack := (callers ++ [caller_fr]) ++ [fr_b2], state := .Enabled, unwind_payloads := up } :
              Thread (BasicMem T)).jumpToBlock ((cases.get (if decide (curVal = oldVal) then 1 else 0)).getD bb3) =
            .ret { stack := (callers ++ [caller_fr]) ++ [fr_b3], state := .Enabled, unwind_payloads := up } := by
          simp only [decide_eq_false hdec, Bool.false_eq_true, ↓reduceIte, hcases0, Option.getD_none]
          exact Thread.jumpToBlock_append_singleton (callers ++ [caller_fr]) fr_b2 .Enabled up bb3
        iexists (if decide (curVal = oldVal) then 1 else 0),
          { stack := (callers ++ [caller_fr]) ++ [fr_b3], state := .Enabled, unwind_payloads := up }
        isplitr; · (ipureintro; exact ⟨rfl, hjump_b3, rfl⟩)
        -- `bb3` stmt 0: `curLoc := *prevLoc`
        have hblk_b3_0 : fr_b3.func.blocks.get fr_b3.next_block = some b3 := by
          simp [fr_b3, StackFrame.jumpToBlock, fr_b2, fr_b1_1, fr_loop, hfunc]; exact hblk3
        iapply (cfg_step_assign_int_local hwide env TermPost tid exits (callers ++ [caller_fr]) fr_b3 up b3
          curLoc prevLoc int_ty curPtr prevPtr oldVal hblk_b3_0
          (by simp [fr_b3, StackFrame.jumpToBlock, hb3_stmts, SpecList.len])
          (by simp [fr_b3, StackFrame.jumpToBlock, hb3_stmts]; rfl)
          hfty_cur_2 hfty_prev_2 hloc_cur_2 hloc_prev_2 hwf_int)
        isplitl [Hcur_l3]; · iapply (place_pts_to_uninit T env _ (.own 1) (.Int curVal) (.Int int_ty)) $$ Hcur_l3
        isplitl [Hprev_l2]; · iexact Hprev_l2
        inext; iintro Hcur_new Hprev_l3
        let fr_b3_1 : StackFrame (BasicMem T) := { fr_b3 with next_stmt := fr_b3.next_stmt + 1 }
        -- `bb3.terminator`: `.Goto bb1`
        have hblk_b3_1 : fr_b3_1.func.blocks.get fr_b3_1.next_block = some b3 := hblk_b3_0
        have heq_b3_1 : (fr_b3_1.next_stmt == b3.statements.len) = true := by
          simp [fr_b3_1, fr_b3, StackFrame.jumpToBlock, hb3_stmts, SpecList.len]
        iapply (cfg_region_wp_goto env TermPost tid exits (callers ++ [caller_fr]) fr_b3_1 up b3 bb1
          hblk_b3_1 heq_b3_1 hb3_term)
        inext
        have hj_loop : fr_b3_1.jumpToBlock bb1 = fr_loop := rfl
        rw [hj_loop]
        ihave Hprev_unew := place_pts_to_uninit T env _ (.own 1) (.Int oldVal) (.Int int_ty) $$ Hprev_l3
        ihave Hnext_unew := place_pts_to_uninit T env _ (.own 1) (.Int nextVal) (.Int int_ty) $$ Hnext_l2
        have hargs_loop_back : @frame_args_pts T _ GF _ env fr_b1_1 fr_b1_1.func.args [p0, p1]
              [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] =
            @frame_args_pts T _ GF _ env fr_loop fr_loop.func.args [p0, p1]
              [(.Ptr (ptr.widen none), ap), (.Int deltaVal, av)] := by
          rw [show fr_b1_1.func.args = fr_loop.func.args from rfl]
          exact frame_args_pts_ext (GF := GF) env fr_b1_1 fr_loop _ _ _ rfl rfl
        iapply IH
        · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_loop .Enabled up
        · iexists oldVal; isplitr; · (ipureintro; rfl)
          isplitl [HR_back]; · iexact HR_back
          isplitl [Hcur_new]; · iexact Hcur_new
          isplitl [Hprev_unew]; · iexact Hprev_unew
          isplitl [Hnext_unew]; · iexact Hnext_unew
          isplitl [Hargs_l2]; · rw [← hargs_loop_back]; iexact Hargs_l2
          iexact Hstat_l
    · ipureintro; exact Thread.curBlock?_append_singleton (callers ++ [caller_fr]) fr_loop .Enabled up
    · iexists c0; isplitr; · (ipureintro; rfl)
      isplitl [HR0]; · iexact HR0
      isplitl [Hcur_pts0]; · iexact Hcur_pts0
      isplitl [Hprev_u]; · iexact Hprev_u
      isplitl [Hnext_u]; · iexact Hnext_u
      isplitl [Hargs5]; · rw [← hargs_loop0]; iexact Hargs5
      isplitl [Hr_u]; · iexact Hr_u
      isplitl [Hcret]; · iexact Hcret
      isplitl [Hr_alive]; · iexact Hr_alive
      isplitl [Halive_c]; · iexact Halive_c
      isplitl [Halive_p]; · iexact Halive_p
      iexact Halive_n
  · iexact Hcont

/-- Direct `place_pts` corollary of `fn_spec_specialOp_atomicCasLoop`. -/
theorem fn_spec_specialOp_atomicCasLoop_direct {T : Type} [Target T] (hwide : Target.WidePtrWf T)
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem T)) (TermPost : TerminationInfo → IProp GF)
    (func : Function) (ptrLoc valLoc curLoc prevLoc nextLoc : LocalName)
    (ptrTy : Ty) (int_ty : IntType) (op : CasLoopOp)
    (bb1 bb2 bb3 bb4 : BbName) (cases : SpecMap Int BbName)
    (valStmts : List Statement) (b0 b1 b2 b3 b4 : BasicBlock)
    (ptr : ThinPointer (BasicProvenance Unit)) (oldVal deltaVal : Int)
    (size : Size) (tyAlign atomicAlign : Align)
    (hwf_fn : func.Wf T env.prog) (hvalid_sz : func.localsValidSize T = true)
    (hargs : func.args = [ptrLoc, valLoc])
    (hptr_ty : func.locals.get ptrLoc = some ptrTy) (hptr_no : ptrTy.hasNoSafePtrs = true)
    (hval_ty : func.locals.get valLoc = some (.Int int_ty))
    (hret_ty : func.locals.get func.ret = some (.Int int_ty))
    (hcur_ty : func.locals.get curLoc = some (.Int int_ty))
    (hprev_ty : func.locals.get prevLoc = some (.Int int_ty))
    (hnext_ty : func.locals.get nextLoc = some (.Int int_ty))
    (hcp : curLoc ≠ prevLoc) (hcn : curLoc ≠ nextLoc) (hpn : prevLoc ≠ nextLoc)
    (hcr : curLoc ≠ func.ret) (hpr : prevLoc ≠ func.ret) (hnr : nextLoc ≠ func.ret)
    (hca : curLoc ∉ func.args) (hpa : prevLoc ∉ func.args) (hna : nextLoc ∉ func.args)
    (hblk0 : func.blocks.get func.start = some b0)
    (hb0_stmts : b0.statements = valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc])
    (hb0_term : b0.terminator = .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1))
    (hblk1 : func.blocks.get bb1 = some b1)
    (hb1_stmts : b1.statements = [.Assign (.Local nextLoc) (casLoopNextValExpr op curLoc valLoc)])
    (hb1_term : b1.terminator = .Intrinsic .AtomicCompareExchange
      [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)] (.Local prevLoc) (some bb2))
    (hblk2 : func.blocks.get bb2 = some b2) (hb2_stmts : b2.statements = [])
    (hb2_term : b2.terminator = .Switch (.UnOp (.Cast (.Transmute (.Int ⟨.Unsigned, Size.fromBytesConst 1⟩)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))) cases bb3)
    (hcases0 : cases.get 0 = none) (hcases1 : cases.get 1 = some bb4)
    (hblk3 : func.blocks.get bb3 = some b3)
    (hb3_stmts : b3.statements = [.Assign (.Local curLoc) (.Load (.Local prevLoc))])
    (hb3_term : b3.terminator = .Goto bb1)
    (hblk4 : func.blocks.get bb4 = some b4)
    (hb4_stmts : b4.statements =
      [.Assign (.Local func.ret) (.Load (.Local prevLoc)),
       .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc])
    (hb4_term : b4.terminator = .Return)
    (hval : ∀ args, (∀ p ∈ func.args.zip args,
        (p.1 = ptrLoc → p.2.2 = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
        (p.1 = valLoc → p.2.2 = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))) →
      ValidatableSpecialArgs func valStmts args)
    (hlay : (Ty.Int int_ty).layout T = .ret (.Sized size tyAlign))
    (hab : Align.fromBytes size.bytes = some atomicAlign)
    (hmax : ¬ (size > Target.maxAtomicSize T)) (hal : atomicAlign.isAligned ptr.addr = true) :
    ⊢ fn_spec env TermPost func
      (fun args => iprop(∃ argPtrTy argValTy,
        ⌜args = [(.Ptr (ptr.widen none), argPtrTy), (.Int deltaVal, argValTy)] ∧
          (argPtrTy = ptrTy ∨ IsAbiThinTarget ptrTy) ∧
          (argValTy = .Int int_ty ∨ IsAbiThinTarget (.Int int_ty))⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)))
      (fun v => iprop(⌜v = .Int oldVal⌝ ∗
        place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
          (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))) := by
  let R : IProp GF := place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1) (.Int oldVal) (.Int int_ty)
  let Q : Int → IProp GF := fun v => iprop(⌜v = oldVal⌝ ∗
    place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
      (.Int (evalCasLoopOp op oldVal deltaVal int_ty)) (.Int int_ty))
  refine fn_spec_of_mono env TermPost func _ _ _ _
    (fn_spec_specialOp_atomicCasLoop hwide env TermPost func ptrLoc valLoc curLoc prevLoc nextLoc
      ptrTy int_ty op bb1 bb2 bb3 bb4 cases valStmts b0 b1 b2 b3 b4 ptr deltaVal size tyAlign atomicAlign R Q
      hwf_fn hvalid_sz hargs hptr_ty hptr_no hval_ty hret_ty hcur_ty hprev_ty hnext_ty
      hcp hcn hpn hcr hpr hnr hca hpa hna
      hblk0 hb0_stmts hb0_term hblk1 hb1_stmts hb1_term hblk2 hb2_stmts hb2_term hcases0 hcases1
      hblk3 hb3_stmts hb3_term hblk4 hb4_stmts hb4_term hval hlay hab hmax hal) ?_ ?_
  · intro args; iintro ⟨%ap, %av, %h, Hpts⟩
    iexists ap, av; isplitr; · (ipureintro; exact h)
    isplitl [Hpts]; · iexact Hpts
    isplitr
    · imodintro; iintro HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro; iexact Hpts'
    · imodintro; iintro %curVal HR_in
      iexists ⊤; imodintro; iexists (.own 1), oldVal
      isplitr; · (ipureintro; intro _; rfl)
      isplitl [HR_in]; · iexact HR_in
      iintro Hpts'; imodintro
      by_cases hdec : curVal = oldVal
      · subst hdec
        have hq : place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
              (.Int (if curVal = curVal then evalCasLoopOp op curVal deltaVal int_ty else curVal)) (.Int int_ty) ⊢@{IProp GF}
            Q curVal := by
          simp only [↓reduceIte]; iintro H; isplitr; · (ipureintro; rfl)
          iexact H
        have hres : (if curVal = curVal then Q curVal else R) = Q curVal := by simp
        rw [hres]
        iapply hq; iexact Hpts'
      · have hr : place_pts T env { ptr := ptr.widen none, aligned := true } (.own 1)
              (.Int (if curVal = oldVal then evalCasLoopOp op curVal deltaVal int_ty else oldVal)) (.Int int_ty) ⊢ R := by
          simp only [hdec, ↓reduceIte]; exact .rfl
        have hres : (if curVal = oldVal then Q oldVal else R) = R := by simp [hdec]
        rw [hres]
        iapply hr; iexact Hpts'
  · intro v; iintro ⟨%ov, %hrv, %hov, Hpts'⟩; subst hov
    isplitr; · (ipureintro; exact hrv)
    iexact Hpts'

end AtomicCasLoopSpecs

end LLBC.IrisExt
