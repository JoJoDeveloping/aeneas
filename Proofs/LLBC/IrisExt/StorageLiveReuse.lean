import Proofs.MiniRust.Iris.LangWP
import Proofs.MiniRust.Iris.PlaceAlgebra

/-!
# `StorageLive` Reuse Rules (`LLBC.IrisExt.StorageLiveReuse`)

MiniRust's operational semantics handles `Statement.StorageLive loc` by first calling
`StackFrame.storageDeadLang loc` (deallocating any currently-live stack allocation at `loc`)
and then allocating a fresh stack slot for `loc`.

This module provides:
1. `ty_wf_layout_sized_validSize`: `ty.Wf T prog` + `ty.layout? T = some (.Sized sz al)` implies
   `Target.validSize T sz = true`.
2. `SpecMap` lookup/remove/insertOnly helpers (including `specMapSorted` preservation).
3. `iwp_evalStatement_storageLive_reuse_raw`: `WPi` rule for `.StorageLive loc` when
   `frame.locals.get loc = some old_ptr`, taking raw `alloc_info ∗ alloc_alive ∗ alloc_slice_pts`
   (working uniformly for both `sz = 0` ZSTs and `sz > 0`).
4. `iwp_evalStatement_storageLive_reuse_uninit` and `iwp_evalStatement_storageLive_reuse_pts`:
   corollaries taking `place_pts_uninit` or `place_pts`.
5. `iwp_evalStatement_storageLive_any`: unified rule matching on `frame.locals.get loc` to handle
   both dead (`none`) and already-live (`some old_ptr`) locals.
6. `_sorted` variants when `specMapSorted frame.locals` is maintained, yielding
   `(frame.locals.insert loc new_ptr).2` and preserving `specMapSorted`.
-/

namespace LLBC.IrisExt

open _root_.Iris _root_.Iris.BI _root_.Iris.OFE _root_.Iris.Std _root_.Iris.ProofMode
open _root_.IrisITree
open Specr MiniRust MiniRust.Iris

section TyWfHelpers

private theorem checkTyLayoutWf_sized_validSize (T : Type) [Target T] (prog : Program)
    (ty : Ty) (sz : Size) (al : Align) (hl : ty.layout? T = some (.Sized sz al))
    (h : (do
      let some layout := ty.layout? T | throwWf "Type: invalid layout"
      layout.checkWf T prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == ty.metaKind)
        "Type::meta_kind() must match the Type::layout()'s kind") = Except.ok ()) :
    Target.validSize T sz = true := by
  rw [hl] at h
  dsimp only at h
  obtain ⟨_, hcw, _⟩ := wf_bind_ok _ _ _ h
  unfold LayoutStrategy.checkWf at hcw
  exact ensureWfPure_ok _ _ hcw

theorem ty_wf_layout_sized_validSize (T : Type) [Target T] (prog : Program) (ty : Ty)
    (sz : Size) (al : Align) (hwf : ty.Wf T prog) (hlay : ty.layout? T = some (.Sized sz al)) :
    Target.validSize T sz = true := by
  unfold Ty.Wf at hwf
  have hwf' : ty.checkWf T prog = .ok () := by
    cases hc : ty.checkWf T prog with
    | ok _ => rfl
    | error _ => simp [hc, Except.isOk, Except.toBool] at hwf
  cases ty with
  | Int it =>
    unfold Ty.checkWf at hwf'; obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    exact checkTyLayoutWf_sized_validSize T prog (.Int it) sz al hlay h2
  | Bool =>
    unfold Ty.checkWf at hwf'
    exact checkTyLayoutWf_sized_validSize T prog .Bool sz al hlay hwf'
  | Ptr p =>
    unfold Ty.checkWf at hwf'; obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    exact checkTyLayoutWf_sized_validSize T prog (.Ptr p) sz al hlay h2
  | PatternedPrim inner pat =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ hwf'
    cases inner with
    | Int _ =>
      cases pat with
      | PatternedInt _ =>
        obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
        exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h3
      | PatternedPtrNonNull =>
        obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
    | Ptr pt =>
      cases pt with
      | Raw _ =>
        cases pat with
        | PatternedPtrNonNull =>
          obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
          exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h3
        | PatternedInt _ =>
          obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
      | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
    | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
  | Tuple sized_fields head unsized =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
    dsimp only at h4
    split at h4
    · obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4
      exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h5
    · exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h4
  | Array elem count =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    dsimp only at h2
    cases hel : elem.layout? T with
    | none => rw [hel] at h2; cases h2
    | some lay =>
      rw [hel] at h2
      cases lay with
      | Sized _ _ =>
        obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
        exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h3
      | _ => obtain ⟨_, hbot, _⟩ := wf_bind_ok _ _ _ h2; cases hbot
  | Slice _ =>
    unfold Ty.layout? at hlay
    cases hs : Ty.layout? T _ <;> rw [hs] at hlay
    · cases hlay
    · rename_i l; cases l <;> cases hlay
  | Union _ _ _ _ =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h3
  | Enum _ _ _ _ _ =>
    unfold Ty.checkWf at hwf'
    obtain ⟨_, _, h1⟩ := wf_bind_ok _ _ _ hwf'
    obtain ⟨_, _, h2⟩ := wf_bind_ok _ _ _ h1
    obtain ⟨_, _, h3⟩ := wf_bind_ok _ _ _ h2
    obtain ⟨_, _, h4⟩ := wf_bind_ok _ _ _ h3
    obtain ⟨_, _, h5⟩ := wf_bind_ok _ _ _ h4
    exact checkTyLayoutWf_sized_validSize T prog _ sz al hlay h5
  | TraitObject _ => unfold Ty.layout? at hlay; cases hlay

end TyWfHelpers

section SpecMapHelpers

private theorem ord_then_eq_slr (o : Ordering) : o.then .eq = o := by
  cases o <;> rfl

private instance : Std.OrientedOrd Name where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_slr, ord_then_eq_slr]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd Name where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_slr] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd Name where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_slr]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_slr] at h
    congr 1; exact Std.LawfulEqOrd.eq_of_compare h

private instance : Std.OrientedOrd LocalName where
  eq_swap {a b} := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = ((compare br ar).then .eq).swap
    rw [ord_then_eq_slr, ord_then_eq_slr]
    exact Std.OrientedOrd.eq_swap

private instance : Std.TransOrd LocalName where
  isLE_trans {a b c} hab hbc := by
    cases a with | mk ar => cases b with | mk br => cases c with | mk cr =>
    change Ordering.isLE ((compare ar br).then .eq) = true at hab
    change Ordering.isLE ((compare br cr).then .eq) = true at hbc
    change Ordering.isLE ((compare ar cr).then .eq) = true
    rw [ord_then_eq_slr] at hab hbc ⊢
    exact Std.TransCmp.isLE_trans (cmp := compare) hab hbc

private instance : Std.LawfulEqOrd LocalName where
  compare_self {a} := by
    cases a with | mk ar =>
    change (compare ar ar).then .eq = .eq
    rw [ord_then_eq_slr]
    exact Std.ReflOrd.compare_self
  eq_of_compare {a b} h := by
    cases a with | mk ar => cases b with | mk br =>
    change (compare ar br).then .eq = .eq at h
    rw [ord_then_eq_slr] at h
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

private theorem specMap_remove_nil {K V : Type} [Ord K] (k : K) :
    (SpecMap.mk ([] : List (K × V))).remove k = (none, ⟨[]⟩) := rfl

private theorem specMap_remove_cons {K V : Type} [Ord K] (k : K)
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

theorem specMap_remove_none_snd {K V : Type} [Ord K]
    (m : SpecMap K V) (k : K) (locals' : SpecMap K V)
    (hrem : m.remove k = (none, locals')) : locals' = m := by
  cases m with | mk entries =>
  induction entries generalizing locals' with
  | nil =>
    rw [specMap_remove_nil] at hrem
    injection hrem with _ hl
    exact hl.symm
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons] at hrem
    cases hcmp : compare k ek <;> rw [hcmp] at hrem
    · injection hrem with _ hl; exact hl.symm
    · cases hrem
    · dsimp only at hrem
      cases hres : (SpecMap.mk tl).remove k with
      | mk r tl' =>
        rw [hres] at hrem
        injection hrem with hr hl
        cases hr
        have htl := ih tl' hres
        cases htl
        rw [← hl]

theorem specMap_remove_none_of_get_none {K V : Type} [Ord K] [Std.OrientedOrd K]
    (m : SpecMap K V) (k : K) (hget : m.get k = none) :
    m.remove k = (none, m) := by
  cases m with | mk entries =>
  induction entries with
  | nil => exact specMap_remove_nil k
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    have hneq : (compare ek k == .eq) = false := by
      unfold SpecMap.get List.find? at hget
      cases hc : compare ek k == .eq
      · rfl
      · simp [hc] at hget
    have hget_tl : (SpecMap.mk tl).get k = none := by
      simpa [SpecMap.get, List.find?, hneq] using hget
    rw [specMap_remove_cons]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq =>
      have hswap := Std.OrientedOrd.eq_swap (a := ek) (b := k)
      rw [hcmp] at hswap
      simp [hswap] at hneq
    | gt =>
      dsimp only
      rw [ih hget_tl]

theorem specMap_remove_some_eq_get {K V : Type} [Ord K] [Std.OrientedOrd K]
    (m : SpecMap K V) (k : K) (v1 v2 : V) (locals' : SpecMap K V)
    (hget : m.get k = some v1) (hrem : m.remove k = (some v2, locals')) :
    v2 = v1 := by
  cases m with | mk entries =>
  induction entries generalizing locals' with
  | nil => simp [SpecMap.get] at hget
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons] at hrem
    cases hcmp : compare k ek <;> rw [hcmp] at hrem
    · cases hrem
    · have heq_ek : compare ek k = .eq := by
        have hswap := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at hswap; exact hswap
      simp only [SpecMap.get, List.find?, heq_ek, beq_self_eq_true] at hget
      injection hget with hv1
      injection hrem with hv2 _
      have hev2 : ev = v2 := Option.some.inj hv2
      exact hev2.symm.trans hv1
    · have hne_ek : (compare ek k == .eq) = false := by
        have hswap := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at hswap; simp [hswap]
      simp only [SpecMap.get, List.find?, hne_ek] at hget
      dsimp only at hrem
      cases hres : (SpecMap.mk tl).remove k with
      | mk r tl' =>
        rw [hres] at hrem
        injection hrem with hr _
        subst hr
        exact ih tl' hget hres

theorem specMap_get_insertOnly_self {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    (m.insertOnly k v).get k = some v := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    simp only [SpecMap.get, specMap_insertOnly_nil, List.find?,
      Std.ReflCmp.compare_self, beq_self_eq_true]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    simp only [SpecMap.get, specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt => simp [List.find?, Std.ReflCmp.compare_self]
    | eq => simp [List.find?, Std.ReflCmp.compare_self]
    | gt =>
      have hne : (compare ek k == .eq) = false := by
        have hswap := Std.OrientedOrd.eq_swap (a := ek) (b := k)
        rw [hcmp] at hswap; simp [hswap]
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

theorem specMap_get_remove_ne {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') :
    (m.remove k).2.get k' = m.get k' := by
  cases m with | mk entries =>
  induction entries with
  | nil => simp [specMap_remove_nil]
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq =>
      have heq : k = ek := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      have hncmp : (compare k k' == .eq) = false := by
        cases h : compare k k' <;> simp
        exact absurd (Std.LawfulEqOrd.eq_of_compare h) hne
      simp [SpecMap.get, List.find?, hncmp]
    | gt =>
      dsimp only [SpecMap.get, List.find?] at ih ⊢
      cases compare ek k' <;> simp [ih]

theorem specMap_get_remove_insertOnly_self {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) :
    ((m.remove k).2.insertOnly k v).get k = some v :=
  specMap_get_insertOnly_self (m.remove k).2 k v

theorem specMap_get_remove_insertOnly_ne {K V : Type} [Ord K]
    [Std.OrientedOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) {k k' : K} (hne : k ≠ k') (v : V) :
    ((m.remove k).2.insertOnly k v).get k' = m.get k' := by
  rw [specMap_get_insertOnly_ne (m.remove k).2 hne v, specMap_get_remove_ne m hne]

/-- Strict ascending key order invariant for `SpecMap`. -/
def specMapSorted {K V : Type} [Ord K] (m : SpecMap K V) : Prop :=
  m.entries.Pairwise (fun a b => compare a.1 b.1 == .lt)

theorem specMapSorted_empty {K V : Type} [Ord K] :
    specMapSorted (SpecMap.empty : SpecMap K V) :=
  List.Pairwise.nil

private theorem specMapSorted_cons_iff {K V : Type} [Ord K]
    (ek : K) (ev : V) (tl : List (K × V)) :
    specMapSorted (SpecMap.mk ((ek, ev) :: tl)) ↔
      (∀ p ∈ tl, compare ek p.1 == .lt) ∧ specMapSorted (SpecMap.mk tl) :=
  List.pairwise_cons

private theorem mem_insertOnly_of_mem {K V : Type} [Ord K]
    (k : K) (v : V) (xs : List (K × V)) {p : K × V}
    (hp : p ∈ ((SpecMap.mk xs).insertOnly k v).entries) :
    p = (k, v) ∨ p ∈ xs := by
  induction xs generalizing p with
  | nil =>
    rw [specMap_insertOnly_nil] at hp
    simp only [List.mem_singleton] at hp
    exact Or.inl hp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_insertOnly_cons] at hp
    cases h : compare k ek <;> rw [h] at hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hp')
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hp' with rfl | hp''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hp'')

private theorem mem_remove_of_mem {K V : Type} [Ord K]
    (k : K) (xs : List (K × V)) {p : K × V}
    (hp : p ∈ ((SpecMap.mk xs).remove k).2.entries) :
    p ∈ xs := by
  induction xs with
  | nil => rw [specMap_remove_nil] at hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMap_remove_cons] at hp
    cases h : compare k ek <;> rw [h] at hp
    · exact hp
    · exact List.mem_cons_of_mem _ hp
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hp')

theorem specMapSorted_insertOnly {K V : Type} [Ord K]
    [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) :
    specMapSorted (m.insertOnly k v) := by
  cases m with | mk entries =>
  induction entries with
  | nil =>
    unfold specMapSorted
    rw [specMap_insertOnly_nil]
    exact List.pairwise_singleton _ _
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMapSorted_cons_iff] at hs
    rcases hs with ⟨hhead, htl⟩
    unfold specMapSorted
    rw [specMap_insertOnly_cons]
    cases hcmp : compare k ek with
    | lt =>
      change specMapSorted (SpecMap.mk ((k, v) :: (ek, ev) :: tl))
      rw [specMapSorted_cons_iff]
      refine ⟨?_, (specMapSorted_cons_iff ek ev tl).mpr ⟨hhead, htl⟩⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp [hcmp]
      · have h2 : compare ek p.1 = .lt := beq_iff_eq.mp (hhead p hp)
        simp [Std.TransCmp.lt_trans (cmp := compare) hcmp h2]
    | eq =>
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      exact (specMapSorted_cons_iff k v tl).mpr ⟨hhead, htl⟩
    | gt =>
      change specMapSorted (SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).insertOnly k v).entries))
      rw [specMapSorted_cons_iff]
      refine ⟨?_, ih htl⟩
      intro p hp
      rcases mem_insertOnly_of_mem k v tl hp with rfl | hp'
      · have hswap := Std.OrientedCmp.eq_swap (cmp := compare) (a := ek) (b := k)
        rw [hcmp] at hswap; simp [hswap]
      · exact hhead p hp'

theorem specMapSorted_remove {K V : Type} [Ord K]
    (m : SpecMap K V) (k : K) (hs : specMapSorted m) :
    specMapSorted (m.remove k).2 := by
  cases m with | mk entries =>
  induction entries with
  | nil => rw [specMap_remove_nil]; exact List.Pairwise.nil
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMapSorted_cons_iff] at hs
    rcases hs with ⟨hhead, htl⟩
    rw [specMap_remove_cons]
    cases hcmp : compare k ek with
    | lt => exact (specMapSorted_cons_iff ek ev tl).mpr ⟨hhead, htl⟩
    | eq => exact htl
    | gt =>
      dsimp only
      change specMapSorted (SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).remove k).2.entries))
      rw [specMapSorted_cons_iff]
      refine ⟨?_, ih htl⟩
      intro p hp
      exact hhead p (mem_remove_of_mem k tl hp)

theorem specMap_remove_insertOnly_eq_insert_of_sorted {K V : Type} [Ord K]
    [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : SpecMap K V) (k : K) (v : V) (hs : specMapSorted m) :
    (m.remove k).2.insertOnly k v = (m.insert k v).2 := by
  change (m.remove k).2.insertOnly k v = m.insertOnly k v
  cases m with | mk entries =>
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ek, ev⟩
    rw [specMapSorted_cons_iff] at hs
    rcases hs with ⟨hhead, htl⟩
    rw [specMap_remove_cons]
    cases hcmp : compare k ek with
    | lt => rfl
    | eq =>
      dsimp only
      have heq := Std.LawfulEqOrd.eq_of_compare hcmp
      subst heq
      apply congrArg SpecMap.mk
      change ((SpecMap.mk tl).insertOnly k v).entries =
        ((SpecMap.mk ((k, ev) :: tl)).insertOnly k v).entries
      have h_rhs : ((SpecMap.mk ((k, ev) :: tl)).insertOnly k v).entries = (k, v) :: tl := by
        rw [specMap_insertOnly_cons, Std.ReflOrd.compare_self (a := k)]
      rw [h_rhs]
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
        rcases hd2 with ⟨ek2, ev2⟩
        rw [specMap_insertOnly_cons]
        have hlt : compare k ek2 = .lt := beq_iff_eq.mp (hhead (ek2, ev2) (by simp))
        rw [hlt]
    | gt =>
      dsimp only
      have ih' := ih htl
      have h_entries :
          ((SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).remove k).2.entries)).insertOnly k v).entries =
            ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries := by
        rw [specMap_insertOnly_cons, hcmp, specMap_insertOnly_cons, hcmp]
        exact congrArg ((ek, ev) :: ·) (congrArg SpecMap.entries ih')
      cases h1 : (SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).remove k).2.entries)).insertOnly k v with
      | mk e1 =>
      cases h2 : (SpecMap.mk ((ek, ev) :: tl)).insertOnly k v with
      | mk e2 =>
      congr 1
      have he1 : e1 = ((SpecMap.mk ((ek, ev) :: ((SpecMap.mk tl).remove k).2.entries)).insertOnly k v).entries := by
        rw [h1]
      have he2 : e2 = ((SpecMap.mk ((ek, ev) :: tl)).insertOnly k v).entries := by
        rw [h2]
      exact he1.trans (h_entries.trans he2.symm)

end SpecMapHelpers

section StorageLiveReuse

private theorem storageLiveLang_alloc_cont {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (hidx : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized sz al))
    (hsz : Target.validSize T sz = true) :
    (emp : IProp GF) ⊢
      WPi (embedLangStep tid (do
        let frame1 : StackFrame (BasicMem T) := { frame with locals := locals' }
        let ty_1 ← liftM (frame1.func.locals.indexAtM loc)
        let lay ← liftM (ty_1.layout (Memory.T (BasicMem T)))
        let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
        let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
        let ptr ← triggerMem (.allocate .Stack pointee_size pointee_align)
        let locals'' := frame1.locals.insertOnly loc ptr
        return { frame1 with locals := locals'' }).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with locals := locals'.insertOnly loc new_ptr }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          alloc_slice_pts (T := T) new_id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) }} := by
  iintro _
  dsimp only
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hidx]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized sz al) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized sz al) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Size) = pure sz := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized sz al) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Align) = pure al := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_allocate (T := T) (H := langH T SpawnOblig NoErrPost) Ms Ms .Stack sz al hsz)
  iintro %new_id %new_addr %hb Hinfo Halive Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexists new_id, { addr := new_addr, provenance := some (new_id, ()) }
  isplitr; · ipureintro; exact ⟨rfl, hb.1, hb.2.1, hb.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem storageLiveLang_reuse_core {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hsz : Target.validSize T sz = true)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (frame.storageLiveLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with
              locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          alloc_slice_pts (T := T) new_id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) }} := by
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hlay : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  iintro ⟨#Hinfo, Halive, Hslice⟩
  unfold StackFrame.storageLiveLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  cases hrem : frame.locals.remove loc with
  | mk removed locals' =>
    cases removed with
    | none =>
      ihave Hsd := iwp_stackFrame_storageDeadLang_none SpawnOblig NoErrPost tid (Ms := Ms)
        frame loc ty sz al locals' hidx hlay hrem $$ []
      · itrivial
      iapply wpi_wand $$ Hsd
      iintro %frame1 %hfr; subst hfr
      dsimp only
      iapply (storageLiveLang_alloc_cont SpawnOblig TermPost tid (Ms := Ms)
        frame loc ty sz al locals' hidx hlay hsz)
      itrivial
    | some rem_ptr =>
      have hptr_eq : rem_ptr = old_ptr :=
        specMap_remove_some_eq_get frame.locals loc old_ptr rem_ptr locals' hloc hrem
      subst hptr_eq
      ihave Hsd := iwp_stackFrame_storageDeadLang SpawnOblig NoErrPost tid (Ms := Ms)
        frame loc ty sz al rem_ptr locals' old_id old_bs hidx hlay hrem hprov hlen $$ [Halive Hslice]
      · isplitr; · iexact Hinfo
        isplitl [Halive]; · iexact Halive
        rw [show ({ raw := 0 } : Offset) = Size.ZERO from rfl]
        iexact Hslice
      iapply wpi_wand $$ Hsd
      iintro %frame1 %hfr; subst hfr
      dsimp only
      iapply (storageLiveLang_alloc_cont SpawnOblig TermPost tid (Ms := Ms)
        frame loc ty sz al locals' hidx hlay hsz)
      itrivial

/-- `WPi` rule for `Statement.StorageLive loc` when `loc` is already live
    (`frame.locals.get loc = some old_ptr`), taking raw allocation ownership
    (`alloc_info ∗ alloc_alive ∗ alloc_slice_pts`) and producing a fresh stack
    allocation with `place_pts_raw` of uninitialized bytes. Works uniformly for
    both `sz = 0` (ZST) and `sz > 0`. -/
theorem iwp_evalStatement_storageLive_reuse_raw {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_raw T env { ptr := new_ptr.widen none, aligned := true } (.own 1)
            (List.replicate sz.bytesNat AbstractByte.Uninit) ty }} := by
  have hlay : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  have hsz : Target.validSize T sz = true :=
    ty_wf_layout_sized_validSize T env.prog ty sz al hwf hlay_opt
  iintro Hres
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _
    (iprop(alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs)))
  · iintro Hres'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsl := storageLiveLang_reuse_core SpawnOblig NoErrPost tid (Ms := Ms)
      frame loc ty sz al old_ptr old_id old_bs hfty hlay_opt hsz hloc hprov hlen $$ Hres'
    iapply wpi_wand $$ Hsl
    iintro %frame' ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hfr⟩, #Hinfo, Halive, Hslice⟩
    subst hfr
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure
    iexists new_id, new_ptr
    isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, rfl⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_raw
    iexists new_id, .Stack, new_ptr.addr, sz, al, ⟨0⟩, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, by simpa [ThinPointer.widen] using hnp,
        by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  · iexact Hres

/-- Corollary of `iwp_evalStatement_storageLive_reuse_raw` taking `place_pts_uninit`
    of the old stack local and returning `place_pts_uninit` of the fresh stack local. -/
theorem iwp_evalStatement_storageLive_reuse_uninit {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  conv => lhs; unfold place_pts_uninit place_pts_raw
  iintro ⟨#Hinfo, Halive, Huninit⟩
  icases Huninit with ⟨%old_bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, #Hinfo', Hsl⟩
  have hid : id' = old_id := by
    have : some (id', ()) = some (old_id, ()) := by
      simpa [ThinPointer.widen] using hprov'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  ihave ⟨_, %hba, _, _⟩ :=
    alloc_info_agree old_id .Stack kind' old_ptr.addr ba' sz asz' al aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = Size.ZERO := by
    cases off' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 0 := by
      simpa [Size.bytes, ThinPointer.widen] using hoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hsz_eq : sz' = sz := by
    rw [hlay_opt] at hlay'
    exact (LayoutStrategy.Sized.inj (Option.some.inj hlay')).1.symm
  subst sz'
  ihave Hraw := iwp_evalStatement_storageLive_reuse_raw SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id old_bs
    hstack hfty hlay_opt hwf hloc hprov hlen' $$ [Halive Hsl]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hsl
  iapply wpi_wand $$ Hraw
  iintro %th ⟨%new_id, %new_ptr, %hp, Hni, Hal, Hraw_new⟩
  iexists new_id, new_ptr
  isplitr; · ipureintro; exact hp
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iapply (place_pts_raw_to_uninit T env _ (.own 1) _ ty)
  iexact Hraw_new

/-- Corollary of `iwp_evalStatement_storageLive_reuse_uninit` taking initialized
    `place_pts` of the old stack local and returning `place_pts_uninit` of the fresh
    stack local. -/
theorem iwp_evalStatement_storageLive_reuse_pts {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (v_old : Value (BasicProvenance Unit))
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨#Hinfo, Halive, Hpts⟩
  iapply (iwp_evalStatement_storageLive_reuse_uninit SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hloc hprov)
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_to_uninit T env _ (.own 1) v_old ty) $$ Hpts

/-- Unified `WPi` rule for `Statement.StorageLive loc` covering both dead
    (`frame.locals.get loc = none`) and already-live (`frame.locals.get loc = some old_ptr`)
    locals, working uniformly for both `sz = 0` (ZST) and `sz > 0`. -/
theorem iwp_evalStatement_storageLive_any {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
          alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  cases hget : frame.locals.get loc with
  | none =>
    dsimp only
    have hidx : frame.func.locals.indexAtM loc = .ret ty := by
      dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
    have hlay : ty.layout T = .ret (.Sized sz al) :=
      Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
    have hsz : Target.validSize T sz = true :=
      ty_wf_layout_sized_validSize T env.prog ty sz al hwf hlay_opt
    have hrem : frame.locals.remove loc = (none, frame.locals) :=
      specMap_remove_none_of_get_none frame.locals loc hget
    have hrem2 : (frame.locals.remove loc).2 = frame.locals := by rw [hrem]
    iintro Hemp
    ihave Hsl := iwp_evalStatement_storageLive SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al frame.locals hstack hidx hlay hrem hsz $$ Hemp
    iapply wpi_wand $$ Hsl
    iintro %th ⟨%new_id, %new_addr, ⟨%hgt, %hal, %hinb, %hth⟩, #Hinfo, Halive, Hslice⟩
    let new_ptr : ThinPointer (BasicProvenance Unit) :=
      { addr := new_addr, provenance := some (new_id, ()) }
    iexists new_id, new_ptr
    isplitr; · ipureintro; exact ⟨rfl, hgt, hal, hinb, by rw [hrem2]; exact hth⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_uninit place_pts_raw
    iexists (List.replicate sz.bytesNat AbstractByte.Uninit)
    iexists new_id, .Stack, new_addr, sz, al, ⟨0⟩, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, new_ptr],
        hlay_opt, hlay, hal, List.length_replicate⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  | some old_ptr =>
    dsimp only
    iintro ⟨%old_id, %hprov, Hinfo, Halive, Huninit⟩
    iapply (iwp_evalStatement_storageLive_reuse_uninit SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al old_ptr old_id hstack hfty hlay_opt hwf hget hprov)
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Huninit

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_raw` when
    `specMapSorted frame.locals` holds, simplifying the resulting local map to
    `(frame.locals.insert loc new_ptr).2` and preserving `specMapSorted`. -/
theorem iwp_evalStatement_storageLive_reuse_raw_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_raw T env { ptr := new_ptr.widen none, aligned := true } (.own 1)
            (List.replicate sz.bytesNat AbstractByte.Uninit) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_reuse_raw SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id old_bs
    hstack hfty hlay_opt hwf hloc hprov hlen $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, Hni, Hal, Hraw⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : specMapSorted (frame.locals.insert loc new_ptr).2 :=
    specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Hraw

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_any` when
    `specMapSorted frame.locals` holds, simplifying the resulting local map to
    `(frame.locals.insert loc new_ptr).2` and preserving `specMapSorted`. -/
theorem iwp_evalStatement_storageLive_any_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    (match frame.locals.get loc with
      | none => emp
      | some old_ptr =>
        ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
          alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
          alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_any SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al hstack hfty hlay_opt hwf $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hnp, %hgt, %hal, %hinb, %hth⟩, Hni, Hal, Huninit⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : specMapSorted (frame.locals.insert loc new_ptr).2 :=
    specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Huninit

/-! ### Fresh-ID `StorageLive` Rules (`wpi_mem_allocate_fresh`) -/

private theorem storageLiveLang_alloc_cont_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ids : List AllocId)
    (hidx : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized sz al))
    (hsz : Target.validSize T sz = true) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ⊢
      WPi (embedLangStep tid (do
        let frame1 : StackFrame (BasicMem T) := { frame with locals := locals' }
        let ty_1 ← liftM (frame1.func.locals.indexAtM loc)
        let lay ← liftM (ty_1.layout (Memory.T (BasicMem T)))
        let pointee_size ← liftM (lay.expectSize "WF ensures all locals are sized")
        let pointee_align ← liftM (lay.expectAlign "WF ensures all locals are sized")
        let ptr ← triggerMem (.allocate .Stack pointee_size pointee_align)
        let locals'' := frame1.locals.insertOnly loc ptr
        return { frame1 with locals := locals'' }).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with locals := locals'.insertOnly loc new_ptr }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          alloc_slice_pts (T := T) new_id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) }} := by
  iintro Hinfos
  dsimp only
  have h1 : (liftM (frame.func.locals.indexAtM loc) : LangStepM (BasicMem T) Ty) = pure ty := by
    change Specr.ITree.liftPanic (Functor.map Except.ok _) = _; rw [hidx]; rfl
  have h2 : (liftM (ty.layout (Memory.T (BasicMem T))) : LangStepM (BasicMem T) LayoutStrategy) =
      pure (.Sized sz al) := by
    change Specr.ITree.liftPanic (Functor.map Except.ok (ty.layout T)) = _; rw [hlay]; rfl
  have h3 : (liftM (LayoutStrategy.expectSize (.Sized sz al) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Size) = pure sz := rfl
  have h4 : (liftM (LayoutStrategy.expectAlign (.Sized sz al) "WF ensures all locals are sized") :
      LangStepM (BasicMem T) Align) = pure al := rfl
  rw [h1, pure_bind, h2, pure_bind, h3, pure_bind, h4, pure_bind]
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  rw [embedLangStep_triggerMem]
  iapply (wpi_mem_allocate_fresh (T := T) (H := langH T SpawnOblig NoErrPost)
    Ms Ms .Stack sz al hsz ids) $$ Hinfos
  iintro %new_id %new_addr %hb Hinfo Halive Hslice
  imodintro
  rw [embedLangStep_pure]
  iapply wpi_pure
  iexists new_id, { addr := new_addr, provenance := some (new_id, ()) }
  isplitr; · ipureintro; exact ⟨hb.1, rfl, hb.2.1, hb.2.2.1, hb.2.2.2, rfl⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

/-- Fresh-ID variant of `MiniRust.Iris.iwp_evalStatement_storageLive` when `loc` is dead
    (`frame.locals.remove loc = (none, locals')`), ensuring the newly allocated `id`
    is not in `ids`. -/
theorem iwp_evalStatement_storageLive_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (locals' : SpecMap LocalName (ThinPointer (BasicProvenance Unit)))
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hrem : frame.locals.remove loc = (none, locals'))
    (hsz : Target.validSize T size = true) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ id addr,
          ⌜id ∉ ids ∧ addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with stack := init ++ [{ frame with locals := locals'.insertOnly loc { addr := addr, provenance := some (id, ()) } }] }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) }} := by
  iintro Hinfos
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _
    (iprop([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al')))
  · iintro Hinfos'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    unfold StackFrame.storageLiveLang
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsd := iwp_stackFrame_storageDeadLang_none SpawnOblig NoErrPost tid (Ms := Ms)
      frame loc ty size align locals' hfty hlay hrem $$ []
    · itrivial
    iapply wpi_wand $$ Hsd
    iintro %frame1 %hfr; subst hfr
    dsimp only
    ihave Hcont := storageLiveLang_alloc_cont_fresh_ids SpawnOblig NoErrPost tid (Ms := Ms)
      frame loc ty size align locals' ids hfty hlay hsz $$ Hinfos'
    iapply wpi_wand $$ Hcont
    iintro %frame' ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hfr⟩, Hinfo, Halive, Hslice⟩
    subst hfr
    have hptr : { addr := new_ptr.addr, provenance := some (new_id, ()) } = new_ptr := by
      cases new_ptr; simp at hnp; subst hnp; rfl
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure
    iexists new_id, new_ptr.addr
    isplitr; · ipureintro; exact ⟨hfresh, hgt, hal, hinb, by rw [hptr]⟩
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice
  · iexact Hinfos

/-- Sorted-map variant of `iwp_evalStatement_storageLive_fresh_ids` when
    `frame.locals.get loc = none` and `specMapSorted frame.locals`, preserving `specMapSorted`. -/
theorem iwp_evalStatement_storageLive_fresh_ids_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout T = .ret (.Sized size align))
    (hloc : frame.locals.get loc = none)
    (hsz : Target.validSize T size = true) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ id addr,
          ⌜id ∉ ids ∧ addr > 0 ∧ align.isAligned addr = true ∧
            SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc { addr := addr, provenance := some (id, ()) }).2 ∧
            th = { self with stack := init ++ [{ frame with
              locals := (frame.locals.insert loc { addr := addr, provenance := some (id, ()) }).2 }] }⌝ ∗
          alloc_info (T := T) id .Stack addr size align ∗
          alloc_alive (T := T) id .Stack size (.own 1) ∗
          alloc_slice_pts (T := T) id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) }} := by
  have hrem : frame.locals.remove loc = (none, frame.locals) :=
    specMap_remove_none_of_get_none frame.locals loc hloc
  iintro Hinfos
  ihave Hsl := iwp_evalStatement_storageLive_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty size align frame.locals ids hstack hfty hlay hrem hsz $$ Hinfos
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%id, %addr, ⟨%hfresh, %hgt, %hal, %hinb, %hth⟩, Hinfo, Halive, Hslice⟩
  let ptr : ThinPointer (BasicProvenance Unit) := { addr := addr, provenance := some (id, ()) }
  have hsorted' : specMapSorted (frame.locals.insert loc ptr).2 :=
    specMapSorted_insertOnly frame.locals loc ptr hsorted
  iexists id, addr
  isplitr; · ipureintro; exact ⟨hfresh, hgt, hal, hinb, hsorted', hth⟩
  isplitl [Hinfo]; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iexact Hslice

private theorem storageLiveLang_reuse_core_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (frame : StackFrame (BasicMem T)) (loc : LocalName)
    (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (ids : List AllocId)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hsz : Target.validSize T sz = true)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (frame.storageLiveLang loc).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ frame', ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            frame' = { frame with
              locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          alloc_slice_pts (T := T) new_id ⟨0⟩ (.own 1) (List.replicate sz.bytesNat .Uninit) }} := by
  have hidx : frame.func.locals.indexAtM loc = .ret ty := by
    dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
  have hlay : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  iintro ⟨#Hinfos, #Hinfo, Halive, Hslice⟩
  unfold StackFrame.storageLiveLang
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  cases hrem : frame.locals.remove loc with
  | mk removed locals' =>
    cases removed with
    | none =>
      ihave Hsd := iwp_stackFrame_storageDeadLang_none SpawnOblig NoErrPost tid (Ms := Ms)
        frame loc ty sz al locals' hidx hlay hrem $$ []
      · itrivial
      iapply wpi_wand $$ Hsd
      iintro %frame1 %hfr; subst hfr
      dsimp only
      iapply (storageLiveLang_alloc_cont_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
        frame loc ty sz al locals' ids hidx hlay hsz)
      iexact Hinfos
    | some rem_ptr =>
      have hptr_eq : rem_ptr = old_ptr :=
        specMap_remove_some_eq_get frame.locals loc old_ptr rem_ptr locals' hloc hrem
      subst hptr_eq
      ihave Hsd := iwp_stackFrame_storageDeadLang SpawnOblig NoErrPost tid (Ms := Ms)
        frame loc ty sz al rem_ptr locals' old_id old_bs hidx hlay hrem hprov hlen $$ [Halive Hslice]
      · isplitr; · iexact Hinfo
        isplitl [Halive]; · iexact Halive
        rw [show ({ raw := 0 } : Offset) = Size.ZERO from rfl]
        iexact Hslice
      iapply wpi_wand $$ Hsd
      iintro %frame1 %hfr; subst hfr
      dsimp only
      iapply (storageLiveLang_alloc_cont_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
        frame loc ty sz al locals' ids hidx hlay hsz)
      iexact Hinfos

/-- Fresh-ID variant of `iwp_evalStatement_storageLive_reuse_raw`, additionally ensuring
    `new_id ∉ ids`. Works uniformly for both `sz = 0` (ZST) and `sz > 0`. -/
theorem iwp_evalStatement_storageLive_reuse_raw_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_raw T env { ptr := new_ptr.widen none, aligned := true } (.own 1)
            (List.replicate sz.bytesNat AbstractByte.Uninit) ty }} := by
  have hlay : ty.layout T = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
  have hsz : Target.validSize T sz = true :=
    ty_wf_layout_sized_validSize T env.prog ty sz al hwf hlay_opt
  iintro Hres
  unfold Thread.evalStatementLang; dsimp only
  iapply (wpi_lang_noErr_bind SpawnOblig TermPost tid Ms Ms Ms)
  iapply (iwp_mutateCurFrame SpawnOblig NoErrPost tid (Ms := Ms) (Me := Ms) self init frame hstack _ _
    (iprop(([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs)))
  · iintro Hres'
    iapply (wpi_lang_noErr_bind SpawnOblig NoErrPost tid Ms Ms Ms)
    ihave Hsl := storageLiveLang_reuse_core_fresh_ids SpawnOblig NoErrPost tid (Ms := Ms)
      frame loc ty sz al old_ptr old_id old_bs ids hfty hlay_opt hsz hloc hprov hlen $$ Hres'
    iapply wpi_wand $$ Hsl
    iintro %frame' ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hfr⟩, #Hinfo, Halive, Hslice⟩
    subst hfr
    rw [embedLangStep_pure]
    iapply wpi_pure
    dsimp only
    rw [embedLangStep_pure]
    iapply wpi_pure
    iexists new_id, new_ptr
    isplitr; · ipureintro; exact ⟨hfresh, hnp, hgt, hal, hinb, rfl⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_raw
    iexists new_id, .Stack, new_ptr.addr, sz, al, ⟨0⟩, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, by simpa [ThinPointer.widen] using hnp,
        by simp [Size.bytes, ThinPointer.widen], hlay_opt, hlay, hal, List.length_replicate⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  · iexact Hres

/-- Fresh-ID corollary of `iwp_evalStatement_storageLive_reuse_raw_fresh_ids` taking
    `place_pts_uninit` of the old stack local and returning `place_pts_uninit` of the fresh
    stack local with `new_id ∉ ids`. -/
theorem iwp_evalStatement_storageLive_reuse_uninit_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  conv => lhs; unfold place_pts_uninit place_pts_raw
  iintro ⟨Hinfos, #Hinfo, Halive, Huninit⟩
  icases Huninit with ⟨%old_bs, %id', %kind', %ba', %asz', %aal', %off', %sz', %al',
    ⟨_, %hprov', %hoff', %hlay', _, _, %hlen'⟩, #Hinfo', Hsl⟩
  have hid : id' = old_id := by
    have : some (id', ()) = some (old_id, ()) := by
      simpa [ThinPointer.widen] using hprov'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  ihave ⟨_, %hba, _, _⟩ :=
    alloc_info_agree old_id .Stack kind' old_ptr.addr ba' sz asz' al aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = Size.ZERO := by
    cases off' with | mk ob =>
    congr 1
    have hob : (ob : Int) = 0 := by
      simpa [Size.bytes, ThinPointer.widen] using hoff'
    exact Int.ofNat.inj hob
  subst hoff0
  have hsz_eq : sz' = sz := by
    rw [hlay_opt] at hlay'
    exact (LayoutStrategy.Sized.inj (Option.some.inj hlay')).1.symm
  subst sz'
  ihave Hraw := iwp_evalStatement_storageLive_reuse_raw_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id old_bs ids
    hstack hfty hlay_opt hwf hloc hprov hlen' $$ [Hinfos Halive Hsl]
  · isplitl [Hinfos]; · iexact Hinfos
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hsl
  iapply wpi_wand $$ Hraw
  iintro %th ⟨%new_id, %new_ptr, %hp, Hni, Hal, Hraw_new⟩
  iexists new_id, new_ptr
  isplitr; · ipureintro; exact hp
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iapply (place_pts_raw_to_uninit T env _ (.own 1) _ ty)
  iexact Hraw_new

/-- Fresh-ID corollary of `iwp_evalStatement_storageLive_reuse_uninit_fresh_ids` taking
    initialized `place_pts` of the old stack local and returning `place_pts_uninit` of the
    fresh stack local with `new_id ∉ ids`. -/
theorem iwp_evalStatement_storageLive_reuse_pts_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (v_old : Value (BasicProvenance Unit))
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨Hinfos, #Hinfo, Halive, Hpts⟩
  iapply (iwp_evalStatement_storageLive_reuse_uninit_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id ids hstack hfty hlay_opt hwf hloc hprov)
  isplitl [Hinfos]; · iexact Hinfos
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_to_uninit T env _ (.own 1) v_old ty) $$ Hpts

/-- Unified fresh-ID `WPi` rule for `Statement.StorageLive loc` covering both dead
    (`frame.locals.get loc = none`) and already-live (`frame.locals.get loc = some old_ptr`)
    locals, additionally ensuring `new_id ∉ ids`. -/
theorem iwp_evalStatement_storageLive_any_fresh_ids {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      (match frame.locals.get loc with
        | none => emp
        | some old_ptr =>
          ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
            alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
            alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
            place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.remove loc).2.insertOnly loc new_ptr }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  cases hget : frame.locals.get loc with
  | none =>
    dsimp only
    have hidx : frame.func.locals.indexAtM loc = .ret ty := by
      dsimp [SpecMap.indexAtM]; rw [hfty]; rfl
    have hlay : ty.layout T = .ret (.Sized sz al) :=
      Ty.layout_eq_ret_of_layout? T ty (.Sized sz al) hlay_opt
    have hsz : Target.validSize T sz = true :=
      ty_wf_layout_sized_validSize T env.prog ty sz al hwf hlay_opt
    have hrem : frame.locals.remove loc = (none, frame.locals) :=
      specMap_remove_none_of_get_none frame.locals loc hget
    have hrem2 : (frame.locals.remove loc).2 = frame.locals := by rw [hrem]
    iintro ⟨Hinfos, _⟩
    ihave Hsl := iwp_evalStatement_storageLive_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al frame.locals ids hstack hidx hlay hrem hsz $$ Hinfos
    iapply wpi_wand $$ Hsl
    iintro %th ⟨%new_id, %new_addr, ⟨%hfresh, %hgt, %hal, %hinb, %hth⟩, #Hinfo, Halive, Hslice⟩
    let new_ptr : ThinPointer (BasicProvenance Unit) :=
      { addr := new_addr, provenance := some (new_id, ()) }
    iexists new_id, new_ptr
    isplitr; · ipureintro; exact ⟨hfresh, rfl, hgt, hal, hinb, by rw [hrem2]; exact hth⟩
    isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    unfold place_pts_uninit place_pts_raw
    iexists (List.replicate sz.bytesNat AbstractByte.Uninit)
    iexists new_id, .Stack, new_addr, sz, al, ⟨0⟩, sz, al
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, by simp [Size.bytes, ThinPointer.widen, new_ptr],
        hlay_opt, hlay, hal, List.length_replicate⟩
    isplitr; · iexact Hinfo
    iexact Hslice
  | some old_ptr =>
    dsimp only
    iintro ⟨Hinfos, %old_id, %hprov, Hinfo, Halive, Huninit⟩
    iapply (iwp_evalStatement_storageLive_reuse_uninit_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
      self env init frame loc ty sz al old_ptr old_id ids hstack hfty hlay_opt hwf hget hprov)
    isplitl [Hinfos]; · iexact Hinfos
    isplitl [Hinfo]; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Huninit

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_raw_fresh_ids`. -/
theorem iwp_evalStatement_storageLive_reuse_raw_fresh_ids_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit))
    (old_id : AllocId) (old_bs : SpecList (AbstractByte (BasicProvenance Unit)))
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ()))
    (hlen : old_bs.length = sz.bytesNat) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      alloc_slice_pts (T := T) old_id Size.ZERO (.own 1) old_bs ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_raw T env { ptr := new_ptr.widen none, aligned := true } (.own 1)
            (List.replicate sz.bytesNat AbstractByte.Uninit) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_reuse_raw_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id old_bs ids
    hstack hfty hlay_opt hwf hloc hprov hlen $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hth⟩, Hni, Hal, Hraw⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : specMapSorted (frame.locals.insert loc new_ptr).2 :=
    specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hfresh, hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Hraw

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_uninit_fresh_ids`. -/
theorem iwp_evalStatement_storageLive_reuse_uninit_fresh_ids_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_reuse_uninit_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id ids
    hstack hfty hlay_opt hwf hloc hprov $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hth⟩, Hni, Hal, Huninit⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : specMapSorted (frame.locals.insert loc new_ptr).2 :=
    specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hfresh, hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Huninit

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_reuse_pts_fresh_ids`. -/
theorem iwp_evalStatement_storageLive_reuse_pts_fresh_ids_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (old_ptr : ThinPointer (BasicProvenance Unit)) (old_id : AllocId)
    (v_old : Value (BasicProvenance Unit))
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog)
    (hloc : frame.locals.get loc = some old_ptr)
    (hprov : old_ptr.provenance = some (old_id, ())) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
      alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
      place_pts T env { ptr := old_ptr.widen none, aligned := true } (.own 1) v_old ty ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro ⟨Hinfos, #Hinfo, Halive, Hpts⟩
  iapply (iwp_evalStatement_storageLive_reuse_uninit_fresh_ids_sorted SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al old_ptr old_id ids hstack hsorted hfty hlay_opt hwf hloc hprov)
  isplitl [Hinfos]; · iexact Hinfos
  isplitr; · iexact Hinfo
  isplitl [Halive]; · iexact Halive
  iapply (place_pts_to_uninit T env _ (.own 1) v_old ty) $$ Hpts

/-- Sorted-map corollary of `iwp_evalStatement_storageLive_any_fresh_ids`. -/
theorem iwp_evalStatement_storageLive_any_fresh_ids_sorted {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (SpawnOblig : ThreadId → Thread (BasicMem T) → IProp GF)
    (TermPost : TerminationInfo → IProp GF) (tid : ThreadId) {Ms : CoPset}
    (self : Thread (BasicMem T)) (env : GlobalEnv (BasicMem T))
    (init : List (StackFrame (BasicMem T))) (frame : StackFrame (BasicMem T))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ids : List AllocId)
    (hstack : self.stack = init ++ [frame])
    (hsorted : specMapSorted frame.locals)
    (hfty : frame.func.locals.get loc = some ty)
    (hlay_opt : ty.layout? T = some (.Sized sz al))
    (hwf : ty.Wf T env.prog) :
    ([∗list] id' ∈ ids, ∃ k' ba' sz' al', alloc_info (T := T) id' k' ba' sz' al') ∗
      (match frame.locals.get loc with
        | none => emp
        | some old_ptr =>
          ∃ old_id, ⌜old_ptr.provenance = some (old_id, ())⌝ ∗
            alloc_info (T := T) old_id .Stack old_ptr.addr sz al ∗
            alloc_alive (T := T) old_id .Stack sz (.own 1) ∗
            place_pts_uninit T env { ptr := old_ptr.widen none, aligned := true } (.own 1) ty) ⊢
      WPi (embedLangStep tid (self.evalStatementLang env (.StorageLive loc)).run) @>
        langH T SpawnOblig TermPost; Ms
        {{ th, ∃ (new_id : AllocId) (new_ptr : ThinPointer (BasicProvenance Unit)),
          ⌜new_id ∉ ids ∧ new_ptr.provenance = some (new_id, ()) ∧
            0 < new_ptr.addr ∧ al.isAligned new_ptr.addr = true ∧
            SpecInt.inBounds (new_ptr.addr + sz.bytes) .Unsigned (Target.ptrSize T) = true ∧
            specMapSorted (frame.locals.insert loc new_ptr).2 ∧
            th = { self with
              stack := init ++ [{ frame with
                locals := (frame.locals.insert loc new_ptr).2 }] }⌝ ∗
          alloc_info (T := T) new_id .Stack new_ptr.addr sz al ∗
          alloc_alive (T := T) new_id .Stack sz (.own 1) ∗
          place_pts_uninit T env { ptr := new_ptr.widen none, aligned := true } (.own 1) ty }} := by
  iintro Hres
  ihave Hsl := iwp_evalStatement_storageLive_any_fresh_ids SpawnOblig TermPost tid (Ms := Ms)
    self env init frame loc ty sz al ids hstack hfty hlay_opt hwf $$ Hres
  iapply wpi_wand $$ Hsl
  iintro %th ⟨%new_id, %new_ptr, ⟨%hfresh, %hnp, %hgt, %hal, %hinb, %hth⟩, Hni, Hal, Huninit⟩
  iexists new_id, new_ptr
  have heq_map : (frame.locals.remove loc).2.insertOnly loc new_ptr = (frame.locals.insert loc new_ptr).2 :=
    specMap_remove_insertOnly_eq_insert_of_sorted frame.locals loc new_ptr hsorted
  have hsorted' : specMapSorted (frame.locals.insert loc new_ptr).2 :=
    specMapSorted_insertOnly frame.locals loc new_ptr hsorted
  isplitr; · ipureintro; exact ⟨hfresh, hnp, hgt, hal, hinb, hsorted', by rw [← heq_map]; exact hth⟩
  isplitl [Hni]; · iexact Hni
  isplitl [Hal]; · iexact Hal
  iexact Huninit

end StorageLiveReuse

end LLBC.IrisExt
