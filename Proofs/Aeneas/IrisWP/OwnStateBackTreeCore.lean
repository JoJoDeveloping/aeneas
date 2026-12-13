/-
  Compositional Backward-Closure Trees: Pure Helpers, Core Types, Unblockedness, & Cancellation Plans
  (`Aeneas.IrisWP.OwnStateBackTreeCore`).

  Extracted from `OwnStateBackTree.lean` so `OwnStateBackTreeCore` (`~1,030` LoC) elaborates
  fast and independently from `BackTreeSemantics` (`OwnStateBackTree.lean`).
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section InterpAbsBackAndDag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section BackTreeHelpers

variable {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}

theorem SlotMapHasKey.isSome {m : SlotValMap ctx} {k : BackSlotKey} {τ : SymTy}
    (h : SlotMapHasKey m (k, τ)) : (m k).isSome = true := by
  cases hm : m k with
  | none => unfold SlotMapHasKey SlotValMap.getTyped? at h; simp [hm] at h
  | some _ => rfl

theorem SlotMapExtends.isSome {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    {k : BackSlotKey} (hs : (m₁ k).isSome = true) : (m₂ k).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  simp [hext k v hv]

theorem SlotValMap.insert_eq_self (m : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy)
    (a : ctx.carrier τ) (hm : m k = some ⟨τ, a⟩) :
    m.insert k τ a = m := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [SlotValMap.insert, hm]
  · simp [SlotValMap.insert, beq_false_of_ne h]

theorem SlotValMap.getTyped?_of_eq_on {m₁ m₂ : SlotValMap ctx} {k : BackSlotKey} {τ : SymTy}
    (h : ∀ v, m₁ k = some v → m₂ k = some v) {a : ctx.carrier τ}
    (hg : m₁.getTyped? k τ = some a) : m₂.getTyped? k τ = some a := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m₁ k with
  | none => rw [hm] at hg; cases hg
  | some p => rw [hm] at hg; rw [h p hm]; exact hg

/-- `m₂` agrees with `m₁` on every `some` entry outside `K` (supports in-place key-type coercion
    in `splitProjAdtBackWrap`). -/
def SlotMapExtendsExcept (K : List BackSlotKey) (m₁ m₂ : SlotValMap ctx) : Prop :=
  ∀ k, k ∉ K → ∀ v, m₁ k = some v → m₂ k = some v

theorem SlotMapExtends.to_except {K : List BackSlotKey} {m₁ m₂ : SlotValMap ctx}
    (h : SlotMapExtends m₁ m₂) : SlotMapExtendsExcept K m₁ m₂ :=
  fun k _ v hm => h k v hm

theorem SlotMapExtends.trans_except {K : List BackSlotKey} {m₀ m₁ m₂ : SlotValMap ctx}
    (h01 : SlotMapExtends m₀ m₁) (hdisj : SlotMapDisjoint m₀ K)
    (h12 : SlotMapExtendsExcept K m₁ m₂) : SlotMapExtends m₀ m₂ := by
  intro k v hm0
  have hnot : k ∉ K := fun hk => by rw [hdisj k hk] at hm0; cases hm0
  exact h12 k hnot v (h01 k v hm0)

/-- `m₂` preserves all `some` entries of `m₁` on keys `k ∈ K`. -/
def SlotMapExtendsOn (K : List BackSlotKey) (m₁ m₂ : SlotValMap ctx) : Prop :=
  ∀ k ∈ K, ∀ v, m₁ k = some v → m₂ k = some v

theorem SlotMapExtends.to_on {K : List BackSlotKey} {m₁ m₂ : SlotValMap ctx}
    (h : SlotMapExtends m₁ m₂) : SlotMapExtendsOn K m₁ m₂ :=
  fun k _ v hm => h k v hm

theorem SlotMapExtendsOn.mono {K₁ K₂ : List BackSlotKey} {m₁ m₂ : SlotValMap ctx}
    (hsub : ∀ k ∈ K₁, k ∈ K₂) (h : SlotMapExtendsOn K₂ m₁ m₂) :
    SlotMapExtendsOn K₁ m₁ m₂ :=
  fun k hk v hm => h k (hsub k hk) v hm

theorem SlotMapExtendsOn.allFired {K : List BackSlotKey} {ks : List BackSlotKey} {m₁ m₂ : SlotValMap ctx}
    (hsub : ∀ k ∈ ks, k ∈ K) (hext : SlotMapExtendsOn K m₁ m₂)
    (hfired : SlotMapAllFired m₁ ks) : SlotMapAllFired m₂ ks := by
  intro k hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hfired k hk)
  simp [hext k (hsub k hk) v hv]

/-- Every key in `ps` is currently set in `m` (`isSome = true`) yet fails `SlotMapHasKey m p`
    (i.e. overwritten with an incompatible slot type; preserved upward under `SlotMapExtendsOn`). -/
def SlotMapOverwritten (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) : Prop :=
  ∀ p ∈ ps, (m p.1).isSome = true ∧ ¬ SlotMapHasKey m p

theorem SlotMapOverwritten.not_hasKeys {m : SlotValMap ctx} {ps : List (BackSlotKey × SymTy)}
    (hne : ps ≠ []) (h : SlotMapOverwritten m ps) : ¬ SlotMapHasKeys m ps := by
  intro hhas
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
  exact (h p hp).2 (hhas p hp)

theorem SlotMapOverwritten.mono {m : SlotValMap ctx} {ps₁ ps₂ : List (BackSlotKey × SymTy)}
    (hsub : ∀ p ∈ ps₁, p ∈ ps₂) (h : SlotMapOverwritten m ps₂) :
    SlotMapOverwritten m ps₁ :=
  fun p hp => h p (hsub p hp)

theorem SlotMapOverwritten.of_extendsOn {m₁ m₂ : SlotValMap ctx} {ps : List (BackSlotKey × SymTy)}
    (hext : SlotMapExtendsOn (ps.map Prod.fst) m₁ m₂) (h : SlotMapOverwritten m₁ ps) :
    SlotMapOverwritten m₂ ps := fun p hp => by
  obtain ⟨his, hno⟩ := h p hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
  have hv2 : m₂ p.1 = some v := hext p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) v hv
  refine ⟨by simp [hv2], fun hhas => hno ?_⟩
  unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
  rwa [hv2, ← hv] at hhas

theorem SlotMapAllFired.of_eq_on {m₁ m₂ : SlotValMap ctx} {ks : List BackSlotKey}
    (heq : ∀ k ∈ ks, (m₂ k).isSome = (m₁ k).isSome) (h : SlotMapAllFired m₁ ks) :
    SlotMapAllFired m₂ ks := fun k hk => (heq k hk).trans (h k hk)

theorem SlotMapDisjoint.of_eq_on {m₁ m₂ : SlotValMap ctx} {ks : List BackSlotKey}
    (heq : ∀ k ∈ ks, m₂ k = m₁ k) (h : SlotMapDisjoint m₁ ks) :
    SlotMapDisjoint m₂ ks := fun k hk => (heq k hk).trans (h k hk)

/-- Computable boolean test for `SlotMapHasKeys m ks`. -/
def hasKeysBool (m : SlotValMap ctx) (ks : List (BackSlotKey × SymTy)) : Bool :=
  ks.all fun p => (m.getTyped? p.1 p.2).isSome

theorem hasKeysBool_eq_true_iff (m : SlotValMap ctx) (ks : List (BackSlotKey × SymTy)) :
    hasKeysBool m ks = true ↔ SlotMapHasKeys m ks := by
  simp only [hasKeysBool, List.all_eq_true, SlotMapHasKeys, SlotMapHasKey]

/-- Linear multiset removal of one `(BackSlotKey, SymTy)` pair from a `WireSlotBag` pool. -/
def removeSlotKey? (x : BackSlotKey × SymTy) :
    List (BackSlotKey × SymTy) → Option (List (BackSlotKey × SymTy))
  | [] => none
  | y :: ys => if x == y then some ys else (removeSlotKey? x ys).map (y :: ·)

/-- Linear multiset removal of a list of `(BackSlotKey, SymTy)` pairs from a pool. -/
def removeSlotKeys? :
    List (BackSlotKey × SymTy) → List (BackSlotKey × SymTy) → Option (List (BackSlotKey × SymTy))
  | [], pool => some pool
  | x :: xs, pool => (removeSlotKey? x pool).bind (removeSlotKeys? xs)

@[simp] theorem removeSlotKeys?_nil (pool : List (BackSlotKey × SymTy)) :
    removeSlotKeys? [] pool = some pool := rfl

theorem removeSlotKeys?_append :
    ∀ (xs ys pool : List (BackSlotKey × SymTy)),
      removeSlotKeys? (xs ++ ys) pool = (removeSlotKeys? xs pool).bind (removeSlotKeys? ys)
  | [], _, _ => rfl
  | x :: xs, ys, pool => by
    simp only [List.cons_append, removeSlotKeys?, Option.bind_assoc]
    cases removeSlotKey? x pool with
    | none => rfl
    | some mid => exact removeSlotKeys?_append xs ys mid

theorem removeSlotKey?_mem {x : BackSlotKey × SymTy} :
    ∀ {pool rem : List (BackSlotKey × SymTy)},
      removeSlotKey? x pool = some rem →
      x ∈ pool ∧ ∀ y ∈ rem, y ∈ pool
  | [], _, h => by simp [removeSlotKey?] at h
  | y :: ys, rem, h => by
    simp only [removeSlotKey?] at h
    split at h
    · rename_i heq; cases h
      simp only [beq_iff_eq] at heq; subst heq
      exact ⟨.head _, fun z hz => .tail _ hz⟩
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      obtain ⟨hx, hys⟩ := removeSlotKey?_mem htl
      exact ⟨.tail _ hx, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzl
        · exact .head _
        · exact .tail _ (hys z hzl)⟩

theorem removeSlotKey?_count {x : BackSlotKey × SymTy} :
    ∀ {pool rem : List (BackSlotKey × SymTy)},
      removeSlotKey? x pool = some rem →
      ∀ p : BackSlotKey × SymTy, rem.count p + (if x == p then 1 else 0) = pool.count p
  | [], _, h => by simp [removeSlotKey?] at h
  | y :: ys, rem, h => by
    simp only [removeSlotKey?] at h
    split at h
    · rename_i heq; cases h
      simp only [beq_iff_eq] at heq; subst heq
      intro p; simp [List.count_cons]
    · rename_i hne
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      intro p
      have ih := removeSlotKey?_count htl p
      simp only [List.count_cons]; omega

theorem removeSlotKeys?_count :
    ∀ {sub pool rem : List (BackSlotKey × SymTy)},
      removeSlotKeys? sub pool = some rem →
      ∀ p : BackSlotKey × SymTy, rem.count p + sub.count p = pool.count p
  | [], pool, rem, h => by
    simp at h; subst h; intro p; simp
  | x :: xs, pool, rem, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, h1, h2⟩
    intro p
    have c1 := removeSlotKey?_count h1 p
    have c2 := removeSlotKeys?_count h2 p
    simp only [List.count_cons]; omega

theorem removeSlotKey?_append_left (x : BackSlotKey × SymTy)
    {pool rem : List (BackSlotKey × SymTy)} (h : removeSlotKey? x pool = some rem)
    (extra : List (BackSlotKey × SymTy)) :
    removeSlotKey? x (pool ++ extra) = some (rem ++ extra) := by
  induction pool generalizing rem with
  | nil => simp [removeSlotKey?] at h
  | cons y ys ih =>
    simp only [List.cons_append, removeSlotKey?] at h ⊢
    split at h <;> simp only [*, ↓reduceIte]
    · cases h; rfl
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      rw [ih htl]; rfl

theorem removeSlotKey?_app_split (x : BackSlotKey × SymTy) :
    ∀ (xs ys rem : List (BackSlotKey × SymTy)),
      removeSlotKey? x (xs ++ ys) = some rem →
      (∃ rx, removeSlotKey? x xs = some rx ∧ rem = rx ++ ys) ∨
      (x ∉ xs ∧ ∃ ry, removeSlotKey? x ys = some ry ∧ rem = xs ++ ry)
  | [], ys, rem, h => Or.inr ⟨(fun hc => by cases hc), rem, h, rfl⟩
  | z :: zs, ys, rem, h => by
    simp only [List.cons_append, removeSlotKey?] at h
    split at h
    · rename_i heq; cases h
      simp only [beq_iff_eq] at heq; subst heq
      exact Or.inl ⟨zs, by simp [removeSlotKey?], rfl⟩
    · rename_i hne
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      have hne' : x ≠ z := fun hc => by subst hc; simp at hne
      rcases removeSlotKey?_app_split x zs ys tl htl with
        ⟨rx, hrx, rfl⟩ | ⟨hnot, ry, hry, rfl⟩
      · exact Or.inl ⟨z :: rx, by simp [removeSlotKey?, beq_false_of_ne hne', hrx], rfl⟩
      · refine Or.inr ⟨(fun hc => ?_), ry, hry, rfl⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hne' rfl
        · exact hnot hmem

theorem removeSlotKeys?_app_split :
    ∀ (c xs ys ext : List (BackSlotKey × SymTy)),
      removeSlotKeys? c (xs ++ ys) = some ext →
      ∃ c₁ c₂ e₁ e₂ : List (BackSlotKey × SymTy),
        removeSlotKeys? c₁ xs = some e₁ ∧
        removeSlotKeys? c₂ ys = some e₂ ∧
        ext = e₁ ++ e₂ ∧
        (∀ k, k ∈ c₁ ++ c₂ ↔ k ∈ c) ∧
        (∀ p, c.count p = c₁.count p + c₂.count p) ∧
        ((c.map Prod.fst).Nodup → ((c₁ ++ c₂).map Prod.fst).Nodup)
  | [], xs, ys, ext, h => by
    simp only [removeSlotKeys?, Option.some.injEq] at h; subst h
    exact ⟨[], [], xs, ys, rfl, rfl, rfl, (fun _ => Iff.rfl), (fun _ => by simp), (fun _ => .nil)⟩
  | k :: ks, xs, ys, ext, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, h1, h2⟩
    rcases removeSlotKey?_app_split k xs ys mid h1 with
      ⟨rx, hrx, rfl⟩ | ⟨_, ry, hry, rfl⟩
    · obtain ⟨c₁, c₂, e₁, e₂, hc1, hc2, hext, hmem, hcnt, hnd⟩ := removeSlotKeys?_app_split ks rx ys ext h2
      refine ⟨k :: c₁, c₂, e₁, e₂, by simp only [removeSlotKeys?, hrx, Option.bind_some, hc1],
        hc2, hext, (fun z => ?_), (fun p => ?_), (fun hnd0 => ?_)⟩
      · simp only [List.cons_append, List.mem_cons]
        have hz := hmem z; simp only [List.mem_append] at hz
        constructor
        · rintro (rfl | ha)
          · exact Or.inl rfl
          · exact Or.inr (hz.mp (List.mem_append.mp ha))
        · rintro (rfl | ha)
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append.mpr (hz.mpr ha))
      · have hp := hcnt p; simp only [List.count_cons]; omega
      · rw [List.map_cons, List.nodup_cons] at hnd0
        rw [List.cons_append, List.map_cons, List.nodup_cons]
        refine ⟨fun hc => ?_, hnd hnd0.2⟩
        simp only [List.mem_map] at hc
        rcases hc with ⟨z, hz, hze⟩
        exact hnd0.1 (List.mem_map.mpr ⟨z, (hmem z).mp hz, hze⟩)
    · obtain ⟨c₁, c₂, e₁, e₂, hc1, hc2, hext, hmem, hcnt, hnd⟩ := removeSlotKeys?_app_split ks xs ry ext h2
      refine ⟨c₁, k :: c₂, e₁, e₂, hc1, by simp only [removeSlotKeys?, hry, Option.bind_some, hc2],
        hext, (fun z => ?_), (fun p => ?_), (fun hnd0 => ?_)⟩
      · simp only [List.mem_append, List.mem_cons]
        have hz := hmem z; simp only [List.mem_append] at hz
        constructor
        · rintro (ha | (rfl | hb))
          · exact Or.inr (hz.mp (Or.inl ha))
          · exact Or.inl rfl
          · exact Or.inr (hz.mp (Or.inr hb))
        · rintro (rfl | ha)
          · exact Or.inr (Or.inl rfl)
          · rcases hz.mpr ha with hb | hc
            · exact Or.inl hb
            · exact Or.inr (Or.inr hc)
      · have hp := hcnt p; simp only [List.count_cons]; omega
      · rw [List.map_cons, List.nodup_cons] at hnd0
        have hnd' := hnd hnd0.2
        have hnot : k.1 ∉ (c₁ ++ c₂).map Prod.fst := fun hc => by
          simp only [List.mem_map] at hc
          rcases hc with ⟨z, hz, hze⟩
          exact hnd0.1 (List.mem_map.mpr ⟨z, (hmem z).mp hz, hze⟩)
        rw [List.map_append] at hnd' hnot ⊢
        rw [List.nodup_append] at hnd' ⊢
        rw [List.map_cons, List.nodup_cons]
        refine ⟨hnd'.1, ⟨fun hc => hnot (List.mem_append_right _ hc), hnd'.2.1⟩, fun x hx y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact fun heq => hnot (List.mem_append_left _ (heq ▸ hx))
        · exact hnd'.2.2 x hx y hyt

theorem removeSlotKeys?_sub_of_all_disjoint :
    ∀ (c xs ext : List (BackSlotKey × SymTy)),
      (∀ p ∈ c, p ∉ xs) →
      removeSlotKeys? c xs = some ext →
      c = [] ∧ ext = xs
  | [], xs, ext, _, h => by simp at h; subst h; exact ⟨rfl, rfl⟩
  | k :: _, _, _, hdisj, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, h1, _⟩
    exact absurd (removeSlotKey?_mem h1).1 (hdisj k (.head _))

theorem removeSlotKey?_exists_of_mem {x : BackSlotKey × SymTy} :
    ∀ {xs : List (BackSlotKey × SymTy)}, x ∈ xs → ∃ rem, removeSlotKey? x xs = some rem
  | [], h => by cases h
  | y :: ys, h => by
    simp only [removeSlotKey?]
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨ys, by simp⟩
    · by_cases heq : x = y
      · subst heq; exact ⟨ys, by simp⟩
      · obtain ⟨rem, hr⟩ := removeSlotKey?_exists_of_mem htl
        exact ⟨y :: rem, by simp [beq_false_of_ne heq, hr]⟩

theorem removeSlotKey?_comm (p q : BackSlotKey × SymTy) :
    ∀ {xs xs₁ xs₂ : List (BackSlotKey × SymTy)},
      removeSlotKey? p xs = some xs₁ →
      removeSlotKey? q xs₁ = some xs₂ →
      ∃ ys, removeSlotKey? q xs = some ys ∧ removeSlotKey? p ys = some xs₂
  | [], _, _, h1, _ => by simp [removeSlotKey?] at h1
  | z :: zs, xs₁, xs₂, h1, h2 => by
    simp only [removeSlotKey?] at h1
    split at h1
    · rename_i hpz; cases h1
      simp only [beq_iff_eq] at hpz; subst hpz
      by_cases hqz : q = p
      · subst hqz; exact ⟨zs, by simp [removeSlotKey?], h2⟩
      · simp only [removeSlotKey?, beq_false_of_ne hqz, Bool.false_eq_true, ↓reduceIte,
          h2, Option.map_some]
        exact ⟨p :: xs₂, rfl, by simp [removeSlotKey?]⟩
    · rename_i hpz
      simp only [Option.map_eq_some_iff] at h1
      rcases h1 with ⟨tl, htl, rfl⟩
      have hpz' : p ≠ z := fun hc => by subst hc; simp at hpz
      simp only [removeSlotKey?] at h2
      split at h2
      · rename_i hqz; cases h2
        simp only [beq_iff_eq] at hqz; subst hqz
        exact ⟨zs, by simp [removeSlotKey?], htl⟩
      · rename_i hqz
        simp only [Option.map_eq_some_iff] at h2
        rcases h2 with ⟨tl₂, htl2, rfl⟩
        have hqz' : q ≠ z := fun hc => by subst hc; simp at hqz
        obtain ⟨ys', hy1, hy2⟩ := removeSlotKey?_comm p q htl htl2
        exact ⟨z :: ys', by simp [removeSlotKey?, beq_false_of_ne hqz', hy1],
          by simp [removeSlotKey?, beq_false_of_ne hpz', hy2]⟩

theorem removeSlotKey?_removeSlotKeys?_comm (p : BackSlotKey × SymTy) :
    ∀ {rs xs xs₁ xs₂ : List (BackSlotKey × SymTy)},
      removeSlotKey? p xs = some xs₁ →
      removeSlotKeys? rs xs₁ = some xs₂ →
      ∃ ys, removeSlotKeys? rs xs = some ys ∧ removeSlotKey? p ys = some xs₂
  | [], xs, xs₁, xs₂, h1, h2 => by simp at h2; subst h2; exact ⟨xs, rfl, h1⟩
  | r :: rs, xs, xs₁, xs₂, h1, h2 => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h2
    rcases h2 with ⟨mid, hm1, hm2⟩
    obtain ⟨ys₀, hy1, hy2⟩ := removeSlotKey?_comm p r h1 hm1
    obtain ⟨ys, hys1, hys2⟩ := removeSlotKey?_removeSlotKeys?_comm p hy2 hm2
    exact ⟨ys, by simp only [removeSlotKeys?, hy1, Option.bind_some, hys1], hys2⟩

theorem removeSlotKeys?_map_inj {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (hinj : Function.Injective f) :
    ∀ (rem need ext : List (BackSlotKey × SymTy)),
      removeSlotKeys? rem need = some ext →
      removeSlotKeys? (rem.map f) (need.map f) = some (ext.map f) := by
  have h1 : ∀ (x : BackSlotKey × SymTy) (xs rem : List (BackSlotKey × SymTy)),
      removeSlotKey? x xs = some rem →
      removeSlotKey? (f x) (xs.map f) = some (rem.map f) := by
    intro x xs; induction xs with
    | nil => intro rem h; simp [removeSlotKey?] at h
    | cons y ys ih =>
      intro rem h; simp only [List.map_cons, removeSlotKey?] at h ⊢
      split at h
      · rename_i heq; cases h; simp only [beq_iff_eq] at heq; subst heq; simp
      · rename_i hne
        simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨tl, htl, rfl⟩
        have hne' : f x ≠ f y := fun hc => hne (by simp [hinj hc])
        simp [beq_false_of_ne hne', ih tl htl]
  intro rem; induction rem with
  | nil => intro need ext h; simp at h; subst h; rfl
  | cons r rs ihr =>
    intro need ext h
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, hm1, hm2⟩
    simp only [List.map_cons, removeSlotKeys?, h1 r need mid hm1, Option.bind_some]
    exact ihr mid ext hm2

theorem removeSlotKeys?_of_count_le :
    ∀ (sub pool : List (BackSlotKey × SymTy)),
      (∀ p, sub.count p ≤ pool.count p) →
      ∃ rem, removeSlotKeys? sub pool = some rem
  | [], pool, _ => ⟨pool, rfl⟩
  | x :: xs, pool, hcnt => by
    have hx_pos : 0 < pool.count x := by
      have h := hcnt x; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h; omega
    have hx_mem : x ∈ pool := List.count_pos_iff.mp hx_pos
    obtain ⟨mid, h1⟩ := removeSlotKey?_exists_of_mem hx_mem
    have hcnt_mid : ∀ p, xs.count p ≤ mid.count p := fun p => by
      have hc := hcnt p
      have hc1 := removeSlotKey?_count h1 p
      simp only [List.count_cons] at hc
      by_cases hxp : x = p
      · subst hxp; simp at hc hc1; omega
      · have hne : (x == p) = false := beq_false_of_ne hxp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc hc1; omega
    obtain ⟨rem, h2⟩ := removeSlotKeys?_of_count_le xs mid hcnt_mid
    exact ⟨rem, by simp only [removeSlotKeys?, h1, Option.bind_some, h2]⟩

/-- Atomic backward-closure leaf (`pure_id` or `applySlotClosureToMap`), living in `Type 0`. -/
structure BackLeaf (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) where
  fn           : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)
  firedSet     : List BackSlotKey
  internalKeys : List BackSlotKey
  inKeys       : List (BackSlotKey × SymTy)
  outKeys      : List (BackSlotKey × SymTy)
  held         : IProp GF
  post         : IProp GF := iprop(emp)

def BackLeaf.writtenKeys (u : BackLeaf ctx GF) : List BackSlotKey :=
  u.internalKeys ++ u.firedSet ++ u.outKeys.map Prod.fst

/-- Backward slot-type coercion helper matching `scopedPreWrap`. -/
def bwdCoerce (cs : List (BackSlotKey × SymTy × SymTy)) (p : BackSlotKey × SymTy) :
    BackSlotKey × SymTy :=
  match cs.find? (fun c => (p.1 == c.1) && (p.2 == c.2.2)) with
  | some c => (c.1, c.2.1)
  | none => p

/-- Peer-bypass signature for a leaf or single-owner wrapper step owned by a sibling child:
    - `firedKeys`: keys stamped `isSome` once the peer finishes (`u.firedSet`, `preFired`,
      or non-overwriting `postNewOut.map Prod.fst`);
    - `overOldPairs`: `(key, oldTy)` pairs of overwriting `postWrap` nodes (`postOverwrite ≠ []`)
      that are `SlotMapOverwritten` once the peer finishes (and `none` before it starts);
    - `idleInKeys`: trigger input keys whose absence (`∃ p ∈ idleInKeys, m p.1 = none`, together
      with `SlotMapDisjoint m doneKeys`) guarantees the peer is a no-op. -/
structure BypassSig where
  firedKeys : List BackSlotKey
  overOldPairs : List (BackSlotKey × SymTy) := []
  idleInKeys : List (BackSlotKey × SymTy)
  deriving DecidableEq

def BypassSig.doneKeys (b : BypassSig) : List BackSlotKey :=
  b.firedKeys ++ b.overOldPairs.map Prod.fst

def BypassSig.guardKeys (b : BypassSig) : List BackSlotKey :=
  b.firedKeys ++ b.overOldPairs.map Prod.fst ++ b.idleInKeys.map Prod.fst

def BypassSig.map (fk : BackSlotKey → BackSlotKey) (fp : BackSlotKey × SymTy → BackSlotKey × SymTy)
    (b : BypassSig) : BypassSig :=
  { firedKeys := b.firedKeys.map fk
    overOldPairs := b.overOldPairs.map fp
    idleInKeys := b.idleInKeys.map fp }

def BypassSig.DoneAt (m : SlotValMap ctx) (b : BypassSig) : Prop :=
  SlotMapAllFired m b.firedKeys ∧ SlotMapOverwritten m b.overOldPairs

def BypassSig.IdleAt (m : SlotValMap ctx) (b : BypassSig) : Prop :=
  SlotMapDisjoint m b.doneKeys ∧ ∃ p ∈ b.idleInKeys, m p.1 = none

/-- Global atomicity condition for a `.bypass` leaf or sibling-owned wrapper:
    either the peer already finished (`b.DoneAt m`), OR it has not fired yet and lacks a
    trigger input (`b.IdleAt m`). -/
def BypassReady (m : SlotValMap ctx) (b : BypassSig) : Prop :=
  b.DoneAt m ∨ b.IdleAt m

omit [LLBCBaseGS GF] in
theorem BypassSig.IdleAt.not_hasKeys {m : SlotValMap ctx} {b : BypassSig}
    (h : b.IdleAt m) : ¬ SlotMapHasKeys m b.idleInKeys := by
  intro hhas
  obtain ⟨_, p, hp, hnone⟩ := h
  have hs := (hhas p hp).isSome
  unfold SlotValMap.getTyped? at hs
  rw [hnone] at hs; cases hs

omit [LLBCBaseGS GF] in
theorem BypassSig.doneAt_of_empty {m : SlotValMap ctx} {b : BypassSig}
    (hf : b.firedKeys = []) (ho : b.overOldPairs = []) : b.DoneAt m :=
  ⟨(fun _ hk => by rw [hf] at hk; cases hk), (fun _ hp => by rw [ho] at hp; cases hp)⟩

omit [LLBCBaseGS GF] in
theorem BypassSig.idleAt_of_disj {m : SlotValMap ctx} {b : BypassSig}
    (hne : b.idleInKeys ≠ []) (hd : SlotMapDisjoint m b.doneKeys)
    (hi : SlotMapDisjoint m (b.idleInKeys.map Prod.fst)) : b.IdleAt m := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil b.idleInKeys hne
  exact ⟨hd, p, hp, hi p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

omit [LLBCBaseGS GF] in
theorem BypassSig.doneAt_of_extendsOn {m₁ m₂ : SlotValMap ctx} {b : BypassSig}
    (hext : SlotMapExtendsOn b.doneKeys m₁ m₂) (h : b.DoneAt m₁) : b.DoneAt m₂ :=
  ⟨hext.allFired (fun _ hk => List.mem_append_left _ hk) h.1,
   SlotMapOverwritten.of_extendsOn (hext.mono fun _ hk => List.mem_append_right _ hk) h.2⟩

omit [LLBCBaseGS GF] in
theorem BypassSig.doneAt_doneKeys_isSome {m : SlotValMap ctx} {b : BypassSig}
    (h : b.DoneAt m) : ∀ k ∈ b.doneKeys, (m k).isSome = true := fun k hk => by
  simp only [BypassSig.doneKeys, List.mem_append, List.mem_map] at hk
  rcases hk with h1 | ⟨p, hp, rfl⟩
  · exact h.1 k h1
  · exact (h.2 p hp).1

omit [LLBCBaseGS GF] in
theorem BypassReady.congr_of_done_and_none {m₁ m₂ : SlotValMap ctx} {b : BypassSig}
    (hdone : ∀ k ∈ b.doneKeys, m₂ k = m₁ k)
    (hnone : ∀ p ∈ b.idleInKeys, (m₂ p.1 = none ↔ m₁ p.1 = none)) :
    BypassReady m₂ b ↔ BypassReady m₁ b := by
  have h12 : ∀ {ma mb : SlotValMap ctx},
      (∀ k ∈ b.doneKeys, ma k = mb k) →
      (∀ p ∈ b.idleInKeys, (ma p.1 = none → mb p.1 = none)) →
      BypassReady ma b → BypassReady mb b := by
    intro ma mb hd hn hr
    rcases hr with ⟨hf, ho⟩ | ⟨hdisj, p, hp, hna⟩
    · refine Or.inl ⟨fun k hk => ?_, fun p hp => ?_⟩
      · rw [← hd k (List.mem_append_left _ hk)]; exact hf k hk
      · have heq := hd p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        obtain ⟨his, hno⟩ := ho p hp
        refine ⟨by rw [← heq]; exact his, fun hhas => hno ?_⟩
        unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
        rwa [← heq] at hhas
    · exact Or.inr ⟨fun k hk => by rw [← hd k hk]; exact hdisj k hk, p, hp, hn p hp hna⟩
  exact ⟨h12 hdone (fun p hp => (hnone p hp).mp),
    h12 (fun k hk => (hdone k hk).symm) (fun p hp => (hnone p hp).mpr)⟩

/-- Compositional backward-closure tree (`leaf`, `compose = f₁; f₂; f₁`, `seq = f₁; f₂`,
    `preWrap`, `postWrap`, `scopedPreWrap`, `bypass`), covering all 17 `env.backs` shapes. -/
inductive BackTree (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) where
  | leaf (u : BackLeaf ctx GF)
  | compose (t₁ t₂ : BackTree ctx GF)
  | seq (t₁ t₂ : BackTree ctx GF)
  | preWrap
      (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (preNewIn : List (BackSlotKey × SymTy))
      (preOldIn : List (BackSlotKey × SymTy))
      (preFired : List BackSlotKey)
      (preInternal : List BackSlotKey)
      (t : BackTree ctx GF)
  | postWrap
      (t : BackTree ctx GF)
      (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (postOldOut : List (BackSlotKey × SymTy))
      (postNewOut : List (BackSlotKey × SymTy))
      (postOverwrite : List BackSlotKey)
      (postInternal : List BackSlotKey)
  | scopedPreWrap
      (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (coercions : List (BackSlotKey × SymTy × SymTy))
      (t : BackTree ctx GF)
  | bypass
      (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (sig : BypassSig)
      (internalKeys : List BackSlotKey)

def BackTree.fn : BackTree ctx GF → SlotValMap ctx →
    _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)
  | .leaf u => u.fn
  | .compose t₁ t₂ => fun m => do let m₁ ← t₁.fn m; let m₂ ← t₂.fn m₁; t₁.fn m₂
  | .seq t₁ t₂ => fun m => do let m₁ ← t₁.fn m; t₂.fn m₁
  | .preWrap pre _ _ _ _ t => fun m => do let m₁ ← pre m; t.fn m₁
  | .postWrap t post _ _ _ _ => fun m => do let m₁ ← t.fn m; post m₁
  | .scopedPreWrap wrapFn _ _ => wrapFn
  | .bypass fn _ _ => fn

def BackTree.firedSet : BackTree ctx GF → List BackSlotKey
  | .leaf u => u.firedSet
  | .compose t₁ t₂ => t₁.firedSet ++ t₂.firedSet
  | .seq t₁ t₂ => t₁.firedSet ++ t₂.firedSet
  | .preWrap _ _ _ preFired _ t => preFired ++ t.firedSet
  | .postWrap t _ _ _ _ _ => t.firedSet
  | .scopedPreWrap _ _ t => t.firedSet
  | .bypass _ _ _ => []

/-- Keys stamped `isSome` whenever `BackTreeRun ... done = true` (includes non-overwriting
    `postWrap` outputs as well as `firedSet`). -/
def BackTree.doneFiredKeys : BackTree ctx GF → List BackSlotKey
  | .leaf u => u.firedSet
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.doneFiredKeys ++ t₂.doneFiredKeys
  | .preWrap _ _ _ preFired _ t => preFired ++ t.doneFiredKeys
  | .postWrap t _ _ postNewOut postOverwrite _ =>
    t.doneFiredKeys ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else [])
  | .scopedPreWrap _ _ t => t.doneFiredKeys
  | .bypass _ _ _ => []

/-- `firedSet` keys of zero-input leaves (`u.inKeys = []`), which unconditionally fire during any
    `BackTree_exec_step` execution. -/
def BackTree.zeroInFiredKeys : BackTree ctx GF → List BackSlotKey
  | .leaf u => if u.inKeys.isEmpty then u.firedSet else []
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.zeroInFiredKeys ++ t₂.zeroInFiredKeys
  | .preWrap _ _ _ _ _ t => t.zeroInFiredKeys
  | .postWrap t _ _ _ _ _ => t.zeroInFiredKeys
  | .scopedPreWrap _ _ t => t.zeroInFiredKeys
  | .bypass _ _ _ => []

def preWrapBypassSig (pF : List BackSlotKey) (pNew : List (BackSlotKey × SymTy)) : BypassSig :=
  { firedKeys := pF, overOldPairs := [], idleInKeys := pNew }

def postWrapBypassSig (pOld pNew : List (BackSlotKey × SymTy)) (pOver : List BackSlotKey) : BypassSig :=
  { firedKeys := if pOver.isEmpty then pNew.map Prod.fst else []
    overOldPairs := if pOver.isEmpty then [] else pOld
    idleInKeys := pOld }

def BackTree.internalKeys : BackTree ctx GF → List BackSlotKey
  | .leaf u => u.internalKeys
  | .compose t₁ t₂ => t₁.internalKeys ++ t₂.internalKeys
  | .seq t₁ t₂ => t₁.internalKeys ++ t₂.internalKeys
  | .preWrap _ _ preOldIn _ preInternal t =>
    preInternal ++ preOldIn.map Prod.fst ++ t.internalKeys
  | .postWrap t _ postOldOut postNewOut _ postInternal =>
    t.internalKeys ++ postInternal ++
      (postOldOut.map Prod.fst).filter (fun k => !(postNewOut.map Prod.fst).contains k)
  | .scopedPreWrap _ _ t => t.internalKeys
  | .bypass _ _ internalKeys => internalKeys

def BackTree.writtenKeys : BackTree ctx GF → List BackSlotKey
  | .leaf u => u.writtenKeys
  | .compose t₁ t₂ => t₁.writtenKeys ++ t₂.writtenKeys
  | .seq t₁ t₂ => t₁.writtenKeys ++ t₂.writtenKeys
  | .preWrap _ _ preOldIn preFired preInternal t =>
    preInternal ++ preFired ++ preOldIn.map Prod.fst ++ t.writtenKeys
  | .postWrap t _ postOldOut postNewOut postOverwrite postInternal =>
    t.writtenKeys ++ postInternal ++ postOverwrite ++
      postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
  | .scopedPreWrap _ _ t => t.writtenKeys
  | .bypass _ _ internalKeys => internalKeys

/-- Unwrapped leaf/preWrap signatures owned inside `t` and un-clobbered by siblings. -/
def BackTree.rawOwnedBypasses : BackTree ctx GF → List BypassSig
  | .leaf u => [{ firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys }]
  | .compose t₁ t₂ =>
    (t₁.rawOwnedBypasses.filter fun b => b.doneKeys.all (!t₂.writtenKeys.contains ·)) ++
    (t₂.rawOwnedBypasses.filter fun b => b.guardKeys.all (!t₁.writtenKeys.contains ·))
  | .seq t₁ t₂ =>
    (t₁.rawOwnedBypasses.filter fun b => b.guardKeys.all (!t₂.writtenKeys.contains ·)) ++
    (t₂.rawOwnedBypasses.filter fun b => b.doneKeys.all (!t₁.writtenKeys.contains ·))
  | .preWrap _ preNewIn preOldIn preFired preInternal t =>
    preWrapBypassSig preFired preNewIn ::
      (t.rawOwnedBypasses.filter fun b =>
        b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k))
  | .postWrap t _ postOldOut postNewOut postOverwrite postInternal =>
    let wPost := postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
    t.rawOwnedBypasses.filter fun b => b.guardKeys.all (!wPost.contains ·)
  | .scopedPreWrap _ cs t =>
    let cKeys := cs.map Prod.fst
    t.rawOwnedBypasses.filter fun b => b.guardKeys.all (!cKeys.contains ·)
  | .bypass _ _ _ => []

/-- Wrapper-gated bypass signatures owned by `t` (`preWrap`-promoted leaves and `postWrap`
    converter steps), for which `BackTreeRun m t` invariantly guarantees `BypassReady m b`. -/
def BackTree.ownedBypasses : BackTree ctx GF → List BypassSig
  | .leaf _ => []
  | .compose t₁ t₂ =>
    (t₁.ownedBypasses.filter fun b => b.guardKeys.all (!t₂.writtenKeys.contains ·)) ++
    (t₂.ownedBypasses.filter fun b => b.guardKeys.all (!t₁.writtenKeys.contains ·))
  | .seq t₁ t₂ =>
    (t₁.ownedBypasses.filter fun b => b.guardKeys.all (!t₂.writtenKeys.contains ·)) ++
    (t₂.ownedBypasses.filter fun b => b.guardKeys.all (!t₁.writtenKeys.contains ·))
  | .preWrap _ _ preOldIn preFired preInternal t =>
    (t.ownedBypasses.filter fun b =>
      b.guardKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k)) ++
    (t.rawOwnedBypasses.filter fun b =>
      b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
      (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
      b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1))
  | .postWrap t _ postOldOut postNewOut postOverwrite postInternal =>
    let wPost := postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
    postWrapBypassSig postOldOut postNewOut postOverwrite ::
      (t.ownedBypasses.filter fun b => b.guardKeys.all (!wPost.contains ·))
  | .scopedPreWrap _ cs t =>
    let cKeys := cs.map Prod.fst
    t.ownedBypasses.filter fun b => b.guardKeys.all (!cKeys.contains ·)
  | .bypass _ _ _ => []

def BackTree.ownedBypassKeys (t : BackTree ctx GF) : List BackSlotKey :=
  t.ownedBypasses.flatMap BypassSig.guardKeys

/-- Keys whose `.isSome` status must stay invariant across sibling steps in `compose`/`seq`
    (`firedSet`, `postOldOut`, and promoted `ownedBypassKeys`). -/
def BackTree.guardKeys : BackTree ctx GF → List BackSlotKey
  | .leaf u => u.firedSet
  | .compose t₁ t₂ => t₁.guardKeys ++ t₂.guardKeys
  | .seq t₁ t₂ => t₁.guardKeys ++ t₂.guardKeys
  | .preWrap _ _ preOldIn preFired preInternal t =>
    let promoted := t.rawOwnedBypasses.filter fun b =>
      b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
      (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
      b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1)
    preFired ++ t.guardKeys ++ promoted.flatMap BypassSig.guardKeys
  | .postWrap t _ postOldOut postNewOut postOverwrite _ =>
    t.guardKeys ++ postOldOut.map Prod.fst ++
      (if postOverwrite.isEmpty then postNewOut.map Prod.fst else [])
  | .scopedPreWrap _ _ t => t.guardKeys
  | .bypass _ _ _ => []

/-- Input keys of promoted `preWrap`-owned bypasses inside `t` (strictly a subset of `t.guardKeys`,
    never containing `firedSet` unless an input key also appears in a promoted bypass). -/
def BackTree.guardInKeys : BackTree ctx GF → List BackSlotKey
  | .leaf _ | .bypass _ _ _ => []
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.guardInKeys ++ t₂.guardInKeys
  | .preWrap _ _ preOldIn preFired preInternal t =>
    let promoted := t.rawOwnedBypasses.filter fun b =>
      b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
      (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
      b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1)
    t.guardInKeys ++ promoted.flatMap fun b => b.idleInKeys.map Prod.fst
  | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => t.guardInKeys

/-- All `(key, oldTy)` pairs of overwriting `postWrap` nodes (`postOverwrite ≠ []`) inside `t`. -/
def BackTree.postOldOutPairs : BackTree ctx GF → List (BackSlotKey × SymTy)
  | .leaf _ | .bypass _ _ _ => []
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.postOldOutPairs ++ t₂.postOldOutPairs
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => t.postOldOutPairs
  | .postWrap t _ postOldOut _ postOverwrite _ =>
    t.postOldOutPairs ++ (if postOverwrite.isEmpty then [] else postOldOut)

omit [LLBCBaseGS GF] in
theorem BackTree.guardInKeys_sub_guardKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.guardInKeys → k ∈ t.guardKeys
  | .leaf _, _, hk => by cases hk
  | .bypass _ _ _, _, hk => by cases hk
  | .compose t₁ t₂, _, hk => by
    simp only [BackTree.guardInKeys, BackTree.guardKeys, List.mem_append] at hk ⊢
    exact hk.imp (BackTree.guardInKeys_sub_guardKeys t₁) (BackTree.guardInKeys_sub_guardKeys t₂)
  | .seq t₁ t₂, _, hk => by
    simp only [BackTree.guardInKeys, BackTree.guardKeys, List.mem_append] at hk ⊢
    exact hk.imp (BackTree.guardInKeys_sub_guardKeys t₁) (BackTree.guardInKeys_sub_guardKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.guardInKeys, List.mem_append, List.mem_flatMap] at hk
    simp only [BackTree.guardKeys, List.mem_append, List.mem_flatMap]
    rcases hk with h1 | ⟨b, hb, hkb⟩
    · exact Or.inl (Or.inr (BackTree.guardInKeys_sub_guardKeys t h1))
    · exact Or.inr ⟨b, hb, by simp only [BypassSig.guardKeys, List.mem_append]; exact Or.inr hkb⟩
  | .postWrap t _ _ _ _ _, _, hk =>
    List.mem_append_left _ (List.mem_append_left _ (BackTree.guardInKeys_sub_guardKeys t hk))
  | .scopedPreWrap _ _ t, _, hk => BackTree.guardInKeys_sub_guardKeys t hk

omit [LLBCBaseGS GF] in
theorem BackTree.postOldOutPairs_fst_sub_guardKeys :
    ∀ (t : BackTree ctx GF) {p : BackSlotKey × SymTy}, p ∈ t.postOldOutPairs → p.1 ∈ t.guardKeys
  | .leaf _, _, hp | .bypass _ _ _, _, hp => by cases hp
  | .compose t₁ t₂, _, hp | .seq t₁ t₂, _, hp => by
    simp only [BackTree.postOldOutPairs, BackTree.guardKeys, List.mem_append] at hp ⊢
    exact hp.imp (BackTree.postOldOutPairs_fst_sub_guardKeys t₁) (BackTree.postOldOutPairs_fst_sub_guardKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hp =>
    List.mem_append_left _ (List.mem_append_right _ (BackTree.postOldOutPairs_fst_sub_guardKeys t hp))
  | .postWrap t _ postOldOut _ postOverwrite _, p, hp => by
    simp only [BackTree.postOldOutPairs, List.mem_append] at hp
    simp only [BackTree.guardKeys, List.mem_append]
    rcases hp with h1 | h2
    · exact Or.inl (Or.inl (BackTree.postOldOutPairs_fst_sub_guardKeys t h1))
    · split at h2
      · cases h2
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨p, h2, rfl⟩))
  | .scopedPreWrap _ _ t, _, hp => BackTree.postOldOutPairs_fst_sub_guardKeys t hp

omit [LLBCBaseGS GF] in
theorem BackTree.firedSet_sub_doneFiredKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.firedSet → k ∈ t.doneFiredKeys
  | .leaf _, _, hk => hk
  | .compose t₁ t₂, _, hk | .seq t₁ t₂, _, hk => by
    simp only [BackTree.firedSet, BackTree.doneFiredKeys, List.mem_append] at hk ⊢
    exact hk.imp (BackTree.firedSet_sub_doneFiredKeys t₁) (BackTree.firedSet_sub_doneFiredKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.firedSet, BackTree.doneFiredKeys, List.mem_append] at hk ⊢
    exact hk.imp id (BackTree.firedSet_sub_doneFiredKeys t)
  | .postWrap t _ _ _ _ _, _, hk =>
    List.mem_append_left _ (BackTree.firedSet_sub_doneFiredKeys t hk)
  | .scopedPreWrap _ _ t, _, hk => BackTree.firedSet_sub_doneFiredKeys t hk
  | .bypass _ _ _, _, hk => by cases hk

omit [LLBCBaseGS GF] in
theorem BackTree.doneFiredKeys_sub_guardKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.doneFiredKeys → k ∈ t.guardKeys
  | .leaf _, _, hk => hk
  | .compose t₁ t₂, _, hk | .seq t₁ t₂, _, hk => by
    simp only [BackTree.doneFiredKeys, BackTree.guardKeys, List.mem_append] at hk ⊢
    exact hk.imp (BackTree.doneFiredKeys_sub_guardKeys t₁) (BackTree.doneFiredKeys_sub_guardKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.doneFiredKeys, BackTree.guardKeys, List.mem_append] at hk ⊢
    exact Or.inl (hk.imp id (BackTree.doneFiredKeys_sub_guardKeys t))
  | .postWrap t _ _ _ _ _, _, hk => by
    simp only [BackTree.doneFiredKeys, BackTree.guardKeys, List.mem_append] at hk ⊢
    rcases hk with h1 | h2
    · exact Or.inl (Or.inl (BackTree.doneFiredKeys_sub_guardKeys t h1))
    · exact Or.inr h2
  | .scopedPreWrap _ _ t, _, hk => BackTree.doneFiredKeys_sub_guardKeys t hk
  | .bypass _ _ _, _, hk => by cases hk

omit [LLBCBaseGS GF] in
theorem BackTree.zeroInFiredKeys_sub_doneFiredKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.zeroInFiredKeys → k ∈ t.doneFiredKeys
  | .leaf u, k, hk => by
    simp only [BackTree.zeroInFiredKeys] at hk
    split at hk
    · exact hk
    · cases hk
  | .compose t₁ t₂, _, hk | .seq t₁ t₂, _, hk => by
    simp only [BackTree.zeroInFiredKeys, BackTree.doneFiredKeys, List.mem_append] at hk ⊢
    exact hk.imp (BackTree.zeroInFiredKeys_sub_doneFiredKeys t₁) (BackTree.zeroInFiredKeys_sub_doneFiredKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk =>
    List.mem_append_right _ (BackTree.zeroInFiredKeys_sub_doneFiredKeys t hk)
  | .postWrap t _ _ _ _ _, _, hk =>
    List.mem_append_left _ (BackTree.zeroInFiredKeys_sub_doneFiredKeys t hk)
  | .scopedPreWrap _ _ t, _, hk => BackTree.zeroInFiredKeys_sub_doneFiredKeys t hk
  | .bypass _ _ _, _, hk => by cases hk

omit [LLBCBaseGS GF] in
theorem BackTree.zeroInFiredKeys_sub_guardKeys (t : BackTree ctx GF) {k : BackSlotKey}
    (hk : k ∈ t.zeroInFiredKeys) : k ∈ t.guardKeys :=
  t.doneFiredKeys_sub_guardKeys (t.zeroInFiredKeys_sub_doneFiredKeys hk)

omit [LLBCBaseGS GF] in
theorem BackTree.firedSet_sub_guardKeys (t : BackTree ctx GF) {k : BackSlotKey}
    (hk : k ∈ t.firedSet) : k ∈ t.guardKeys :=
  t.doneFiredKeys_sub_guardKeys (t.firedSet_sub_doneFiredKeys hk)

omit [LLBCBaseGS GF] in
theorem BackTree.rawOwnedBypasses_fired_sub :
    ∀ (t : BackTree ctx GF) {b : BypassSig},
      b ∈ t.rawOwnedBypasses → ∀ k ∈ b.firedKeys, k ∈ t.firedSet
  | .leaf _, _, hb, _, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb; exact hk
  | .compose t₁ t₂, _, hb, k, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.firedSet, List.mem_append]
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (BackTree.rawOwnedBypasses_fired_sub t₁ h1 k hk)
    · exact Or.inr (BackTree.rawOwnedBypasses_fired_sub t₂ h2 k hk)
  | .seq t₁ t₂, _, hb, k, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.firedSet, List.mem_append]
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl (BackTree.rawOwnedBypasses_fired_sub t₁ h1 k hk)
    · exact Or.inr (BackTree.rawOwnedBypasses_fired_sub t₂ h2 k hk)
  | .preWrap _ _ _ _ _ t, _, hb, k, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
    simp only [BackTree.firedSet, List.mem_append]
    rcases hb with rfl | ⟨h1, _⟩
    · exact Or.inl hk
    · exact Or.inr (BackTree.rawOwnedBypasses_fired_sub t h1 k hk)
  | .postWrap t _ _ _ _ _, _, hb, k, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
    exact BackTree.rawOwnedBypasses_fired_sub t hb.1 k hk
  | .scopedPreWrap _ _ t, _, hb, k, hk => by
    simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
    exact BackTree.rawOwnedBypasses_fired_sub t hb.1 k hk
  | .bypass _ _ _, _, hb, _, _ => by cases hb

omit [LLBCBaseGS GF] in
theorem BackTree.rawOwnedBypasses_done_sub :
    ∀ (t : BackTree ctx GF) {b : BypassSig},
      b ∈ t.rawOwnedBypasses ++ t.ownedBypasses →
      (∀ k ∈ b.firedKeys, k ∈ t.doneFiredKeys) ∧ (∀ p ∈ b.overOldPairs, p ∈ t.postOldOutPairs)
  | .leaf _, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.append_nil,
      List.mem_singleton] at hb
    subst hb; exact ⟨fun _ hk => hk, fun _ hp => by cases hp⟩
  | .compose t₁ t₂, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.mem_append,
      List.mem_filter] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with (⟨h1, _⟩ | ⟨h2, _⟩) | (⟨h1, _⟩ | ⟨h2, _⟩)
    · have ih := BackTree.rawOwnedBypasses_done_sub t₁ (List.mem_append_left _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₂ (List.mem_append_left _ h2)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), fun p hp => Or.inr (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₁ (List.mem_append_right _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₂ (List.mem_append_right _ h2)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), fun p hp => Or.inr (ih.2 p hp)⟩
  | .seq t₁ t₂, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.mem_append,
      List.mem_filter] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with (⟨h1, _⟩ | ⟨h2, _⟩) | (⟨h1, _⟩ | ⟨h2, _⟩)
    · have ih := BackTree.rawOwnedBypasses_done_sub t₁ (List.mem_append_left _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₂ (List.mem_append_left _ h2)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), fun p hp => Or.inr (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₁ (List.mem_append_right _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t₂ (List.mem_append_right _ h2)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), fun p hp => Or.inr (ih.2 p hp)⟩
  | .preWrap _ _ _ _ _ t, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.mem_append,
      List.mem_cons, List.mem_filter] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with (rfl | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact ⟨fun _ hk => Or.inl hk, fun _ hp => by cases hp⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t (List.mem_append_left _ h1)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), ih.2⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t (List.mem_append_right _ h1)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), ih.2⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t (List.mem_append_left _ h1)
      exact ⟨fun k hk => Or.inr (ih.1 k hk), ih.2⟩
  | .postWrap t _ pOld pNew pOver _, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.mem_append,
      List.mem_cons, List.mem_filter] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with ⟨h1, _⟩ | (rfl | ⟨h1, _⟩)
    · have ih := BackTree.rawOwnedBypasses_done_sub t (List.mem_append_left _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · exact ⟨fun k hk => Or.inr hk, fun p hp => Or.inr hp⟩
    · have ih := BackTree.rawOwnedBypasses_done_sub t (List.mem_append_right _ h1)
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
  | .scopedPreWrap _ _ t, _, hb => by
    simp only [BackTree.rawOwnedBypasses, BackTree.ownedBypasses, List.mem_append,
      List.mem_filter] at hb
    rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact BackTree.rawOwnedBypasses_done_sub t (List.mem_append_left _ h1)
    · exact BackTree.rawOwnedBypasses_done_sub t (List.mem_append_right _ h1)
  | .bypass _ _ _, _, hb => by cases hb

omit [LLBCBaseGS GF] in
theorem BackTree.ownedBypasses_done_sub (t : BackTree ctx GF) {b : BypassSig}
    (hb : b ∈ t.ownedBypasses) :
    (∀ k ∈ b.firedKeys, k ∈ t.doneFiredKeys) ∧ (∀ p ∈ b.overOldPairs, p ∈ t.postOldOutPairs) :=
  t.rawOwnedBypasses_done_sub (List.mem_append_right _ hb)

omit [LLBCBaseGS GF] in
theorem BackTree.ownedBypassKeys_sub_guardKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.ownedBypassKeys → k ∈ t.guardKeys
  | .leaf _, _, hk => by simp [BackTree.ownedBypassKeys, BackTree.ownedBypasses] at hk
  | .compose t₁ t₂, k, hk => by
    simp only [BackTree.ownedBypassKeys, BackTree.ownedBypasses, List.mem_flatMap] at hk
    rcases hk with ⟨b, hb_or, hkb⟩
    rw [List.mem_append] at hb_or
    rcases hb_or with h1 | h2
    · exact List.mem_append_left _ (BackTree.ownedBypassKeys_sub_guardKeys t₁
        (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp h1).1, hkb⟩))
    · exact List.mem_append_right _ (BackTree.ownedBypassKeys_sub_guardKeys t₂
        (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp h2).1, hkb⟩))
  | .seq t₁ t₂, k, hk => by
    simp only [BackTree.ownedBypassKeys, BackTree.ownedBypasses, List.mem_flatMap] at hk
    rcases hk with ⟨b, hb_or, hkb⟩
    rw [List.mem_append] at hb_or
    rcases hb_or with h1 | h2
    · exact List.mem_append_left _ (BackTree.ownedBypassKeys_sub_guardKeys t₁
        (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp h1).1, hkb⟩))
    · exact List.mem_append_right _ (BackTree.ownedBypassKeys_sub_guardKeys t₂
        (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp h2).1, hkb⟩))
  | .preWrap _ _ _ _ _ t, k, hk => by
    simp only [BackTree.ownedBypassKeys, BackTree.ownedBypasses, List.mem_flatMap] at hk
    rcases hk with ⟨b, hb_or, hkb⟩
    rw [List.mem_append] at hb_or
    simp only [BackTree.guardKeys, List.mem_append, List.mem_flatMap]
    rcases hb_or with h1 | hprom
    · exact Or.inl (Or.inr (BackTree.ownedBypassKeys_sub_guardKeys t
        (List.mem_flatMap.mpr ⟨b, (List.mem_filter.mp h1).1, hkb⟩)))
    · exact Or.inr ⟨b, hprom, hkb⟩
  | .postWrap t _ pOld pNew pOver _, k, hk => by
    simp only [BackTree.ownedBypassKeys, BackTree.ownedBypasses, List.mem_flatMap,
      List.mem_cons, List.mem_filter] at hk
    rcases hk with ⟨b, rfl | ⟨hb, _⟩, hkb⟩
    · simp only [BypassSig.guardKeys, postWrapBypassSig, List.mem_append] at hkb
      simp only [BackTree.guardKeys, List.mem_append]
      rcases hkb with (h1 | h2) | h3
      · exact Or.inr h1
      · split at h2
        · cases h2
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inr h3)
    · exact List.mem_append_left _ (List.mem_append_left _
        (BackTree.ownedBypassKeys_sub_guardKeys t (List.mem_flatMap.mpr ⟨b, hb, hkb⟩)))
  | .scopedPreWrap _ _ t, k, hk => by
    simp only [BackTree.ownedBypassKeys, BackTree.ownedBypasses, List.mem_flatMap, List.mem_filter] at hk
    rcases hk with ⟨b, ⟨hb, _⟩, hkb⟩
    exact BackTree.ownedBypassKeys_sub_guardKeys t (List.mem_flatMap.mpr ⟨b, hb, hkb⟩)
  | .bypass _ _ _, _, hk => by simp [BackTree.ownedBypassKeys, BackTree.ownedBypasses] at hk

def BackTree.allOutKeys : BackTree ctx GF → List (BackSlotKey × SymTy)
  | .leaf u => u.outKeys
  | .compose t₁ t₂ => t₁.allOutKeys ++ t₂.allOutKeys
  | .seq t₁ t₂ => t₁.allOutKeys ++ t₂.allOutKeys
  | .preWrap _ _ _ _ _ t => t.allOutKeys
  | .postWrap t _ postOldOut postNewOut _ _ =>
    (removeSlotKeys? postOldOut t.allOutKeys).getD t.allOutKeys ++ postNewOut
  | .scopedPreWrap _ _ t => t.allOutKeys
  | .bypass _ _ _ => []

/-- Non-interference of a watched/pending key `k` with `t`: `k` is not an internal key of `t`,
    and if `k ∈ t.firedSet` then `k` is an observable output key of `t` (`k ∈ t.allOutKeys.map Prod.fst`). -/
def BackTree.KeyNonInterf (t : BackTree ctx GF) (k : BackSlotKey) : Prop :=
  k ∉ t.internalKeys ∧ (k ∈ t.firedSet → k ∈ t.allOutKeys.map Prod.fst)

noncomputable def BackTree.allPost : BackTree ctx GF → IProp GF
  | .leaf u => u.post
  | .compose t₁ t₂ => iprop(t₁.allPost ∗ t₂.allPost)
  | .seq t₁ t₂ => iprop(t₁.allPost ∗ t₂.allPost)
  | .preWrap _ _ _ _ _ t => t.allPost
  | .postWrap t _ _ _ _ _ => t.allPost
  | .scopedPreWrap _ _ t => t.allPost
  | .bypass _ _ _ => iprop(emp)

def BackTree.bypassReqs : BackTree ctx GF → List BypassSig
  | .leaf _ => []
  | .compose t₁ t₂ =>
    (t₁.bypassReqs.filter fun b => !t₂.ownedBypasses.contains b) ++
    (t₂.bypassReqs.filter fun b => !t₁.ownedBypasses.contains b)
  | .seq t₁ t₂ =>
    (t₁.bypassReqs.filter fun b => !t₂.ownedBypasses.contains b) ++
    (t₂.bypassReqs.filter fun b => !t₁.ownedBypasses.contains b)
  | .preWrap _ _ _ _ _ t => t.bypassReqs
  | .postWrap t _ _ _ _ _ => t.bypassReqs
  | .scopedPreWrap _ _ t => t.bypassReqs
  | .bypass _ sig _ => [sig]

def BackTree.bypassGuardKeys (t : BackTree ctx GF) : List BackSlotKey :=
  t.bypassReqs.flatMap BypassSig.guardKeys

omit [LLBCBaseGS GF] in
theorem BackTree.ownedBypassInKeys_sub :
    ∀ (t : BackTree ctx GF) {b : BypassSig},
      b ∈ t.ownedBypasses → ∀ p ∈ b.idleInKeys,
        p.1 ∈ b.doneKeys ∨ p.1 ∈ t.guardInKeys ∨ p.1 ∈ t.internalKeys
  | .leaf _, _, hb, _, _ => by cases hb
  | .bypass _ _ _, _, hb, _, _ => by cases hb
  | .compose t₁ t₂, b, hb, p, hp => by
    simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.guardInKeys, BackTree.internalKeys, List.mem_append]
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · rcases BackTree.ownedBypassInKeys_sub t₁ h1 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases BackTree.ownedBypassInKeys_sub t₂ h2 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  | .seq t₁ t₂, b, hb, p, hp => by
    simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.guardInKeys, BackTree.internalKeys, List.mem_append]
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · rcases BackTree.ownedBypassInKeys_sub t₁ h1 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases BackTree.ownedBypassInKeys_sub t₂ h2 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
  | .preWrap _ _ _ _ _ t, b, hb, p, hp => by
    simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.guardInKeys, BackTree.internalKeys, List.mem_append, List.mem_flatMap]
    rcases hb with ⟨h1, _⟩ | h2
    · rcases BackTree.ownedBypassInKeys_sub t h1 p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr ⟨b, List.mem_filter.mpr h2, List.mem_map.mpr ⟨p, hp, rfl⟩⟩))
  | .postWrap t _ pOld pNew pOver _, b, hb, p, hp => by
    simp only [BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb
    simp only [BackTree.guardInKeys, BackTree.internalKeys, List.mem_append]
    rcases hb with rfl | ⟨hb, _⟩
    · simp only [BypassSig.doneKeys, postWrapBypassSig]
      by_cases hov : pOver.isEmpty = true
      · simp only [hov, ↓reduceIte]
        by_cases hmem : p.1 ∈ pNew.map Prod.fst
        · exact Or.inl (List.mem_append_left _ hmem)
        · exact Or.inr (Or.inr (Or.inr (List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [hmem]⟩)))
      · have hovf : pOver.isEmpty = false := Bool.eq_false_iff.mpr hov
        simp only [hovf, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · rcases BackTree.ownedBypassInKeys_sub t hb p hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  | .scopedPreWrap _ _ t, b, hb, p, hp => by
    simp only [BackTree.ownedBypasses, List.mem_filter] at hb
    exact BackTree.ownedBypassInKeys_sub t hb.1 p hp

omit [LLBCBaseGS GF] in
theorem BypassReady.of_extends_pair {m₁ m₂ : SlotValMap ctx}
    (hext : SlotMapExtends m₁ m₂) {b : BypassSig}
    (hguard : ∀ k ∈ b.guardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (hb : BypassReady m₁ b) :
    BypassReady m₂ b := by
  rcases hb with ⟨hf, ho⟩ | ⟨hdisj, p, hp, hnone⟩
  · exact Or.inl ⟨hext.allFired hf, SlotMapOverwritten.of_extendsOn hext.to_on ho⟩
  · refine Or.inr ⟨fun k hk => ?_, p, hp, ?_⟩
    · have hs := hguard k (by
        simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢
        exact Or.inl hk)
      rw [hdisj k hk] at hs
      cases hm : m₂ k <;> simp [hm] at hs ⊢
    · have hs := hguard p.1 (by
        simp only [BypassSig.guardKeys, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [hnone] at hs
      cases hm : m₂ p.1 <;> simp [hm] at hs ⊢

omit [LLBCBaseGS GF] in
theorem BypassReady.of_extends {m₁ m₂ : SlotValMap ctx}
    (hext : SlotMapExtends m₁ m₂) {t : BackTree ctx GF}
    (hguard : ∀ k ∈ t.bypassGuardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (hb : ∀ b ∈ t.bypassReqs, BypassReady m₁ b) :
    ∀ b ∈ t.bypassReqs, BypassReady m₂ b := fun b hmem =>
  BypassReady.of_extends_pair hext
    (fun k hk => hguard k (List.mem_flatMap.mpr ⟨b, hmem, hk⟩)) (hb b hmem)

omit [LLBCBaseGS GF] in
theorem BypassReady.of_extends_except_pair_guard {m₁ m₂ : SlotValMap ctx} {b : BypassSig}
    (hsame : ∀ k ∈ b.guardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (hoverOld : ∀ p ∈ b.overOldPairs, (m₁ p.1).isSome = true → ¬ SlotMapHasKey m₁ p →
      (m₂ p.1).isSome = true ∧ ¬ SlotMapHasKey m₂ p)
    (hb : BypassReady m₁ b) :
    BypassReady m₂ b := by
  rcases hb with ⟨hf, ho⟩ | ⟨hdisj, p, hp, hnone⟩
  · refine Or.inl ⟨SlotMapAllFired.of_eq_on (fun k hk => hsame k (by
      simp only [BypassSig.guardKeys, List.mem_append]; exact Or.inl (Or.inl hk))) hf,
      fun p hp => hoverOld p hp (ho p hp).1 (ho p hp).2⟩
  · refine Or.inr ⟨fun k hk => ?_, p, hp, ?_⟩
    · have hs := hsame k (by
        simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢
        exact Or.inl hk)
      rw [hdisj k hk] at hs
      cases hm : m₂ k <;> simp [hm] at hs ⊢
    · have hs := hsame p.1 (by
        simp only [BypassSig.guardKeys, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
      rw [hnone] at hs
      cases hm : m₂ p.1 <;> simp [hm] at hs ⊢

/-- Structural tree tracking `need` and `unemOut` multisets along a `BackTree` so that
    `compose`/`seq` nodes match their left/right children without list-flattening ambiguity. -/
inductive BackKeyTree where
  | leaf (keys : List (BackSlotKey × SymTy))
  | compose (k₁ k₂ : BackKeyTree)
  | seq (k₁ k₂ : BackKeyTree)
  | preWrap (conv : Bool) (k k_inner : BackKeyTree)
  | postWrap (conv : Bool) (k k_inner : BackKeyTree)
  | scopedPreWrap (k k_inner : BackKeyTree)
  deriving DecidableEq

def BackKeyTree.flatten : BackKeyTree → List (BackSlotKey × SymTy)
  | .leaf ks => ks
  | .compose k₁ k₂ => k₁.flatten ++ k₂.flatten
  | .seq k₁ k₂ => k₁.flatten ++ k₂.flatten
  | .preWrap _ k _ => k.flatten
  | .postWrap _ k _ => k.flatten
  | .scopedPreWrap k _ => k.flatten

def BackKeyTree.map (f : BackSlotKey × SymTy → BackSlotKey × SymTy) : BackKeyTree → BackKeyTree
  | .leaf ks => .leaf (ks.map f)
  | .compose k₁ k₂ => .compose (k₁.map f) (k₂.map f)
  | .seq k₁ k₂ => .seq (k₁.map f) (k₂.map f)
  | .preWrap conv k k' => .preWrap conv (k.map f) (k'.map f)
  | .postWrap conv k k' => .postWrap conv (k.map f) (k'.map f)
  | .scopedPreWrap k k' => .scopedPreWrap (k.map f) (k'.map f)

theorem BackKeyTree.flatten_map (f : BackSlotKey × SymTy → BackSlotKey × SymTy) :
    ∀ k : BackKeyTree, (k.map f).flatten = k.flatten.map f
  | .leaf _ => rfl
  | .compose k₁ k₂ => by simp [BackKeyTree.map, BackKeyTree.flatten, BackKeyTree.flatten_map]
  | .seq k₁ k₂ => by simp [BackKeyTree.map, BackKeyTree.flatten, BackKeyTree.flatten_map]
  | .preWrap _ k _ => by simp [BackKeyTree.map, BackKeyTree.flatten, BackKeyTree.flatten_map]
  | .postWrap _ k _ => by simp [BackKeyTree.map, BackKeyTree.flatten, BackKeyTree.flatten_map]
  | .scopedPreWrap k _ => by simp [BackKeyTree.map, BackKeyTree.flatten, BackKeyTree.flatten_map]

def BackTree.allOutKeyTree : BackTree ctx GF → BackKeyTree
  | .leaf u => .leaf u.outKeys
  | .compose t₁ t₂ => .compose t₁.allOutKeyTree t₂.allOutKeyTree
  | .seq t₁ t₂ => .seq t₁.allOutKeyTree t₂.allOutKeyTree
  | .preWrap _ _ _ _ _ t => .preWrap false t.allOutKeyTree t.allOutKeyTree
  | .postWrap t _ postOldOut postNewOut _ _ =>
    .postWrap false (.leaf ((removeSlotKeys? postOldOut t.allOutKeys).getD t.allOutKeys ++ postNewOut)) t.allOutKeyTree
  | .scopedPreWrap _ _ t => .scopedPreWrap t.allOutKeyTree t.allOutKeyTree
  | .bypass _ _ _ => .leaf []

omit [LLBCBaseGS GF] in
theorem BackTree.allOutKeyTree_flatten :
    ∀ t : BackTree ctx GF, t.allOutKeyTree.flatten = t.allOutKeys
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.allOutKeyTree, BackTree.allOutKeys, BackKeyTree.flatten,
      BackTree.allOutKeyTree_flatten]
  | .preWrap _ _ _ _ _ t => by
    simp [BackTree.allOutKeyTree, BackTree.allOutKeys, BackKeyTree.flatten,
      BackTree.allOutKeyTree_flatten]
  | .postWrap _ _ _ _ _ _ => rfl
  | .scopedPreWrap _ _ t => by
    simp [BackTree.allOutKeyTree, BackTree.allOutKeys, BackKeyTree.flatten,
      BackTree.allOutKeyTree_flatten]

/-- Forward slot-type coercion helper matching `scopedPreWrap`. -/
def fwdCoerce (cs : List (BackSlotKey × SymTy × SymTy)) (p : BackSlotKey × SymTy) :
    BackSlotKey × SymTy :=
  match cs.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) with
  | some c => (c.1, c.2.2)
  | none => p

/-- Acyclic output-unblockedness witness: `readyOut ⊆ ot.flatten` does not transitively depend
    on any key in `blocked`. Supports bidirectional `t₁ → t₂ → t₁` edges in `mergeParentChild`. -/
inductive BackTreeUnblockedOut :
    BackTree ctx GF → List (BackSlotKey × SymTy) → BackKeyTree → BackKeyTree →
    List (BackSlotKey × SymTy) → List (BackSlotKey × SymTy) → Prop where
  | nil {t remSelf nt ot blocked} :
      BackTreeUnblockedOut t remSelf nt ot blocked []
  | empty_blocked {t remSelf nt ot} :
      BackTreeUnblockedOut t remSelf nt ot [] ot.flatten
  | mono_ready {t remSelf nt ot blocked r₁ r₂}
      (hsub : ∀ q ∈ r₁, q ∈ r₂) :
      BackTreeUnblockedOut t remSelf nt ot blocked r₂ →
      BackTreeUnblockedOut t remSelf nt ot blocked r₁
  | append {t remSelf nt ot blocked r₁ r₂} :
      BackTreeUnblockedOut t remSelf nt ot blocked r₁ →
      BackTreeUnblockedOut t remSelf nt ot blocked r₂ →
      BackTreeUnblockedOut t remSelf nt ot blocked (r₁ ++ r₂)
  | leaf {u remSelf nt ot blocked}
      (hdisj : ∀ p ∈ blocked, p ∉ nt.flatten) :
      BackTreeUnblockedOut (.leaf u) remSelf nt ot blocked ot.flatten
  | preWrapFalse {pre pNew pOld pF pInt t remSelf n_ext n_t o_t c_o blocked readyOut}
      (hdisjNew : ∀ p ∈ blocked, p ∉ pNew) :
      BackTreeUnblockedOut t remSelf n_t o_t blocked readyOut →
      BackTreeUnblockedOut (.preWrap pre pNew pOld pF pInt t) remSelf
        (.preWrap false n_ext n_t) (.preWrap c_o o_t o_t) blocked readyOut
  | preWrapTrue {pre pNew pOld pF pInt t remSelf n_t o_t c_o blocked readyOut} :
      BackTreeUnblockedOut t remSelf n_t o_t blocked readyOut →
      BackTreeUnblockedOut (.preWrap pre pNew pOld pF pInt t) remSelf
        (.preWrap true n_t n_t) (.preWrap c_o o_t o_t) blocked readyOut
  | postWrapFalse {t post pOld pNew pOver pInt remSelf n_t o_ext o_t c_n blocked readyOut}
      (hdisjOld : ∀ q ∈ readyOut, q ∉ pOld)
      (hsub : ∀ q ∈ readyOut, q ∈ o_ext.flatten) :
      BackTreeUnblockedOut t remSelf n_t o_t blocked readyOut →
      BackTreeUnblockedOut (.postWrap t post pOld pNew pOver pInt) remSelf
        (.postWrap c_n n_t n_t) (.postWrap false o_ext o_t) blocked readyOut
  | postWrapFalse_conv {t post pOld pNew pOver pInt remSelf n_t o_ext o_t c_n blocked}
      (hsub : ∀ q ∈ pNew, q ∈ o_ext.flatten) :
      BackTreeUnblockedOut t remSelf n_t o_t blocked pOld →
      BackTreeUnblockedOut (.postWrap t post pOld pNew pOver pInt) remSelf
        (.postWrap c_n n_t n_t) (.postWrap false o_ext o_t) blocked pNew
  | postWrapTrue {t post pOld pNew pOver pInt remSelf n_t o_t c_n blocked readyOut} :
      BackTreeUnblockedOut t remSelf n_t o_t blocked readyOut →
      BackTreeUnblockedOut (.postWrap t post pOld pNew pOver pInt) remSelf
        (.postWrap c_n n_t n_t) (.postWrap true o_t o_t) blocked readyOut
  | scopedPreWrap {wrapFn cs t remSelf n_ext n_t o_t blocked readyOut} :
      BackTreeUnblockedOut t remSelf n_t o_t (blocked.map (fwdCoerce cs)) readyOut →
      BackTreeUnblockedOut (.scopedPreWrap wrapFn cs t) remSelf
        (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked readyOut
  | compose_left {t₁ t₂} {remSelf s₁ edge₁ s₂ edge₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ blocked readyOut}
      (hrem : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
      (hs1o : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q)
      (hs2o : ∀ q, edge₁.count q + s₂.count q ≤ ot₂.flatten.count q)
      (hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ nt₂.flatten)
      (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten)
      (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ (edge₁ ++ blocked) readyOut →
      BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂) blocked readyOut
  | compose_right {t₁ t₂} {remSelf s₁ edge₁ s₂ edge₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ blocked readyOut}
      (hrem : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
      (hs1o : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q)
      (hs2o : ∀ q, edge₁.count q + s₂.count q ≤ ot₂.flatten.count q)
      (hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ nt₂.flatten)
      (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten)
      (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ (edge₁ ++ blocked) edge₂ →
      BackTreeUnblockedOut t₂ s₂ nt₂ ot₂ blocked readyOut →
      BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂) blocked readyOut
  | seq_left {t₁ t₂} {remSelf s₁ edge₂ s₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ blocked readyOut}
      (hrem : ∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q)
      (hs1o : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q)
      (hs2o : ∀ q, s₂.count q ≤ ot₂.flatten.count q)
      (hni2 : ∀ p ∈ s₁, p ∉ nt₂.flatten)
      (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten)
      (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ blocked readyOut →
      BackTreeUnblockedOut (.seq t₁ t₂) remSelf (.seq nt₁ nt₂) (.seq ot₁ ot₂) blocked readyOut
  | seq_right {t₁ t₂} {remSelf s₁ edge₂ s₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ blocked readyOut}
      (hrem : ∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q)
      (hs1o : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q)
      (hs2o : ∀ q, s₂.count q ≤ ot₂.flatten.count q)
      (hni2 : ∀ p ∈ s₁, p ∉ nt₂.flatten)
      (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten)
      (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ blocked edge₂ →
      BackTreeUnblockedOut t₂ s₂ nt₂ ot₂ blocked readyOut →
      BackTreeUnblockedOut (.seq t₁ t₂) remSelf (.seq nt₁ nt₂) (.seq ot₁ ot₂) blocked readyOut

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.mono_blocked {t : BackTree ctx GF}
    {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {b₁ b₂ readyOut : List (BackSlotKey × SymTy)}
    (hsub : ∀ p ∈ b₁, p ∈ b₂)
    (h : BackTreeUnblockedOut t remSelf nt ot b₂ readyOut) :
    BackTreeUnblockedOut t remSelf nt ot b₁ readyOut := by
  induction h generalizing b₁ with
  | nil => exact .nil
  | empty_blocked =>
    have hnil : b₁ = [] := by
      cases b₁ with | nil => rfl | cons x _ => exact absurd (hsub x (.head _)) (by simp)
    subst hnil; exact .empty_blocked
  | mono_ready hs _ ih => exact .mono_ready hs (ih hsub)
  | append _ _ ih1 ih2 => exact .append (ih1 hsub) (ih2 hsub)
  | leaf hd => exact .leaf fun p hp => hd p (hsub p hp)
  | preWrapFalse hd _ ih => exact .preWrapFalse (fun p hp => hd p (hsub p hp)) (ih hsub)
  | preWrapTrue _ ih => exact .preWrapTrue (ih hsub)
  | postWrapFalse hd hs _ ih => exact .postWrapFalse hd hs (ih hsub)
  | postWrapFalse_conv hs _ ih => exact .postWrapFalse_conv hs (ih hsub)
  | postWrapTrue _ ih => exact .postWrapTrue (ih hsub)
  | scopedPreWrap _ ih =>
    exact .scopedPreWrap (ih fun p hp => by
      rw [List.mem_map] at hp ⊢; rcases hp with ⟨q, hq, rfl⟩; exact ⟨q, hsub q hq, rfl⟩)
  | compose_left hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 (ih fun p hp => by
      rcases List.mem_append.mp hp with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (hsub p h2))
  | compose_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    exact .compose_right hrem hs1 hs2 hni2 hni1 ho12
      (ih1 fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (hsub p h2))
      (ih2 hsub)
  | seq_left hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 (ih hsub)
  | seq_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 (ih1 hsub) (ih2 hsub)

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.sub_out {t : BackTree ctx GF}
    {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (h : BackTreeUnblockedOut t remSelf nt ot blocked readyOut) :
    ∀ q ∈ readyOut, q ∈ ot.flatten := by
  induction h with
  | nil => intro _ hq; cases hq
  | empty_blocked => intro _ hq; exact hq
  | mono_ready hs _ ih => intro q hq; exact ih q (hs q hq)
  | append _ _ ih1 ih2 =>
    intro q hq; rcases List.mem_append.mp hq with h1 | h2
    · exact ih1 q h1
    · exact ih2 q h2
  | leaf _ => intro _ hq; exact hq
  | preWrapFalse _ _ ih => simpa [BackKeyTree.flatten] using ih
  | preWrapTrue _ ih => simpa [BackKeyTree.flatten] using ih
  | postWrapFalse _ hs _ _ => exact hs
  | postWrapFalse_conv hs _ _ => exact hs
  | postWrapTrue _ ih => simpa [BackKeyTree.flatten] using ih
  | scopedPreWrap _ ih => simpa [BackKeyTree.flatten] using ih
  | compose_left _ _ _ _ _ _ _ ih =>
    intro q hq; simp only [BackKeyTree.flatten, List.mem_append]; exact Or.inl (ih q hq)
  | compose_right _ _ _ _ _ _ _ _ _ ih2 =>
    intro q hq; simp only [BackKeyTree.flatten, List.mem_append]; exact Or.inr (ih2 q hq)
  | seq_left _ _ _ _ _ _ _ ih =>
    intro q hq; simp only [BackKeyTree.flatten, List.mem_append]; exact Or.inl (ih q hq)
  | seq_right _ _ _ _ _ _ _ _ _ ih2 =>
    intro q hq; simp only [BackKeyTree.flatten, List.mem_append]; exact Or.inr (ih2 q hq)

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.congr_remSelf {t : BackTree ctx GF}
    {r₁ r₂ : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (hcnt : ∀ q, r₁.count q = r₂.count q)
    (h : BackTreeUnblockedOut t r₁ nt ot blocked readyOut) :
    BackTreeUnblockedOut t r₂ nt ot blocked readyOut := by
  induction h generalizing r₂ with
  | nil => exact .nil
  | empty_blocked => exact .empty_blocked
  | mono_ready hs _ ih => exact .mono_ready hs (ih hcnt)
  | append _ _ ih1 ih2 => exact .append (ih1 hcnt) (ih2 hcnt)
  | leaf hd => exact .leaf hd
  | preWrapFalse hd _ ih => exact .preWrapFalse hd (ih hcnt)
  | preWrapTrue _ ih => exact .preWrapTrue (ih hcnt)
  | postWrapFalse hd hs _ ih => exact .postWrapFalse hd hs (ih hcnt)
  | postWrapFalse_conv hs _ ih => exact .postWrapFalse_conv hs (ih hcnt)
  | postWrapTrue _ ih => exact .postWrapTrue (ih hcnt)
  | scopedPreWrap _ ih => exact .scopedPreWrap (ih hcnt)
  | compose_left hrem hs1 hs2 hni2 hni1 ho12 h1 =>
    exact .compose_left (fun q => by rw [← hcnt q]; exact hrem q) hs1 hs2 hni2 hni1 ho12 h1
  | compose_right hrem hs1 hs2 hni2 hni1 ho12 h1 h2 =>
    exact .compose_right (fun q => by rw [← hcnt q]; exact hrem q) hs1 hs2 hni2 hni1 ho12 h1 h2
  | seq_left hrem hs1 hs2 hni2 hni1 ho12 h1 =>
    exact .seq_left (fun q => by rw [← hcnt q]; exact hrem q) hs1 hs2 hni2 hni1 ho12 h1
  | seq_right hrem hs1 hs2 hni2 hni1 ho12 h1 h2 =>
    exact .seq_right (fun q => by rw [← hcnt q]; exact hrem q) hs1 hs2 hni2 hni1 ho12 h1 h2

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.of_forall_singleton {t : BackTree ctx GF}
    {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (h : ∀ q ∈ readyOut, BackTreeUnblockedOut t remSelf nt ot blocked [q]) :
    BackTreeUnblockedOut t remSelf nt ot blocked readyOut := by
  induction readyOut with
  | nil => exact .nil
  | cons q qs ih =>
    simpa using BackTreeUnblockedOut.append (h q (.head _)) (ih fun q' hq' => h q' (.tail _ hq'))

/-- Finite, decidable over-approximation of intra-tree input→output dependencies for `BackTreeUnblockedOut`:
    `depPairs` records `(inKey, outKey)` edges; `pass3Out` records outputs of a `compose` that depend on
    `edge₁` (Pass-3 outputs) and are therefore only unblocked when `blocked = []`. -/
structure BackDepSummary where
  depPairs : List ((BackSlotKey × SymTy) × (BackSlotKey × SymTy)) := []
  pass3Out : List (BackSlotKey × SymTy) := []
  deriving DecidableEq, Repr

def BackDepSummary.allows (ds : BackDepSummary)
    (blocked readyOut : List (BackSlotKey × SymTy)) : Prop :=
  blocked = [] ∨ (∀ q ∈ readyOut, q ∉ ds.pass3Out ∧ ∀ p ∈ blocked, (p, q) ∉ ds.depPairs)

def BackDepSummary.map (f : BackSlotKey × SymTy → BackSlotKey × SymTy)
    (ds : BackDepSummary) : BackDepSummary :=
  { depPairs := ds.depPairs.map fun (p, q) => (f p, f q)
    pass3Out := ds.pass3Out.map f }

def BackDepSummary.forLeaf (inKeys outKeys : List (BackSlotKey × SymTy)) : BackDepSummary :=
  { depPairs := inKeys.flatMap fun p => outKeys.map fun q => (p, q)
    pass3Out := [] }

def BackDepSummary.compose (ds₁ ds₂ : BackDepSummary)
    (out₁ out₂ edge₁ edge₂ : List (BackSlotKey × SymTy)) : BackDepSummary :=
  { depPairs :=
      ds₁.depPairs ++ ds₂.depPairs ++
      (ds₁.depPairs.filter fun (_, e₂) => edge₂.contains e₂).flatMap fun (p, _) =>
        out₂.map fun q => (p, q)
    pass3Out :=
      ds₁.pass3Out ++ ds₂.pass3Out ++
      (out₁.filter fun q => edge₁.any fun e₁ => ds₁.depPairs.contains (e₁, q)) ++
      (if edge₂.any (fun e₂ => ds₁.pass3Out.contains e₂ ||
          edge₁.any (fun e₁ => ds₁.depPairs.contains (e₁, e₂)))
        then out₂ else []) }

def BackDepSummary.preWrap (ds : BackDepSummary)
    (preNewIn outKeys : List (BackSlotKey × SymTy)) : BackDepSummary :=
  { depPairs := ds.depPairs ++ preNewIn.flatMap fun p => outKeys.map fun q => (p, q)
    pass3Out := ds.pass3Out }

def BackDepSummary.postWrap (ds : BackDepSummary)
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) : BackDepSummary :=
  { depPairs := ds.depPairs ++
      (ds.depPairs.filter fun (_, q₀) => postOldOut.contains q₀).flatMap fun (p, _) =>
        postNewOut.map fun q => (p, q)
    pass3Out := ds.pass3Out ++
      (if postOldOut.any (ds.pass3Out.contains ·) then postNewOut else []) }

def BackDepSummary.scopedPreWrap (ds : BackDepSummary)
    (cs : List (BackSlotKey × SymTy × SymTy)) : BackDepSummary :=
  { depPairs := ds.depPairs.flatMap fun (p, q) => [(p, q), (bwdCoerce cs p, q)]
    pass3Out := ds.pass3Out }

/-- Acyclic cancellation plan ensuring every self-cancel (`remSelf`) in `t` resolves without cycle
    under `f₁; f₂; f₁` (`compose_rlr`), `f₁; f₂` (`seq`), and wrappers. -/
inductive BackTreePlan : BackTree ctx GF → List (BackSlotKey × SymTy) → BackKeyTree → BackKeyTree → Prop where
  | leaf (u : BackLeaf ctx GF) (nt ot : BackKeyTree) :
      BackTreePlan (.leaf u) [] nt ot
  | bypass (fn sig internalKeys) (nt ot : BackKeyTree) :
      BackTreePlan (.bypass fn sig internalKeys) [] nt ot
  | preWrapFalse (pre preNewIn preOldIn preFired preInternal) {t remSelf n_ext n_t o_t c_o} :
      BackTreePlan t remSelf n_t o_t →
      (∀ p ∈ preOldIn, p ∉ remSelf) →
      (∀ p ∈ preNewIn, p ∉ remSelf) →
      (∀ q, preOldIn.count q ≤ n_t.flatten.count q) →
      (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) →
      BackTreePlan (.preWrap pre preNewIn preOldIn preFired preInternal t)
        remSelf (.preWrap false n_ext n_t) (.preWrap c_o o_t o_t)
  | preWrapTrue (pre preNewIn preOldIn preFired preInternal) {t remSelf n_t o_t c_o} :
      BackTreePlan t remSelf n_t o_t →
      BackTreePlan (.preWrap pre preNewIn preOldIn preFired preInternal t)
        remSelf (.preWrap true n_t n_t) (.preWrap c_o o_t o_t)
  | postWrapFalse (post postOldOut postNewOut postOverwrite postInternal) {t remSelf n_t o_ext o_t c_n} :
      BackTreePlan t remSelf n_t o_t →
      (∀ p ∈ postOldOut, p ∉ remSelf) →
      (∀ q, postOldOut.count q ≤ o_t.flatten.count q) →
      (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) →
      BackTreePlan (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
        remSelf (.postWrap c_n n_t n_t) (.postWrap false o_ext o_t)
  | postWrapTrue (post postOldOut postNewOut postOverwrite postInternal) {t remSelf n_t o_t c_n} :
      BackTreePlan t remSelf n_t o_t →
      BackTreePlan (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
        remSelf (.postWrap c_n n_t n_t) (.postWrap true o_t o_t)
  | scopedPreWrap (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
      (coercions cs_rem : List (BackSlotKey × SymTy × SymTy)) {t remSelf n_ext n_t o_t} :
      BackTreePlan t remSelf n_t o_t →
      (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.1) ∉ remSelf ∧ (c.1, c.2.2) ∉ remSelf) →
      (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
            n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) →
      BackTreePlan (.scopedPreWrap wrapFn coercions t)
        remSelf (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t)
  | compose_rlr {t₁ t₂ : BackTree ctx GF} {remSelf s₁ edge₁ s₂ edge₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ : BackKeyTree} :
      BackTreePlan t₁ s₁ nt₁ ot₁ →
      BackTreePlan t₂ s₂ nt₂ ot₂ →
      (∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q) →
      (∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q) →
      (∀ q, edge₁.count q + s₂.count q ≤ ot₂.flatten.count q) →
      (∀ q, s₁.count q + edge₁.count q ≤ nt₁.flatten.count q) →
      (∀ q, s₂.count q + edge₂.count q ≤ nt₂.flatten.count q) →
      (∀ p ∈ s₁ ++ edge₁, p ∉ nt₂.flatten) →
      (∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten) →
      (∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) →
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ edge₁ edge₂ →
      BackTreePlan (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂)
  | seq {t₁ t₂ : BackTree ctx GF} {remSelf s₁ edge₂ s₂ : List (BackSlotKey × SymTy)}
      {nt₁ nt₂ ot₁ ot₂ : BackKeyTree} :
      BackTreePlan t₁ s₁ nt₁ ot₁ →
      BackTreePlan t₂ s₂ nt₂ ot₂ →
      (∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q) →
      (∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q) →
      (∀ q, s₂.count q ≤ ot₂.flatten.count q) →
      (∀ q, s₁.count q ≤ nt₁.flatten.count q) →
      (∀ q, edge₂.count q + s₂.count q ≤ nt₂.flatten.count q) →
      (∀ p ∈ s₁, p ∉ nt₂.flatten) →
      (∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten) →
      (∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) →
      BackTreePlan (.seq t₁ t₂) remSelf (.seq nt₁ nt₂) (.seq ot₁ ot₂)

omit [LLBCBaseGS GF] in
theorem BackTreePlan.compose_rl {t₁ t₂ : BackTree ctx GF} {remSelf s₁ edge s₂ : List (BackSlotKey × SymTy)}
    {nt₁ nt₂ ot₁ ot₂ : BackKeyTree}
    (hp1 : BackTreePlan t₁ s₁ nt₁ ot₁) (hp2 : BackTreePlan t₂ s₂ nt₂ ot₂)
    (hrem : ∀ q, remSelf.count q = s₁.count q + edge.count q + s₂.count q)
    (hs1 : ∀ q, s₁.count q ≤ ot₁.flatten.count q)
    (hes2 : ∀ q, edge.count q + s₂.count q ≤ ot₂.flatten.count q)
    (hn1 : ∀ q, s₁.count q + edge.count q ≤ nt₁.flatten.count q)
    (hn2 : ∀ q, s₂.count q ≤ nt₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁ ++ edge, p ∉ nt₂.flatten)
    (hni1 : ∀ p ∈ s₂, p ∉ nt₁.flatten)
    (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
    BackTreePlan (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂) :=
  .compose_rlr hp1 hp2 (edge₂ := []) (fun q => by simpa using hrem q) (fun q => by simpa using hs1 q)
    hes2 hn1 (fun q => by simpa using hn2 q) hni2 (fun p hp => hni1 p (by simpa using hp)) ho12 .nil

omit [LLBCBaseGS GF] in
theorem BackTreePlan.compose_lr {t₁ t₂ : BackTree ctx GF} {remSelf s₁ edge s₂ : List (BackSlotKey × SymTy)}
    {nt₁ nt₂ ot₁ ot₂ : BackKeyTree}
    (hp1 : BackTreePlan t₁ s₁ nt₁ ot₁) (hp2 : BackTreePlan t₂ s₂ nt₂ ot₂)
    (hrem : ∀ q, remSelf.count q = s₁.count q + edge.count q + s₂.count q)
    (hs2 : ∀ q, s₂.count q ≤ ot₂.flatten.count q)
    (hes1 : ∀ q, edge.count q + s₁.count q ≤ ot₁.flatten.count q)
    (hn1 : ∀ q, s₁.count q ≤ nt₁.flatten.count q)
    (hn2 : ∀ q, edge.count q + s₂.count q ≤ nt₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁, p ∉ nt₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge, p ∉ nt₁.flatten)
    (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten) :
    BackTreePlan (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂) :=
  .compose_rlr hp1 hp2 (edge₁ := []) (fun q => by have := hrem q; simp; omega)
    hes1 (fun q => by simpa using hs2 q) (fun q => by simpa using hn1 q)
    (fun q => by have := hn2 q; simp; omega) (fun p hp => hni2 p (by simpa using hp)) hni1 ho12
    (.mono_ready (fun q hq => List.count_pos_iff.mp (by
      have := hes1 q; have := List.count_pos_iff.mpr hq; omega)) .empty_blocked)

omit [LLBCBaseGS GF] in
theorem BackTreePlan.count_le_out :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot →
      ∀ q, remSelf.count q ≤ ot.flatten.count q
  | .leaf _, _, _, _, .leaf _ _ _, q => by simp
  | .bypass _ _ _, _, _, _, .bypass _ _ _ _ _, q => by simp
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapFalse _ _ _ _ _ hp _ _ _ _, q =>
    by simpa [BackKeyTree.flatten] using hp.count_le_out q
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapTrue _ _ _ _ _ hp, q =>
    by simpa [BackKeyTree.flatten] using hp.count_le_out q
  | .postWrap _ _ postOldOut postNewOut _ _, remSelf, _, _,
      .postWrapFalse _ _ _ _ _ hp hnot _ hcnt, q => by
    have ih := hp.count_le_out q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : postOldOut.count q = 0 :=
        List.count_eq_zero.mpr fun hm => hnot q hm (List.count_pos_iff.mp hrem)
      have hcntq := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢
      omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem
      simp [hrem]
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapTrue _ _ _ _ _ hp, q =>
    by simpa [BackKeyTree.flatten] using hp.count_le_out q
  | .scopedPreWrap _ _ _, _, _, _, .scopedPreWrap _ _ _ hp _ _, q =>
    by simpa [BackKeyTree.flatten] using hp.count_le_out q
  | .compose _ _, _, _, _, .compose_rlr _ _ hrem hs1 hes2 _ _ _ _ _ _, q => by
    have := hrem q; have := hs1 q; have := hes2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega
  | .seq _ _, _, _, _, .seq _ _ hrem hs1 hs2 _ _ _ _ _, q => by
    have := hrem q; have := hs1 q; have := hs2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega

omit [LLBCBaseGS GF] in
theorem BackTreePlan.remSelf_nil_of_out_nil {t : BackTree ctx GF}
    {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
    (hp : BackTreePlan t remSelf nt ot) (ho : ot.flatten = []) : remSelf = [] := by
  cases remSelf with
  | nil => rfl
  | cons p _ =>
    have hle := hp.count_le_out p
    rw [ho, List.count_nil] at hle
    simp at hle

theorem list_eq_nil_of_count_zero {α : Type} [DecidableEq α] (xs : List α)
    (hz : ∀ q, xs.count q = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a _ => have h := hz a; simp at h

theorem nodup_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | _ :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨_, hm, rfl⟩), nodup_of_nodup_map f h.2⟩

theorem list_map_eq_self {α : Type} (f : α → α) :
    ∀ l : List α, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by simp [h x (.head _), list_map_eq_self f xs fun y hy => h y (.tail _ hy)]

end BackTreeHelpers

section BackTreePureHelpers

omit [LLBCBaseGS GF] in
theorem pureRelayEq_wpWith_elim {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) (γt : LLBCThreadId)
    {t : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {m' : SlotValMap ctx} (h : PureRelayEq t m') {TermPost' : TerminationInfo → IProp GF}
    {Φ : SlotValMap ctx → IProp GF} :
    _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' t Φ ⊢@{IProp GF} |={⊤}=> Φ m' := by
  rw [h, _root_.Aeneas.ITree.wpWith_pure]

end BackTreePureHelpers

end InterpAbsBackAndDag

end Aeneas.IrisWP
