/-
  Wave-3A Partial-Input-Safe Abstraction Backward Closures (`InterpAbsBack`, `InterpAbsDag`)
  & Backward-Closure Algebra (`Aeneas.IrisWP.OwnStateAbs`, Milestone `M47b`).

  Part 2 of the 3-file `M47` decomposition (`OwnStateCore` → `OwnStateAbs` → `OwnState`,
  `AENEAS_LLBC_PORT_PLAN.md` §5.2.3):
  - **Section 1 (`SlotValMap` Predicates & `PureRelayEq`)**: `SlotMapHasKey`, `SlotMapHasKeys`,
      `SlotMapDisjoint`, `SlotMapExtends`, `SlotMapAllFired`, `PureRelayEq`, and
      `readSlotKeysRightProd?` / `writeSlotKeysRightProd` algebra.
  - **Section 2 (`absInKeys`, `InterpAbsInEntries`, `InterpAbsOutEntries`, & `WireSlotBag`)**:
      1-for-1 `execEndAbsBack` / `finalSpecInKeys` / `finalSpecOutKeys` slot-resource predicates
      (`SlotCarrierBridgeRes`, `SlotLoanMutRes`, `SlotValRes`, `WireInRes`, `WireOutRes`,
      `WireSlotBag`, `TypedOutTupleRes`) plus `InterpAbsEntriesF`-preserving output bridges
      and `bindReleasedMutSyms?_some_of_interpAbsOutEntries`.
  - **Section 3 (Partial-Input-Safe `InterpAbsBack` & Whole-DAG `InterpAbsDag`)**:
      `BackExecSpec`, `InterpAbsBackWith`, `InterpAbsBack`, `InterpAbsBack_of_pure_partial`,
      and `InterpAbsDag` (`AllFiredInSlots`, `ActiveFiredDisjoint`, `WireSlotBag`).
  - **Section 4 (Core Backward-Closure Algebra)**:
      `InterpAbsBack_pure_id`, `InterpAbsBack_of_applySlotClosureToMap`,
      `InterpAbsBack_composeBacks` (`composeBacks = f₁; f₂; f₁` across `MergeAbs`), and
      `InterpAbsDag_endAbs_fire`.
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateCore
import Proofs.Aeneas.ITree.WeakestPreLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `SlotValMap` Predicates, `PureRelayEq`, & Read/Write Algebra -/

section SlotValMapAlgebra

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
  {ctx : PolyTyCtx Eff krate fd}

/-- A single `(BackSlotKey, SymTy)` entry is readable via `SlotValMap.getTyped?`. -/
def SlotMapHasKey (m : SlotValMap ctx) (p : BackSlotKey × SymTy) : Prop :=
  (m.getTyped? p.1 p.2).isSome = true

/-- Every `(BackSlotKey, SymTy)` pair in `ks` is readable via `SlotValMap.getTyped?`. -/
def SlotMapHasKeys (m : SlotValMap ctx) (ks : List (BackSlotKey × SymTy)) : Prop :=
  ∀ p ∈ ks, SlotMapHasKey m p

/-- None of `firedSet` is currently populated in `m`. -/
def SlotMapDisjoint (m : SlotValMap ctx) (firedSet : List BackSlotKey) : Prop :=
  ∀ k ∈ firedSet, m k = none

/-- Monotonic key-level extension of `SlotValMap`: every populated slot in `m₁` keeps its
    exact `(τ, a)` entry in `m₂`. -/
def SlotMapExtends (m₁ m₂ : SlotValMap ctx) : Prop :=
  ∀ k v, m₁ k = some v → m₂ k = some v

/-- Every key in `firedSet` is populated in `m`. -/
def SlotMapAllFired (m : SlotValMap ctx) (firedSet : List BackSlotKey) : Prop :=
  ∀ k ∈ firedSet, (m k).isSome = true

/-- Pure-relay `ITree` equality (`t = pure m'`). -/
def PureRelayEq (t : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (m' : SlotValMap ctx) : Prop :=
  t = pure m'

@[simp] theorem SlotMapHasKeys.nil (m : SlotValMap ctx) : SlotMapHasKeys m [] := by
  intro _ h; cases h

theorem SlotMapHasKeys.cons {m : SlotValMap ctx} {p : BackSlotKey × SymTy}
    {ks : List (BackSlotKey × SymTy)} :
    SlotMapHasKeys m (p :: ks) ↔ SlotMapHasKey m p ∧ SlotMapHasKeys m ks := by
  constructor
  · intro h; exact ⟨h p (.head _), fun q hq => h q (.tail _ hq)⟩
  · rintro ⟨hp, hks⟩ q hq
    rcases List.mem_cons.mp hq with rfl | htl
    · exact hp
    · exact hks q htl

theorem SlotMapHasKeys.append_iff {m : SlotValMap ctx} {ks₁ ks₂ : List (BackSlotKey × SymTy)} :
    SlotMapHasKeys m (ks₁ ++ ks₂) ↔ SlotMapHasKeys m ks₁ ∧ SlotMapHasKeys m ks₂ := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append_left _ hp),
      fun p hp => h p (List.mem_append_right _ hp)⟩
  · rintro ⟨h1, h2⟩ p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h1 p hp1
    · exact h2 p hp2

theorem SlotMapHasKeys.mono {m : SlotValMap ctx} {ks₁ ks₂ : List (BackSlotKey × SymTy)}
    (hsub : ∀ p ∈ ks₁, p ∈ ks₂) (h : SlotMapHasKeys m ks₂) : SlotMapHasKeys m ks₁ :=
  fun p hp => h p (hsub p hp)

theorem SlotMapHasKeys.perm {m : SlotValMap ctx} {ks₁ ks₂ : List (BackSlotKey × SymTy)}
    (hp : ks₁.Perm ks₂) (h : SlotMapHasKeys m ks₁) : SlotMapHasKeys m ks₂ :=
  fun q hq => h q (hp.symm.subset hq)

@[simp] theorem SlotMapDisjoint.nil (m : SlotValMap ctx) : SlotMapDisjoint m [] := by
  intro _ h; cases h

theorem SlotMapDisjoint.cons {m : SlotValMap ctx} {k : BackSlotKey} {ks : List BackSlotKey} :
    SlotMapDisjoint m (k :: ks) ↔ m k = none ∧ SlotMapDisjoint m ks := by
  constructor
  · intro h; exact ⟨h k (.head _), fun x hx => h x (.tail _ hx)⟩
  · rintro ⟨hk, hks⟩ x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hk
    · exact hks x htl

theorem SlotMapDisjoint.append_iff {m : SlotValMap ctx} {ks₁ ks₂ : List BackSlotKey} :
    SlotMapDisjoint m (ks₁ ++ ks₂) ↔ SlotMapDisjoint m ks₁ ∧ SlotMapDisjoint m ks₂ := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (List.mem_append_left _ hk),
      fun k hk => h k (List.mem_append_right _ hk)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · exact h1 k hk1
    · exact h2 k hk2

theorem SlotMapDisjoint.mono {m : SlotValMap ctx} {ks₁ ks₂ : List BackSlotKey}
    (hsub : ∀ k ∈ ks₁, k ∈ ks₂) (h : SlotMapDisjoint m ks₂) : SlotMapDisjoint m ks₁ :=
  fun k hk => h k (hsub k hk)

theorem SlotMapDisjoint.insert_of_not_mem {m : SlotValMap ctx} {ks : List BackSlotKey}
    (h : SlotMapDisjoint m ks) {k : BackSlotKey} (hnot : k ∉ ks)
    (τ : SymTy) (a : ctx.carrier τ) :
    SlotMapDisjoint (m.insert k τ a) ks := by
  intro x hx
  have hne : x ≠ k := fun heq => hnot (heq ▸ hx)
  simp [SlotValMap.insert, beq_false_of_ne hne, h x hx]

theorem SlotMapExtends.refl (m : SlotValMap ctx) : SlotMapExtends m m :=
  fun _ _ h => h

theorem SlotMapExtends.trans {m₁ m₂ m₃ : SlotValMap ctx}
    (h12 : SlotMapExtends m₁ m₂) (h23 : SlotMapExtends m₂ m₃) :
    SlotMapExtends m₁ m₃ :=
  fun k v hk => h23 k v (h12 k v hk)

theorem SlotMapExtends.getTyped?_eq {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    {k : BackSlotKey} {τ : SymTy} {a : ctx.carrier τ}
    (hg : m₁.getTyped? k τ = some a) :
    m₂.getTyped? k τ = some a := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m₁ k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rw [hm] at hg
    rw [hext k p hm]
    exact hg

theorem SlotMapExtends.hasKey {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    {p : BackSlotKey × SymTy} (h : SlotMapHasKey m₁ p) : SlotMapHasKey m₂ p := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨a, hext.getTyped?_eq ha⟩

theorem SlotMapExtends.hasKeys {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    {ks : List (BackSlotKey × SymTy)} (h : SlotMapHasKeys m₁ ks) : SlotMapHasKeys m₂ ks :=
  fun p hp => hext.hasKey (h p hp)

theorem SlotMapExtends.insert_of_none {m : SlotValMap ctx} {k : BackSlotKey}
    (hnone : m k = none) (τ : SymTy) (a : ctx.carrier τ) :
    SlotMapExtends m (m.insert k τ a) := by
  intro k' v hk'
  by_cases heq : k' = k
  · subst heq; rw [hnone] at hk'; cases hk'
  · simp [SlotValMap.insert, beq_false_of_ne heq, hk']

theorem SlotMapExtends.allFired {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    {firedSet : List BackSlotKey} (h : SlotMapAllFired m₁ firedSet) :
    SlotMapAllFired m₂ firedSet := by
  intro k hk
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h k hk)
  exact Option.isSome_iff_exists.mpr ⟨v, hext k v hv⟩

@[simp] theorem SlotMapAllFired.nil (m : SlotValMap ctx) : SlotMapAllFired m [] := by
  intro _ h; cases h

theorem SlotMapAllFired.cons {m : SlotValMap ctx} {k : BackSlotKey} {ks : List BackSlotKey} :
    SlotMapAllFired m (k :: ks) ↔ (m k).isSome = true ∧ SlotMapAllFired m ks := by
  constructor
  · intro h; exact ⟨h k (.head _), fun x hx => h x (.tail _ hx)⟩
  · rintro ⟨hk, hks⟩ x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact hk
    · exact hks x htl

theorem SlotMapAllFired.append_iff {m : SlotValMap ctx} {ks₁ ks₂ : List BackSlotKey} :
    SlotMapAllFired m (ks₁ ++ ks₂) ↔ SlotMapAllFired m ks₁ ∧ SlotMapAllFired m ks₂ := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (List.mem_append_left _ hk),
      fun k hk => h k (List.mem_append_right _ hk)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases List.mem_append.mp hk with hk1 | hk2
    · exact h1 k hk1
    · exact h2 k hk2

theorem SlotMapAllFired.mono {m : SlotValMap ctx} {ks₁ ks₂ : List BackSlotKey}
    (hsub : ∀ k ∈ ks₁, k ∈ ks₂) (h : SlotMapAllFired m ks₂) : SlotMapAllFired m ks₁ :=
  fun k hk => h k (hsub k hk)

theorem SlotMapAllFired.insert_self {m : SlotValMap ctx} (k : BackSlotKey)
    (τ : SymTy) (a : ctx.carrier τ) :
    ((m.insert k τ a) k).isSome = true := by
  simp [SlotValMap.insert]

theorem SlotMapAllFired.insert_of_allFired {m : SlotValMap ctx} {ks : List BackSlotKey}
    (h : SlotMapAllFired m ks) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) :
    SlotMapAllFired (m.insert k τ a) ks := by
  intro x hx
  by_cases heq : x = k
  · subst heq; simp [SlotValMap.insert]
  · simp [SlotValMap.insert, beq_false_of_ne heq, h x hx]

theorem PureRelayEq.wpWith {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {MSpecs : MagicSpecs GF Eff} {M : CoPset} {TermPost : TerminationInfo → IProp GF}
    {t : _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} {m' : SlotValMap ctx}
    {Φ : SlotValMap ctx → IProp GF} (hp : PureRelayEq t m') :
    Φ m' ⊢@{IProp GF} Aeneas.ITree.wpWith MSpecs M TermPost t Φ := by
  rw [hp, Aeneas.ITree.wpWith_pure]
  exact fupd_intro

theorem SlotValMap.getTyped?_insert_self (m : SlotValMap ctx) (k : BackSlotKey)
    (τ : SymTy) (a : ctx.carrier τ) :
    (m.insert k τ a).getTyped? k τ = some a := by
  unfold SlotValMap.getTyped? SlotValMap.insert
  simp

theorem SlotValMap.getTyped?_insert_ne (m : SlotValMap ctx) {k k' : BackSlotKey}
    (hne : k' ≠ k) (τ τ' : SymTy) (a : ctx.carrier τ) :
    (m.insert k τ a).getTyped? k' τ' = m.getTyped? k' τ' := by
  unfold SlotValMap.getTyped? SlotValMap.insert
  simp [beq_false_of_ne hne]

/-- `SlotValMap.getTyped?` transport along `τ₁.eraseSlotTy = τ₂.eraseSlotTy`, provided `τ₂` is
    not a `.ref` wrapping an `.array` when `m k` stores a `.slice` (since `.ref` strips to
    `.array` under `eraseSlotTy`). -/
theorem SlotValMap.getTyped?_of_eraseSlotTy_eq (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (hnoRef : ∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd) {a₁ : ctx.carrier τ₁}
    (hg : m.getTyped? k τ₁ = some a₁) :
    ∃ a₂ : ctx.carrier τ₂, m.getTyped? k τ₂ = some a₂ := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg ⊢
    by_cases h1 : τ' = τ₁
    · subst h1
      by_cases h2 : τ' = τ₂
      · subst h2; exact ⟨a', by simp⟩
      · simp [h2, her]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := he1.trans her
        by_cases h2 : τ' = τ₂
        · subst h2; exact ⟨a', by simp⟩
        · simp [h2, he2]
      · simp only [he1, ↓reduceDIte] at hg
        cases τ' <;> cases τ₁ <;> try cases hg
        rename_i e₁ e_m len
        dsimp only at hg
        by_cases he₂ : e₁.eraseSlotTy = e_m.eraseSlotTy
        · simp only [he₂, ↓reduceDIte] at hg
          split at hg <;> try cases hg
          rename_i hlen
          cases τ₂ with
          | array e₂ len' =>
            simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
            obtain ⟨he_m2, rfl⟩ := her
            have he₁₂ : e₁.eraseSlotTy = e₂.eraseSlotTy := he₂.trans he_m2
            have hne_s : SymTy.slice e₁ ≠ SymTy.array e₂ len := by intro hc; cases hc
            have hne_er : (SymTy.slice e₁).eraseSlotTy ≠ (SymTy.array e₂ len).eraseSlotTy := by
              intro hc; simp [SymTy.eraseSlotTy] at hc
            simp only [hne_s, ↓reduceDIte, hne_er, he₁₂, hlen, ↓reduceIte]
            exact ⟨_, rfl⟩
          | ref ρ inner kd => exact absurd rfl (hnoRef ρ inner kd)
          | _ => simp [SymTy.eraseSlotTy] at her
        · simp [he₂] at hg

theorem SlotValMap.getTyped?_of_eqUpToErasedRegions (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (heq : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    {a₁ : ctx.carrier τ₁} (hg : m.getTyped? k τ₁ = some a₁) :
    ∃ a₂ : ctx.carrier τ₂, m.getTyped? k τ₂ = some a₂ := by
  unfold SlotValMap.getTyped? at hg ⊢
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg ⊢
    by_cases h1 : τ' = τ₁
    · subst h1
      by_cases h2 : τ' = τ₂
      · subst h2; exact ⟨a', by simp⟩
      · simp [h2, heq]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := he1.trans heq
        by_cases h2 : τ' = τ₂
        · subst h2; exact ⟨a', by simp⟩
        · simp [h2, he2]
      · simp only [he1, ↓reduceDIte] at hg
        cases τ' <;> cases τ₁ <;> try cases hg
        rename_i e₁ e_m len
        rcases href with harr | href
        · exact absurd rfl (harr e_m len)
        · dsimp only at hg
          by_cases he₂ : e₁.eraseSlotTy = e_m.eraseSlotTy
          · simp only [he₂, ↓reduceDIte] at hg
            split at hg <;> try cases hg
            rename_i hlen
            cases τ₂ with
            | array e₂ len' =>
              simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at heq
              obtain ⟨he_m2, rfl⟩ := heq
              have he₁₂ : e₁.eraseSlotTy = e₂.eraseSlotTy := he₂.trans he_m2
              have hne_s : SymTy.slice e₁ ≠ SymTy.array e₂ len := by intro hc; cases hc
              have hne_er : (SymTy.slice e₁).eraseSlotTy ≠ (SymTy.array e₂ len).eraseSlotTy := by
                intro hc; simp [SymTy.eraseSlotTy] at hc
              simp only [hne_s, ↓reduceDIte, hne_er, he₁₂, hlen, ↓reduceIte]
              exact ⟨_, rfl⟩
            | ref ρ inner kd => exact absurd rfl (href ρ inner kd)
            | _ => simp [SymTy.eraseSlotTy] at heq
          · simp [he₂] at hg

theorem readSlotKeysRightProd?_ext {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (a : rightProdType (τs.map ctx.carrier)),
      readSlotKeysRightProd? ctx m₁ ks τs = some a →
      readSlotKeysRightProd? ctx m₂ ks τs = some a
  | [], [], a, h => by simp [readSlotKeysRightProd?] at h ⊢; exact h
  | [k], [τ], a, h => by
    simp only [readSlotKeysRightProd?] at h ⊢
    exact hext.getTyped?_eq h
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, a, h => by
    simp only [readSlotKeysRightProd?, bind, Option.bind] at h ⊢
    cases hg1 : m₁.getTyped? k₁ τ₁ with
    | none => rw [hg1] at h; cases h
    | some a₁ =>
      rw [hg1] at h
      rw [hext.getTyped?_eq hg1]; dsimp only
      cases hr : readSlotKeysRightProd? ctx m₁ (k₂ :: ks) (τ₂ :: τs) with
      | none => rw [hr] at h; cases h
      | some tl =>
        rw [hr] at h; cases h
        rw [readSlotKeysRightProd?_ext hext (k₂ :: ks) (τ₂ :: τs) tl hr]; rfl
  | [], _ :: _, _, h | _ :: _, [], _, h | [ _ ], _ :: _ :: _, _, h | _ :: _ :: _, [ _ ], _, h => by
    simp [readSlotKeysRightProd?] at h

theorem readSlotKeysRightProd?_of_hasKeys (m : SlotValMap ctx) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy),
      ks.length = τs.length →
      SlotMapHasKeys m (ks.zip τs) →
      ∃ a : rightProdType (τs.map ctx.carrier),
        readSlotKeysRightProd? ctx m ks τs = some a
  | [], [], _, _ => ⟨(), rfl⟩
  | [k], [τ], _, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h (k, τ) (by simp))
    exact ⟨a, by simp [readSlotKeysRightProd?, ha]⟩
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, hlen, h => by
    have hlen' := hlen
    simp only [List.length_cons, Nat.succ.injEq] at hlen'
    have hk1 : SlotMapHasKey m (k₁, τ₁) := h (k₁, τ₁) (by simp)
    obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp hk1
    have htl : SlotMapHasKeys m ((k₂ :: ks).zip (τ₂ :: τs)) := fun p hp =>
      h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    obtain ⟨tl, hrtl⟩ := readSlotKeysRightProd?_of_hasKeys m (k₂ :: ks) (τ₂ :: τs)
      (by simpa using hlen') htl
    exact ⟨(a₁, tl), by simp [readSlotKeysRightProd?, ha₁, hrtl]⟩
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _
  | [ _ ], _ :: _ :: _, hlen, _ | _ :: _ :: _, [ _ ], hlen, _ => by simp at hlen

theorem readSlotKeysRightProd?_none_of_not_hasKeys (m : SlotValMap ctx) :
    ∀ (ks : List BackSlotKey) (τs : List SymTy),
      ks.length = τs.length →
      ¬ SlotMapHasKeys m (ks.zip τs) →
      readSlotKeysRightProd? ctx m ks τs = none
  | [], [], _, hnot => absurd (SlotMapHasKeys.nil m) hnot
  | [k], [τ], _, hnot => by
    rw [readSlotKeysRightProd?]
    cases hg : m.getTyped? k τ with
    | none => rfl
    | some a =>
      exfalso; apply hnot; intro p hp; simp at hp; subst hp
      exact Option.isSome_iff_exists.mpr ⟨a, hg⟩
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, hlen, hnot => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [readSlotKeysRightProd?]
    cases hg1 : m.getTyped? k₁ τ₁ with
    | none => rfl
    | some a₁ =>
      have htl_not : ¬ SlotMapHasKeys m ((k₂ :: ks).zip (τ₂ :: τs)) := by
        intro htl; apply hnot
        rw [List.zip_cons_cons]
        exact SlotMapHasKeys.cons.mpr ⟨Option.isSome_iff_exists.mpr ⟨a₁, hg1⟩, htl⟩
      rw [readSlotKeysRightProd?_none_of_not_hasKeys m (k₂ :: ks) (τ₂ :: τs)
        (by simpa using hlen) htl_not]; rfl
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _
  | [ _ ], _ :: _ :: _, hlen, _ | _ :: _ :: _, [ _ ], hlen, _ => by simp at hlen

theorem writeSlotKeysRightProd_some_of_length_eq :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)),
      ks.length = τs.length →
      ∃ m', writeSlotKeysRightProd ctx m ks τs a = some m'
  | [], [], m, _, _ => ⟨m, rfl⟩
  | [k], [τ], m, a, _ => ⟨m.insert k τ a, rfl⟩
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, (a₁, tl), hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact writeSlotKeysRightProd_some_of_length_eq (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) tl
      (by simpa using hlen)
  | [], _ :: _, _, _, hlen | _ :: _, [], _, _, hlen
  | [ _ ], _ :: _ :: _, _, _, hlen | _ :: _ :: _, [ _ ], _, _, hlen => by simp at hlen

theorem writeSlotKeysRightProd_preserves_isSome :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)) (x : BackSlotKey),
      (m x).isSome = true →
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      (m' x).isSome = true
  | [], [], m, m', _, x, hx, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw; exact hx
  | [k], [τ], m, m', a, x, hx, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    by_cases heq : x = k
    · subst heq; simp [SlotValMap.insert]
    · simp [SlotValMap.insert, beq_false_of_ne heq, hx]
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), x, hx, hw => by
    rw [writeSlotKeysRightProd] at hw
    have hx₁ : ((m.insert k₁ τ₁ a₁) x).isSome = true := by
      by_cases heq : x = k₁
      · subst heq; simp [SlotValMap.insert]
      · simp [SlotValMap.insert, beq_false_of_ne heq, hx]
    exact writeSlotKeysRightProd_preserves_isSome (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl x hx₁ hw
  | [], _ :: _, _, _, _, _, _, hw | _ :: _, [], _, _, _, _, _, hw
  | [ _ ], _ :: _ :: _, _, _, _, _, _, hw | _ :: _ :: _, [ _ ], _, _, _, _, _, hw => by
    simp [writeSlotKeysRightProd] at hw

theorem writeSlotKeysRightProd_allFired :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)),
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      SlotMapAllFired m' ks
  | [], [], m, m', _, hw => by simp [writeSlotKeysRightProd] at hw; subst hw; exact SlotMapAllFired.nil m
  | [k], [τ], m, m', a, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    intro x hx; simp at hx; subst hx; exact SlotMapAllFired.insert_self x τ a
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), hw => by
    rw [writeSlotKeysRightProd] at hw
    have ih := writeSlotKeysRightProd_allFired (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl hw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact writeSlotKeysRightProd_preserves_isSome (k₂ :: ks) (τ₂ :: τs) (m.insert x τ₁ a₁) m' tl x
        (SlotMapAllFired.insert_self x τ₁ a₁) hw
    · exact ih x htl
  | [], _ :: _, _, _, _, hw | _ :: _, [], _, _, _, hw
  | [ _ ], _ :: _ :: _, _, _, _, hw | _ :: _ :: _, [ _ ], _, _, _, hw => by
    simp [writeSlotKeysRightProd] at hw

theorem writeSlotKeysRightProd_eq_of_not_mem :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)) (x : BackSlotKey),
      x ∉ ks →
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      m' x = m x
  | [], [], m, m', _, x, _, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw; rfl
  | [k], [τ], m, m', a, x, hnot, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    have hne : x ≠ k := fun heq => hnot (heq ▸ by simp)
    simp [SlotValMap.insert, beq_false_of_ne hne]
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), x, hnot, hw => by
    rw [writeSlotKeysRightProd] at hw
    have hne : x ≠ k₁ := fun heq => hnot (heq ▸ .head _)
    have htl : x ∉ k₂ :: ks := fun hm => hnot (.tail _ hm)
    rw [writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl x htl hw]
    simp [SlotValMap.insert, beq_false_of_ne hne]
  | [], _ :: _, _, _, _, _, _, hw | _ :: _, [], _, _, _, _, _, hw
  | [ _ ], _ :: _ :: _, _, _, _, _, _, hw | _ :: _ :: _, [ _ ], _, _, _, _, _, hw => by
    simp [writeSlotKeysRightProd] at hw

theorem writeSlotKeysRightProd_extends_of_disjoint
    (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
    (a : rightProdType (τs.map ctx.carrier))
    (hd : SlotMapDisjoint m ks)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m') :
    SlotMapExtends m m' := by
  intro x v hmx
  have hnot : x ∉ ks := fun hm => by rw [hd x hm] at hmx; cases hmx
  rw [writeSlotKeysRightProd_eq_of_not_mem ks τs m m' a x hnot hw, hmx]

theorem writeSlotKeysRightProd_preserves_disjoint
    (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
    (a : rightProdType (τs.map ctx.carrier)) (F : List BackSlotKey)
    (hdisjF : SlotMapDisjoint m F) (hsep : ∀ k ∈ F, k ∉ ks)
    (hw : writeSlotKeysRightProd ctx m ks τs a = some m') :
    SlotMapDisjoint m' F := by
  intro k hk
  rw [writeSlotKeysRightProd_eq_of_not_mem ks τs m m' a k (hsep k hk) hw, hdisjF k hk]

theorem writeSlotKeysRightProd_hasKeys :
    ∀ (ks : List BackSlotKey) (τs : List SymTy) (m m' : SlotValMap ctx)
      (a : rightProdType (τs.map ctx.carrier)),
      ks.Nodup →
      ks.length = τs.length →
      writeSlotKeysRightProd ctx m ks τs a = some m' →
      SlotMapHasKeys m' (ks.zip τs)
  | [], [], _, _, _, _, _, _ => SlotMapHasKeys.nil _
  | [k], [τ], m, m', a, _, _, hw => by
    simp only [writeSlotKeysRightProd, Option.some.injEq] at hw; subst hw
    intro p hp; simp at hp; subst hp
    exact Option.isSome_iff_exists.mpr ⟨a, SlotValMap.getTyped?_insert_self m k τ a⟩
  | k₁ :: k₂ :: ks, τ₁ :: τ₂ :: τs, m, m', (a₁, tl), hnd, hlen, hw => by
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [writeSlotKeysRightProd] at hw
    have ih := writeSlotKeysRightProd_hasKeys (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl
      hnd.2 (by simpa using hlen) hw
    rw [List.zip_cons_cons]
    refine SlotMapHasKeys.cons.mpr ⟨?_, ih⟩
    refine Option.isSome_iff_exists.mpr ⟨a₁, ?_⟩
    have hnot : k₁ ∉ k₂ :: ks := hnd.1
    unfold SlotValMap.getTyped?
    rw [writeSlotKeysRightProd_eq_of_not_mem (k₂ :: ks) (τ₂ :: τs) (m.insert k₁ τ₁ a₁) m' tl k₁ hnot hw]
    exact SlotValMap.getTyped?_insert_self m k₁ τ₁ a₁
  | [], _ :: _, _, _, _, _, hlen, _ | _ :: _, [], _, _, _, _, hlen, _
  | [ _ ], _ :: _ :: _, _, _, _, _, hlen, _ | _ :: _ :: _, [ _ ], _, _, _, _, hlen, _ => by
    simp at hlen

end SlotValMapAlgebra

/-! ## Section 2: `absInKeys`, `InterpAbsInEntries`, `InterpAbsOutEntries`, & `WireSlotBag` -/

section AbsSlotResources

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Ordered backward-input `(BackSlotKey, SymTy)` pairs extracted from a single `AbsProjEntry`. -/
def absInKeysOfEntry : AbsProjEntry → List (BackSlotKey × SymTy)
  | .loanMut ℓ τ => [(.loan ℓ, τ)]
  | .projLoans σ τ rs => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .symProj σ τ rs true => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | _ => []

/-- Ordered backward-output `(BackSlotKey, SymTy)` pairs extracted from a single `AbsProjEntry`. -/
def absOutKeysOfEntry : AbsProjEntry → List (BackSlotKey × SymTy)
  | .borrowMut ℓ v => (v.absBorrowMutPointeeTy?).toList.map fun τ => (.loan ℓ, τ)
  | .projBorrows σ τ rs => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .symProj σ τ rs false => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | _ => []

/-- All backward-input `(BackSlotKey, SymTy)` pairs expected by `A : RegionAbs`. -/
def absInKeys (A : RegionAbs) : List (BackSlotKey × SymTy) :=
  A.entries.flatMap absInKeysOfEntry

/-- All backward-output `(BackSlotKey, SymTy)` pairs produced by `A : RegionAbs`. -/
def absOutKeys (A : RegionAbs) : List (BackSlotKey × SymTy) :=
  A.entries.flatMap absOutKeysOfEntry

@[simp] theorem absInKeysOfEntry_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    absInKeysOfEntry (.borrowShr ℓ ty) = [] := rfl
@[simp] theorem absInKeysOfEntry_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    absInKeysOfEntry (.loanShr ℓ snap) = [] := rfl
@[simp] theorem absInKeysOfEntry_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    absInKeysOfEntry (.borrowMut ℓ v) = [] := rfl
@[simp] theorem absInKeysOfEntry_projBorrows (σ : SymId) (ty : SymTy) (rs : List RegionVar) :
    absInKeysOfEntry (.projBorrows σ ty rs) = [] := rfl

@[simp] theorem absOutKeysOfEntry_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    absOutKeysOfEntry (.loanMut ℓ ty) = [] := rfl
@[simp] theorem absOutKeysOfEntry_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    absOutKeysOfEntry (.loanShr ℓ snap) = [] := rfl
@[simp] theorem absOutKeysOfEntry_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    absOutKeysOfEntry (.borrowShr ℓ ty) = [] := rfl
@[simp] theorem absOutKeysOfEntry_projLoans (σ : SymId) (ty : SymTy) (rs : List RegionVar) :
    absOutKeysOfEntry (.projLoans σ ty rs) = [] := rfl

/-- Carrier-bridge witness tying a Layer-1 `ctx.carrier τ` value `a_l1` to every resolved Layer-2
    `H : HiTyRel` (`env.resolve? τ = some H`) via `bridge.rel`. -/
def SlotCarrierBridgeRel {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (τ : SymTy) (a_l1 : ctx.carrier τ) : Prop :=
  ∀ (H : HiTyRel T GF Eff pc) (hres : env.resolve? τ = some H),
    ∃ a_hi : H.HiTy, bridge.rel τ H hres a_l1 a_hi

/-- Per-slot resource predicate asserting `m.getTyped? k τ = some a_l1` paired with
    `SlotCarrierBridgeRel` (persistent / `SlotMapExtends`-monotone). -/
noncomputable def SlotCarrierBridgeRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (k : BackSlotKey) (τ : SymTy)
    (m : SlotValMap ctx) : IProp GF :=
  iprop(∃ a_l1 : ctx.carrier τ,
    ⌜m.getTyped? k τ = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge τ a_l1⌝)

theorem SlotCarrierBridgeRes_to_hasKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotCarrierBridgeRes env ctx bridge k τ m ⊢@{IProp GF} ⌜SlotMapHasKey m (k, τ)⌝ := by
  unfold SlotCarrierBridgeRes
  iintro ⟨%a, %⟨hg, _⟩⟩
  ipureintro; exact Option.isSome_iff_exists.mpr ⟨a, hg⟩

theorem SlotCarrierBridgeRes_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {k : BackSlotKey} {τ : SymTy}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    SlotCarrierBridgeRes env ctx bridge k τ m₁ ⊢@{IProp GF}
      SlotCarrierBridgeRes env ctx bridge k τ m₂ := by
  unfold SlotCarrierBridgeRes
  iintro ⟨%a, %⟨hg, hrel⟩⟩
  iexists a; ipureintro; exact ⟨hext.getTyped?_eq hg, hrel⟩

theorem SlotCarrierBridgeRes_of_eraseSlotTy_eq {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {k : BackSlotKey} {τ₁ τ₂ : SymTy} {m : SlotValMap ctx}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    (hcompat : ∀ a₁ a₂, m.getTyped? k τ₁ = some a₁ → m.getTyped? k τ₂ = some a₂ →
      SlotCarrierBridgeRel env ctx bridge τ₁ a₁ → SlotCarrierBridgeRel env ctx bridge τ₂ a₂) :
    SlotCarrierBridgeRes env ctx bridge k τ₁ m ⊢@{IProp GF}
      SlotCarrierBridgeRes env ctx bridge k τ₂ m := by
  unfold SlotCarrierBridgeRes
  iintro ⟨%a₁, %⟨hg1, hrel1⟩⟩
  obtain ⟨a₂, hg2⟩ := SlotValMap.getTyped?_of_eqUpToErasedRegions m k her href hg1
  iexists a₂; ipureintro; exact ⟨hg2, hcompat a₁ a₂ hg1 hg2 hrel1⟩

/-- Per-slot Iris resource table for `.proj`, `.loanInner`, `.callWire`, and borrow-bearing `.loan`
    entries (lives in `Type 0` so `CharonStateInterp` / `InterpAbsDag` can quantify over it). -/
abbrev SlotResMap {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) : Type :=
  (k : BackSlotKey) → (τ : SymTy) → ctx.carrier τ → IProp GF

/-- Physical Iris resource attached to a backward slot `(k, τ)` at Layer-1 value `a_l1`:
    - for `.loan ℓ` when `env.resolve? τ = some H`: canonically carries
      `∃ a_hi, ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ hiLoanMutTok H γt (L ℓ) a_hi`
      (covering both sized `H` and unsized `[T]` for `sliceIndexMutLFnSpec` & `aeneasPolyFnSpec`);
    - for borrow-bearing `.loan ℓ` (`env.resolve? τ = none`) and `.proj`/`.loanInner`/`.callWire`:
      delegates to `slotRes k τ a_l1`. -/
noncomputable def LoanMutSlotPayload {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (k : BackSlotKey) (τ : SymTy) (a_l1 : ctx.carrier τ) : IProp GF :=
  match k with
  | .loan ℓ =>
    match hres : env.resolve? τ with
    | some H =>
      iprop(∃ a_hi : H.HiTy,
        ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗ hiLoanMutTok H γt (L ℓ) a_hi)
    | none => slotRes (.loan ℓ) τ a_l1
  | _ => slotRes k τ a_l1

/-- Linear backward-slot resource combining `m.getTyped? k τ = some a_l1`, `SlotCarrierBridgeRel`,
    and linear `LoanMutSlotPayload` (`hiLoanMutTok` or `slotRes`). -/
noncomputable def SlotResEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) : IProp GF :=
  iprop(∃ a_l1 : ctx.carrier τ,
    ⌜m.getTyped? k τ = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge τ a_l1⌝ ∗
    LoanMutSlotPayload env ctx bridge L γt slotRes k τ a_l1)

theorem LoanMutSlotPayload_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (k : BackSlotKey) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hL : ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    LoanMutSlotPayload env ctx bridge L₁ γt slotRes k τ a_l1 =
      LoanMutSlotPayload env ctx bridge L₂ γt slotRes k τ a_l1 := by
  cases k with
  | loan ℓ => dsimp only [LoanMutSlotPayload]; rw [hL ℓ rfl]
  | _ => rfl

theorem SlotResEntry_to_hasKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes k τ m ⊢@{IProp GF} ⌜SlotMapHasKey m (k, τ)⌝ := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, _⟩, _⟩
  ipureintro; exact Option.isSome_iff_exists.mpr ⟨a, hg⟩

theorem SlotResEntry_to_bridgeRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes k τ m ⊢@{IProp GF}
      SlotCarrierBridgeRes env ctx bridge k τ m := by
  unfold SlotResEntry SlotCarrierBridgeRes
  iintro ⟨%a, %⟨hg, hrel⟩, _⟩
  iexists a; ipureintro; exact ⟨hg, hrel⟩

theorem SlotResEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {k : BackSlotKey} {τ : SymTy}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    SlotResEntry env ctx bridge L γt slotRes k τ m₁ ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes k τ m₂ := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
  iexists a; isplitr; · { ipureintro; exact ⟨hext.getTyped?_eq hg, hrel⟩ }
  iexact Hpay

theorem SlotResEntry_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx)
    (hL : ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    SlotResEntry env ctx bridge L₁ γt slotRes k τ m =
      SlotResEntry env ctx bridge L₂ γt slotRes k τ m := by
  cases k with
  | loan ℓ =>
    have hEq : L₁ ℓ = L₂ ℓ := hL ℓ rfl
    unfold SlotResEntry LoanMutSlotPayload; dsimp only; rw [hEq]
  | _ => rfl

/-- Pointwise `SlotResEntry` bag across a list of `(BackSlotKey, SymTy)` wire keys. -/
noncomputable def WireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  [∗list] p ∈ ks, SlotResEntry env ctx bridge L γt slotRes p.1 p.2 m

noncomputable abbrev WireInRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (wireIn : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  WireSlotBag env ctx bridge L γt slotRes wireIn m

noncomputable abbrev WireOutRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (wireOut : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  WireSlotBag env ctx bridge L γt slotRes wireOut m

@[simp] theorem WireSlotBag_nil {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes [] m = iprop(emp) := by
  simp [WireSlotBag]

theorem WireSlotBag_cons {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (p : BackSlotKey × SymTy) (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes (p :: ks) m ⊣⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes p.1 p.2 m ∗
        WireSlotBag env ctx bridge L γt slotRes ks m :=
  BigSepL.bigSepL_cons (PROP := IProp GF)
    (Φ := fun _ (q : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes q.1 q.2 m)

theorem WireSlotBag_append {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (ks₁ ks₂ : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes (ks₁ ++ ks₂) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes ks₁ m ∗
        WireSlotBag env ctx bridge L γt slotRes ks₂ m :=
  BigSepL.bigSepL_append (PROP := IProp GF)
    (Φ := fun _ (q : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes q.1 q.2 m)

theorem WireSlotBag_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    (ks : List (BackSlotKey × SymTy)) {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    WireSlotBag env ctx bridge L γt slotRes ks m₁ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes ks m₂ := by
  induction ks with
  | nil => exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₁).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₂).2
    exact BI.sep_mono (SlotResEntry_extends hext) ih

theorem WireSlotBag_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx)
    (hL : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    WireSlotBag env ctx bridge L₁ γt slotRes ks m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes ks m := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L₁ γt slotRes p ks m).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L₂ γt slotRes p ks m).symm
    have heq := SlotResEntry_congr_loan env ctx bridge γt slotRes p.1 p.2 m (hL p (.head _))
    exact BI.sep_congr (heq ▸ .rfl) (ih fun q hq => hL q (.tail _ hq))

theorem WireSlotBag_to_hasKeys {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {ks : List (BackSlotKey × SymTy)} {m : SlotValMap ctx} :
    WireSlotBag env ctx bridge L γt slotRes ks m ⊢@{IProp GF} ⌜SlotMapHasKeys m ks⌝ := by
  induction ks with
  | nil => iintro _; ipureintro; exact SlotMapHasKeys.nil m
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m).1.trans ?_
    iintro ⟨Hp, Hks⟩
    ihave %hp := SlotResEntry_to_hasKey $$ Hp
    ihave %hks := ih $$ Hks
    ipureintro; exact SlotMapHasKeys.cons.mpr ⟨hp, hks⟩

theorem WireSlotBag_split_by_pred {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (P : BackSlotKey × SymTy → Bool) (m : SlotValMap ctx) :
    ∀ ks : List (BackSlotKey × SymTy),
      WireSlotBag env ctx bridge L γt slotRes ks m ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (ks.filter P) m ∗
          WireSlotBag env ctx bridge L γt slotRes (ks.filter (fun p => !P p)) m
  | [] => by simp only [List.filter_nil, WireSlotBag_nil]; iintro _; isplitl [] <;> itrivial
  | p :: ks => by
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m).1.trans ?_
    iintro ⟨Hp, Hks⟩
    icases (WireSlotBag_split_by_pred env ctx bridge L γt slotRes P m ks) $$ Hks with ⟨H1, H2⟩
    by_cases hp : P p = true
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      isplitl [Hp H1]
      · iapply (WireSlotBag_cons env ctx bridge L γt slotRes p (ks.filter P) m).mpr; iframe Hp H1
      · iexact H2
    · have hpf : P p = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      isplitl [H1]; · iexact H1
      · iapply (WireSlotBag_cons env ctx bridge L γt slotRes p (ks.filter (fun p => !P p)) m).mpr
        iframe Hp H2

/-- Backward-input slot interpretation for a single `AbsProjEntry` on `m : SlotValMap ctx`
    (`.loanMut`, `.projLoans`, and active `.symProj`), carrying linear `SlotResEntry` payloads. -/
noncomputable def InterpAbsInEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) : AbsProjEntry → IProp GF
  | .loanMut ℓ τ => SlotResEntry env ctx bridge L γt slotRes (.loan ℓ) τ m
  | .projLoans σ τ rs =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
      | none => iprop(emp)
  | .symProj σ τ rs true =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
      | none => iprop(emp)
  | _ => iprop(emp)

/-- List-level backward-input slot interpretation for `es : List AbsProjEntry`. -/
noncomputable def InterpAbsInEntries {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) (es : List AbsProjEntry) : IProp GF :=
  [∗list] e ∈ es, InterpAbsInEntry env ctx bridge L γt slotRes m e

/-- Backward-output slot interpretation for a single `(e : AbsProjEntry, f : AbsEntryFrac)` pair
    on `m : SlotValMap ctx` (`.borrowMut`, `.projBorrows`, and output `.symProj`), carrying
    linear `SlotResEntry` payloads. -/
noncomputable def InterpAbsOutEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (_Γ : SymValTypedEnv T GF Eff pc) (_Γ_symB : SymBValEnv)
    (_S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) (e : AbsProjEntry) (_f : AbsEntryFrac) : IProp GF :=
  match e with
  | .borrowMut ℓ v =>
    match v.absBorrowMutPointeeTy? with
    | some τ => SlotResEntry env ctx bridge L γt slotRes (.loan ℓ) τ m
    | none => iprop(emp)
  | .projBorrows σ τ rs =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
      | none => iprop(emp)
  | .symProj σ τ rs false =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
      | none => iprop(emp)
  | _ => iprop(emp)

/-- Explicit-fraction list-level backward-output slot interpretation (`[P1-1]` `fs : List AbsEntryFrac`). -/
noncomputable def InterpAbsOutEntries {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(⌜es.length = fs.length⌝ ∗
    [∗list] p ∈ es.zip fs, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes m p.1 p.2)

theorem InterpAbsInEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (e : AbsProjEntry) :
    InterpAbsInEntry env ctx bridge L γt slotRes m₁ e ⊢@{IProp GF}
      InterpAbsInEntry env ctx bridge L γt slotRes m₂ e := by
  have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m₁
        | none => iprop(emp)) ⊢@{IProp GF}
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m₂
        | none => iprop(emp)) := by
    intro σ τ rs; induction rs with
    | nil => exact .rfl
    | cons r rs ih =>
      refine BigSepL.bigSepL_cons.1.trans (.trans ?_ BigSepL.bigSepL_cons.2)
      refine BI.sep_mono ?_ ih
      cases τ.giveBackSlotTy? [r] with
      | none => exact .rfl
      | some τ_s => exact SlotResEntry_extends hext
  cases e with
  | loanMut ℓ τ => exact SlotResEntry_extends hext
  | projLoans σ τ rs => exact hregs σ τ rs
  | symProj σ τ rs isLoan =>
    cases isLoan
    · exact .rfl
    · exact hregs σ τ rs
  | _ => exact .rfl

theorem InterpAbsInEntries_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (es : List AbsProjEntry) :
    InterpAbsInEntries env ctx bridge L γt slotRes m₁ es ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes m₂ es := by
  induction es with
  | nil => exact .rfl
  | cons e es ih =>
    unfold InterpAbsInEntries
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (InterpAbsInEntry_extends hext e) ih

theorem InterpAbsInEntries_equiv_wireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx) :
    ∀ es : List AbsProjEntry,
      InterpAbsInEntries env ctx bridge L γt slotRes m es ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (es.flatMap absInKeysOfEntry) m
  | [] => (BigSepL.bigSepL_nil (PROP := IProp GF)
      (Φ := fun _ e' => InterpAbsInEntry env ctx bridge L γt slotRes m e')).trans
      (WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl)
  | e :: es => by
    simp only [List.flatMap_cons]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ e' => InterpAbsInEntry env ctx bridge L γt slotRes m e')).trans ?_
    refine .trans ?_ (WireSlotBag_append env ctx bridge L γt slotRes
      (absInKeysOfEntry e) (es.flatMap absInKeysOfEntry) m).symm
    refine BI.sep_congr ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m es)
    have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
        ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
          | none => iprop(emp)) ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes
          (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m := by
      intro σ τ rs; induction rs with
      | nil => exact BigSepL.bigSepL_nil.trans (WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl)
      | cons r rs ih =>
        simp only [List.filterMap_cons]
        refine BigSepL.bigSepL_cons.trans ?_
        cases τ.giveBackSlotTy? [r] with
        | none =>
          dsimp only; exact (BI.sep_congr .rfl ih).trans BI.emp_sep
        | some τ_s =>
          dsimp only
          exact (BI.sep_congr .rfl ih).trans
            (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).symm
    cases e with
    | loanMut ℓ τ =>
      dsimp only [InterpAbsInEntry, absInKeysOfEntry]
      have hnil : WireSlotBag env ctx bridge L γt slotRes [] m ⊣⊢@{IProp GF} emp :=
        WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl
      exact (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ) [] m).symm.trans
        ((BI.sep_congr .rfl hnil).trans BI.sep_emp) |>.symm
    | projLoans σ τ rs => exact hregs σ τ rs
    | symProj σ τ rs isLoan =>
      cases isLoan
      · exact .rfl
      · exact hregs σ τ rs
    | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => exact .rfl

theorem InterpAbsInEntries_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx)
    (es : List AbsProjEntry)
    (hL : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ es → L₁ ℓ = L₂ ℓ) :
    InterpAbsInEntries env ctx bridge L₁ γt slotRes m es ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L₂ γt slotRes m es := by
  refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₁ γt slotRes m es).trans ?_
  refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₂ γt slotRes m es).symm
  refine WireSlotBag_congr_loan env ctx bridge γt slotRes (es.flatMap absInKeysOfEntry) m ?_
  intro p hp ℓ hk
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨e, he, hpe⟩
  cases e with
  | loanMut ℓ' ty' =>
    simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, or_false] at hpe
    rcases hpe with rfl; cases hk; exact hL _ ty' he
  | projLoans σ τ rs =>
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, hpeq⟩
    rw [← hpeq] at hk; cases hk
  | symProj σ τ rs isLoan =>
    cases isLoan
    · simp [absInKeysOfEntry] at hpe
    · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩
      rw [← hpeq] at hk; cases hk
  | _ => simp [absInKeysOfEntry] at hpe

theorem InterpAbsOutEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (e : AbsProjEntry) (f : AbsEntryFrac) :
    InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes m₁ e f ⊢@{IProp GF}
      InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes m₂ e f := by
  have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m₁
        | none => iprop(emp)) ⊢@{IProp GF}
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m₂
        | none => iprop(emp)) := by
    intro σ τ rs; induction rs with
    | nil => exact .rfl
    | cons r rs ih =>
      refine BigSepL.bigSepL_cons.1.trans (.trans ?_ BigSepL.bigSepL_cons.2)
      refine BI.sep_mono ?_ ih
      cases τ.giveBackSlotTy? [r] with
      | none => exact .rfl
      | some τ_s => exact SlotResEntry_extends hext
  cases e with
  | borrowMut ℓ v =>
    dsimp only [InterpAbsOutEntry]
    cases v.absBorrowMutPointeeTy? with
    | none => exact .rfl
    | some τ => exact SlotResEntry_extends hext
  | projBorrows σ τ rs => exact hregs σ τ rs
  | symProj σ τ rs isLoan =>
    cases isLoan
    · exact hregs σ τ rs
    · exact .rfl
  | _ => exact .rfl

theorem InterpAbsOutEntries_nil {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m [] [] ⊣⊢@{IProp GF} emp := by
  unfold InterpAbsOutEntries
  simp only [List.length_nil, List.zip_nil_left]
  isplit
  · iintro ⟨_, _⟩; itrivial
  · iintro _; isplitr; · ipureintro; trivial
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

theorem InterpAbsOutEntries_cons {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx)
    (e : AbsProjEntry) (es : List AbsProjEntry) (f : AbsEntryFrac) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m (e :: es) (f :: fs) ⊣⊢@{IProp GF}
      InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes m e f ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m es fs := by
  unfold InterpAbsOutEntries
  simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons]
  isplit
  · iintro ⟨%hl, H⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iexact Hhd
    isplitr; · ipureintro; exact hl
    iexact Htl
  · iintro ⟨Hhd, ⟨%hl, Htl⟩⟩
    isplitr; · ipureintro; exact hl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Htl

theorem InterpAbsOutEntries_append {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    (hlen : es₁.length = fs₁.length) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m (es₁ ++ es₂) (fs₁ ++ fs₂) ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m es₁ fs₁ ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m es₂ fs₂ := by
  induction es₁ generalizing fs₁ with
  | nil =>
    cases fs₁ with
    | nil =>
      simp only [List.nil_append]
      exact (BI.sep_congr (InterpAbsOutEntries_nil ..) .rfl).trans BI.emp_sep |>.symm
    | cons _ _ => simp at hlen
  | cons e es₁ ih =>
    cases fs₁ with
    | nil => simp at hlen
    | cons f fs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append]
      refine (InterpAbsOutEntries_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr .rfl (ih fs₁ hlen)) ?_
      refine BI.sep_assoc.symm.trans ?_
      exact BI.sep_congr (InterpAbsOutEntries_cons ..).symm .rfl

theorem InterpAbsOutEntries_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m₁ es fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m₂ es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact .rfl
    | cons _ _ => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
  | cons e es ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans (.trans ?_ (InterpAbsOutEntries_cons ..).2)
      exact BI.sep_mono (InterpAbsOutEntry_extends hext e f) (ih fs)

theorem InterpAbsOutEntries_equiv_wireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m es fs ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes (es.flatMap absOutKeysOfEntry) m
  | [], [], _ => (InterpAbsOutEntries_nil ..).trans
      (WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl)
  | [], _ :: _, hlen | _ :: _, [], hlen => by simp at hlen
  | e :: es, f :: fs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.flatMap_cons]
    refine (InterpAbsOutEntries_cons ..).trans ?_
    refine .trans ?_ (WireSlotBag_append env ctx bridge L γt slotRes
      (absOutKeysOfEntry e) (es.flatMap absOutKeysOfEntry) m).symm
    refine BI.sep_congr ?_
      (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m es fs hlen)
    have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
        ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
          | none => iprop(emp)) ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes
          (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m := by
      intro σ τ rs; induction rs with
      | nil => exact BigSepL.bigSepL_nil.trans (WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl)
      | cons r rs ih =>
        simp only [List.filterMap_cons]
        refine BigSepL.bigSepL_cons.trans ?_
        cases τ.giveBackSlotTy? [r] with
        | none => dsimp only; exact (BI.sep_congr .rfl ih).trans BI.emp_sep
        | some τ_s =>
          dsimp only
          exact (BI.sep_congr .rfl ih).trans
            (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).symm
    cases e with
    | borrowMut ℓ v =>
      dsimp only [InterpAbsOutEntry, absOutKeysOfEntry]
      cases v.absBorrowMutPointeeTy? with
      | none => exact .rfl
      | some τ =>
        dsimp only
        have hnil : WireSlotBag env ctx bridge L γt slotRes [] m ⊣⊢@{IProp GF} emp :=
          WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl
        exact (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ) [] m).symm.trans
          ((BI.sep_congr .rfl hnil).trans BI.sep_emp) |>.symm
    | projBorrows σ τ rs => exact hregs σ τ rs
    | symProj σ τ rs isLoan =>
      cases isLoan
      · exact hregs σ τ rs
      · exact .rfl
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ => exact .rfl

theorem InterpAbsOutEntries_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : es.length = fs.length)
    (hL : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ es → L₁ ℓ = L₂ ℓ) :
    InterpAbsOutEntries env ctx bridge L₁ Γ Γ_symB S γt slotRes m es fs ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L₂ Γ Γ_symB S γt slotRes m es fs := by
  refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₁ Γ Γ_symB S γt slotRes m es fs hlen).trans ?_
  refine .trans ?_
    (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₂ Γ Γ_symB S γt slotRes m es fs hlen).symm
  refine WireSlotBag_congr_loan env ctx bridge γt slotRes (es.flatMap absOutKeysOfEntry) m ?_
  intro p hp ℓ hk
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨e, he, hpe⟩
  cases e with
  | borrowMut ℓ' v =>
    simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
    rcases hpe with ⟨_, _, hpeq⟩
    rw [← hpeq] at hk; cases hk; exact hL _ v he
  | projBorrows σ τ rs =>
    simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, hpeq⟩
    rw [← hpeq] at hk; cases hk
  | symProj σ τ rs isLoan =>
    cases isLoan
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩
      rw [← hpeq] at hk; cases hk
    · simp [absOutKeysOfEntry] at hpe
  | _ => simp [absOutKeysOfEntry] at hpe

/-- Projected `.projBorrows`/`.symProj _ _ _ false` output `(BackSlotKey, SymTy)` pairs
    (disjoint from mutable-borrow `.loan ℓ` outputs handled by `outSymsSlotBag`). -/
def absProjOutKeysOfEntry : AbsProjEntry → List (BackSlotKey × SymTy)
  | .projBorrows σ τ rs => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | .symProj σ τ rs false => rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)
  | _ => []

/-- Collect all `(ℓ, τ)` mutable-borrow output requirements from `ReleaseAbsEntriesSyms`,
    carrying linear `SlotResEntry` payloads (`hiLoanMutTok` / `slotRes`). -/
noncomputable def outSymsSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : IProp GF :=
  [∗list] p ∈ outSyms, SlotResEntry env ctx bridge L γt slotRes (.loan p.1) p.2.2 m

private theorem ovs_absOutEntry_projRegs_to_wireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (m : SlotValMap ctx)
    (σ : SymId) (ty : SymTy) :
    ∀ R : List RegionVar,
      ([∗list] r ∈ R, match ty.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
        | none => iprop(emp)) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes
        (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m
  | [] => by simp only [List.filterMap_nil, WireSlotBag_nil]; iintro _; itrivial
  | r :: rs => by
    simp only [List.filterMap_cons]
    have hcons : ([∗list] x ∈ r :: rs, match ty.giveBackSlotTy? [x] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ x) τ_s m
          | none => iprop(emp)) ⊢@{IProp GF}
        (match ty.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ r) τ_s m
          | none => iprop(emp)) ∗
        ([∗list] x ∈ rs, match ty.giveBackSlotTy? [x] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ x) τ_s m
          | none => iprop(emp)) :=
      (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x =>
        match ty.giveBackSlotTy? [x] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes (.proj σ x) τ_s m
        | none => iprop(emp))).1
    refine hcons.trans ?_
    iintro ⟨Hr, Hrs⟩
    cases hgb : ty.giveBackSlotTy? [r] with
    | none =>
      simp only [Option.map_none]
      iapply (ovs_absOutEntry_projRegs_to_wireSlotBag env ctx bridge L γt slotRes m σ ty rs)
      iexact Hrs
    | some τ_s =>
      simp only [Option.map_some]
      iapply (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).mpr
      isplitl [Hr]; · iexact Hr
      iapply (ovs_absOutEntry_projRegs_to_wireSlotBag env ctx bridge L γt slotRes m σ ty rs)
      iexact Hrs

theorem InterpAbsOutEntries_to_outSymsSlotBag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {m : SlotValMap ctx} {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω es outSyms Ω')
    (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m es fs ⊢@{IProp GF}
      outSymsSlotBag env ctx bridge L γt slotRes m outSyms ∗
        WireSlotBag env ctx bridge L γt slotRes (es.flatMap absProjOutKeysOfEntry) m := by
  induction hrel generalizing fs with
  | nil _ =>
    unfold outSymsSlotBag
    iintro _; isplitl []
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · simp only [List.flatMap_nil, WireSlotBag_nil]; itrivial
  | @borrowShr _ _ ℓ ty es' _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨_, Htl⟩
      simp only [List.flatMap_cons, absProjOutKeysOfEntry, List.nil_append]
      iapply ih; iexact Htl
  | @borrowMut _ _ ℓ _ ty _ _ _ σ hty _ _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Hout, Hproj⟩
      simp only [List.flatMap_cons, absProjOutKeysOfEntry, List.nil_append]
      isplitl [Hhd Hout]
      · unfold outSymsSlotBag
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
            SlotResEntry env ctx bridge L γt slotRes (.loan p.1) p.2.2 m)).mpr
        isplitl [Hhd]
        · irevert Hhd; dsimp only [InterpAbsOutEntry]; rw [hty]; iintro Hhd; iexact Hhd
        · iexact Hout
      · iexact Hproj
  | projBorrows _ _ _ _ _ _ _ ih
  | symProjBorrow _ _ _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Hout, Hproj⟩
      simp only [List.flatMap_cons, absProjOutKeysOfEntry]
      isplitl [Hout]; · iexact Hout
      iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).mpr
      isplitr [Hproj]
      · irevert Hhd; dsimp only [InterpAbsOutEntry]; iintro Hhd
        iapply (ovs_absOutEntry_projRegs_to_wireSlotBag env ctx bridge L γt slotRes m _ _ _)
        iexact Hhd
      · iexact Hproj

private theorem bindReleasedMutSyms?_step_preserves {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (m : SlotValMap ctx) (ℓ : LLBC.Loan) (σ : SymId) (ty : SymTy) :
    ∀ k₀, (∀ r', k₀ ≠ BackSlotKey.proj σ r') →
      (if ty.hasBorrows then
        (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc r =>
          match ty.giveBackSlotTy? [r] with
          | some ty_r =>
            match m.getTyped? (.loanInner ℓ r) ty_r with
            | some a_r => acc.insert (.proj σ r) ty_r a_r
            | none => acc
          | none => acc) m
       else m) k₀ = m k₀ := by
  intro k₀ hne
  by_cases hbor : ty.hasBorrows = true
  · simp only [hbor, ↓reduceIte]
    suffices hfold : ∀ (rs : List RegionVar) (acc : SlotValMap ctx),
        acc k₀ = m k₀ →
        (rs.foldl (fun acc r =>
          match ty.giveBackSlotTy? [r] with
          | some ty_r =>
            match m.getTyped? (.loanInner ℓ r) ty_r with
            | some a_r => acc.insert (.proj σ r) ty_r a_r
            | none => acc
          | none => acc) acc) k₀ = m k₀ from hfold _ m rfl
    intro rs; induction rs with
    | nil => intro acc h; exact h
    | cons r rs ihr =>
      intro acc h; simp only [List.foldl_cons]; refine ihr _ ?_
      cases ty.giveBackSlotTy? [r] with
      | none => exact h
      | some ty_r =>
        dsimp only
        cases m.getTyped? (.loanInner ℓ r) ty_r with
        | none => exact h
        | some a_r =>
          dsimp only
          have hne_sr : k₀ ≠ BackSlotKey.proj σ r := hne r
          simp only [SlotValMap.insert, beq_false_of_ne hne_sr, Bool.false_eq_true, ↓reduceIte, h]
  · simp [hbor]

private theorem bindReleasedMutSyms?_preserves_loan {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (m m' : SlotValMap ctx) (Γ Γ' : SymValEnv ctx),
      bindReleasedMutSyms? ctx m Γ outSyms = some (m', Γ') →
      (∀ ℓ', m' (.loan ℓ') = m (.loan ℓ')) ∧
      (∀ ℓ' r', m' (.loanInner ℓ' r') = m (.loanInner ℓ' r')) ∧
      (∀ aid tag idx, m' (.callWire aid tag idx) = m (.callWire aid tag idx)) ∧
      (∀ σ' r', (∀ p ∈ outSyms, p.2.1 ≠ σ') → m' (.proj σ' r') = m (.proj σ' r'))
  | [], m, m', Γ, Γ', hb => by
    simp only [bindReleasedMutSyms?, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | (ℓ, σ, ty) :: rest, m, m', Γ, Γ', hb => by
    simp only [bindReleasedMutSyms?] at hb
    cases hg : m.getTyped? (.loan ℓ) ty with
    | none => rw [hg] at hb; cases hb
    | some a =>
      rw [hg] at hb; dsimp only at hb
      have ih := bindReleasedMutSyms?_preserves_loan ctx rest _ m' (Γ.insert σ ty a) Γ' hb
      have hstep := bindReleasedMutSyms?_step_preserves ctx m ℓ σ ty
      refine ⟨fun ℓ' => (ih.1 ℓ').trans (hstep (.loan ℓ') (fun _ h => by cases h)),
        fun ℓ' r' => (ih.2.1 ℓ' r').trans (hstep (.loanInner ℓ' r') (fun _ h => by cases h)),
        fun aid tag idx => (ih.2.2.1 aid tag idx).trans (hstep (.callWire aid tag idx) (fun _ h => by cases h)),
        fun σ' r' hne => ?_⟩
      have hne_hd : σ ≠ σ' := hne (ℓ, σ, ty) (.head _)
      refine (ih.2.2.2 σ' r' fun q hq => hne q (.tail _ hq)).trans ?_
      exact hstep (.proj σ' r') (fun _ hc => by cases hc; exact hne_hd rfl)

private theorem bindReleasedMutSyms?_congr_loans {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (m₁ m₂ m₂' : SlotValMap ctx)
      (Γ Γ' : SymValEnv ctx),
      (∀ ℓ', m₁ (.loan ℓ') = m₂ (.loan ℓ')) →
      (∀ ℓ' r', m₁ (.loanInner ℓ' r') = m₂ (.loanInner ℓ' r')) →
      bindReleasedMutSyms? ctx m₂ Γ outSyms = some (m₂', Γ') →
      ∃ m₁' : SlotValMap ctx,
        bindReleasedMutSyms? ctx m₁ Γ outSyms = some (m₁', Γ') ∧
        (∀ ℓ', m₁' (.loan ℓ') = m₂' (.loan ℓ')) ∧
        (∀ ℓ' r', m₁' (.loanInner ℓ' r') = m₂' (.loanInner ℓ' r')) ∧
        (∀ aid tag idx, m₁' (.callWire aid tag idx) = m₁ (.callWire aid tag idx)) ∧
        (∀ σ' r', (∀ p ∈ outSyms, p.2.1 ≠ σ') → m₁' (.proj σ' r') = m₁ (.proj σ' r'))
  | [], m₁, _, _, Γ, _, hloan, hinner, hb => by
    simp only [bindReleasedMutSyms?, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact ⟨m₁, rfl, hloan, hinner, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | (ℓ, σ, ty) :: rest, m₁, m₂, m₂', Γ, Γ', hloan, hinner, hb => by
    simp only [bindReleasedMutSyms?] at hb ⊢
    have hgt : m₁.getTyped? (.loan ℓ) ty = m₂.getTyped? (.loan ℓ) ty := by
      unfold SlotValMap.getTyped?; rw [hloan ℓ]
    rw [hgt]
    cases hg : m₂.getTyped? (.loan ℓ) ty with
    | none => rw [hg] at hb; cases hb
    | some a =>
      rw [hg] at hb; dsimp only at hb ⊢
      have hstep1 := bindReleasedMutSyms?_step_preserves ctx m₁ ℓ σ ty
      have hstep2 := bindReleasedMutSyms?_step_preserves ctx m₂ ℓ σ ty
      have hloan' : ∀ ℓ', _ = _ := fun ℓ' =>
        (hstep1 (.loan ℓ') (fun _ h => by cases h)).trans
          ((hloan ℓ').trans (hstep2 (.loan ℓ') (fun _ h => by cases h)).symm)
      have hinner' : ∀ ℓ' r', _ = _ := fun ℓ' r' =>
        (hstep1 (.loanInner ℓ' r') (fun _ h => by cases h)).trans
          ((hinner ℓ' r').trans (hstep2 (.loanInner ℓ' r') (fun _ h => by cases h)).symm)
      obtain ⟨m₁', hb₁', hl₁', hi₁', hw₁', hp₁'⟩ :=
        bindReleasedMutSyms?_congr_loans ctx rest _ _ m₂' (Γ.insert σ ty a) Γ' hloan' hinner' hb
      refine ⟨m₁', hb₁', hl₁', hi₁',
        (fun aid tag idx => (hw₁' aid tag idx).trans (hstep1 (.callWire aid tag idx) (fun _ h => by cases h))),
        fun σ' r' hne => ?_⟩
      have hne_hd : σ ≠ σ' := hne (ℓ, σ, ty) (.head _)
      refine (hp₁' σ' r' fun q hq => hne q (.tail _ hq)).trans ?_
      exact hstep1 (.proj σ' r') (fun _ hc => by cases hc; exact hne_hd rfl)

/-- `bindReleasedMutSyms?` succeeds whenever `outSymsSlotBag` holds on `m`, returning updated `Γ'`
    plus linear `LoanMutSlotPayload` (`hiLoanMutTok` / `slotRes`) for every released `(ℓ, σ, ty) ∈ outSyms`! -/
theorem bindReleasedMutSyms?_some_of_outSymsSlotBag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {m : SlotValMap ctx} :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (Γ : SymValEnv ctx),
      (outSyms.map (fun p => p.2.1)).Nodup →
      outSymsSlotBag env ctx bridge L γt slotRes m outSyms ⊢@{IProp GF}
        ∃ (m' : SlotValMap ctx) (Γ' : SymValEnv ctx),
          ⌜bindReleasedMutSyms? ctx m Γ outSyms = some (m', Γ') ∧
            (∀ ℓ', m' (.loan ℓ') = m (.loan ℓ')) ∧
            (∀ ℓ' r', m' (.loanInner ℓ' r') = m (.loanInner ℓ' r')) ∧
            (∀ aid tag idx, m' (.callWire aid tag idx) = m (.callWire aid tag idx)) ∧
            (∀ σ' r', (∀ p ∈ outSyms, p.2.1 ≠ σ') → m' (.proj σ' r') = m (.proj σ' r')) ∧
            (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ σ τ)⌝ ∗
          ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
            ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
            LoanMutSlotPayload env ctx bridge L γt slotRes (.loan p.1) p.2.2 a_l1)
  | [], Γ, _ => by
    iintro _; iexists m, Γ
    isplitr
    · ipureintro; exact ⟨rfl, (fun _ => rfl), (fun _ _ => rfl), (fun _ _ _ => rfl),
        (fun _ _ _ => rfl), (fun _ _ _ => rfl)⟩
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, Γ, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hcons : outSymsSlotBag env ctx bridge L γt slotRes m ((ℓ, σ, ty) :: rest) ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes (.loan ℓ) ty m ∗
          outSymsSlotBag env ctx bridge L γt slotRes m rest :=
      (BigSepL.bigSepL_cons (PROP := IProp GF)
        (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
          SlotResEntry env ctx bridge L γt slotRes (.loan p.1) p.2.2 m)).1
    refine hcons.trans ?_
    iintro ⟨Hhd, Htl⟩
    irevert Hhd; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
    have htl_entails := bindReleasedMutSyms?_some_of_outSymsSlotBag
      (env := env) (ctx := ctx) (bridge := bridge) (L := L) (γt := γt)
      (slotRes := slotRes) (m := m) rest (Γ.insert σ ty a) hnd.2
    icases htl_entails $$ Htl with
      ⟨%m_tl, %Γ', %⟨hb_tl, hl_tl, hi_tl, hw_tl, hp_tl, hpres_tl⟩, Hlist_tl⟩
    let m₁ := if ty.hasBorrows then
      (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc r =>
        match ty.giveBackSlotTy? [r] with
        | some ty_r =>
          match m.getTyped? (.loanInner ℓ r) ty_r with
          | some a_r => acc.insert (.proj σ r) ty_r a_r
          | none => acc
        | none => acc) m
      else m
    have hstep := bindReleasedMutSyms?_step_preserves ctx m ℓ σ ty
    obtain ⟨m', hb', hl', hi', hw', hp'⟩ := bindReleasedMutSyms?_congr_loans ctx rest m₁ m m_tl
      (Γ.insert σ ty a) Γ'
      (fun ℓ' => hstep (.loan ℓ') (fun _ h => by cases h))
      (fun ℓ' r' => hstep (.loanInner ℓ' r') (fun _ h => by cases h)) hb_tl
    iexists m', Γ'
    isplitr
    · ipureintro
      refine ⟨?_, (fun ℓ' => (hl' ℓ').trans (hl_tl ℓ')),
        (fun ℓ' r' => (hi' ℓ' r').trans (hi_tl ℓ' r')),
        (fun aid tag idx => (hw' aid tag idx).trans (hstep (.callWire aid tag idx) (fun _ h => by cases h))),
        (fun σ' r' hne => ?_),
        ?_⟩
      · simp only [bindReleasedMutSyms?, hg]; exact hb'
      · have hne_hd : σ ≠ σ' := hne (ℓ, σ, ty) (.head _)
        refine (hp' σ' r' fun q hq => hne q (.tail _ hq)).trans ?_
        exact hstep (.proj σ' r') (fun _ hc => by cases hc; exact hne_hd rfl)
      · intro σ₀ τ hne
        have hne_hd : σ₀ ≠ σ := fun heq => hne (ℓ, σ, ty) (.head _) heq.symm
        rw [hpres_tl σ₀ τ (fun q hq => hne q (.tail _ hq))]
        simp only [SymValEnv.insert]
        split
        · rename_i hc; exact absurd hc.1 hne_hd
        · rfl
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)
        (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
          iprop(∃ a_l1 : ctx.carrier p.2.2,
            ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
            LoanMutSlotPayload env ctx bridge L γt slotRes (.loan p.1) p.2.2 a_l1))).mpr
      isplitl [Hpay]
      · iexists a
        isplitr
        · ipureintro
          refine ⟨?_, hrel⟩
          rw [hpres_tl σ ty (fun q hq heq => hnd.1 (by simp only [List.mem_map]; exact ⟨q, hq, heq⟩))]
          simp [SymValEnv.insert]
        · iexact Hpay
      · iexact Hlist_tl

/-- Combined corollary: `InterpAbsOutEntries` along `ReleaseAbsEntriesSyms` directly justifies
    `bindReleasedMutSyms?` (`some (m', Γ')`) while preserving all linear `LoanMutSlotPayload`s and
    remaining parent `.projBorrows` `WireSlotBag` tokens. -/
theorem InterpAbsOutEntries_to_bindReleasedMutSyms? {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ_t : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {m : SlotValMap ctx} (Γ : SymValEnv ctx) {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω es outSyms Ω')
    (hnd : (outSyms.map (fun p => p.2.1)).Nodup) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ_t Γ_symB S γt slotRes m es fs ⊢@{IProp GF}
      ∃ (m' : SlotValMap ctx) (Γ' : SymValEnv ctx),
        ⌜bindReleasedMutSyms? ctx m Γ outSyms = some (m', Γ') ∧
          (∀ ℓ', m' (.loan ℓ') = m (.loan ℓ')) ∧
          (∀ ℓ' r', m' (.loanInner ℓ' r') = m (.loanInner ℓ' r')) ∧
          (∀ aid tag idx, m' (.callWire aid tag idx) = m (.callWire aid tag idx)) ∧
          (∀ σ' r', (∀ p ∈ outSyms, p.2.1 ≠ σ') → m' (.proj σ' r') = m (.proj σ' r')) ∧
          (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ σ τ)⌝ ∗
        ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
          ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
          LoanMutSlotPayload env ctx bridge L γt slotRes (.loan p.1) p.2.2 a_l1) ∗
        WireSlotBag env ctx bridge L γt slotRes (es.flatMap absProjOutKeysOfEntry) m := by
  refine (InterpAbsOutEntries_to_outSymsSlotBag hrel fs).trans ?_
  iintro ⟨Hout, Hproj⟩
  icases (bindReleasedMutSyms?_some_of_outSymsSlotBag outSyms Γ hnd) $$ Hout with
    ⟨%m', %Γ', %hp, Hlist⟩
  iexists m', Γ'; isplitr; · ipureintro; exact hp
  iframe Hlist Hproj

/-- Paired `WireSlotBag` resource packaging ordered `(keys, slots)` tuples ready for
    `readSlotKeysRightProd?`. -/
noncomputable def TypedOutTupleRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (keys : List BackSlotKey) (slots : List SymTy) (m : SlotValMap ctx) : IProp GF :=
  iprop(⌜keys.length = slots.length⌝ ∗ WireSlotBag env ctx bridge L γt slotRes (keys.zip slots) m)

theorem TypedOutTupleRes_to_readSlotKeysRightProd? {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {keys : List BackSlotKey} {slots : List SymTy} {m : SlotValMap ctx} :
    TypedOutTupleRes env ctx bridge L γt slotRes keys slots m ⊢@{IProp GF}
      ⌜∃ a_out : rightProdType (slots.map ctx.carrier),
        readSlotKeysRightProd? ctx m keys slots = some a_out⌝ ∗
      WireSlotBag env ctx bridge L γt slotRes (keys.zip slots) m := by
  unfold TypedOutTupleRes
  iintro ⟨%hlen, Hbag⟩
  ihave %hkeys := WireSlotBag_to_hasKeys $$ Hbag
  isplitr
  · ipureintro; exact readSlotKeysRightProd?_of_hasKeys m keys slots hlen hkeys
  · iexact Hbag

end AbsSlotResources


end Aeneas.IrisWP
