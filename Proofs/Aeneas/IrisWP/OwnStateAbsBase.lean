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

namespace Aeneas.Sym

open _root_.MiniRust.LLBC.Reg (Crate FunDecl)

/-- Swap `ℓ₁ ↔ ℓ₂` on a single `BackSlotKey` (`.loan`, `.loanInner`, `.outerToPipe`). -/
def BackSlotKey.swapLoan (ℓ₁ ℓ₂ : LLBC.Loan) : BackSlotKey → BackSlotKey
  | .loan ℓ => .loan (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ)
  | .loanInner ℓ ρ => .loanInner (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ) ρ
  | .outerToPipe ℓ ρ => .outerToPipe (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ) ρ
  | k => k

/-- Swap `ℓ₁ ↔ ℓ₂` on `.loan` ONLY (preserving `.loanInner` and `.outerToPipe`). -/
def BackSlotKey.swapLoanKeepInner (ℓ₁ ℓ₂ : LLBC.Loan) : BackSlotKey → BackSlotKey
  | .loan ℓ => .loan (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ)
  | k => k

/-- Swap `ℓ₁ ↔ ℓ₂` ONLY on `.loanInner` and `.outerToPipe` (leaving `.loan`, `.proj`, `.edge` untouched). -/
def BackSlotKey.swapLoanInnerAndOuterPipeOnly (ℓ₁ ℓ₂ : LLBC.Loan) : BackSlotKey → BackSlotKey
  | .loanInner ℓ ρ => .loanInner (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ) ρ
  | .outerToPipe ℓ ρ => .outerToPipe (if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ) ρ
  | k => k

/-- Swap `σ₁ ↔ σ₂` on `.proj`. -/
def BackSlotKey.swapSym (σ₁ σ₂ : SymId) : BackSlotKey → BackSlotKey
  | .proj σ ρ => .proj (if σ == σ₁ then σ₂ else if σ == σ₂ then σ₁ else σ) ρ
  | k => k

private theorem swapId_invol {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b x : α) :
    (if (if x == a then b else if x == b then a else x) == a then b
     else if (if x == a then b else if x == b then a else x) == b then a
     else (if x == a then b else if x == b then a else x)) = x := by
  by_cases h1 : x == a
  · have ha : x = a := beq_iff_eq.mp h1; subst ha
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hba : b == x
    · simp only [hba, ↓reduceIte]; exact beq_iff_eq.mp hba
    · simp [hba]
  · by_cases h2 : x == b
    · have hb : x = b := beq_iff_eq.mp h2; subst hb
      have hne : (x == a) = false := Bool.eq_false_iff.mpr fun h => h1 h
      simp [hne]
    · simp [h1, h2]

@[simp] theorem BackSlotKey.swapLoan_invol (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackSlotKey) :
    (k.swapLoan ℓ₁ ℓ₂).swapLoan ℓ₁ ℓ₂ = k := by
  cases k with
  | loan ℓ | loanInner ℓ _ | outerToPipe ℓ _ =>
    simp only [BackSlotKey.swapLoan]; congr 1; exact swapId_invol ℓ₁ ℓ₂ ℓ
  | proj _ _ | edge _ _ _ => rfl

@[simp] theorem BackSlotKey.swapLoanKeepInner_invol (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackSlotKey) :
    (k.swapLoanKeepInner ℓ₁ ℓ₂).swapLoanKeepInner ℓ₁ ℓ₂ = k := by
  cases k with
  | loan ℓ =>
    simp only [BackSlotKey.swapLoanKeepInner]; congr 1; exact swapId_invol ℓ₁ ℓ₂ ℓ
  | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl

@[simp] theorem BackSlotKey.swapLoanInnerAndOuterPipeOnly_invol (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackSlotKey) :
    (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂).swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂ = k := by
  cases k with
  | loanInner ℓ _ | outerToPipe ℓ _ =>
    simp only [BackSlotKey.swapLoanInnerAndOuterPipeOnly]; congr 1; exact swapId_invol ℓ₁ ℓ₂ ℓ
  | loan _ | proj _ _ | edge _ _ _ => rfl

@[simp] theorem BackSlotKey.swapSym_invol (σ₁ σ₂ : SymId) (k : BackSlotKey) :
    (k.swapSym σ₁ σ₂).swapSym σ₁ σ₂ = k := by
  cases k with
  | proj σ _ =>
    simp only [BackSlotKey.swapSym]; congr 1; exact swapId_invol σ₁ σ₂ σ
  | loan _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl

section SlotValMapTransport

variable {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
  {ctx : PolyTyCtx Eff krate fd}

theorem SlotValMap.swapLoan_apply (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (k : BackSlotKey) :
    m.swapLoan ℓ₁ ℓ₂ k = m (k.swapLoan ℓ₁ ℓ₂) := by
  cases k <;> rfl

theorem SlotValMap.swapLoanKeepInner_apply (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (k : BackSlotKey) :
    m.swapLoanKeepInner ℓ₁ ℓ₂ k = m (k.swapLoanKeepInner ℓ₁ ℓ₂) := by
  cases k <;> rfl

theorem SlotValMap.swapLoanInnerAndOuterPipeOnly_apply (ℓ₁ ℓ₂ : LLBC.Loan)
    (m : SlotValMap ctx) (k : BackSlotKey) :
    m.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂ k = m (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) := by
  cases k <;> rfl

theorem SlotValMap.swapSym_apply (σ₁ σ₂ : SymId) (m : SlotValMap ctx) (k : BackSlotKey) :
    m.swapSym σ₁ σ₂ k = m (k.swapSym σ₁ σ₂) := by
  cases k with
  | proj σ ρ =>
    simp only [SlotValMap.swapSym, BackSlotKey.swapSym]
    split <;> first | rfl | (split <;> rfl)
  | loan _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl

@[simp] theorem SlotValMap.swapSym_involutive (σ₁ σ₂ : SymId) (m : SlotValMap ctx) :
    (m.swapSym σ₁ σ₂).swapSym σ₁ σ₂ = m := by
  funext k; rw [SlotValMap.swapSym_apply, SlotValMap.swapSym_apply, BackSlotKey.swapSym_invol]

theorem SlotValMap.getTyped?_congr {m₁ m₂ : SlotValMap ctx} {k : BackSlotKey} {τ : SymTy}
    (h : m₁ k = m₂ k) : m₁.getTyped? k τ = m₂.getTyped? k τ := by
  unfold SlotValMap.getTyped?; rw [h]

theorem SlotValMap.union_eq_left {m₁ m₂ : SlotValMap ctx} {k : BackSlotKey}
    (h : (m₁ k).isSome = true) : (m₁.union m₂) k = m₁ k := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp [SlotValMap.union, hv]

theorem SlotValMap.union_eq_right {m₁ m₂ : SlotValMap ctx} {k : BackSlotKey}
    (h : m₁ k = none) : (m₁.union m₂) k = m₂ k := by
  simp [SlotValMap.union, h]

theorem SlotValMap.mergeEdgeOut_nonEdge (id₁ id₂ newId : AbsId)
    (m₁ m₂ : SlotValMap ctx) (k : BackSlotKey) (hne : ∀ p c i, k ≠ .edge p c i)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true) :
    (SlotValMap.mergeEdgeOut id₁ id₂ newId m₁ m₂ keepNonEdge) k =
      if keepNonEdge k then (m₁.union m₂) k else none := by
  cases k with
  | edge p c i => exact absurd rfl (hne p c i)
  | _ => rfl

theorem SlotValMap.mergeEdgeOut_edge_ne (id₁ id₂ newId p c : AbsId) (idx : Nat)
    (m₁ m₂ : SlotValMap ctx) (hne : p ≠ newId ∨ c = id₁ ∨ c = id₂ ∨ c = newId)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true) :
    (SlotValMap.mergeEdgeOut id₁ id₂ newId m₁ m₂ keepNonEdge) (.edge p c idx) = none := by
  dsimp only [SlotValMap.mergeEdgeOut]
  rcases hne with h | rfl | rfl | rfl
  · simp [h]
  all_goals simp

theorem SlotValMap.remapChildEdgeIn_other (id₁ id₂ newId consId : AbsId)
    (m : SlotValMap ctx) (k : BackSlotKey)
    (h : ∀ idx, k ≠ .edge id₁ consId idx ∧ k ≠ .edge id₂ consId idx) :
    m.remapChildEdgeIn id₁ id₂ newId consId k = m k := by
  cases k with
  | edge p c idx =>
    dsimp only [SlotValMap.remapChildEdgeIn]
    by_cases hc : c = consId
    · subst hc
      have h1 : p ≠ id₁ := fun heq => (h idx).1 (heq ▸ rfl)
      have h2 : p ≠ id₂ := fun heq => (h idx).2 (heq ▸ rfl)
      simp [h1, h2]
    · simp [hc]
  | _ => rfl

theorem SlotValMap.remapMergedIn_true_other (id₁ id₂ newId : AbsId)
    (m : SlotValMap ctx) (k : BackSlotKey)
    (h : ∀ p idx, p ≠ id₂ → k ≠ .edge p id₁ idx) :
    m.remapMergedIn id₁ id₂ newId true k = m k := by
  cases k with
  | edge p c idx =>
    dsimp only [SlotValMap.remapMergedIn]
    by_cases hc : c = id₁
    · subst hc
      by_cases hp : p = id₂
      · simp [hp]
      · exact absurd rfl (h p idx hp)
    · simp [hc]
  | _ => rfl

theorem SlotValMap.remapMergedIn_false_other (id₁ id₂ newId : AbsId)
    (m : SlotValMap ctx) (k : BackSlotKey)
    (h : ∀ p idx, p ≠ id₁ → k ≠ .edge p id₂ idx) :
    m.remapMergedIn id₁ id₂ newId false k = m k := by
  cases k with
  | edge p c idx =>
    dsimp only [SlotValMap.remapMergedIn]
    by_cases hc : c = id₂
    · subst hc
      by_cases hp : p = id₁
      · simp [hp]
      · exact absurd rfl (h p idx hp)
    · simp [hc]
  | _ => rfl

theorem SlotValMap.remapParentEdgeOut_old (prodId id₁ id₂ newId c : AbsId) (idx : Nat)
    (m : SlotValMap ctx) (hcn : c ≠ newId) (hc : c = id₁ ∨ c = id₂) :
    (m.remapParentEdgeOut prodId id₁ id₂ newId) (.edge prodId c idx) = none := by
  dsimp only [SlotValMap.remapParentEdgeOut]
  rcases hc with rfl | rfl <;> simp [hcn]

theorem SlotValMap.remapParentEdgeOut_other (prodId id₁ id₂ newId : AbsId)
    (m : SlotValMap ctx) (k : BackSlotKey)
    (h : ∀ c idx, (c = newId ∨ c = id₁ ∨ c = id₂) → k ≠ .edge prodId c idx) :
    m.remapParentEdgeOut prodId id₁ id₂ newId k = m k := by
  cases k with
  | edge p c idx =>
    dsimp only [SlotValMap.remapParentEdgeOut]
    by_cases hp : p = prodId
    · subst hp
      have hne : c ≠ newId ∧ c ≠ id₁ ∧ c ≠ id₂ :=
        ⟨fun heq => h c idx (Or.inl heq) rfl,
         fun heq => h c idx (Or.inr (Or.inl heq)) rfl,
         fun heq => h c idx (Or.inr (Or.inr heq)) rfl⟩
      simp [hne.1, hne.2.1, hne.2.2]
    · simp [hp]
  | _ => rfl

end SlotValMapTransport

end Aeneas.Sym

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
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

private theorem ovs_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih

private theorem ovs_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg ((p.1, f p.2) :: ·) ih

mutual
  private theorem ovs_eraseSlotRegions_idem (tr : SymTraitRef) :
      tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, ovs_eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, ovs_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; ovs_eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; ovs_eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, ovs_map_attach_snd_eq, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (ovs_eraseSlotTy_idem t)
  termination_by sizeOf tr

  private theorem ovs_eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.eraseSlotTy, ovs_map_attach_eq, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; ovs_eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp [SymTy.eraseSlotTy, ovs_eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, ovs_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; ovs_eraseSlotTy_idem e)) (ovs_eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, ovs_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; ovs_eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; ovs_eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, ovs_eraseSlotRegions_idem tr]
  termination_by sizeOf t
end

private theorem getTyped?_match1_not_arr {τ' : SymTy}
    {motive : SymTy → (τ : SymTy) → ¬τ' = τ → ¬τ'.eraseSlotTy = τ.eraseSlotTy → Sort _}
    (x τ : SymTy) (h : ¬τ' = τ) (he : ¬τ'.eraseSlotTy = τ.eraseSlotTy)
    (hnotArr : ∀ e₂ len, τ ≠ .array e₂ len)
    (arm1 : ∀ (e₁' e₂ : SymTy) (len : Nat) (h : ¬τ' = .array e₂ len)
      (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy),
      x = .slice e₁' → motive (.slice e₁') (.array e₂ len) h he)
    (arm2 : ∀ (x₁ x₂ : SymTy) (h : ¬τ' = x₂) (he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → motive x₁ x₂ h he) :
    SlotValMap.getTyped?.match_1 τ' motive x τ h he arm1 arm2 = arm2 x τ h he rfl := by
  cases x <;> cases τ <;> try rfl
  exact absurd rfl (hnotArr _ _)

private theorem getTyped?_match1_not_slice {τ' : SymTy}
    {motive : SymTy → (τ : SymTy) → ¬τ' = τ → ¬τ'.eraseSlotTy = τ.eraseSlotTy → Sort _}
    (x τ : SymTy) (h : ¬τ' = τ) (he : ¬τ'.eraseSlotTy = τ.eraseSlotTy)
    (hnotSlice : ∀ e₁', x ≠ .slice e₁')
    (arm1 : ∀ (e₁' e₂ : SymTy) (len : Nat) (h : ¬τ' = .array e₂ len)
      (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy),
      x = .slice e₁' → motive (.slice e₁') (.array e₂ len) h he)
    (arm2 : ∀ (x₁ x₂ : SymTy) (h : ¬τ' = x₂) (he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → motive x₁ x₂ h he) :
    SlotValMap.getTyped?.match_1 τ' motive x τ h he arm1 arm2 = arm2 x τ h he rfl := by
  cases x <;> cases τ <;> try rfl
  exact absurd rfl (hnotSlice _)

private theorem getTyped?_match1_of_eq_slice_const {τ' : SymTy} {α : SymTy → Type _}
    {x e₁' e₂ : SymTy} {len : Nat}
    (h : ¬τ' = .array e₂ len) (he : ¬τ'.eraseSlotTy = (SymTy.array e₂ len).eraseSlotTy)
    (hx : x = .slice e₁')
    (arm1 : ∀ (e₁'' e₂' : SymTy) (len' : Nat) (_h : ¬τ' = .array e₂' len')
      (_he : ¬τ'.eraseSlotTy = (SymTy.array e₂' len').eraseSlotTy),
      x = .slice e₁'' → α (.array e₂' len'))
    (arm2 : ∀ (x₁ x₂ : SymTy) (_h : ¬τ' = x₂) (_he : ¬τ'.eraseSlotTy = x₂.eraseSlotTy),
      x = x₁ → α x₂) :
    SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => α x₂) x (.array e₂ len) h he arm1 arm2 =
      arm1 e₁' e₂ len h he hx := by
  subst hx; rfl

private theorem getTyped?_ne_erase_contra {m : SlotValMap ctx} {k : BackSlotKey}
    {τ' : SymTy} {a' : ctx.carrier τ'} (hm : m k = some ⟨τ', a'⟩)
    {τ : SymTy} (h1 : τ' ≠ τ) (he1 : τ'.eraseSlotTy ≠ τ.eraseSlotTy)
    (hnotArr : ∀ e₂ len, τ ≠ .array e₂ len)
    {a_res : ctx.carrier τ} (hg : m.getTyped? k τ = some a_res) : False := by
  unfold SlotValMap.getTyped? at hg
  rw [hm] at hg
  simp only [h1, ↓reduceDIte, he1] at hg
  change SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
    τ'.eraseSlotTy τ h1 he1 _ _ = some a_res at hg
  rw [getTyped?_match1_not_arr τ'.eraseSlotTy τ h1 he1 hnotArr] at hg
  cases hg

private theorem getTyped?_ne_erase_cases {m : SlotValMap ctx} {k : BackSlotKey}
    {τ' : SymTy} {a' : ctx.carrier τ'} (hm : m k = some ⟨τ', a'⟩)
    {τ : SymTy} (h1 : τ' ≠ τ) (he1 : τ'.eraseSlotTy ≠ τ.eraseSlotTy)
    {a_res : ctx.carrier τ} (hg : m.getTyped? k τ = some a_res) :
    ∃ e₁' e₂ len, τ'.eraseSlotTy = .slice e₁' ∧ τ = .array e₂ len ∧
      e₁' = e₂.eraseSlotTy ∧
      ∃ xs : List (ctx.carrier e₁'), HEq xs a' ∧ xs.length = len ∧ HEq a_res xs := by
  cases τ with
  | array e₂ len =>
    unfold SlotValMap.getTyped? at hg
    rw [hm] at hg
    simp only [h1, ↓reduceDIte, he1] at hg
    change SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
      τ'.eraseSlotTy (.array e₂ len) h1 he1 _ _ = some a_res at hg
    cases h_er : τ'.eraseSlotTy with
    | slice e₁' =>
      rw [getTyped?_match1_of_eq_slice_const h1 he1 h_er] at hg
      split at hg
      · rename_i he₂
        split at hg
        · rename_i hlen
          simp only [Option.some.injEq] at hg
          subst hg
          exact ⟨e₁', e₂, len, rfl, rfl, he₂, _, cast_heq _ _, beq_iff_eq.mp hlen,
            (cast_heq _ _).trans (cast_heq _ _)⟩
        · cases hg
      · cases hg
    | _ =>
      have hnotSlice : ∀ e₁', τ'.eraseSlotTy ≠ .slice e₁' := fun _ h => by rw [h_er] at h; cases h
      rw [getTyped?_match1_not_slice τ'.eraseSlotTy (.array e₂ len) h1 he1 hnotSlice] at hg
      cases hg
  | _ =>
    exact absurd (getTyped?_ne_erase_contra hm h1 he1 (fun _ _ hc => by cases hc) hg) False.elim

private theorem getTyped?_of_slice_erased_to_array {m : SlotValMap ctx} {k : BackSlotKey}
    {τ' : SymTy} {a' : ctx.carrier τ'} (hm : m k = some ⟨τ', a'⟩)
    {e₁' e₂ : SymTy} {len : Nat}
    (h_er : τ'.eraseSlotTy = .slice e₁') (he₂ : e₁' = e₂.eraseSlotTy)
    (hlen : (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
        rw [h_er, SymTy.eraseSlotTy, he₂, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a').length = len) :
    ∃ a₂ : ctx.carrier (.array e₂ len),
      m.getTyped? k (.array e₂ len) = some a₂ ∧ HEq a₂ a' := by
  have hne_s : τ' ≠ SymTy.array e₂ len := by
    intro hc; subst hc; simp [SymTy.eraseSlotTy] at h_er
  have hne_er : τ'.eraseSlotTy ≠ (SymTy.array e₂ len).eraseSlotTy := by
    rw [h_er]; intro hc; simp [SymTy.eraseSlotTy] at hc
  unfold SlotValMap.getTyped?
  rw [hm]
  simp only [hne_s, ↓reduceDIte, hne_er]
  change ∃ a₂ : ctx.carrier (.array e₂ len),
    SlotValMap.getTyped?.match_1 τ' (fun _ x₂ _ _ => Option (ctx.carrier x₂))
      τ'.eraseSlotTy (.array e₂ len) hne_s hne_er _ _ = some a₂ ∧ HEq a₂ a'
  rw [getTyped?_match1_of_eq_slice_const hne_s hne_er h_er]
  simp only [he₂, ↓reduceDIte]
  have hb : ((cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
      rw [h_er, SymTy.eraseSlotTy, he₂, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a').length == len) = true :=
    beq_iff_eq.mpr hlen
  simp only [hb, ↓reduceIte]
  exact ⟨_, rfl, (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))⟩

/-- `SlotValMap.getTyped?` transport along `τ₁.eraseSlotTy = τ₂.eraseSlotTy`, provided `τ₂` is
    not a `.ref` wrapping an `.array` when `m k` stores a `.slice` (since `.ref` strips to
    `.array` under `eraseSlotTy`). -/
theorem SlotValMap.getTyped?_of_eraseSlotTy_eq (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (hnoRef : ∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd) {a₁ : ctx.carrier τ₁}
    (hg : m.getTyped? k τ₁ = some a₁) :
    ∃ a₂ : ctx.carrier τ₂, m.getTyped? k τ₂ = some a₂ := by
  have hg_orig := hg
  unfold SlotValMap.getTyped? at hg
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg
    by_cases h1 : τ' = τ₁
    · subst h1
      unfold SlotValMap.getTyped?; rw [hm]; dsimp only
      by_cases h2 : τ' = τ₂
      · subst h2; exact ⟨a', by simp⟩
      · simp [h2, her]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := he1.trans her
        unfold SlotValMap.getTyped?; rw [hm]; dsimp only
        by_cases h2 : τ' = τ₂
        · subst h2; exact ⟨a', by simp⟩
        · simp [h2, he2]
      · obtain ⟨e₁', e_m, len, h_er1, rfl, he₂, xs, hxs_heq, hlen, _⟩ :=
          getTyped?_ne_erase_cases hm h1 he1 hg_orig
        cases τ₂ with
        | array e₂ len' =>
          simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at her
          obtain ⟨he_m2, rfl⟩ := her
          have hxs_eq : xs = cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
              rw [h_er1, SymTy.eraseSlotTy, he₂.trans he_m2, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a' := by
            apply eq_of_heq; exact hxs_heq.trans (cast_heq _ _).symm
          have hlen' : (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
              rw [h_er1, SymTy.eraseSlotTy, he₂.trans he_m2, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a').length = len := by
            rw [← hxs_eq]; exact hlen
          obtain ⟨a₂, hg2, _⟩ := getTyped?_of_slice_erased_to_array hm h_er1 (he₂.trans he_m2) hlen'
          exact ⟨a₂, hg2⟩
        | ref ρ inner kd => exact absurd rfl (hnoRef ρ inner kd)
        | _ => simp [SymTy.eraseSlotTy] at her

theorem SlotValMap.getTyped?_of_eqUpToErasedRegions (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (heq : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    {a₁ : ctx.carrier τ₁} (hg : m.getTyped? k τ₁ = some a₁) :
    ∃ a₂ : ctx.carrier τ₂, m.getTyped? k τ₂ = some a₂ := by
  have hg_orig := hg
  unfold SlotValMap.getTyped? at hg
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg
    by_cases h1 : τ' = τ₁
    · subst h1
      unfold SlotValMap.getTyped?; rw [hm]; dsimp only
      by_cases h2 : τ' = τ₂
      · subst h2; exact ⟨a', by simp⟩
      · simp [h2, heq]
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ₁.eraseSlotTy
      · have he2 : τ'.eraseSlotTy = τ₂.eraseSlotTy := he1.trans heq
        unfold SlotValMap.getTyped?; rw [hm]; dsimp only
        by_cases h2 : τ' = τ₂
        · subst h2; exact ⟨a', by simp⟩
        · simp [h2, he2]
      · obtain ⟨e₁', e_m, len, h_er1, rfl, he₂, xs, hxs_heq, hlen, _⟩ :=
          getTyped?_ne_erase_cases hm h1 he1 hg_orig
        rcases href with harr | href_no
        · exact absurd rfl (harr e_m len)
        · cases τ₂ with
          | array e₂ len' =>
            simp only [SymTy.eraseSlotTy, SymTy.array.injEq] at heq
            obtain ⟨he_m2, rfl⟩ := heq
            have hxs_eq : xs = cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
                rw [h_er1, SymTy.eraseSlotTy, he₂.trans he_m2, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a' := by
              apply eq_of_heq; exact hxs_heq.trans (cast_heq _ _).symm
            have hlen' : (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
                rw [h_er1, SymTy.eraseSlotTy, he₂.trans he_m2, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁')) a').length = len := by
              rw [← hxs_eq]; exact hlen
            obtain ⟨a₂, hg2, _⟩ := getTyped?_of_slice_erased_to_array hm h_er1 (he₂.trans he_m2) hlen'
            exact ⟨a₂, hg2⟩
          | ref ρ inner kd => exact absurd rfl (href_no ρ inner kd)
          | _ => simp [SymTy.eraseSlotTy] at heq

private theorem list_cast_eq_map_cast {α β : Type} (h : α = β) (xs : List α) :
    cast (congrArg List h) xs = xs.map (cast h) := by
  subst h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, cast_eq]
    exact congrArg (x :: ·) (by simpa [cast_eq] using ih)

theorem SlotValMap.getTyped?_cast_of_eraseSlotTy_eq (m : SlotValMap ctx) (k : BackSlotKey)
    {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (_href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd))
    {a₁ : ctx.carrier τ₁} {a₂ : ctx.carrier τ₂}
    (hg1 : m.getTyped? k τ₁ = some a₁) (hg2 : m.getTyped? k τ₂ = some a₂) :
    a₂ = cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁ := by
  have hget_heq : ∀ {τ : SymTy} {a : ctx.carrier τ} {τ' : SymTy} {a' : ctx.carrier τ'},
      m k = some ⟨τ', a'⟩ → m.getTyped? k τ = some a → HEq a a' := by
    intro τ a τ' a' hm hg
    have hg_orig := hg
    unfold SlotValMap.getTyped? at hg
    rw [hm] at hg; dsimp only at hg
    by_cases h1 : τ' = τ
    · subst h1; simp only [↓reduceDIte, cast_eq, Option.some.injEq] at hg; subst hg; exact HEq.rfl
    · simp only [h1, ↓reduceDIte] at hg
      by_cases he1 : τ'.eraseSlotTy = τ.eraseSlotTy
      · simp only [he1, ↓reduceDIte, Option.some.injEq] at hg; subst hg; exact cast_heq _ _
      · obtain ⟨_, _, _, _, _, _, xs, hxs_heq, _, ha_xs⟩ := getTyped?_ne_erase_cases hm h1 he1 hg_orig
        exact ha_xs.trans hxs_heq
  cases hm : m k with
  | none => unfold SlotValMap.getTyped? at hg1; rw [hm] at hg1; cases hg1
  | some p =>
    rcases p with ⟨τ', a'⟩
    have ha1 := hget_heq hm hg1
    have ha2 := hget_heq hm hg2
    apply eq_of_heq
    exact ha2.trans (ha1.symm.trans (cast_heq _ _).symm)

theorem SlotValMap.getTyped?_of_slice_to_array (m : SlotValMap ctx) (k : BackSlotKey)
    {e₁ e₂ : SymTy} (len : Nat) (her : e₁.eraseSlotTy = e₂.eraseSlotTy)
    {a₁ : ctx.carrier (.slice e₁)}
    (hlen : (cast (ctx.carrier_slice e₁) a₁).length = len)
    (hg : m.getTyped? k (.slice e₁) = some a₁) :
    ∃ a₂ : ctx.carrier (.array e₂ len),
      m.getTyped? k (.array e₂ len) = some a₂ ∧
      cast (ctx.carrier_array e₂ len) a₂ =
        (cast (ctx.carrier_slice e₁) a₁).map (cast (ctx.carrier_eq_of_eraseSlotTy_eq her)) := by
  have hg_orig := hg
  unfold SlotValMap.getTyped? at hg
  cases hm : m k with
  | none => rw [hm] at hg; cases hg
  | some p =>
    rcases p with ⟨τ', a'⟩
    rw [hm] at hg; dsimp only at hg
    have h_er_all : τ'.eraseSlotTy = .slice e₁.eraseSlotTy ∧ HEq a₁ a' := by
      by_cases h1 : τ' = .slice e₁
      · subst h1
        simp only [↓reduceDIte, cast_eq, Option.some.injEq] at hg
        subst hg; exact ⟨by simp [SymTy.eraseSlotTy], HEq.rfl⟩
      · simp only [h1, ↓reduceDIte] at hg
        by_cases he1 : τ'.eraseSlotTy = (SymTy.slice e₁).eraseSlotTy
        · simp only [he1, ↓reduceDIte, Option.some.injEq] at hg
          subst hg; exact ⟨by simpa [SymTy.eraseSlotTy] using he1, cast_heq _ _⟩
        · exact absurd (getTyped?_ne_erase_contra hm h1 he1 (fun _ _ hc => by cases hc) hg_orig) False.elim
    rcases h_er_all with ⟨h_er1, ha1_heq⟩
    have hxs_len : (cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
        rw [h_er1, SymTy.eraseSlotTy, her, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁.eraseSlotTy)) a').length = len := by
      have hxs_eq : cast ((ctx.carrier_eq_of_eraseSlotTy_eq (by
          rw [h_er1, SymTy.eraseSlotTy, her, ovs_eraseSlotTy_idem])).trans (ctx.carrier_slice e₁.eraseSlotTy)) a' =
          cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq (ovs_eraseSlotTy_idem e₁).symm))
            (cast (ctx.carrier_slice e₁) a₁) := by
        apply eq_of_heq
        exact (cast_heq _ _).trans (ha1_heq.symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      rw [hxs_eq, list_cast_eq_map_cast (ctx.carrier_eq_of_eraseSlotTy_eq (ovs_eraseSlotTy_idem e₁).symm) _,
          List.length_map]
      exact hlen
    obtain ⟨a₂, hg2, ha2_heq⟩ := getTyped?_of_slice_erased_to_array hm h_er1 her hxs_len
    refine ⟨a₂, hg2, ?_⟩
    have ha2_eq : cast (ctx.carrier_array e₂ len) a₂ =
        cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq her)) (cast (ctx.carrier_slice e₁) a₁) := by
      apply eq_of_heq
      exact (cast_heq _ _).trans (ha2_heq.trans (ha1_heq.symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    rw [ha2_eq, list_cast_eq_map_cast (ctx.carrier_eq_of_eraseSlotTy_eq her) _]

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

/-- Region-erasure coherence on `(env, ctx, bridge)`: resolving `τ` and evaluating `bridge.rel`
    respect `SymTy.eraseSlotTy` equality whenever `τ₁.eqUpToRegions τ₂ = true`. -/
def HiEnvEraseCoherent {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) : Prop :=
  ∀ {τ₁ τ₂ : SymTy} (_heq : τ₁.eqUpToRegions τ₂ = true) (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy),
    env.resolve? τ₁ = env.resolve? τ₂ ∧
    ∀ (H : HiTyRel T GF Eff pc) (h₁ : env.resolve? τ₁ = some H) (h₂ : env.resolve? τ₂ = some H)
      (a₁ : ctx.carrier τ₁) (b : H.HiTy),
      bridge.rel τ₁ H h₁ a₁ b ↔
        bridge.rel τ₂ H h₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) b

/-- Per-slot Iris resource table for `.proj`, `.loanInner`, `.outerToPipe`, `.edge`, and
    borrow-bearing `.loan` entries (lives in `Type 0` so `CharonStateInterp` / `InterpAbsDag`
    can quantify over it). -/
abbrev SlotResMap {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (GF : BundledGFunctors) : Type :=
  (k : BackSlotKey) → (τ : SymTy) → ctx.carrier τ → IProp GF

/-- Pointwise `slotRes` transport along key map `f`. -/
def SlotResMap.precomp {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {GF : BundledGFunctors}
    (slotRes : SlotResMap ctx GF) (f : BackSlotKey → BackSlotKey) : SlotResMap ctx GF :=
  fun k τ a => slotRes (f k) τ a

/-- `slotRes` transport across `τ₁.eraseSlotTy = τ₂.eraseSlotTy` plus `U`-guarded `.slice → .array`
    fallback for unresolved borrow-bearing element types (`[&mut T; len] → &mut [&mut T]`),
    scoped to `activeLoan : LLBC.Loan → Prop`. -/
def SlotResEraseCoherent {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (slotRes : SlotResMap ctx GF)
    (L : LLBC.Loan → LLBC.Loan := id)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (activeLoan : LLBC.Loan → Prop := fun _ => True) : Prop :=
  (∀ (k : BackSlotKey) (τ₁ τ₂ : SymTy)
    (_hact : ∀ ℓ, k = .loan ℓ → activeLoan ℓ)
    (_heq : ∀ ℓ, k = .loan ℓ → τ₁.eqUpToRegions τ₂ = true)
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : ctx.carrier τ₁),
    slotRes k τ₁ a₁ ⊢@{IProp GF}
      slotRes k τ₂ (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)) ∧
  (∀ (ℓ : LLBC.Loan) (e₁ e₂ : SymTy) (len : Nat),
    activeLoan ℓ →
    (_heq : e₁.eqUpToRegions e₂ = true) → (her : e₁.eraseSlotTy = e₂.eraseSlotTy) →
    (_hnb : e₂.hasBorrows = false) →
    ∀ (a₁ : ctx.carrier (.slice e₁)) (a₂ : ctx.carrier (.array e₂ len)),
      U (L ℓ) = some len →
      (cast (ctx.carrier_slice e₁) a₁).length = len →
      cast (ctx.carrier_array e₂ len) a₂ =
        (cast (ctx.carrier_slice e₁) a₁).map (cast (ctx.carrier_eq_of_eraseSlotTy_eq her)) →
      slotRes (.loan ℓ) (.slice e₁) a₁ ⊢@{IProp GF}
        slotRes (.loan ℓ) (.array e₂ len) a₂)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem SlotResEraseCoherent_emp {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (L : LLBC.Loan → LLBC.Loan) (U : LLBC.Loan → Option Nat)
    (activeLoan : LLBC.Loan → Prop := fun _ => True) :
    SlotResEraseCoherent (GF := GF) ctx (fun _ _ _ => iprop(emp)) L U activeLoan :=
  ⟨fun _ _ _ _ _ _ _ => .rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem SlotResEraseCoherent.mono_active {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {act₁ act₂ : LLBC.Loan → Prop}
    (hmono : ∀ ℓ, act₂ ℓ → act₁ ℓ)
    (h : SlotResEraseCoherent ctx slotRes L U act₁) :
    SlotResEraseCoherent ctx slotRes L U act₂ :=
  ⟨fun k τ₁ τ₂ hact heq her a₁ => h.1 k τ₁ τ₂ (fun ℓ hk => hmono ℓ (hact ℓ hk)) heq her a₁,
   fun ℓ e₁ e₂ len hact heq her hnb a₁ a₂ hU hlen hcast =>
     h.2 ℓ e₁ e₂ len (hmono ℓ hact) heq her hnb a₁ a₂ hU hlen hcast⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem SlotResEraseCoherent.precomp {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L L' : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {act₁ act₂ : LLBC.Loan → Prop}
    (h : SlotResEraseCoherent ctx slotRes L U act₁) (f : BackSlotKey → BackSlotKey)
    (hf : ∀ ℓ, act₂ ℓ → ∃ ℓ', act₁ ℓ' ∧ f (.loan ℓ) = .loan ℓ' ∧ L ℓ' = L' ℓ)
    (hf_loan : ∀ k ℓ', f k = .loan ℓ' → ∃ ℓ, k = .loan ℓ) :
    SlotResEraseCoherent ctx (slotRes.precomp f) L' U act₂ := by
  refine ⟨fun k τ₁ τ₂ hact heq her a₁ => h.1 (f k) τ₁ τ₂ (fun ℓ' hfk => ?_) (fun ℓ' hfk => ?_) her a₁,
    fun ℓ e₁ e₂ len hact heq her hnb a₁ a₂ hU hlen hcast => ?_⟩
  · obtain ⟨ℓ, rfl⟩ := hf_loan k ℓ' hfk
    obtain ⟨ℓ'', ha'', hfl, _⟩ := hf ℓ (hact ℓ rfl)
    rw [hfk] at hfl; cases hfl; exact ha''
  · obtain ⟨ℓ, rfl⟩ := hf_loan k ℓ' hfk
    exact heq ℓ rfl
  · obtain ⟨ℓ', ha', hfl, hLl⟩ := hf ℓ hact
    dsimp only [SlotResMap.precomp]; rw [hfl]
    exact h.2 ℓ' e₁ e₂ len ha' heq her hnb a₁ a₂ (hLl ▸ hU) hlen hcast

private def loanSliceLenGuard {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (u : Option Nat) : (τ : SymTy) → ctx.carrier τ → Prop
  | .slice e₁, a => match u with | some N => (cast (ctx.carrier_slice e₁) a).length = N | none => True
  | .pattern base pat, a => loanSliceLenGuard ctx u base (cast (ctx.carrier_pattern base pat) a)
  | _, _ => True

private theorem loanSliceLenGuard_eq_true_of_not_slice {Eff : _root_.ITree.Effect.{0}}
    {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (u : Option Nat) :
    ∀ (τ : SymTy) (a : ctx.carrier τ),
      (¬ ∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) →
      loanSliceLenGuard ctx u τ a = True
  | .slice e₁, _, hnot => absurd ⟨e₁, rfl⟩ hnot
  | .pattern base pat, a, hnot => by
    dsimp only [loanSliceLenGuard]
    exact loanSliceLenGuard_eq_true_of_not_slice ctx u base _
      (by simpa only [ovsStripPatternsCore] using hnot)
  | .scalar _, _, _ | .tuple _, _, _ | .array _ _, _, _ | .adt _ _ _ _ _, _, _
  | .box _, _, _ | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnDef _ _, _, _
  | .fnPtr _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ => rfl

/-- Physical Iris resource attached to a backward slot `(k, τ)` at Layer-1 value `a_l1`:
    - for `.loan ℓ` when `env.resolve? τ = some H`: carries either the native `hiLoanMutTok H γt (L ℓ) a_hi`
      (when `U (L ℓ) = none` for `.slice _`) or the `unsizeArrayMut`-pinned wide `hiLoanMutTok H γt ℓ_w a_hi`
      together with `((L ℓ) ↦addr p_thin)`, `(ℓ_w ↦addr p_wide)`, and `place_meta` when `U (L ℓ) = some N`;
    - for borrow-bearing `.loan ℓ` (`env.resolve? τ = none`): records `(cast (ctx.carrier_slice e₁) a_l1).length = N`
      when `τ = .slice e₁` and `U (L ℓ) = some N`, paired with `slotRes (.loan ℓ) τ a_l1`;
    - for `.proj`/`.loanInner`/`.outerToPipe`/`.edge`: delegates to `slotRes k τ a_l1`. -/
noncomputable def LoanMutSlotPayload {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (k : BackSlotKey) (τ : SymTy) (a_l1 : ctx.carrier τ) : IProp GF :=
  match k with
  | .loan ℓ =>
    match hres : env.resolve? τ with
    | some H =>
      iprop(∃ a_hi : H.HiTy,
        ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗
        ((⌜(match ovsStripPatternsCore τ with | .slice _ => U (L ℓ) = none | _ => True)⌝ ∗
            hiLoanMutTok H γt (L ℓ) a_hi) ∨
          ∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
            (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
            ⌜(∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
            ((L ℓ) ↦addr p_thin) ∗
            (ℓ_w ↦addr p_wide) ∗
            place_meta T p_thin arrMiniTy id off ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
            hiLoanMutTok H γt ℓ_w a_hi))
    | none =>
      iprop(⌜loanSliceLenGuard ctx (U (L ℓ)) τ a_l1⌝ ∗ slotRes (.loan ℓ) τ a_l1)
  | _ => slotRes k τ a_l1

/-- Linear backward-slot resource combining `m.getTyped? k τ = some a_l1`, `SlotCarrierBridgeRel`,
    and linear `LoanMutSlotPayload` (`hiLoanMutTok` or `slotRes`). -/
noncomputable def SlotResEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) : IProp GF :=
  iprop(∃ a_l1 : ctx.carrier τ,
    ⌜m.getTyped? k τ = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge τ a_l1⌝ ∗
    LoanMutSlotPayload env ctx bridge L γt slotRes U k τ a_l1)

private theorem LoanMutSlotPayload_loan_some_iff {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) :
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a_l1 =
      iprop(∃ a_hi : H.HiTy,
        ⌜bridge.rel τ H hres a_l1 a_hi⌝ ∗
        ((⌜(match ovsStripPatternsCore τ with | .slice _ => U (L ℓ) = none | _ => True)⌝ ∗
            hiLoanMutTok H γt (L ℓ) a_hi) ∨
          ∃ (ℓ_w : LLBC.Loan) (p_thin p_wide : MrPlace) (N : Nat)
            (arrMiniTy : _root_.MiniRust.Ty) (id : AllocId) (off : Offset),
            ⌜(∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) ∧ U (L ℓ) = some N⌝ ∗
            ((L ℓ) ↦addr p_thin) ∗
            (ℓ_w ↦addr p_wide) ∗
            place_meta T p_thin arrMiniTy id off ∗
            ⌜p_thin.ptr.metadata = none ∧
              p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
              p_wide.aligned = p_thin.aligned ∧
              (∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
                arrMiniTy = .Array elemMiniTy (Int.ofNat N))⌝ ∗
            hiLoanMutTok H γt ℓ_w a_hi)) := by
  unfold LoanMutSlotPayload; dsimp only
  split <;> rename_i hres'
  · rw [hres] at hres'; cases hres'; rfl
  · rw [hres] at hres'; cases hres'

private theorem LoanMutSlotPayload_loan_none_eq {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hres : env.resolve? τ = none) :
    LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a_l1 =
      iprop(⌜loanSliceLenGuard ctx (U (L ℓ)) τ a_l1⌝ ∗ slotRes (.loan ℓ) τ a_l1) := by
  unfold LoanMutSlotPayload; dsimp only
  split <;> rename_i hres'
  · rw [hres] at hres'; cases hres'
  · rfl

theorem LoanMutSlotPayload_of_hiLoanMutTok {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (ℓ : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) (a_hi : H.HiTy)
    (hrel : bridge.rel τ H hres a_l1 a_hi)
    (hU : match ovsStripPatternsCore τ with | .slice _ => U (L ℓ) = none | _ => True) :
    hiLoanMutTok H γt (L ℓ) a_hi ⊢@{IProp GF}
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a_l1 := by
  rw [LoanMutSlotPayload_loan_some_iff env ctx bridge L γt slotRes U ℓ τ a_l1 hres]
  iintro Htok; iexists a_hi
  isplitr; · ipureintro; exact hrel
  ileft; isplitr; · ipureintro; exact hU
  iexact Htok

theorem LoanMutSlotPayload_of_unsized {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (ℓ ℓ_w : LLBC.Loan) (τ : SymTy) (a_l1 : ctx.carrier τ)
    {H : HiTyRel T GF Eff pc} (hres : env.resolve? τ = some H) (a_hi : H.HiTy)
    (p_thin p_wide : MrPlace) (N : Nat) (arrMiniTy : _root_.MiniRust.Ty)
    (id : AllocId) (off : Offset)
    (hrel : bridge.rel τ H hres a_l1 a_hi)
    (hsl : ∃ e_sl, ovsStripPatternsCore τ = .slice e_sl)
    (hU : U (L ℓ) = some N)
    (hmeta : p_thin.ptr.metadata = none)
    (hwiden : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned)
    (harr : ∀ elemMiniTy, H.semInterp.resolvedTy.ty = .Slice elemMiniTy →
      arrMiniTy = .Array elemMiniTy (Int.ofNat N)) :
    ((L ℓ) ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗ place_meta T p_thin arrMiniTy id off ∗
      hiLoanMutTok H γt ℓ_w a_hi ⊢@{IProp GF}
      LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan ℓ) τ a_l1 := by
  rw [LoanMutSlotPayload_loan_some_iff env ctx bridge L γt slotRes U ℓ τ a_l1 hres]
  iintro ⟨#Ht, #Hw, #Hpm, Htok⟩
  iexists a_hi; isplitr; · ipureintro; exact hrel
  iright; iexists ℓ_w, p_thin, p_wide, N, arrMiniTy, id, off
  isplitr; · ipureintro; exact ⟨hsl, hU⟩
  isplitr; · iexact Ht
  isplitr; · iexact Hw
  isplitr; · iexact Hpm
  isplitr; · ipureintro; exact ⟨hmeta, hwiden, hal, harr⟩
  iexact Htok

theorem LoanMutSlotPayload_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat}
    (k : BackSlotKey) (τ : SymTy) (a_l1 : ctx.carrier τ)
    (hL : ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hU : ∀ ℓ, k = .loan ℓ → (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    LoanMutSlotPayload env ctx bridge L₁ γt slotRes U₁ k τ a_l1 =
      LoanMutSlotPayload env ctx bridge L₂ γt slotRes U₂ k τ a_l1 := by
  cases k with
  | loan ℓ =>
    by_cases hsl : ∃ e_sl, ovsStripPatternsCore τ = .slice e_sl
    · dsimp only [LoanMutSlotPayload]; rw [hU ℓ rfl hsl, hL ℓ rfl]
    · cases hres : env.resolve? τ with
      | some H =>
        rw [LoanMutSlotPayload_loan_some_iff env ctx bridge L₁ γt slotRes U₁ ℓ τ a_l1 hres,
            LoanMutSlotPayload_loan_some_iff env ctx bridge L₂ γt slotRes U₂ ℓ τ a_l1 hres]
        have hmatch1 : (match ovsStripPatternsCore τ with | .slice _ => U₁ (L₁ ℓ) = none | _ => True) = True := by
          cases hs : ovsStripPatternsCore τ with
          | slice e_sl => exact absurd ⟨e_sl, hs⟩ hsl
          | _ => rfl
        have hmatch2 : (match ovsStripPatternsCore τ with | .slice _ => U₂ (L₂ ℓ) = none | _ => True) = True := by
          cases hs : ovsStripPatternsCore τ with
          | slice e_sl => exact absurd ⟨e_sl, hs⟩ hsl
          | _ => rfl
        have hfalse1 : ∀ N, ((∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) ∧ U₁ (L₁ ℓ) = some N) = False :=
          fun _ => propext ⟨fun h => hsl h.1, False.elim⟩
        have hfalse2 : ∀ N, ((∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) ∧ U₂ (L₂ ℓ) = some N) = False :=
          fun _ => propext ⟨fun h => hsl h.1, False.elim⟩
        simp only [hmatch1, hmatch2, hfalse1, hfalse2]
        simp only [hL ℓ rfl]
      | none =>
        rw [LoanMutSlotPayload_loan_none_eq env ctx bridge L₁ γt slotRes U₁ ℓ τ a_l1 hres,
            LoanMutSlotPayload_loan_none_eq env ctx bridge L₂ γt slotRes U₂ ℓ τ a_l1 hres]
        rw [loanSliceLenGuard_eq_true_of_not_slice ctx _ τ a_l1 hsl,
            loanSliceLenGuard_eq_true_of_not_slice ctx _ τ a_l1 hsl]
  | _ => rfl

theorem SlotResEntry_to_hasKey {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes U k τ m ⊢@{IProp GF} ⌜SlotMapHasKey m (k, τ)⌝ := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, _⟩, _⟩
  ipureintro; exact Option.isSome_iff_exists.mpr ⟨a, hg⟩

theorem SlotResEntry_to_bridgeRes {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {m : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes U k τ m ⊢@{IProp GF}
      SlotCarrierBridgeRes env ctx bridge k τ m := by
  unfold SlotResEntry SlotCarrierBridgeRes
  iintro ⟨%a, %⟨hg, hrel⟩, _⟩
  iexists a; ipureintro; exact ⟨hg, hrel⟩

theorem SlotResEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    SlotResEntry env ctx bridge L γt slotRes U k τ m₁ ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U k τ m₂ := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
  iexists a; isplitr; · { ipureintro; exact ⟨hext.getTyped?_eq hg, hrel⟩ }
  iexact Hpay

theorem SlotResEntry_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat}
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx)
    (hL : ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hU : ∀ ℓ, k = .loan ℓ → (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    SlotResEntry env ctx bridge L₁ γt slotRes U₁ k τ m =
      SlotResEntry env ctx bridge L₂ γt slotRes U₂ k τ m := by
  have hpay : ∀ a_l1 : ctx.carrier τ,
      LoanMutSlotPayload env ctx bridge L₁ γt slotRes U₁ k τ a_l1 =
        LoanMutSlotPayload env ctx bridge L₂ γt slotRes U₂ k τ a_l1 := fun a_l1 =>
    LoanMutSlotPayload_congr_loan env ctx bridge γt slotRes k τ a_l1 hL hU
  unfold SlotResEntry; simp only [hpay]

theorem SlotResEntry_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx)
    (hL : ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    SlotResEntry env ctx bridge L₁ γt slotRes U k τ m =
      SlotResEntry env ctx bridge L₂ γt slotRes U k τ m :=
  SlotResEntry_congr_loan_U env ctx bridge γt slotRes k τ m hL (fun ℓ hk _ => congrArg U (hL ℓ hk))

/-- Pointwise `SlotResEntry` bag across a list of `(BackSlotKey, SymTy)` wire keys. -/
noncomputable def WireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  [∗list] p ∈ ks, SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m

noncomputable abbrev WireInRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (wireIn : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  WireSlotBag env ctx bridge L γt slotRes U wireIn m

noncomputable abbrev WireOutRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (wireOut : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) : IProp GF :=
  WireSlotBag env ctx bridge L γt slotRes U wireOut m

@[simp] theorem WireSlotBag_nil {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U [] m = iprop(emp) := by
  simp [WireSlotBag]

theorem WireSlotBag_cons {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (p : BackSlotKey × SymTy) (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U (p :: ks) m ⊣⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m ∗
        WireSlotBag env ctx bridge L γt slotRes U ks m :=
  BigSepL.bigSepL_cons (PROP := IProp GF)
    (Φ := fun _ (q : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes U q.1 q.2 m)

theorem WireSlotBag_append {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ks₁ ks₂ : List (BackSlotKey × SymTy)) (m : SlotValMap ctx) :
    WireSlotBag env ctx bridge L γt slotRes U (ks₁ ++ ks₂) m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks₁ m ∗
        WireSlotBag env ctx bridge L γt slotRes U ks₂ m :=
  BigSepL.bigSepL_append (PROP := IProp GF)
    (Φ := fun _ (q : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes U q.1 q.2 m)

theorem WireSlotBag_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ks : List (BackSlotKey × SymTy)) {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) :
    WireSlotBag env ctx bridge L γt slotRes U ks m₁ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks m₂ := by
  induction ks with
  | nil => exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₁).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₂).2
    exact BI.sep_mono (SlotResEntry_extends hext) ih

theorem WireSlotBag_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat}
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx)
    (hL : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hU : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → (∃ e_sl, ovsStripPatternsCore p.2 = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    WireSlotBag env ctx bridge L₁ γt slotRes U₁ ks m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U₂ ks m := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L₁ γt slotRes p ks m).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L₂ γt slotRes p ks m).symm
    have heq := SlotResEntry_congr_loan_U env ctx bridge γt slotRes p.1 p.2 m
      (hL p (.head _)) (hU p (.head _))
    exact BI.sep_congr (heq ▸ .rfl) (ih (fun q hq => hL q (.tail _ hq)) (fun q hq => hU q (.tail _ hq)))

theorem WireSlotBag_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (ks : List (BackSlotKey × SymTy)) (m : SlotValMap ctx)
    (hL : ∀ p ∈ ks, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    WireSlotBag env ctx bridge L₁ γt slotRes U ks m ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L₂ γt slotRes U ks m :=
  WireSlotBag_congr_loan_U env ctx bridge γt slotRes ks m hL
    (fun p hp ℓ hk _ => congrArg U (hL p hp ℓ hk))

theorem WireSlotBag_to_hasKeys {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m : SlotValMap ctx} :
    WireSlotBag env ctx bridge L γt slotRes U ks m ⊢@{IProp GF} ⌜SlotMapHasKeys m ks⌝ := by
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
    {U : LLBC.Loan → Option Nat}
    (P : BackSlotKey × SymTy → Bool) (m : SlotValMap ctx) :
    ∀ ks : List (BackSlotKey × SymTy),
      WireSlotBag env ctx bridge L γt slotRes U ks m ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U (ks.filter P) m ∗
          WireSlotBag env ctx bridge L γt slotRes U (ks.filter (fun p => !P p)) m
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

/-- Exact key-local congruence: `SlotResEntry` depends ONLY on `m k`! -/
theorem SlotResEntry_congr_map {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} {k : BackSlotKey} {τ : SymTy} (h : m₁ k = m₂ k) :
    SlotResEntry env ctx bridge L γt slotRes U k τ m₁ =
      SlotResEntry env ctx bridge L γt slotRes U k τ m₂ := by
  unfold SlotResEntry; rw [SlotValMap.getTyped?_congr h]

theorem WireSlotBag_congr_map {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx}
    (h : ∀ p ∈ ks, m₁ p.1 = m₂ p.1) :
    WireSlotBag env ctx bridge L γt slotRes U ks m₁ ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks m₂ := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₁).trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₂).symm
    rw [SlotResEntry_congr_map (h p (.head _))]
    exact BI.sep_congr .rfl (ih fun q hq => h q (.tail _ hq))

theorem WireSlotBag_union_left {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx} :
    WireSlotBag env ctx bridge L γt slotRes U ks m₁ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks (m₁.union m₂) := by
  induction ks with
  | nil => simp only [WireSlotBag_nil]; exact .rfl
  | cons p ks ih =>
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ks m₁).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L γt slotRes p ks (m₁.union m₂)).2
    refine BI.sep_mono ?_ ih
    unfold SlotResEntry
    iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
    have his : (m₁ p.1).isSome = true := by
      unfold SlotValMap.getTyped? at hg
      cases hm : m₁ p.1 with
      | none => rw [hm] at hg; cases hg
      | some _ => simp
    iexists a; isplitr
    · ipureintro; exact ⟨by rw [SlotValMap.getTyped?_congr (SlotValMap.union_eq_left his)]; exact hg, hrel⟩
    · iexact Hpay

theorem WireSlotBag_union_right {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {ks : List (BackSlotKey × SymTy)} {m₁ m₂ : SlotValMap ctx}
    (hdisj : ∀ p ∈ ks, m₁ p.1 = none) :
    WireSlotBag env ctx bridge L γt slotRes U ks m₂ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U ks (m₁.union m₂) :=
  (WireSlotBag_congr_map fun p hp => (SlotValMap.union_eq_right (hdisj p hp)).symm).1

/-- Transport `SlotResEntry` along `swapLoan` (`L'` swaps `ℓ_new ↔ ℓ_old` on `L`, `slotRes'` precomps). -/
theorem SlotResEntry_swapLoan {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL : ∀ ℓ, L' (if ℓ == ℓ_new then ℓ_old else if ℓ == ℓ_old then ℓ_new else ℓ) = L ℓ)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes U k τ (m.swapLoan ℓ_new ℓ_old) =
      SlotResEntry env ctx bridge L' γt (slotRes.precomp (BackSlotKey.swapLoan ℓ_new ℓ_old)) U
        (k.swapLoan ℓ_new ℓ_old) τ m := by
  unfold SlotResEntry
  have hgt : (m.swapLoan ℓ_new ℓ_old).getTyped? k τ = m.getTyped? (k.swapLoan ℓ_new ℓ_old) τ := by
    unfold SlotValMap.getTyped?; rw [SlotValMap.swapLoan_apply]
  rw [hgt]
  cases k with
  | loan _ => simp only [BackSlotKey.swapLoan, LoanMutSlotPayload, SlotResMap.precomp, swapId_invol, hL]
  | loanInner _ _ | outerToPipe _ _ =>
    simp only [BackSlotKey.swapLoan, LoanMutSlotPayload, SlotResMap.precomp, swapId_invol]
  | proj _ _ | edge _ _ _ => rfl

/-- Transport `SlotResEntry` along `swapLoanKeepInner` (`sameInner = true` branch of `substLoan`). -/
theorem SlotResEntry_swapLoanKeepInner {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L L' : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL : ∀ ℓ, L' (if ℓ == ℓ_new then ℓ_old else if ℓ == ℓ_old then ℓ_new else ℓ) = L ℓ)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes U k τ (m.swapLoanKeepInner ℓ_new ℓ_old) =
      SlotResEntry env ctx bridge L' γt (slotRes.precomp (BackSlotKey.swapLoanKeepInner ℓ_new ℓ_old)) U
        (k.swapLoanKeepInner ℓ_new ℓ_old) τ m := by
  unfold SlotResEntry
  have hgt : (m.swapLoanKeepInner ℓ_new ℓ_old).getTyped? k τ =
      m.getTyped? (k.swapLoanKeepInner ℓ_new ℓ_old) τ := by
    unfold SlotValMap.getTyped?; rw [SlotValMap.swapLoanKeepInner_apply]
  rw [hgt]
  cases k with
  | loan _ =>
    simp only [BackSlotKey.swapLoanKeepInner, LoanMutSlotPayload, SlotResMap.precomp, swapId_invol, hL]
  | proj _ _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl

/-- Transport `SlotResEntry` along `swapLoanInnerAndOuterPipeOnly` (`mintFreshLoan` collision remapping). -/
theorem SlotResEntry_swapLoanInnerAndOuterPipeOnly {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes U k τ (m.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) =
      SlotResEntry env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂)) U
        (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) τ m := by
  unfold SlotResEntry
  have hgt : (m.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂).getTyped? k τ =
      m.getTyped? (k.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂) τ := by
    unfold SlotValMap.getTyped?; rw [SlotValMap.swapLoanInnerAndOuterPipeOnly_apply]
  rw [hgt]
  cases k with
  | loanInner _ _ | outerToPipe _ _ =>
    simp only [BackSlotKey.swapLoanInnerAndOuterPipeOnly, LoanMutSlotPayload, SlotResMap.precomp, swapId_invol]
  | loan _ | proj _ _ | edge _ _ _ => rfl

/-- Transport `SlotResEntry` along `swapSym`. -/
theorem SlotResEntry_swapSym {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    (σ_new σ_old : SymId) (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx) :
    SlotResEntry env ctx bridge L γt slotRes U k τ (m.swapSym σ_new σ_old) =
      SlotResEntry env ctx bridge L γt (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old)) U
        (k.swapSym σ_new σ_old) τ m := by
  unfold SlotResEntry
  have hgt : (m.swapSym σ_new σ_old).getTyped? k τ = m.getTyped? (k.swapSym σ_new σ_old) τ := by
    unfold SlotValMap.getTyped?; rw [SlotValMap.swapSym_apply]
  rw [hgt]
  cases k with
  | proj _ _ => simp only [BackSlotKey.swapSym, LoanMutSlotPayload, SlotResMap.precomp, swapId_invol]
  | loan _ | loanInner _ _ | outerToPipe _ _ | edge _ _ _ => rfl

/-- Transport `SlotResEntry` across `τ₁.eraseSlotTy = τ₂.eraseSlotTy` for `.loan`/`.proj`. -/
theorem SlotResEntry_of_eraseSlotTy_eq {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ₁ τ₂ : SymTy} {m : SlotValMap ctx}
    (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy)
    (hcompat : ∀ (a₁ : ctx.carrier τ₁) (a₂ : ctx.carrier τ₂),
      m.getTyped? k τ₁ = some a₁ →
      m.getTyped? k τ₂ = some a₂ →
      SlotCarrierBridgeRel env ctx bridge τ₁ a₁ →
      SlotCarrierBridgeRel env ctx bridge τ₂ a₂ ∧
      (LoanMutSlotPayload env ctx bridge L γt slotRes U k τ₁ a₁ ⊢@{IProp GF}
        LoanMutSlotPayload env ctx bridge L γt slotRes U k τ₂ a₂))
    (href : (∀ e len, τ₁ ≠ .array e len) ∨ (∀ ρ inner kd, τ₂ ≠ .ref ρ inner kd)) :
    SlotResEntry env ctx bridge L γt slotRes U k τ₁ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U k τ₂ m := by
  unfold SlotResEntry
  iintro ⟨%a₁, %⟨hg1, hrel1⟩, Hpay⟩
  obtain ⟨a₂, hg2⟩ := SlotValMap.getTyped?_of_eqUpToErasedRegions m k her href hg1
  obtain ⟨hrel2, hwand⟩ := hcompat a₁ a₂ hg1 hg2 hrel1
  iexists a₂
  isplitr; · ipureintro; exact ⟨hg2, hrel2⟩
  iapply hwand; iexact Hpay

private theorem ovs_sliceElemPlace_eq_placeOffset (p_thin p_wide : MrPlace) (N : Nat) (sz : Size) (i : Nat)
    (hw : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned) :
    sliceElemPlace p_wide sz i = placeOffset p_thin ⟨i * sz.raw⟩ := by
  have hp : p_wide = { p_thin with ptr := p_thin.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat N))) } := by
    cases p_thin; cases p_wide; dsimp only at hw hal; subst hw hal; rfl
  rw [hp]; exact sliceElemPlace_widen p_thin _ sz i

private theorem ovs_sliceElems_to_arrayOwnPlaceElems (I_T : SemTyInterp T GF pc)
    (p_thin p_wide : MrPlace) (N : Nat) (sz : Size) (γt : LLBCThreadId)
    (hw : p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))))
    (hal : p_wide.aligned = p_thin.aligned) :
    ∀ (k : Nat) (vs : List LLBCVal),
      ([∗list] i ↦ v ∈ vs, I_T.ownPlace γt (sliceElemPlace p_wide sz (k + i)) v) ⊢@{IProp GF}
        arrayOwnPlaceElems I_T p_thin sz k γt vs
  | _, [] => by iintro _; dsimp only [arrayOwnPlaceElems]; itrivial
  | k, v :: vs => by
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hv, Hvs⟩
    dsimp only [arrayOwnPlaceElems]
    isplitl [Hv]
    · rw [ovs_sliceElemPlace_eq_placeOffset p_thin p_wide N sz (k + 0) hw hal, Nat.add_zero]
      iexact Hv
    · iapply (ovs_sliceElems_to_arrayOwnPlaceElems I_T p_thin p_wide N sz γt hw hal (k + 1) vs)
      iapply (BigSepL.bigSepL_mono (PROP := IProp GF))
      · intro i x _; have hnat : k + 1 + i = k + (i + 1) := by omega
        rw [hnat]
      · iexact Hvs

private theorem ovs_slice_cast_length {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {e₁ e₂ : SymTy}
    (her : (SymTy.slice e₁).eraseSlotTy = (SymTy.slice e₂).eraseSlotTy)
    (a₁ : ctx.carrier (.slice e₁)) :
    (cast (ctx.carrier_slice e₂) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁)).length =
      (cast (ctx.carrier_slice e₁) a₁).length := by
  have he : e₁.eraseSlotTy = e₂.eraseSlotTy := by simpa [SymTy.eraseSlotTy] using her
  have h1 : cast (ctx.carrier_slice e₂) (cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) =
      cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he)) (cast (ctx.carrier_slice e₁) a₁) := by
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  rw [h1, list_cast_eq_map_cast (ctx.carrier_eq_of_eraseSlotTy_eq he) _, List.length_map]

private theorem ovs_strip_slice_iff_of_eqUpToRegions (τ₁ τ₂ : SymTy)
    (h : τ₁.eqUpToRegions τ₂ = true) :
    (∃ e, ovsStripPatternsCore τ₁ = .slice e) ↔ ∃ e, ovsStripPatternsCore τ₂ = .slice e := by
  match τ₁ with
  | .pattern b₁ _ =>
    cases τ₂ with
    | pattern b₂ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at h
      exact ovs_strip_slice_iff_of_eqUpToRegions b₁ b₂ (Bool.and_eq_true _ _ |>.mp h).1
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | .slice _ =>
    cases τ₂ with
    | slice _ => simp [ovsStripPatternsCore]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | .scalar _ | .tuple _ | .array _ _ | .adt _ _ _ _ _ | .box _ | .ref _ _ _
  | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never =>
    cases τ₂ <;> (try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h));
      simp [ovsStripPatternsCore]

private theorem ovs_slice_len_guard_of_eqUpToRegions {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ {τ₂ ty : SymTy} (_heq : τ₂.eqUpToRegions ty = true) (her : τ₂.eraseSlotTy = ty.eraseSlotTy)
      (u : Option Nat) (a₁ : ctx.carrier τ₂) (a₂ : ctx.carrier ty),
      a₂ = cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁ →
      loanSliceLenGuard ctx u τ₂ a₁ →
      loanSliceLenGuard ctx u ty a₂
  | τ₂, .slice e₂, heq, her, u, a₁, a₂, ha2, hp1 => by
    cases τ₂ with
    | slice e₁ =>
      cases u with
      | none => simp [loanSliceLenGuard]
      | some N =>
        dsimp only [loanSliceLenGuard] at hp1 ⊢
        subst ha2
        exact (ovs_slice_cast_length ctx her a₁).trans hp1
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | τ₂, .pattern b₂ pat₂, heq, her, u, a₁, a₂, ha2, hp1 => by
    cases τ₂ with
    | pattern b₁ pat₁ =>
      rw [SymTy.eqUpToRegions.eq_def] at heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      have hb_er : b₁.eraseSlotTy = b₂.eraseSlotTy :=
        (SymTy.pattern.inj (by simpa only [SymTy.eraseSlotTy] using her)).1
      have ha2' : cast (ctx.carrier_pattern b₂ pat₂) a₂ =
          cast (ctx.carrier_eq_of_eraseSlotTy_eq hb_er) (cast (ctx.carrier_pattern b₁ pat₁) a₁) := by
        subst ha2; apply eq_of_heq
        exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
      dsimp only [loanSliceLenGuard] at hp1 ⊢
      exact ovs_slice_len_guard_of_eqUpToRegions ctx heq.1 hb_er u _ _ ha2' hp1
    | _ => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
  | _, .scalar _, _, _, _, _, _, _, _ | _, .tuple _, _, _, _, _, _, _, _
  | _, .array _ _, _, _, _, _, _, _, _ | _, .adt _ _ _ _ _, _, _, _, _, _, _, _
  | _, .box _, _, _, _, _, _, _, _ | _, .ref _ _ _, _, _, _, _, _, _, _
  | _, .rawPtr _ _, _, _, _, _, _, _, _ | _, .fnDef _ _, _, _, _, _, _, _, _
  | _, .fnPtr _ _, _, _, _, _, _, _, _ | _, .typeVar _, _, _, _, _, _, _, _
  | _, .traitType _ _, _, _, _, _, _, _, _ | _, .never, _, _, _, _, _, _, _ => by
    simp [loanSliceLenGuard]

private theorem ovs_resolve_array_none_of_slice_none {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx}
    (hEnv : HiEnvEraseCoherent env ctx bridge)
    {e₁ e₂ : SymTy} (len : Nat) (heq : e₁.eqUpToRegions e₂ = true) (her : e₁.eraseSlotTy = e₂.eraseSlotTy)
    (hnone : env.resolve? (.slice e₁) = none) :
    env.resolve? (.array e₂ len) = none := by
  have h1 := resolveSymHiTyRel?_slice env e₁
  have h2 := resolveSymHiTyRel?_array env e₂ len
  dsimp only [HiTypeEnv.resolve?] at hnone ⊢
  rw [hnone] at h1
  cases he1 : resolveSymHiTyRel? env e₁ with
  | none =>
    have he2 : resolveSymHiTyRel? env e₂ = none := (hEnv heq her).1.symm.trans he1
    rw [he2] at h2; exact h2
  | some H_elem =>
    rw [he1] at h1; dsimp only at h1
    have hnsz : H_elem.semInterp.resolvedTy.pointee.layout.isSized = false := by
      cases hsz : H_elem.semInterp.resolvedTy.pointee.layout.isSized
      · rfl
      · simp [hsz] at h1
    have he2 : resolveSymHiTyRel? env e₂ = some H_elem := (hEnv heq her).1.symm.trans he1
    rw [he2] at h2; dsimp only at h2
    have hnlay : ∀ sz al, H_elem.semInterp.resolvedTy.ty.layout? T ≠ some (.Sized sz al) := by
      intro sz al hlay
      rw [H_elem.semInterp.tyWf.layout_eq] at hlay
      have hp := Option.some.inj hlay
      rw [hp] at hnsz; simp [LayoutStrategy.isSized] at hnsz
    split at h2
    · rename_i sz al hlay; exact absurd hlay (hnlay sz al)
    · exact h2

private theorem ovs_sliceOwnRel_to_arrayOwnRelList (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (xs : List H_T.HiTy) (vs : List LLBCVal),
      sliceOwnRel H_T γt xs (.slice vs) ⊢@{IProp GF} arrayOwnRelList H_T γt xs vs
  | [], [] => by unfold sliceOwnRel arrayOwnRelList; iintro _; itrivial
  | [], _ :: _ => by
    unfold sliceOwnRel arrayOwnRelList; iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | _ :: _, [] => by
    unfold sliceOwnRel arrayOwnRelList; iintro H; ihave %hl := BigSepL2.bigSepL2_length $$ H; simp at hl
  | a :: xs, v :: vs => by
    unfold sliceOwnRel at *; dsimp only [arrayOwnRelList]
    refine (BigSepL2.bigSepL2_cons (PROP := IProp GF)).1.trans ?_
    exact BI.sep_mono .rfl (ovs_sliceOwnRel_to_arrayOwnRelList H_T γt xs vs)

private theorem ovs_sliceOwnRel_length_eq (H_T : HiTyRel T GF Eff pc) (γt : LLBCThreadId)
    (xs : List H_T.HiTy) (vs : List LLBCVal) :
    sliceOwnRel H_T γt xs (.slice vs) ⊢@{IProp GF} ⌜xs.length = vs.length⌝ := by
  unfold sliceOwnRel; exact BigSepL2.bigSepL2_length

private theorem ovs_forall2_map_cast {α β γ : Type} {R₁ : α → γ → Prop} {R₂ : β → γ → Prop}
    (f : α → β) (hf : ∀ x y, R₁ x y → R₂ (f x) y) :
    ∀ {xs : List α} {ys : List γ}, List.Forall₂ R₁ xs ys → List.Forall₂ R₂ (xs.map f) ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hxy htl => .cons (hf _ _ hxy) (ovs_forall2_map_cast f hf htl)

/-- Combined compatibility bridge for `SlotResEntry (.loan ℓ) τ₂ m ⊢ SlotResEntry (.loan ℓ) ty m`
    covering both region-erasure equality (Case A) and `unsizeArrayMut` `.slice → .array` (Case B). -/
theorem SlotResEntry_mutLoan_compat {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {activeLoan : LLBC.Loan → Prop}
    (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hRes : SlotResEraseCoherent ctx slotRes L U activeLoan)
    {ℓ : LLBC.Loan} {τ₂ ty : SymTy} {m : SlotValMap ctx}
    (hcompat :
      (τ₂.eqUpToRegions ty = true ∧ τ₂.eraseSlotTy = ty.eraseSlotTy) ∨
      (∃ e₁ e₂ len, τ₂ = .slice e₁ ∧ ty = .array e₂ len ∧
        e₁.eqUpToRegions e₂ = true ∧ e₁.eraseSlotTy = e₂.eraseSlotTy ∧
        e₂.hasBorrows = false ∧ U (L ℓ) = some len ∧
        (∀ H_elem, env.resolve? e₂ = some H_elem →
          (_root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len)).Wf T pc.env.prog)))
    (hact : activeLoan ℓ := by trivial) :
    SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ₂ m ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m := by
  rcases hcompat with ⟨heq, her⟩ | ⟨e₁, e₂, len, rfl, rfl, heq_el, her_el, hnb_e2, hU_some, hwf_arr⟩
  · have href : (∀ e len, τ₂ ≠ .array e len) ∨ (∀ ρ inner kd, ty ≠ .ref ρ inner kd) := by
      cases τ₂ with
      | array e len =>
        cases ty with
        | ref ρ inner kd => rw [SymTy.eqUpToRegions.eq_def] at heq; cases heq
        | _ => exact Or.inr fun ρ inner kd hc => by cases hc
      | _ => exact Or.inl fun e len hc => by cases hc
    refine SlotResEntry_of_eraseSlotTy_eq her (fun a₁ a₂ hg1 hg2 hrel1 => ?_) href
    have ha2 : a₂ = cast (ctx.carrier_eq_of_eraseSlotTy_eq her) a₁ :=
      SlotValMap.getTyped?_cast_of_eraseSlotTy_eq m (.loan ℓ) her href hg1 hg2
    obtain ⟨hres_eq, hrel_iff⟩ := hEnv heq her
    refine ⟨fun H h2 => ?_, ?_⟩
    · have h1 : env.resolve? τ₂ = some H := hres_eq.trans h2
      obtain ⟨b, hb⟩ := hrel1 H h1
      exact ⟨b, by rw [ha2]; exact (hrel_iff H h1 h2 a₁ b).mp hb⟩
    · cases h1 : env.resolve? τ₂ with
      | none =>
        have h2 : env.resolve? ty = none := hres_eq.symm.trans h1
        rw [LoanMutSlotPayload_loan_none_eq env ctx bridge L γt slotRes U ℓ τ₂ a₁ h1,
            LoanMutSlotPayload_loan_none_eq env ctx bridge L γt slotRes U ℓ ty a₂ h2]
        iintro ⟨%hp1, Hs⟩
        isplitr
        · ipureintro
          exact ovs_slice_len_guard_of_eqUpToRegions ctx heq her (U (L ℓ)) a₁ a₂ ha2 hp1
        · subst ha2; iapply (hRes.1 (.loan ℓ) τ₂ ty (fun _ hk => by cases hk; exact hact) (fun _ _ => heq) her a₁); iexact Hs
      | some H =>
        have h2 : env.resolve? ty = some H := hres_eq.symm.trans h1
        rw [LoanMutSlotPayload_loan_some_iff env ctx bridge L γt slotRes U ℓ τ₂ a₁ h1,
            LoanMutSlotPayload_loan_some_iff env ctx bridge L γt slotRes U ℓ ty a₂ h2]
        iintro ⟨%a_hi, %hrel, Hdisj⟩
        iexists a_hi
        isplitr; · ipureintro; subst ha2; exact (hrel_iff H h1 h2 a₁ a_hi).mp hrel
        icases Hdisj with ⟨⟨%hU1, Htok⟩ | ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %⟨hsl1, hU_N⟩, Hrest⟩⟩
        · ileft; isplitr
          · ipureintro
            cases hs2 : ovsStripPatternsCore ty with
            | slice e_sl =>
              obtain ⟨e_sl1, hs1⟩ := (ovs_strip_slice_iff_of_eqUpToRegions τ₂ ty heq).mpr ⟨e_sl, hs2⟩
              rw [hs1] at hU1; exact hU1
            | _ => trivial
          · iexact Htok
        · iright; iexists ℓ_w, p_thin, p_wide, N, arrMiniTy, id, off
          isplitr; · ipureintro; exact ⟨(ovs_strip_slice_iff_of_eqUpToRegions τ₂ ty heq).mp hsl1, hU_N⟩
          · iexact Hrest
  · unfold SlotResEntry
    iintro ⟨%a₁, %⟨hg1, hrel1⟩, Hpay⟩
    cases hres_sl : env.resolve? (.slice e₁) with
    | none =>
      have hres_arr_none := ovs_resolve_array_none_of_slice_none hEnv len heq_el her_el hres_sl
      irevert Hpay
      rw [LoanMutSlotPayload_loan_none_eq env ctx bridge L γt slotRes U ℓ (.slice e₁) a₁ hres_sl]
      dsimp only [loanSliceLenGuard]; rw [hU_some]; dsimp only
      iintro ⟨%hlen_a1, Hs⟩
      obtain ⟨a₂, hg2, ha2_cast⟩ := SlotValMap.getTyped?_of_slice_to_array m (.loan ℓ) len her_el hlen_a1 hg1
      have hrel2 : SlotCarrierBridgeRel env ctx bridge (.array e₂ len) a₂ := by
        intro H h2; rw [hres_arr_none] at h2; cases h2
      iexists a₂; isplitr; · ipureintro; exact ⟨hg2, hrel2⟩
      rw [LoanMutSlotPayload_loan_none_eq env ctx bridge L γt slotRes U ℓ (.array e₂ len) a₂ hres_arr_none]
      dsimp only [loanSliceLenGuard]
      isplitr; · ipureintro; trivial
      iapply (hRes.2 ℓ e₁ e₂ len hact heq_el her_el hnb_e2 a₁ a₂ hU_some hlen_a1 ha2_cast); iexact Hs
    | some H_sl =>
      have h1 := resolveSymHiTyRel?_slice env e₁
      dsimp only [HiTypeEnv.resolve?] at hres_sl
      rw [hres_sl] at h1
      cases he1 : resolveSymHiTyRel? env e₁ with
      | none => rw [he1] at h1; cases h1
      | some H_elem =>
        rw [he1] at h1; dsimp only at h1
        split at h1 <;> try cases h1
        rename_i hsz
        have he2 : env.resolve? e₂ = some H_elem := (hEnv heq_el her_el).1.symm.trans he1
        have hlay_eq := H_elem.semInterp.tyWf.layout_eq
        cases hpl : H_elem.semInterp.resolvedTy.pointee.layout with
        | Tuple _ => simp [hpl, LayoutStrategy.isSized] at hsz
        | Slice _ _ => simp [hpl, LayoutStrategy.isSized] at hsz
        | TraitObject _ => simp [hpl, LayoutStrategy.isSized] at hsz
        | Sized elemSz elemAl =>
        rw [hpl] at hlay_eq
        have helay : H_elem.semInterp.resolvedTy.ty.layout? T = some (.Sized elemSz elemAl) := hlay_eq
        have hwf := hwf_arr H_elem he2
        have hres_arr : env.resolve? (.array e₂ len) =
            some (arrayHiTyRel H_elem len elemSz elemAl helay hwf) := by
          dsimp only [HiTypeEnv.resolve?] at he2 ⊢
          rw [resolveSymHiTyRel?_array, he2]; dsimp only
          split <;> rename_i heq_lay
          · rw [helay] at heq_lay; cases heq_lay
            simp only [hwf, ↓reduceDIte]
          · exact absurd helay (heq_lay elemSz elemAl)
        irevert Hpay
        rw [LoanMutSlotPayload_loan_some_iff env ctx bridge L γt slotRes U ℓ (.slice e₁) a₁ hres_sl]
        iintro ⟨%a_hi, %hrel_sl, Hdisj⟩
        icases Hdisj with ⟨⟨%hU_none, _⟩ |
            ⟨%ℓ_w, %p_thin, %p_wide, %N, %arrMiniTy, %id, %off, %⟨_, hU_N⟩, #Ht, #Hw, #Hpm, %⟨_, hwiden, hal, harr⟩, Htok⟩⟩
        · dsimp only [ovsStripPatternsCore] at hU_none; rw [hU_some] at hU_none; cases hU_none
        · rw [hU_some] at hU_N; cases hU_N
          iunfold hiLoanMutTok at Htok
          icases Htok with ⟨%p', %v', #Hw', Hown⟩
          ihave %hp_eq := loanAddrTok_agree_wand $$ Hw Hw'
          subst p'
          irevert Hown; unfold HiTyRel.ownHiPlace
          dsimp only [sliceHiTyRel, sliceHiTyRelWithSem, sliceSemTyInterp]
          iintro ⟨Hrel_own, Hpl_own⟩
          cases v' with
          | slice vs =>
            iunfold sliceOwnPlace at Hpl_own
            icases Hpl_own with ⟨%⟨hpm_w, _⟩, Helems⟩
            have hvs_len : vs.length = len := by
              have hm1 : p_wide.ptr.metadata = some (.ElementCount (Int.ofNat len)) := by
                rw [hwiden]; simp [ThinPointer.widen]
              rw [hm1] at hpm_w
              exact (Int.ofNat.inj (_root_.MiniRust.PointerMeta.ElementCount.inj (Option.some.inj hpm_w))).symm
            ihave %hlen_ahi_vs := ovs_sliceOwnRel_length_eq H_elem γt a_hi vs $$ Hrel_own
            have hlen_ahi : a_hi.length = len := hlen_ahi_vs.trans hvs_len
            have hfa_a1 : List.Forall₂ (bridge.rel e₁ H_elem he1) (cast (ctx.carrier_slice e₁) a₁) a_hi :=
              (bridge.rel_slice e₁ H_elem hsz he1 hres_sl a₁ a_hi).mp hrel_sl
            have hlen_a1 : (cast (ctx.carrier_slice e₁) a₁).length = len := hfa_a1.length_eq.trans hlen_ahi
            obtain ⟨a₂, hg2, ha2_cast⟩ := SlotValMap.getTyped?_of_slice_to_array m (.loan ℓ) len her_el hlen_a1 hg1
            have hfa_a2 : List.Forall₂ (bridge.rel e₂ H_elem he2) (cast (ctx.carrier_array e₂ len) a₂) a_hi := by
              rw [ha2_cast]
              exact ovs_forall2_map_cast (cast (ctx.carrier_eq_of_eraseSlotTy_eq her_el))
                (fun x b hx => ((hEnv heq_el her_el).2 H_elem he1 he2 x b).mp hx) hfa_a1
            let a_hi_arr : (arrayHiTyRel H_elem len elemSz elemAl helay hwf).HiTy := ⟨a_hi, hlen_ahi⟩
            have hrel_arr : bridge.rel (.array e₂ len) (arrayHiTyRel H_elem len elemSz elemAl helay hwf)
                hres_arr a₂ a_hi_arr :=
              (bridge.rel_array e₂ len H_elem elemSz elemAl helay hwf he2 hres_arr a₂ a_hi_arr).mpr hfa_a2
            have hbr2 : SlotCarrierBridgeRel env ctx bridge (.array e₂ len) a₂ := by
              intro H' hres'
              rw [hres_arr] at hres'; cases hres'
              exact ⟨a_hi_arr, hrel_arr⟩
            have harr_eq : arrMiniTy = _root_.MiniRust.Ty.Array H_elem.semInterp.resolvedTy.ty (Int.ofNat len) :=
              harr H_elem.semInterp.resolvedTy.ty rfl
            iexists a₂; isplitr; · ipureintro; exact ⟨hg2, hbr2⟩
            iapply (LoanMutSlotPayload_of_hiLoanMutTok env ctx bridge L γt slotRes U ℓ (.array e₂ len) a₂
              hres_arr a_hi_arr hrel_arr (by trivial))
            iapply (hiLoanMutTok_of_ownHiPlace (arrayHiTyRel H_elem len elemSz elemAl helay hwf)
              γt (L ℓ) p_thin a_hi_arr (.array vs)) $$ Ht [Hrel_own Helems]
            unfold HiTyRel.ownHiPlace
            isplitl [Hrel_own]
            · dsimp only [arrayHiTyRel, arrayHiTyRelWithSem]
              iapply (ovs_sliceOwnRel_to_arrayOwnRelList H_elem γt a_hi vs); iexact Hrel_own
            · dsimp only [arrayHiTyRel, arrayHiTyRelWithSem, arraySemTyInterp, arrayOwnPlace]
              simp only [hvs_len, ↓reduceIte]
              iexists id, off
              isplitr; · rw [← harr_eq]; iexact Hpm
              · have hsz_eq : (sliceSemBridge_direct pc H_elem.semInterp hsz H_elem.zeroShareSteps).elem_sz = elemSz := by
                  have h1 := (sliceSemBridge_direct pc H_elem.semInterp hsz H_elem.zeroShareSteps).elem_layout
                  rw [helay] at h1; cases h1; rfl
                dsimp only [sliceSemBridge_direct] at hsz_eq
                iapply (ovs_sliceElems_to_arrayOwnPlaceElems H_elem.semInterp p_thin p_wide len elemSz γt hwiden hal 0 vs)
                simp only [Nat.zero_add]
                rw [← hsz_eq]
                iexact Helems
          | _ =>
            irevert Hrel_own; unfold sliceOwnRel; iintro %hf; cases hf

/-- Backward-input slot interpretation for a single `AbsProjEntry` on `m : SlotValMap ctx`
    (`.loanMut`, `.projLoans`, and active `.symProj`), carrying linear `SlotResEntry` payloads. -/
noncomputable def InterpAbsInEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (m : SlotValMap ctx) : AbsProjEntry → IProp GF
  | .loanMut ℓ τ => SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ m
  | .projLoans σ τ rs =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
      | none => iprop(emp)
  | .symProj σ τ rs true =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
      | none => iprop(emp)
  | _ => iprop(emp)

/-- List-level backward-input slot interpretation for `es : List AbsProjEntry`. -/
noncomputable def InterpAbsInEntries {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (m : SlotValMap ctx) (es : List AbsProjEntry) : IProp GF :=
  [∗list] e ∈ es, InterpAbsInEntry env ctx bridge L γt slotRes U m e

/-- Backward-output slot interpretation for a single `(e : AbsProjEntry, f : AbsEntryFrac)` pair
    on `m : SlotValMap ctx` (`.borrowMut`, `.projBorrows`, and output `.symProj`), carrying
    linear `SlotResEntry` payloads. -/
noncomputable def InterpAbsOutEntry {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (_Γ : SymValTypedEnv T GF Eff pc) (_Γ_symB : SymBValEnv)
    (_S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (m : SlotValMap ctx) (e : AbsProjEntry) (_f : AbsEntryFrac) : IProp GF :=
  match e with
  | .borrowMut ℓ v =>
    match v.absBorrowMutPointeeTy? with
    | some τ => SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ m
    | none => iprop(emp)
  | .projBorrows σ τ rs =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
      | none => iprop(emp)
  | .symProj σ τ rs false =>
    [∗list] r ∈ rs,
      match τ.giveBackSlotTy? [r] with
      | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
      | none => iprop(emp)
  | _ => iprop(emp)

/-- Explicit-fraction list-level backward-output slot interpretation (`[P1-1]` `fs : List AbsEntryFrac`). -/
noncomputable def InterpAbsOutEntries {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(⌜es.length = fs.length⌝ ∗
    [∗list] p ∈ es.zip fs, InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m p.1 p.2)

theorem InterpAbsInEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (e : AbsProjEntry) :
    InterpAbsInEntry env ctx bridge L γt slotRes U m₁ e ⊢@{IProp GF}
      InterpAbsInEntry env ctx bridge L γt slotRes U m₂ e := by
  have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m₁
        | none => iprop(emp)) ⊢@{IProp GF}
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m₂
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
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (es : List AbsProjEntry) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m₁ es ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m₂ es := by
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
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) :
    ∀ es : List AbsProjEntry,
      InterpAbsInEntries env ctx bridge L γt slotRes U m es ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U (es.flatMap absInKeysOfEntry) m
  | [] => (BigSepL.bigSepL_nil (PROP := IProp GF)
      (Φ := fun _ e' => InterpAbsInEntry env ctx bridge L γt slotRes U m e')).trans
      (WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl)
  | e :: es => by
    simp only [List.flatMap_cons]
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)
      (Φ := fun _ e' => InterpAbsInEntry env ctx bridge L γt slotRes U m e')).trans ?_
    refine .trans ?_ (WireSlotBag_append env ctx bridge L γt slotRes
      (absInKeysOfEntry e) (es.flatMap absInKeysOfEntry) m).symm
    refine BI.sep_congr ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m es)
    have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
        ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
          | none => iprop(emp)) ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U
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
      have hnil : WireSlotBag env ctx bridge L γt slotRes U [] m ⊣⊢@{IProp GF} emp :=
        WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl
      exact (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ) [] m).symm.trans
        ((BI.sep_congr .rfl hnil).trans BI.sep_emp) |>.symm
    | projLoans σ τ rs => exact hregs σ τ rs
    | symProj σ τ rs isLoan =>
      cases isLoan
      · exact .rfl
      · exact hregs σ τ rs
    | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => exact .rfl

theorem InterpAbsInEntries_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat} (m : SlotValMap ctx)
    (es : List AbsProjEntry)
    (hL : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ es → L₁ ℓ = L₂ ℓ)
    (hU : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ es →
      (∃ e_sl, ovsStripPatternsCore ty = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    InterpAbsInEntries env ctx bridge L₁ γt slotRes U₁ m es ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L₂ γt slotRes U₂ m es := by
  refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₁ γt slotRes (U := U₁) m es).trans ?_
  refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L₂ γt slotRes (U := U₂) m es).symm
  refine WireSlotBag_congr_loan_U env ctx bridge γt slotRes (es.flatMap absInKeysOfEntry) m ?_ ?_
  · intro p hp ℓ hk
    rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
    cases e with
    | loanMut ℓ' ty' =>
      simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpe
      cases hpe; cases hk; exact hL _ ty' he
    | projLoans σ τ rs =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | symProj σ τ rs isLoan =>
      cases isLoan
      · simp [absInKeysOfEntry] at hpe
      · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | _ => simp [absInKeysOfEntry] at hpe
  · intro p hp ℓ hk hsl
    rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
    cases e with
    | loanMut ℓ' ty' =>
      simp only [absInKeysOfEntry, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpe
      cases hpe; cases hk; exact hU _ ty' he hsl
    | projLoans σ τ rs =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | symProj σ τ rs isLoan =>
      cases isLoan
      · simp [absInKeysOfEntry] at hpe
      · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | _ => simp [absInKeysOfEntry] at hpe

theorem InterpAbsInEntries_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx)
    (es : List AbsProjEntry)
    (hL : ∀ ℓ ty, AbsProjEntry.loanMut ℓ ty ∈ es → L₁ ℓ = L₂ ℓ) :
    InterpAbsInEntries env ctx bridge L₁ γt slotRes U m es ⊣⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L₂ γt slotRes U m es :=
  InterpAbsInEntries_congr_loan_U env ctx bridge γt slotRes m es hL
    (fun ℓ ty he _ => congrArg U (hL ℓ ty he))

theorem InterpAbsOutEntry_extends {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) (e : AbsProjEntry) (f : AbsEntryFrac) :
    InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m₁ e f ⊢@{IProp GF}
      InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m₂ e f := by
  have hregs : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m₁
        | none => iprop(emp)) ⊢@{IProp GF}
      ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m₂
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
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m [] [] ⊣⊢@{IProp GF} emp := by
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
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx)
    (e : AbsProjEntry) (es : List AbsProjEntry) (f : AbsEntryFrac) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (e :: es) (f :: fs) ⊣⊢@{IProp GF}
      InterpAbsOutEntry env ctx bridge L Γ Γ_symB S γt slotRes U m e f ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs := by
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
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    (hlen : es₁.length = fs₁.length) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m (es₁ ++ es₂) (fs₁ ++ fs₂) ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es₁ fs₁ ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es₂ fs₂ := by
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
    {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m₁ es fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m₂ es fs := by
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
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
      es.length = fs.length →
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U (es.flatMap absOutKeysOfEntry) m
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
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
          | none => iprop(emp)) ⊣⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U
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
        have hnil : WireSlotBag env ctx bridge L γt slotRes U [] m ⊣⊢@{IProp GF} emp :=
          WireSlotBag_nil env ctx bridge L γt slotRes m ▸ .rfl
        exact (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ) [] m).symm.trans
          ((BI.sep_congr .rfl hnil).trans BI.sep_emp) |>.symm
    | projBorrows σ τ rs => exact hregs σ τ rs
    | symProj σ τ rs isLoan =>
      cases isLoan
      · exact hregs σ τ rs
      · exact .rfl
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ => exact .rfl

theorem InterpAbsOutEntries_congr_loan_U {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U₁ U₂ : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : es.length = fs.length)
    (hL : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ es → L₁ ℓ = L₂ ℓ)
    (hU : ∀ ℓ v τ, AbsProjEntry.borrowMut ℓ v ∈ es → v.absBorrowMutPointeeTy? = some τ →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → U₁ (L₁ ℓ) = U₂ (L₂ ℓ)) :
    InterpAbsOutEntries env ctx bridge L₁ Γ Γ_symB S γt slotRes U₁ m es fs ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L₂ Γ Γ_symB S γt slotRes U₂ m es fs := by
  refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₁ Γ Γ_symB S γt slotRes (U := U₁) m es fs hlen).trans ?_
  refine .trans ?_
    (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L₂ Γ Γ_symB S γt slotRes (U := U₂) m es fs hlen).symm
  refine WireSlotBag_congr_loan_U env ctx bridge γt slotRes (es.flatMap absOutKeysOfEntry) m ?_ ?_
  · intro p hp ℓ hk
    rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
    cases e with
    | borrowMut ℓ' v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
      rcases hpe with ⟨_, _, hpeq⟩; rw [← hpeq] at hk; cases hk; exact hL _ v he
    | projBorrows σ τ rs =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | symProj σ τ rs isLoan =>
      cases isLoan
      · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
      · simp [absOutKeysOfEntry] at hpe
    | _ => simp [absOutKeysOfEntry] at hpe
  · intro p hp ℓ hk hsl
    rw [List.mem_flatMap] at hp; rcases hp with ⟨e, he, hpe⟩
    cases e with
    | borrowMut ℓ' v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
      rcases hpe with ⟨τ, hτ, hpeq⟩; rw [← hpeq] at hk hsl; cases hk; exact hU _ v τ he hτ hsl
    | projBorrows σ τ rs =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | symProj σ τ rs isLoan =>
      cases isLoan
      · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
      · simp [absOutKeysOfEntry] at hpe
    | _ => simp [absOutKeysOfEntry] at hpe

theorem InterpAbsOutEntries_congr_loan {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) {L₁ L₂ : LLBC.Loan → LLBC.Loan}
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat}
    (m : SlotValMap ctx) (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hlen : es.length = fs.length)
    (hL : ∀ ℓ v, AbsProjEntry.borrowMut ℓ v ∈ es → L₁ ℓ = L₂ ℓ) :
    InterpAbsOutEntries env ctx bridge L₁ Γ Γ_symB S γt slotRes U m es fs ⊣⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L₂ Γ Γ_symB S γt slotRes U m es fs :=
  InterpAbsOutEntries_congr_loan_U env ctx bridge Γ Γ_symB S γt slotRes m es fs hlen hL
    (fun ℓ v _ he _ _ => congrArg U (hL ℓ v he))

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
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none) (m : SlotValMap ctx)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) : IProp GF :=
  [∗list] p ∈ outSyms, SlotResEntry env ctx bridge L γt slotRes U (.loan p.1) p.2.2 m

private theorem ovs_absOutEntry_projRegs_to_wireSlotBag {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {U : LLBC.Loan → Option Nat} (m : SlotValMap ctx)
    (σ : SymId) (ty : SymTy) :
    ∀ R : List RegionVar,
      ([∗list] r ∈ R, match ty.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
        | none => iprop(emp)) ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (R.filterMap fun r => (ty.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m
  | [] => by simp only [List.filterMap_nil, WireSlotBag_nil]; iintro _; itrivial
  | r :: rs => by
    simp only [List.filterMap_cons]
    have hcons : ([∗list] x ∈ r :: rs, match ty.giveBackSlotTy? [x] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ x) τ_s m
          | none => iprop(emp)) ⊢@{IProp GF}
        (match ty.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
          | none => iprop(emp)) ∗
        ([∗list] x ∈ rs, match ty.giveBackSlotTy? [x] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ x) τ_s m
          | none => iprop(emp)) :=
      (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x =>
        match ty.giveBackSlotTy? [x] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ x) τ_s m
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

/-- Extract `outSymsSlotBag` + per-entry `WireSlotBag`s over `absProjOutKeysOfEntry`
    directly from `InterpAbsOutEntries` along `ReleaseAbsEntriesSyms` (`[P1-1]`, non-vacuous!). -/
theorem InterpAbsOutEntries_to_outSyms_and_projLinks {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {m : SlotValMap ctx} {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω es outSyms projLinks Ω')
    (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs ⊢@{IProp GF}
      outSymsSlotBag env ctx bridge L γt slotRes U m outSyms ∗
      ([∗list] e ∈ es, WireSlotBag env ctx bridge L γt slotRes U (absProjOutKeysOfEntry e) m) := by
  induction hrel generalizing fs with
  | nil _ =>
    unfold outSymsSlotBag
    iintro _; isplitl []
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | @borrowShr _ _ ℓ ty es' _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨_, Htl⟩
      icases ih $$ Htl with ⟨Hout, Hproj⟩
      isplitl [Hout]; · iexact Hout
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hproj]; · simp [absProjOutKeysOfEntry]; itrivial
      · iexact Hproj
  | @borrowMut _ _ ℓ _ ty _ _ _ _ σ hty _ _ _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Hout, Hproj⟩
      isplitl [Hhd Hout]
      · unfold outSymsSlotBag
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)
          (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
            SlotResEntry env ctx bridge L γt slotRes U (.loan p.1) p.2.2 m)).mpr
        isplitl [Hhd]
        · irevert Hhd; dsimp only [InterpAbsOutEntry]; rw [hty]; iintro Hhd; iexact Hhd
        · iexact Hout
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitr [Hproj]; · simp [absProjOutKeysOfEntry]; itrivial
        · iexact Hproj
  | projBorrows _ _ _ _ _ _ _ ih
  | symProjBorrow _ _ _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases ih $$ Htl with ⟨Hout, Hproj⟩
      isplitl [Hout]; · iexact Hout
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hhd]
      · irevert Hhd; dsimp only [InterpAbsOutEntry, absProjOutKeysOfEntry]; iintro Hhd
        iapply (ovs_absOutEntry_projRegs_to_wireSlotBag env ctx bridge L γt slotRes m _ _ _)
        iexact Hhd
      · iexact Hproj

/-- Backward-compatible `outSymsSlotBag` + `es.flatMap absProjOutKeysOfEntry` extractor. -/
theorem InterpAbsOutEntries_to_outSymsSlotBag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {m : SlotValMap ctx} {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω es outSyms projLinks Ω')
    (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m es fs ⊢@{IProp GF}
      outSymsSlotBag env ctx bridge L γt slotRes U m outSyms ∗
        WireSlotBag env ctx bridge L γt slotRes U (es.flatMap absProjOutKeysOfEntry) m := by
  induction hrel generalizing fs with
  | nil _ =>
    unfold outSymsSlotBag
    iintro _; isplitl []
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    · simp only [List.flatMap_nil, WireSlotBag_nil]; itrivial
  | @borrowShr _ _ ℓ ty es' _ _ _ _ _ ih =>
    cases fs with
    | nil => unfold InterpAbsOutEntries; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsOutEntries_cons ..).1.trans ?_
      iintro ⟨_, Htl⟩
      simp only [List.flatMap_cons, absProjOutKeysOfEntry, List.nil_append]
      iapply ih; iexact Htl
  | @borrowMut _ _ ℓ _ ty _ _ _ _ σ hty _ _ _ _ _ _ _ ih =>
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
            SlotResEntry env ctx bridge L γt slotRes U (.loan p.1) p.2.2 m)).mpr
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

/-- `bindReleasedMutSyms?` succeeds whenever `outSymsSlotBag` holds on `m`, returning updated `Γ'`
    (zero `SlotValMap` mutation!) plus linear `LoanMutSlotPayload` for every `(ℓ, σ, ty) ∈ outSyms`. -/
theorem bindReleasedMutSyms?_some_of_outSymsSlotBag {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {m : SlotValMap ctx} :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) (Γ : SymValEnv ctx),
      (outSyms.map (fun p => p.2.1)).Nodup →
      outSymsSlotBag env ctx bridge L γt slotRes U m outSyms ⊢@{IProp GF}
        ∃ Γ' : SymValEnv ctx,
          ⌜bindReleasedMutSyms? ctx m Γ outSyms = some Γ' ∧
            Γ'.stat = Γ.stat ∧
            (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ σ τ)⌝ ∗
          ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
            ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
            LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1)
  | [], Γ, _ => by
    iintro _; iexists Γ
    isplitr
    · ipureintro; exact ⟨rfl, rfl, fun _ _ _ => rfl⟩
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | (ℓ, σ, ty) :: rest, Γ, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hcons : outSymsSlotBag env ctx bridge L γt slotRes U m ((ℓ, σ, ty) :: rest) ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m ∗
          outSymsSlotBag env ctx bridge L γt slotRes U m rest :=
      (BigSepL.bigSepL_cons (PROP := IProp GF)
        (Φ := fun _ (p : LLBC.Loan × SymId × SymTy) =>
          SlotResEntry env ctx bridge L γt slotRes U (.loan p.1) p.2.2 m)).1
    refine hcons.trans ?_
    iintro ⟨Hhd, Htl⟩
    irevert Hhd; unfold SlotResEntry; iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
    have htl_entails := bindReleasedMutSyms?_some_of_outSymsSlotBag
      (env := env) (ctx := ctx) (bridge := bridge) (L := L) (γt := γt)
      (slotRes := slotRes) (U := U) (m := m) rest (Γ.insert σ ty a) hnd.2
    icases htl_entails $$ Htl with ⟨%Γ', %⟨hb_tl, hstat_tl, hpres_tl⟩, Hlist_tl⟩
    iexists Γ'
    isplitr
    · ipureintro
      refine ⟨?_, hstat_tl, ?_⟩
      · simp only [bindReleasedMutSyms?, hg]; exact hb_tl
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
            LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1))).mpr
      isplitl [Hpay]
      · iexists a
        isplitr
        · ipureintro
          refine ⟨?_, hrel⟩
          rw [hpres_tl σ ty (fun q hq heq => hnd.1 (by simp only [List.mem_map]; exact ⟨q, hq, heq⟩))]
          simp [SymValEnv.insert]
        · iexact Hpay
      · iexact Hlist_tl

/-- Combined corollary for `execEndAbsBack`: directly discharges `bindReleasedMutSyms?` while
    handing back linear `LoanMutSlotPayload`s and per-entry `WireSlotBag`s over `absProjOutKeysOfEntry` (`[P1-1]`). -/
theorem InterpAbsOutEntries_to_bindReleasedMutSyms? {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {Γ_t : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {m : SlotValMap ctx} (Γ : SymValEnv ctx) {allowNested : Bool} {aid : AbsId} {Ω Ω' : SymState}
    {es : List AbsProjEntry} {outSyms : List (LLBC.Loan × SymId × SymTy)}
    {projLinks : List (AbsId × SymId × List RegionVar)}
    (hrel : ReleaseAbsEntriesSyms allowNested aid Ω es outSyms projLinks Ω')
    (hnd : (outSyms.map (fun p => p.2.1)).Nodup) (fs : List AbsEntryFrac) :
    InterpAbsOutEntries env ctx bridge L Γ_t Γ_symB S γt slotRes U m es fs ⊢@{IProp GF}
      ∃ Γ' : SymValEnv ctx,
        ⌜bindReleasedMutSyms? ctx m Γ outSyms = some Γ' ∧
          Γ'.stat = Γ.stat ∧
          (∀ σ τ, (∀ p ∈ outSyms, p.2.1 ≠ σ) → Γ' σ τ = Γ σ τ)⌝ ∗
        ([∗list] p ∈ outSyms, ∃ a_l1 : ctx.carrier p.2.2,
          ⌜Γ' p.2.1 p.2.2 = some a_l1 ∧ SlotCarrierBridgeRel env ctx bridge p.2.2 a_l1⌝ ∗
          LoanMutSlotPayload env ctx bridge L γt slotRes U (.loan p.1) p.2.2 a_l1) ∗
        ([∗list] e ∈ es, WireSlotBag env ctx bridge L γt slotRes U (absProjOutKeysOfEntry e) m) := by
  refine (InterpAbsOutEntries_to_outSyms_and_projLinks hrel fs).trans ?_
  iintro ⟨Hout, Hproj⟩
  icases (bindReleasedMutSyms?_some_of_outSymsSlotBag outSyms Γ hnd) $$ Hout with ⟨%Γ', %hp, Hlist⟩
  iexists Γ'; isplitr; · ipureintro; exact hp
  iframe Hlist Hproj

/-- Paired `WireSlotBag` resource packaging ordered `(keys, slots)` tuples ready for
    `readSlotKeysRightProd?`. -/
noncomputable def TypedOutTupleRes {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat := fun _ => none)
    (keys : List BackSlotKey) (slots : List SymTy) (m : SlotValMap ctx) : IProp GF :=
  iprop(⌜keys.length = slots.length⌝ ∗ WireSlotBag env ctx bridge L γt slotRes U (keys.zip slots) m)

theorem TypedOutTupleRes_to_readSlotKeysRightProd? {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat}
    {keys : List BackSlotKey} {slots : List SymTy} {m : SlotValMap ctx} :
    TypedOutTupleRes env ctx bridge L γt slotRes U keys slots m ⊢@{IProp GF}
      ⌜∃ a_out : rightProdType (slots.map ctx.carrier),
        readSlotKeysRightProd? ctx m keys slots = some a_out⌝ ∗
      WireSlotBag env ctx bridge L γt slotRes U (keys.zip slots) m := by
  unfold TypedOutTupleRes
  iintro ⟨%hlen, Hbag⟩
  ihave %hkeys := WireSlotBag_to_hasKeys $$ Hbag
  isplitr
  · ipureintro; exact readSlotKeysRightProd?_of_hasKeys m keys slots hlen hkeys
  · iexact Hbag

end AbsSlotResources


end Aeneas.IrisWP
