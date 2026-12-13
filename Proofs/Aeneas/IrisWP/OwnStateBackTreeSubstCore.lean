/-
  Wave-3A 7-Constructor `BackTree` Loan Substitution Core (`OwnStateBackTreeSubstCore`):
  pure `swapLoan` key/tree/plan/unblocked metadata preservation and `L₁`/`L₂` loan congruence.
-/
import Proofs.Aeneas.IrisWP.OwnStateBackTreeRun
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

section BackTreeLoanSubstCore

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Involutive loan-key permutation on `BackSlotKey` matching `SlotValMap.swapLoan`. -/
def swapSlotKey (ℓ_new ℓ_old : LLBC.Loan) : BackSlotKey → BackSlotKey
  | .loan ℓ => .loan (if ℓ == ℓ_new then ℓ_old else if ℓ == ℓ_old then ℓ_new else ℓ)
  | .loanInner ℓ r =>
    .loanInner (if ℓ == ℓ_new then ℓ_old else if ℓ == ℓ_old then ℓ_new else ℓ) r
  | k => k

/-- Paired loan-key permutation on `(BackSlotKey, SymTy)`. -/
def swapSlotPair (ℓ_new ℓ_old : LLBC.Loan) (p : BackSlotKey × SymTy) : BackSlotKey × SymTy :=
  (swapSlotKey ℓ_new ℓ_old p.1, p.2)

/-- Coercion-triple loan-key permutation for `scopedPreWrap`. -/
def swapCoercion (ℓ_new ℓ_old : LLBC.Loan) (c : BackSlotKey × SymTy × SymTy) :
    BackSlotKey × SymTy × SymTy :=
  (swapSlotKey ℓ_new ℓ_old c.1, c.2)

/-- Bypass signature permutation under `swapSlotKey ℓ_new ℓ_old`. -/
def swapBypassSig (ℓ_new ℓ_old : LLBC.Loan) (b : BypassSig) : BypassSig :=
  b.map (swapSlotKey ℓ_new ℓ_old) (swapSlotPair ℓ_new ℓ_old)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapSlotKey_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackSlotKey) :
    swapSlotKey ℓ₁ ℓ₂ (swapSlotKey ℓ₁ ℓ₂ k) = k := by
  cases k with
  | loan ℓ =>
    dsimp only [swapSlotKey]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; by_cases h2 : ℓ = ℓ₂ <;> simp [h2]
    · by_cases h2 : ℓ = ℓ₂ <;> simp [h1, h2]
  | loanInner ℓ r =>
    dsimp only [swapSlotKey]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; by_cases h2 : ℓ = ℓ₂ <;> simp [h2]
    · by_cases h2 : ℓ = ℓ₂ <;> simp [h1, h2]
  | proj _ _ | callWire _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapSlotPair_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (p : BackSlotKey × SymTy) :
    swapSlotPair ℓ₁ ℓ₂ (swapSlotPair ℓ₁ ℓ₂ p) = p := by
  cases p; simp [swapSlotPair, swapSlotKey_involutive]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapCoercion_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (c : BackSlotKey × SymTy × SymTy) :
    swapCoercion ℓ₁ ℓ₂ (swapCoercion ℓ₁ ℓ₂ c) = c := by
  cases c; simp [swapCoercion, swapSlotKey_involutive]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapBypassSig_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (b : BypassSig) :
    swapBypassSig ℓ₁ ℓ₂ (swapBypassSig ℓ₁ ℓ₂ b) = b := by
  cases b with
  | mk fs ops ps =>
    simp only [swapBypassSig, BypassSig.map, List.map_map, Function.comp_def,
      swapSlotKey_involutive, swapSlotPair_involutive, List.map_id']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapSlotKey_inj (ℓ₁ ℓ₂ : LLBC.Loan) : Function.Injective (swapSlotKey ℓ₁ ℓ₂) := by
  intro a b h
  have := congrArg (swapSlotKey ℓ₁ ℓ₂) h
  simpa only [swapSlotKey_involutive] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapSlotPair_inj (ℓ₁ ℓ₂ : LLBC.Loan) : Function.Injective (swapSlotPair ℓ₁ ℓ₂) := by
  intro a b h
  have := congrArg (swapSlotPair ℓ₁ ℓ₂) h
  simpa only [swapSlotPair_involutive] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapCoercion_inj (ℓ₁ ℓ₂ : LLBC.Loan) : Function.Injective (swapCoercion ℓ₁ ℓ₂) := by
  intro a b h
  have := congrArg (swapCoercion ℓ₁ ℓ₂) h
  simpa only [swapCoercion_involutive] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapBypassSig_inj (ℓ₁ ℓ₂ : LLBC.Loan) : Function.Injective (swapBypassSig ℓ₁ ℓ₂) := by
  intro a b h
  have := congrArg (swapBypassSig ℓ₁ ℓ₂) h
  simpa only [swapBypassSig_involutive] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem slotValMap_swapLoan_apply {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (k : BackSlotKey) :
    (m.swapLoan ℓ₁ ℓ₂) k = m (swapSlotKey ℓ₁ ℓ₂ k) := by
  cases k with
  | loan ℓ =>
    dsimp only [SlotValMap.swapLoan, swapSlotKey]
    by_cases h1 : ℓ = ℓ₁
    · rw [h1]; simp
    · by_cases h2 : ℓ = ℓ₂
      · have hne : ℓ₂ ≠ ℓ₁ := by rw [← h2]; exact h1
        rw [h2]; simp [beq_false_of_ne hne]
      · simp [h1, h2]
  | loanInner ℓ r =>
    dsimp only [SlotValMap.swapLoan, swapSlotKey]
    by_cases h1 : ℓ = ℓ₁
    · rw [h1]; simp
    · by_cases h2 : ℓ = ℓ₂
      · have hne : ℓ₂ ≠ ℓ₁ := by rw [← h2]; exact h1
        rw [h2]; simp [beq_false_of_ne hne]
      · simp [h1, h2]
  | proj _ _ | callWire _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem slotValMap_swapLoan_involutive {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) : (m.swapLoan ℓ₁ ℓ₂).swapLoan ℓ₁ ℓ₂ = m := by
  funext k; rw [slotValMap_swapLoan_apply, slotValMap_swapLoan_apply, swapSlotKey_involutive]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem slotValMap_renameLoan_apply {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ℓ_new ℓ_old : LLBC.Loan} (hne : ℓ_new ≠ ℓ_old) (m : SlotValMap ctx) (k : BackSlotKey)
    (hk1 : k ≠ .loan ℓ_new) (hk2 : ∀ r, k ≠ .loanInner ℓ_new r) :
    (m.renameLoan ℓ_new ℓ_old) (swapSlotKey ℓ_new ℓ_old k) = m k := by
  cases k with
  | loan ℓ =>
    have hne1 : ℓ ≠ ℓ_new := fun he => hk1 (he ▸ rfl)
    dsimp only [swapSlotKey, SlotValMap.renameLoan]
    rw [beq_false_of_ne hne, beq_false_of_ne hne1]
    by_cases h2 : ℓ = ℓ_old
    · subst h2; simp
    · simp [beq_false_of_ne h2, beq_false_of_ne hne1]
  | loanInner ℓ r =>
    have hne1 : ℓ ≠ ℓ_new := fun he => hk2 r (he ▸ rfl)
    dsimp only [swapSlotKey, SlotValMap.renameLoan]
    rw [beq_false_of_ne hne, beq_false_of_ne hne1]
    by_cases h2 : ℓ = ℓ_old
    · subst h2; simp
    · simp [beq_false_of_ne h2, beq_false_of_ne hne1]
  | _ => simp [SlotValMap.renameLoan, swapSlotKey, beq_false_of_ne hne]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem slotValMap_renameLoan_eq_swapLoan {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {ℓ_new ℓ_old : LLBC.Loan} (m : SlotValMap ctx)
    (h1 : m (.loan ℓ_new) = none) (h2 : ∀ r, m (.loanInner ℓ_new r) = none) :
    m.renameLoan ℓ_new ℓ_old = m.swapLoan ℓ_new ℓ_old := by
  by_cases heq : ℓ_new = ℓ_old
  · subst heq; funext k; cases k with
    | loan ℓ => dsimp only [SlotValMap.renameLoan, SlotValMap.swapLoan]; by_cases hl : ℓ = ℓ_new <;> simp [hl]
    | loanInner ℓ r => dsimp only [SlotValMap.renameLoan, SlotValMap.swapLoan]; by_cases hl : ℓ = ℓ_new <;> simp [hl]
    | proj _ _ | callWire _ _ _ => simp [SlotValMap.renameLoan, SlotValMap.swapLoan]
  · funext k; cases k with
    | loan ℓ =>
      dsimp only [SlotValMap.renameLoan, SlotValMap.swapLoan]
      rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h_new : ℓ = ℓ_new
      · subst h_new; simp
      · by_cases h_old : ℓ = ℓ_old
        · subst h_old; simp [beq_false_of_ne h_new, h1]
        · simp [beq_false_of_ne h_new, beq_false_of_ne h_old]
    | loanInner ℓ r =>
      dsimp only [SlotValMap.renameLoan, SlotValMap.swapLoan]
      rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h_new : ℓ = ℓ_new
      · subst h_new; simp
      · by_cases h_old : ℓ = ℓ_old
        · subst h_old; simp [beq_false_of_ne h_new, h2 r]
        · simp [beq_false_of_ne h_new, beq_false_of_ne h_old]
    | proj _ _ | callWire _ _ _ => simp [SlotValMap.renameLoan, SlotValMap.swapLoan, beq_false_of_ne heq]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_count_map_swap_gen {α : Type} [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (xs : List α) (q : α) :
    (xs.map f).count q = xs.count (f q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hiff : (f x == q) = (x == f q) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
    simp only [List.map_cons, List.count_cons, hiff, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_contains_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).contains (f x) = xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, hy, hfy⟩ => (hinj hfy) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem nodup_map_inj_iff {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ xs : List α, (xs.map f).Nodup ↔ xs.Nodup
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.nodup_cons, nodup_map_inj_iff hinj xs]
    constructor
    · rintro ⟨hn, hnd⟩; exact ⟨fun hm => hn (List.mem_map.mpr ⟨x, hm, rfl⟩), hnd⟩
    · rintro ⟨hn, hnd⟩
      exact ⟨fun hm => by rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩; exact hn ((hinj hyx) ▸ hy), hnd⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem removeSlotKey?_map_opt {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (hinj : Function.Injective f) (x : BackSlotKey × SymTy) :
    ∀ pool : List (BackSlotKey × SymTy),
      removeSlotKey? (f x) (pool.map f) = (removeSlotKey? x pool).map (List.map f)
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, removeSlotKey?]
    have hbeq : (f x == f y) = (x == y) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => hinj h, fun h => congrArg f h⟩
    rw [hbeq]
    cases x == y
    · simp only [Bool.false_eq_true, ↓reduceIte, removeSlotKey?_map_opt hinj x ys]
      cases removeSlotKey? x ys <;> rfl
    · rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem removeSlotKeys?_map_opt {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (hinj : Function.Injective f) :
    ∀ (sub pool : List (BackSlotKey × SymTy)),
      removeSlotKeys? (sub.map f) (pool.map f) = (removeSlotKeys? sub pool).map (List.map f)
  | [], _ => rfl
  | x :: xs, pool => by
    simp only [List.map_cons, removeSlotKeys?, removeSlotKey?_map_opt hinj x pool]
    cases removeSlotKey? x pool with
    | none => rfl
    | some mid => exact removeSlotKeys?_map_opt hinj xs mid

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem removeSlotKeys?_getD_map {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (hinj : Function.Injective f) (sub pool : List (BackSlotKey × SymTy)) :
    (removeSlotKeys? (sub.map f) (pool.map f)).getD (pool.map f) =
      ((removeSlotKeys? sub pool).getD pool).map f := by
  rw [removeSlotKeys?_map_opt hinj sub pool]
  cases removeSlotKeys? sub pool <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.map_comp (f g : BackSlotKey × SymTy → BackSlotKey × SymTy) :
    ∀ k : BackKeyTree, (k.map f).map g = k.map (fun x => g (f x))
  | .leaf ks => by simp [BackKeyTree.map, List.map_map, Function.comp_def]
  | .compose k₁ k₂ => by simp [BackKeyTree.map, BackKeyTree.map_comp f g k₁, BackKeyTree.map_comp f g k₂]
  | .seq k₁ k₂ => by simp [BackKeyTree.map, BackKeyTree.map_comp f g k₁, BackKeyTree.map_comp f g k₂]
  | .preWrap c k k' => by simp [BackKeyTree.map, BackKeyTree.map_comp f g k, BackKeyTree.map_comp f g k']
  | .postWrap c k k' => by simp [BackKeyTree.map, BackKeyTree.map_comp f g k, BackKeyTree.map_comp f g k']
  | .scopedPreWrap k k' => by simp [BackKeyTree.map, BackKeyTree.map_comp f g k, BackKeyTree.map_comp f g k']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.map_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (k : BackKeyTree) :
    (k.map (swapSlotPair ℓ₁ ℓ₂)).map (swapSlotPair ℓ₁ ℓ₂) = k := by
  rw [BackKeyTree.map_comp]
  induction k with
  | leaf ks => simp [BackKeyTree.map, swapSlotPair_involutive]
  | compose _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | preWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | postWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | scopedPreWrap _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_map_eq_self_local {α : Type} (f : α → α) :
    ∀ l : List α, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by simp [h x (.head _), list_map_eq_self_local f xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem list_filter_map_count_add {α β : Type} [DecidableEq β] (P : α → Bool) (f : α → β) :
    ∀ (l : List α) (q : β),
      ((l.filter P).map f ++ (l.filter (fun x => !P x)).map f).count q = (l.map f).count q
  | [], _ => rfl
  | a :: t, q => by
    have ih := list_filter_map_count_add P f t q
    simp only [List.count_append] at ih
    by_cases hp : P a = true
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.count_append, List.count_cons]; omega
    · have hpf : P a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
        List.map_cons, List.count_append, List.count_cons]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapBypassSig_doneKeys (ℓ₁ ℓ₂ : LLBC.Loan) (b : BypassSig) :
    (swapBypassSig ℓ₁ ℓ₂ b).doneKeys = b.doneKeys.map (swapSlotKey ℓ₁ ℓ₂) := by
  simp [swapBypassSig, BypassSig.map, BypassSig.doneKeys, List.map_append, List.map_map,
    Function.comp_def, swapSlotPair]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem swapBypassSig_guardKeys (ℓ₁ ℓ₂ : LLBC.Loan) (b : BypassSig) :
    (swapBypassSig ℓ₁ ℓ₂ b).guardKeys = b.guardKeys.map (swapSlotKey ℓ₁ ℓ₂) := by
  simp [swapBypassSig, BypassSig.map, BypassSig.guardKeys, List.map_append, List.map_map,
    Function.comp_def, swapSlotPair]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem flatMap_guardKeys_swapBypassSig (ℓ₁ ℓ₂ : LLBC.Loan) (xs : List BypassSig) :
    (xs.map (swapBypassSig ℓ₁ ℓ₂)).flatMap BypassSig.guardKeys =
      (xs.flatMap BypassSig.guardKeys).map (swapSlotKey ℓ₁ ℓ₂) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, swapBypassSig_guardKeys, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bwdCoerce_swapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (cs : List (BackSlotKey × SymTy × SymTy))
    (p : BackSlotKey × SymTy) :
    bwdCoerce (cs.map (swapCoercion ℓ₁ ℓ₂)) (swapSlotPair ℓ₁ ℓ₂ p) =
      swapSlotPair ℓ₁ ℓ₂ (bwdCoerce cs p) := by
  simp only [bwdCoerce, List.find?_map]
  have hpred : (fun c : BackSlotKey × SymTy × SymTy =>
        ((swapSlotPair ℓ₁ ℓ₂ p).1 == (swapCoercion ℓ₁ ℓ₂ c).1) &&
        ((swapSlotPair ℓ₁ ℓ₂ p).2 == (swapCoercion ℓ₁ ℓ₂ c).2.2)) =
      (fun c => (p.1 == c.1) && (p.2 == c.2.2)) := by
    funext c
    have h1 : ((swapSlotPair ℓ₁ ℓ₂ p).1 == (swapCoercion ℓ₁ ℓ₂ c).1) = (p.1 == c.1) := by
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
      exact ⟨fun h => swapSlotKey_inj ℓ₁ ℓ₂ h, fun h => congrArg (swapSlotKey ℓ₁ ℓ₂) h⟩
    simp only [swapSlotPair, swapCoercion] at h1 ⊢; rw [h1]
  have hfind : List.find? ((fun c : BackSlotKey × SymTy × SymTy =>
        (swapSlotPair ℓ₁ ℓ₂ p).1 == c.1 && (swapSlotPair ℓ₁ ℓ₂ p).2 == c.2.2) ∘
        swapCoercion ℓ₁ ℓ₂) cs =
      List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.2)) cs :=
    congrArg (fun f => List.find? f cs) hpred
  rw [hfind]; cases List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.2)) cs <;> rfl

section SlotSwapAndUsedLoans

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

theorem slotResEntry_swapLoan
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (k : BackSlotKey) (τ : SymTy) (m : SlotValMap ctx)
    (hk1 : k ≠ .loan ℓ_new) :
    let slotRes' : SlotResMap ctx GF := fun k' τ' a => slotRes (swapSlotKey ℓ_new ℓ_old k') τ' a
    SlotResEntry env ctx bridge L γt slotRes k τ (m.swapLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      SlotResEntry env ctx bridge L' γt slotRes' (swapSlotKey ℓ_new ℓ_old k) τ m := by
  intro slotRes'
  have hm : (m.swapLoan ℓ_new ℓ_old).getTyped? k τ = m.getTyped? (swapSlotKey ℓ_new ℓ_old k) τ := by
    unfold SlotValMap.getTyped?; rw [slotValMap_swapLoan_apply]
  have hpay : ∀ a, LoanMutSlotPayload env ctx bridge L γt slotRes k τ a =
      LoanMutSlotPayload env ctx bridge L' γt slotRes' (swapSlotKey ℓ_new ℓ_old k) τ a := fun a => by
    cases k with
    | loan ℓ =>
      have hne1 : ℓ ≠ ℓ_new := fun he => hk1 (he ▸ rfl)
      dsimp only [LoanMutSlotPayload, swapSlotKey]
      rw [beq_false_of_ne hne1]
      by_cases h2 : ℓ = ℓ_old
      · subst h2
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
        have hsr : slotRes' (.loan ℓ_new) τ a = slotRes (.loan ℓ) τ a := by
          dsimp only [slotRes', swapSlotKey]; simp
        rw [hL_new, hsr]
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte, hL_ne ℓ hne1]
        have hsr : slotRes' (.loan ℓ) τ a = slotRes (.loan ℓ) τ a := by
          dsimp only [slotRes', swapSlotKey]; simp [beq_false_of_ne hne1, beq_false_of_ne h2]
        rw [hsr]
    | proj σ ρ => dsimp only [LoanMutSlotPayload, slotRes', swapSlotKey]
    | loanInner ℓ ρ =>
      dsimp only [LoanMutSlotPayload, swapSlotKey, slotRes']
      by_cases h1 : ℓ = ℓ_new
      · rw [h1]; by_cases h12 : ℓ_old = ℓ_new <;> simp [h12]
      · by_cases h2 : ℓ = ℓ_old
        · have hne : ℓ_old ≠ ℓ_new := by rw [← h2]; exact h1
          rw [h2]; simp [beq_false_of_ne hne]
        · simp [h1, h2]
    | callWire aid tag idx => dsimp only [LoanMutSlotPayload, slotRes', swapSlotKey]
  unfold SlotResEntry; rw [hm]
  isplit <;> iintro ⟨%a, %hp, Hp⟩ <;> iexists a <;> isplitr
  · ipureintro; exact hp
  · rw [← hpay a]; iexact Hp
  · ipureintro; exact hp
  · rw [hpay a]; iexact Hp

theorem wireSlotBag_swapLoan_iff
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (m : SlotValMap ctx) (ks : List (BackSlotKey × SymTy))
    (hfr : ∀ p ∈ ks, p.1 ≠ .loan ℓ_new) :
    let slotRes' : SlotResMap ctx GF := fun k' τ' a => slotRes (swapSlotKey ℓ_new ℓ_old k') τ' a
    WireSlotBag env ctx bridge L γt slotRes ks (m.swapLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L' γt slotRes' (ks.map (swapSlotPair ℓ_new ℓ_old)) m := by
  intro slotRes'
  induction ks with
  | nil => simp [WireSlotBag_nil]
  | cons p ps ih =>
    simp only [List.map_cons]
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ps (m.swapLoan ℓ_new ℓ_old)).trans ?_
    refine .trans ?_
      (WireSlotBag_cons env ctx bridge L' γt slotRes' (swapSlotPair ℓ_new ℓ_old p)
        (ps.map (swapSlotPair ℓ_new ℓ_old)) m).symm
    exact BI.sep_congr
      (slotResEntry_swapLoan env ctx bridge γt slotRes hL_new hL_ne p.1 p.2 m (hfr p (.head _)))
      (ih fun q hq => hfr q (.tail _ hq))

theorem wireSlotBag_swapLoan_rename
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    {ℓ_new ℓ_old : LLBC.Loan} (hne : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (m : SlotValMap ctx) (ks : List (BackSlotKey × SymTy))
    (hfresh : ∀ p ∈ ks, p.1 ≠ .loan ℓ_new ∧ ∀ r, p.1 ≠ .loanInner ℓ_new r) :
    let slotRes' : SlotResMap ctx GF := fun k' τ' a => slotRes (swapSlotKey ℓ_new ℓ_old k') τ' a
    WireSlotBag env ctx bridge L γt slotRes ks m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L' γt slotRes'
        (ks.map (swapSlotPair ℓ_new ℓ_old)) (m.renameLoan ℓ_new ℓ_old) := by
  intro slotRes'
  induction ks with
  | nil => simp [WireSlotBag_nil]
  | cons p ps ih =>
    simp only [List.map_cons]
    refine (WireSlotBag_cons env ctx bridge L γt slotRes p ps m).1.trans ?_
    refine .trans ?_ (WireSlotBag_cons env ctx bridge L' γt slotRes'
      (swapSlotPair ℓ_new ℓ_old p) (ps.map (swapSlotPair ℓ_new ℓ_old)) (m.renameLoan ℓ_new ℓ_old)).2
    have hfp := hfresh p (.head _)
    have hm_eq : (m.renameLoan ℓ_new ℓ_old).swapLoan ℓ_new ℓ_old p.1 = m p.1 := by
      rw [slotValMap_swapLoan_apply]; exact slotValMap_renameLoan_apply hne m p.1 hfp.1 hfp.2
    have hhd := (slotResEntry_swapLoan env ctx bridge γt slotRes hL_new hL_ne p.1 p.2
      (m.renameLoan ℓ_new ℓ_old) hfp.1).1
    have hgt : ((m.renameLoan ℓ_new ℓ_old).swapLoan ℓ_new ℓ_old).getTyped? p.1 p.2 = m.getTyped? p.1 p.2 := by
      unfold SlotValMap.getTyped?; rw [hm_eq]
    have hhd' : SlotResEntry env ctx bridge L γt slotRes p.1 p.2 m ⊢@{IProp GF}
        SlotResEntry env ctx bridge L' γt slotRes' (swapSlotKey ℓ_new ℓ_old p.1) p.2
          (m.renameLoan ℓ_new ℓ_old) := by
      refine .trans ?_ hhd
      unfold SlotResEntry; rw [hgt]
    exact BI.sep_mono hhd' (ih fun q hq => hfresh q (.tail _ hq))

/-- Collect all `.loan ℓ` identifiers owned/referenced inside a 7-constructor `BackTree`
    (excluding external peer bypass requirements `peerFired`/`peerInKeys`). -/
def BackTree.usedLoans : BackTree ctx GF → List LLBC.Loan
  | .leaf u =>
    (u.inKeys.map Prod.fst ++ u.outKeys.map Prod.fst ++ u.internalKeys ++ u.firedSet).filterMap
      fun | .loan ℓ => some ℓ | _ => none
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.usedLoans ++ t₂.usedLoans
  | .preWrap _ preNewIn preOldIn preFired preInternal t =>
    (preInternal ++ preFired ++ preOldIn.map Prod.fst ++ preNewIn.map Prod.fst).filterMap
      (fun | .loan ℓ => some ℓ | _ => none) ++ t.usedLoans
  | .postWrap t _ postOldOut postNewOut postOverwrite postInternal =>
    (postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst).filterMap
      (fun | .loan ℓ => some ℓ | _ => none) ++ t.usedLoans
  | .scopedPreWrap _ coercions t =>
    ((coercions.map Prod.fst).filterMap fun | .loan ℓ => some ℓ | _ => none) ++ t.usedLoans
  | .bypass _ _ internalKeys =>
    internalKeys.filterMap fun | .loan ℓ => some ℓ | _ => none

omit [LLBCBaseGS GF] in
theorem BackTree.allOutKeys_sub_writtenKeys :
    ∀ (t : BackTree ctx GF) {q : BackSlotKey × SymTy}, q ∈ t.allOutKeys → q.1 ∈ t.writtenKeys
  | .leaf u, q, hq =>
    List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  | .compose t₁ t₂, q, hq | .seq t₁ t₂, q, hq => by
    simp only [BackTree.allOutKeys, List.mem_append] at hq
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hq.imp (BackTree.allOutKeys_sub_writtenKeys t₁) (BackTree.allOutKeys_sub_writtenKeys t₂)
  | .preWrap _ _ _ _ _ t, q, hq => by
    simp only [BackTree.allOutKeys] at hq
    simp only [BackTree.writtenKeys, List.mem_append]
    exact Or.inr (BackTree.allOutKeys_sub_writtenKeys t hq)
  | .postWrap t _ postOldOut postNewOut _ _, q, hq => by
    simp only [BackTree.allOutKeys, List.mem_append] at hq
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hq with hrm | hnew
    · cases hrm? : removeSlotKeys? postOldOut t.allOutKeys with
      | none =>
        simp only [hrm?, Option.getD_none] at hrm
        exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.allOutKeys_sub_writtenKeys t hrm))))
      | some rest =>
        simp only [hrm?, Option.getD_some] at hrm
        have hq' : q ∈ t.allOutKeys := removeSlotKeys?_mem hrm? q hrm
        exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.allOutKeys_sub_writtenKeys t hq'))))
    · exact Or.inr (List.mem_map.mpr ⟨q, hnew, rfl⟩)
  | .scopedPreWrap _ _ t, q, hq => BackTree.allOutKeys_sub_writtenKeys t hq
  | .bypass _ _ _, _, hq => by cases hq
where
  removeSlotKeys?_mem :
      ∀ {sub pool rest : List (BackSlotKey × SymTy)},
        removeSlotKeys? sub pool = some rest → ∀ q ∈ rest, q ∈ pool
    | [], _, _, h, q, hq => by simp at h; subst h; exact hq
    | x :: xs, pool, rest, h, q, hq => by
      simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
      rcases h with ⟨mid, hm1, hm2⟩
      exact (removeSlotKey?_mem hm1).2 q (removeSlotKeys?_mem hm2 q hq)

omit [LLBCBaseGS GF] in
theorem BackTree.internalKeys_loan_mem_usedLoans :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey} {ℓ : LLBC.Loan},
      k ∈ t.internalKeys → k = .loan ℓ → ℓ ∈ t.usedLoans
  | .leaf _, k, ℓ, hk, hkl => by
    subst hkl; simp only [BackTree.usedLoans, List.mem_filterMap]
    exact ⟨.loan ℓ, List.mem_append_left _ (List.mem_append_right _ hk), rfl⟩
  | .compose t₁ t₂, k, ℓ, hk, hkl | .seq t₁ t₂, k, ℓ, hk, hkl => by
    simp only [BackTree.internalKeys, List.mem_append] at hk
    simp only [BackTree.usedLoans, List.mem_append]
    exact hk.imp (fun h => BackTree.internalKeys_loan_mem_usedLoans t₁ h hkl)
      (fun h => BackTree.internalKeys_loan_mem_usedLoans t₂ h hkl)
  | .preWrap _ _ preOldIn _ preInternal t, k, ℓ, hk, hkl => by
    simp only [BackTree.internalKeys, List.mem_append] at hk
    simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
    rcases hk with (h1 | h2) | h3
    · exact Or.inl ⟨k, Or.inl (Or.inl (Or.inl h1)), hkl ▸ rfl⟩
    · exact Or.inl ⟨k, Or.inl (Or.inr h2), hkl ▸ rfl⟩
    · exact Or.inr (BackTree.internalKeys_loan_mem_usedLoans t h3 hkl)
  | .postWrap t _ postOldOut _ _ postInternal, k, ℓ, hk, hkl => by
    simp only [BackTree.internalKeys, List.mem_append, List.mem_filter] at hk
    simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
    rcases hk with (h1 | h2) | h3
    · exact Or.inr (BackTree.internalKeys_loan_mem_usedLoans t h1 hkl)
    · exact Or.inl ⟨k, Or.inl (Or.inl (Or.inl h2)), hkl ▸ rfl⟩
    · exact Or.inl ⟨k, Or.inl (Or.inr h3.1), hkl ▸ rfl⟩
  | .scopedPreWrap _ _ t, k, ℓ, hk, hkl =>
    List.mem_append_right _ (BackTree.internalKeys_loan_mem_usedLoans t hk hkl)
  | .bypass _ _ _, k, ℓ, hk, hkl => by
    subst hkl; simp only [BackTree.usedLoans, List.mem_filterMap]
    exact ⟨.loan ℓ, hk, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem nodup_map_fst_eq {α β : Type} :
    ∀ {l : List (α × β)} {x y : α × β}, (l.map Prod.fst).Nodup → x ∈ l → y ∈ l → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | _ :: xs, x, y, hnd, hx, hy, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxs <;> rcases List.mem_cons.mp hy with rfl | hys
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hys, heq.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨x, hxs, heq⟩) hnd.1
    · exact nodup_map_fst_eq hnd.2 hxs hys heq

theorem InterpBackTreeInit_usedLoans_subset_need_or_written
    {L : LLBC.Loan → LLBC.Loan} {slotRes : SlotResMap ctx GF} (γt : LLBCThreadId)
    (t : BackTree ctx GF) (need : BackKeyTree) :
    InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need ⊢@{IProp GF}
      ⌜∀ ℓ ∈ t.usedLoans,
        (∃ p ∈ need.flatten, p.1 = .loan ℓ) ∨ (.loan ℓ) ∈ t.writtenKeys⌝ ∗
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need := by
  induction t generalizing need with
  | leaf u =>
    unfold InterpBackTreeInit
    iintro ⟨%rfl, Hheld, Hspec⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩
      have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
      subst hkl'
      simp only [List.mem_append, List.mem_map] at hk
      rcases hk with ((⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hki) | hkf
      · exact Or.inl ⟨p, hp, hpk⟩
      · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, hpk⟩))
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hki))
      · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hkf))
    · isplitr; · ipureintro; rfl
      iframe Hheld Hspec
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold InterpBackTreeInit
    iintro ⟨%n₁, %n₂, %⟨rfl, hd12, hd21, hbp12, hbp21⟩, H1, H2⟩
    icases ih₁ n₁ $$ H1 with ⟨%hl1, H1'⟩
    icases ih₂ n₂ $$ H2 with ⟨%hl2, H2'⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_append] at hℓ
      rcases hℓ with h1 | h2
      · rcases hl1 ℓ h1 with ⟨p, hp, hpk⟩ | hw1
        · exact Or.inl ⟨p, List.mem_append_left _ hp, hpk⟩
        · exact Or.inr (List.mem_append_left _ hw1)
      · rcases hl2 ℓ h2 with ⟨p, hp, hpk⟩ | hw2
        · exact Or.inl ⟨p, List.mem_append_right _ hp, hpk⟩
        · exact Or.inr (List.mem_append_right _ hw2)
    · iexists n₁, n₂; isplitr; · ipureintro; exact ⟨rfl, hd12, hd21, hbp12, hbp21⟩
      iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold InterpBackTreeInit
    iintro ⟨%n₁, %n₂, %⟨rfl, hd12, hd21, hbp12, hbp21, hn1o2, hi1o2⟩, H1, H2⟩
    icases ih₁ n₁ $$ H1 with ⟨%hl1, H1'⟩
    icases ih₂ n₂ $$ H2 with ⟨%hl2, H2'⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_append] at hℓ
      rcases hℓ with h1 | h2
      · rcases hl1 ℓ h1 with ⟨p, hp, hpk⟩ | hw1
        · exact Or.inl ⟨p, List.mem_append_left _ hp, hpk⟩
        · exact Or.inr (List.mem_append_left _ hw1)
      · rcases hl2 ℓ h2 with ⟨p, hp, hpk⟩ | hw2
        · exact Or.inl ⟨p, List.mem_append_right _ hp, hpk⟩
        · exact Or.inr (List.mem_append_right _ hw2)
    · iexists n₁, n₂; isplitr; · ipureintro; exact ⟨rfl, hd12, hd21, hbp12, hbp21, hn1o2, hi1o2⟩
      iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %⟨rfl, h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩, #Hconv, Ht⟩
    icases ih n_t $$ Ht with ⟨%hl, Ht'⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩ | ht
      · have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
        subst hkl'
        simp only [List.mem_map] at hk
        rcases hk with ((hi | hf) | ⟨p, hp, hpk⟩) | ⟨p, hp, hpk⟩
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hi)))
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hf)))
        · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ (hpk ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)))
        · have hc1 := h5 p hp; have hc2 := h6 p; have hc3 := h7 p
          have hpos : 0 < n_ext.flatten.count p := by
            have := List.count_pos_iff.mpr hp; omega
          exact Or.inl ⟨p, List.count_pos_iff.mp hpos, hpk⟩
      · rcases hl ℓ ht with ⟨p, hp, hpk⟩ | hw
        · have hc2 := h6 p; have hc3 := h7 p
          by_cases hpo : p ∈ preOldIn
          · exact Or.inr (List.mem_append_left _ (List.mem_append_right _
              (hpk ▸ List.mem_map.mpr ⟨p, hpo, rfl⟩)))
          · have ho0 : preOldIn.count p = 0 := List.count_eq_zero.mpr hpo
            have hpos : 0 < n_ext.flatten.count p := by
              have := List.count_pos_iff.mpr hp; omega
            exact Or.inl ⟨p, List.count_pos_iff.mp hpos, hpk⟩
        · exact Or.inr (List.mem_append_right _ hw)
    · iexists n_ext, n_t
      isplitr; · ipureintro; exact ⟨rfl, h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩
      isplitl []; · imodintro; iexact Hconv
      iexact Ht'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_t, %⟨rfl, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, hbp, h3, h3n, hno_coll, h4, h5, hno_done, h6⟩, #Hconv, Ht⟩
    icases ih n_t $$ Ht with ⟨%hl, Ht'⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩ | ht
      · have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
        subst hkl'
        simp only [BackTree.writtenKeys, List.mem_append]
        rcases hk with ((hi | hov) | ho) | hn
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hi))))
        · exact Or.inr (Or.inl (Or.inl (Or.inr hov)))
        · exact Or.inr (Or.inl (Or.inr ho))
        · exact Or.inr (Or.inr hn)
      · rcases hl ℓ ht with ⟨p, hp, hpk⟩ | hw
        · exact Or.inl ⟨p, hp, hpk⟩
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
    · iexists n_t
      isplitr; · ipureintro; exact ⟨rfl, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, hbp, h3, h3n, hno_coll, h4, h5, hno_done, h6⟩
      isplitl []; · imodintro; iexact Hconv
      iexact Ht'
  | scopedPreWrap wrapFn coercions t ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %preOf, %restoreOf, %⟨rfl, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
    icases ih n_t $$ Ht with ⟨%hl, Ht'⟩
    have hmem_ext : ∀ c ∈ coercions, (c.1, c.2.1) ∈ n_ext.flatten := fun c hc => by
      have hq := h4 (c.1, c.2.1)
      have hnt0 : n_t.flatten.count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hm => by
        have heq := h3b c hc (c.1, c.2.1) hm rfl
        exact h1ne c hc ((Prod.mk.injEq ..).mp heq).2
      have hc0 : (coercions.map fun x => (x.1, x.2.2)).count (c.1, c.2.1) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce⟩
          have hfeq : c'.1 = c.1 := ((Prod.mk.injEq ..).mp hce).1
          have hce' : c' = c := nodup_map_fst_eq h1 hc' hc hfeq
          exact h1ne c' hc' ((congrArg (fun x => x.2.1) hce').trans ((Prod.mk.injEq ..).mp hce).2.symm)
      have hpos : 0 < (coercions.map fun x => (x.1, x.2.1)).count (c.1, c.2.1) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact List.count_pos_iff.mp (by omega)
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩ | ht
      · have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
        subst hkl'
        rw [List.mem_map] at hk; rcases hk with ⟨c, hc, hck⟩
        exact Or.inl ⟨(c.1, c.2.1), hmem_ext c hc, hck⟩
      · rcases hl ℓ ht with ⟨p, hp, hpk⟩ | hw
        · by_cases hpc : p.1 ∈ coercions.map Prod.fst
          · rw [List.mem_map] at hpc; rcases hpc with ⟨c, hc, hcp⟩
            exact Or.inl ⟨(c.1, c.2.1), hmem_ext c hc, hcp.trans hpk⟩
          · have hc0 : (coercions.map fun x => (x.1, x.2.2)).count p = 0 :=
              List.count_eq_zero.mpr fun hm => by
                rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hce⟩
                exact hpc (List.mem_map.mpr ⟨c, hc, congrArg Prod.fst hce⟩)
            have hq := h4 p
            have hpos : 0 < n_t.flatten.count p := List.count_pos_iff.mpr hp
            have hlt : 0 < n_ext.flatten.count p := by omega
            exact Or.inl ⟨p, List.count_pos_iff.mp hlt, hpk⟩
        · exact Or.inr hw
    · iexists n_ext, n_t, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨rfl, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h4, h5, h6, h7, h8⟩
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iexact Ht'
  | bypass _ _ _ =>
    unfold InterpBackTreeInit
    iintro %⟨rfl, hp1, hp2⟩
    isplitr
    · ipureintro; intro ℓ hℓ
      simp only [BackTree.usedLoans, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩
      have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
      subst hkl'
      exact Or.inr hk
    · ipureintro; exact ⟨rfl, hp1, hp2⟩

private theorem LeafReadySpec_congr_loan
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    (u : BackLeaf ctx GF)
    (hL_in : ∀ p ∈ u.inKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_out : ∀ p ∈ u.outKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    LeafReadySpec env ctx bridge L₁ γt slotRes MSpecs u ⊢@{IProp GF}
      LeafReadySpec env ctx bridge L₂ γt slotRes MSpecs u := by
  unfold LeafReadySpec
  iintro ⟨%⟨hpure, hidem⟩, Hwand⟩
  isplitr; · ipureintro; exact ⟨hpure, hidem⟩
  iintro %m_in %TermPost' %F %Ψ_leaf %hc Hh Hpool Hin2 Hwp
  ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes u.inKeys m_in hL_in).mpr $$ Hin2
  ihave Hw1 := Hwand $$ %m_in %TermPost' %F %Ψ_leaf [] Hh Hpool Hin1 Hwp
  · ipureintro; exact hc
  imod Hw1 with ⟨%m_out, %hmo, Hpool', Hpost, Hout1, Hψ⟩
  imodintro
  iexists m_out
  isplitr; · ipureintro; exact hmo
  isplitl [Hpool']; · iexact Hpool'
  isplitl [Hpost]; · iexact Hpost
  isplitr [Hψ]
  · iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes u.outKeys m_out hL_out).mp
    iexact Hout1
  · iexact Hψ

private theorem LeafReadySpec_congr_loan_iff
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    (u : BackLeaf ctx GF)
    (hL_in : ∀ p ∈ u.inKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_out : ∀ p ∈ u.outKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ) :
    LeafReadySpec env ctx bridge L₁ γt slotRes MSpecs u ⊣⊢@{IProp GF}
      LeafReadySpec env ctx bridge L₂ γt slotRes MSpecs u :=
  ⟨LeafReadySpec_congr_loan env ctx bridge MSpecs γt u hL_in hL_out,
   LeafReadySpec_congr_loan env ctx bridge MSpecs γt u
     (fun p hp ℓ hk => (hL_in p hp ℓ hk).symm)
     (fun p hp ℓ hk => (hL_out p hp ℓ hk).symm)⟩

/-- Bidirectional congruence of `BackTreeRun` across all 7 constructors when `L₁` and `L₂`
    agree on `t.usedLoans`. -/
theorem BackTreeRun_congr_loan_iff
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    (t : BackTree ctx GF) (hL : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ) :
    ∀ (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool),
      BackTreeRun env ctx bridge L₁ γt slotRes MSpecs m t need unemOut done ⊣⊢@{IProp GF}
        BackTreeRun env ctx bridge L₂ γt slotRes MSpecs m t need unemOut done := by
  induction t with
  | leaf u =>
    have hL_in : ∀ p ∈ u.inKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_filterMap]
               exact ⟨.loan ℓ, hk ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))), rfl⟩)
    have hL_out : ∀ p ∈ u.outKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_filterMap]
               exact ⟨.loan ℓ, hk ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))), rfl⟩)
    intro m need unemOut done
    cases done
    · unfold BackTreeRun
      exact BI.sep_congr .rfl (BI.sep_congr .rfl
        (LeafReadySpec_congr_loan_iff env ctx bridge MSpecs γt u hL_in hL_out))
    · unfold BackTreeRun; exact .rfl
  | compose t₁ t₂ ih₁ ih₂ =>
    have hL1 : ∀ ℓ ∈ t₁.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_left _ hℓ)
    have hL2 : ∀ ℓ ∈ t₂.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    intro m need unemOut done
    unfold BackTreeRun
    exact BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
      BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
      BI.sep_congr .rfl (BI.sep_congr (ih₁ hL1 _ _ _ _) (ih₂ hL2 _ _ _ _))
  | seq t₁ t₂ ih₁ ih₂ =>
    have hL1 : ∀ ℓ ∈ t₁.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_left _ hℓ)
    have hL2 : ∀ ℓ ∈ t₂.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    intro m need unemOut done
    unfold BackTreeRun
    exact BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
      BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
      BI.sep_congr .rfl (BI.sep_congr (ih₁ hL1 _ _ _ _) (ih₂ hL2 _ _ _ _))
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    have hL_new : ∀ p ∈ preNewIn, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩)
    have hL_old : ∀ p ∈ preOldIn, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    intro m need unemOut done
    cases done
    · unfold BackTreeRun
      refine BI.exists_congr fun preConv => BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (BI.sep_congr ?_ (ih hL_t _ _ _ _))
      cases preConv
      · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
        · iintro #Hc; imodintro; iintro %m₀ %m' %hp Hin2
          ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes preNewIn m₀ hL_new).mpr $$ Hin2
          ihave Hout1 := Hc $$ %m₀ %m' [] Hin1; · ipureintro; exact hp
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes preOldIn m' hL_old).mp
          iexact Hout1
        · iintro #Hc; imodintro; iintro %m₀ %m' %hp Hin1
          ihave Hin2 := (WireSlotBag_congr_loan env ctx bridge γt slotRes preNewIn m₀ hL_new).mp $$ Hin1
          ihave Hout2 := Hc $$ %m₀ %m' [] Hin2; · ipureintro; exact hp
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes preOldIn m' hL_old).mpr
          iexact Hout2
      · simp only [↓reduceIte]; exact .rfl
    · unfold BackTreeRun
      exact BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (ih hL_t _ _ _ true)
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    have hL_old : ∀ p ∈ postOldOut, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩)
    have hL_new : ∀ p ∈ postNewOut, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    intro m need unemOut done
    cases done
    · unfold BackTreeRun
      refine BI.exists_congr fun postConv => BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (BI.sep_congr ?_ (ih hL_t _ _ _ _))
      cases postConv
      · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
        · iintro #Hc; imodintro; iintro %m₁ %m₂ %hp Hin2
          ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes postOldOut m₁ hL_old).mpr $$ Hin2
          ihave Hout1 := Hc $$ %m₁ %m₂ [] Hin1; · ipureintro; exact hp
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes postNewOut m₂ hL_new).mp
          iexact Hout1
        · iintro #Hc; imodintro; iintro %m₁ %m₂ %hp Hin1
          ihave Hin2 := (WireSlotBag_congr_loan env ctx bridge γt slotRes postOldOut m₁ hL_old).mp $$ Hin1
          ihave Hout2 := Hc $$ %m₁ %m₂ [] Hin2; · ipureintro; exact hp
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes postNewOut m₂ hL_new).mpr
          iexact Hout2
      · simp only [↓reduceIte]; exact .rfl
    · unfold BackTreeRun
      exact BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (ih hL_t _ _ _ true)
  | scopedPreWrap wrapFn coercions t ih =>
    have hL_cs : ∀ c ∈ coercions, ∀ ℓ, c.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun c hc ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    intro m need unemOut done
    cases done
    · unfold BackTreeRun
      refine BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.exists_congr fun _ => BI.exists_congr fun _ => BI.exists_congr fun preOf =>
        BI.exists_congr fun restoreOf =>
        BI.sep_congr .rfl (BI.sep_congr ?_ (BI.sep_congr ?_ (ih hL_t _ _ _ _)))
      · constructor
        · iintro #Hc; imodintro; iintro %m₀ %cs %hcs Hin2
          have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
          have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
          ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m₀ hL1).mpr $$ Hin2
          ihave Hout1 := Hc $$ %m₀ %cs [] Hin1; · ipureintro; exact hcs
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (preOf m₀) hL2).mp
          iexact Hout1
        · iintro #Hc; imodintro; iintro %m₀ %cs %hcs Hin1
          have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
          have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
          ihave Hin2 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m₀ hL1).mp $$ Hin1
          ihave Hout2 := Hc $$ %m₀ %cs [] Hin2; · ipureintro; exact hcs
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (preOf m₀) hL2).mpr
          iexact Hout2
      · constructor
        · iintro #Hc; imodintro; iintro %m₀ %m' %cs %hcs Hin2
          have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
          have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
          ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m' hL2).mpr $$ Hin2
          ihave Hout1 := Hc $$ %m₀ %m' %cs [] Hin1; · ipureintro; exact hcs
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (restoreOf m₀ m') hL1).mp
          iexact Hout1
        · iintro #Hc; imodintro; iintro %m₀ %m' %cs %hcs Hin1
          have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
          have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
            fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
          ihave Hin2 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m' hL2).mp $$ Hin1
          ihave Hout2 := Hc $$ %m₀ %m' %cs [] Hin2; · ipureintro; exact hcs
          iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (restoreOf m₀ m') hL1).mpr
          iexact Hout2
    · unfold BackTreeRun
      exact BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.exists_congr fun _ => BI.exists_congr fun _ =>
        BI.sep_congr .rfl (ih hL_t _ _ _ true)
  | bypass _ _ _ =>
    intro m need unemOut done; cases done <;> exact .rfl

/-- Congruence of `InterpBackTreeInit` across all 7 `BackTree` constructors when `L₁` and `L₂`
    agree on `t.usedLoans`. -/
theorem InterpBackTreeInit_congr_loan
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    (t : BackTree ctx GF) (need : BackKeyTree)
    (hL : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ) :
    InterpBackTreeInit env ctx bridge L₁ γt slotRes MSpecs t need ⊢@{IProp GF}
      InterpBackTreeInit env ctx bridge L₂ γt slotRes MSpecs t need := by
  induction t generalizing need with
  | leaf u =>
    have hL_in : ∀ p ∈ u.inKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_filterMap]
               exact ⟨.loan ℓ, hk ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))), rfl⟩)
    have hL_out : ∀ p ∈ u.outKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_filterMap]
               exact ⟨.loan ℓ, hk ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))), rfl⟩)
    unfold InterpBackTreeInit
    iintro ⟨%hn, Hheld, Hspec⟩
    isplitr; · ipureintro; exact hn
    isplitl [Hheld]; · iexact Hheld
    iapply (LeafReadySpec_congr_loan env ctx bridge MSpecs γt u hL_in hL_out); iexact Hspec
  | compose t₁ t₂ ih₁ ih₂ =>
    have hL1 : ∀ ℓ ∈ t₁.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_left _ hℓ)
    have hL2 : ∀ ℓ ∈ t₂.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    unfold InterpBackTreeInit
    iintro ⟨%n₁, %n₂, %hp, H1, H2⟩
    iexists n₁, n₂; isplitr; · ipureintro; exact hp
    isplitl [H1]
    · iapply (ih₁ n₁ hL1); iexact H1
    · iapply (ih₂ n₂ hL2); iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    have hL1 : ∀ ℓ ∈ t₁.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_left _ hℓ)
    have hL2 : ∀ ℓ ∈ t₂.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    unfold InterpBackTreeInit
    iintro ⟨%n₁, %n₂, %hp, H1, H2⟩
    iexists n₁, n₂; isplitr; · ipureintro; exact hp
    isplitl [H1]
    · iapply (ih₁ n₁ hL1); iexact H1
    · iapply (ih₂ n₂ hL2); iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    have hL_new : ∀ p ∈ preNewIn, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩)
    have hL_old : ∀ p ∈ preOldIn, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %hp, #Hconv, Ht⟩
    iexists n_ext, n_t
    isplitr; · ipureintro; exact hp
    isplitl []
    · imodintro; iintro %m₀ %m' %hcond Hin2
      ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes preNewIn m₀ hL_new).mpr $$ Hin2
      ihave Hout1 := Hconv $$ %m₀ %m' [] Hin1; · ipureintro; exact hcond
      iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes preOldIn m' hL_old).mp
      iexact Hout1
    · iapply (ih n_t hL_t); iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    have hL_old : ∀ p ∈ postOldOut, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)), rfl⟩)
    have hL_new : ∀ p ∈ postNewOut, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    unfold InterpBackTreeInit
    iintro ⟨%n_t, %hp, #Hconv, Ht⟩
    iexists n_t
    isplitr; · ipureintro; exact hp
    isplitl []
    · imodintro; iintro %m₁ %m₂ %hcond Hin2
      ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes postOldOut m₁ hL_old).mpr $$ Hin2
      ihave Hout1 := Hconv $$ %m₁ %m₂ [] Hin1; · ipureintro; exact hcond
      iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes postNewOut m₂ hL_new).mp
      iexact Hout1
    · iapply (ih n_t hL_t); iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    have hL_cs : ∀ c ∈ coercions, ∀ ℓ, c.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun c hc ℓ hk =>
      hL ℓ (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
               exact Or.inl ⟨.loan ℓ, hk ▸ List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩)
    have hL_t : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => hL ℓ (List.mem_append_right _ hℓ)
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
    iexists n_ext, n_t, preOf, restoreOf
    isplitr; · ipureintro; exact hp
    isplitl []
    · imodintro; iintro %m₀ %cs %hcs Hin2
      have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
        fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
      have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
        fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs c hc)
      ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m₀ hL1).mpr $$ Hin2
      ihave Hout1 := Hf $$ %m₀ %cs [] Hin1; · ipureintro; exact hcs
      iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (preOf m₀) hL2).mp
      iexact Hout1
    isplitl []
    · imodintro; iintro %m₀ %m' %cs %hcs Hin2
      have hL1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
        fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
      have hL2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ :=
        fun p hp => by rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hL_cs c (hcs.1 c hc)
      ihave Hin1 := (WireSlotBag_congr_loan env ctx bridge γt slotRes _ m' hL2).mpr $$ Hin2
      ihave Hout1 := Hb $$ %m₀ %m' %cs [] Hin1; · ipureintro; exact hcs
      iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes _ (restoreOf m₀ m') hL1).mp
      iexact Hout1
    · iapply (ih n_t hL_t); iexact Ht
  | bypass _ _ _ => exact .rfl

/-- Loan-key permutation across all 7 `BackTree` constructors. -/
noncomputable def BackTree.swapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    BackTree ctx GF → BackTree ctx GF
  | .leaf u =>
    .leaf
      { fn := fun m => do let m' ← u.fn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
        firedSet := u.firedSet.map (swapSlotKey ℓ_new ℓ_old)
        internalKeys := u.internalKeys.map (swapSlotKey ℓ_new ℓ_old)
        inKeys := u.inKeys.map (swapSlotPair ℓ_new ℓ_old)
        outKeys := u.outKeys.map (swapSlotPair ℓ_new ℓ_old)
        held := u.held, post := u.post }
  | .compose t₁ t₂ => .compose (t₁.swapLoan ℓ_new ℓ_old) (t₂.swapLoan ℓ_new ℓ_old)
  | .seq t₁ t₂ => .seq (t₁.swapLoan ℓ_new ℓ_old) (t₂.swapLoan ℓ_new ℓ_old)
  | .preWrap pre preNewIn preOldIn preFired preInternal t =>
    .preWrap
      (fun m => do let m' ← pre (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old))
      (preNewIn.map (swapSlotPair ℓ_new ℓ_old))
      (preOldIn.map (swapSlotPair ℓ_new ℓ_old))
      (preFired.map (swapSlotKey ℓ_new ℓ_old))
      (preInternal.map (swapSlotKey ℓ_new ℓ_old))
      (t.swapLoan ℓ_new ℓ_old)
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal =>
    .postWrap
      (t.swapLoan ℓ_new ℓ_old)
      (fun m => do let m' ← post (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old))
      (postOldOut.map (swapSlotPair ℓ_new ℓ_old))
      (postNewOut.map (swapSlotPair ℓ_new ℓ_old))
      (postOverwrite.map (swapSlotKey ℓ_new ℓ_old))
      (postInternal.map (swapSlotKey ℓ_new ℓ_old))
  | .scopedPreWrap wrapFn coercions t =>
    .scopedPreWrap
      (fun m => do let m' ← wrapFn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old))
      (coercions.map (swapCoercion ℓ_new ℓ_old))
      (t.swapLoan ℓ_new ℓ_old)
  | .bypass fn sig internalKeys =>
    .bypass
      (fun m => do let m' ← fn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old))
      (swapBypassSig ℓ_new ℓ_old sig)
      (internalKeys.map (swapSlotKey ℓ_new ℓ_old))

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_fn (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).fn =
        fun m => do let m' ← t.fn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
  | .leaf _ | .scopedPreWrap _ _ _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by
    funext m
    simp only [BackTree.swapLoan, BackTree.fn, BackTree.swapLoan_fn ℓ_new ℓ_old t₁,
      BackTree.swapLoan_fn ℓ_new ℓ_old t₂, bind_assoc, pure_bind, slotValMap_swapLoan_involutive]
  | .seq t₁ t₂ => by
    funext m
    simp only [BackTree.swapLoan, BackTree.fn, BackTree.swapLoan_fn ℓ_new ℓ_old t₁,
      BackTree.swapLoan_fn ℓ_new ℓ_old t₂, bind_assoc, pure_bind, slotValMap_swapLoan_involutive]
  | .preWrap _ _ _ _ _ t => by
    funext m
    simp only [BackTree.swapLoan, BackTree.fn, BackTree.swapLoan_fn ℓ_new ℓ_old t,
      bind_assoc, pure_bind, slotValMap_swapLoan_involutive]
  | .postWrap t _ _ _ _ _ => by
    funext m
    simp only [BackTree.swapLoan, BackTree.fn, BackTree.swapLoan_fn ℓ_new ℓ_old t,
      bind_assoc, pure_bind, slotValMap_swapLoan_involutive]

omit [LLBCBaseGS GF] in
private theorem list_all_map_not_contains_inj
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs : List α) (ws : List α) :
    ((xs.map f).all (!(ws.map f).contains ·)) = (xs.all (!ws.contains ·)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx
    by_cases hc : ws.contains x = true
    · exfalso
      have hf := h (f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [list_contains_map_inj hinj, hc] at hf
      cases hf
    · exact Bool.eq_false_iff.mpr hc
  · intro h y hy
    rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
    rw [list_contains_map_inj hinj]
    exact h x hx

omit [LLBCBaseGS GF] in
private theorem list_any_map_contains_inj
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs : List α) (ws : List α) :
    ((xs.map f).any ((ws.map f).contains ·)) = (xs.any (ws.contains ·)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.contains_iff_mem]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, hyx⟩; exact ⟨x, hx, (hinj hyx) ▸ hy⟩
  · rintro ⟨x, hx, hxw⟩; exact ⟨f x, ⟨x, hx, rfl⟩, x, hxw, rfl⟩

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_props (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).firedSet = t.firedSet.map (swapSlotKey ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).guardKeys = t.guardKeys.map (swapSlotKey ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).internalKeys = t.internalKeys.map (swapSlotKey ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).writtenKeys = t.writtenKeys.map (swapSlotKey ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).rawOwnedBypasses = t.rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).ownedBypasses = t.ownedBypasses.map (swapBypassSig ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).bypassReqs = t.bypassReqs.map (swapBypassSig ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).bypassGuardKeys = t.bypassGuardKeys.map (swapSlotKey ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).allOutKeys = t.allOutKeys.map (swapSlotPair ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).allOutKeyTree = t.allOutKeyTree.map (swapSlotPair ℓ_new ℓ_old) ∧
      (t.swapLoan ctx ℓ_new ℓ_old).allPost = t.allPost
  | .leaf u => by
    refine ⟨rfl, rfl, rfl,
      by simp [BackTree.swapLoan, BackTree.writtenKeys, BackLeaf.writtenKeys,
        List.map_map, Function.comp_def, swapSlotPair],
      by simp [BackTree.swapLoan, BackTree.rawOwnedBypasses, swapBypassSig, BypassSig.map],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | .compose t₁ t₂ => by
    obtain ⟨f1, g1, i1, w1, r1, ob1, br1, bg1, o1, ot1, p1⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t₁
    obtain ⟨f2, g2, i2, w2, r2, ob2, br2, bg2, o2, ot2, p2⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t₂
    have hsw_done : ∀ (xs : List BypassSig) (ws : List BackSlotKey),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          b.doneKeys.all (!(ws.map (swapSlotKey ℓ_new ℓ_old)).contains ·)) =
        (xs.filter fun b => b.doneKeys.all (!ws.contains ·)).map (swapBypassSig ℓ_new ℓ_old) :=
      fun xs ws => by
        rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
        simp only [Function.comp_def, swapBypassSig_doneKeys]
        exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) _ ws
    have hsw_guard : ∀ (xs : List BypassSig) (ws : List BackSlotKey),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          b.guardKeys.all (!(ws.map (swapSlotKey ℓ_new ℓ_old)).contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!ws.contains ·)).map (swapBypassSig ℓ_new ℓ_old) :=
      fun xs ws => by
        rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
        simp only [Function.comp_def, swapBypassSig_guardKeys]
        exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) _ ws
    have hbp : ∀ (xs obs : List BypassSig),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          !(obs.map (swapBypassSig ℓ_new ℓ_old)).contains b) =
        (xs.filter fun b => !obs.contains b).map (swapBypassSig ℓ_new ℓ_old) := fun xs obs => by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, list_contains_map_inj (swapBypassSig_inj ℓ_new ℓ_old)]
    refine ⟨by simp [BackTree.swapLoan, BackTree.firedSet, f1, f2],
      by simp [BackTree.swapLoan, BackTree.guardKeys, g1, g2],
      by simp [BackTree.swapLoan, BackTree.internalKeys, i1, i2],
      by simp [BackTree.swapLoan, BackTree.writtenKeys, w1, w2],
      by simp only [BackTree.swapLoan, BackTree.rawOwnedBypasses, r1, r2, w1, w2, List.map_append]
         congr 1; · exact hsw_done _ _
         · exact hsw_guard _ _,
      by simp only [BackTree.swapLoan, BackTree.ownedBypasses, ob1, ob2, w1, w2, List.map_append]
         congr 1 <;> exact hsw_guard _ _,
      by simp only [BackTree.swapLoan, BackTree.bypassReqs, br1, br2, ob1, ob2, List.map_append]
         congr 1 <;> exact hbp _ _,
      by simp only [BackTree.swapLoan, BackTree.bypassGuardKeys, BackTree.bypassReqs, br1, br2, ob1, ob2]
         rw [hbp, hbp, List.flatMap_append, List.flatMap_append,
           flatMap_guardKeys_swapBypassSig, flatMap_guardKeys_swapBypassSig, ← List.map_append],
      by simp [BackTree.swapLoan, BackTree.allOutKeys, o1, o2],
      by simp [BackTree.swapLoan, BackTree.allOutKeyTree, BackKeyTree.map, ot1, ot2],
      by simp [BackTree.swapLoan, BackTree.allPost, p1, p2]⟩
  | .seq t₁ t₂ => by
    obtain ⟨f1, g1, i1, w1, r1, ob1, br1, bg1, o1, ot1, p1⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t₁
    obtain ⟨f2, g2, i2, w2, r2, ob2, br2, bg2, o2, ot2, p2⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t₂
    have hsw_done : ∀ (xs : List BypassSig) (ws : List BackSlotKey),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          b.doneKeys.all (!(ws.map (swapSlotKey ℓ_new ℓ_old)).contains ·)) =
        (xs.filter fun b => b.doneKeys.all (!ws.contains ·)).map (swapBypassSig ℓ_new ℓ_old) :=
      fun xs ws => by
        rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
        simp only [Function.comp_def, swapBypassSig_doneKeys]
        exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) _ ws
    have hsw_guard : ∀ (xs : List BypassSig) (ws : List BackSlotKey),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          b.guardKeys.all (!(ws.map (swapSlotKey ℓ_new ℓ_old)).contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!ws.contains ·)).map (swapBypassSig ℓ_new ℓ_old) :=
      fun xs ws => by
        rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
        simp only [Function.comp_def, swapBypassSig_guardKeys]
        exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) _ ws
    have hbp : ∀ (xs obs : List BypassSig),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          !(obs.map (swapBypassSig ℓ_new ℓ_old)).contains b) =
        (xs.filter fun b => !obs.contains b).map (swapBypassSig ℓ_new ℓ_old) := fun xs obs => by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, list_contains_map_inj (swapBypassSig_inj ℓ_new ℓ_old)]
    refine ⟨by simp [BackTree.swapLoan, BackTree.firedSet, f1, f2],
      by simp [BackTree.swapLoan, BackTree.guardKeys, g1, g2],
      by simp [BackTree.swapLoan, BackTree.internalKeys, i1, i2],
      by simp [BackTree.swapLoan, BackTree.writtenKeys, w1, w2],
      by simp only [BackTree.swapLoan, BackTree.rawOwnedBypasses, r1, r2, w1, w2, List.map_append]
         congr 1; · exact hsw_guard _ _
         · exact hsw_done _ _,
      by simp only [BackTree.swapLoan, BackTree.ownedBypasses, ob1, ob2, w1, w2, List.map_append]
         congr 1 <;> exact hsw_guard _ _,
      by simp only [BackTree.swapLoan, BackTree.bypassReqs, br1, br2, ob1, ob2, List.map_append]
         congr 1 <;> exact hbp _ _,
      by simp only [BackTree.swapLoan, BackTree.bypassGuardKeys, BackTree.bypassReqs, br1, br2, ob1, ob2]
         rw [hbp, hbp, List.flatMap_append, List.flatMap_append,
           flatMap_guardKeys_swapBypassSig, flatMap_guardKeys_swapBypassSig, ← List.map_append],
      by simp [BackTree.swapLoan, BackTree.allOutKeys, o1, o2],
      by simp [BackTree.swapLoan, BackTree.allOutKeyTree, BackKeyTree.map, ot1, ot2],
      by simp [BackTree.swapLoan, BackTree.allPost, p1, p2]⟩
  | .preWrap pre preNewIn preOldIn preFired preInternal t => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t
    let swK := swapSlotKey ℓ_new ℓ_old
    let sw := swapSlotPair ℓ_new ℓ_old
    have hpreOld_fst : (preOldIn.map sw).map Prod.fst = (preOldIn.map Prod.fst).map swK := by
      simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
    have hpre3 : (preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst) =
        (preInternal ++ preFired ++ preOldIn.map Prod.fst).map swK := by
      rw [hpreOld_fst, ← List.map_append, ← List.map_append]
    have hraw : (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t |>.swapLoan ctx ℓ_new ℓ_old).rawOwnedBypasses =
        (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old) := by
      simp only [BackTree.swapLoan, BackTree.rawOwnedBypasses, r, List.map_cons]
      congr 1
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hb2 : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map swK := by
        simp [swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, swK, swapSlotPair]
      simp only [Function.comp_def, swapBypassSig_doneKeys]
      rw [hpre3, hb2,
        list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) b.doneKeys (preInternal ++ preFired ++ preOldIn.map Prod.fst),
        list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) (b.idleInKeys.map Prod.fst) preInternal]
    have hprom : ((t.rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
        b.doneKeys.all (fun k => !((preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst)).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !(preInternal.map swK).contains k) &&
        b.idleInKeys.any (fun p => ((preOldIn.map sw).map Prod.fst).contains p.1)) =
      (t.rawOwnedBypasses.filter fun b =>
        b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
        b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1)).map (swapBypassSig ℓ_new ℓ_old) := by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hany : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.any fun p => ((preOldIn.map sw).map Prod.fst).contains p.1) =
          (b.idleInKeys.any fun p => (preOldIn.map Prod.fst).contains p.1) := by
        simp only [swapBypassSig, BypassSig.map, hpreOld_fst, List.any_map]
        have h1 := list_any_map_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) (b.idleInKeys.map Prod.fst) (preOldIn.map Prod.fst)
        simpa only [List.any_map, Function.comp_def, swapSlotPair] using h1
      simp only [Function.comp_def, swapBypassSig_doneKeys]; rw [hpre3]
      have hall1 := list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) b.doneKeys (preInternal ++ preFired ++ preOldIn.map Prod.fst)
      have hall2 : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.map Prod.fst).all (!(preInternal.map swK).contains ·) =
          (b.idleInKeys.map Prod.fst).all (!preInternal.contains ·) := by
        have hb2' : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map swK := by
          simp [swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, swK, swapSlotPair]
        rw [hb2']; exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) (b.idleInKeys.map Prod.fst) preInternal
      exact (congrArg (fun x => (x && _) && _) hall1).trans
        ((congrArg (fun y => (_ && y) && _) hall2).trans (congrArg (fun z => (_ && _) && z) hany))
    have hown : (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t |>.swapLoan ctx ℓ_new ℓ_old).ownedBypasses =
        (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses.map (swapBypassSig ℓ_new ℓ_old) := by
      simp only [BackTree.swapLoan, BackTree.ownedBypasses, ob, r, List.map_append]
      refine (congrArg (· ++ _) ?_).trans (congrArg (_ ++ ·) hprom)
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, swapBypassSig_guardKeys]; rw [hpre3]
      exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) b.guardKeys
        (preInternal ++ preFired ++ preOldIn.map Prod.fst)
    refine ⟨by simp [BackTree.swapLoan, BackTree.firedSet, f], ?_,
      by simp [BackTree.swapLoan, BackTree.internalKeys, i, List.map_map, Function.comp_def, swapSlotPair],
      by simp [BackTree.swapLoan, BackTree.writtenKeys, w, List.map_map, Function.comp_def, swapSlotPair],
      hraw, hown, br, bg, o,
      by simp [BackTree.swapLoan, BackTree.allOutKeyTree, BackKeyTree.map, ot], p⟩
    simp only [BackTree.swapLoan, BackTree.guardKeys, g, r]
    rw [hprom, flatMap_guardKeys_swapBypassSig, ← List.map_append, ← List.map_append]
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t
    let swK := swapSlotKey ℓ_new ℓ_old
    let sw := swapSlotPair ℓ_new ℓ_old
    have h_int : ((postOldOut.map sw).map Prod.fst).filter (fun k => !((postNewOut.map sw).map Prod.fst).contains k) =
        ((postOldOut.map Prod.fst).filter (fun k => !(postNewOut.map Prod.fst).contains k)).map swK := by
      have h1 : (postOldOut.map sw).map Prod.fst = (postOldOut.map Prod.fst).map swK := by
        simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      have h2 : (postNewOut.map sw).map Prod.fst = (postNewOut.map Prod.fst).map swK := by
        simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [h1, h2, List.filter_map]; congr 1; refine List.filter_congr fun k _ => ?_
      simp only [Function.comp_def]; rw [list_contains_map_inj (swapSlotKey_inj ℓ_new ℓ_old)]
    have h_fil : ∀ (xs : List BypassSig),
        let wPost := postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
        let wPost' := postInternal.map swK ++ postOverwrite.map swK ++
          (postOldOut.map sw).map Prod.fst ++ (postNewOut.map sw).map Prod.fst
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b => b.guardKeys.all (!wPost'.contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!wPost.contains ·)).map (swapBypassSig ℓ_new ℓ_old) := by
      intro xs wPost wPost'
      have hw : wPost' = wPost.map swK := by
        simp [wPost', wPost, List.map_append, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [hw, List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, swapBypassSig_guardKeys]
      exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) b.guardKeys wPost
    have h_sig : postWrapBypassSig (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK) =
        swapBypassSig ℓ_new ℓ_old (postWrapBypassSig postOldOut postNewOut postOverwrite) := by
      cases postOverwrite <;>
        simp [postWrapBypassSig, swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
    have hao : (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal |>.swapLoan ctx ℓ_new ℓ_old).allOutKeys =
        (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).allOutKeys.map sw := by
      simp only [BackTree.swapLoan, BackTree.allOutKeys, o, List.map_append]
      rw [removeSlotKeys?_getD_map (swapSlotPair_inj ℓ_new ℓ_old)]
    refine ⟨f, ?_,
      by simp only [BackTree.swapLoan, BackTree.internalKeys, i]; rw [h_int, List.map_append, List.map_append],
      by simp [BackTree.swapLoan, BackTree.writtenKeys, w, List.map_map, Function.comp_def, swapSlotPair],
      by simp only [BackTree.swapLoan, BackTree.rawOwnedBypasses, r]; exact h_fil _,
      by simp only [BackTree.swapLoan, BackTree.ownedBypasses, ob, List.map_cons]
         exact congr (congrArg List.cons h_sig) (h_fil _),
      br, bg, hao,
      by simp only [BackTree.swapLoan, BackTree.allOutKeyTree, BackKeyTree.map, ot]
         congr 1; simp only [o, removeSlotKeys?_getD_map (swapSlotPair_inj ℓ_new ℓ_old), List.map_append],
      p⟩
    cases postOverwrite <;>
      simp [BackTree.swapLoan, BackTree.guardKeys, g, List.map_map, Function.comp_def, swapSlotPair]
  | .scopedPreWrap wrapFn coercions t => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.swapLoan_props ℓ_new ℓ_old t
    let swK := swapSlotKey ℓ_new ℓ_old
    have h_fil : ∀ (xs : List BypassSig),
        ((xs.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
          b.guardKeys.all (!((coercions.map (swapCoercion ℓ_new ℓ_old)).map Prod.fst).contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!(coercions.map Prod.fst).contains ·)).map
          (swapBypassSig ℓ_new ℓ_old) := fun xs => by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hc_fst' : (coercions.map (swapCoercion ℓ_new ℓ_old)).map Prod.fst = (coercions.map Prod.fst).map swK := by
        simp [List.map_map, Function.comp_def, swapCoercion, swK]
      simp only [Function.comp_def, swapBypassSig_guardKeys]
      rw [hc_fst']
      exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) _ (coercions.map Prod.fst)
    refine ⟨f, g, i, w,
      by simp only [BackTree.swapLoan, BackTree.rawOwnedBypasses, r]; exact h_fil _,
      by simp only [BackTree.swapLoan, BackTree.ownedBypasses, ob]; exact h_fil _,
      br, bg,
      o, by simp [BackTree.swapLoan, BackTree.allOutKeyTree, BackKeyTree.map, ot], p⟩
  | .bypass _ _ _ => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [BackTree.swapLoan, BackTree.bypassGuardKeys, BackTree.bypassReqs, swapBypassSig_guardKeys],
      rfl, rfl, rfl⟩

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_guardInKeys (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).guardInKeys = t.guardInKeys.map (swapSlotKey ℓ_new ℓ_old)
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.guardInKeys, List.map_append,
      BackTree.swapLoan_guardInKeys ℓ_new ℓ_old t₁, BackTree.swapLoan_guardInKeys ℓ_new ℓ_old t₂]
  | .preWrap _ _ preOldIn preFired preInternal t => by
    let swK := swapSlotKey ℓ_new ℓ_old
    let sw := swapSlotPair ℓ_new ℓ_old
    have ih := BackTree.swapLoan_guardInKeys ℓ_new ℓ_old t
    have hr := (BackTree.swapLoan_props ctx ℓ_new ℓ_old t).2.2.2.2.1
    have hpreOld_fst : (preOldIn.map sw).map Prod.fst = (preOldIn.map Prod.fst).map swK := by
      simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
    have hpre3 : (preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst) =
        (preInternal ++ preFired ++ preOldIn.map Prod.fst).map swK := by
      rw [hpreOld_fst, ← List.map_append, ← List.map_append]
    have hprom : ((t.rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old)).filter fun b =>
        b.doneKeys.all (fun k => !((preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst)).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !(preInternal.map swK).contains k) &&
        b.idleInKeys.any (fun p => ((preOldIn.map sw).map Prod.fst).contains p.1)) =
      (t.rawOwnedBypasses.filter fun b =>
        b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
        b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1)).map (swapBypassSig ℓ_new ℓ_old) := by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hany : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.any fun p => ((preOldIn.map sw).map Prod.fst).contains p.1) =
          (b.idleInKeys.any fun p => (preOldIn.map Prod.fst).contains p.1) := by
        simp only [swapBypassSig, BypassSig.map, hpreOld_fst, List.any_map]
        have h1 := list_any_map_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) (b.idleInKeys.map Prod.fst) (preOldIn.map Prod.fst)
        simpa only [List.any_map, Function.comp_def, swapSlotPair] using h1
      simp only [Function.comp_def, swapBypassSig_doneKeys]; rw [hpre3]
      have hall1 := list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) b.doneKeys (preInternal ++ preFired ++ preOldIn.map Prod.fst)
      have hall2 : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.map Prod.fst).all (!(preInternal.map swK).contains ·) =
          (b.idleInKeys.map Prod.fst).all (!preInternal.contains ·) := by
        have hb2' : ((swapBypassSig ℓ_new ℓ_old b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map swK := by
          simp [swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, swK, swapSlotPair]
        rw [hb2']; exact list_all_map_not_contains_inj (swapSlotKey_inj ℓ_new ℓ_old) (b.idleInKeys.map Prod.fst) preInternal
      exact (congrArg (fun x => (x && _) && _) hall1).trans
        ((congrArg (fun y => (_ && y) && _) hall2).trans (congrArg (fun z => (_ && _) && z) hany))
    have hfm : ∀ xs : List BypassSig,
        (xs.map (swapBypassSig ℓ_new ℓ_old)).flatMap (fun b => b.idleInKeys.map Prod.fst) =
        (xs.flatMap (fun b => b.idleInKeys.map Prod.fst)).map swK := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ihxs =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, swapBypassSig, BypassSig.map,
          List.map_map, Function.comp_def, swapSlotPair, swK, ihxs]
    simp only [BackTree.swapLoan, BackTree.guardInKeys, ih, hr]
    rw [hprom, hfm, ← List.map_append]
  | .postWrap t _ _ _ _ _ => by
    simp only [BackTree.swapLoan, BackTree.guardInKeys, BackTree.swapLoan_guardInKeys ℓ_new ℓ_old t]
  | .scopedPreWrap _ _ t => by
    simp only [BackTree.swapLoan, BackTree.guardInKeys, BackTree.swapLoan_guardInKeys ℓ_new ℓ_old t]

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_postOldOutPairs (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).postOldOutPairs = t.postOldOutPairs.map (swapSlotPair ℓ_new ℓ_old)
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.postOldOutPairs, List.map_append,
      BackTree.swapLoan_postOldOutPairs ℓ_new ℓ_old t₁, BackTree.swapLoan_postOldOutPairs ℓ_new ℓ_old t₂]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp only [BackTree.swapLoan, BackTree.postOldOutPairs, BackTree.swapLoan_postOldOutPairs ℓ_new ℓ_old t]
  | .postWrap t _ postOldOut _ postOverwrite _ => by
    cases postOverwrite <;>
      simp [BackTree.swapLoan, BackTree.postOldOutPairs, BackTree.swapLoan_postOldOutPairs ℓ_new ℓ_old t]

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_doneFiredKeys (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).doneFiredKeys = t.doneFiredKeys.map (swapSlotKey ℓ_new ℓ_old)
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.doneFiredKeys, List.map_append,
      BackTree.swapLoan_doneFiredKeys ℓ_new ℓ_old t₁, BackTree.swapLoan_doneFiredKeys ℓ_new ℓ_old t₂]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp only [BackTree.swapLoan, BackTree.doneFiredKeys, List.map_append,
      BackTree.swapLoan_doneFiredKeys ℓ_new ℓ_old t]
  | .postWrap t _ _ postNewOut postOverwrite _ => by
    cases postOverwrite <;>
      simp [BackTree.swapLoan, BackTree.doneFiredKeys, BackTree.swapLoan_doneFiredKeys ℓ_new ℓ_old t,
        List.map_map, Function.comp_def, swapSlotPair]

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_zeroInFiredKeys (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).zeroInFiredKeys = t.zeroInFiredKeys.map (swapSlotKey ℓ_new ℓ_old)
  | .leaf u => by
    cases u_in : u.inKeys <;>
      simp [BackTree.swapLoan, BackTree.zeroInFiredKeys, u_in]
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.zeroInFiredKeys, List.map_append,
      BackTree.swapLoan_zeroInFiredKeys ℓ_new ℓ_old t₁, BackTree.swapLoan_zeroInFiredKeys ℓ_new ℓ_old t₂]
  | .preWrap _ _ _ _ _ t | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => by
    simp only [BackTree.swapLoan, BackTree.zeroInFiredKeys, BackTree.swapLoan_zeroInFiredKeys ℓ_new ℓ_old t]
  | .bypass _ _ _ => rfl

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_keyNonInterf_iff (ℓ_new ℓ_old : LLBC.Loan)
    (t : BackTree ctx GF) (k : BackSlotKey) :
    (t.swapLoan ctx ℓ_new ℓ_old).KeyNonInterf (swapSlotKey ℓ_new ℓ_old k) ↔ t.KeyNonInterf k := by
  obtain ⟨hf, _, hi, _, _, _, _, _, ho, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
  have hof : ((t.swapLoan ctx ℓ_new ℓ_old).allOutKeys.map Prod.fst) =
      (t.allOutKeys.map Prod.fst).map (swapSlotKey ℓ_new ℓ_old) := by
    simp [ho, List.map_map, Function.comp_def, swapSlotPair]
  unfold BackTree.KeyNonInterf
  rw [hi, hf, hof]
  simp only [List.mem_map]
  constructor
  · rintro ⟨hni, hfi⟩
    refine ⟨fun hk => hni ⟨k, hk, rfl⟩, fun hk => ?_⟩
    obtain ⟨a, ha, hfa⟩ := hfi ⟨k, hk, rfl⟩
    exact (swapSlotKey_inj ℓ_new ℓ_old hfa) ▸ ha
  · rintro ⟨hni, hfi⟩
    refine ⟨fun ⟨a, ha, hfa⟩ => hni ((swapSlotKey_inj ℓ_new ℓ_old hfa) ▸ ha), fun ⟨a, ha, hfa⟩ => ?_⟩
    exact ⟨k, hfi ((swapSlotKey_inj ℓ_new ℓ_old hfa) ▸ ha), rfl⟩

omit [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut_swapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.swapLoan ctx ℓ_new ℓ_old)
        (remSelf.map (swapSlotPair ℓ_new ℓ_old))
        (nt.map (swapSlotPair ℓ_new ℓ_old))
        (ot.map (swapSlotPair ℓ_new ℓ_old))
        (blocked.map (swapSlotPair ℓ_new ℓ_old))
        (readyOut.map (swapSlotPair ℓ_new ℓ_old)) := by
  let sw := swapSlotPair ℓ_new ℓ_old
  let swK := swapSlotKey ℓ_new ℓ_old
  let swc := swapCoercion ℓ_new ℓ_old
  intro t remSelf nt ot blocked readyOut hu
  induction hu with
  | nil => exact .nil
  | @empty_blocked t₀ remSelf₀ nt₀ ot₀ =>
    have hb := BackTreeUnblockedOut.empty_blocked (t := t₀.swapLoan ctx ℓ_new ℓ_old)
      (remSelf := remSelf₀.map sw) (nt := nt₀.map sw) (ot := ot₀.map sw)
    simpa only [List.map_nil, BackKeyTree.flatten_map] using hb
  | mono_ready hs _ ih =>
    refine .mono_ready (fun q hq => ?_) ih
    rw [List.mem_map] at hq ⊢; rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hs a ha, rfl⟩
  | append _ _ ih1 ih2 =>
    simpa only [List.map_append] using BackTreeUnblockedOut.append ih1 ih2
  | @leaf u remSelf₀ nt₀ ot₀ blocked₀ hdisj =>
    have hlf := BackTreeUnblockedOut.leaf
      (u := (u.fn |> fun f => {
        fn := fun m => do let m' ← f (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
        firedSet := u.firedSet.map (swapSlotKey ℓ_new ℓ_old)
        internalKeys := u.internalKeys.map (swapSlotKey ℓ_new ℓ_old)
        inKeys := u.inKeys.map (swapSlotPair ℓ_new ℓ_old)
        outKeys := u.outKeys.map (swapSlotPair ℓ_new ℓ_old)
        held := u.held, post := u.post }))
      (remSelf := remSelf₀.map sw) (nt := nt₀.map sw) (ot := ot₀.map sw) (blocked := blocked₀.map sw)
      (fun p hp hm => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hm
        rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisj a ha ((swapSlotPair_inj ℓ_new ℓ_old hba).symm ▸ hb))
    simpa only [BackTree.swapLoan, BackKeyTree.flatten_map] using hlf
  | preWrapFalse hdisjNew _ ih =>
    exact .preWrapFalse (fun p hp hm => by
      rw [List.mem_map] at hp hm
      rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
      exact hdisjNew a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb)) ih
  | preWrapTrue _ ih => exact .preWrapTrue ih
  | postWrapFalse hdisjOld hsub _ ih =>
    exact .postWrapFalse
      (fun q hq hm => by
        rw [List.mem_map] at hq hm
        rcases hq with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisjOld a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun q hq => by
        rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
        rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩)
      ih
  | postWrapFalse_conv hsub _ ih =>
    exact .postWrapFalse_conv (fun q hq => by
      rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
      rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩) ih
  | postWrapTrue _ ih => exact .postWrapTrue ih
  | @scopedPreWrap _ cs _ _ _ _ _ blocked_s _ _ ih =>
    have hcoe :
        (blocked_s.map (swapSlotPair ℓ_new ℓ_old)).map (fwdCoerce (cs.map (swapCoercion ℓ_new ℓ_old))) =
        (blocked_s.map (fwdCoerce cs)).map (swapSlotPair ℓ_new ℓ_old) := by
      simp only [List.map_map, Function.comp_def]; congr 1; funext p
      simp only [fwdCoerce, List.find?_map]
      have hpred : (fun c : BackSlotKey × SymTy × SymTy =>
          ((sw p).1 == (swc c).1) && ((sw p).2 == (swc c).2.1)) =
          (fun c => (p.1 == c.1) && (p.2 == c.2.1)) := by
        funext c
        have h1 : ((sw p).1 == (swc c).1) = (p.1 == c.1) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          exact ⟨fun h => swapSlotKey_inj ℓ_new ℓ_old h, fun h => congrArg swK h⟩
        simp only [sw, swc, swapSlotPair, swapCoercion] at h1 ⊢; rw [h1]
      have hfind : List.find? ((fun c : BackSlotKey × SymTy × SymTy =>
            (swapSlotPair ℓ_new ℓ_old p).1 == c.1 && (swapSlotPair ℓ_new ℓ_old p).2 == c.2.1) ∘
            swapCoercion ℓ_new ℓ_old) cs =
          List.find? (fun c => p.1 == c.1 && p.2 == c.2.1) cs :=
        congrArg (fun f => List.find? f cs) hpred
      rw [hfind]; cases List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) cs <;> rfl
    dsimp only [BackTree.swapLoan, BackKeyTree.map]
    refine .scopedPreWrap ?_; rw [hcoe]; exact ih
  | @compose_left t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    refine .compose_left (s₁ := s₁.map sw) (edge₁ := edge₁.map sw) (s₂ := s₂.map sw) (edge₂ := edge₂.map sw)
      (fun q => by simp only [sw, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs1o (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs2o (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (by simpa only [List.map_append] using ih)
  | @compose_right t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    refine .compose_right (s₁ := s₁.map sw) (edge₁ := edge₁.map sw) (s₂ := s₂.map sw) (edge₂ := edge₂.map sw)
      (fun q => by simp only [sw, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs1o (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs2o (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (by simpa only [List.map_append] using ih1) ih2
  | @seq_left t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    refine .seq_left (s₁ := s₁.map sw) (edge₂ := edge₂.map sw) (s₂ := s₂.map sw)
      (fun q => by simp only [sw, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs1o (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs2o (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact hni2 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      ih
  | @seq_right t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    refine .seq_right (s₁ := s₁.map sw) (edge₂ := edge₂.map sw) (s₂ := s₂.map sw)
      (fun q => by simp only [sw, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs1o (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simp only [sw, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]; exact hs2o (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact hni2 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      ih1 ih2

omit [LLBCBaseGS GF] in
theorem BackTreePlan_swapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot →
      BackTreePlan (t.swapLoan ctx ℓ_new ℓ_old) (remSelf.map (swapSlotPair ℓ_new ℓ_old))
        (nt.map (swapSlotPair ℓ_new ℓ_old)) (ot.map (swapSlotPair ℓ_new ℓ_old))
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _
  | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 => by
    refine .preWrapFalse _ _ _ _ _ (BackTreePlan_swapLoan ℓ_new ℓ_old hp)
      (fun p hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h1 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun p hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h2 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]
          using h3 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]
          using h4 (swapSlotPair ℓ_new ℓ_old q))
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp => .preWrapTrue _ _ _ _ _ (BackTreePlan_swapLoan ℓ_new ℓ_old hp)
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 => by
    refine .postWrapFalse _ _ _ _ _ (BackTreePlan_swapLoan ℓ_new ℓ_old hp)
      (fun p hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h1 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]
          using h2 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]
          using h3 (swapSlotPair ℓ_new ℓ_old q))
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp => .postWrapTrue _ _ _ _ _ (BackTreePlan_swapLoan ℓ_new ℓ_old hp)
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt => by
    refine .scopedPreWrap _ _ (cs_rem.map (swapCoercion ℓ_new ℓ_old)) (BackTreePlan_swapLoan ℓ_new ℓ_old hp)
      (fun c hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c₀, hc₀, rfl⟩
        obtain ⟨hm, hn1, hn2⟩ := hcs c₀ hc₀
        refine ⟨List.mem_map.mpr ⟨c₀, hm, rfl⟩, fun hr => ?_, fun hr => ?_⟩
        · rw [List.mem_map] at hr; rcases hr with ⟨⟨bk, bt⟩, hb, hba⟩
          simp only [swapCoercion, swapSlotPair, Prod.mk.injEq] at hba
          have hbk := swapSlotKey_inj ℓ_new ℓ_old hba.1; subst hbk; simp only [hba.2] at hb; exact hn1 hb
        · rw [List.mem_map] at hr; rcases hr with ⟨⟨bk, bt⟩, hb, hba⟩
          simp only [swapCoercion, swapSlotPair, Prod.mk.injEq] at hba
          have hbk := swapSlotKey_inj ℓ_new ℓ_old hba.1; subst hbk; simp only [hba.2] at hb; exact hn2 hb)
      (fun q => by
        have hm1 : ((cs_rem.map (swapCoercion ℓ_new ℓ_old)).map fun c => (c.1, c.2.2)) =
            (cs_rem.map fun c => (c.1, c.2.2)).map (swapSlotPair ℓ_new ℓ_old) := by
          simp [List.map_map, Function.comp_def, swapCoercion, swapSlotPair]
        have hm2 : ((cs_rem.map (swapCoercion ℓ_new ℓ_old)).map fun c => (c.1, c.2.1)) =
            (cs_rem.map fun c => (c.1, c.2.1)).map (swapSlotPair ℓ_new ℓ_old) := by
          simp [List.map_map, Function.comp_def, swapCoercion, swapSlotPair]
        rw [hm1, hm2]
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)]
          using hcnt (swapSlotPair ℓ_new ℓ_old q))
  | _, _, _, _, .compose_rlr (edge₁ := edge₁) (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu => by
    refine .compose_rlr (edge₁ := edge₁.map (swapSlotPair ℓ_new ℓ_old))
      (edge₂ := edge₂.map (swapSlotPair ℓ_new ℓ_old))
      (BackTreePlan_swapLoan ℓ_new ℓ_old h1) (BackTreePlan_swapLoan ℓ_new ℓ_old h2)
      (fun q => by simpa only [list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hs1 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hs2 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hn1 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hn2 (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))
      (BackTreeUnblockedOut_swapLoan ctx ℓ_new ℓ_old hu)
  | _, _, _, _, .seq (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 => by
    refine .seq (edge₂ := edge₂.map (swapSlotPair ℓ_new ℓ_old))
      (BackTreePlan_swapLoan ℓ_new ℓ_old h1) (BackTreePlan_swapLoan ℓ_new ℓ_old h2)
      (fun q => by simpa only [list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hrem (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hs1 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hs2 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hn1 (swapSlotPair ℓ_new ℓ_old q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] using hn2 (swapSlotPair ℓ_new ℓ_old q))
      (fun p hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨q, hq, hqp⟩
        exact hni2 a ha ((swapSlotPair_inj ℓ_new ℓ_old hqp) ▸ hq))
      (fun p hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((swapSlotPair_inj ℓ_new ℓ_old (he.trans hqp.symm)) ▸ hq))
      (fun p hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((swapSlotPair_inj ℓ_new ℓ_old hba) ▸ hb))

end SlotSwapAndUsedLoans

section SwapPureHelpers

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_map_swapK_iff (ℓ₁ ℓ₂ : LLBC.Loan) {xs : List BackSlotKey} {k : BackSlotKey} :
    k ∈ xs.map (swapSlotKey ℓ₁ ℓ₂) ↔ swapSlotKey ℓ₁ ℓ₂ k ∈ xs := by
  constructor
  · intro h; rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [swapSlotKey_involutive] using ha
  · intro h; exact List.mem_map.mpr ⟨swapSlotKey ℓ₁ ℓ₂ k, h, swapSlotKey_involutive _ _ _⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_map_swapP_iff (ℓ₁ ℓ₂ : LLBC.Loan) {xs : List (BackSlotKey × SymTy)}
    {p : BackSlotKey × SymTy} :
    p ∈ xs.map (swapSlotPair ℓ₁ ℓ₂) ↔ swapSlotPair ℓ₁ ℓ₂ p ∈ xs := by
  constructor
  · intro h; rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [swapSlotPair_involutive] using ha
  · intro h; exact List.mem_map.mpr ⟨swapSlotPair ℓ₁ ℓ₂ p, h, swapSlotPair_involutive _ _ _⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_map_swapC_iff (ℓ₁ ℓ₂ : LLBC.Loan) {xs : List (BackSlotKey × SymTy × SymTy)}
    {c : BackSlotKey × SymTy × SymTy} :
    c ∈ xs.map (swapCoercion ℓ₁ ℓ₂) ↔ swapCoercion ℓ₁ ℓ₂ c ∈ xs := by
  constructor
  · intro h; rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [swapCoercion_involutive] using ha
  · intro h; exact List.mem_map.mpr ⟨swapCoercion ℓ₁ ℓ₂ c, h, swapCoercion_involutive _ _ _⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem mem_map_swapB_iff (ℓ₁ ℓ₂ : LLBC.Loan)
    {xs : List BypassSig} {b : BypassSig} :
    b ∈ xs.map (swapBypassSig ℓ₁ ℓ₂) ↔ swapBypassSig ℓ₁ ℓ₂ b ∈ xs := by
  constructor
  · intro h; rw [List.mem_map] at h; rcases h with ⟨a, ha, rfl⟩; simpa [swapBypassSig_involutive] using ha
  · intro h; exact List.mem_map.mpr ⟨swapBypassSig ℓ₁ ℓ₂ b, h, swapBypassSig_involutive _ _ _⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem disjoint_map_swapK_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapDisjoint m (ks.map (swapSlotKey ℓ₁ ℓ₂)) ↔ SlotMapDisjoint (m.swapLoan ℓ₁ ℓ₂) ks := by
  constructor
  · intro h k hk; rw [slotValMap_swapLoan_apply]; exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  · intro h k hk; rw [mem_map_swapK_iff] at hk
    have h0 := h _ hk; rw [slotValMap_swapLoan_apply] at h0; simpa only [swapSlotKey_involutive] using h0

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem allFired_map_swapK_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapAllFired m (ks.map (swapSlotKey ℓ₁ ℓ₂)) ↔ SlotMapAllFired (m.swapLoan ℓ₁ ℓ₂) ks := by
  constructor
  · intro h k hk; rw [slotValMap_swapLoan_apply]; exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  · intro h k hk; rw [mem_map_swapK_iff] at hk
    have h0 := h _ hk; rw [slotValMap_swapLoan_apply] at h0; simpa only [swapSlotKey_involutive] using h0

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem hasKeys_map_swapP_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) :
    SlotMapHasKeys m (ps.map (swapSlotPair ℓ₁ ℓ₂)) ↔ SlotMapHasKeys (m.swapLoan ℓ₁ ℓ₂) ps := by
  constructor
  · intro h p hp; simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair]
      using h (swapSlotPair ℓ₁ ℓ₂ p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · intro h p hp; rw [mem_map_swapP_iff] at hp
    simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair, swapSlotKey_involutive]
      using h (swapSlotPair ℓ₁ ℓ₂ p) hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem overwritten_map_swapP_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) :
    SlotMapOverwritten m (ps.map (swapSlotPair ℓ₁ ℓ₂)) ↔ SlotMapOverwritten (m.swapLoan ℓ₁ ℓ₂) ps := by
  constructor
  · intro h p hp
    have ⟨hs, hnh⟩ := h (swapSlotPair ℓ₁ ℓ₂ p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [slotValMap_swapLoan_apply]; refine ⟨hs, fun hh => hnh ?_⟩
    simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair] using hh
  · intro h p hp; rw [mem_map_swapP_iff] at hp
    have ⟨hs, hnh⟩ := h _ hp
    simp only [slotValMap_swapLoan_apply, swapSlotPair, swapSlotKey_involutive] at hs
    refine ⟨hs, fun hh => hnh ?_⟩
    simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair, swapSlotKey_involutive] using hh

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem pureRelayEq_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (m₀ m₁ : SlotValMap ctx) :
    PureRelayEq (do let x ← fn (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)) m₁ ↔
      PureRelayEq (fn (m₀.swapLoan ℓ₁ ℓ₂)) (m₁.swapLoan ℓ₁ ℓ₂) := by
  constructor
  · intro h; have h1 := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (y.swapLoan ℓ₁ ℓ₂)) h
    simpa [PureRelayEq, bind_assoc, pure_bind, slotValMap_swapLoan_involutive] using h1
  · intro h; show (do let x ← fn (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)) = pure m₁
    rw [h, LawfulMonad.pure_bind, slotValMap_swapLoan_involutive]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem postDoneIdem_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite : List BackSlotKey) :
    let sw := swapSlotPair ℓ₁ ℓ₂; let swK := swapSlotKey ℓ₁ ℓ₂
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← post (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)
    PostDoneIdem m post' (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK) ↔
      PostDoneIdem (m.swapLoan ℓ₁ ℓ₂) post postOldOut postNewOut postOverwrite := by
  intro sw swK post'
  have hnew_fst : (postNewOut.map sw).map Prod.fst = (postNewOut.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have hfn_af :
      (∀ m_ext, SlotMapAllFired m_ext ((postNewOut.map sw).map Prod.fst) → PureRelayEq (post' m_ext) m_ext) ↔
      (∀ m_ext, SlotMapAllFired m_ext (postNewOut.map Prod.fst) → PureRelayEq (post m_ext) m_ext) := by
    rw [hnew_fst]; constructor
    · intro h m_ext hm
      have hm' : SlotMapAllFired (m_ext.swapLoan ℓ₁ ℓ₂) ((postNewOut.map Prod.fst).map swK) :=
        (allFired_map_swapK_iff ℓ₁ ℓ₂ (m_ext.swapLoan ℓ₁ ℓ₂) (postNewOut.map Prod.fst)).mpr
          (by simpa [slotValMap_swapLoan_involutive] using hm)
      simpa only [slotValMap_swapLoan_involutive] using
        (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post (m_ext.swapLoan ℓ₁ ℓ₂) (m_ext.swapLoan ℓ₁ ℓ₂)).mp (h _ hm')
    · intro h m_ext hm
      exact (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post m_ext m_ext).mpr
        (h _ ((allFired_map_swapK_iff ℓ₁ ℓ₂ m_ext (postNewOut.map Prod.fst)).mp hm))
  have hfn_nh :
      (∀ m_ext, ¬ SlotMapHasKeys m_ext (postOldOut.map sw) → PureRelayEq (post' m_ext) m_ext) ↔
      (∀ m_ext, ¬ SlotMapHasKeys m_ext postOldOut → PureRelayEq (post m_ext) m_ext) := by
    constructor
    · intro h m_ext hnh
      have hnh' : ¬ SlotMapHasKeys (m_ext.swapLoan ℓ₁ ℓ₂) (postOldOut.map sw) := fun hh => hnh (by
        simpa only [slotValMap_swapLoan_involutive] using (hasKeys_map_swapP_iff ℓ₁ ℓ₂ _ _).mp hh)
      simpa only [slotValMap_swapLoan_involutive] using
        (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post (m_ext.swapLoan ℓ₁ ℓ₂) (m_ext.swapLoan ℓ₁ ℓ₂)).mp (h _ hnh')
    · intro h m_ext hnh
      exact (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post m_ext m_ext).mpr
        (h _ fun hh => hnh ((hasKeys_map_swapP_iff ℓ₁ ℓ₂ _ _).mpr hh))
  unfold PostDoneIdem
  simp only [ne_eq, List.map_eq_nil_iff]
  exact or_congr
    (and_congr .rfl (and_congr (hnew_fst ▸ allFired_map_swapK_iff ℓ₁ ℓ₂ m (postNewOut.map Prod.fst)) hfn_af))
    (and_congr .rfl (and_congr .rfl (and_congr (overwritten_map_swapP_iff ℓ₁ ℓ₂ m postOldOut) hfn_nh)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem extends_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m₁ m₂ : SlotValMap ctx) :
    SlotMapExtends m₁ m₂ ↔ SlotMapExtends (m₁.swapLoan ℓ₁ ℓ₂) (m₂.swapLoan ℓ₁ ℓ₂) := by
  constructor
  · intro h k v hv; rw [slotValMap_swapLoan_apply] at hv ⊢; exact h _ v hv
  · intro h k v hv
    have := h (swapSlotKey ℓ₁ ℓ₂ k) v (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hv)
    rwa [slotValMap_swapLoan_apply, swapSlotKey_involutive] at this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem extendsExcept_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (ks : List BackSlotKey) (m₁ m₂ : SlotValMap ctx) :
    SlotMapExtendsExcept (ks.map (swapSlotKey ℓ₁ ℓ₂)) m₁ m₂ ↔
      SlotMapExtendsExcept ks (m₁.swapLoan ℓ₁ ℓ₂) (m₂.swapLoan ℓ₁ ℓ₂) := by
  constructor
  · intro h k hnot v hv
    rw [slotValMap_swapLoan_apply] at hv ⊢
    exact h _ (fun hm => hnot (by rw [mem_map_swapK_iff] at hm; simpa [swapSlotKey_involutive] using hm)) v hv
  · intro h k hnot v hv
    have := h (swapSlotKey ℓ₁ ℓ₂ k) (fun hm => hnot (List.mem_map.mpr ⟨_, hm, swapSlotKey_involutive _ _ _⟩)) v
      (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hv)
    rwa [slotValMap_swapLoan_apply, swapSlotKey_involutive] at this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem doneAt_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (b : BypassSig) :
    (swapBypassSig ℓ₁ ℓ₂ b).DoneAt m ↔ b.DoneAt (m.swapLoan ℓ₁ ℓ₂) := by
  simp only [BypassSig.DoneAt, swapBypassSig, BypassSig.map, allFired_map_swapK_iff,
    overwritten_map_swapP_iff]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem idleAt_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (b : BypassSig) :
    (swapBypassSig ℓ₁ ℓ₂ b).IdleAt m ↔ b.IdleAt (m.swapLoan ℓ₁ ℓ₂) := by
  simp only [BypassSig.IdleAt, swapBypassSig_doneKeys, disjoint_map_swapK_iff]
  simp only [swapBypassSig, BypassSig.map, List.mem_map]
  refine and_congr .rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hnone⟩
    exact ⟨p, hp, by simpa only [slotValMap_swapLoan_apply, swapSlotPair] using hnone⟩
  · rintro ⟨p, hp, hnone⟩
    exact ⟨swapSlotPair ℓ₁ ℓ₂ p, ⟨p, hp, rfl⟩,
      by simpa only [slotValMap_swapLoan_apply, swapSlotPair] using hnone⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem bypassReady_swapLoan_iff {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) (b : BypassSig) :
    BypassReady m (swapBypassSig ℓ₁ ℓ₂ b) ↔ BypassReady (m.swapLoan ℓ₁ ℓ₂) b :=
  or_congr (doneAt_swapLoan_iff ℓ₁ ℓ₂ m b) (idleAt_swapLoan_iff ℓ₁ ℓ₂ m b)

omit [LLBCBaseGS GF] in
theorem BackTree.swapLoan_involutive {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ℓ₁ ℓ₂ : LLBC.Loan) :
    ∀ t : BackTree ctx GF, (t.swapLoan ctx ℓ₁ ℓ₂).swapLoan ctx ℓ₁ ℓ₂ = t
  | .leaf u => by
    simp only [BackTree.swapLoan, List.map_map, Function.comp_def, swapSlotKey_involutive,
      swapSlotPair_involutive, List.map_id']
    congr 1; congr 1; funext m; simp [slotValMap_swapLoan_involutive]
  | .compose t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.swapLoan_involutive ℓ₁ ℓ₂ t₁, BackTree.swapLoan_involutive ℓ₁ ℓ₂ t₂]
  | .seq t₁ t₂ => by
    simp only [BackTree.swapLoan, BackTree.swapLoan_involutive ℓ₁ ℓ₂ t₁, BackTree.swapLoan_involutive ℓ₁ ℓ₂ t₂]
  | .preWrap pre preNewIn preOldIn preFired preInternal t => by
    simp only [BackTree.swapLoan, List.map_map, Function.comp_def, swapSlotKey_involutive,
      swapSlotPair_involutive, List.map_id', BackTree.swapLoan_involutive ℓ₁ ℓ₂ t]
    congr 1; funext m; simp [slotValMap_swapLoan_involutive]
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal => by
    simp only [BackTree.swapLoan, List.map_map, Function.comp_def, swapSlotKey_involutive,
      swapSlotPair_involutive, List.map_id', BackTree.swapLoan_involutive ℓ₁ ℓ₂ t]
    congr 1; funext m; simp [slotValMap_swapLoan_involutive]
  | .scopedPreWrap wrapFn coercions t => by
    simp only [BackTree.swapLoan, List.map_map, Function.comp_def, swapCoercion_involutive,
      List.map_id', BackTree.swapLoan_involutive ℓ₁ ℓ₂ t]
    congr 1; funext m; simp [slotValMap_swapLoan_involutive]
  | .bypass fn sig internalKeys => by
    simp only [BackTree.swapLoan, List.map_map, Function.comp_def, swapBypassSig_involutive,
      swapSlotKey_involutive, List.map_id']
    congr 1; funext m; simp [slotValMap_swapLoan_involutive]

end SwapPureHelpers

end BackTreeLoanSubstCore

end Aeneas.IrisWP
