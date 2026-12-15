/-
  One-Way DAG Backward-Closure Composition Core Helpers (`Aeneas.IrisWP.OwnStateDagComposeCore`).

  Companion core module extracted from `OwnStateDagCompose`:
  - **Section 1**: Pure fold/perm utilities, local `dagCompose_preMap` / `dagCompose_postMap`
      adapters, and entry-level `MergeAbs` cancellation (`dagCompose_mergeAbs_entries`).
  - **Section 2**: Parity-remapped `dagCompose_ectx` / `dagCompose_edges` and preservation of
      `EdgeResCtxWF` & `HandoffEdgesWF`.
-/
import Proofs.Aeneas.IrisWP.OwnStateDagCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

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

section DagComposeHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 1: Pure Fold/Perm Utilities, Pre/Post Adapters, & `MergeAbs` Cancellation -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_congr {α : Type} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans
      (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
    exact BI.sep_mono (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_split_pred {α : Type} (P : α → Bool) (Φ : α → IProp GF) :
    ∀ xs : List α,
      ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF}
        ([∗list] x ∈ xs.filter P, Φ x) ∗ ([∗list] x ∈ xs.filter (fun x => !P x), Φ x)
  | [] => by
    simp only [List.filter_nil]; iintro _; isplitl [] <;>
      (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
  | x :: xs => by
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hx, Hxs⟩
    icases dagCompose_bigSepL_split_pred P Φ xs $$ Hxs with ⟨H1, H2⟩
    by_cases hp : P x = true
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      isplitl [Hx H1]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx H1
      · iexact H2
    · have hpf : P x = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      isplitl [H1]; · iexact H1
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hx H2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_merge_pred {α : Type} (P : α → Bool) (Φ : α → IProp GF) :
    ∀ xs : List α,
      ([∗list] x ∈ xs.filter P, Φ x) ∗ ([∗list] x ∈ xs.filter (fun x => !P x), Φ x) ⊢@{IProp GF}
        ([∗list] x ∈ xs, Φ x)
  | [] => by
    simp only [List.filter_nil]; iintro ⟨_, _⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs => by
    by_cases hp : P x = true
    · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hx, H1'⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hx]; · iexact Hx
      iapply (dagCompose_bigSepL_merge_pred P Φ xs); iframe H1' H2
    · have hpf : P x = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      iintro ⟨H1, H2⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hx, H2'⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hx]; · iexact Hx
      iapply (dagCompose_bigSepL_merge_pred P Φ xs); iframe H1 H2'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_perm_of_nodup_iff {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], [], _, _, _ => .nil
  | [], y :: _, _, _, hiff => absurd ((hiff y).mpr (.head _)) (by simp)
  | x :: xs, ys, hnd_x, hnd_y, hiff => by
    rw [List.nodup_cons] at hnd_x
    have hx_ys : x ∈ ys := (hiff x).mp (.head _)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_ys
    have hperm_y : (ys₁ ++ x :: ys₂).Perm (x :: (ys₁ ++ ys₂)) := List.perm_middle
    have hnd_y' : (ys₁ ++ ys₂).Nodup :=
      (List.nodup_cons.mp ((hperm_y.nodup_iff).mp hnd_y)).2
    have hnot_y' : x ∉ ys₁ ++ ys₂ :=
      (List.nodup_cons.mp ((hperm_y.nodup_iff).mp hnd_y)).1
    have hiff' : ∀ z, z ∈ xs ↔ z ∈ ys₁ ++ ys₂ := fun z => by
      constructor
      · intro hz
        have hzx : z ≠ x := fun h => hnd_x.1 (h ▸ hz)
        have hmem := (hiff z).mp (.tail _ hz)
        rcases List.mem_cons.mp (hperm_y.subset hmem) with rfl | htl
        · exact absurd rfl hzx
        · exact htl
      · intro hz
        have hzx : z ≠ x := fun h => hnot_y' (h ▸ hz)
        have hmem := (hiff z).mpr (hperm_y.symm.subset (.tail _ hz))
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl hzx
        · exact htl
    exact (List.Perm.cons x (dagCompose_perm_of_nodup_iff hnd_x.2 hnd_y' hiff')).trans hperm_y.symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_backs_foldl_preMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (f : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx) (aid : AbsId),
      xs.Nodup →
      (xs.foldl (fun e cid => e.preMapBack cid (f cid)) env).backs aid =
        if aid ∈ xs then fun m => env.backs aid (f aid m) else env.backs aid
  | [], env, aid, _ => by simp
  | x :: xs, env, aid, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, dagCompose_backs_foldl_preMapBack f xs _ aid hnd.2]
    by_cases hmem : aid ∈ xs
    · have hne : aid ≠ x := fun h => hnd.1 (h ▸ hmem)
      simp [hmem, SymExecEnv.preMapBack, SymExecEnv.insertBack, hne]
    · simp only [hmem, ↓reduceIte, List.mem_cons]
      by_cases hax : aid = x
      · subst hax; simp [SymExecEnv.preMapBack, SymExecEnv.insertBack]
      · simp [hax, SymExecEnv.preMapBack, SymExecEnv.insertBack]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_backs_foldl_postMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (g : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx) (aid : AbsId),
      xs.Nodup →
      (xs.foldl (fun e pid => e.postMapBack pid (g pid)) env).backs aid =
        if aid ∈ xs then fun m => do let m_out ← env.backs aid m; pure (g aid m_out) else env.backs aid
  | [], env, aid, _ => by simp
  | x :: xs, env, aid, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, dagCompose_backs_foldl_postMapBack g xs _ aid hnd.2]
    by_cases hmem : aid ∈ xs
    · have hne : aid ≠ x := fun h => hnd.1 (h ▸ hmem)
      simp [hmem, SymExecEnv.postMapBack, SymExecEnv.insertBack, hne]
    · simp only [hmem, ↓reduceIte, List.mem_cons]
      by_cases hax : aid = x
      · subst hax; simp [SymExecEnv.postMapBack, SymExecEnv.insertBack]
      · simp [hax, SymExecEnv.postMapBack, SymExecEnv.insertBack]

theorem dagCompose_slotResEntry_union_left {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {k : BackSlotKey} {τ : SymTy} {m₁ m₂ : SlotValMap ctx} :
    SlotResEntry env ctx bridge L γt slotRes U k τ m₁ ⊢@{IProp GF}
      SlotResEntry env ctx bridge L γt slotRes U k τ (m₁.union m₂) := by
  unfold SlotResEntry
  iintro ⟨%a, %⟨hg, hrel⟩, Hpay⟩
  have his : (m₁ k).isSome = true := by
    unfold SlotValMap.getTyped? at hg
    cases hm : m₁ k with
    | none => rw [hm] at hg; cases hg
    | some _ => simp
  iexists a; isplitr
  · ipureintro; exact ⟨by rw [SlotValMap.getTyped?_congr (SlotValMap.union_eq_left his)]; exact hg, hrel⟩
  · iexact Hpay

theorem dagCompose_interpAbsInEntries_union_right {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {m₁ m₂ : SlotValMap ctx} {es : List AbsProjEntry}
    (hdisj : ∀ p ∈ es.flatMap absInKeysOfEntry, m₁ p.1 = none) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m₂ es ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (m₁.union m₂) es := by
  refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m₂ es).1.trans ?_
  refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (m₁.union m₂) es).2
  exact WireSlotBag_union_right hdisj

theorem dagCompose_wireSlotBag_proj_iff {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (m : SlotValMap ctx) (σ : SymId) (τ : SymTy) :
    ∀ rs : List RegionVar,
      WireSlotBag env ctx bridge L γt slotRes U
          (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)) m ⊣⊢@{IProp GF}
        ([∗list] r ∈ rs, match τ.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m
          | none => iprop(emp))
  | [] => by
    simp only [List.filterMap_nil, WireSlotBag_nil]
    exact (BigSepL.bigSepL_nil (PROP := IProp GF)).symm
  | r :: rs => by
    simp only [List.filterMap_cons]
    refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
    cases τ.giveBackSlotTy? [r] with
    | none =>
      dsimp only
      exact (dagCompose_wireSlotBag_proj_iff env ctx bridge L γt slotRes U m σ τ rs).trans BI.emp_sep.symm
    | some τ_s =>
      dsimp only
      refine (WireSlotBag_cons env ctx bridge L γt slotRes (.proj σ r, τ_s) _ m).trans ?_
      exact BI.sep_congr .rfl (dagCompose_wireSlotBag_proj_iff env ctx bridge L γt slotRes U m σ τ rs)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_emp {α : Type} :
    ∀ xs : List α, emp ⊢@{IProp GF} ([∗list] _x ∈ xs, iprop(emp))
  | [] => (BigSepL.bigSepL_nil (PROP := IProp GF)).2
  | _ :: xs => by
    exact BI.emp_sep.2.trans
      ((BI.sep_mono .rfl (dagCompose_bigSepL_emp xs)).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ _ => iprop(emp))).2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_perm_filter_ite {α : Type} [DecidableEq α]
    {xs ys : List α} (p : α → Bool) (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hiff : ∀ x, x ∈ ys ↔ x ∈ xs ∧ p x = true) :
    xs.Perm (ys ++ xs.filter fun x => !p x) :=
  dagCompose_perm_of_nodup_iff hnd_x
    (List.nodup_append.mpr ⟨hnd_y, hnd_x.filter _, fun x hx y hy => by
      have hpx := (hiff x).mp hx |>.2
      have hpy := (List.mem_filter.mp hy).2
      intro hxy; subst hxy; simp [hpx] at hpy⟩)
    fun x => by
      simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
      exact ⟨fun hx => by by_cases hpx : p x = true; exact Or.inl ((hiff x).mpr ⟨hx, hpx⟩); exact Or.inr ⟨hx, Bool.eq_false_iff.mpr hpx⟩,
        fun h => h.elim (fun hx => ((hiff x).mp hx).1) And.left⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_ite_split {α : Type} [DecidableEq α]
    {xs ys : List α} (p : α → Bool) (Φ : α → IProp GF)
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hiff : ∀ x, x ∈ ys ↔ x ∈ xs ∧ p x = true) :
    ([∗list] x ∈ xs, if p x then Φ x else iprop(emp)) ⊢@{IProp GF}
      ([∗list] x ∈ ys, Φ x) := by
  refine (BigSepL.bigSepL_perm (PROP := IProp GF) (dagCompose_perm_filter_ite p hnd_x hnd_y hiff)).1.trans ?_
  refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans ?_
  iintro ⟨Hy, _⟩
  iapply (dagCompose_bigSepL_congr
    (Φ := fun x => if p x then Φ x else iprop(emp)) (Ψ := Φ)
    fun x hx => by have hp := ((hiff x).mp hx).2; rw [hp]; exact .rfl)
  iexact Hy

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_bigSepL_ite_merge {α : Type} [DecidableEq α]
    {xs ys : List α} (p : α → Bool) (Φ : α → IProp GF)
    (hnd_x : xs.Nodup) (hnd_y : ys.Nodup)
    (hiff : ∀ x, x ∈ ys ↔ x ∈ xs ∧ p x = true) :
    ([∗list] x ∈ ys, Φ x) ⊢@{IProp GF}
      ([∗list] x ∈ xs, if p x then Φ x else iprop(emp)) := by
  iintro Hy
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (dagCompose_perm_filter_ite p hnd_x hnd_y hiff)).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hy]
  · iapply (dagCompose_bigSepL_congr
      (Φ := Φ) (Ψ := fun x => if p x then Φ x else iprop(emp))
      fun x hx => by have hp := ((hiff x).mp hx).2; rw [hp]; exact .rfl)
    iexact Hy
  · iapply (dagCompose_bigSepL_congr
      (Φ := fun _ => iprop(emp)) (Ψ := fun x => if p x then Φ x else iprop(emp))
      fun x hx => by
        have hf := (List.mem_filter.mp hx).2; simp only [Bool.not_eq_true'] at hf
        rw [hf]; exact .rfl)
    iapply dagCompose_bigSepL_emp; itrivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_absOut_nonEdge (es : List AbsProjEntry) (p : BackSlotKey × SymTy)
    (pa ca : AbsId) (ia : Nat) (hp : p ∈ es.flatMap absOutKeysOfEntry) : p.1 ≠ .edge pa ca ia := by
  intro hc; rcases List.mem_flatMap.mp hp with ⟨e, _, hpe⟩
  cases e with
  | borrowMut _ v =>
    simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
    rcases hpe with ⟨_, _, h⟩; rw [← h] at hc; cases hc
  | projBorrows _ _ _ =>
    simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, h⟩; rw [← h] at hc; cases hc
  | symProj _ _ _ isLoan =>
    cases isLoan
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, h⟩; rw [← h] at hc; cases hc
    · simp [absOutKeysOfEntry] at hpe
  | _ => simp [absOutKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_absIn_nonEdge (es : List AbsProjEntry) (p : BackSlotKey × SymTy)
    (pa ca : AbsId) (ia : Nat) (hp : p ∈ es.flatMap absInKeysOfEntry) : p.1 ≠ .edge pa ca ia := by
  intro hc; rcases List.mem_flatMap.mp hp with ⟨e, _, hpe⟩
  cases e with
  | loanMut _ _ => simp [absInKeysOfEntry] at hpe; rw [hpe] at hc; cases hc
  | projLoans _ _ _ =>
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, h⟩; rw [← h] at hc; cases hc
  | symProj _ _ _ isLoan =>
    cases isLoan
    · simp [absInKeysOfEntry] at hpe
    · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, h⟩; rw [← h] at hc; cases hc
  | _ => simp [absInKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_nonEdge_key_disj_outWires {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {A : RegionAbs} {w : List (BackSlotKey × SymTy)} {ret : List BackSlotKey} {m : SlotValMap ctx}
    (hm : OutputKeyDom A w ret m) {p : BackSlotKey × SymTy}
    (hnon : ∀ pa ca ia, p.1 ≠ .edge pa ca ia)
    (hnotA : p.1 ∉ (absOutKeys A).map Prod.fst)
    (hnotW : p.1 ∉ w.map Prod.fst)
    (hnotRet : p.1 ∉ ret) : m p.1 = none := by
  refine OutputKeyDom_none_of_not_mem hm hnon ?_
  intro h; simp only [List.mem_append, List.map_append] at h
  exact h.elim (fun h1 => h1.elim hnotA hnotW) hnotRet

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_absOut_isLoanOrProj {es : List AbsProjEntry} {p : BackSlotKey × SymTy}
    (hp : p ∈ es.flatMap absOutKeysOfEntry) : (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  rcases List.mem_flatMap.mp hp with ⟨e, _, hpe⟩
  cases e with
  | borrowMut _ v =>
    simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
    rcases hpe with ⟨_, _, h⟩; rw [← h]; exact Or.inl ⟨_, rfl⟩
  | projBorrows _ _ _ =>
    simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, h⟩; rw [← h]; exact Or.inr ⟨_, _, rfl⟩
  | symProj _ _ _ isLoan =>
    cases isLoan
    · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, h⟩; rw [← h]; exact Or.inr ⟨_, _, rfl⟩
    · simp [absOutKeysOfEntry] at hpe
  | _ => simp [absOutKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_absIn_isLoanOrProj {es : List AbsProjEntry} {p : BackSlotKey × SymTy}
    (hp : p ∈ es.flatMap absInKeysOfEntry) : (∃ ℓ, p.1 = .loan ℓ) ∨ (∃ σ r, p.1 = .proj σ r) := by
  rcases List.mem_flatMap.mp hp with ⟨e, _, hpe⟩
  cases e with
  | loanMut _ _ => simp [absInKeysOfEntry] at hpe; rw [hpe]; exact Or.inl ⟨_, rfl⟩
  | projLoans _ _ _ =>
    simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
    rcases hpe with ⟨_, _, _, _, h⟩; rw [← h]; exact Or.inr ⟨_, _, rfl⟩
  | symProj _ _ _ isLoan =>
    cases isLoan
    · simp [absInKeysOfEntry] at hpe
    · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, h⟩; rw [← h]; exact Or.inr ⟨_, _, rfl⟩
  | _ => simp [absInKeysOfEntry] at hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_wire_key_not_mem_absOut {k : BackSlotKey}
    (hk : (∃ ℓ r, k = .loanInner ℓ r) ∨ (∃ ℓ r, k = .outerToPipe ℓ r))
    (A : RegionAbs) : k ∉ (absOutKeys A).map Prod.fst := by
  intro h; simp only [List.mem_map] at h; rcases h with ⟨q, hq, rfl⟩
  unfold absOutKeys at hq
  rcases dagCompose_absOut_isLoanOrProj hq with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
    rcases hk with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> rw [h] at h2 <;> cases h2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_absKey_not_mem_outWires {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (aid : AbsId) {k : BackSlotKey}
    (hk : (∃ ℓ, k = .loan ℓ) ∨ (∃ σ r, k = .proj σ r)) :
    k ∉ (ectx.outWiresOf aid).map Prod.fst := by
  intro h; simp only [List.mem_map, EdgeResCtx.outWiresOf, List.mem_append] at h
  rcases h with ⟨q, hq, rfl⟩
  rcases hq with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;>
    rcases hk with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- Local pre-map adapter for `OwnAbsDagEntry` (used for waiting children `remapChildEdgeIn`). -/
theorem dagCompose_preMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {env_exec env' : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs : List AbsEntryFrac}
    (f : SlotValMap ctx → SlotValMap ctx)
    (hid : A'.id = A.id)
    (hent : A'.entries = A.entries)
    (hback : env'.backs A'.id = fun m => env_exec.backs A.id (f m))
    (hf_nonEdge : ∀ m k, (∀ p c i, k ≠ .edge p c i) → f m k = m k)
    (hwin_eq : ectx'.inWiresOf A'.id = ectx.inWiresOf A.id)
    (hwout_eq : ectx'.outWiresOf A'.id = ectx.outWiresOf A.id)
    (hret_sub : ∀ k ∈ ectx.retiredWires A.id, k ∈ ectx'.retiredWires A'.id)
    (hcons_perm : (ectx.consumers A.id).Perm (ectx'.consumers A'.id))
    (hpar : ∀ m, ([∗list] pid ∈ A'.parents, ectx'.edgeRes pid A'.id m) ⊢@{IProp GF}
      ([∗list] pid ∈ A.parents, ectx.edgeRes pid A.id (f m)))
    (hcres : ∀ cid ∈ ectx.consumers A.id, ∀ m,
      ectx.edgeRes A.id cid m ⊢@{IProp GF} ectx'.edgeRes A'.id cid m)
    (hexIn : ∀ m, ([∗list] p ∈ edgesExtraIn edges' A'.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 (f m)))
    (hexOut : ∀ m, ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges' A'.id, p.2 m)) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' A' fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hh, %hlen, Hw⟩
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; rw [hent]; exact hlen
  iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
  have hin_f : InterpAbsInEntries env ctx bridge L γt slotRes U m_in A'.entries ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (f m_in) A.entries := by
    rw [hent]
    refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A.entries).1.trans ?_
    refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes (f m_in) A.entries).2
    refine (WireSlotBag_congr_map fun p hp => ?_).1
    exact (hf_nonEdge m_in p.1 (fun _ _ _ hc => by
      simp only [List.mem_flatMap] at hp; rcases hp with ⟨e, _, hpe⟩
      cases e with
      | loanMut _ _ => simp [absInKeysOfEntry] at hpe; rw [hpe] at hc; cases hc
      | projLoans _ _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hq⟩; rw [← hq] at hc; cases hc
      | symProj _ _ _ isLoan =>
        cases isLoan
        · simp [absInKeysOfEntry] at hpe
        · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
          rcases hpe with ⟨_, _, _, _, hq⟩; rw [← hq] at hc; cases hc
      | _ => simp [absInKeysOfEntry] at hpe)).symm
  have hwin_f : WireSlotBag env ctx bridge L γt slotRes U (ectx'.inWiresOf A'.id) m_in ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A.id) (f m_in) := by
    rw [hwin_eq]
    refine (WireSlotBag_congr_map fun p hp => ?_).1
    exact (hf_nonEdge m_in p.1 (fun _ _ _ hc => by
      simp only [EdgeResCtx.inWiresOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc)).symm
  ihave Hin' := hin_f $$ Hin; ihave Hwin' := hwin_f $$ Hwin
  ihave Hpar' := hpar m_in $$ Hpar; ihave HexIn' := hexIn m_in $$ HexIn
  irevert Hwp; rw [hback]; iintro Hwp
  imod Hw $$ %(f m_in) %TermPost %Ψ Hh' Hpool Hin' Hwin' Hpar' HexIn' Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  imodintro; iexists m_out
  isplitr
  · ipureintro
    refine OutputKeyDom_mono hid (fun k hk => ?_) hdom
    simp only [List.mem_append, List.map_append, absOutKeys, hent, hwout_eq] at hk ⊢
    exact hk.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (hret_sub k h2))
  rw [hent, hwout_eq]
  iframe Hpool' Hout Hwout Hψ
  isplitl [Hcons]
  · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hcons_perm).1
    iapply (dagCompose_bigSepL_congr fun cid hc => hcres cid hc m_out); iexact Hcons
  · iapply (hexOut m_out); iexact HexOut

/-- Local post-map adapter for `OwnAbsDagEntry` (used for surviving parents `remapParentEdgeOut`). -/
theorem dagCompose_postMap {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx ectx' : EdgeResCtx ctx GF}
    {env_exec env' : SymExecEnv ctx} {edges edges' : List (HandoffEdge ctx GF)}
    {A A' : RegionAbs} {fs : List AbsEntryFrac}
    (g : SlotValMap ctx → SlotValMap ctx)
    (_hid : A'.id = A.id)
    (hent : A'.entries = A.entries)
    (hpar_eq : A'.parents = A.parents)
    (hback : env'.backs A'.id = fun m => do let m_out ← env_exec.backs A.id m; pure (g m_out))
    (hg_dom : ∀ m_out, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      OutputKeyDom A' (ectx'.outWiresOf A'.id) (ectx'.retiredWires A'.id) (g m_out))
    (hg_nonEdge : ∀ m k, (∀ p c i, k ≠ .edge p c i) → g m k = m k)
    (hwin_eq : ectx'.inWiresOf A'.id = ectx.inWiresOf A.id)
    (hwout_eq : ectx'.outWiresOf A'.id = ectx.outWiresOf A.id)
    (hpar : ∀ pid ∈ A.parents, ∀ m,
      ectx'.edgeRes pid A'.id m ⊢@{IProp GF} ectx.edgeRes pid A.id m)
    (hcons : ∀ m_out, OutputKeyDom A (ectx.outWiresOf A.id) (ectx.retiredWires A.id) m_out →
      ([∗list] cid ∈ ectx.consumers A.id, ectx.edgeRes A.id cid m_out) ⊢@{IProp GF}
      ([∗list] cid ∈ ectx'.consumers A'.id, ectx'.edgeRes A'.id cid (g m_out)))
    (hexIn : ∀ m, ([∗list] p ∈ edgesExtraIn edges' A'.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraIn edges A.id, p.2 m))
    (hexOut : ∀ m_out,
      ([∗list] p ∈ edgesExtraOut edges A.id, p.2 m_out) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut edges' A'.id, p.2 (g m_out))) :
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' A' fs := by
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨%held, Hh, %hlen, Hw⟩
  iexists held; isplitl [Hh]; · iexact Hh
  isplitr; · ipureintro; rw [hent]; exact hlen
  iintro %m_in %TermPost %Ψ Hh' Hpool Hin Hwin Hpar HexIn Hwp
  rw [hent, hwin_eq, hpar_eq]
  ihave Hpar' := (dagCompose_bigSepL_congr fun pid hp => hpar pid hp m_in) $$ Hpar
  ihave HexIn' := hexIn m_in $$ HexIn
  irevert Hwp; rw [hback, _root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
  imod Hw $$ %m_in %TermPost
      %(fun m_out => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost (pure (g m_out)) Ψ)
      Hh' Hpool Hin Hwin Hpar' HexIn' Hwp with
    ⟨%m_out, %hdom, Hpool', Hout, Hwout, Hcons, HexOut, Hψ⟩
  irevert Hψ; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hψ
  imod Hψ with Hψ'
  imodintro; iexists g m_out
  isplitr; · ipureintro; exact hg_dom m_out hdom
  have hout_g : InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U m_out A.entries fs ⊢@{IProp GF}
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes U (g m_out) A.entries fs := by
    refine (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs hlen).1.trans ?_
    refine .trans ?_ (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes (g m_out) A.entries fs hlen).2
    exact (WireSlotBag_congr_map fun p hp => (hg_nonEdge m_out p.1 (dagCompose_absOut_nonEdge A.entries p · · · hp)).symm).1
  have hwout_g : WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) m_out ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (ectx.outWiresOf A.id) (g m_out) := by
    refine (WireSlotBag_congr_map fun p hp => (hg_nonEdge m_out p.1 (fun _ _ _ hc => by
      simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hc)).symm).1
  rw [hwout_eq]
  iframe Hpool' Hψ'
  isplitl [Hout]; · iapply hout_g; iexact Hout
  isplitl [Hwout]; · iapply hwout_g; iexact Hwout
  isplitl [Hcons]; · iapply (hcons m_out hdom); iexact Hcons
  · iapply (hexOut m_out); iexact HexOut

theorem dagCompose_mem_removeAbs2_iff {Ω : SymState} {id₁ id₂ : AbsId} {C : RegionAbs} :
    C ∈ ((Ω.removeAbs id₁).removeAbs id₂).abs ↔ C ∈ Ω.abs ∧ C.id ≠ id₁ ∧ C.id ≠ id₂ := by
  simp only [SymState.removeAbs, List.mem_filter, bne_iff_ne, and_assoc]

private theorem mem_append_mid {α : Type} {x : α} {pre suf : List α} :
    x ∈ pre ++ [x] ++ suf := by simp

theorem dagCompose_inEntries_insert_emp_mid {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {m : SlotValMap ctx}
    {pre suf surv es : List AbsProjEntry} {e : AbsProjEntry}
    (hes : es = pre ++ [e] ++ suf)
    (hemp : InterpAbsInEntry env ctx bridge L γt slotRes U m e = iprop(emp))
    (h : InterpAbsInEntries env ctx bridge L γt slotRes U m surv ⊢@{IProp GF}
         InterpAbsInEntries env ctx bridge L γt slotRes U m (pre ++ suf)) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m surv ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U m es :=
  h.trans (by
    rw [hes]; unfold InterpAbsInEntries
    refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hp, Hs⟩; iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hp]
    · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]; · iexact Hp
      iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; rw [hemp]; itrivial
    · iexact Hs)

theorem dagCompose_wireSlotBag_drop_mid {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {C : RegionAbs} {pre suf : List AbsProjEntry} {e : AbsProjEntry} (m : SlotValMap ctx)
    (hes : C.entries = pre ++ [e] ++ suf) :
    WireSlotBag env ctx bridge L γt slotRes U (absOutKeys C) m ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U (absOutKeys { C with entries := pre ++ suf }) m ∗
      WireSlotBag env ctx bridge L γt slotRes U (absOutKeysOfEntry e) m := by
  have hsp : absOutKeys C = pre.flatMap absOutKeysOfEntry ++ absOutKeysOfEntry e ++ suf.flatMap absOutKeysOfEntry := by
    unfold absOutKeys; rw [hes, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hsp]; iintro H
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).1 $$ H with ⟨Hpm, Hs⟩
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).1 $$ Hpm with ⟨Hp, Hm⟩
  isplitr [Hm]
  · have hsub : absOutKeys { C with entries := pre ++ suf } = pre.flatMap absOutKeysOfEntry ++ suf.flatMap absOutKeysOfEntry := by
      unfold absOutKeys; rw [List.flatMap_append]
    rw [hsub]; iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m).2; iframe Hp Hs
  · iexact Hm

theorem dagCompose_inEntries_insert_mid {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {L : LLBC.Loan → LLBC.Loan}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {m : SlotValMap ctx}
    {pre suf es : List AbsProjEntry} {e : AbsProjEntry}
    (hes : es = pre ++ [e] ++ suf) :
    InterpAbsInEntries env ctx bridge L γt slotRes U m (pre ++ suf) ∗
      InterpAbsInEntry env ctx bridge L γt slotRes U m e ⊢@{IProp GF}
    InterpAbsInEntries env ctx bridge L γt slotRes U m es := by
  rw [hes]; unfold InterpAbsInEntries
  iintro ⟨Hps, He⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hps with ⟨Hp, Hs⟩
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp He]
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [Hp]; · iexact Hp
    iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact He
  · iexact Hs

/-- Inductive `MergeAbs` entry-level decomposition using `WireSlotBag` (`union`, `mutCancel`,
    `shrCancel`, `projCancel`): splits `A_merged.entries = surv₁ ++ surv₂`, feeds `surv₂` into
    `A₂.entries`, splits `A₂`'s outputs into cancelled `B₁` inputs (on `m_out₂.union m_in₁`) +
    surviving `surv₂` outputs, and drops cancelled `B₁` entries on `B₁`'s outputs. -/
theorem dagCompose_mergeAbs_entries {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    {B₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs B₁ A₂ A_merged)
    (hnoUncancMut : ∀ ℓ, B₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hmut_compat : ∀ ℓ ty v, .loanMut ℓ ty ∈ B₁.entries → .borrowMut ℓ v ∈ A₂.entries →
      v.hasNoLoansOrBorrows = true → A_merged.containsLoanMut ℓ = false →
      ∃ τ₂, v.absBorrowMutPointeeTy? = some τ₂ ∧
        ∀ m : SlotValMap ctx, SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ₂ m ⊢@{IProp GF}
          SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m)
    (hproj_compat : ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ B₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries →
      projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      ∀ m : SlotValMap ctx,
        ([∗list] r ∈ R₂, match τ₂.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        ([∗list] r ∈ R₁, match τ₁.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp))) :
    ∃ (surv₁ surv₂ : List AbsProjEntry),
      A_merged.entries = surv₁ ++ surv₂ ∧
      (∀ p ∈ surv₁.flatMap absInKeysOfEntry, p ∈ absInKeys B₁) ∧
      (∀ p ∈ surv₁.flatMap absOutKeysOfEntry, p ∈ absOutKeys B₁) ∧
      (∀ p ∈ surv₂.flatMap absInKeysOfEntry, p ∈ absInKeys A₂) ∧
      (∀ p ∈ surv₂.flatMap absOutKeysOfEntry, p ∈ absOutKeys A₂) ∧
      (∀ m_in : SlotValMap ctx,
        InterpAbsInEntries env ctx bridge L γt slotRes U m_in surv₂ ⊢@{IProp GF}
          InterpAbsInEntries env ctx bridge L γt slotRes U m_in A₂.entries) ∧
      (∀ (m_out₂ m_in₁ : SlotValMap ctx),
        (∀ p ∈ surv₁.flatMap absInKeysOfEntry, m_out₂ p.1 = none) →
        InterpAbsInEntries env ctx bridge L γt slotRes U m_in₁ surv₁ ∗
          WireSlotBag env ctx bridge L γt slotRes U (absOutKeys A₂) m_out₂ ⊢@{IProp GF}
        InterpAbsInEntries env ctx bridge L γt slotRes U (m_out₂.union m_in₁) B₁.entries ∗
          WireSlotBag env ctx bridge L γt slotRes U (surv₂.flatMap absOutKeysOfEntry) m_out₂) ∧
      (∀ (m_out₁ : SlotValMap ctx),
        WireSlotBag env ctx bridge L γt slotRes U (absOutKeys B₁) m_out₁ ⊢@{IProp GF}
          WireSlotBag env ctx bridge L γt slotRes U (surv₁.flatMap absOutKeysOfEntry) m_out₁) := by
  induction hm with
  | union C₁ C₂ newId _ _ _ =>
    refine ⟨C₁.entries, C₂.entries, rfl, (fun _ h => h), (fun _ h => h), (fun _ h => h), (fun _ h => h),
      (fun _ => .rfl), ?_, fun _ => .rfl⟩
    intro m_out₂ m_in₁ hdisj
    iintro ⟨Hin₁, Hout₂⟩
    isplitl [Hin₁]
    · iapply (dagCompose_interpAbsInEntries_union_right hdisj); iexact Hin₁
    · irevert Hout₂; unfold absOutKeys; iintro Hout₂; iexact Hout₂
  | @mutCancel C₁ C₂ A ℓ ty v pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hplain _ ih =>
    have h1_sub : ∀ e ∈ pre₁ ++ suf₁, e ∈ C₁.entries := fun e he => by
      rw [hes₁]; simp only [List.mem_append] at he ⊢; exact he.elim (fun a => Or.inl (Or.inl a)) Or.inr
    have h2_sub : ∀ e ∈ pre₂ ++ suf₂, e ∈ C₂.entries := fun e he => by
      rw [hes₂]; simp only [List.mem_append] at he ⊢; exact he.elim (fun a => Or.inl (Or.inl a)) Or.inr
    have hno_sub : ∀ ℓ', ({ C₁ with entries := pre₁ ++ suf₁ } : RegionAbs).containsLoanMut ℓ' = true →
        ({ C₂ with entries := pre₂ ++ suf₂ } : RegionAbs).containsBorrowMut ℓ' = true → A.containsLoanMut ℓ' = false :=
      fun ℓ' h1' h2' => by
        obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp h1'; obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp h2'
        exact hnoUncancMut ℓ' (List.any_eq_true.mpr ⟨e₁, h1_sub e₁ he₁, hc₁⟩) (List.any_eq_true.mpr ⟨e₂, h2_sub e₂ he₂, hc₂⟩)
    obtain ⟨surv₁, surv₂, hm_eq, h1in, h1out, h2in, h2out, h_in2, h_step, h_out1⟩ :=
      ih hno_sub (fun ℓ' ty' v' h1' h2' => hmut_compat ℓ' ty' v' (h1_sub _ h1') (h2_sub _ h2'))
        (fun σ τ₁ R₁ τ₂ R₂ h1' h2' => hproj_compat σ τ₁ R₁ τ₂ R₂ (h1_sub _ h1') (h2_sub _ h2'))
    have h1_mem : .loanMut ℓ ty ∈ C₁.entries := by rw [hes₁]; exact mem_append_mid
    have h2_mem : .borrowMut ℓ v ∈ C₂.entries := by rw [hes₂]; exact mem_append_mid
    obtain ⟨τ₂, hτ₂, hconv⟩ := hmut_compat ℓ ty v h1_mem h2_mem hplain (hnoUncancMut ℓ
      (List.any_eq_true.mpr ⟨_, h1_mem, by simp [AbsProjEntry.containsLoanMut]⟩)
      (List.any_eq_true.mpr ⟨_, h2_mem, by simp [AbsProjEntry.containsBorrowMut]⟩))
    refine ⟨surv₁, surv₂, hm_eq,
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h1in p hp); exact List.mem_flatMap.mpr ⟨e, h1_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h1out p hp); exact List.mem_flatMap.mpr ⟨e, h1_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2in p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2out p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun m_in => dagCompose_inEntries_insert_emp_mid hes₂ rfl (h_in2 m_in)),
      fun m_out₂ m_in₁ hdisj => by
        iintro ⟨Hin₁, Hout₂⟩
        icases dagCompose_wireSlotBag_drop_mid m_out₂ hes₂ $$ Hout₂ with ⟨Hsub, Hm⟩
        icases h_step m_out₂ m_in₁ hdisj $$ [Hin₁ Hsub] with ⟨Hin₁', Hsurv₂⟩; · iframe Hin₁ Hsub
        isplitr [Hsurv₂]
        · iapply (dagCompose_inEntries_insert_mid hes₁)
          isplitl [Hin₁']; · iexact Hin₁'
          dsimp only [InterpAbsInEntry]
          irevert Hm; simp only [absOutKeysOfEntry, hτ₂, Option.toList_some, List.map_cons, List.map_nil]
          iintro Hm; icases (WireSlotBag_cons env ctx bridge L γt slotRes (.loan ℓ, τ₂) [] m_out₂).1 $$ Hm with ⟨Hslot, _⟩
          iapply dagCompose_slotResEntry_union_left; iapply (hconv m_out₂); iexact Hslot
        · iexact Hsurv₂,
      fun m_out₁ => .trans (by
        have hsp : absOutKeys C₁ = (pre₁ ++ suf₁).flatMap absOutKeysOfEntry := by
          unfold absOutKeys; rw [hes₁, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
          simp [absOutKeysOfEntry, List.flatMap_append]
        rw [hsp]; exact .rfl) (h_out1 m_out₁)⟩
  | @shrCancel C₁ C₂ A ℓ snap ty pre₂ suf₂ hloan hes₂ _ ih =>
    have h2_sub : ∀ e ∈ pre₂ ++ suf₂, e ∈ C₂.entries := fun e he => by
      rw [hes₂]; simp only [List.mem_append] at he ⊢; exact he.elim (fun a => Or.inl (Or.inl a)) Or.inr
    have hno_sub : ∀ ℓ', C₁.containsLoanMut ℓ' = true →
        ({ C₂ with entries := pre₂ ++ suf₂ } : RegionAbs).containsBorrowMut ℓ' = true → A.containsLoanMut ℓ' = false :=
      fun ℓ' h1' h2' => by
        obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp h2'
        exact hnoUncancMut ℓ' h1' (List.any_eq_true.mpr ⟨e₂, h2_sub e₂ he₂, hc₂⟩)
    obtain ⟨surv₁, surv₂, hm_eq, h1in, h1out, h2in, h2out, h_in2, h_step, h_out1⟩ :=
      ih hno_sub (fun ℓ' ty' v' h1' h2' => hmut_compat ℓ' ty' v' h1' (h2_sub _ h2'))
        (fun σ τ₁ R₁ τ₂ R₂ h1' h2' => hproj_compat σ τ₁ R₁ τ₂ R₂ h1' (h2_sub _ h2'))
    refine ⟨surv₁, surv₂, hm_eq, h1in, h1out,
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2in p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2out p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun m_in => dagCompose_inEntries_insert_emp_mid hes₂ rfl (h_in2 m_in)),
      fun m_out₂ m_in₁ hdisj => by
        have hsp : absOutKeys C₂ = (pre₂ ++ suf₂).flatMap absOutKeysOfEntry := by
          unfold absOutKeys; rw [hes₂, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
          simp [absOutKeysOfEntry, List.flatMap_append]
        rw [hsp]; exact h_step m_out₂ m_in₁ hdisj,
      h_out1⟩
  | @projCancel C₁ C₂ A σ τ₁ τ₂ R₁ R₂ pre₁ suf₁ pre₂ suf₂ hes₁ hes₂ hmatch _ ih =>
    have h1_sub : ∀ e ∈ pre₁ ++ suf₁, e ∈ C₁.entries := fun e he => by
      rw [hes₁]; simp only [List.mem_append] at he ⊢; exact he.elim (fun a => Or.inl (Or.inl a)) Or.inr
    have h2_sub : ∀ e ∈ pre₂ ++ suf₂, e ∈ C₂.entries := fun e he => by
      rw [hes₂]; simp only [List.mem_append] at he ⊢; exact he.elim (fun a => Or.inl (Or.inl a)) Or.inr
    have hno_sub : ∀ ℓ', ({ C₁ with entries := pre₁ ++ suf₁ } : RegionAbs).containsLoanMut ℓ' = true →
        ({ C₂ with entries := pre₂ ++ suf₂ } : RegionAbs).containsBorrowMut ℓ' = true → A.containsLoanMut ℓ' = false :=
      fun ℓ' h1' h2' => by
        obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp h1'; obtain ⟨e₂, he₂, hc₂⟩ := List.any_eq_true.mp h2'
        exact hnoUncancMut ℓ' (List.any_eq_true.mpr ⟨e₁, h1_sub e₁ he₁, hc₁⟩) (List.any_eq_true.mpr ⟨e₂, h2_sub e₂ he₂, hc₂⟩)
    obtain ⟨surv₁, surv₂, hm_eq, h1in, h1out, h2in, h2out, h_in2, h_step, h_out1⟩ :=
      ih hno_sub (fun ℓ' ty' v' h1' h2' => hmut_compat ℓ' ty' v' (h1_sub _ h1') (h2_sub _ h2'))
        (fun σ' τ₁' R₁' τ₂' R₂' h1' h2' => hproj_compat σ' τ₁' R₁' τ₂' R₂' (h1_sub _ h1') (h2_sub _ h2'))
    have hconv := hproj_compat σ τ₁ R₁ τ₂ R₂ (by rw [hes₁]; exact mem_append_mid) (by rw [hes₂]; exact mem_append_mid) hmatch
    refine ⟨surv₁, surv₂, hm_eq,
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h1in p hp); exact List.mem_flatMap.mpr ⟨e, h1_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h1out p hp); exact List.mem_flatMap.mpr ⟨e, h1_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2in p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun p hp => by obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp (h2out p hp); exact List.mem_flatMap.mpr ⟨e, h2_sub e he, hpe⟩),
      (fun m_in => dagCompose_inEntries_insert_emp_mid hes₂ rfl (h_in2 m_in)),
      fun m_out₂ m_in₁ hdisj => by
        iintro ⟨Hin₁, Hout₂⟩
        icases dagCompose_wireSlotBag_drop_mid m_out₂ hes₂ $$ Hout₂ with ⟨Hsub, Hm⟩
        icases h_step m_out₂ m_in₁ hdisj $$ [Hin₁ Hsub] with ⟨Hin₁', Hsurv₂⟩; · iframe Hin₁ Hsub
        isplitr [Hsurv₂]
        · iapply (dagCompose_inEntries_insert_mid hes₁)
          isplitl [Hin₁']; · iexact Hin₁'
          dsimp only [InterpAbsInEntry]; irevert Hm; dsimp only [absOutKeysOfEntry]; iintro Hm
          iapply (BI.entails_trans (dagCompose_wireSlotBag_proj_iff env ctx bridge L γt slotRes U m_out₂ σ τ₂ R₂).1
            ((hconv m_out₂).trans (dagCompose_bigSepL_congr fun r _ => by
              cases τ₁.giveBackSlotTy? [r] with | none => exact .rfl | some _ => exact dagCompose_slotResEntry_union_left)))
          iexact Hm
        · iexact Hsurv₂,
      fun m_out₁ => .trans (by
        have hsp : absOutKeys C₁ = (pre₁ ++ suf₁).flatMap absOutKeysOfEntry := by
          unfold absOutKeys; rw [hes₁, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
          simp [absOutKeysOfEntry, List.flatMap_append]
        rw [hsp]; exact .rfl) (h_out1 m_out₁)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_mergeAbs_props :
    ∀ {B₁ B₂ A : RegionAbs}, MergeAbs B₁ B₂ A →
      A.regions = (B₁.regions ++ B₂.regions).eraseDups ∧
      A.parents = ((B₁.parents ++ B₂.parents).filter
        (fun id => id != B₁.id && id != B₂.id && id != A.id)).eraseDups ∧
      A.canEnd = (B₁.canEnd && B₂.canEnd) ∧
      B₁.id ≠ B₂.id ∧
      B₁.id ∉ B₂.parents ∧ B₂.id ∉ B₁.parents ∧
      A.parents.Nodup ∧ A.id ∉ A.parents
  | _, _, _, .union _ _ _ hne hwaits _ =>
    ⟨rfl, rfl, rfl, hne, hwaits.1, hwaits.2, cntNoDup_eraseDups _ _ (Nat.le_refl _),
      fun hm => by have hf := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2; simp at hf⟩
  | _, _, _, .mutCancel _ _ _ ih => by simpa using dagCompose_mergeAbs_props ih
  | _, _, _, .shrCancel _ _ ih => by simpa using dagCompose_mergeAbs_props ih
  | _, _, _, .projCancel _ _ _ ih => by simpa using dagCompose_mergeAbs_props ih

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_mem_merged_parents_iff {B₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs B₁ A₂ A_merged) {p : AbsId} :
    p ∈ A_merged.parents ↔ (p ∈ B₁.parents ∨ p ∈ A₂.parents) ∧ p ≠ B₁.id ∧ p ≠ A₂.id ∧ p ≠ A_merged.id := by
  have h := dagCompose_mergeAbs_props hm
  rw [h.2.1, List.mem_eraseDups, List.mem_filter, List.mem_append]
  simp only [Bool.and_eq_true, bne_iff_ne, and_assoc]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_abs_eq_of_id_eq :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.id).Nodup →
      ∀ {A B : RegionAbs}, A ∈ xs → B ∈ xs → A.id = B.id → A = B
  | [], _, _, _, hA, _, _ => by cases hA
  | x :: xs, hnd, A, B, hA, hB, hid => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact absurd (hid ▸ List.mem_map.mpr ⟨B, hB', rfl⟩) hnd.1
    · exact absurd (hid.symm ▸ List.mem_map.mpr ⟨A, hA', rfl⟩) hnd.1
    · exact dagCompose_abs_eq_of_id_eq hnd.2 hA' hB' hid

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_mergeAbs_borrows_surv_or_loan :
    ∀ {B₁ A₂ A_merged : RegionAbs}, MergeAbs B₁ A₂ A_merged →
      (∀ ℓ v, .borrowMut ℓ v ∈ B₁.entries → .borrowMut ℓ v ∈ A_merged.entries) ∧
      (∀ e₂ ∈ A₂.entries,
        (∀ σ τ₂ R₂, e₂ = .projBorrows σ τ₂ R₂ →
          e₂ ∈ A_merged.entries ∨ ∃ τ₁ R₁, .projLoans σ τ₁ R₁ ∈ B₁.entries) ∧
        (∀ σ τ₂ R₂, e₂ = .symProj σ τ₂ R₂ false → e₂ ∈ A_merged.entries) ∧
        (∀ ℓ v, e₂ = .borrowMut ℓ v →
          e₂ ∈ A_merged.entries ∨ (B₁.containsLoanMut ℓ = true ∧ A₂.containsBorrowMut ℓ = true)))
  | _, _, _, .union C₁ C₂ newId _ _ _ =>
    ⟨fun _ _ h => List.mem_append_left _ h,
     fun e₂ he₂ => ⟨fun _ _ _ _ => Or.inl (List.mem_append_right _ he₂),
       fun _ _ _ _ => List.mem_append_right _ he₂,
       fun _ _ _ => Or.inl (List.mem_append_right _ he₂)⟩⟩
  | _, _, _, .mutCancel hes₁ hes₂ _ hrest => by
    have ih := dagCompose_mergeAbs_borrows_surv_or_loan hrest
    refine ⟨fun ℓ v h1 => ?_, fun e₂ he₂ => ?_⟩
    · rw [hes₁] at h1; simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with (h | hc) | h
      · exact ih.1 ℓ v (List.mem_append_left _ h)
      · cases hc
      · exact ih.1 ℓ v (List.mem_append_right _ h)
    · rw [hes₂] at he₂; simp only [List.mem_append, List.mem_singleton] at he₂
      rcases he₂ with (h | rfl) | h
      · have hs := ih.2 e₂ (List.mem_append_left _ h)
        refine ⟨fun σ τ₂ R₂ he => (hs.1 σ τ₂ R₂ he).imp id (fun ⟨τ₁, R₁, hp⟩ => ⟨τ₁, R₁, by
          rw [hes₁]; simp only [List.mem_append] at hp ⊢; exact hp.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩),
          hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨by
            obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp hl
            refine List.any_eq_true.mpr ⟨e₁, ?_, hc₁⟩
            rw [hes₁]; simp only [List.mem_append] at he₁ ⊢; exact he₁.elim (fun a => Or.inl (Or.inl a)) Or.inr, by
            obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
            refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
            rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩
      · refine ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), fun ℓ' v' he => Or.inr ?_⟩
        cases he
        exact ⟨List.any_eq_true.mpr ⟨_, by rw [hes₁]; exact mem_append_mid, by simp [AbsProjEntry.containsLoanMut]⟩,
               List.any_eq_true.mpr ⟨_, by rw [hes₂]; exact mem_append_mid, by simp [AbsProjEntry.containsBorrowMut]⟩⟩
      · have hs := ih.2 e₂ (List.mem_append_right _ h)
        refine ⟨fun σ τ₂ R₂ he => (hs.1 σ τ₂ R₂ he).imp id (fun ⟨τ₁, R₁, hp⟩ => ⟨τ₁, R₁, by
          rw [hes₁]; simp only [List.mem_append] at hp ⊢; exact hp.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩),
          hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨by
            obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp hl
            refine List.any_eq_true.mpr ⟨e₁, ?_, hc₁⟩
            rw [hes₁]; simp only [List.mem_append] at he₁ ⊢; exact he₁.elim (fun a => Or.inl (Or.inl a)) Or.inr, by
            obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
            refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
            rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩
  | _, _, _, .shrCancel _ hes₂ hrest => by
    have ih := dagCompose_mergeAbs_borrows_surv_or_loan hrest
    refine ⟨ih.1, fun e₂ he₂ => ?_⟩
    rw [hes₂] at he₂; simp only [List.mem_append, List.mem_singleton] at he₂
    rcases he₂ with (h | rfl) | h
    · have hs := ih.2 e₂ (List.mem_append_left _ h)
      exact ⟨hs.1, hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨hl, by
        obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
        refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
        rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩
    · exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · have hs := ih.2 e₂ (List.mem_append_right _ h)
      exact ⟨hs.1, hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨hl, by
        obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
        refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
        rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩
  | _, _, _, .projCancel hes₁ hes₂ _ hrest => by
    have ih := dagCompose_mergeAbs_borrows_surv_or_loan hrest
    refine ⟨fun ℓ v h1 => ?_, fun e₂ he₂ => ?_⟩
    · rw [hes₁] at h1; simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with (h | hc) | h
      · exact ih.1 ℓ v (List.mem_append_left _ h)
      · cases hc
      · exact ih.1 ℓ v (List.mem_append_right _ h)
    · rw [hes₂] at he₂; simp only [List.mem_append, List.mem_singleton] at he₂
      rcases he₂ with (h | rfl) | h
      · have hs := ih.2 e₂ (List.mem_append_left _ h)
        refine ⟨fun σ' τ₂' R₂' he => (hs.1 σ' τ₂' R₂' he).imp id (fun ⟨τ₁', R₁', hp⟩ => ⟨τ₁', R₁', by
          rw [hes₁]; simp only [List.mem_append] at hp ⊢; exact hp.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩),
          hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨by
            obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp hl
            refine List.any_eq_true.mpr ⟨e₁, ?_, hc₁⟩
            rw [hes₁]; simp only [List.mem_append] at he₁ ⊢; exact he₁.elim (fun a => Or.inl (Or.inl a)) Or.inr, by
            obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
            refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
            rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩
      · refine ⟨fun σ' τ₂' R₂' he => Or.inr ⟨_, _, by injection he with h1; subst h1; rw [hes₁]; exact mem_append_mid⟩,
          (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · have hs := ih.2 e₂ (List.mem_append_right _ h)
        refine ⟨fun σ' τ₂' R₂' he => (hs.1 σ' τ₂' R₂' he).imp id (fun ⟨τ₁', R₁', hp⟩ => ⟨τ₁', R₁', by
          rw [hes₁]; simp only [List.mem_append] at hp ⊢; exact hp.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩),
          hs.2.1, fun ℓ' v' he => (hs.2.2 ℓ' v' he).imp id fun ⟨hl, hb⟩ => ⟨by
            obtain ⟨e₁, he₁, hc₁⟩ := List.any_eq_true.mp hl
            refine List.any_eq_true.mpr ⟨e₁, ?_, hc₁⟩
            rw [hes₁]; simp only [List.mem_append] at he₁ ⊢; exact he₁.elim (fun a => Or.inl (Or.inl a)) Or.inr, by
            obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp hb
            refine List.any_eq_true.mpr ⟨e', ?_, hc'⟩
            rw [hes₂]; simp only [List.mem_append] at he' ⊢; exact he'.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_B1_borrowMut_mem_merged {B₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs B₁ A₂ A_merged) {ℓ : LLBC.Loan} {v : SymVal}
    (h : .borrowMut ℓ v ∈ B₁.entries) : .borrowMut ℓ v ∈ A_merged.entries :=
  (dagCompose_mergeAbs_borrows_surv_or_loan hm).1 ℓ v h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_A2_borrowMut_mem_or_cancelled {B₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs B₁ A₂ A_merged) {ℓ : LLBC.Loan} {v : SymVal}
    (h : .borrowMut ℓ v ∈ A₂.entries) :
    .borrowMut ℓ v ∈ A_merged.entries ∨ (B₁.containsLoanMut ℓ = true ∧ A₂.containsBorrowMut ℓ = true) :=
  (dagCompose_mergeAbs_borrows_surv_or_loan hm).2 (.borrowMut ℓ v) h |>.2.2 ℓ v rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_disj_in1_out2 {B₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs B₁ A₂ A_merged)
    (hnoUncancMut : ∀ ℓ, B₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj B₁ A₂ A_merged = false)
    (hnoConflict : noSelfProjConflict A_merged = true) :
    ∀ k ∈ (absInKeys B₁).map Prod.fst, k ∈ (absInKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₂).map Prod.fst := by
  intro k hk1 hk_m hk2
  simp only [absInKeys, absOutKeys, List.mem_map, List.mem_flatMap] at hk1 hk_m hk2
  obtain ⟨⟨k₁, τ₁⟩, ⟨e₁, he₁, hpe₁⟩, rfl⟩ := hk1
  obtain ⟨⟨k_m, τ_m⟩, ⟨e_m, he_m, hpe_m⟩, hkm_eq⟩ := hk_m
  obtain ⟨⟨k₂, τ₂⟩, ⟨e₂, he₂, hpe_m2⟩, hk2_eq⟩ := hk2
  have hsurv := (dagCompose_mergeAbs_borrows_surv_or_loan hm).2 e₂ he₂
  rcases dagCompose_absIn_isLoanOrProj (List.mem_flatMap.mpr ⟨e₁, he₁, hpe₁⟩) with ⟨ℓ, hk1_eq⟩ | ⟨σ₁, r₁, hk1_eq⟩
  · have he₁_loan : ∃ ty₁, e₁ = .loanMut ℓ ty₁ := by
      cases e₁ with
      | loanMut ℓ' ty₁ => simp [absInKeysOfEntry] at hpe₁; rw [hpe₁.1] at hk1_eq; injection hk1_eq with hℓ; subst hℓ; exact ⟨ty₁, rfl⟩
      | projLoans _ _ _ =>
        simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe₁
        rcases hpe₁ with ⟨_, _, _, _, h⟩; rw [← h] at hk1_eq; cases hk1_eq
      | symProj _ _ _ isLoan =>
        cases isLoan
        · simp [absInKeysOfEntry] at hpe₁
        · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe₁
          rcases hpe₁ with ⟨_, _, _, _, h⟩; rw [← h] at hk1_eq; cases hk1_eq
      | _ => simp [absInKeysOfEntry] at hpe₁
    obtain ⟨ty₁, rfl⟩ := he₁_loan
    cases e₂ with
    | borrowMut ℓ' v =>
      simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe_m2
      rcases hpe_m2 with ⟨_, _, h⟩; rw [← h] at hk2_eq; rw [hk1_eq] at hk2_eq; injection hk2_eq with hℓ; subst hℓ
      have hno := hnoUncancMut ℓ'
        (List.any_eq_true.mpr ⟨_, he₁, by simp [AbsProjEntry.containsLoanMut]⟩)
        (List.any_eq_true.mpr ⟨_, he₂, by simp [AbsProjEntry.containsBorrowMut]⟩)
      rcases dagCompose_absIn_isLoanOrProj (List.mem_flatMap.mpr ⟨e_m, he_m, hpe_m⟩) with ⟨ℓm, hm_k⟩ | ⟨σ, r, hm_k⟩
      · rw [hm_k, hk1_eq] at hkm_eq; injection hkm_eq with hℓm; subst hℓm
        cases e_m with
        | loanMut ℓ'' _ =>
          simp only [absInKeysOfEntry, List.mem_singleton] at hpe_m; rw [hpe_m] at hm_k; injection hm_k with hℓ''
          subst hℓ''
          have hc : A_merged.containsLoanMut ℓ'' = true :=
            List.any_eq_true.mpr ⟨_, he_m, by simp [AbsProjEntry.containsLoanMut]⟩
          rw [hno] at hc; cases hc
        | projLoans _ _ _ =>
          simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m
          rcases hpe_m with ⟨_, _, _, _, h⟩; rw [← h] at hm_k; cases hm_k
        | symProj _ _ _ isLoan =>
          cases isLoan
          · simp [absInKeysOfEntry] at hpe_m
          · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m
            rcases hpe_m with ⟨_, _, _, _, h⟩; rw [← h] at hm_k; cases hm_k
        | _ => simp [absInKeysOfEntry] at hpe_m
      · rw [hm_k, hk1_eq] at hkm_eq; cases hkm_eq
    | projBorrows _ _ _ =>
      simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m2
      rcases hpe_m2 with ⟨_, _, _, _, h⟩; rw [← h, hk1_eq] at hk2_eq; cases hk2_eq
    | symProj _ _ _ isLoan =>
      cases isLoan
      · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m2
        rcases hpe_m2 with ⟨_, _, _, _, h⟩; rw [← h, hk1_eq] at hk2_eq; cases hk2_eq
      · simp [absOutKeysOfEntry] at hpe_m2
    | _ => simp [absOutKeysOfEntry] at hpe_m2
  · rcases dagCompose_absIn_isLoanOrProj (List.mem_flatMap.mpr ⟨e_m, he_m, hpe_m⟩) with ⟨_, hm_k⟩ | ⟨σ, r, hm_k⟩
    · rw [hm_k, hk1_eq] at hkm_eq; cases hkm_eq
    · have h_in_em : ∃ R_m, ((∃ τm, e_m = .projLoans σ τm R_m) ∨ (∃ τm, e_m = .symProj σ τm R_m true)) ∧ r ∈ R_m := by
        cases e_m with
        | projLoans σ' τ' R' =>
          simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m
          rcases hpe_m with ⟨r', hr', _, _, h⟩; rw [← h] at hm_k; injection hm_k with hσ hr
          subst hσ; exact ⟨R', Or.inl ⟨τ', rfl⟩, hr ▸ hr'⟩
        | symProj σ' τ' R' isLoan =>
          cases isLoan
          · simp [absInKeysOfEntry] at hpe_m
          · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m
            rcases hpe_m with ⟨r', hr', _, _, h⟩; rw [← h] at hm_k; injection hm_k with hσ hr
            subst hσ; exact ⟨R', Or.inr ⟨τ', rfl⟩, hr ▸ hr'⟩
        | loanMut _ _ => simp [absInKeysOfEntry] at hpe_m; rw [hpe_m.1] at hm_k; cases hm_k
        | _ => simp [absInKeysOfEntry] at hpe_m
      obtain ⟨R_m, he_m_eq, hr_m⟩ := h_in_em
      have he_m_sym : e_m.symId? = some σ := by
        rcases he_m_eq with ⟨τ', rfl⟩ | ⟨τ', rfl⟩ <;> rfl
      cases e₂ with
      | borrowMut _ _ =>
        simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe_m2
        rcases hpe_m2 with ⟨_, _, h⟩; rw [← h] at hk2_eq; rw [hm_k] at hkm_eq; rw [← hkm_eq] at hk2_eq; cases hk2_eq
      | projBorrows σ₂ τ₂ R₂ =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m2
        rcases hpe_m2 with ⟨r₂, hr₂, _, _, h⟩
        rw [← h] at hk2_eq; rw [hm_k] at hkm_eq; rw [← hkm_eq] at hk2_eq
        injection hk2_eq with hσ₂ hr₂_eq; subst hσ₂; subst hr₂_eq
        rcases hsurv.1 σ₂ τ₂ R₂ rfl with he₂_surv | ⟨τ₁', R₁', hloan_b1⟩
        · have h1 := List.all_eq_true.mp hnoConflict e_m he_m
          rcases he_m_eq with ⟨τm, he_m_eq'⟩ | ⟨τm, he_m_eq'⟩ <;> rw [he_m_eq'] at h1 <;> dsimp only at h1
          all_goals (
            have h2 := List.all_eq_true.mp h1 (.projBorrows σ₂ τ₂ R₂) he₂_surv
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false] at h2
            exact h2 r₂ hr_m (List.contains_iff_mem.mpr hr₂))
        · have hunc : hasUncancProj B₁ A₂ A_merged = true := List.any_eq_true.mpr
            ⟨.projLoans σ₂ τ₁' R₁', hloan_b1, List.any_eq_true.mpr ⟨.projBorrows σ₂ τ₂ R₂, he₂, by
              simp only [beq_self_eq_true, Bool.true_and, List.any_eq_true]
              exact ⟨e_m, he_m, by simp [he_m_sym]⟩⟩⟩
          rw [hnoUncancProj] at hunc; cases hunc
      | symProj σ₂ τ₂ R₂ isLoan =>
        cases isLoan
        · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_m2
          rcases hpe_m2 with ⟨r₂, hr₂, _, _, h⟩
          rw [← h] at hk2_eq; rw [hm_k] at hkm_eq; rw [← hkm_eq] at hk2_eq
          injection hk2_eq with hσ₂ hr₂_eq; subst hσ₂; subst hr₂_eq
          have he₂_surv := hsurv.2.1 σ₂ τ₂ R₂ rfl
          have h1 := List.all_eq_true.mp hnoConflict e_m he_m
          rcases he_m_eq with ⟨τm, he_m_eq'⟩ | ⟨τm, he_m_eq'⟩ <;> rw [he_m_eq'] at h1 <;> dsimp only at h1
          all_goals (
            have h2 := List.all_eq_true.mp h1 (.symProj σ₂ τ₂ R₂ false) he₂_surv
            simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false] at h2
            exact h2 r₂ hr_m (List.contains_iff_mem.mpr hr₂))
        · simp [absOutKeysOfEntry] at hpe_m2
      | _ => simp [absOutKeysOfEntry] at hpe_m2

/-! ## Section 2: Parity-Remapped `ectx'` / `edges'` & WF Preservation -/

def dagCompose_updRemAbs (id₁ id₂ newId : AbsId) (B : RegionAbs) : RegionAbs :=
  { (B.rewriteParent newId id₁).rewriteParent newId id₂ with
    parents := ((B.rewriteParent newId id₁).rewriteParent newId id₂).parents.eraseDups }

theorem dagCompose_updRemAbs_id (id₁ id₂ newId : AbsId) (B : RegionAbs) :
    (dagCompose_updRemAbs id₁ id₂ newId B).id = B.id := rfl

theorem dagCompose_updRemAbs_entries (id₁ id₂ newId : AbsId) (B : RegionAbs) :
    (dagCompose_updRemAbs id₁ id₂ newId B).entries = B.entries := rfl

theorem dagCompose_mem_updRemAbs_parents_iff (id₁ id₂ newId : AbsId)
    (B : RegionAbs) (p : AbsId) :
    p ∈ (dagCompose_updRemAbs id₁ id₂ newId B).parents ↔
      (p = newId ∧ (id₁ ∈ B.parents ∨ id₂ ∈ B.parents ∨ newId ∈ B.parents)) ∨
      (p ≠ newId ∧ p ≠ id₁ ∧ p ≠ id₂ ∧ p ∈ B.parents) := by
  simp only [dagCompose_updRemAbs, RegionAbs.rewriteParent, List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hpe⟩
    by_cases hr1 : r = id₁
    · subst hr1
      by_cases hn2 : newId = id₂
      · simp only [beq_self_eq_true, ↓reduceIte, hn2] at hpe
        exact Or.inl ⟨hpe.symm.trans hn2.symm, Or.inl hr⟩
      · simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hn2, Bool.false_eq_true] at hpe
        exact Or.inl ⟨hpe.symm, Or.inl hr⟩
    · simp only [beq_false_of_ne hr1, Bool.false_eq_true, ↓reduceIte] at hpe
      by_cases hr2 : r = id₂
      · subst hr2; simp only [beq_self_eq_true, ↓reduceIte] at hpe
        exact Or.inl ⟨hpe.symm, Or.inr (Or.inl hr)⟩
      · simp only [beq_false_of_ne hr2, Bool.false_eq_true, ↓reduceIte] at hpe
        have hp_eq : r = p := hpe
        by_cases hrn : r = newId
        · exact Or.inl ⟨hp_eq.symm.trans hrn, Or.inr (Or.inr (hrn ▸ hp_eq ▸ hr))⟩
        · exact Or.inr ⟨fun h => hrn (hp_eq.trans h), fun h => hr1 (hp_eq.trans h),
            fun h => hr2 (hp_eq.trans h), hp_eq ▸ hr⟩
  · rintro (⟨hp, h1 | h2 | hn⟩ | ⟨_, hne1, hne2, hr⟩)
    · refine ⟨newId, ⟨id₁, h1, by simp⟩, ?_⟩
      by_cases hn2 : newId = id₂ <;> simp [hn2, hp]
    · by_cases h12 : id₂ = id₁
      · refine ⟨newId, ⟨id₂, h2, by simp [h12]⟩, ?_⟩
        by_cases hn2 : newId = id₂ <;> simp [hn2, hp]
      · refine ⟨id₂, ⟨id₂, h2, by simp [h12]⟩, by simp [hp]⟩
    · refine ⟨newId, ⟨newId, hn, by simp⟩, ?_⟩
      by_cases hn1 : newId = id₁ <;> by_cases hn2 : newId = id₂ <;> simp [hn1, hn2, hp]
    · exact ⟨p, ⟨p, hr, by simp [beq_false_of_ne hne1]⟩, by simp [beq_false_of_ne hne2]⟩

noncomputable def dagCompose_ectx {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (ectx : EdgeResCtx ctx GF) (B₁ A₂ : RegionAbs) (newId : AbsId) : EdgeResCtx ctx GF where
  consumers := fun pid =>
    if pid == newId then
      ((ectx.consumers B₁.id ++ ectx.consumers A₂.id).filter
        (fun cid => cid != B₁.id && cid != A₂.id && cid != newId)).eraseDups
    else if (pid == B₁.id) || (pid == A₂.id) then []
    else
      ((ectx.consumers pid).map (fun cid => if (cid == B₁.id) || (cid == A₂.id) then newId else cid)).eraseDups
  edgeRes := fun p c m =>
    if p == newId then
      iprop((if (ectx.consumers B₁.id).contains c then
              ectx.edgeRes B₁.id c (m.remapChildEdgeIn B₁.id A₂.id newId c) else emp) ∗
            (if (ectx.consumers A₂.id).contains c then
              ectx.edgeRes A₂.id c (m.remapChildEdgeIn B₁.id A₂.id newId c) else emp))
    else if c == newId then
      iprop((if B₁.parents.contains p then
              ectx.edgeRes p B₁.id (m.remapMergedIn B₁.id A₂.id newId true) else emp) ∗
            (if A₂.parents.contains p then
              ectx.edgeRes p A₂.id (m.remapMergedIn B₁.id A₂.id newId false) else emp))
    else ectx.edgeRes p c m
  innerIn := fun aid =>
    if aid == newId then
      ectx.innerIn A₂.id ++
        (ectx.innerIn B₁.id).filter (fun x => !(ectx.innerOut A₂.id).contains x)
    else if (aid == B₁.id) || (aid == A₂.id) then []
    else ectx.innerIn aid
  innerOut := fun aid =>
    if aid == newId then
      ectx.innerOut B₁.id ++
        (ectx.innerOut A₂.id).filter (fun x => !(ectx.innerIn B₁.id).contains x)
    else if (aid == B₁.id) || (aid == A₂.id) then []
    else ectx.innerOut aid
  outerPipeIn := fun aid =>
    if aid == newId then
      ectx.outerPipeIn A₂.id ++
        (ectx.outerPipeIn B₁.id).filter (fun x => !(ectx.outerPipeOut A₂.id).contains x)
    else if (aid == B₁.id) || (aid == A₂.id) then []
    else ectx.outerPipeIn aid
  outerPipeOut := fun aid =>
    if aid == newId then
      ectx.outerPipeOut B₁.id ++
        (ectx.outerPipeOut A₂.id).filter (fun x => !(ectx.outerPipeIn B₁.id).contains x)
    else if (aid == B₁.id) || (aid == A₂.id) then []
    else ectx.outerPipeOut aid
  retiredWires := fun aid =>
    if aid == newId then
      ectx.retiredWires B₁.id ++ ectx.retiredWires A₂.id ++
      ((ectx.innerOut A₂.id).filter (fun x => (ectx.innerIn B₁.id).contains x)).map
        (fun (o, r, _) => .loanInner o r) ++
      ((ectx.outerPipeOut A₂.id).filter (fun x => (ectx.outerPipeIn B₁.id).contains x)).map
        (fun (o, r, _) => .outerToPipe o r)
    else if (aid == B₁.id) || (aid == A₂.id) then []
    else ectx.retiredWires aid

def dagCompose_remapEdge {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (id₁ id₂ newId : AbsId) (e : HandoffEdge ctx GF) : Option (HandoffEdge ctx GF) :=
  if (e.prodId == id₂ && e.consId == id₁) || (e.prodId == id₁ && e.consId == id₂) then none
  else if (e.prodId == id₁) || (e.prodId == id₂) then
    some { prodId := newId, consId := e.consId
           pred := fun m => e.pred (m.remapChildEdgeIn id₁ id₂ newId e.consId) }
  else if e.consId == id₁ then
    some { prodId := e.prodId, consId := newId
           pred := fun m => e.pred (m.remapMergedIn id₁ id₂ newId true) }
  else if e.consId == id₂ then
    some { prodId := e.prodId, consId := newId
           pred := fun m => e.pred (m.remapMergedIn id₁ id₂ newId false) }
  else some e

def dagCompose_edges {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (id₁ id₂ newId : AbsId) (edges : List (HandoffEdge ctx GF)) : List (HandoffEdge ctx GF) :=
  edges.filterMap (dagCompose_remapEdge id₁ id₂ newId)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact .append_left (f x) ih
  | swap x y l => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_nodup_of_map_nodup {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 ⟨x, hx, rfl⟩, ih h.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]; rw [h x (.head _), dagCompose_flatMap_congr_mem f g xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_perm_abs_split {Ω : SymState} {A₁ A₂ : RegionAbs}
    (hnd : (Ω.abs.map RegionAbs.id).Nodup) (hA₁ : A₁ ∈ Ω.abs) (hA₂ : A₂ ∈ Ω.abs) (hne : A₁.id ≠ A₂.id) :
    Ω.abs.Perm (A₁ :: A₂ :: ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs) := by
  refine dagCompose_perm_of_nodup_iff (dagCompose_nodup_of_map_nodup RegionAbs.id hnd) ?_ fun B => ?_
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_,
      (dagCompose_nodup_of_map_nodup RegionAbs.id ((List.filter_sublist.trans List.filter_sublist |>.map RegionAbs.id).nodup hnd))⟩⟩
    · rcases List.mem_cons.mp h with rfl | hrem
      · exact hne rfl
      · exact (dagCompose_mem_removeAbs2_iff.mp hrem).2.1 rfl
    · exact (dagCompose_mem_removeAbs2_iff.mp h).2.2 rfl
  · simp only [List.mem_cons, dagCompose_mem_removeAbs2_iff]
    refine ⟨fun hB => ?_, fun h => h.elim (fun h => h ▸ hA₁) (fun h => h.elim (fun h => h ▸ hA₂) And.left)⟩
    by_cases hb1 : B.id = A₁.id
    · exact Or.inl (dagCompose_abs_eq_of_id_eq hnd hB hA₁ hb1)
    · by_cases hb2 : B.id = A₂.id
      · exact Or.inr (Or.inl (dagCompose_abs_eq_of_id_eq hnd hB hA₂ hb2))
      · exact Or.inr (Or.inr ⟨hB, hb1, hb2⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_nodup_wire_merge {α β : Type} (f₁ f₂ : α → β)
    (hdisj_f : ∀ x y, f₁ x ≠ f₂ y)
    {a₁ b₁ a₂ b₂ : List α} (p₁ p₂ : α → Bool)
    (hnd₁ : (a₁.map f₁ ++ b₁.map f₂).Nodup)
    (hnd₂ : (a₂.map f₁ ++ b₂.map f₂).Nodup)
    (hdisj₁₂ : ∀ x ∈ a₁.map f₁ ++ b₁.map f₂, ∀ y ∈ a₂.map f₁ ++ b₂.map f₂, x ≠ y) :
    ((a₂ ++ a₁.filter p₁).map f₁ ++ (b₂ ++ b₁.filter p₂).map f₂).Nodup := by
  have ha₁ := (List.nodup_append.mp hnd₁).1
  have hb₁ := (List.nodup_append.mp hnd₁).2.1
  have ha₂ := (List.nodup_append.mp hnd₂).1
  have hb₂ := (List.nodup_append.mp hnd₂).2.1
  refine List.nodup_append.mpr ⟨?_, ?_, fun x hx y hy hxy => ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨ha₂, (List.filter_sublist.map f₁).nodup ha₁, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_map, List.mem_filter] at hx hy
    rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
    exact hdisj₁₂ (f₁ v) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv.1, rfl⟩))
      (f₁ u) (List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)) hxy.symm
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hb₂, (List.filter_sublist.map f₂).nodup hb₁, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_map, List.mem_filter] at hx hy
    rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
    exact hdisj₁₂ (f₂ v) (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv.1, rfl⟩))
      (f₂ u) (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)) hxy.symm
  · simp only [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩; rcases hy with ⟨v, _, rfl⟩
    exact hdisj_f u v hxy

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_fresh_ne_of_ne {Ω : SymState} {id₁ id₂ newId : AbsId}
    (hfresh : ((Ω.removeAbs id₁).removeAbs id₂).AbsIdFresh newId)
    {C : RegionAbs} (hC : C ∈ Ω.abs) (h1 : C.id ≠ id₁) (h2 : C.id ≠ id₂) : C.id ≠ newId :=
  fun h => hfresh ⟨C, dagCompose_mem_removeAbs2_iff.mpr ⟨hC, h1, h2⟩, h⟩

omit [LLBCBaseGS GF] in
theorem dagCompose_ectxWF {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} {A₁ A₂ B₁ A_merged : RegionAbs}
    (hwf : EdgeResCtxWF Ω ectx)
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs)
    (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid) :
    let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
    let Ω' := { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged
    EdgeResCtxWF Ω' (dagCompose_ectx ectx B₁ A₂ A_merged.id) := by
  intro Ω_rem Ω'
  let newId := A_merged.id
  have hm := dagCompose_mergeAbs_props hmerge
  have hB₁_ne_A₂ : B₁.id ≠ A₂.id := hB₁_id ▸ hne
  have hno21 : A₂.id ∉ B₁.parents := hm.2.2.2.2.2.1
  have hno12 : B₁.id ∉ A₂.parents := hm.2.2.2.2.1
  have hno_new_rem : ∀ C ∈ Ω_rem.abs, ∀ p ∈ C.parents, p = newId → p = A₁.id ∨ p = A₂.id := fun C hC p hp hpeq => by
    obtain ⟨P, hP, hPid⟩ := hpar_wf C (dagCompose_mem_removeAbs2_iff.mp hC).1 p hp
    by_cases hp1 : P.id = A₁.id; · exact Or.inl (hPid.symm.trans hp1)
    by_cases hp2 : P.id = A₂.id; · exact Or.inr (hPid.symm.trans hp2)
    exact absurd (hPid.trans hpeq) (dagCompose_fresh_ne_of_ne hfresh hP hp1 hp2)
  have hrem_ne : ∀ C ∈ Ω_rem.abs, C.id ≠ A₁.id ∧ C.id ≠ A₂.id ∧ C.id ≠ newId := fun C hC =>
    let h := dagCompose_mem_removeAbs2_iff.mp hC
    ⟨h.2.1, h.2.2, fun heq => hfresh ⟨C, hC, heq⟩⟩
  have hrem_orig : ∀ C ∈ Ω_rem.abs, C ∈ Ω.abs := fun C hC => (dagCompose_mem_removeAbs2_iff.mp hC).1
  have hp_all := dagCompose_perm_abs_split hwf.1 hA₁_mem hA₂_mem hne
  have hperm_Ω' : Ω'.abs.Perm (A_merged :: Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id newId)) := by
    dsimp only [Ω', SymState.pushAbs]; exact List.perm_append_singleton A_merged _
  have hin_perm_orig : (Ω.abs.flatMap fun A => ectx.inWiresOf A.id).Perm
      (ectx.inWiresOf A₁.id ++ ectx.inWiresOf A₂.id ++ Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id) := by
    have hp := dagCompose_perm_flatMap (fun A => ectx.inWiresOf A.id) hp_all
    simp only [List.flatMap_cons, ← List.append_assoc] at hp; exact hp
  have hout_perm_orig : (Ω.abs.flatMap fun A => ectx.outWiresOf A.id).Perm
      (ectx.outWiresOf A₁.id ++ ectx.outWiresOf A₂.id ++ Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id) := by
    have hp := dagCompose_perm_flatMap (fun A => ectx.outWiresOf A.id) hp_all
    simp only [List.flatMap_cons, ← List.append_assoc] at hp; exact hp
  have hin_orig_nd : (((ectx.inWiresOf A₁.id).map Prod.fst ++ (ectx.inWiresOf A₂.id).map Prod.fst) ++
      (Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id).map Prod.fst).Nodup := by
    simpa [List.map_append] using (hin_perm_orig.map Prod.fst).nodup_iff.mp hwf.2.2.2.2.1
  have hout_orig_nd : (((ectx.outWiresOf A₁.id).map Prod.fst ++ (ectx.outWiresOf A₂.id).map Prod.fst) ++
      (Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id).map Prod.fst).Nodup := by
    simpa [List.map_append] using (hout_perm_orig.map Prod.fst).nodup_iff.mp hwf.2.2.2.2.2.1
  have hin_12_nd := (List.nodup_append.mp hin_orig_nd).1
  have hin_1_nd := (List.nodup_append.mp hin_12_nd).1
  have hin_2_nd := (List.nodup_append.mp hin_12_nd).2.1
  have hin_12_disj : ∀ k₁ ∈ (ectx.inWiresOf A₁.id).map Prod.fst,
      ∀ k₂ ∈ (ectx.inWiresOf A₂.id).map Prod.fst, k₁ ≠ k₂ := (List.nodup_append.mp hin_12_nd).2.2
  have hin_rem_disj : ∀ k₁ ∈ (ectx.inWiresOf A₁.id).map Prod.fst ++ (ectx.inWiresOf A₂.id).map Prod.fst,
      ∀ k₂ ∈ (Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id).map Prod.fst, k₁ ≠ k₂ := (List.nodup_append.mp hin_orig_nd).2.2
  have hout_12_nd := (List.nodup_append.mp hout_orig_nd).1
  have hout_1_nd := (List.nodup_append.mp hout_12_nd).1
  have hout_2_nd := (List.nodup_append.mp hout_12_nd).2.1
  have hout_12_disj : ∀ k₁ ∈ (ectx.outWiresOf A₁.id).map Prod.fst,
      ∀ k₂ ∈ (ectx.outWiresOf A₂.id).map Prod.fst, k₁ ≠ k₂ := (List.nodup_append.mp hout_12_nd).2.2
  have hout_rem_disj : ∀ k₁ ∈ (ectx.outWiresOf A₁.id).map Prod.fst ++ (ectx.outWiresOf A₂.id).map Prod.fst,
      ∀ k₂ ∈ (Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id).map Prod.fst, k₁ ≠ k₂ := (List.nodup_append.mp hout_orig_nd).2.2
  have hin_new_sub : ∀ p ∈ (dagCompose_ectx ectx B₁ A₂ newId).inWiresOf newId,
      p ∈ ectx.inWiresOf A₁.id ++ ectx.inWiresOf A₂.id := fun p hp => by
    simp only [dagCompose_ectx, EdgeResCtx.inWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
      List.map_append, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hout_new_sub : ∀ p ∈ (dagCompose_ectx ectx B₁ A₂ newId).outWiresOf newId,
      p ∈ ectx.outWiresOf A₁.id ++ ectx.outWiresOf A₂.id := fun p hp => by
    simp only [dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
      List.map_append, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hin_new_nd_fst : (((dagCompose_ectx ectx B₁ A₂ newId).inWiresOf newId).map Prod.fst).Nodup := by
    simp only [dagCompose_ectx, EdgeResCtx.inWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
      List.map_append, List.map_map, Function.comp_def]
    have hnd := dagCompose_nodup_wire_merge (fun x => BackSlotKey.loanInner x.1 x.2.1)
      (fun x => BackSlotKey.outerToPipe x.1 x.2.1) (fun _ _ h => by cases h)
      (fun x => !(ectx.innerOut A₂.id).contains x) (fun x => !(ectx.outerPipeOut A₂.id).contains x)
      (a₁ := ectx.innerIn A₁.id) (b₁ := ectx.outerPipeIn A₁.id) (a₂ := ectx.innerIn A₂.id) (b₂ := ectx.outerPipeIn A₂.id)
      (by simpa [EdgeResCtx.inWiresOf, List.map_append, List.map_map, Function.comp_def] using hin_1_nd)
      (by simpa [EdgeResCtx.inWiresOf, List.map_append, List.map_map, Function.comp_def] using hin_2_nd)
      (by simpa [EdgeResCtx.inWiresOf, List.map_append, List.map_map, Function.comp_def] using hin_12_disj)
    simpa [List.map_append, List.map_map, Function.comp_def] using hnd
  have hout_new_nd_fst : (((dagCompose_ectx ectx B₁ A₂ newId).outWiresOf newId).map Prod.fst).Nodup := by
    simp only [dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
      List.map_append, List.map_map, Function.comp_def]
    have hnd := dagCompose_nodup_wire_merge (fun x => BackSlotKey.loanInner x.1 x.2.1) (fun x => BackSlotKey.outerToPipe x.1 x.2.1)
      (fun _ _ h => by cases h) (fun x => !(ectx.innerIn A₁.id).contains x) (fun x => !(ectx.outerPipeIn A₁.id).contains x)
      (a₁ := ectx.innerOut A₂.id) (b₁ := ectx.outerPipeOut A₂.id) (a₂ := ectx.innerOut A₁.id) (b₂ := ectx.outerPipeOut A₁.id)
      (by simpa [EdgeResCtx.outWiresOf, List.map_append, List.map_map, Function.comp_def] using hout_2_nd)
      (by simpa [EdgeResCtx.outWiresOf, List.map_append, List.map_map, Function.comp_def] using hout_1_nd)
      (fun k₁ hk₁ k₂ hk₂ heq => hout_12_disj k₂ (by simpa [EdgeResCtx.outWiresOf, List.map_append, List.map_map, Function.comp_def] using hk₂)
        k₁ (by simpa [EdgeResCtx.outWiresOf, List.map_append, List.map_map, Function.comp_def] using hk₁) heq.symm)
    simpa [List.map_append, List.map_map, Function.comp_def] using hnd
  have hin_rem_eq : ∀ B ∈ Ω_rem.abs, (dagCompose_ectx ectx B₁ A₂ newId).inWiresOf B.id = ectx.inWiresOf B.id :=
    fun B hB => by
      have ⟨hB1, hB2, hBn⟩ := hrem_ne B hB
      simp only [dagCompose_ectx, EdgeResCtx.inWiresOf, beq_false_of_ne hBn, hB₁_id,
        beq_false_of_ne hB1, beq_false_of_ne hB2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hout_rem_eq : ∀ B ∈ Ω_rem.abs, (dagCompose_ectx ectx B₁ A₂ newId).outWiresOf B.id = ectx.outWiresOf B.id :=
    fun B hB => by
      have ⟨hB1, hB2, hBn⟩ := hrem_ne B hB
      simp only [dagCompose_ectx, EdgeResCtx.outWiresOf, beq_false_of_ne hBn, hB₁_id,
        beq_false_of_ne hB1, beq_false_of_ne hB2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hret_rem_eq : ∀ B ∈ Ω_rem.abs, (dagCompose_ectx ectx B₁ A₂ newId).retiredWires B.id = ectx.retiredWires B.id :=
    fun B hB => by
      have ⟨hB1, hB2, hBn⟩ := hrem_ne B hB
      simp only [dagCompose_ectx, beq_false_of_ne hBn, hB₁_id,
        beq_false_of_ne hB1, beq_false_of_ne hB2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hret_orig_ok : ∀ k, (∃ o r, k = .loanInner o r ∨ k = .outerToPipe o r) →
      (∀ B ∈ Ω.abs, ∀ p ∈ ectx.inWiresOf B.id, p.1 ≠ k) →
      (∀ B ∈ Ω.abs, ∀ p ∈ ectx.outWiresOf B.id, p.1 ≠ k) →
      (∃ o r, k = .loanInner o r ∨ k = .outerToPipe o r) ∧
      (∀ B' ∈ Ω'.abs, ∀ p ∈ (dagCompose_ectx ectx B₁ A₂ newId).inWiresOf B'.id, p.1 ≠ k) ∧
      (∀ B' ∈ Ω'.abs, ∀ p ∈ (dagCompose_ectx ectx B₁ A₂ newId).outWiresOf B'.id, p.1 ≠ k) := by
    intro k hk_t hk_in hk_out; refine ⟨hk_t, fun B' hB' p hp => ?_, fun B' hB' p hp => ?_⟩
    · rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem
      · rcases List.mem_append.mp (hin_new_sub p hp) with h1 | h2
        · exact hk_in A₁ hA₁_mem p h1
        · exact hk_in A₂ hA₂_mem p h2
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem
        rw [dagCompose_updRemAbs_id, hin_rem_eq B hB_rem] at hp
        exact hk_in B (hrem_orig B hB_rem) p hp
    · rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem
      · rcases List.mem_append.mp (hout_new_sub p hp) with h1 | h2
        · exact hk_out A₁ hA₁_mem p h1
        · exact hk_out A₂ hA₂_mem p h2
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem
        rw [dagCompose_updRemAbs_id, hout_rem_eq B hB_rem] at hp
        exact hk_out B (hrem_orig B hB_rem) p hp
  have hnod_eq : ∀ {ws : List (BackSlotKey × SymTy)}, (ws.map Prod.fst).Nodup →
      ∀ {k v₁ v₂}, (k, v₁) ∈ ws → (k, v₂) ∈ ws → v₁ = v₂ := by
    intro ws; induction ws with
    | nil => intro _ _ _ _ h; cases h
    | cons w ws ih =>
      intro hnd k v₁ v₂ h1 h2
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp h1 with rfl | h1 <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h2'; rfl
      · exact absurd ⟨(k, v₂), h2', rfl⟩ hnd.1
      · exact absurd ⟨(k, v₁), h1, h2' ▸ rfl⟩ hnd.1
      · exact ih hnd.2 h1 h2'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnd_rem : (Ω_rem.abs.map RegionAbs.id).Nodup :=
      ((List.filter_sublist.trans List.filter_sublist).map RegionAbs.id).nodup hwf.1
    have hmap_id : (Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id newId)).map RegionAbs.id = Ω_rem.abs.map RegionAbs.id := by
      simp [List.map_map, Function.comp_def, dagCompose_updRemAbs_id]
    simp only [Ω', SymState.pushAbs, List.map_append, List.map_singleton, newId] at hmap_id ⊢; rw [hmap_id]
    exact List.nodup_append.mpr ⟨hnd_rem, by simp, fun _ h1 _ h2 heq => by
      simp only [List.mem_map] at h1; simp only [List.mem_singleton] at h2
      rcases h1 with ⟨B, hB, rfl⟩; subst h2; exact hfresh ⟨B, hB, heq⟩⟩
  · intro p c m₁ m₂ hmeq; dsimp only [dagCompose_ectx]
    by_cases hp : p = newId
    · subst hp; simp only [newId, beq_self_eq_true, ↓reduceIte]; refine BI.sep_mono ?_ ?_
      · cases (ectx.consumers B₁.id).contains c <;> first | exact .rfl | exact (hwf.2.1 B₁.id c _ _ fun k v hv => by
          rw [SlotValMap.remapChildEdgeIn_left]; exact hmeq (2 * k) v (by
            simpa [SlotValMap.remapChildEdgeIn_left] using hv))
      · cases (ectx.consumers A₂.id).contains c <;> first | exact .rfl | exact (hwf.2.1 A₂.id c _ _ fun k v hv => by
          rw [SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hB₁_ne_A₂]
          exact hmeq (2 * k + 1) v (by
            simpa [SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hB₁_ne_A₂] using hv))
    · simp only [newId, beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : c = newId
      · subst hc; simp only [newId, beq_self_eq_true, ↓reduceIte]; refine BI.sep_mono ?_ ?_
        · cases hp1 : B₁.parents.contains p; · exact .rfl
          · have hne2 : p ≠ A₂.id := fun h => hno21 (h ▸ List.contains_iff_mem.mp hp1)
            exact hwf.2.1 p B₁.id _ _ fun k v hv => by
              rw [SlotValMap.remapMergedIn_left _ _ _ _ _ _ hne2]
              exact hmeq (2 * k) v (by simpa [SlotValMap.remapMergedIn_left _ _ _ _ _ _ hne2] using hv)
        · cases hp2 : A₂.parents.contains p; · exact .rfl
          · have hne1 : p ≠ B₁.id := fun h => hno12 (h ▸ List.contains_iff_mem.mp hp2)
            exact hwf.2.1 p A₂.id _ _ fun k v hv => by
              rw [SlotValMap.remapMergedIn_right _ _ _ _ _ _ hne1]
              exact hmeq (2 * k + 1) v (by simpa [SlotValMap.remapMergedIn_right _ _ _ _ _ _ hne1] using hv)
      · simp only [newId, beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]; exact hwf.2.1 p c m₁ m₂ hmeq
  · intro P' hP'; dsimp only [Ω', SymState.pushAbs] at hP'
    rw [List.mem_append, List.mem_singleton, List.mem_map] at hP'
    rcases hP' with ⟨P, hP_rem, hP_eq⟩ | hP_eq
    · subst hP_eq; obtain ⟨hP1, hP2, hPn⟩ := hrem_ne P hP_rem; have hP_orig := hrem_orig P hP_rem
      rw [show (dagCompose_updRemAbs A₁.id A₂.id newId P).id = P.id from rfl]
      dsimp only [dagCompose_ectx]
      simp only [newId, hB₁_id, beq_false_of_ne hPn, beq_false_of_ne hP1, beq_false_of_ne hP2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine ⟨cntNoDup_eraseDups _ _ (Nat.le_refl _), fun cid => ?_⟩
      simp only [List.mem_eraseDups, List.mem_map]; constructor
      · rintro ⟨c₀, hc₀, rfl⟩
        obtain ⟨C, hC, rfl, hcpar⟩ := ((hwf.2.2.1 P hP_orig).2 c₀).mp hc₀
        by_cases hc1 : C.id = A₁.id
        · have hC1 : C = A₁ := hwf.abs_unique hC hA₁_mem hc1; subst hC1
          have hpar_B1 : P.id ∈ B₁.parents := by rcases hB₁_par with hb | hb <;> simp [hb, hcpar, hP2]
          exact ⟨A_merged, by simp [Ω', SymState.pushAbs], by simp,
            (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inl hpar_B1, hB₁_id ▸ hP1, hP2, hPn⟩⟩
        · by_cases hc2 : C.id = A₂.id
          · have hC2 : C = A₂ := hwf.abs_unique hC hA₂_mem hc2; subst hC2
            exact ⟨A_merged, by simp [Ω', SymState.pushAbs], by simp,
              (dagCompose_mem_merged_parents_iff hmerge).mpr ⟨Or.inr hcpar, hB₁_id ▸ hP1, hP2, hPn⟩⟩
          · have hC_rem : C ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hC, hc1, hc2⟩
            simp only [beq_false_of_ne hc1, beq_false_of_ne hc2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact ⟨dagCompose_updRemAbs A₁.id A₂.id newId C, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨C, hC_rem, rfl⟩,
              rfl, (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C P.id).mpr (Or.inr ⟨hPn, hP1, hP2, hcpar⟩)⟩
      · rintro ⟨C', hC', rfl, hcpar⟩
        simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hC'
        rcases hC' with ⟨C, hC_rem, rfl⟩ | rfl
        · obtain ⟨hC1, hC2, _⟩ := hrem_ne C hC_rem; have hC_orig := hrem_orig C hC_rem
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C P.id).mp hcpar with ⟨hp_new, _⟩ | ⟨_, _, _, hpar_c⟩
          · exact absurd hp_new hPn
          · exact ⟨C.id, ((hwf.2.2.1 P hP_orig).2 C.id).mpr ⟨C, hC_orig, rfl, hpar_c⟩, by simp [dagCompose_updRemAbs_id, hC1, hC2]⟩
        · have hpar_12 : P.id ∈ A₁.parents ∨ P.id ∈ A₂.parents := by
            rcases ((dagCompose_mem_merged_parents_iff hmerge).mp hcpar).1 with h1 | h2
            · exact Or.inl (by rcases hB₁_par with hb | hb; exact hb ▸ h1; exact (List.mem_filter.mp (hb ▸ h1)).1)
            · exact Or.inr h2
          rcases hpar_12 with h1 | h2
          · exact ⟨A₁.id, ((hwf.2.2.1 P hP_orig).2 A₁.id).mpr ⟨A₁, hA₁_mem, rfl, h1⟩, by simp⟩
          · exact ⟨A₂.id, ((hwf.2.2.1 P hP_orig).2 A₂.id).mpr ⟨A₂, hA₂_mem, rfl, h2⟩, by simp⟩
    · subst hP_eq; dsimp only [dagCompose_ectx, newId]; simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨cntNoDup_eraseDups _ _ (Nat.le_refl _), fun cid => ?_⟩
      simp only [List.mem_eraseDups, List.mem_filter, List.mem_append, Bool.and_eq_true, bne_iff_ne]; constructor
      · rintro ⟨hc_mem, ⟨h1, h2⟩, _⟩; rw [hB₁_id] at hc_mem h1
        obtain ⟨C, hC, rfl, hcpar⟩ : ∃ C ∈ Ω.abs, C.id = cid ∧ (A₁.id ∈ C.parents ∨ A₂.id ∈ C.parents) := by
          rcases hc_mem with hm1 | hm2
          · obtain ⟨C, hC, hid, hmem⟩ := ((hwf.2.2.1 A₁ hA₁_mem).2 cid).mp hm1; exact ⟨C, hC, hid, Or.inl hmem⟩
          · obtain ⟨C, hC, hid, hmem⟩ := ((hwf.2.2.1 A₂ hA₂_mem).2 cid).mp hm2; exact ⟨C, hC, hid, Or.inr hmem⟩
        have hC_rem : C ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hC, h1, h2⟩
        exact ⟨dagCompose_updRemAbs A₁.id A₂.id newId C, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨C, hC_rem, rfl⟩,
          rfl, (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C newId).mpr
            (Or.inl ⟨rfl, hcpar.elim Or.inl (fun b => Or.inr (Or.inl b))⟩)⟩
      · rintro ⟨C', hC', rfl, hcpar⟩
        simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hC'
        rcases hC' with ⟨C, hC_rem, rfl⟩ | rfl
        · obtain ⟨hC1, hC2, hCn⟩ := hrem_ne C hC_rem; have hC_orig := hrem_orig C hC_rem
          rcases (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C newId).mp hcpar with ⟨_, h1 | h2 | hn⟩ | ⟨hne_new, _⟩
          · exact ⟨Or.inl (hB₁_id ▸ ((hwf.2.2.1 A₁ hA₁_mem).2 C.id).mpr ⟨C, hC_orig, rfl, h1⟩), ⟨hB₁_id ▸ hC1, hC2⟩, hCn⟩
          · exact ⟨Or.inr (((hwf.2.2.1 A₂ hA₂_mem).2 C.id).mpr ⟨C, hC_orig, rfl, h2⟩), ⟨hB₁_id ▸ hC1, hC2⟩, hCn⟩
          · rcases hno_new_rem C hC_rem newId hn rfl with heq1 | heq2
            · exact ⟨Or.inl (hB₁_id ▸ ((hwf.2.2.1 A₁ hA₁_mem).2 C.id).mpr ⟨C, hC_orig, rfl, heq1 ▸ hn⟩), ⟨hB₁_id ▸ hC1, hC2⟩, hCn⟩
            · exact ⟨Or.inr (((hwf.2.2.1 A₂ hA₂_mem).2 C.id).mpr ⟨C, hC_orig, rfl, heq2 ▸ hn⟩), ⟨hB₁_id ▸ hC1, hC2⟩, hCn⟩
          · exact absurd rfl hne_new
        · exact absurd hcpar hm.2.2.2.2.2.2.2
  · intro P' hP' k hk
    rcases List.mem_cons.mp (hperm_Ω'.subset hP') with rfl | hrem
    · dsimp only [dagCompose_ectx] at hk
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter, hB₁_id] at hk
      rcases hk with ((hk1 | hk2) | ⟨⟨o, r, τ⟩, ⟨ho2, hi1⟩, rfl⟩) | ⟨⟨o, r, τ⟩, ⟨ho2, hi1⟩, rfl⟩
      · have h1 := hwf.2.2.2.1 A₁ hA₁_mem k hk1
        exact hret_orig_ok k h1.1 h1.2.1 h1.2.2
      · have h2 := hwf.2.2.2.1 A₂ hA₂_mem k hk2
        exact hret_orig_ok k h2.1 h2.2.1 h2.2.2
      · refine ⟨⟨o, r, Or.inl rfl⟩, fun B' hB' p hp => ?_, fun B' hB' p hp => ?_⟩
        · have hp_in1 : (BackSlotKey.loanInner o r, τ) ∈ ectx.inWiresOf A₁.id :=
            List.mem_append_left _ (List.mem_map.mpr ⟨_, List.contains_iff_mem.mp hi1, rfl⟩)
          rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem'
          · simp only [dagCompose_ectx, EdgeResCtx.inWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
              List.mem_append, List.mem_map, List.mem_filter] at hp
            rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · rcases hx with hx | ⟨hx, hnot⟩
              · exact fun heq => hin_12_disj _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩) heq.symm
              · intro heq; dsimp only at heq; injection heq with ho hr
                rcases x with ⟨o', r', τ'⟩; dsimp only at ho hr; subst ho; subst hr
                have hτ : τ' = τ := hnod_eq hin_1_nd (List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩)) hp_in1
                subst hτ; simp at hnot; exact hnot ho2
            · rcases hx with hx | ⟨hx, _⟩
              · exact fun heq => hin_12_disj _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩) heq.symm
              · intro hc; cases hc
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem'
            rw [dagCompose_updRemAbs_id, hin_rem_eq B hB_rem] at hp
            exact fun heq => hin_rem_disj _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩))
              _ (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨B, hB_rem, hp⟩, rfl⟩) heq.symm
        · have hp_out2 : (BackSlotKey.loanInner o r, τ) ∈ ectx.outWiresOf A₂.id :=
            List.mem_append_left _ (List.mem_map.mpr ⟨_, ho2, rfl⟩)
          rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem'
          · simp only [dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
              List.mem_append, List.mem_map, List.mem_filter] at hp
            rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · rcases hx with hx | ⟨hx, hnot⟩
              · exact fun heq => hout_12_disj _ (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩) heq
              · intro heq; dsimp only at heq; injection heq with ho hr
                rcases x with ⟨o', r', τ'⟩; dsimp only at ho hr; subst ho; subst hr
                have hτ : τ' = τ := hnod_eq hout_2_nd (List.mem_append_left _ (List.mem_map.mpr ⟨_, hx, rfl⟩)) hp_out2
                subst hτ; simp [List.contains_iff_mem.mp hi1] at hnot
            · rcases hx with hx | ⟨hx, _⟩ <;> intro hc <;> cases hc
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem'
            rw [dagCompose_updRemAbs_id, hout_rem_eq B hB_rem] at hp
            exact fun heq => hout_rem_disj _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩))
              _ (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨B, hB_rem, hp⟩, rfl⟩) heq.symm
      · refine ⟨⟨o, r, Or.inr rfl⟩, fun B' hB' p hp => ?_, fun B' hB' p hp => ?_⟩
        · have hp_in1 : (BackSlotKey.outerToPipe o r, τ) ∈ ectx.inWiresOf A₁.id :=
            List.mem_append_right _ (List.mem_map.mpr ⟨_, List.contains_iff_mem.mp hi1, rfl⟩)
          rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem'
          · simp only [dagCompose_ectx, EdgeResCtx.inWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
              List.mem_append, List.mem_map, List.mem_filter] at hp
            rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · rcases hx with hx | ⟨hx, _⟩
              · exact fun heq => hin_12_disj _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩) heq.symm
              · intro hc; cases hc
            · rcases hx with hx | ⟨hx, hnot⟩
              · exact fun heq => hin_12_disj _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩)
                  _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩) heq.symm
              · intro heq; dsimp only at heq; injection heq with ho hr
                rcases x with ⟨o', r', τ'⟩; dsimp only at ho hr; subst ho; subst hr
                have hτ : τ' = τ := hnod_eq hin_1_nd (List.mem_append_right _ (List.mem_map.mpr ⟨_, hx, rfl⟩)) hp_in1
                subst hτ; simp at hnot; exact hnot ho2
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem'
            rw [dagCompose_updRemAbs_id, hin_rem_eq B hB_rem] at hp
            exact fun heq => hin_rem_disj _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hp_in1, rfl⟩))
              _ (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨B, hB_rem, hp⟩, rfl⟩) heq.symm
        · have hp_out2 : (BackSlotKey.outerToPipe o r, τ) ∈ ectx.outWiresOf A₂.id :=
            List.mem_append_right _ (List.mem_map.mpr ⟨_, ho2, rfl⟩)
          rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem'
          · simp only [dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte, hB₁_id,
              List.mem_append, List.mem_map, List.mem_filter] at hp
            rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · rcases hx with hx | ⟨hx, _⟩ <;> intro hc <;> cases hc
            · rcases hx with hx | ⟨hx, hnot⟩
              · exact fun heq => hout_12_disj _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩)
                  _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩) heq
              · intro heq; dsimp only at heq; injection heq with ho hr
                rcases x with ⟨o', r', τ'⟩; dsimp only at ho hr; subst ho; subst hr
                have hτ : τ' = τ := hnod_eq hout_2_nd (List.mem_append_right _ (List.mem_map.mpr ⟨_, hx, rfl⟩)) hp_out2
                subst hτ; simp [List.contains_iff_mem.mp hi1] at hnot
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem'
            rw [dagCompose_updRemAbs_id, hout_rem_eq B hB_rem] at hp
            exact fun heq => hout_rem_disj _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩))
              _ (List.mem_map.mpr ⟨p, List.mem_flatMap.mpr ⟨B, hB_rem, hp⟩, rfl⟩) heq.symm
    · obtain ⟨P, hP_rem, rfl⟩ := List.mem_map.mp hrem
      rw [dagCompose_updRemAbs_id, hret_rem_eq P hP_rem] at hk
      have hP := hwf.2.2.2.1 P (hrem_orig P hP_rem) k hk
      exact hret_orig_ok k hP.1 hP.2.1 hP.2.2
  · have hperm_w : (Ω'.abs.flatMap fun A => (dagCompose_ectx ectx B₁ A₂ newId).inWiresOf A.id).Perm
        ((dagCompose_ectx ectx B₁ A₂ newId).inWiresOf newId ++ Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id) := by
      have hp := dagCompose_perm_flatMap (fun A => (dagCompose_ectx ectx B₁ A₂ newId).inWiresOf A.id) hperm_Ω'
      refine hp.trans ?_; rw [List.flatMap_cons, List.flatMap_map]; simp only [dagCompose_updRemAbs_id]
      rw [dagCompose_flatMap_congr_mem _ _ _ hin_rem_eq]
    refine (hperm_w.map Prod.fst).nodup_iff.mpr ?_
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hin_new_nd_fst, (List.nodup_append.mp hin_orig_nd).2.1, fun k hk1 k2 hk2 heq => ?_⟩
    simp only [List.mem_map] at hk1; rcases hk1 with ⟨p, hp, rfl⟩
    exact hin_rem_disj p.1 (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hin_new_sub p hp, rfl⟩) k2 hk2 heq
  · have hperm_w : (Ω'.abs.flatMap fun A => (dagCompose_ectx ectx B₁ A₂ newId).outWiresOf A.id).Perm
        ((dagCompose_ectx ectx B₁ A₂ newId).outWiresOf newId ++ Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id) := by
      have hp := dagCompose_perm_flatMap (fun A => (dagCompose_ectx ectx B₁ A₂ newId).outWiresOf A.id) hperm_Ω'
      refine hp.trans ?_; rw [List.flatMap_cons, List.flatMap_map]; simp only [dagCompose_updRemAbs_id]
      rw [dagCompose_flatMap_congr_mem _ _ _ hout_rem_eq]
    refine (hperm_w.map Prod.fst).nodup_iff.mpr ?_
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hout_new_nd_fst, (List.nodup_append.mp hout_orig_nd).2.1, fun k hk1 k2 hk2 heq => ?_⟩
    simp only [List.mem_map] at hk1; rcases hk1 with ⟨p, hp, rfl⟩
    exact hout_rem_disj p.1 (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hout_new_sub p hp, rfl⟩) k2 hk2 heq
  · intro A' hA' B' hB' p₁ hp₁ p₂ hp₂ heq
    have hex_in : ∃ A ∈ Ω.abs, p₁ ∈ ectx.inWiresOf A.id := by
      rcases List.mem_cons.mp (hperm_Ω'.subset hA') with rfl | hrem
      · rcases List.mem_append.mp (hin_new_sub p₁ hp₁) with h1 | h2
        · exact ⟨A₁, hA₁_mem, h1⟩
        · exact ⟨A₂, hA₂_mem, h2⟩
      · obtain ⟨A, hA_rem, rfl⟩ := List.mem_map.mp hrem
        rw [dagCompose_updRemAbs_id, hin_rem_eq A hA_rem] at hp₁
        exact ⟨A, hrem_orig A hA_rem, hp₁⟩
    have hex_out : ∃ B ∈ Ω.abs, p₂ ∈ ectx.outWiresOf B.id := by
      rcases List.mem_cons.mp (hperm_Ω'.subset hB') with rfl | hrem
      · rcases List.mem_append.mp (hout_new_sub p₂ hp₂) with h1 | h2
        · exact ⟨A₁, hA₁_mem, h1⟩
        · exact ⟨A₂, hA₂_mem, h2⟩
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hrem
        rw [dagCompose_updRemAbs_id, hout_rem_eq B hB_rem] at hp₂
        exact ⟨B, hrem_orig B hB_rem, hp₂⟩
    obtain ⟨A, hA, hp₁'⟩ := hex_in; obtain ⟨B, hB, hp₂'⟩ := hex_out
    exact hwf.wireTyAgree A hA B hB p₁ hp₁' p₂ hp₂' heq
  · intro aid hfr'
    have hnen : aid ≠ newId := fun h => hfr' ⟨A_merged, by simp [Ω', SymState.pushAbs], h.symm⟩
    by_cases h12 : aid = B₁.id ∨ aid = A₂.id
    · dsimp only [newId] at hnen
      rcases h12 with rfl | rfl <;>
        simp [EdgeResCtx.isClearedAt, dagCompose_ectx, hnen]
    · simp only [not_or] at h12
      have hfr_orig : Ω.AbsIdFresh aid := fun ⟨C, hC, hCid⟩ =>
        hfr' ⟨dagCompose_updRemAbs A₁.id A₂.id newId C,
          by simp only [Ω', SymState.pushAbs, List.mem_append, List.mem_map]
             exact Or.inl ⟨C, dagCompose_mem_removeAbs2_iff.mpr ⟨hC, hCid ▸ hB₁_id ▸ h12.1, hCid ▸ h12.2⟩, rfl⟩,
          hCid⟩
      have hclr := hwf.fresh_isClearedAt aid hfr_orig
      simp only [EdgeResCtx.isClearedAt, dagCompose_ectx, newId, beq_false_of_ne hnen,
        beq_false_of_ne h12.1, beq_false_of_ne h12.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hclr.1, hclr.2.1, hclr.2.2.1, hclr.2.2.2.1, hclr.2.2.2.2.1, hclr.2.2.2.2.2]
      simp

omit [LLBCBaseGS GF] in
theorem dagCompose_edgesWF {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {A₁ A₂ B₁ A_merged : RegionAbs}
    (hwf : HandoffEdgesWF Ω edges)
    (hnd : (Ω.abs.map RegionAbs.id).Nodup)
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs)
    (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents) :
    let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
    let Ω' := { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged
    HandoffEdgesWF Ω' (dagCompose_edges A₁.id A₂.id A_merged.id edges) := by
  intro Ω_rem Ω'; let newId := A_merged.id
  have hm := dagCompose_mergeAbs_props hmerge
  have hrem_ne_new : ∀ C ∈ Ω_rem.abs, C.id ≠ newId := fun C hC heq => hfresh ⟨C, hC, heq⟩
  intro e' he'; simp only [dagCompose_edges, List.mem_filterMap] at he'
  rcases he' with ⟨e, he, hremap⟩; obtain ⟨hscoped, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hcpar⟩⟩ := hwf e he
  dsimp only [dagCompose_remapEdge] at hremap
  by_cases hdrop : ((e.prodId == A₂.id && e.consId == A₁.id) || (e.prodId == A₁.id && e.consId == A₂.id)) = true
  · simp [hdrop] at hremap
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hremap
    have hnot_int : ¬ (e.prodId = A₂.id ∧ e.consId = A₁.id) ∧ ¬ (e.prodId = A₁.id ∧ e.consId = A₂.id) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hdrop
      exact ⟨fun ⟨a, b⟩ => hdrop.1 a b, fun ⟨a, b⟩ => hdrop.2 a b⟩
    by_cases hp12 : ((e.prodId == A₁.id) || (e.prodId == A₂.id)) = true
    · simp only [hp12, ↓reduceIte, Option.some.injEq] at hremap; subst hremap
      have hC_ne1 : C.id ≠ A₁.id := fun h => by
        rcases Bool.or_eq_true _ _ |>.mp hp12 with hp1 | hp2
        · have hCA := dagCompose_abs_eq_of_id_eq hnd hC hA₁_mem h; rw [hCA] at hcpar
          exact hno_self A₁ hA₁_mem (beq_iff_eq.mp hp1 ▸ hcpar)
        · exact hnot_int.1 ⟨beq_iff_eq.mp hp2, hCid.symm.trans h⟩
      have hC_ne2 : C.id ≠ A₂.id := fun h => by
        rcases Bool.or_eq_true _ _ |>.mp hp12 with hp1 | hp2
        · exact hnot_int.2 ⟨beq_iff_eq.mp hp1, hCid.symm.trans h⟩
        · have hCA := dagCompose_abs_eq_of_id_eq hnd hC hA₂_mem h; rw [hCA] at hcpar
          exact hno_self A₂ hA₂_mem (beq_iff_eq.mp hp2 ▸ hcpar)
      have hC_rem : C ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hC, hC_ne1, hC_ne2⟩
      refine ⟨fun m₁ m₂ hm_eq => hscoped _ _ fun k v hv => ?_, ⟨A_merged, by simp [Ω', SymState.pushAbs], rfl⟩,
        ⟨dagCompose_updRemAbs A₁.id A₂.id newId C, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨C, hC_rem, rfl⟩, hCid, ?_⟩⟩
      · rcases Bool.or_eq_true _ _ |>.mp hp12 with hp1 | hp2
        · rw [beq_iff_eq.mp hp1, SlotValMap.remapChildEdgeIn_left]
          exact hCid ▸ hm_eq (2 * k) v (by simpa [beq_iff_eq.mp hp1, SlotValMap.remapChildEdgeIn_left] using hv)
        · rw [beq_iff_eq.mp hp2, SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hne]
          exact hCid ▸ hm_eq (2 * k + 1) v (by
            simpa [beq_iff_eq.mp hp2, SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hne] using hv)
      · refine (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C newId).mpr (Or.inl ⟨rfl, ?_⟩)
        rcases Bool.or_eq_true _ _ |>.mp hp12 with hp1 | hp2
        · exact Or.inl (beq_iff_eq.mp hp1 ▸ hcpar)
        · exact Or.inr (Or.inl (beq_iff_eq.mp hp2 ▸ hcpar))
    · simp only [hp12, Bool.false_eq_true, ↓reduceIte] at hremap
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hp12
      have hP_ne1 : P.id ≠ A₁.id := fun h => hp12.1 (hPid.symm.trans h)
      have hP_ne2 : P.id ≠ A₂.id := fun h => hp12.2 (hPid.symm.trans h)
      have hP_rem : P ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hP_ne1, hP_ne2⟩
      have hP_ne_new : P.id ≠ newId := hrem_ne_new P hP_rem
      by_cases hc1 : (e.consId == A₁.id) = true
      · simp only [hc1, ↓reduceIte, Option.some.injEq] at hremap; subst hremap
        have hC_eq := dagCompose_abs_eq_of_id_eq hnd hC hA₁_mem (hCid.trans (beq_iff_eq.mp hc1))
        have hpar_B1 : P.id ∈ B₁.parents := by
          have hcparP : P.id ∈ A₁.parents := hPid.symm ▸ (hC_eq ▸ hcpar)
          rcases hB₁_par with hb | hb <;> simp [hb, hcparP, hP_ne2]
        refine ⟨fun m₁ m₂ hm_eq => hscoped _ _ fun k v hv => ?_,
          ⟨dagCompose_updRemAbs A₁.id A₂.id newId P, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨P, hP_rem, rfl⟩, hPid⟩,
          ⟨A_merged, by simp [Ω', SymState.pushAbs], rfl, hPid ▸ (dagCompose_mem_merged_parents_iff hmerge).mpr
            ⟨Or.inl hpar_B1, hB₁_id ▸ hP_ne1, hP_ne2, hP_ne_new⟩⟩⟩
        rw [beq_iff_eq.mp hc1, SlotValMap.remapMergedIn_left _ _ _ _ _ _ (hPid ▸ hP_ne2)]
        exact hm_eq (2 * k) v (by simpa [beq_iff_eq.mp hc1, SlotValMap.remapMergedIn_left _ _ _ _ _ _ (hPid ▸ hP_ne2)] using hv)
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hremap
        by_cases hc2 : (e.consId == A₂.id) = true
        · simp only [hc2, ↓reduceIte, Option.some.injEq] at hremap; subst hremap
          have hC_eq := dagCompose_abs_eq_of_id_eq hnd hC hA₂_mem (hCid.trans (beq_iff_eq.mp hc2))
          refine ⟨fun m₁ m₂ hm_eq => hscoped _ _ fun k v hv => ?_,
            ⟨dagCompose_updRemAbs A₁.id A₂.id newId P, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨P, hP_rem, rfl⟩, hPid⟩,
            ⟨A_merged, by simp [Ω', SymState.pushAbs], rfl, hPid ▸ (dagCompose_mem_merged_parents_iff hmerge).mpr
              ⟨Or.inr (hPid.symm ▸ (hC_eq ▸ hcpar)), hB₁_id ▸ hP_ne1, hP_ne2, hP_ne_new⟩⟩⟩
          rw [beq_iff_eq.mp hc2, SlotValMap.remapMergedIn_right _ _ _ _ _ _ (hPid ▸ hP_ne1)]
          exact hm_eq (2 * k + 1) v (by simpa [beq_iff_eq.mp hc2, SlotValMap.remapMergedIn_right _ _ _ _ _ _ (hPid ▸ hP_ne1)] using hv)
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hremap; subst hremap
          have hC_rem : C ∈ Ω_rem.abs := dagCompose_mem_removeAbs2_iff.mpr
            ⟨hC, fun h => by simp [hCid.symm.trans h] at hc1, fun h => by simp [hCid.symm.trans h] at hc2⟩
          refine ⟨hscoped,
            ⟨dagCompose_updRemAbs A₁.id A₂.id newId P, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨P, hP_rem, rfl⟩, hPid⟩,
            ⟨dagCompose_updRemAbs A₁.id A₂.id newId C, by simp [Ω', SymState.pushAbs]; exact Or.inl ⟨C, hC_rem, rfl⟩, hCid,
              (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId C e.prodId).mpr
                (Or.inr ⟨hPid ▸ hP_ne_new, hp12.1, hp12.2, hcpar⟩)⟩⟩

omit [LLBCBaseGS GF] in
theorem dagCompose_edgesExtraIn_newId_wf {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} (id₁ id₂ newId : AbsId) (hne : id₁ ≠ id₂) (m : SlotValMap ctx)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hfresh : ((Ω.removeAbs id₁).removeAbs id₂).AbsIdFresh newId)
    (edges : List (HandoffEdge ctx GF)) (hwf : HandoffEdgesWF Ω edges) :
    ([∗list] p ∈ edgesExtraIn (dagCompose_edges id₁ id₂ newId edges) newId, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraIn edges id₁).filter (fun q => q.1 != id₂),
        p.2 (m.remapMergedIn id₁ id₂ newId true)) ∗
      ([∗list] p ∈ (edgesExtraIn edges id₂).filter (fun q => q.1 != id₁),
        p.2 (m.remapMergedIn id₁ id₂ newId false)) := by
  induction edges with
  | nil => simp only [dagCompose_edges, edgesExtraIn, List.filterMap_nil, List.filter_nil, List.map_nil]
           iintro _; isplitl [] <;> (iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial)
  | cons e es ih =>
    have ih' := ih fun x hx => hwf x (.tail _ hx); dsimp only [dagCompose_edges, edgesExtraIn] at ih'
    obtain ⟨_, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hcpar⟩⟩ := hwf e (.head _)
    have hns : e.prodId ≠ e.consId := fun heq => hno_self C hC (hCid ▸ heq ▸ hcpar)
    simp only [dagCompose_edges, List.filterMap_cons, edgesExtraIn]; dsimp only [dagCompose_remapEdge]
    by_cases hdrop : ((e.prodId == id₂ && e.consId == id₁) || (e.prodId == id₁ && e.consId == id₂)) = true
    · simp only [hdrop, ↓reduceIte]
      rcases (by simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hdrop :
        (e.prodId = id₂ ∧ e.consId = id₁) ∨ (e.prodId = id₁ ∧ e.consId = id₂)) with ⟨hp2, hc1⟩ | ⟨hp1, hc2⟩
      · simp [hp2, hc1, hne]; exact ih'
      · simp [hp1, hc2, hne.symm]; exact ih'
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      by_cases hp12 : ((e.prodId == id₁) || (e.prodId == id₂)) = true
      · have h12 : e.prodId = id₁ ∨ e.prodId = id₂ := by simpa [Bool.or_eq_true, beq_iff_eq] using hp12
        have hC1 : C.id ≠ id₁ := fun h => by rcases h12 with a | b; exact hns (a.trans (hCid.symm.trans h).symm); simp [b, hCid.symm.trans h] at hdrop
        have hC2 : C.id ≠ id₂ := fun h => by rcases h12 with a | b; simp [a, hCid.symm.trans h] at hdrop; exact hns (b.trans (hCid.symm.trans h).symm)
        simp only [hp12, ↓reduceIte, List.filter_cons, beq_false_of_ne (hCid ▸ dagCompose_fresh_ne_of_ne hfresh hC hC1 hC2),
          beq_false_of_ne (hCid ▸ hC1), beq_false_of_ne (hCid ▸ hC2), Bool.false_eq_true]; exact ih'
      · simp only [hp12, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (e.consId == id₁) = true
        · have hc1' := beq_iff_eq.mp hc1
          have hne_p2 : (e.prodId != id₂) = true := bne_iff_ne.mpr fun h => by simp [h, hc1'] at hdrop
          simp only [hc1', beq_false_of_ne hne, hne_p2, List.filter_cons, List.map_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
          icases ih' $$ Htl with ⟨H1, H2⟩; isplitl [Hhd H1]; · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd H1
          · iexact H2
        · by_cases hc2 : (e.consId == id₂) = true
          · have hc2' := beq_iff_eq.mp hc2
            have hne_p1 : (e.prodId != id₁) = true := bne_iff_ne.mpr fun h => by simp [h, hc2'] at hdrop
            simp only [hc2', beq_false_of_ne hne.symm, hne_p1, List.filter_cons, List.map_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
            icases ih' $$ Htl with ⟨H1, H2⟩; isplitl [H1]; · iexact H1
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd H2
          · have hCn := dagCompose_fresh_ne_of_ne hfresh hC (fun h => by simp [hCid.symm.trans h] at hc1) (fun h => by simp [hCid.symm.trans h] at hc2)
            simp only [hc1, hc2, List.filter_cons, beq_false_of_ne (hCid ▸ hCn), Bool.false_eq_true, ↓reduceIte]; exact ih'

omit [LLBCBaseGS GF] in
theorem dagCompose_edgesExtraOut_newId_wf {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} (id₁ id₂ newId : AbsId) (hne : id₁ ≠ id₂) (m_out₁ m_out₂ : SlotValMap ctx)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hfresh : ((Ω.removeAbs id₁).removeAbs id₂).AbsIdFresh newId)
    (edges : List (HandoffEdge ctx GF)) (hwf : HandoffEdgesWF Ω edges) :
    ([∗list] p ∈ (edgesExtraOut edges id₁).filter (fun q => q.1 != id₂), p.2 m_out₁) ∗
    ([∗list] p ∈ (edgesExtraOut edges id₂).filter (fun q => q.1 != id₁), p.2 m_out₂) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut (dagCompose_edges id₁ id₂ newId edges) newId,
        p.2 (SlotValMap.mergeEdgeOut id₁ id₂ newId m_out₁ m_out₂ keepNonEdge)) := by
  induction edges with
  | nil => simp only [dagCompose_edges, edgesExtraOut, List.filterMap_nil, List.filter_nil, List.map_nil]
           iintro ⟨_, _⟩; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | cons e es ih =>
    have ih' := ih fun x hx => hwf x (.tail _ hx); dsimp only [dagCompose_edges, edgesExtraOut] at ih'
    obtain ⟨hscoped, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hcpar⟩⟩ := hwf e (.head _)
    have hns : e.prodId ≠ e.consId := fun heq => hno_self C hC (hCid ▸ heq ▸ hcpar)
    simp only [dagCompose_edges, List.filterMap_cons, edgesExtraOut]; dsimp only [dagCompose_remapEdge]
    by_cases hdrop : ((e.prodId == id₂ && e.consId == id₁) || (e.prodId == id₁ && e.consId == id₂)) = true
    · simp only [hdrop, ↓reduceIte]
      rcases (by simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hdrop :
        (e.prodId = id₂ ∧ e.consId = id₁) ∨ (e.prodId = id₁ ∧ e.consId = id₂)) with ⟨hp2, hc1⟩ | ⟨hp1, hc2⟩
      · simp [hp2, hc1, hne.symm]; exact ih'
      · simp [hp1, hc2, hne]; exact ih'
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      by_cases hp1 : (e.prodId == id₁) = true
      · have hp1' := beq_iff_eq.mp hp1
        have hC1 : C.id ≠ id₁ := fun h => hns (hp1'.trans (hCid.symm.trans h).symm)
        have hC2 : C.id ≠ id₂ := fun h => by simp [hp1', hCid.symm.trans h] at hdrop
        have hCn := dagCompose_fresh_ne_of_ne hfresh hC hC1 hC2
        simp only [hp1', beq_false_of_ne hne, bne_iff_ne.mpr (hCid ▸ hC2), List.filter_cons, List.map_cons,
          beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨H1, H2⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hhd, H1'⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
        · dsimp only; iapply (hscoped m_out₁ ((SlotValMap.mergeEdgeOut id₁ id₂ newId m_out₁ m_out₂ keepNonEdge).remapChildEdgeIn id₁ id₂ newId e.consId)
            fun k v hv => by
              rw [hp1'] at hv ⊢
              rw [SlotValMap.remapChildEdgeIn_left,
                SlotValMap.mergeEdgeOut_even id₁ id₂ newId e.consId k m_out₁ m_out₂ (hCid ▸ hC1) (hCid ▸ hC2) (hCid ▸ hCn) keepNonEdge]
              exact hv); iexact Hhd
        · iapply ih'; iframe H1' H2
      · by_cases hp2 : (e.prodId == id₂) = true
        · have hp2' := beq_iff_eq.mp hp2
          have hC1 : C.id ≠ id₁ := fun h => by simp [hp2', hCid.symm.trans h] at hdrop
          have hC2 : C.id ≠ id₂ := fun h => hns (hp2'.trans (hCid.symm.trans h).symm)
          have hCn := dagCompose_fresh_ne_of_ne hfresh hC hC1 hC2
          simp only [hp2', beq_false_of_ne hne.symm, bne_iff_ne.mpr (hCid ▸ hC1), List.filter_cons, List.map_cons,
            beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
          iintro ⟨H1, H2⟩; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hhd, H2'⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
          · dsimp only; iapply (hscoped m_out₂ ((SlotValMap.mergeEdgeOut id₁ id₂ newId m_out₁ m_out₂ keepNonEdge).remapChildEdgeIn id₁ id₂ newId e.consId)
              fun k v hv => by
                rw [hp2'] at hv ⊢
                rw [SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hne,
                  SlotValMap.mergeEdgeOut_odd id₁ id₂ newId e.consId k m_out₁ m_out₂ (hCid ▸ hC1) (hCid ▸ hC2) (hCid ▸ hCn) keepNonEdge]
                exact hv); iexact Hhd
          · iapply ih'; iframe H1 H2'
        · have hPn := dagCompose_fresh_ne_of_ne hfresh hP (fun h => by simp [hPid.symm.trans h] at hp1) (fun h => by simp [hPid.symm.trans h] at hp2)
          simp only [hp1, hp2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          by_cases hc1 : (e.consId == id₁) = true
          · simp only [hc1, beq_false_of_ne (hPid ▸ hPn), ↓reduceIte, List.filter_cons]; exact ih'
          · by_cases hc2 : (e.consId == id₂) = true <;> simp only [hc1, hc2, beq_false_of_ne (hPid ▸ hPn), Bool.false_eq_true, ↓reduceIte, List.filter_cons] <;> exact ih'

omit [LLBCBaseGS GF] in
theorem dagCompose_edgesExtraIn_rem_wf {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    (id₁ id₂ newId cid : AbsId) (hne₁ : cid ≠ id₁) (hne₂ : cid ≠ id₂) (hnen : cid ≠ newId)
    (m : SlotValMap ctx) :
    ∀ edges : List (HandoffEdge ctx GF), (∀ e ∈ edges, HandoffEdgeScoped e) →
      ([∗list] p ∈ edgesExtraIn (dagCompose_edges id₁ id₂ newId edges) cid, p.2 m) ⊢@{IProp GF}
        ([∗list] p ∈ edgesExtraIn edges cid, p.2 (m.remapChildEdgeIn id₁ id₂ newId cid))
  | [], _ => by simp [dagCompose_edges, edgesExtraIn]
  | e :: es, hsc => by
    have ih := dagCompose_edgesExtraIn_rem_wf id₁ id₂ newId cid hne₁ hne₂ hnen m es fun x hx => hsc x (.tail _ hx)
    dsimp only [dagCompose_edges, edgesExtraIn] at ih
    simp only [dagCompose_edges, List.filterMap_cons, edgesExtraIn]; dsimp only [dagCompose_remapEdge]
    by_cases hdrop : ((e.prodId == id₂ && e.consId == id₁) || (e.prodId == id₁ && e.consId == id₂)) = true
    · have hnc : (e.consId == cid) = false := beq_false_of_ne fun heq => by
        rcases (by simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hdrop :
          (e.prodId = id₂ ∧ e.consId = id₁) ∨ (e.prodId = id₁ ∧ e.consId = id₂)) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne₁ (heq.symm.trans h)
        · exact hne₂ (heq.symm.trans h)
      simp only [hdrop, hnc, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      by_cases hp12 : ((e.prodId == id₁) || (e.prodId == id₂)) = true
      · simp only [hp12, ↓reduceIte, List.filter_cons]
        by_cases hc : (e.consId == cid) = true
        · simp only [hc, ↓reduceIte, List.map_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]; · rw [beq_iff_eq.mp hc]; iexact Hhd
          · iapply ih; iexact Htl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [hp12, Bool.false_eq_true, ↓reduceIte]
        have hp_ne : e.prodId ≠ id₁ ∧ e.prodId ≠ id₂ := by simpa [Bool.or_eq_true, beq_iff_eq] using hp12
        by_cases hc1 : (e.consId == id₁) = true
        · have hnc : (e.consId == cid) = false := beq_false_of_ne fun heq => hne₁ (heq.symm.trans (beq_iff_eq.mp hc1))
          simp only [hc1, hnc, beq_false_of_ne hnen.symm, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
        · by_cases hc2 : (e.consId == id₂) = true
          · have hnc : (e.consId == cid) = false := beq_false_of_ne fun heq => hne₂ (heq.symm.trans (beq_iff_eq.mp hc2))
            simp only [hc1, hc2, hnc, beq_false_of_ne hnen.symm, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
          · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
            by_cases hc : (e.consId == cid) = true
            · simp only [hc, ↓reduceIte, List.map_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
              iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
              · iapply (hsc e (.head _) m (m.remapChildEdgeIn id₁ id₂ newId cid) fun k v hv => by
                  rw [SlotValMap.remapChildEdgeIn_other id₁ id₂ newId cid m _ fun _ =>
                    ⟨fun heq => by cases heq; exact hp_ne.1 rfl, fun heq => by cases heq; exact hp_ne.2 rfl⟩]
                  exact hv); iexact Hhd
              · iapply ih; iexact Htl
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact ih

omit [LLBCBaseGS GF] in
theorem dagCompose_edgesExtraOut_rem_wf {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} (id₁ id₂ newId pid : AbsId) (hne₁ : pid ≠ id₁) (hne₂ : pid ≠ id₂) (hnen : pid ≠ newId)
    (hfresh : ((Ω.removeAbs id₁).removeAbs id₂).AbsIdFresh newId)
    (m_out : SlotValMap ctx) (edges : List (HandoffEdge ctx GF)) (hwf : HandoffEdgesWF Ω edges) :
    ([∗list] p ∈ edgesExtraOut edges pid, p.2 m_out) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut (dagCompose_edges id₁ id₂ newId edges) pid,
        p.2 (m_out.remapParentEdgeOut pid id₁ id₂ newId)) := by
  induction edges with
  | nil => simp [dagCompose_edges, edgesExtraOut]
  | cons e es ih =>
    have ih' := ih fun x hx => hwf x (.tail _ hx); dsimp only [dagCompose_edges, edgesExtraOut] at ih'
    obtain ⟨hsc_e, _, ⟨C, hC, hCid, _⟩⟩ := hwf e (.head _)
    simp only [dagCompose_edges, List.filterMap_cons, edgesExtraOut]; dsimp only [dagCompose_remapEdge]
    by_cases hdrop : ((e.prodId == id₂ && e.consId == id₁) || (e.prodId == id₁ && e.consId == id₂)) = true
    · have hnp : (e.prodId == pid) = false := beq_false_of_ne fun heq => by
        rcases (by simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hdrop :
          (e.prodId = id₂ ∧ e.consId = id₁) ∨ (e.prodId = id₁ ∧ e.consId = id₂)) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne₂ (heq.symm.trans h)
        · exact hne₁ (heq.symm.trans h)
      simp only [hdrop, hnp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih'
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      by_cases hp12 : ((e.prodId == id₁) || (e.prodId == id₂)) = true
      · have hnp : (e.prodId == pid) = false := beq_false_of_ne fun heq => by
          rcases Bool.or_eq_true _ _ |>.mp hp12 with h | h <;> first | exact hne₁ (heq.symm.trans (beq_iff_eq.mp h)) | exact hne₂ (heq.symm.trans (beq_iff_eq.mp h))
        simp only [hp12, hnp, beq_false_of_ne hnen.symm, ↓reduceIte, List.filter_cons]; exact ih'
      · simp only [hp12, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (e.consId == id₁) = true
        · simp only [hc1, ↓reduceIte, List.filter_cons]
          by_cases hp : (e.prodId == pid) = true
          · simp only [hp, ↓reduceIte, List.map_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
            · dsimp only; iapply (hsc_e m_out ((m_out.remapParentEdgeOut pid id₁ id₂ newId).remapMergedIn id₁ id₂ newId true) fun k v hv => by
                rw [beq_iff_eq.mp hc1, beq_iff_eq.mp hp] at hv ⊢
                rw [SlotValMap.remapMergedIn_left _ _ _ _ _ _ hne₂, SlotValMap.remapParentEdgeOut_even]
                exact hv); iexact Hhd
            · iapply ih'; iexact Htl
          · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih'
        · by_cases hc2 : (e.consId == id₂) = true
          · simp only [Bool.eq_false_iff.mpr hc1, hc2, Bool.false_eq_true, ↓reduceIte]
            by_cases hp : (e.prodId == pid) = true
            · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
              iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
              · dsimp only; iapply (hsc_e m_out ((m_out.remapParentEdgeOut pid id₁ id₂ newId).remapMergedIn id₁ id₂ newId false) fun k v hv => by
                  rw [beq_iff_eq.mp hc2, beq_iff_eq.mp hp] at hv ⊢
                  rw [SlotValMap.remapMergedIn_right _ _ _ _ _ _ hne₁, SlotValMap.remapParentEdgeOut_odd]
                  exact hv); iexact Hhd
              · iapply ih'; iexact Htl
            · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]; exact ih'
          · simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
            have hC1 : C.id ≠ id₁ := fun h => by simp [hCid.symm.trans h] at hc1
            have hC2 : C.id ≠ id₂ := fun h => by simp [hCid.symm.trans h] at hc2
            have hCn := dagCompose_fresh_ne_of_ne hfresh hC hC1 hC2
            by_cases hp : (e.prodId == pid) = true
            · simp only [hp, ↓reduceIte, List.map_cons]; iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
              iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hhd]
              · iapply (hsc_e m_out (m_out.remapParentEdgeOut pid id₁ id₂ newId) fun k v hv => by
                  rw [SlotValMap.remapParentEdgeOut_other pid id₁ id₂ newId m_out _ fun _ _ h => ?_]
                  exact hv
                  rcases h with rfl | rfl | rfl <;> intro heq <;> cases heq
                  · exact hCn hCid
                  · exact hC1 hCid
                  · exact hC2 hCid); iexact Hhd
              · iapply ih'; iexact Htl
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ih'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem dagCompose_hhe_internal {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {edges : List (HandoffEdge ctx GF)} {A₁ A₂ : RegionAbs}
    (hwf_e : HandoffEdgesWF Ω edges)
    (m_out₂ m_in₁ : SlotValMap ctx) (hm_ext : SlotMapExtends m_out₂ m_in₁) :
    ∀ es : List (HandoffEdge ctx GF), (∀ e ∈ es, e ∈ edges) →
      ([∗list] p ∈ (edgesExtraOut es A₂.id).filter (fun q => q.1 == A₁.id), p.2 m_out₂) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraIn es A₁.id).filter (fun q => q.1 == A₂.id), p.2 m_in₁)
  | [], _ => by simp [edgesExtraOut, edgesExtraIn]
  | e :: es, hsub => by
    have ih_s := dagCompose_hhe_internal (A₁ := A₁) (A₂ := A₂) hwf_e m_out₂ m_in₁ hm_ext es fun x hx => hsub x (.tail _ hx)
    have he_mem := hsub e (.head _)
    by_cases hp2 : e.prodId = A₂.id <;> by_cases hc1 : e.consId = A₁.id
    · simp only [edgesExtraOut, edgesExtraIn, hp2, hc1, beq_self_eq_true, ↓reduceIte, List.filter_cons, List.map_cons]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hhd]
      · iapply ((hwf_e e he_mem).1 m_out₂ m_in₁ fun k v hv => hm_ext _ _ hv); iexact Hhd
      · dsimp only [edgesExtraOut, edgesExtraIn] at ih_s; iapply ih_s; iexact Htl
    · simp only [edgesExtraOut, edgesExtraIn, hp2, beq_self_eq_true, beq_false_of_ne hc1,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.map_cons]; exact ih_s
    · simp only [edgesExtraOut, edgesExtraIn, hc1, beq_self_eq_true, beq_false_of_ne hp2,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.map_cons]; exact ih_s
    · simp only [edgesExtraOut, edgesExtraIn, List.filter_cons, beq_false_of_ne hp2,
        beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]; exact ih_s


end DagComposeHelpers

end Aeneas.IrisWP
