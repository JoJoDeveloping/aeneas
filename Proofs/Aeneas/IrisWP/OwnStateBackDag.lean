/-
  Wave-3A 7-Constructor `InterpAbsBackSpec` & Whole-DAG `InterpAbsDag`
  (`Aeneas.IrisWP.OwnStateBackDag`, Stage A2 of Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateBackTreeSubst` (`BackTree`, `BackTreeRun`,
  `InterpBackTreeInit`, `BackTree.usedLoans`, `BackTreeRun_congr_loan_iff`, `BackTreeRun_swapLoan_iff`,
  `BackTreePlan_swapLoan`, `InterpBackTreeInit_swapLoan`, `BackTree_exec_step`):
  - **Section 2 (`AbsBackSpecs`)**: `BackTreeRun`-backed `InterpAbsBackSpec`, `InterpAbsBackWith`,
      `InterpAbsBack` (`of_init`, `of_direct`, `of_deferred`, `fire`, `extends`, `ownedBypasses_ready`,
      `retarget_inOut`, `extract_direct_entries`, `entries_perm`, `move_inKey_to_wireIn`,
      `parents_irrel`, `congr_ctx`, `swapLoan`).
  - **Section 3 (`AbsDagSection`)**: Whole-DAG `AbsDagMeta`, `allUnfiredReservedKeys`,
      `InterpAbsDag` (`bypassReqs_ready`, `empty`, `F_abs_len_eq`, `insert_slot`, `push_abs`,
      `removeParentAll`, `focus_abs`, `focus_for_remove`, `focus_for_remove_fired`,
      `congr_ctx`, `substLoan_rename`).
  - **Section 4**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackTree
import Proofs.Aeneas.IrisWP.OwnStateBackTreeSubst
import Proofs.Aeneas.IrisWP.OwnStateAbsPartitionPerm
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

section InterpAbsBackAndDag

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 2: `InterpAbsBackSpec`, `InterpAbsBackWith`, `InterpAbsBack`, & Combinators -/

section AbsBackSpecs

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/- Use `slotValMap_swapLoan_apply` and `slotValMap_swapLoan_involutive` from `OwnStateBackTreeSubst`. -/

omit [LLBCBaseGS GF] in
private theorem mem_usedLoans_swapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ (t : BackTree ctx GF) (ℓ : LLBC.Loan),
      ℓ ∈ (t.swapLoan ctx ℓ_new ℓ_old).usedLoans →
      ∃ ℓ₀ ∈ t.usedLoans, swapSlotKey ℓ_new ℓ_old (.loan ℓ₀) = .loan ℓ := by
  let swK := swapSlotKey ℓ_new ℓ_old
  have aux_list : ∀ (ks : List BackSlotKey) (ℓ : LLBC.Loan),
      ℓ ∈ (ks.map swK).filterMap (fun | .loan l => some l | _ => none) →
      ∃ ℓ₀ ∈ ks.filterMap (fun | .loan l => some l | _ => none), swK (.loan ℓ₀) = .loan ℓ := by
    intro ks ℓ hmem
    simp only [List.mem_filterMap, List.mem_map] at hmem ⊢
    rcases hmem with ⟨k, ⟨k₀, hk₀, rfl⟩, hkl⟩
    cases k₀ with
    | loan ℓ₀ =>
      dsimp only [swK, swapSlotKey] at hkl
      injection hkl with hℓ
      refine ⟨ℓ₀, ⟨.loan ℓ₀, hk₀, rfl⟩, ?_⟩
      simp only [swK, swapSlotKey, hℓ]
    | loanInner _ _ => dsimp only [swK, swapSlotKey] at hkl; cases hkl
    | proj _ _ => dsimp only [swK, swapSlotKey] at hkl; cases hkl
    | callWire _ _ _ => dsimp only [swK, swapSlotKey] at hkl; cases hkl
  intro t; induction t with
  | leaf u =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans] at hℓ
    have hmap :
        (u.inKeys.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst ++
          (u.outKeys.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst ++
          u.internalKeys.map swK ++ u.firedSet.map swK =
        (u.inKeys.map Prod.fst ++ u.outKeys.map Prod.fst ++ u.internalKeys ++ u.firedSet).map swK := by
      simp [List.map_append, List.map_map, Function.comp_def, swK, swapSlotPair]
    rw [hmap] at hℓ
    exact aux_list _ ℓ hℓ
  | compose t₁ t₂ ih₁ ih₂ | seq t₁ t₂ ih₁ ih₂ =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · obtain ⟨ℓ₀, hl, he⟩ := ih₁ ℓ h1; exact ⟨ℓ₀, Or.inl hl, he⟩
    · obtain ⟨ℓ₀, hl, he⟩ := ih₂ ℓ h2; exact ⟨ℓ₀, Or.inr hl, he⟩
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · have hmap :
          preInternal.map swK ++ preFired.map swK ++
            (preOldIn.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst ++
            (preNewIn.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst =
          (preInternal ++ preFired ++ preOldIn.map Prod.fst ++ preNewIn.map Prod.fst).map swK := by
        simp [List.map_append, List.map_map, Function.comp_def, swK, swapSlotPair]
      rw [hmap] at h1
      obtain ⟨ℓ₀, hl, he⟩ := aux_list _ ℓ h1
      exact ⟨ℓ₀, Or.inl hl, he⟩
    · obtain ⟨ℓ₀, hl, he⟩ := ih ℓ h2; exact ⟨ℓ₀, Or.inr hl, he⟩
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · have hmap :
          postInternal.map swK ++ postOverwrite.map swK ++
            (postOldOut.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst ++
            (postNewOut.map (swapSlotPair ℓ_new ℓ_old)).map Prod.fst =
          (postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst).map swK := by
        simp [List.map_append, List.map_map, Function.comp_def, swK, swapSlotPair]
      rw [hmap] at h1
      obtain ⟨ℓ₀, hl, he⟩ := aux_list _ ℓ h1
      exact ⟨ℓ₀, Or.inl hl, he⟩
    · obtain ⟨ℓ₀, hl, he⟩ := ih ℓ h2; exact ⟨ℓ₀, Or.inr hl, he⟩
  | scopedPreWrap wrapFn coercions t ih =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans, List.mem_append] at hℓ ⊢
    rcases hℓ with h1 | h2
    · have hmap : (coercions.map (swapCoercion ℓ_new ℓ_old)).map Prod.fst = (coercions.map Prod.fst).map swK := by
        simp [List.map_map, Function.comp_def, swK, swapCoercion]
      rw [hmap] at h1
      obtain ⟨ℓ₀, hl, he⟩ := aux_list _ ℓ h1
      exact ⟨ℓ₀, Or.inl hl, he⟩
    · obtain ⟨ℓ₀, hl, he⟩ := ih ℓ h2; exact ⟨ℓ₀, Or.inr hl, he⟩
  | bypass _ _ internalKeys =>
    intro ℓ hℓ
    simp only [BackTree.swapLoan, BackTree.usedLoans] at hℓ ⊢
    exact aux_list internalKeys ℓ hℓ

omit [LLBCBaseGS GF] in
private theorem treeBypasses_swapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      (t.swapLoan ctx ℓ_new ℓ_old).treeBypasses = t.treeBypasses.map (swapBypassSig ℓ_new ℓ_old)
  | .leaf _ => by simp [BackTree.swapLoan, BackTree.treeBypasses, swapBypassSig, BypassSig.map]
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.swapLoan, BackTree.treeBypasses,
      treeBypasses_swapLoan ℓ_new ℓ_old t₁, treeBypasses_swapLoan ℓ_new ℓ_old t₂, List.map_append]
  | .preWrap _ _ _ _ _ t₀ => by
    simp [BackTree.swapLoan, BackTree.treeBypasses, preWrapBypassSig, swapBypassSig, BypassSig.map,
      treeBypasses_swapLoan ℓ_new ℓ_old t₀]
  | .postWrap t₀ _ _ _ postOverwrite _ => by
    cases postOverwrite <;>
      simp [BackTree.swapLoan, BackTree.treeBypasses, postWrapBypassSig, swapBypassSig, BypassSig.map,
        swapSlotPair, treeBypasses_swapLoan ℓ_new ℓ_old t₀]
  | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.swapLoan, BackTree.treeBypasses, treeBypasses_swapLoan ℓ_new ℓ_old t₀]
  | .bypass _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_mem_of_count_le_pos {α : Type} [DecidableEq α] {xs ys : List α}
    (hle : ∀ q, xs.count q ≤ ys.count q) {p : α} (hp : p ∈ xs) : p ∈ ys :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hle p))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dag_nodup_fst_unique_pair {α β : Type} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {p q : α × β} (hp : p ∈ l) (hq : q ∈ l)
    (hfst : p.1 = q.1) : p = q := by
  induction l with
  | nil => cases hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpx <;> rcases List.mem_cons.mp hq with rfl | hqx
    · rfl
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨q, hqx, hfst.symm⟩))
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨p, hpx, hfst⟩))
    · exact ih hnd.2 hpx hqx

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backDepSummary_map_allows_iff {f : BackSlotKey × SymTy → BackSlotKey × SymTy}
    (finv : ∀ p, f (f p) = p)
    (ds : BackDepSummary) (blocked readyOut : List (BackSlotKey × SymTy)) :
    (ds.map f).allows blocked readyOut ↔ ds.allows (blocked.map f) (readyOut.map f) := by
  unfold BackDepSummary.allows BackDepSummary.map
  dsimp only
  rw [List.map_eq_nil_iff]
  refine or_congr .rfl ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
    obtain ⟨hnp, hnd⟩ := h q₀ hq₀
    refine ⟨fun hc => hnp (List.mem_map.mpr ⟨f q₀, hc, finv q₀⟩), fun p hp hc => ?_⟩
    rw [List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
    exact hnd p₀ hp₀ (List.mem_map.mpr ⟨(f p₀, f q₀), hc, by simp [finv]⟩)
  · obtain ⟨hnp, hnd⟩ := h (f q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    refine ⟨fun hc => hnp ?_, fun p hp hc => ?_⟩
    · rw [List.mem_map] at hc; rcases hc with ⟨x, hx, hxq⟩
      have hx' : f q = x := by rw [← hxq, finv x]
      exact hx' ▸ hx
    · rw [List.mem_map] at hc; rcases hc with ⟨⟨x, y⟩, hxy, hpe⟩
      simp only [Prod.mk.injEq] at hpe
      have hx : f p = x := by rw [← hpe.1, finv x]
      have hy : f q = y := by rw [← hpe.2, finv y]
      subst hx; subst hy
      exact hnd (f p) (List.mem_map.mpr ⟨p, hp, rfl⟩) hxy

private theorem InterpBackTreeInit_treeBypasses_inKeys
    (t : BackTree ctx GF) (need : BackKeyTree) :
    InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need ⊢@{IProp GF}
      ⌜∀ b ∈ t.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst,
        k ∈ t.guardKeys ++ t.writtenKeys ++ need.flatten.map Prod.fst⌝ ∗
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need := by
  induction t generalizing need with
  | leaf u =>
    unfold InterpBackTreeInit
    iintro ⟨%rfl, Hh, Hs⟩
    isplitr
    · ipureintro; intro b hb k hk
      simp only [BackTree.treeBypasses, List.mem_singleton] at hb; subst hb
      exact List.mem_append_right _ hk
    · isplitr; · ipureintro; rfl
      iframe Hh Hs
  | compose t₁ t₂ ih₁ ih₂ | seq t₁ t₂ ih₁ ih₂ =>
    unfold InterpBackTreeInit
    iintro ⟨%n₁, %n₂, %hinfo, H1, H2⟩
    icases (ih₁ n₁) $$ H1 with ⟨%hb1, H1'⟩; icases (ih₂ n₂) $$ H2 with ⟨%hb2, H2'⟩
    isplitr
    · ipureintro; intro b hb k hk
      simp only [BackTree.treeBypasses, List.mem_append] at hb
      simp only [BackTree.guardKeys, BackTree.writtenKeys, hinfo.1, BackKeyTree.flatten, List.map_append, List.mem_append]
      rcases hb with h1 | h2
      · have h := hb1 b h1 k hk; simp only [List.mem_append] at h
        rcases h with (hg | hw) | hn
        · exact Or.inl (Or.inl (Or.inl hg))
        · exact Or.inl (Or.inr (Or.inl hw))
        · exact Or.inr (Or.inl hn)
      · have h := hb2 b h2 k hk; simp only [List.mem_append] at h
        rcases h with (hg | hw) | hn
        · exact Or.inl (Or.inl (Or.inr hg))
        · exact Or.inl (Or.inr (Or.inr hw))
        · exact Or.inr (Or.inr hn)
    · iexists n₁, n₂; isplitr; · ipureintro; exact hinfo
      iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %⟨hn, h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩, #Hconv, Ht⟩
    icases (ih n_t) $$ Ht with ⟨%hbt, Ht'⟩
    isplitr
    · ipureintro; intro b hb k hk
      simp only [BackTree.treeBypasses, List.mem_cons] at hb
      rcases hb with rfl | hb1
      · simp only [preWrapBypassSig, List.mem_map] at hk
        rcases hk with ⟨p, hp, rfl⟩
        have h7p := h7 p
        have h1p := h6 p
        have hpos_new := List.count_pos_iff.mpr hp
        exact List.mem_append_right _ (by
          simp only [hn, BackKeyTree.flatten, List.mem_map]
          exact ⟨p, List.count_pos_iff.mp (by omega), rfl⟩)
      · have h := hbt b hb1 k hk
        simp only [List.mem_append] at h
        simp only [BackTree.guardKeys, BackTree.writtenKeys, hn, BackKeyTree.flatten, List.mem_append]
        rcases h with (hg | hw) | hnt
        · exact Or.inl (Or.inl (Or.inl (Or.inr hg)))
        · exact Or.inl (Or.inr (Or.inr hw))
        · rw [List.mem_map] at hnt; rcases hnt with ⟨p, hp, rfl⟩
          have hpos : 0 < n_ext.flatten.count p + preOldIn.count p := by
            rw [h7 p]; have := List.count_pos_iff.mpr hp; omega
          by_cases hpo : p ∈ preOldIn
          · exact Or.inl (Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨p, hpo, rfl⟩))))
          · have hc0 : preOldIn.count p = 0 := List.count_eq_zero.mpr hpo
            exact Or.inr (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩)
    · iexists n_ext, n_t
      isplitr; · ipureintro; exact ⟨hn, h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩
      isplitl []; · imodintro; iexact Hconv
      · iexact Ht'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_t, %hinfo, #Hconv, Ht⟩
    icases (ih n_t) $$ Ht with ⟨%hbt, Ht'⟩
    isplitr
    · ipureintro; intro b hb k hk
      have ⟨hn, _, _, _, _, _, _, _, _, _, _, _, hle, _⟩ := hinfo
      simp only [BackTree.treeBypasses, List.mem_cons] at hb
      simp only [BackTree.guardKeys, BackTree.writtenKeys, hn, BackKeyTree.flatten, List.mem_append]
      rcases hb with rfl | hb_t
      · simp only [postWrapBypassSig, List.mem_map] at hk
        rcases hk with ⟨q, hq, rfl⟩
        have hq_ao := dag_mem_of_count_le_pos hle hq
        exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (BackTree.allOutKeys_sub_writtenKeys ctx t hq_ao))))))
      · have h := hbt b hb_t k hk
        simp only [List.mem_append] at h
        rcases h with (hg | hw) | hnt
        · exact Or.inl (Or.inl (Or.inl (Or.inl hg)))
        · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hw)))))
        · exact Or.inr hnt
    · iexists n_t
      isplitr; · ipureintro; exact hinfo
      isplitl []; · imodintro; iexact Hconv
      · iexact Ht'
  | scopedPreWrap wrapFn coercions t ih =>
    unfold InterpBackTreeInit
    iintro ⟨%n_ext, %n_t, %preOf, %restoreOf, %⟨hn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, #Hf, #Hb, Ht⟩
    icases (ih n_t) $$ Ht with ⟨%hbt, Ht'⟩
    isplitr
    · ipureintro; intro b hb k hk
      have h := hbt b hb k hk
      simp only [List.mem_append] at h
      simp only [BackTree.guardKeys, BackTree.writtenKeys, hn, BackKeyTree.flatten, List.mem_append]
      rcases h with (hg | hw) | hnt
      · exact Or.inl (Or.inl hg)
      · exact Or.inl (Or.inr hw)
      · by_cases hkc : k ∈ coercions.map Prod.fst
        · obtain ⟨c, hc, hck⟩ := List.mem_map.mp hkc
          have h9c := h9 (c.1, c.2.1)
          have hpos_in : 0 < (coercions.map fun c' => (c'.1, c'.2.1)).count (c.1, c.2.1) :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
          have hc0_out : (coercions.map fun c' => (c'.1, c'.2.2)).count (c.1, c.2.1) = 0 :=
            List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hcp⟩
              have heq := dag_nodup_fst_unique_pair h1 hc' hc (congrArg (fun p : BackSlotKey × SymTy => p.1) hcp)
              exact h2 c hc ((congrArg Prod.snd hcp).symm.trans (congrArg (fun x => x.2.2) heq))
          exact Or.inr (List.mem_map.mpr ⟨(c.1, c.2.1), List.count_pos_iff.mp (by omega), hck⟩)
        · rw [List.mem_map] at hnt; rcases hnt with ⟨p, hp, rfl⟩
          have hpos := List.count_pos_iff.mpr hp
          have hcnt := h9 p
          have hc0 : (coercions.map fun c => (c.1, c.2.2)).count p = 0 :=
            List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hcp⟩
              exact hkc (List.mem_map.mpr ⟨c, hc, congrArg Prod.fst hcp⟩)
          exact Or.inr (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩)
    · iexists n_ext, n_t, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨hn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iexact Ht'
  | bypass fn sig internalKeys =>
    unfold InterpBackTreeInit
    iintro %hp
    isplitr
    · ipureintro; intro b hb; cases hb
    · ipureintro; exact hp

/-- Explicit-wire-key backward-closure specification (`isDirect`, `firedSet`, `guardKeys`,
    `cancelKeys`, `writtenKeys`, `wireIn`, `wireOut`, `bypassReqs`, `ownedBypasses`,
    `guardInKeys`, `postOldOutPairs`, `depSum`), indexed by `m : SlotValMap ctx` and backed by
    a live `BackTreeRun` state (supporting both fresh initial trees and partially-fired `endAbsDag`
    subtrees, plus diamond DAGs). -/
noncomputable def InterpAbsBackSpec (isDirect : Bool)
    (firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey)
    (wireIn wireOut : List (BackSlotKey × SymTy))
    (bypassReqs ownedBypasses : List BypassSig)
    (guardInKeys : List BackSlotKey := [])
    (postOldOutPairs : List (BackSlotKey × SymTy) := [])
    (depSum : BackDepSummary := {})
    (wireGroups : List (List (BackSlotKey × SymTy)) := [])
    (rawOwnedBypasses : List BypassSig := [])
    (reservedBypasses : List BypassSig := [])
    (m : SlotValMap ctx) (A : RegionAbs) (fs : List AbsEntryFrac)
    (back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) : IProp GF :=
  iprop(∃ (t : BackTree ctx GF) (need unemOut : BackKeyTree) (done : Bool)
      (cancel extIn : List (BackSlotKey × SymTy)),
    ⌜t.fn = back ∧ t.firedSet = firedSet ∧
      (∀ k ∈ t.guardKeys, (m k).isSome = true ∨ k ∈ guardKeys) ∧
      cancel.map Prod.fst = cancelKeys ∧
      (∀ k ∈ t.writtenKeys, k ∈ writtenKeys) ∧
      (∀ b ∈ t.bypassReqs, b.DoneAt m ∨ b ∈ bypassReqs) ∧
      (∀ b ∈ ownedBypasses, b ∈ t.ownedBypasses) ∧
      (∀ b ∈ rawOwnedBypasses, b ∈ t.rawOwnedBypasses) ∧
      (∀ b ∈ reservedBypasses,
        b ∈ t.treeBypasses ∧ (∀ k ∈ b.doneKeys, k ∈ guardKeys) ∧
        (∃ p ∈ b.idleInKeys, p.1 ∈ guardKeys ++ cancelKeys)) ∧
      (∀ ℓ ∈ t.usedLoans,
        (∃ p ∈ need.flatten, p.1 = .loan ℓ) ∨ (.loan ℓ) ∈ writtenKeys ∨ (m (.loan ℓ)).isSome = true) ∧
      A.entries.length = fs.length ∧
      removeSlotKeys? cancel need.flatten = some extIn ∧
      (∀ q, extIn.count q = (absInKeys A ++ wireIn).count q) ∧
      BackTreePlan t cancel need unemOut ∧
      (∀ k ∈ cancel.map Prod.fst, t.KeyNonInterf k) ∧
      (cancel.map Prod.fst).Nodup ∧
      (∀ p ∈ cancel, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ q, cancel.count q + (absOutKeys A ++ wireOut).count q = unemOut.flatten.count q) ∧
      (unemOut.flatten.map Prod.fst).Nodup ∧
      (∀ p ∈ t.allOutKeys, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ q ∈ unemOut.flatten, q.1 ∉ t.internalKeys) ∧
      (∀ b ∈ t.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst,
        (m k).isSome = true ∨
          k ∈ guardKeys ++ writtenKeys ++ cancelKeys ++ (absInKeys A ++ wireIn).map Prod.fst) ∧
      (∀ k ∈ t.guardInKeys, (m k).isSome = true ∨ k ∈ guardInKeys) ∧
      (∀ p ∈ t.postOldOutPairs, p ∈ postOldOutPairs) ∧
      (∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A ++ wireOut) →
        depSum.allows blocked readyOut → BackTreeUnblockedOut t cancel need unemOut blocked readyOut) ∧
      (∀ k ∈ t.zeroFiredLeafInKeys,
        (m k = none ∧ k ∈ t.internalKeys ∧ k ∈ guardKeys) ∨
          k ∈ cancelKeys ++ (absInKeys A ++ wireIn).map Prod.fst) ∧
      t.Partitionable m (absInKeys A ++ wireIn) wireGroups⌝ ∗
    (if isDirect then InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs else iprop(emp)) ∗
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ∗
    (t.allPost -∗
      (if isDirect then iprop(emp) else InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs)))

/-- Mode-indexed backward-closure specification. -/
noncomputable def InterpAbsBackWith (isDirect : Bool)
    (firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey)
    (wireIn wireOut : List (BackSlotKey × SymTy))
    (bypassReqs ownedBypasses : List BypassSig)
    (guardInKeys : List BackSlotKey := [])
    (postOldOutPairs : List (BackSlotKey × SymTy) := [])
    (depSum : BackDepSummary := {})
    (wireGroups : List (List (BackSlotKey × SymTy)) := [])
    (rawOwnedBypasses : List BypassSig := [])
    (reservedBypasses : List BypassSig := [])
    (m : SlotValMap ctx) (A : RegionAbs) (fs : List AbsEntryFrac)
    (back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) : IProp GF :=
  InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
    guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back

/-- Existentially packaged `InterpAbsBack` (hiding wire/tree metadata for single-abs statements). -/
noncomputable def InterpAbsBack
    (m : SlotValMap ctx) (A : RegionAbs) (fs : List AbsEntryFrac)
    (back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) : IProp GF :=
  iprop(∃ (isDirect : Bool) (firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey)
      (wireIn wireOut : List (BackSlotKey × SymTy))
      (bypassReqs ownedBypasses : List BypassSig)
      (guardInKeys : List BackSlotKey) (postOldOutPairs : List (BackSlotKey × SymTy))
      (depSum : BackDepSummary) (wireGroups : List (List (BackSlotKey × SymTy)))
      (rawOwnedBypasses reservedBypasses : List BypassSig),
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back)

private theorem absInKeys_bag_iff (m : SlotValMap ctx) (A : RegionAbs) :
    InterpAbsInEntries env ctx bridge L γt slotRes m A.entries ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes (absInKeys A) m :=
  InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m A.entries

private theorem absOutKeys_bag_iff (m : SlotValMap ctx) (A : RegionAbs) (fs : List AbsEntryFrac)
    (hlen : A.entries.length = fs.length) :
    InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m A.entries fs ⊣⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes (absOutKeys A) m :=
  InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m A.entries fs hlen

/-- Lift an initial `InterpBackTreeInit t need` together with `SlotMapDisjoint m t.guardKeys`
    into `InterpAbsBackSpec`. -/
theorem InterpAbsBackSpec.of_init {isDirect : Bool}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (t : BackTree ctx GF) (need : BackKeyTree)
    (cancel extIn : List (BackSlotKey × SymTy))
    (wireIn wireOut : List (BackSlotKey × SymTy))
    (depSum : BackDepSummary)
    (wireGroups : List (List (BackSlotKey × SymTy)) := [])
    (hguard : SlotMapDisjoint m t.guardKeys)
    (hlen : A.entries.length = fs.length)
    (hrm : removeSlotKeys? cancel need.flatten = some extIn)
    (hext_cnt : ∀ q, extIn.count q = (absInKeys A ++ wireIn).count q)
    (hplan : BackTreePlan t cancel need t.allOutKeyTree)
    (hni : ∀ k ∈ cancel.map Prod.fst, t.KeyNonInterf k)
    (hnd : (cancel.map Prod.fst).Nodup)
    (hco : ∀ p ∈ cancel, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q)
    (hcnt : ∀ q, cancel.count q + (absOutKeys A ++ wireOut).count q = t.allOutKeys.count q)
    (hnd_out : (t.allOutKeys.map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ t.allOutKeys, q.1 ∉ t.internalKeys)
    (hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A ++ wireOut) →
      depSum.allows blocked readyOut → BackTreeUnblockedOut t cancel need t.allOutKeyTree blocked readyOut)
    (hpart : t.Partitionable m (absInKeys A ++ wireIn) wireGroups)
    (hzero_lf : ∀ k ∈ t.zeroFiredLeafInKeys,
      (k ∈ t.internalKeys ∧ k ∈ t.guardKeys) ∨ k ∈ need.flatten.map Prod.fst) :
    (if isDirect then InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs else iprop(emp)) -∗
    InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need -∗
    (t.allPost -∗
      (if isDirect then iprop(emp) else InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs)) -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect t.firedSet t.guardKeys (cancel.map Prod.fst) t.writtenKeys
      wireIn wireOut t.bypassReqs t.ownedBypasses t.guardInKeys t.postOldOutPairs depSum wireGroups
      t.rawOwnedBypasses [] m A fs t.fn := by
  iintro Hent Hinit Hpost
  icases (InterpBackTreeInit_usedLoans_subset_need_or_written env ctx bridge MSpecs γt t need) $$ Hinit with
    ⟨%hused, Hinit1⟩
  icases (InterpBackTreeInit_treeBypasses_inKeys env ctx bridge L γt slotRes MSpecs t need) $$ Hinit1 with
    ⟨%hraw, Hinit2⟩
  ihave Hrun := InterpBackTreeInit_to_run env ctx bridge L γt slotRes MSpecs t need m hguard $$ Hinit2
  have hneed_cov : ∀ k ∈ need.flatten.map Prod.fst,
      k ∈ cancel.map Prod.fst ++ (absInKeys A ++ wireIn).map Prod.fst := fun k hk => by
    rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
    have hrm_cnt := removeSlotKeys?_count hrm p
    have hpos : 0 < extIn.count p + cancel.count p := by
      have := List.count_pos_iff.mpr hp; omega
    by_cases hpc : 0 < cancel.count p
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.count_pos_iff.mp hpc, rfl⟩)
    · have hpe : p ∈ extIn := List.count_pos_iff.mp (by omega)
      have hpa : p ∈ absInKeys A ++ wireIn :=
        List.count_pos_iff.mp (by rw [← hext_cnt p]; exact List.count_pos_iff.mpr hpe)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hpa, rfl⟩)
  unfold InterpAbsBackSpec
  iexists t, need, t.allOutKeyTree, false, cancel, extIn
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, (fun k hk => Or.inr hk), rfl, (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => h),
      (fun _ h => h), (fun _ h => by cases h),
      (fun ℓ hℓ => match hused ℓ hℓ with | Or.inl h => Or.inl h | Or.inr h => Or.inr (Or.inl h)),
      hlen, hrm, hext_cnt, hplan, hni, hnd, hco,
      (fun q => by simpa only [BackTree.allOutKeyTree_flatten] using hcnt q),
      (by simpa only [BackTree.allOutKeyTree_flatten] using hnd_out),
      (fun p hp q hq heq => dag_nodup_fst_unique_pair hnd_out hp hq heq),
      (fun q hq => hout_ni q (by simpa only [BackTree.allOutKeyTree_flatten] using hq)),
      (fun b hb k hk => Or.inr ?_),
      (fun _ h => Or.inr h), (fun _ h => h), hdep,
      (fun k hk => ?_), hpart⟩
    · have h := hraw b hb k hk
      simp only [List.mem_append] at h
      rcases h with (hg | hw) | hn
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))
      · rcases List.mem_append.mp (hneed_cov k hn) with hc | ha
        · exact List.mem_append_left _ (List.mem_append_right _ hc)
        · exact List.mem_append_right _ ha
    · rcases hzero_lf k hk with ⟨hi, hg⟩ | hn
      · exact Or.inl ⟨hguard k hg, hi, hg⟩
      · exact Or.inr (hneed_cov k hn)
  iframe Hent Hrun Hpost

private theorem InterpAbsBackSpec_clear_rawOwned {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups [] reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨h1, h2, h3, h4, h5, h6, h7, _, hrest⟩, Hent, Hrun, Hpost⟩
  iexists t, need, unemOut, done, cancel, extIn
  isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, (fun _ h => by cases h), hrest⟩
  iframe Hent Hrun Hpost

theorem InterpAbsBackSpec.of_direct {firedSet internalKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (absHeld : IProp GF)
    (hfs_or_in : firedSet ≠ [] ∨ absInKeys A ++ wireIn ≠ [])
    (hdisj_m : SlotMapDisjoint m firedSet)
    (hlen : A.entries.length = fs.length)
    (hnd_out : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedSet)
    (hpure : ∀ m, SlotMapDisjoint m firedSet → ¬ SlotMapHasKeys m (absInKeys A ++ wireIn) →
      PureRelayEq (back m) m)
    (hidem : ∀ m, SlotMapAllFired m firedSet → PureRelayEq (back m) m)
    (hint_nil : internalKeys = [] := by rfl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_leaf : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in firedSet ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst) ∧
        SlotMapHasKeys m_in (absInKeys A ++ wireIn)⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes m_in A.entries -∗
      WireInRes env ctx bridge L γt slotRes wireIn m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (back m_in) Ψ_leaf -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        iprop(⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
          SlotMapDisjoint m_out F⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs ∗
        WireOutRes env ctx bridge L γt slotRes wireOut m_out ∗
        Ψ_leaf m_out)) -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      true firedSet firedSet [] (internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst)
      wireIn wireOut [] [] [] []
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]) [] [] m A fs back := by
  iintro Hentries Hheld Hwand
  let u : BackLeaf ctx GF :=
    { fn := back, firedSet := firedSet, internalKeys := internalKeys
      inKeys := absInKeys A ++ wireIn, outKeys := absOutKeys A ++ wireOut
      held := absHeld, post := iprop(emp) }
  have hinit : InterpBackTreeInit env ctx bridge L γt slotRes MSpecs (.leaf u) (.leaf u.inKeys) ⊣⊢
      iprop(absHeld ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u) := by
    unfold InterpBackTreeInit
    exact ⟨by iintro ⟨_, Hh, Hs⟩; iframe Hh Hs,
           by iintro ⟨Hh, Hs⟩; isplitr; · ipureintro; rfl
              iframe Hh Hs⟩
  have hleaf_ent : absHeld ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs (.leaf u) (.leaf u.inKeys) := hinit.2
  ihave Hleaf := hleaf_ent $$ [Hheld Hwand]
  · isplitl [Hheld]; · iexact Hheld
    unfold LeafReadySpec
    isplitr; · ipureintro; exact ⟨hpure, hidem⟩
    iintro %m_in %TermPost' %F %Ψ_leaf %hc Hh Hpool Hin Hwp
    icases (WireSlotBag_append env ctx bridge L γt slotRes (absInKeys A) wireIn m_in).1 $$ Hin with
      ⟨Ha, Hw⟩
    ihave Ha' := (absInKeys_bag_iff env ctx bridge L γt slotRes m_in A).2 $$ Ha
    ihave Hw1 := Hwand $$ %m_in %TermPost' %F %Ψ_leaf [] Hh Hpool Ha' Hw Hwp
    · ipureintro; exact hc
    imod Hw1 with ⟨%m_out, %hmo, Hpool', HoutA, HoutW, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; exact hmo
    isplitl [Hpool']; · iexact Hpool'
    isplitl []; · itrivial
    isplitr [Hψ]
    · iapply (WireSlotBag_append env ctx bridge L γt slotRes (absOutKeys A) wireOut m_out).mpr
      isplitl [HoutA]
      · iapply (absOutKeys_bag_iff env ctx bridge L Γ Γ_symB S γt slotRes m_out A fs hlen).1
        iexact HoutA
      · iexact HoutW
    · iexact Hψ
  have hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A ++ wireOut) →
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)).allows blocked readyOut →
      BackTreeUnblockedOut (.leaf u) [] (.leaf u.inKeys) (BackTree.leaf u).allOutKeyTree blocked readyOut := by
    intro blocked readyOut hr hall
    rcases hall with rfl | hdisj
    · exact .mono_ready hr .empty_blocked
    · cases readyOut with
      | nil => exact .nil
      | cons q₀ qs =>
        refine .mono_ready hr (BackTreeUnblockedOut.leaf fun p hp hn => ?_)
        exact (hdisj q₀ (.head _)).2 p hp (by
          simp only [BackDepSummary.forLeaf, List.mem_flatMap, List.mem_map]
          exact ⟨p, hn, q₀, hr q₀ (.head _), rfl⟩)
  have h_of := InterpAbsBackSpec.of_init env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (isDirect := true) (.leaf u) (.leaf u.inKeys) [] u.inKeys wireIn wireOut
    (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
    hdisj_m hlen
    rfl (fun _ => rfl) (.leaf u _ _) (fun _ h => by cases h) .nil (fun _ h => by cases h)
    (fun q => by simp [BackTree.allOutKeys, u]) hnd_out hout_ni hdep
    (BackTree.Partitionable.of_cleanSingle m (.leaf u) (absInKeys A ++ wireIn)
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
      ⟨hint_nil, hout_fired, fun hf => hfs_or_in.elim (absurd hf) id⟩
      (by by_cases hlen1 : (absInKeys A ++ wireIn).length ≤ 1
          · exact Or.inl hlen1
          · exact Or.inr ⟨absInKeys A ++ wireIn, ite_eq_right (fun h => False.elim (hlen1 h)) ▸ .head _, fun _ h => h⟩))
    (fun k hk => by
      dsimp only [BackTree.zeroFiredLeafInKeys, u] at hk
      split at hk
      · exact Or.inr hk
      · cases hk)
  dsimp only [BackTree.firedSet, BackTree.guardKeys, BackTree.writtenKeys, BackLeaf.writtenKeys,
    BackTree.bypassReqs, BackTree.ownedBypasses, BackTree.guardInKeys, BackTree.postOldOutPairs,
    BackTree.fn, u] at h_of
  simp only [List.map_nil, List.append_assoc] at h_of ⊢
  ihave Hspec := h_of $$ [Hentries] [Hleaf] []
  · simp only [↓reduceIte]; iexact Hentries
  · iexact Hleaf
  · iintro _; simp only [↓reduceIte]; itrivial
  iapply (InterpAbsBackSpec_clear_rawOwned env ctx bridge L Γ Γ_symB S γt slotRes MSpecs)
  iexact Hspec

theorem InterpAbsBackSpec.of_deferred {firedSet internalKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (absHeld : IProp GF)
    (hfs_or_in : firedSet ≠ [] ∨ absInKeys A ++ wireIn ≠ [])
    (hdisj_m : SlotMapDisjoint m firedSet)
    (hlen : A.entries.length = fs.length)
    (hnd_out : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedSet)
    (hpure : ∀ m, SlotMapDisjoint m firedSet → ¬ SlotMapHasKeys m (absInKeys A ++ wireIn) →
      PureRelayEq (back m) m)
    (hidem : ∀ m, SlotMapAllFired m firedSet → PureRelayEq (back m) m)
    (hint_nil : internalKeys = [] := by rfl) :
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_leaf : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in firedSet ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst) ∧
        SlotMapHasKeys m_in (absInKeys A ++ wireIn)⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes m_in A.entries -∗
      WireInRes env ctx bridge L γt slotRes wireIn m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (back m_in) Ψ_leaf -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        iprop(⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
          SlotMapDisjoint m_out F⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs ∗
        WireOutRes env ctx bridge L γt slotRes wireOut m_out ∗
        Ψ_leaf m_out)) -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      false firedSet firedSet [] (internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst)
      wireIn wireOut [] [] [] []
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]) [] [] m A fs back := by
  iintro Hheld Hwand
  let u : BackLeaf ctx GF :=
    { fn := back, firedSet := firedSet, internalKeys := internalKeys
      inKeys := absInKeys A ++ wireIn, outKeys := absOutKeys A ++ wireOut
      held := absHeld, post := InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs }
  have hinit : InterpBackTreeInit env ctx bridge L γt slotRes MSpecs (.leaf u) (.leaf u.inKeys) ⊣⊢
      iprop(absHeld ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u) := by
    unfold InterpBackTreeInit
    exact ⟨by iintro ⟨_, Hh, Hs⟩; iframe Hh Hs,
           by iintro ⟨Hh, Hs⟩; isplitr; · ipureintro; rfl
              iframe Hh Hs⟩
  have hleaf_ent : absHeld ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs (.leaf u) (.leaf u.inKeys) := hinit.2
  ihave Hleaf := hleaf_ent $$ [Hheld Hwand]
  · isplitl [Hheld]; · iexact Hheld
    unfold LeafReadySpec
    isplitr; · ipureintro; exact ⟨hpure, hidem⟩
    iintro %m_in %TermPost' %F %Ψ_leaf %hc Hh Hpool Hin Hwp
    icases (WireSlotBag_append env ctx bridge L γt slotRes (absInKeys A) wireIn m_in).1 $$ Hin with
      ⟨Ha, Hw⟩
    ihave Ha' := (absInKeys_bag_iff env ctx bridge L γt slotRes m_in A).2 $$ Ha
    ihave Hw1 := Hwand $$ %m_in %TermPost' %F %Ψ_leaf [] Hh Hpool Ha' Hw Hwp
    · ipureintro; exact hc
    imod Hw1 with ⟨%m_out, %hmo, Hpool', Hent, HoutA, HoutW, Hψ⟩
    imodintro; iexists m_out
    isplitr; · ipureintro; exact hmo
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hent]; · iexact Hent
    isplitr [Hψ]
    · iapply (WireSlotBag_append env ctx bridge L γt slotRes (absOutKeys A) wireOut m_out).mpr
      isplitl [HoutA]
      · iapply (absOutKeys_bag_iff env ctx bridge L Γ Γ_symB S γt slotRes m_out A fs hlen).1
        iexact HoutA
      · iexact HoutW
    · iexact Hψ
  have hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A ++ wireOut) →
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)).allows blocked readyOut →
      BackTreeUnblockedOut (.leaf u) [] (.leaf u.inKeys) (BackTree.leaf u).allOutKeyTree blocked readyOut := by
    intro blocked readyOut hr hall
    rcases hall with rfl | hdisj
    · exact .mono_ready hr .empty_blocked
    · cases readyOut with
      | nil => exact .nil
      | cons q₀ qs =>
        refine .mono_ready hr (BackTreeUnblockedOut.leaf fun p hp hn => ?_)
        exact (hdisj q₀ (.head _)).2 p hp (by
          simp only [BackDepSummary.forLeaf, List.mem_flatMap, List.mem_map]
          exact ⟨p, hn, q₀, hr q₀ (.head _), rfl⟩)
  have h_of := InterpAbsBackSpec.of_init env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (isDirect := false) (.leaf u) (.leaf u.inKeys) [] u.inKeys wireIn wireOut
    (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
    hdisj_m hlen
    rfl (fun _ => rfl) (.leaf u _ _) (fun _ h => by cases h) .nil (fun _ h => by cases h)
    (fun q => by simp [BackTree.allOutKeys, u]) hnd_out hout_ni hdep
    (BackTree.Partitionable.of_cleanSingle m (.leaf u) (absInKeys A ++ wireIn)
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn])
      ⟨hint_nil, hout_fired, fun hf => hfs_or_in.elim (absurd hf) id⟩
      (by by_cases hlen1 : (absInKeys A ++ wireIn).length ≤ 1
          · exact Or.inl hlen1
          · exact Or.inr ⟨absInKeys A ++ wireIn, ite_eq_right (fun h => False.elim (hlen1 h)) ▸ .head _, fun _ h => h⟩))
    (fun k hk => by
      dsimp only [BackTree.zeroFiredLeafInKeys, u] at hk
      split at hk
      · exact Or.inr hk
      · cases hk)
  dsimp only [BackTree.firedSet, BackTree.guardKeys, BackTree.writtenKeys, BackLeaf.writtenKeys,
    BackTree.bypassReqs, BackTree.ownedBypasses, BackTree.guardInKeys, BackTree.postOldOutPairs,
    BackTree.fn, u] at h_of
  simp only [List.map_nil, List.append_assoc] at h_of ⊢
  ihave Hspec := h_of $$ [] [Hleaf] []
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  · iexact Hleaf
  · iintro H; simp only [BackTree.allPost, Bool.false_eq_true, ↓reduceIte]; iexact H
  iapply (InterpAbsBackSpec_clear_rawOwned env ctx bridge L Γ Γ_symB S γt slotRes MSpecs)
  iexact Hspec

theorem InterpAbsBack.of_direct {firedSet internalKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (absHeld : IProp GF)
    (hfs_or_in : firedSet ≠ [] ∨ absInKeys A ++ wireIn ≠ [])
    (hdisj_m : SlotMapDisjoint m firedSet)
    (hlen : A.entries.length = fs.length)
    (hnd_out : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedSet)
    (hpure : ∀ m, SlotMapDisjoint m firedSet → ¬ SlotMapHasKeys m (absInKeys A ++ wireIn) →
      PureRelayEq (back m) m)
    (hidem : ∀ m, SlotMapAllFired m firedSet → PureRelayEq (back m) m)
    (hint_nil : internalKeys = [] := by rfl) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_leaf : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in firedSet ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst) ∧
        SlotMapHasKeys m_in (absInKeys A ++ wireIn)⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes m_in A.entries -∗
      WireInRes env ctx bridge L γt slotRes wireIn m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (back m_in) Ψ_leaf -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        iprop(⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
          SlotMapDisjoint m_out F⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs ∗
        WireOutRes env ctx bridge L γt slotRes wireOut m_out ∗
        Ψ_leaf m_out)) -∗
    InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs back := by
  iintro He Hh Hw
  unfold InterpAbsBack
  iexists true, firedSet, firedSet, [],
    (internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst), wireIn, wireOut, [], [],
    [], [], (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)),
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]), [], []
  iapply (InterpAbsBackSpec.of_direct env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    absHeld hfs_or_in hdisj_m hlen hnd_out hout_ni hout_fired hpure hidem hint_nil) $$ He Hh Hw

theorem InterpAbsBack.of_deferred {firedSet internalKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (absHeld : IProp GF)
    (hfs_or_in : firedSet ≠ [] ∨ absInKeys A ++ wireIn ≠ [])
    (hdisj_m : SlotMapDisjoint m firedSet)
    (hlen : A.entries.length = fs.length)
    (hnd_out : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup)
    (hout_ni : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ internalKeys)
    (hout_fired : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∈ firedSet)
    (hpure : ∀ m, SlotMapDisjoint m firedSet → ¬ SlotMapHasKeys m (absInKeys A ++ wireIn) →
      PureRelayEq (back m) m)
    (hidem : ∀ m, SlotMapAllFired m firedSet → PureRelayEq (back m) m)
    (hint_nil : internalKeys = [] := by rfl) :
    absHeld -∗
    (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF) (F : List BackSlotKey)
        (Ψ_leaf : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in firedSet ∧ SlotMapDisjoint m_in F ∧
        (∀ k ∈ F, k ∉ internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst) ∧
        SlotMapHasKeys m_in (absInKeys A ++ wireIn)⌝ -∗
      absHeld -∗
      NaPool γt (↑unsyncN) -∗
      InterpAbsInEntries env ctx bridge L γt slotRes m_in A.entries -∗
      WireInRes env ctx bridge L γt slotRes wireIn m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (back m_in) Ψ_leaf -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        iprop(⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
          SlotMapDisjoint m_out F⌝ ∗
        NaPool γt (↑unsyncN) ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ∗
        InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs ∗
        WireOutRes env ctx bridge L γt slotRes wireOut m_out ∗
        Ψ_leaf m_out)) -∗
    InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs back := by
  iintro Hh Hw
  unfold InterpAbsBack
  iexists false, firedSet, firedSet, [],
    (internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst), wireIn, wireOut, [], [],
    [], [], (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut)),
    (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]), [], []
  iapply (InterpAbsBackSpec.of_deferred env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    absHeld hfs_or_in hdisj_m hlen hnd_out hout_ni hout_fired hpure hidem hint_nil) $$ Hh Hw

/-- Pure-identity backward closure (`fun m => pure m`) for abstractions with no backward input
    or output wire keys (`absInKeys A = []`, `absOutKeys A = []`), backed by an unconditional
    no-op `.bypass` node (`t.leaves = []`). -/
theorem InterpAbsBackSpec.of_pure_id
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (hIn : absInKeys A = []) (hOut : absOutKeys A = []) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      true [] [] [] [] [] [] [] [] [] [] {} [] [] [] m A fs (fun m => pure m) := by
  let b0 : BypassSig := { firedKeys := [], overOldPairs := [], idleInKeys := [] }
  let t : BackTree ctx GF := .bypass (fun m => pure m) b0 []
  iintro Hent
  ihave %hlen := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt A.entries fs $$ Hent
  unfold InterpAbsBackSpec
  iexists t, (.leaf []), (.leaf []), false, [], []
  isplitr
  · ipureintro
    refine ⟨rfl, rfl, (fun _ h => by cases h), rfl, (fun _ h => by cases h),
      (fun b hb => by simp only [t, BackTree.bypassReqs, List.mem_singleton] at hb; subst hb; exact Or.inl (BypassSig.doneAt_of_empty rfl rfl)),
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), hlen, rfl,
      (fun q => by simp [hIn]), .bypass _ _ _ _ _,
      (fun _ h => by cases h), .nil, (fun _ h => by cases h),
      (fun q => by simp [hOut, BackKeyTree.flatten]), .nil, (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h),
      (fun blocked readyOut hr _ => by
        cases readyOut with
        | nil => exact .nil
        | cons q _ => have hq := hr q (.head _); simp [hOut] at hq),
      (fun _ h => by cases h),
      BackTree.Partitionable.of_cleanSingle m t (absInKeys A ++ []) [] rfl
        (Or.inl (by simp [hIn]))⟩
  isplitl [Hent]; · simp only [↓reduceIte]; iexact Hent
  isplitl []
  · unfold BackTreeRun; ipureintro; exact ⟨rfl, rfl, (fun _ _ => rfl), (fun _ _ => rfl)⟩
  · iintro _; simp only [↓reduceIte]; itrivial

/-- Existentially packaged `InterpAbsBack` for pure-identity backward closures. -/
theorem InterpAbsBack.of_pure_id
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    (hIn : absInKeys A = []) (hOut : absOutKeys A = []) :
    InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
    InterpAbsBack env ctx bridge L Γ Γ_symB S γt slotRes MSpecs m A fs (fun m => pure m) := by
  iintro Hent
  unfold InterpAbsBack
  iexists true, [], [], [], [], [], [], [], [], [], [], {}, [], [], []
  iapply (InterpAbsBackSpec.of_pure_id env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hIn hOut)
  iexact Hent

/-- Advance `InterpAbsBackSpec` along `SlotMapExtends m₁ m₂` whenever `m₂` preserves `none`
    on unfired `guardKeys`. -/
theorem InterpAbsBackSpec_extends {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m₁ m₂ : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hext : SlotMapExtends m₁ m₂)
    (hnone : ∀ k ∈ guardKeys, m₁ k = none → m₂ k = none) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m₁ A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m₂ A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩
  have hsame : ∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk => by
    rcases hgk k hk with hs | hg
    · simp [hs, hext.isSome hs]
    · cases hm1 : m₁ k with
      | none => simp [hnone k hg hm1]
      | some v => simp [hext k v hm1]
  iexists t, need, unemOut, done, cancel, extIn
  isplitr
  · ipureintro
    refine ⟨hfn, hfs, (fun k hk => ?_), hck, htw,
      (fun b hb => (hbr b hb).elim (fun hd => Or.inl (BypassSig.doneAt_of_extendsOn hext.to_on hd)) Or.inr),
      hob, hrob, hresv, (fun ℓ hℓ => ?_),
      hlen, hrm, hext_cnt, hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni,
      (fun b hb k hk => (hraw b hb k hk).imp (hext.isSome ·) id),
      (fun k hk => (hgin k hk).imp (hext.isSome ·) id), hpop, hdep,
      (fun k hk => (hzero_lf k hk).imp (fun ⟨hm1, hi, hg⟩ => ⟨hnone k hg hm1, hi, hg⟩) id),
      hpart.extends hext⟩
    · exact (hgk k hk).imp (hext.isSome ·) id
    · rcases hused ℓ hℓ with hn | hw | hm
      · exact Or.inl hn
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (hext.isSome hm))
  isplitl [Hent]; · iexact Hent
  isplitl [Hrun]
  · iapply (BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t hext hsame need unemOut done)
    iexact Hrun
  · iexact Hpost

/-- Relax `wireGroups` inside `InterpAbsBackSpec` via `BackTree.Partitionable.mono_wireGroups`. -/
theorem InterpAbsBackSpec_mono_wireGroups {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hsub : ∀ g ∈ wg₁, g.length ≤ 1 ∨ ∃ g' ∈ wg₂, ∀ q ∈ g, q ∈ g') :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wg₁ rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wg₂ rawOwnedBypasses reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩
  iexists t, need, unemOut, done, cancel, extIn
  isplitr
  · ipureintro
    exact ⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart.mono_wireGroups hsub⟩
  iframe Hent Hrun Hpost

/-- Extract `BypassReady m b` for all declared `ownedBypasses` of `InterpAbsBackSpec`. -/
theorem InterpAbsBackSpec_ownedBypasses_ready {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      ⌜∀ b ∈ ownedBypasses, BypassReady m b⌝ ∗
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn, %hp, Hent, Hrun, Hpost⟩
  icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t m need unemOut done) $$ Hrun with
    ⟨%hready, Hrun'⟩
  have ⟨_, _, _, _, _, _, hob, _⟩ := hp
  isplitr
  · ipureintro; exact fun b hb => hready b (hob b hb)
  · iexists t, need, unemOut, done, cancel, extIn
    isplitr; · ipureintro; exact hp
    iframe Hent Hrun' Hpost

/-- Extract `BypassReady m b` for all `ownedBypasses ++ reservedBypasses` given
    `SlotMapDisjoint m (guardKeys ++ cancelKeys)`. -/
theorem InterpAbsBackSpec_ownedAndReserved_ready {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hdisj_res : SlotMapDisjoint m (guardKeys ++ cancelKeys)) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      ⌜∀ b ∈ ownedBypasses ++ reservedBypasses, BypassReady m b⌝ ∗
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn, %hp, Hent, Hrun, Hpost⟩
  icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t m need unemOut done) $$ Hrun with
    ⟨%hready, Hrun'⟩
  have ⟨_, _, _, _, _, _, hob, _, hresv, _⟩ := hp
  isplitr
  · ipureintro; intro b hb
    rcases List.mem_append.mp hb with hbo | hbr
    · exact hready b (hob b hbo)
    · obtain ⟨_, hdone, p, hp_in, hp_gk⟩ := hresv b hbr
      exact Or.inr ⟨fun k hk => hdisj_res k (List.mem_append_left _ (hdone k hk)), p, hp_in, hdisj_res p.1 hp_gk⟩
  · iexists t, need, unemOut, done, cancel, extIn
    isplitr; · ipureintro; exact hp
    iframe Hent Hrun' Hpost

/-- Fire `InterpAbsBackSpec` on `m_in` given `SlotMapDisjoint m_in cancelKeys`, frame `F_frame`,
    `∀ b ∈ bypassReqs, BypassReady m_in b`, `NaPool`, `InterpAbsInEntries`, `WireInRes`, and
    `wpWith ... (back m_in) Ψ`. -/
theorem InterpAbsBackSpec_fire {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF) (F_frame : List BackSlotKey)
    (Ψ : SlotValMap ctx → IProp GF)
    (hdisj_c : SlotMapDisjoint m_in cancelKeys)
    (hF_disj : SlotMapDisjoint m_in F_frame)
    (hF_nw : ∀ k ∈ F_frame, k ∉ writtenKeys)
    (hbypass : ∀ b ∈ bypassReqs, BypassReady m_in b) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m_in A fs back -∗
    NaPool γt (↑unsyncN) -∗
    InterpAbsInEntries env ctx bridge L γt slotRes m_in A.entries -∗
    WireInRes env ctx bridge L γt slotRes wireIn m_in -∗
    _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (back m_in) Ψ -∗
    |={⊤}=> ∃ m_out : SlotValMap ctx,
      iprop(⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out firedSet ∧
        SlotMapAllFired m_out cancelKeys ∧ SlotMapDisjoint m_out F_frame ∧
        (∀ b ∈ ownedBypasses ++ reservedBypasses, b.DoneAt m_out) ∧
        (∀ m_ext, SlotMapExtends m_out m_ext →
          (∀ b ∈ bypassReqs, BypassReady m_ext b) →
          PureRelayEq (back m_ext) m_ext)⌝ ∗
      NaPool γt (↑unsyncN) ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ∗
      InterpAbsOutEntries env ctx bridge L Γ Γ_symB S γt slotRes m_out A.entries fs ∗
      WireOutRes env ctx bridge L γt slotRes wireOut m_out ∗
      Ψ m_out) := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨rfl, rfl, _hgk, hck, htw, hbr, hob, _hrob, hresv, _hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, _⟩,
    Hent, Hrun, Hpost⟩
    Hpool Hin Hw Hwp
  have hcancel_disj : SlotMapDisjoint m_in (cancel.map Prod.fst) := by rw [hck]; exact hdisj_c
  have hF_nw_t : ∀ k ∈ F_frame, k ∉ t.writtenKeys := fun k hk hc => hF_nw k hk (htw k hc)
  have hbp_t : ∀ b ∈ t.bypassReqs, BypassReady m_in b := fun b hb =>
    (hbr b hb).elim Or.inl (fun hb' => hbypass b hb')
  ihave Ha := (absInKeys_bag_iff env ctx bridge L γt slotRes m_in A).1 $$ Hin
  ihave Hext0 := (WireSlotBag_append env ctx bridge L γt slotRes (absInKeys A) wireIn m_in).mpr $$ [Ha Hw]
  · iframe Ha Hw
  ihave Hext := (WireSlotBag_of_count_eq env ctx bridge L γt slotRes m_in
    (absInKeys A ++ wireIn) extIn (fun q => (hext_cnt q).symm)).mp $$ Hext0
  ihave Hexec := BackTree_exec_step env ctx bridge L γt slotRes MSpecs t
    m_in need unemOut done extIn cancel cancel [] F_frame [] TermPost' Ψ $$
    [] Hrun Hpool Hext Hwp
  · ipureintro; exact ⟨hF_disj, hF_nw_t,
      SlotMapDisjoint.nil m_in, (fun _ h => by cases h), (fun _ h => by cases h),
      hcancel_disj, hni, hnd, hco, hrm, hplan, (fun _ => by simp), (fun _ h => by cases h), hbp_t⟩
  imod Hexec with ⟨%m_out, ⟨%need', %unemOut', %done', %extNeed', %emitted', %remNeed', %remSelf', %extEdge',
      %⟨hext, hF_out, _, _, _, _, _, hrem_done, _, _, hcnt_step, _, _, _, _, hfin, _⟩,
      Hrun', Hpool', _Hext', Hem'⟩, Hψ⟩
  obtain ⟨hd_true, hrem_nil, hunem_nil⟩ := hfin rfl
  subst hd_true; subst hrem_nil
  icases (BackTreeRun_done_allFired_idem env ctx bridge L γt slotRes MSpecs t m_out need' unemOut') $$ Hrun' with
    ⟨%⟨_, _, hall_done, hov_done, hidem⟩, HallPost⟩
  have hall : SlotMapAllFired m_out t.firedSet := fun k hk =>
    hall_done k (t.firedSet_sub_doneFiredKeys hk)
  have hown_done : ∀ b ∈ ownedBypasses ++ reservedBypasses, b.DoneAt m_out := fun b hb => by
    have hb_tree : b ∈ t.treeBypasses := (List.mem_append.mp hb).elim
      (fun hbo => t.ownedBypasses_sub_treeBypasses (hob b hbo))
      (fun hbrv => (hresv b hbrv).1)
    have hsub := t.treeBypasses_done_sub hb_tree
    exact ⟨fun k hk => hall_done k (hsub.1 k hk), fun p hp => hov_done p (hsub.2 p hp)⟩
  have hcaf : SlotMapAllFired m_out cancelKeys := by
    rw [← hck]; intro k hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    exact hrem_done p hp (by simp)
  have hcnt_em : ∀ q, emitted'.count q = (absOutKeys A ++ wireOut).count q := fun q => by
    have h1 := (hcnt_step q).2
    have h2 := hcnt q
    rw [hunem_nil] at h1
    simp only [List.count_nil, Nat.sub_zero, Nat.add_zero] at h1
    omega
  ihave Hout_all := (WireSlotBag_of_count_eq env ctx bridge L γt slotRes m_out
    emitted' (absOutKeys A ++ wireOut) hcnt_em).mp $$ Hem'
  icases (WireSlotBag_append env ctx bridge L γt slotRes (absOutKeys A) wireOut m_out).mp $$ Hout_all with
    ⟨HoutA, HoutW⟩
  ihave HoutA' := (absOutKeys_bag_iff env ctx bridge L Γ Γ_symB S γt slotRes m_out A fs hlen).mpr $$ HoutA
  imodintro; iexists m_out
  isplitr
  · ipureintro
    refine ⟨hext, hall, hcaf, hF_out, hown_done,
      fun m_ext hx hbp => hidem m_ext hx.to_on fun b hb =>
        (hbr b hb).elim (fun hd => Or.inl (BypassSig.doneAt_of_extendsOn (hext.trans hx).to_on hd))
          (fun hb' => hbp b hb')⟩
  isplitl [Hpool']; · iexact Hpool'
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    ihave Hent' := Hpost $$ HallPost
    iframe Hent' HoutA' HoutW Hψ
  · simp only [↓reduceIte] at *
    ihave _ := Hpost $$ HallPost
    iframe Hent HoutA' HoutW Hψ

/-- Extract `A.entries.length = fs.length` directly from `InterpAbsBackSpec`. -/
theorem InterpAbsBackSpec_entries_len_eq {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      ⌜A.entries.length = fs.length⌝ ∗
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn, %hp, Hent, Hinit, Hpost⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, hlen, _⟩ := hp
  isplitr; · ipureintro; exact hlen
  iexists t, need, unemOut, done, cancel, extIn
  isplitr; · ipureintro; exact hp
  iframe Hent Hinit Hpost

/-- Retarget `(A, fs, wireIn, wireOut)` inside `InterpAbsBackSpec` whenever input/output slot
    multisets are conserved and `InterpAbsEntriesF` transforms into `(A'.entries, fs')`. -/
theorem InterpAbsBackSpec_retarget_inOut {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireIn' wireOut wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hlen' : A'.entries.length = fs'.length)
    (hin_cnt : ∀ q, (absInKeys A' ++ wireIn').count q = (absInKeys A ++ wireIn).count q)
    (hout_cnt : ∀ q, (absOutKeys A' ++ wireOut').count q = (absOutKeys A ++ wireOut).count q)
    (hEnt : InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs') :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn' wireOut' bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A' fs' back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, _hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩
  iexists t, need, unemOut, done, cancel, extIn
  isplitr
  · ipureintro
    refine ⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen', hrm,
      (fun q => (hext_cnt q).trans (hin_cnt q).symm),
      hplan, hni, hnd, hco, (fun q => by have h1 := hcnt q; have h2 := hout_cnt q; omega),
      hnd_unem, hfn_out, hout_ni, (fun b hb k hk => (hraw b hb k hk).imp id fun hm => by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_map] at h2 ⊢; rcases h2 with ⟨p, hp, rfl⟩
          exact Or.inr ⟨p, dag_mem_of_count_le_pos (fun q => by have := hin_cnt q; omega) hp, rfl⟩),
      hgin, hpop, (fun blocked readyOut hr hal =>
        hdep blocked readyOut (fun q hq => dag_mem_of_count_le_pos (fun r => by have := hout_cnt r; omega) (hr q hq)) hal),
      (fun k hk => (hzero_lf k hk).imp id fun hm => by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_map] at h2 ⊢; rcases h2 with ⟨p, hp, rfl⟩
          exact Or.inr ⟨p, dag_mem_of_count_le_pos (fun q => by have := hin_cnt q; omega) hp, rfl⟩),
      hpart.mono_ext (fun q hq => dag_mem_of_count_le_pos (fun r => by have := hin_cnt r; omega) hq)⟩
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl []; · itrivial
    isplitl [Hrun]; · iexact Hrun
    iintro Hp
    iapply hEnt
    iapply Hpost; iexact Hp
  · simp only [↓reduceIte]
    isplitl [Hent]
    · iapply hEnt; iexact Hent
    isplitl [Hrun]; · iexact Hrun
    iexact Hpost

/-- Extract `InterpAbsEntriesF` directly from `isDirect = true` `InterpAbsBackSpec` along with a
    closing wand rebuilding `InterpAbsBackSpec` with updated `(A', fs')` conserving key multisets. -/
theorem InterpAbsBackSpec_extract_direct_entries
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      true firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac) (wireIn' wireOut' : List (BackSlotKey × SymTy)),
        ⌜A'.entries.length = fs'.length ∧
          (∀ q, (absInKeys A' ++ wireIn').count q = (absInKeys A ++ wireIn).count q) ∧
          (∀ q, (absOutKeys A' ++ wireOut').count q = (absOutKeys A ++ wireOut).count q)⌝ -∗
        InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs' -∗
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          true firedSet guardKeys cancelKeys writtenKeys wireIn' wireOut' bypassReqs ownedBypasses
          guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A' fs' back) := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, _hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩
  irevert Hent; simp only [↓reduceIte]; iintro Hent
  isplitl [Hent]; · iexact Hent
  iintro %A' %fs' %wireIn' %wireOut' %⟨hlen', hin_cnt, hout_cnt⟩ Hent'
  iexists t, need, unemOut, done, cancel, extIn
  isplitr
  · ipureintro
    refine ⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen', hrm,
      (fun q => (hext_cnt q).trans (hin_cnt q).symm),
      hplan, hni, hnd, hco, (fun q => by have h1 := hcnt q; have h2 := hout_cnt q; omega),
      hnd_unem, hfn_out, hout_ni, (fun b hb k hk => (hraw b hb k hk).imp id fun hm => by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_map] at h2 ⊢; rcases h2 with ⟨p, hp, rfl⟩
          exact Or.inr ⟨p, dag_mem_of_count_le_pos (fun q => by have := hin_cnt q; omega) hp, rfl⟩),
      hgin, hpop, (fun blocked readyOut hr hal =>
        hdep blocked readyOut (fun q hq => dag_mem_of_count_le_pos (fun r => by have := hout_cnt r; omega) (hr q hq)) hal),
      (fun k hk => (hzero_lf k hk).imp id fun hm => by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_map] at h2 ⊢; rcases h2 with ⟨p, hp, rfl⟩
          exact Or.inr ⟨p, dag_mem_of_count_le_pos (fun q => by have := hin_cnt q; omega) hp, rfl⟩),
      hpart.mono_ext (fun q hq => dag_mem_of_count_le_pos (fun r => by have := hin_cnt r; omega) hq)⟩
  iframe Hent' Hrun Hpost

private theorem perm_count_eq {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Perm ys → ∀ q, xs.count q = ys.count q
  | _, _, .nil, _ => rfl
  | _, _, .cons _ h, q => by simp only [List.count_cons, perm_count_eq h q]
  | _, _, .swap _ _ _, q => by simp only [List.count_cons]; omega
  | _, _, .trans h1 h2, q => (perm_count_eq h1 q).trans (perm_count_eq h2 q)

private theorem absInKeys_perm_of_entries_perm {es₁ es₂ : List AbsProjEntry}
    (hp : es₁.Perm es₂) :
    (es₁.flatMap absInKeysOfEntry).Perm (es₂.flatMap absInKeysOfEntry) := by
  induction hp with
  | nil => exact .nil
  | cons a _ ih => simp only [List.flatMap_cons]; exact List.Perm.append_left _ ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem absOutKeys_perm_of_entries_perm {es₁ es₂ : List AbsProjEntry}
    (hp : es₁.Perm es₂) :
    (es₁.flatMap absOutKeysOfEntry).Perm (es₂.flatMap absOutKeysOfEntry) := by
  induction hp with
  | nil => exact .nil
  | cons a _ ih => simp only [List.flatMap_cons]; exact List.Perm.append_left _ ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Synchronized permutation on `(A.entries, fs)`. -/
theorem InterpAbsBackSpec_entries_perm {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hzip : (A.entries.zip fs).Perm (A'.entries.zip fs'))
    (hlen' : A'.entries.length = fs'.length)
    (hperm_es : A.entries.Perm A'.entries) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A' fs' back := by
  have hin : ∀ q, (absInKeys A' ++ wireIn).count q = (absInKeys A ++ wireIn).count q := fun q => by
    simp only [List.count_append]
    have hp := perm_count_eq (absInKeys_perm_of_entries_perm hperm_es) q
    change (absInKeys A).count q = (absInKeys A').count q at hp
    omega
  have hout : ∀ q, (absOutKeys A' ++ wireOut).count q = (absOutKeys A ++ wireOut).count q := fun q => by
    simp only [List.count_append]
    have hp := perm_count_eq (absOutKeys_perm_of_entries_perm hperm_es) q
    change (absOutKeys A).count q = (absOutKeys A').count q at hp
    omega
  refine InterpAbsBackSpec_retarget_inOut env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    hlen' hin hout ?_
  unfold InterpAbsEntriesF
  iintro ⟨_, Hlist⟩
  isplitr; · ipureintro; exact hlen'
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hzip).1
  iexact Hlist

/-- Move a released mutable-loan entry `.loanMut ℓ τ` from `A.entries` into `wireIn`
    (`endMutLoanAbs`). -/
theorem InterpAbsBackSpec_move_inKey_to_wireIn {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {pre suf : List AbsProjEntry} {ℓ : LLBC.Loan} {τ : SymTy}
    {fs f_pre f_suf : List AbsEntryFrac} {f : AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hes : A.entries = pre ++ [.loanMut ℓ τ] ++ suf)
    (hfs : fs = f_pre ++ [f] ++ f_suf)
    (hl1 : pre.length = f_pre.length) (hl2 : suf.length = f_suf.length) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys ((.loan ℓ, τ) :: wireIn) wireOut
        bypassReqs ownedBypasses guardInKeys postOldOutPairs depSum wireGroups
        rawOwnedBypasses reservedBypasses m { A with entries := pre ++ suf } (f_pre ++ f_suf) back := by
  have hlen' : ({ A with entries := pre ++ suf }.entries).length = (f_pre ++ f_suf).length := by
    simp [hl1, hl2]
  have hin : ∀ q,
      (absInKeys { A with entries := pre ++ suf } ++ ((.loan ℓ, τ) :: wireIn)).count q =
      (absInKeys A ++ wireIn).count q := fun q => by
    simp only [absInKeys, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, absInKeysOfEntry, List.count_append, List.count_cons, List.count_nil]
    omega
  have hout : ∀ q,
      (absOutKeys { A with entries := pre ++ suf } ++ wireOut).count q =
      (absOutKeys A ++ wireOut).count q := fun q => by
    simp only [absOutKeys, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, absOutKeysOfEntry, List.count_append]
  refine InterpAbsBackSpec_retarget_inOut env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    hlen' hin hout ?_
  rw [hes, hfs]
  refine (InterpAbsEntriesF_extract_mid env L Γ Γ_symB S γt pre (.loanMut ℓ τ) suf
    f_pre f f_suf hl1).1.trans ?_
  iintro ⟨_, Hrest⟩; iexact Hrest

theorem InterpAbsBackSpec_parents_irrel
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A B : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (he : B.entries = A.entries) :
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back =
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m B fs back := by
  unfold InterpAbsBackSpec absInKeys absOutKeys
  rw [he]

private theorem removeSlotKey?_mem_of_not_mem_dag {p r : BackSlotKey × SymTy} :
    ∀ {xs mid : List (BackSlotKey × SymTy)},
      removeSlotKey? r xs = some mid → p ∈ xs → p ≠ r → p ∈ mid
  | [], _, h, _, _ => by simp [removeSlotKey?] at h
  | z :: zs, mid, h, hp, hne => by
    simp only [removeSlotKey?] at h
    split at h
    · rename_i heq; cases h; simp only [beq_iff_eq] at heq; subst heq
      rcases List.mem_cons.mp hp with rfl | hzs
      · exact absurd rfl hne
      · exact hzs
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      rcases List.mem_cons.mp hp with rfl | hzs
      · exact .head _
      · exact .tail _ (removeSlotKey?_mem_of_not_mem_dag htl hzs hne)

private theorem removeSlotKeys?_mem_of_not_mem_dag {p : BackSlotKey × SymTy} :
    ∀ {rem need ext : List (BackSlotKey × SymTy)},
      removeSlotKeys? rem need = some ext → p ∈ need → p ∉ rem → p ∈ ext
  | [], need, ext, h, hp, _ => by simp at h; subst h; exact hp
  | r :: rs, need, ext, h, hp, hnot => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, hm1, hm2⟩
    have hne : p ≠ r := fun hc => hnot (hc ▸ .head _)
    exact removeSlotKeys?_mem_of_not_mem_dag hm2
      (removeSlotKey?_mem_of_not_mem_dag hm1 hp hne) (fun hm => hnot (.tail _ hm))

/-- Context congruence for `InterpAbsBackSpec` (`L`, `Γ`, `Γ_symB`, `S`), keeping `BackTree` fixed. -/
theorem InterpAbsBackSpec_congr_ctx
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hL : ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hL_wire : ∀ p ∈ wireIn ++ wireOut, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_wk : ∀ k ∈ writtenKeys ++ guardKeys ++ firedSet ++ cancelKeys, ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_slots : ∀ ℓ, (m (.loan ℓ)).isSome = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ e ∈ A.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', entry.valSym.containsSym σ' = true → Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hSymB_inner : ∀ e ∈ A.entries, ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      (∀ ℓ, v_in.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ ℓ, (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ e ∈ A.entries, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsBackSpec env ctx bridge L₁ Γ₁ Γ_symB₁ S₁ γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L₂ Γ₂ Γ_symB₂ S₂ γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back := by
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hrest⟩,
    Hent, Hrun, Hpost⟩
  have hL_inKeys : ∀ p ∈ absInKeys A, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ := fun p hp ℓ hk => by
    simp only [absInKeys, List.mem_flatMap] at hp
    rcases hp with ⟨e, he, hpe⟩
    cases e with
    | loanMut ℓ' _ =>
      simp only [absInKeysOfEntry, List.mem_singleton] at hpe
      subst hpe; cases hk; exact hL (.loanMut ℓ _) he ℓ (by simp [AbsProjEntry.containsLoan])
    | projLoans _ _ _ =>
      simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
      rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | symProj _ _ _ isLoan =>
      cases isLoan
      · simp [absInKeysOfEntry] at hpe
      · simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨_, _, _, _, hpeq⟩; rw [← hpeq] at hk; cases hk
    | _ => simp [absInKeysOfEntry] at hpe
  have hL_tree : ∀ ℓ ∈ t.usedLoans, L₁ ℓ = L₂ ℓ := fun ℓ hℓ => by
    rcases hused ℓ hℓ with ⟨p, hp_need, hpk⟩ | hw | hm
    · by_cases hpc : p ∈ cancel
      · exact hL_wk p.1 (List.mem_append_right _ (hck ▸ List.mem_map.mpr ⟨p, hpc, rfl⟩)) ℓ hpk
      · have hpe := removeSlotKeys?_mem_of_not_mem_dag hrm hp_need hpc
        have hp_aw : p ∈ absInKeys A ++ wireIn :=
          List.count_pos_iff.mp (by rw [← hext_cnt p]; exact List.count_pos_iff.mpr hpe)
        rcases List.mem_append.mp hp_aw with hpa | hpw
        · exact hL_inKeys p hpa ℓ hpk
        · exact hL_wire p (List.mem_append_left _ hpw) ℓ hpk
    · exact hL_wk (.loan ℓ) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))) ℓ rfl
    · exact hL_slots ℓ hm
  have hEnt_congr := (InterpAbsEntriesF_congr_ctx env γt fs hL hΓ hΓ_symB hSymB_ext hSymB_inner hS).1
  iexists t, need, unemOut, done, cancel, extIn
  isplitr
  · ipureintro; exact ⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm,
      hext_cnt, hplan, hni, hnd, hco, hcnt, hrest⟩
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl []; · itrivial
    isplitl [Hrun]
    · iapply (BackTreeRun_congr_loan_iff env ctx bridge MSpecs γt t hL_tree m need unemOut done).1
      iexact Hrun
    · iintro Hp; iapply hEnt_congr; iapply Hpost; iexact Hp
  · simp only [↓reduceIte]
    isplitl [Hent]; · iapply hEnt_congr; iexact Hent
    isplitl [Hrun]
    · iapply (BackTreeRun_congr_loan_iff env ctx bridge MSpecs γt t hL_tree m need unemOut done).1
      iexact Hrun
    · iexact Hpost

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symVal_substLoan_ty?_dag (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ v : SymVal, (v.substLoan ℓ_new ℓ_old).ty? = v.ty? := by
  have htuple_cons : ∀ (y : SymVal) (ys : List SymVal),
      (SymVal.tuple (y :: ys)).ty? =
        match y.ty?, (SymVal.tuple ys).ty? with
        | some t, some (.tuple ts) => some (.tuple (t :: ts))
        | _, _ => none := fun y ys => by
    have h1 : ∀ (o1 : Option SymTy) (o2 : Option (List SymTy)),
        Option.map SymTy.tuple (do return (← o1) :: (← o2)) =
          match o1, o2.map SymTy.tuple with
          | some t, some (.tuple ts) => some (.tuple (t :: ts))
          | _, _ => none := fun o1 o2 => by cases o1 <;> cases o2 <;> rfl
    rw [SymVal.ty?.eq_def (SymVal.tuple (y :: ys)), SymVal.ty?.eq_def (SymVal.tuple ys)]
    dsimp only
    exact h1 y.ty? _
  have hmap : ∀ xs : List SymVal,
      xs.attach.map (fun x => x.val.substLoan ℓ_new ℓ_old) =
      xs.map (SymVal.substLoan ℓ_new ℓ_old) := fun xs => by
    induction xs with
    | nil => rfl
    | cons f fs ihf =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      exact congrArg (_ :: ·) ihf
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | array _ _ | slice _ _
  | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [SymVal.substLoan, SymVal.ty?]
  | box _ ih => simp [SymVal.substLoan, SymVal.ty?, ih]
  | borrowMut _ _ ih => simp [SymVal.substLoan, SymVal.ty?, ih]
  | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.ty?, ih]
  | tuple fields ih =>
    simp only [SymVal.substLoan]
    rw [hmap fields]
    induction fields with
    | nil => rfl
    | cons y ys ihys =>
      simp only [List.map_cons]
      rw [htuple_cons, htuple_cons, ih y (.head _), ihys (fun f hf => ih f (.tail _ hf))]

private theorem absInKeys_substLoan_dag (A : RegionAbs) (ℓ_new ℓ_old : LLBC.Loan)
    (hfr : ∀ e ∈ A.entries, e.containsLoan ℓ_new = false) :
    ∀ q, (absInKeys (A.substLoan ℓ_new ℓ_old)).count q =
      ((absInKeys A).map (swapSlotPair ℓ_new ℓ_old)).count q := by
  intro q; dsimp only [absInKeys, RegionAbs.substLoan]
  suffices aux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absInKeysOfEntry).count q =
      ((es.flatMap absInKeysOfEntry).map (swapSlotPair ℓ_new ℓ_old)).count q from aux A.entries hfr
  intro es; induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro hfr_es
    have hf_e := hfr_es e (.head _)
    have ih' := ih fun g hg => hfr_es g (.tail _ hg)
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.count_append] at ih' ⊢
    suffices h1 : (absInKeysOfEntry (e.substLoan ℓ_new ℓ_old)).count q =
        ((absInKeysOfEntry e).map (swapSlotPair ℓ_new ℓ_old)).count q by omega
    have hproj : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)).map
          (swapSlotPair ℓ_new ℓ_old) =
        rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s) := fun σ τ rs => by
      refine list_map_eq_self (swapSlotPair ℓ_new ℓ_old) _ fun p hp => ?_
      rw [List.mem_filterMap] at hp; rcases hp with ⟨_, _, h2⟩
      rw [Option.map_eq_some_iff] at h2; rcases h2 with ⟨_, _, rfl⟩; rfl
    cases e with
    | loanMut ℓ τ =>
      simp only [AbsProjEntry.containsLoan] at hf_e
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp at hf_e
      simp only [AbsProjEntry.substLoan, absInKeysOfEntry, List.map_cons, List.map_nil,
        swapSlotKey, swapSlotPair, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    | projLoans σ τ rs => simp only [AbsProjEntry.substLoan, absInKeysOfEntry, hproj σ τ rs]
    | symProj σ τ rs il =>
      cases il <;> simp only [AbsProjEntry.substLoan, absInKeysOfEntry, List.map_nil]
      rw [hproj σ τ rs]
    | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ => rfl

private theorem absOutKeys_substLoan_dag (A : RegionAbs) (ℓ_new ℓ_old : LLBC.Loan)
    (hfr : ∀ e ∈ A.entries, e.containsLoan ℓ_new = false) :
    ∀ q, (absOutKeys (A.substLoan ℓ_new ℓ_old)).count q =
      ((absOutKeys A).map (swapSlotPair ℓ_new ℓ_old)).count q := by
  intro q; dsimp only [absOutKeys, RegionAbs.substLoan]
  suffices aux : ∀ es : List AbsProjEntry, (∀ e ∈ es, e.containsLoan ℓ_new = false) →
      ((es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)).flatMap absOutKeysOfEntry).count q =
      ((es.flatMap absOutKeysOfEntry).map (swapSlotPair ℓ_new ℓ_old)).count q from aux A.entries hfr
  intro es; induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro hfr_es
    have hf_e := hfr_es e (.head _)
    have ih' := ih fun g hg => hfr_es g (.tail _ hg)
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.count_append] at ih' ⊢
    suffices h1 : (absOutKeysOfEntry (e.substLoan ℓ_new ℓ_old)).count q =
        ((absOutKeysOfEntry e).map (swapSlotPair ℓ_new ℓ_old)).count q by omega
    have hproj : ∀ (σ : SymId) (τ : SymTy) (rs : List RegionVar),
        (rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s)).map
          (swapSlotPair ℓ_new ℓ_old) =
        rs.filterMap fun r => (τ.giveBackSlotTy? [r]).map fun τ_s => (.proj σ r, τ_s) := fun σ τ rs => by
      refine list_map_eq_self (swapSlotPair ℓ_new ℓ_old) _ fun p hp => ?_
      rw [List.mem_filterMap] at hp; rcases hp with ⟨_, _, h2⟩
      rw [Option.map_eq_some_iff] at h2; rcases h2 with ⟨_, _, rfl⟩; rfl
    cases e with
    | borrowMut ℓ v =>
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf_e
      simp only [AbsProjEntry.substLoan, absOutKeysOfEntry]
      have hty : (v.substLoan ℓ_new ℓ_old).absBorrowMutPointeeTy? = v.absBorrowMutPointeeTy? := by
        have heq := symVal_substLoan_ty?_dag ℓ_new ℓ_old v
        cases v <;> rw [SymVal.substLoan.eq_def] at heq ⊢ <;>
          simp only [SymVal.absBorrowMutPointeeTy?] <;> first | rfl | exact heq
      rw [hty]
      cases v.absBorrowMutPointeeTy? <;>
        simp [swapSlotKey, swapSlotPair, beq_false_of_ne hf_e.1.symm]
    | projBorrows σ τ rs => simp only [AbsProjEntry.substLoan, absOutKeysOfEntry, hproj σ τ rs]
    | symProj σ τ rs il =>
      cases il <;> simp only [AbsProjEntry.substLoan, absOutKeysOfEntry, List.map_nil]
      rw [hproj σ τ rs]
    | loanMut _ _ | loanShr _ _ | borrowShr _ _ | projLoans _ _ _ => rfl

/-- Rename loan keys along `StateRelStepWithEnv.substLoan ℓ_new ℓ_old` on a single
    `InterpAbsBackSpec`. -/
theorem InterpAbsBackSpec_swapLoan
    {L L' : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF}
    {isDirect : Bool} {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfr_A : ∀ e ∈ A.entries, e.containsLoan ℓ_new = false)
    (hfr_symB : ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false)
    (hfr_symB_in : ∀ e ∈ A.entries, ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      v_in.containsLoan ℓ_new = false)
    (hfr_wire : ∀ p ∈ wireIn ++ wireOut, p.1 ≠ .loan ℓ_new)
    (hfr_wk : ∀ k ∈ writtenKeys ++ guardKeys ++ firedSet ++ cancelKeys, k ≠ .loan ℓ_new)
    (hfr_m : m (.loan ℓ_new) = none) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    let back' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let m' ← back (m₀.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L' Γ Γ_symB S γt slotRes' MSpecs
        isDirect (firedSet.map (swapSlotKey ℓ_new ℓ_old))
        (guardKeys.map (swapSlotKey ℓ_new ℓ_old))
        (cancelKeys.map (swapSlotKey ℓ_new ℓ_old))
        (writtenKeys.map (swapSlotKey ℓ_new ℓ_old))
        (wireIn.map (swapSlotPair ℓ_new ℓ_old))
        (wireOut.map (swapSlotPair ℓ_new ℓ_old))
        (bypassReqs.map (swapBypassSig ℓ_new ℓ_old))
        (ownedBypasses.map (swapBypassSig ℓ_new ℓ_old))
        (guardInKeys.map (swapSlotKey ℓ_new ℓ_old))
        (postOldOutPairs.map (swapSlotPair ℓ_new ℓ_old))
        (depSum.map (swapSlotPair ℓ_new ℓ_old))
        (wireGroups.map (List.map (swapSlotPair ℓ_new ℓ_old)))
        (rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old))
        (reservedBypasses.map (swapBypassSig ℓ_new ℓ_old))
        (m.swapLoan ℓ_new ℓ_old)
        (A.substLoan ℓ_new ℓ_old) (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) back' := by
  intro slotRes' back'
  unfold InterpAbsBackSpec
  iintro ⟨%t, %need, %unemOut, %done, %cancel, %extIn,
    %⟨rfl, rfl, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt,
      hplan, hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩
  have hfr_t : ℓ_new ∉ t.usedLoans := fun hm => by
    rcases hused ℓ_new hm with ⟨p, hp, hpk⟩ | hw | hm'
    · by_cases hpc : p ∈ cancel
      · exact hfr_wk p.1 (List.mem_append_right _ (hck ▸ List.mem_map.mpr ⟨p, hpc, rfl⟩)) hpk
      · have hpe := removeSlotKeys?_mem_of_not_mem_dag hrm hp hpc
        have hp_aw : p ∈ absInKeys A ++ wireIn :=
          List.count_pos_iff.mp (by rw [← hext_cnt p]; exact List.count_pos_iff.mpr hpe)
        rcases List.mem_append.mp hp_aw with hpa | hpw
        · simp only [absInKeys, List.mem_flatMap] at hpa
          rcases hpa with ⟨e, he, hpe2⟩
          cases e with
          | loanMut ℓ' _ =>
            simp only [absInKeysOfEntry, List.mem_singleton] at hpe2; subst hpe2; cases hpk
            exact absurd (hfr_A _ he) (by simp [AbsProjEntry.containsLoan])
          | projLoans _ _ _ =>
            simp only [absInKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe2
            rcases hpe2 with ⟨_, _, _, _, hq⟩; rw [← hq] at hpk; cases hpk
          | symProj _ _ _ il =>
            cases il <;> simp [absInKeysOfEntry] at hpe2
            rcases hpe2 with ⟨_, _, _, _, hq⟩; rw [← hq] at hpk; cases hpk
          | _ => simp [absInKeysOfEntry] at hpe2
        · exact hfr_wire p (List.mem_append_left _ hpw) hpk
    · exact hfr_wk (.loan ℓ_new) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))) rfl
    · rw [hfr_m] at hm'; cases hm'
  let sw := swapSlotPair ℓ_new ℓ_old
  let swK := swapSlotKey ℓ_new ℓ_old
  let swb := swapBypassSig ℓ_new ℓ_old
  obtain ⟨ft, gt, it, wt, rbt, obt, brt, _, aot, _, apt⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
  have gin_t := BackTree.swapLoan_guardInKeys ctx ℓ_new ℓ_old t
  have pop_t := BackTree.swapLoan_postOldOutPairs ctx ℓ_new ℓ_old t
  have hEnt_sw := (InterpAbsEntriesF_substLoan env Γ Γ_symB S γt A.entries fs ℓ_new ℓ_old
    hL_new hL_ne hfr_A hfr_symB hfr_symB_in).2
  iexists (t.swapLoan ctx ℓ_new ℓ_old), (need.map sw), (unemOut.map sw), done, (cancel.map sw), (extIn.map sw)
  isplitr
  · ipureintro
    refine ⟨BackTree.swapLoan_fn ctx ℓ_new ℓ_old t, ft, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [gt, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      rcases hgk k₀ hk₀ with hs | hg
      · left; rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hs
      · right; exact List.mem_map.mpr ⟨k₀, hg, rfl⟩
    · simp only [List.map_map, Function.comp_def, ← hck]; rfl
    · intro k hk; rw [wt, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      exact List.mem_map.mpr ⟨k₀, htw k₀ hk₀, rfl⟩
    · intro b hb; rw [brt, List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      rcases hbr b₀ hb₀ with hd | hbr0
      · left; exact (doneAt_swapLoan_iff ℓ_new ℓ_old (m.swapLoan ℓ_new ℓ_old) b₀).mpr
          (by simpa only [slotValMap_swapLoan_involutive] using hd)
      · right; exact List.mem_map.mpr ⟨b₀, hbr0, rfl⟩
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact obt ▸ List.mem_map.mpr ⟨b₀, hob b₀ hb₀, rfl⟩
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      exact rbt ▸ List.mem_map.mpr ⟨b₀, hrob b₀ hb₀, rfl⟩
    · intro b hb; rw [List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      obtain ⟨hbt, hbdone, p₀, hp₀, hpin⟩ := hresv b₀ hb₀
      refine ⟨treeBypasses_swapLoan ctx ℓ_new ℓ_old t ▸ List.mem_map.mpr ⟨b₀, hbt, rfl⟩,
        (fun k hk => by
          rw [swapBypassSig_doneKeys, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
          exact List.mem_map.mpr ⟨k₀, hbdone k₀ hk₀, rfl⟩),
        ⟨sw p₀, List.mem_map.mpr ⟨p₀, hp₀, rfl⟩, by
          rw [← List.map_append]; exact List.mem_map.mpr ⟨p₀.1, hpin, rfl⟩⟩⟩
    · intro ℓ hℓ
      obtain ⟨ℓ₀, hℓ₀, heq⟩ := mem_usedLoans_swapLoan ctx ℓ_new ℓ_old t ℓ hℓ
      rcases hused ℓ₀ hℓ₀ with ⟨p, hp, hpk⟩ | hw | hm
      · refine Or.inl ⟨sw p, BackKeyTree.flatten_map sw need ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
        simp only [sw, swapSlotPair, hpk, heq]
      · exact Or.inr (Or.inl (heq ▸ List.mem_map.mpr ⟨.loan ℓ₀, hw, rfl⟩))
      · refine Or.inr (Or.inr ?_)
        rw [slotValMap_swapLoan_apply, ← heq, swapSlotKey_involutive]; exact hm
    · simp [RegionAbs.substLoan, hlen]
    · rw [BackKeyTree.flatten_map]
      exact removeSlotKeys?_map_inj (swapSlotPair_inj ℓ_new ℓ_old) cancel need.flatten extIn hrm
    · intro q; have h1 := hext_cnt (sw q)
      have hin := absInKeys_substLoan_dag A ℓ_new ℓ_old hfr_A q
      dsimp only [sw] at h1 ⊢
      simp only [List.count_append, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] at h1 hin ⊢
      omega
    · exact BackTreePlan_swapLoan ctx ℓ_new ℓ_old hplan
    · intro k hk
      simp only [List.map_map, Function.comp_def] at hk
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      have hnip := hni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      refine ⟨fun hc => ?_, fun hf => ?_⟩
      · rw [it, List.mem_map] at hc; rcases hc with ⟨a, ha, hpa⟩
        exact hnip.1 ((swapSlotKey_inj ℓ_new ℓ_old hpa) ▸ ha)
      · rw [ft, List.mem_map] at hf; rcases hf with ⟨a, ha, hpa⟩
        have hpa' := swapSlotKey_inj ℓ_new ℓ_old hpa
        obtain ⟨q, hq, hqp⟩ := List.mem_map.mp (hnip.2 (hpa' ▸ ha))
        rw [aot]; exact List.mem_map.mpr ⟨sw q, List.mem_map.mpr ⟨q, hq, rfl⟩, by simp [sw, swapSlotPair, hqp]⟩
    · have hcomp : (cancel.map sw).map Prod.fst = (cancel.map Prod.fst).map swK := by
        simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [hcomp]
      exact (nodup_map_inj_iff (swapSlotKey_inj ℓ_new ℓ_old) _).mpr hnd
    · intro p hp q hq heq
      rw [List.mem_map] at hp; rw [aot, List.mem_map] at hq
      rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
      exact congrArg sw (hco p₀ hp₀ q₀ hq₀ (swapSlotKey_inj ℓ_new ℓ_old heq))
    · intro q; have h1 := hcnt (sw q); have ho := absOutKeys_substLoan_dag A ℓ_new ℓ_old hfr_A q
      dsimp only [sw] at h1 ⊢
      rw [BackKeyTree.flatten_map]
      simp only [List.count_append, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old)] at h1 ho ⊢
      omega
    · have hcomp : ((unemOut.map sw).flatten.map Prod.fst) = (unemOut.flatten.map Prod.fst).map swK := by
        simp [BackKeyTree.flatten_map, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [hcomp]
      exact (nodup_map_inj_iff (swapSlotKey_inj ℓ_new ℓ_old) _).mpr hnd_unem
    · intro p hp q hq heq
      rw [aot, List.mem_map] at hp hq
      rcases hp with ⟨p₀, hp₀, rfl⟩; rcases hq with ⟨q₀, hq₀, rfl⟩
      exact congrArg sw (hfn_out p₀ hp₀ q₀ hq₀ (swapSlotKey_inj ℓ_new ℓ_old heq))
    · intro q hq hc
      rw [BackKeyTree.flatten_map, List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
      rw [it, List.mem_map] at hc; rcases hc with ⟨a, ha, hqa⟩
      exact hout_ni q₀ hq₀ ((swapSlotKey_inj ℓ_new ℓ_old hqa) ▸ ha)
    · intro b hb k hk
      rw [treeBypasses_swapLoan ctx ℓ_new ℓ_old t, List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
      simp only [swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, List.mem_map] at hk
      rcases hk with ⟨p₀, hp₀, rfl⟩
      rcases hraw b₀ hb₀ p₀.1 (List.mem_map.mpr ⟨p₀, hp₀, rfl⟩) with hs | hm
      · left; dsimp only [sw, swapSlotPair] at *; rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hs
      · right; simp only [List.mem_append, List.mem_map] at hm ⊢
        rcases hm with ((hg | hw) | hc) | ⟨q, hq, hqp⟩
        · exact Or.inl (Or.inl (Or.inl ⟨p₀.1, hg, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨p₀.1, hw, rfl⟩))
        · exact Or.inl (Or.inr ⟨p₀.1, hc, rfl⟩)
        · rcases hq with hqa | hqw
          · have hpos : 0 < (absInKeys (A.substLoan ℓ_new ℓ_old)).count (sw q) := by
              rw [absInKeys_substLoan_dag A ℓ_new ℓ_old hfr_A,
                list_count_map_swap_gen (swapSlotPair ℓ_new ℓ_old) (swapSlotPair_involutive ℓ_new ℓ_old)]
              exact List.count_pos_iff.mpr (by simpa [sw, swapSlotPair_involutive] using hqa)
            exact Or.inr ⟨sw q, Or.inl (List.count_pos_iff.mp hpos), by simp [sw, swapSlotPair, hqp]⟩
          · exact Or.inr ⟨sw q, Or.inr ⟨q, hqw, rfl⟩, by simp [sw, swapSlotPair, hqp]⟩
    · intro k hk; rw [gin_t, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      rcases hgin k₀ hk₀ with hs | hg
      · left; rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hs
      · right; exact List.mem_map.mpr ⟨k₀, hg, rfl⟩
    · intro p hp; rw [pop_t, List.mem_map] at hp; rcases hp with ⟨p₀, hp₀, rfl⟩
      exact List.mem_map.mpr ⟨p₀, hpop p₀ hp₀, rfl⟩
    · intro blocked readyOut hr hal
      have hal' := (backDepSummary_map_allows_iff
        (swapSlotPair_involutive ℓ_new ℓ_old) depSum blocked readyOut).mp hal
      have hr' : ∀ q ∈ readyOut.map sw, q ∈ absOutKeys A ++ wireOut := fun q hq => by
        rw [List.mem_map] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
        have ho := absOutKeys_substLoan_dag A ℓ_new ℓ_old hfr_A q₀
        have hcnt_out := list_count_map_swap_gen (swapSlotPair ℓ_new ℓ_old) (swapSlotPair_involutive ℓ_new ℓ_old)
        have hpos : 0 < (absOutKeys (A.substLoan ℓ_new ℓ_old) ++ wireOut.map sw).count q₀ :=
          List.count_pos_iff.mpr (hr q₀ hq₀)
        simp only [List.count_append] at hpos
        rw [ho, hcnt_out (absOutKeys A) q₀, hcnt_out wireOut q₀] at hpos
        exact List.count_pos_iff.mp (by rw [List.count_append]; simpa only [sw] using hpos)
      have hu := BackTreeUnblockedOut_swapLoan ctx ℓ_new ℓ_old (hdep (blocked.map sw) (readyOut.map sw) hr' hal')
      simpa only [List.map_map, Function.comp_def, sw, swapSlotPair_involutive, List.map_id',
        BackKeyTree.map_involutive] using hu
    · intro k hk
      rw [BackTree.zeroFiredLeafInKeys_swapLoan, List.mem_map] at hk
      rcases hk with ⟨k₀, hk₀, rfl⟩
      rcases hzero_lf k₀ hk₀ with ⟨hm0, hi0, hg0⟩ | hm_in
      · left
        refine ⟨by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hm0,
          it ▸ List.mem_map.mpr ⟨k₀, hi0, rfl⟩,
          List.mem_map.mpr ⟨k₀, hg0, rfl⟩⟩
      · right; simp only [List.mem_append, List.mem_map] at hm_in ⊢
        rcases hm_in with hc | ⟨q, hq, hqk⟩
        · exact Or.inl ⟨k₀, hc, rfl⟩
        · rcases hq with hqa | hqw
          · have hpos : 0 < (absInKeys (A.substLoan ℓ_new ℓ_old)).count (sw q) := by
              rw [absInKeys_substLoan_dag A ℓ_new ℓ_old hfr_A,
                list_count_map_swap_gen (swapSlotPair ℓ_new ℓ_old) (swapSlotPair_involutive ℓ_new ℓ_old)]
              exact List.count_pos_iff.mpr (by simpa [sw, swapSlotPair_involutive] using hqa)
            exact Or.inr ⟨sw q, Or.inl (List.count_pos_iff.mp hpos), by simp [sw, swapSlotPair, hqk]⟩
          · exact Or.inr ⟨sw q, Or.inr ⟨q, hqw, rfl⟩, by simp [sw, swapSlotPair, hqk]⟩
    · refine (hpart.swapLoan ℓ_new ℓ_old).mono_ext (fun q hq => ?_)
      rw [List.map_append]; rcases List.mem_append.mp hq with hqa | hqw
      · have hpos : 0 < ((absInKeys A).map (swapSlotPair ℓ_new ℓ_old)).count q := by
          rw [← absInKeys_substLoan_dag A ℓ_new ℓ_old hfr_A q]
          exact List.count_pos_iff.mpr hqa
        exact List.mem_append_left _ (List.count_pos_iff.mp hpos)
      · exact List.mem_append_right _ hqw
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte]
    isplitl []; · itrivial
    isplitl [Hrun]
    · have hsw := (BackTreeRun_swapLoan_iff env ctx bridge MSpecs (slotRes := slotRes) γt hL_new hL_ne t hfr_t
        (m.swapLoan ℓ_new ℓ_old) (need.map sw) (unemOut.map sw) done).2
      simp only [sw, slotValMap_swapLoan_involutive, BackKeyTree.map_involutive] at hsw
      iapply hsw; iexact Hrun
    · rw [apt]; iintro Hp; dsimp only [RegionAbs.substLoan]
      iapply hEnt_sw; iapply Hpost; iexact Hp
  · simp only [↓reduceIte]
    isplitl [Hent]
    · dsimp only [RegionAbs.substLoan]; iapply hEnt_sw; iexact Hent
    isplitl [Hrun]
    · have hsw := (BackTreeRun_swapLoan_iff env ctx bridge MSpecs (slotRes := slotRes) γt hL_new hL_ne t hfr_t
        (m.swapLoan ℓ_new ℓ_old) (need.map sw) (unemOut.map sw) done).2
      simp only [sw, slotValMap_swapLoan_involutive, BackKeyTree.map_involutive] at hsw
      iapply hsw; iexact Hrun
    · rw [apt]; iexact Hpost

end AbsBackSpecs

/-! ## Section 3: Whole-DAG `InterpAbsDag`, Focus/Update, Congruence, & `substLoan` -/

section AbsDagSection

/-- Per-abstraction metadata tracked by `InterpAbsDag` (lives in `Type 0`). -/
structure AbsDagMeta where
  isDirect        : Bool := true
  firedSet        : List BackSlotKey := []
  guardKeys       : List BackSlotKey := []
  cancelKeys      : List BackSlotKey := []
  writtenKeys     : List BackSlotKey := []
  wireIn          : List (BackSlotKey × SymTy) := []
  wireOut         : List (BackSlotKey × SymTy) := []
  bypassReqs      : List BypassSig := []
  ownedBypasses   : List BypassSig := []
  guardInKeys     : List BackSlotKey := []
  postOldOutPairs : List (BackSlotKey × SymTy) := []
  depSum           : BackDepSummary := {}
  wireGroups       : List (List (BackSlotKey × SymTy)) := []
  rawOwnedBypasses : List BypassSig := []
  reservedBypasses : List BypassSig := []
  deriving DecidableEq, Inhabited

/-- All unfired reserved keys (`guardKeys ++ cancelKeys`) across all active abstractions in `abs`. -/
def allUnfiredReservedKeys (absMeta : AbsId → AbsDagMeta) (abs : List RegionAbs) :
    List BackSlotKey :=
  abs.flatMap fun A => (absMeta A.id).guardKeys ++ (absMeta A.id).cancelKeys

/-- Swapped `AbsDagMeta` under `swapSlotKey ℓ_new ℓ_old`. -/
def AbsDagMeta.swapLoan (ℓ_new ℓ_old : LLBC.Loan) (mt : AbsDagMeta) : AbsDagMeta where
  isDirect         := mt.isDirect
  firedSet         := mt.firedSet.map (swapSlotKey ℓ_new ℓ_old)
  guardKeys        := mt.guardKeys.map (swapSlotKey ℓ_new ℓ_old)
  cancelKeys       := mt.cancelKeys.map (swapSlotKey ℓ_new ℓ_old)
  writtenKeys      := mt.writtenKeys.map (swapSlotKey ℓ_new ℓ_old)
  wireIn           := mt.wireIn.map (swapSlotPair ℓ_new ℓ_old)
  wireOut          := mt.wireOut.map (swapSlotPair ℓ_new ℓ_old)
  bypassReqs       := mt.bypassReqs.map (swapBypassSig ℓ_new ℓ_old)
  ownedBypasses    := mt.ownedBypasses.map (swapBypassSig ℓ_new ℓ_old)
  guardInKeys      := mt.guardInKeys.map (swapSlotKey ℓ_new ℓ_old)
  postOldOutPairs  := mt.postOldOutPairs.map (swapSlotPair ℓ_new ℓ_old)
  depSum           := mt.depSum.map (swapSlotPair ℓ_new ℓ_old)
  wireGroups       := mt.wireGroups.map (List.map (swapSlotPair ℓ_new ℓ_old))
  rawOwnedBypasses := mt.rawOwnedBypasses.map (swapBypassSig ℓ_new ℓ_old)
  reservedBypasses := mt.reservedBypasses.map (swapBypassSig ℓ_new ℓ_old)

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Whole-DAG region-abstraction invariant (`M47b` §5.2.3, 17 arguments `env .. env_exec`):
    - `firedKeysAll`: keys stamped in `env_exec.slots` (`SlotMapAllFired`),
    - `unfiredReservedKeys`: unfired guard/cancel keys reserved by active abstractions
      (covering `allUnfiredReservedKeys absMeta Ω.abs`), disjoint from `env_exec.slots`,
    - Peer-bypass closure: every `b ∈ (absMeta A.id).bypassReqs` has already completed
      (`b.DoneAt env_exec.slots`) OR is witnessed by some surviving `B ∈ Ω.abs` with
      `b ∈ (absMeta B.id).ownedBypasses ++ (absMeta B.id).reservedBypasses`,
    - `wireKeys`: currently materialized slot/wire resources in `env_exec.slots`,
    - Pointwise `InterpAbsBackSpec` indexed by `env_exec.slots` for every `A ∈ Ω.abs`. -/
noncomputable def InterpAbsDag
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta)
    (firedKeysAll unfiredReservedKeys : List BackSlotKey)
    (wireKeys : List (BackSlotKey × SymTy))
    (Ω : SymState) (env_exec : SymExecEnv ctx) : IProp GF :=
  iprop(
    ⌜SlotMapAllFired env_exec.slots firedKeysAll ∧
      SlotMapDisjoint env_exec.slots unfiredReservedKeys ∧
      (∀ k ∈ allUnfiredReservedKeys absMeta Ω.abs, k ∈ unfiredReservedKeys) ∧
      (∀ A ∈ Ω.abs, ∀ b ∈ (absMeta A.id).bypassReqs,
        b.DoneAt env_exec.slots ∨
          (∃ B ∈ Ω.abs, b ∈ (absMeta B.id).ownedBypasses ++ (absMeta B.id).reservedBypasses))⌝ ∗
    WireSlotBag env ctx bridge L γt slotRes wireKeys env_exec.slots ∗
    [∗list] A ∈ Ω.abs,
      let mt := absMeta A.id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots A (F_abs A.id) (env_exec.backs A.id))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_mono_mem {α : Type} (Φ Ψ : α → IProp GF) :
    ∀ xs : List α, (∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) →
      ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x)
  | [], _ => .rfl
  | x :: xs, h =>
    (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Φ)).1.trans
      ((BI.sep_mono (h x (.head _)) (bigSepL_mono_mem Φ Ψ xs fun y hy => h y (.tail _ hy))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Ψ)).2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_map_const {α β : Type} (f : α → β) (Φ : β → IProp GF) :
    ∀ xs : List α, ([∗list] x ∈ xs, Φ (f x)) ⊢@{IProp GF} ([∗list] y ∈ xs.map f, Φ y)
  | [] => .rfl
  | _ :: xs =>
    (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ x => Φ (f x))).1.trans
      ((BI.sep_mono .rfl (bigSepL_map_const f Φ xs)).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ y => Φ y)).2)

private theorem bigSepL_ownedAndReserved_ready
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta) (env_exec : SymExecEnv ctx) :
    ∀ abs : List RegionAbs,
      (∀ B ∈ abs, SlotMapDisjoint env_exec.slots ((absMeta B.id).guardKeys ++ (absMeta B.id).cancelKeys)) →
      ([∗list] A ∈ abs,
        let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id)) ⊢@{IProp GF}
      ⌜∀ B ∈ abs, ∀ b ∈ (absMeta B.id).ownedBypasses ++ (absMeta B.id).reservedBypasses,
        BypassReady env_exec.slots b⌝ ∗
      ([∗list] A ∈ abs,
        let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id))
  | [], _ => by
    iintro H; isplitr; · ipureintro; intro _ h; cases h
    iexact H
  | A :: As, hdisj_all => by
    refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
    iintro ⟨Hhd, Htl⟩
    icases (InterpAbsBackSpec_ownedAndReserved_ready env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      (hdisj_all A (.head _))) $$ Hhd with ⟨%hown, Hhd'⟩
    icases (bigSepL_ownedAndReserved_ready L Γ Γ_symB S γt slotRes F_abs absMeta env_exec As
      fun B hB => hdisj_all B (.tail _ hB)) $$ Htl with ⟨%htl, Htl'⟩
    isplitr
    · ipureintro; intro B hB
      rcases List.mem_cons.mp hB with rfl | hBs
      · exact hown
      · exact htl B hBs
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd' Htl'

/-- Derive `BypassReady env_exec.slots b` for every active abstraction's `bypassReqs`
    directly from `InterpAbsDag` while preserving `InterpAbsDag` intact. -/
theorem InterpAbsDag_bypassReqs_ready
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, ∀ b ∈ (absMeta A.id).bypassReqs, BypassReady env_exec.slots b⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  have hdisj_all : ∀ B ∈ Ω.abs,
      SlotMapDisjoint env_exec.slots ((absMeta B.id).guardKeys ++ (absMeta B.id).cancelKeys) :=
    fun B hB k hk => hdisj k (hsub k (List.mem_flatMap.mpr ⟨B, hB, hk⟩))
  icases (bigSepL_ownedAndReserved_ready env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs
    absMeta env_exec Ω.abs hdisj_all) $$ Hlist with ⟨%hown, Hlist'⟩
  isplitr
  · ipureintro; intro A hA b hb
    rcases hbyp A hA b hb with hd | ⟨B, hB, hbo⟩
    · exact Or.inl hd
    · exact hown B hB b hbo
  · isplitr; · ipureintro; exact ⟨hall, hdisj, hsub, hbyp⟩
    iframe Hwire Hlist'

theorem InterpAbsDag_empty
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta) (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hnil : Ω.abs = []) :
    ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        [] [] [] Ω env_exec := by
  unfold InterpAbsDag
  isplitr
  · ipureintro
    refine ⟨SlotMapAllFired.nil _, SlotMapDisjoint.nil _, (fun k hk => ?_), (fun A hA => ?_)⟩
    · rw [allUnfiredReservedKeys, hnil] at hk; cases hk
    · rw [hnil] at hA; cases hA
  isplitl []; · simp only [WireSlotBag_nil]; itrivial
  rw [hnil]
  iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

/-- Extract `∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length` while preserving `InterpAbsDag`. -/
theorem InterpAbsDag_F_abs_len_eq
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      ⌜∀ A ∈ Ω.abs, A.entries.length = (F_abs A.id).length⌝ ∗
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%hp, Hwire, Hlist⟩
  have haux : ∀ abs : List RegionAbs,
      ([∗list] A ∈ abs,
        let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id)) ⊢@{IProp GF}
      ⌜∀ A ∈ abs, A.entries.length = (F_abs A.id).length⌝ ∗
      ([∗list] A ∈ abs,
        let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
          mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id)) := by
    intro abs; induction abs with
    | nil =>
      iintro H; isplitr; · ipureintro; intro _ h; cases h
      iexact H
    | cons A As ih =>
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases (InterpAbsBackSpec_entries_len_eq env ctx bridge L Γ Γ_symB S γt slotRes MSpecs) $$ Hhd with
        ⟨%hlen, Hhd'⟩
      icases ih $$ Htl with ⟨%htl, Htl'⟩
      isplitr
      · ipureintro; intro B hB
        rcases List.mem_cons.mp hB with rfl | hBs
        · exact hlen
        · exact htl B hBs
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd' Htl'
  icases haux Ω.abs $$ Hlist with ⟨%hlens, Hlist'⟩
  isplitr; · ipureintro; exact hlens
  isplitr; · ipureintro; exact hp
  iframe Hwire Hlist'

/-- Insert a new slot resource `(k, τ, a)` into `env_exec.slots` and `wireKeys` (`endMutLoanAbs`),
    advancing every surviving `InterpAbsBackSpec` along `hext` via `InterpAbsBackSpec_extends`. -/
theorem InterpAbsDag_insert_slot
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ)
    (hnone : env_exec.slots k = none) (hnot : k ∉ unfiredReservedKeys)
    (hrel : SlotCarrierBridgeRel env ctx bridge τ a) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec -∗
    LoanMutSlotPayload env ctx bridge L γt slotRes k τ a -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys ((k, τ) :: wireKeys) Ω (env_exec.insertSlot k τ a) := by
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩ Hpay
  have hext : SlotMapExtends env_exec.slots (env_exec.insertSlot k τ a).slots :=
    SlotMapExtends.insert_of_none hnone τ a
  isplitr
  · ipureintro
    refine ⟨hext.allFired hall, hdisj.insert_of_not_mem hnot τ a, hsub, fun A hA b hb =>
      (hbyp A hA b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext.to_on hd) id⟩
  isplitl [Hwire Hpay]
  · iapply (WireSlotBag_cons env ctx bridge L γt slotRes (k, τ) wireKeys
      (env_exec.insertSlot k τ a).slots).mpr
    isplitl [Hpay]
    · unfold SlotResEntry; iexists a
      isplitr
      · ipureintro; exact ⟨SlotValMap.getTyped?_insert_self env_exec.slots k τ a, hrel⟩
      · iexact Hpay
    · iapply (WireSlotBag_extends wireKeys hext); iexact Hwire
  · simp only [SymExecEnv.insertSlot]
    iapply (bigSepL_mono_mem _ _ Ω.abs fun B hB => by
      refine InterpAbsBackSpec_extends env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hext ?_
      intro k₀ hk₀ hmn
      have hres : k₀ ∈ unfiredReservedKeys :=
        hsub k₀ (List.mem_flatMap.mpr ⟨B, hB, List.mem_append_left _ hk₀⟩)
      have hne : k₀ ≠ k := fun heq => hnot (heq ▸ hres)
      simpa [SlotValMap.insert, beq_false_of_ne hne] using hmn)
    iexact Hlist

/-- Push a fresh abstraction `A` (`Ω.AbsIdFresh A.id`) onto `InterpAbsDag`. -/
theorem InterpAbsDag_push_abs
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (A : RegionAbs) (fs : List AbsEntryFrac) (mt : AbsDagMeta)
    (back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (hfresh : Ω.AbsIdFresh A.id)
    (hdisj_new : SlotMapDisjoint env_exec.slots (mt.guardKeys ++ mt.cancelKeys))
    (hbyp_new : ∀ b ∈ mt.bypassReqs,
      b.DoneAt env_exec.slots ∨
        (∃ B ∈ Ω.abs, b ∈ (absMeta B.id).ownedBypasses ++ (absMeta B.id).reservedBypasses) ∨
        b ∈ mt.ownedBypasses ++ mt.reservedBypasses) :
    let F_abs' := fun id => if id == A.id then fs else F_abs id
    let absMeta' := fun id => if id == A.id then mt else absMeta id
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec -∗
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
      mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
      mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
      env_exec.slots A fs back -∗
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs' absMeta'
      firedKeysAll (mt.guardKeys ++ mt.cancelKeys ++ unfiredReservedKeys) wireKeys
      (Ω.pushAbs A) (env_exec.insertBack A.id back) := by
  intro F_abs' absMeta'
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩ Hnew
  isplitr
  · ipureintro
    refine ⟨hall, SlotMapDisjoint.append_iff.mpr ⟨hdisj_new, hdisj⟩, (fun k hk => ?_), (fun C hC b hb => ?_)⟩
    · simp only [allUnfiredReservedKeys, SymState.pushAbs, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hk
      rcases hk with hk_old | hk_new
      · rw [List.mem_flatMap] at hk_old
        rcases hk_old with ⟨B, hB, hkB⟩
        have hne : B.id ≠ A.id := fun heq => hfresh ⟨B, hB, heq⟩
        have hbf : (B.id == A.id) = false := beq_false_of_ne hne
        simp only [absMeta', hbf, Bool.false_eq_true, ↓reduceIte] at hkB
        exact List.mem_append_right _ (hsub k (List.mem_flatMap.mpr ⟨B, hB, hkB⟩))
      · simp only [absMeta', beq_self_eq_true, ↓reduceIte] at hk_new
        exact List.mem_append_left _ (List.mem_append.mpr hk_new)
    · simp only [SymState.pushAbs, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC_old | rfl
      · have hne : C.id ≠ A.id := fun heq => hfresh ⟨C, hC_old, heq⟩
        have hbf : (C.id == A.id) = false := beq_false_of_ne hne
        simp only [absMeta', hbf, Bool.false_eq_true, ↓reduceIte] at hb
        rcases hbyp C hC_old b hb with hf | ⟨B, hB, hbo⟩
        · exact Or.inl hf
        · right; refine ⟨B, List.mem_append_left _ hB, ?_⟩
          have hneB : B.id ≠ A.id := fun heq => hfresh ⟨B, hB, heq⟩
          simp only [absMeta', beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte]; exact hbo
      · simp only [absMeta', beq_self_eq_true, ↓reduceIte] at hb
        rcases hbyp_new b hb with hf | ⟨B, hB, hbo⟩ | hown
        · exact Or.inl hf
        · right; refine ⟨B, List.mem_append_left _ hB, ?_⟩
          have hneB : B.id ≠ C.id := fun heq => hfresh ⟨B, hB, heq⟩
          simp only [absMeta', beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte]; exact hbo
        · right; refine ⟨C, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
          simp only [absMeta', beq_self_eq_true, ↓reduceIte]; exact hown
  isplitl [Hwire]; · simp only [SymExecEnv.insertBack]; iexact Hwire
  simp only [SymState.pushAbs]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hlist]
  · iapply (bigSepL_mono_mem _ _ Ω.abs fun B hB => by
      have hne : B.id ≠ A.id := fun heq => hfresh ⟨B, hB, heq⟩
      have hbf : (B.id == A.id) = false := beq_false_of_ne hne
      simp only [F_abs', absMeta', SymExecEnv.insertBack, hbf, Bool.false_eq_true, ↓reduceIte]
      exact .rfl)
    iexact Hlist
  · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hnew]
    · simp only [F_abs', absMeta', SymExecEnv.insertBack, beq_self_eq_true, ↓reduceIte]
      iexact Hnew
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

/-- Removing `aid` from all `.parents` lists preserves `InterpAbsDag` identically. -/
theorem InterpAbsDag_removeParentAll
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} (aid : AbsId) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys (Ω.removeParentAll aid) env_exec := by
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  isplitr
  · ipureintro; refine ⟨hall, hdisj, (fun k hk => hsub k ?_), (fun A hA b hb => ?_)⟩
    · simp only [allUnfiredReservedKeys, SymState.removeParentAll, List.flatMap_map] at hk
      exact hk
    · simp only [SymState.removeParentAll, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩
      simp only [RegionAbs.removeParent_id] at hb
      rcases hbyp A₀ hA₀ b hb with hf | ⟨B, hB, hbo⟩
      · exact Or.inl hf
      · exact Or.inr ⟨B.removeParent aid,
          by simp [SymState.removeParentAll, List.mem_map]; exact ⟨B, hB, rfl⟩,
          by simpa only [RegionAbs.removeParent_id] using hbo⟩
  isplitl [Hwire]; · iexact Hwire
  simp only [SymState.removeParentAll]
  iapply (bigSepL_map_const (RegionAbs.removeParent aid)
    (fun B => let mt := absMeta B.id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots B (F_abs B.id) (env_exec.backs B.id)) Ω.abs)
  iapply (bigSepL_mono_mem
    (fun B => let mt := absMeta B.id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots B (F_abs B.id) (env_exec.backs B.id))
    (fun B => let mt := absMeta (RegionAbs.removeParent aid B).id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots (RegionAbs.removeParent aid B) (F_abs (RegionAbs.removeParent aid B).id)
        (env_exec.backs (RegionAbs.removeParent aid B).id))
    Ω.abs fun B _ => by
      have heq : (RegionAbs.removeParent aid B).id = B.id := rfl
      rw [heq]
      exact (InterpAbsBackSpec_parents_irrel env ctx bridge MSpecs (he := rfl)) ▸ .rfl)
  iexact Hlist

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem symState_findAbs?_unique_split_dag :
    ∀ (abs : List RegionAbs) {aid : AbsId} {A : RegionAbs},
      abs.find? (fun B => B.id == aid) = some A →
      abs.countP (fun B => B.id == aid) ≤ 1 →
      ∃ pre suf : List RegionAbs,
        abs = pre ++ [A] ++ suf ∧ A.id = aid ∧ (∀ B ∈ pre ++ suf, B.id ≠ aid)
  | [], _, _, hf, _ => by simp at hf
  | B :: Bs, aid, A, hf, hc => by
    simp only [List.find?_cons] at hf
    simp only [List.countP_cons] at hc
    by_cases hB : (B.id == aid) = true
    · rw [hB] at hf; dsimp only at hf; cases hf
      simp only [hB, ↓reduceIte] at hc
      have hc0 : Bs.countP (fun C => C.id == aid) = 0 := by omega
      have hne : ∀ C ∈ Bs, C.id ≠ aid := fun C hC heq => by
        have hpos : 0 < Bs.countP (fun C => C.id == aid) :=
          List.countP_pos_iff.mpr ⟨C, hC, beq_iff_eq.mpr heq⟩
        omega
      exact ⟨[], Bs, rfl, beq_iff_eq.mp hB, hne⟩
    · have hBf : (B.id == aid) = false := Bool.eq_false_iff.mpr hB
      simp only [hBf, Bool.false_eq_true, ↓reduceIte] at hf hc
      obtain ⟨pre, suf, heq, hid, hne⟩ := symState_findAbs?_unique_split_dag Bs hf (by omega)
      refine ⟨B :: pre, suf, by simp [heq], hid, fun C hC he => ?_⟩
      rcases List.mem_cons.mp hC with rfl | htl
      · exact hB (beq_iff_eq.mpr he)
      · exact hne C htl he

/-- Focus an abstraction `A` (`Ω.findAbs? aid = some A`, `Ω.UniqueAbsAt aid`) out of
    `InterpAbsDag` for updating `A`, `F_abs aid`, `absMeta aid`, and `env_exec.backs aid`. -/
theorem InterpAbsDag_focus_abs
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        (absMeta aid).isDirect (absMeta aid).firedSet (absMeta aid).guardKeys
        (absMeta aid).cancelKeys (absMeta aid).writtenKeys
        (absMeta aid).wireIn (absMeta aid).wireOut
        (absMeta aid).bypassReqs (absMeta aid).ownedBypasses (absMeta aid).guardInKeys
        (absMeta aid).postOldOutPairs (absMeta aid).depSum (absMeta aid).wireGroups
        (absMeta aid).rawOwnedBypasses (absMeta aid).reservedBypasses
        env_exec.slots A (F_abs aid) (env_exec.backs aid) ∗
      (∀ (A' : RegionAbs) (fs' : List AbsEntryFrac) (meta' : AbsDagMeta)
          (back' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
          (unfiredReservedKeys' : List BackSlotKey),
        ⌜A'.id = aid ∧ SlotMapDisjoint env_exec.slots unfiredReservedKeys' ∧
          (∀ k ∈ meta'.guardKeys ++ meta'.cancelKeys, k ∈ unfiredReservedKeys') ∧
          (∀ k ∈ allUnfiredReservedKeys absMeta (Ω.removeAbs aid).abs, k ∈ unfiredReservedKeys') ∧
          (∀ b ∈ (absMeta aid).ownedBypasses ++ (absMeta aid).reservedBypasses,
            b.DoneAt env_exec.slots ∨ b ∈ meta'.ownedBypasses ++ meta'.reservedBypasses) ∧
          (∀ b ∈ meta'.bypassReqs,
            b.DoneAt env_exec.slots ∨ b ∈ meta'.ownedBypasses ++ meta'.reservedBypasses ∨
              ∃ C ∈ (Ω.removeAbs aid).abs,
                b ∈ (absMeta C.id).ownedBypasses ++ (absMeta C.id).reservedBypasses)⌝ -∗
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          meta'.isDirect meta'.firedSet meta'.guardKeys meta'.cancelKeys meta'.writtenKeys
          meta'.wireIn meta'.wireOut meta'.bypassReqs meta'.ownedBypasses meta'.guardInKeys
          meta'.postOldOutPairs meta'.depSum meta'.wireGroups
          meta'.rawOwnedBypasses meta'.reservedBypasses
          env_exec.slots A' fs' back' -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes
          (fun id => if id == aid then fs' else F_abs id)
          (fun id => if id == aid then meta' else absMeta id)
          firedKeysAll unfiredReservedKeys' wireKeys
          (Ω.updateAbs aid (fun _ => A')) (env_exec.insertBack aid back')) := by
  obtain ⟨pre, suf, habs, rfl, hne⟩ := symState_findAbs?_unique_split_dag Ω.abs hA huniq
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  irevert Hlist; rw [habs]
  have h1 := (BigSepL.bigSepL_append (PROP := IProp GF)
    (Φ := fun _ B =>
      let mt := absMeta B.id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots B (F_abs B.id) (env_exec.backs B.id))
    (l₁ := pre ++ [A]) (l₂ := suf)).1
  iintro Hlist
  icases h1 $$ Hlist with ⟨Hpa, Hsuf⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpa with ⟨Hpre, Ha1⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Ha1 with ⟨Ha, _⟩
  isplitl [Ha]; · iexact Ha
  iintro %A' %fs' %meta' %back' %unfiredReservedKeys'
    %⟨hid', hdisj', hcov_new, hcov_old, hown_keep, hbyp_new⟩ Ha'
  let F_abs' := fun id => if id == A.id then fs' else F_abs id
  let absMeta' := fun id => if id == A.id then meta' else absMeta id
  have hrem_eq : Ω.removeAbs A.id = { Ω with abs := pre ++ suf } := by
    simp only [SymState.removeAbs, habs, List.filter_append, List.filter_cons, List.filter_nil,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hp : pre.filter (·.id != A.id) = pre := List.filter_eq_self.mpr fun B hB =>
      bne_iff_ne.mpr (hne B (List.mem_append_left _ hB))
    have hs : suf.filter (·.id != A.id) = suf := List.filter_eq_self.mpr fun B hB =>
      bne_iff_ne.mpr (hne B (List.mem_append_right _ hB))
    rw [hp, hs, List.append_nil]
  have hupd_eq : (Ω.updateAbs A.id (fun _ => A')).abs = pre ++ [A'] ++ suf := by
    simp only [SymState.updateAbs, habs, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte]
    have hp : pre.map (fun B => if B.id == A.id then A' else B) = pre := by
      refine list_map_eq_self _ pre fun B hB => ?_
      simp [beq_false_of_ne (hne B (List.mem_append_left _ hB))]
    have hs : suf.map (fun B => if B.id == A.id then A' else B) = suf := by
      refine list_map_eq_self _ suf fun B hB => ?_
      simp [beq_false_of_ne (hne B (List.mem_append_right _ hB))]
    rw [hp, hs]
  isplitr
  · ipureintro
    refine ⟨hall, hdisj', (fun k hk => ?_), (fun C hC b hb => ?_)⟩
    · rw [allUnfiredReservedKeys, hupd_eq, List.flatMap_append, List.flatMap_append] at hk
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hk
      rcases hk with (hk_pre | hk_A') | hk_suf
      · apply hcov_old k
        rw [hrem_eq, allUnfiredReservedKeys, List.flatMap_append, List.mem_append]; left
        rw [List.mem_flatMap] at hk_pre ⊢
        rcases hk_pre with ⟨B, hB, hkB⟩
        have hbf : (B.id == A.id) = false := beq_false_of_ne (hne B (List.mem_append_left _ hB))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hkB
        exact ⟨B, hB, hkB⟩
      · simp only [hid', beq_self_eq_true, ↓reduceIte] at hk_A'
        exact hcov_new k (List.mem_append.mpr hk_A')
      · apply hcov_old k
        rw [hrem_eq, allUnfiredReservedKeys, List.flatMap_append, List.mem_append]; right
        rw [List.mem_flatMap] at hk_suf ⊢
        rcases hk_suf with ⟨B, hB, hkB⟩
        have hbf : (B.id == A.id) = false := beq_false_of_ne (hne B (List.mem_append_right _ hB))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hkB
        exact ⟨B, hB, hkB⟩
    · rw [hupd_eq, List.mem_append, List.mem_append, List.mem_singleton] at hC
      have lift_rem : ∀ D ∈ (Ω.removeAbs A.id).abs,
          ∀ b₀ ∈ (absMeta D.id).ownedBypasses ++ (absMeta D.id).reservedBypasses,
          ∃ D' ∈ pre ++ [A'] ++ suf,
            b₀ ∈ (absMeta' D'.id).ownedBypasses ++ (absMeta' D'.id).reservedBypasses := fun D hD b₀ hb₀ => by
        rw [hrem_eq] at hD; dsimp only at hD
        have hneD : D.id ≠ A.id := hne D hD
        refine ⟨D, ?_, ?_⟩
        · rcases List.mem_append.mp hD with hd1 | hd2
          · exact List.mem_append_left _ (List.mem_append_left _ hd1)
          · exact List.mem_append_right _ hd2
        · simp only [absMeta', beq_false_of_ne hneD, Bool.false_eq_true, ↓reduceIte]; exact hb₀
      rcases hC with (hC_pre | rfl) | hC_suf
      · have hneC : C.id ≠ A.id := hne C (List.mem_append_left _ hC_pre)
        simp only [beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hb
        have hC_orig : C ∈ Ω.abs := habs ▸ List.mem_append_left _ (List.mem_append_left _ hC_pre)
        rcases hbyp C hC_orig b hb with hf | ⟨D, hD, hbo⟩
        · exact Or.inl hf
        · by_cases hDA : D.id = A.id
          · rw [hDA] at hbo
            rcases hown_keep b hbo with hf | hm'
            · exact Or.inl hf
            · exact Or.inr ⟨A', hupd_eq ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
                by simp only [hid', beq_self_eq_true, ↓reduceIte]; exact hm'⟩
          · have hD_rem : D ∈ (Ω.removeAbs A.id).abs := by
              rw [hrem_eq]; dsimp only
              rw [habs, List.mem_append, List.mem_append, List.mem_singleton] at hD
              rcases hD with (hd1 | rfl) | hd2
              · exact List.mem_append_left _ hd1
              · exact absurd rfl hDA
              · exact List.mem_append_right _ hd2
            exact Or.inr (hupd_eq ▸ lift_rem D hD_rem b hbo)
      · simp only [hid', beq_self_eq_true, ↓reduceIte] at hb
        rcases hbyp_new b hb with hf | hm' | ⟨D, hD, hbo⟩
        · exact Or.inl hf
        · exact Or.inr ⟨C, hupd_eq ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
            by simp only [hid', beq_self_eq_true, ↓reduceIte]; exact hm'⟩
        · exact Or.inr (hupd_eq ▸ lift_rem D hD b hbo)
      · have hneC : C.id ≠ A.id := hne C (List.mem_append_right _ hC_suf)
        simp only [beq_false_of_ne hneC, Bool.false_eq_true, ↓reduceIte] at hb
        have hC_orig : C ∈ Ω.abs := habs ▸ List.mem_append_right _ hC_suf
        rcases hbyp C hC_orig b hb with hf | ⟨D, hD, hbo⟩
        · exact Or.inl hf
        · by_cases hDA : D.id = A.id
          · rw [hDA] at hbo
            rcases hown_keep b hbo with hf | hm'
            · exact Or.inl hf
            · exact Or.inr ⟨A', hupd_eq ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
                by simp only [hid', beq_self_eq_true, ↓reduceIte]; exact hm'⟩
          · have hD_rem : D ∈ (Ω.removeAbs A.id).abs := by
              rw [hrem_eq]; dsimp only
              rw [habs, List.mem_append, List.mem_append, List.mem_singleton] at hD
              rcases hD with (hd1 | rfl) | hd2
              · exact List.mem_append_left _ hd1
              · exact absurd rfl hDA
              · exact List.mem_append_right _ hd2
            exact Or.inr (hupd_eq ▸ lift_rem D hD_rem b hbo)
  isplitl [Hwire]; · simp only [SymExecEnv.insertBack]; iexact Hwire
  rw [hupd_eq]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hpre Ha']
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
    isplitl [Hpre]
    · iapply (bigSepL_mono_mem _ _ pre fun B hB => by
        have hbf : (B.id == A.id) = false := beq_false_of_ne (hne B (List.mem_append_left _ hB))
        simp only [SymExecEnv.insertBack, hbf, Bool.false_eq_true, ↓reduceIte]
        exact .rfl)
      iexact Hpre
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Ha']
      · simp only [SymExecEnv.insertBack, hid', beq_self_eq_true, ↓reduceIte]
        iexact Ha'
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  · iapply (bigSepL_mono_mem _ _ suf fun B hB => by
      have hbf : (B.id == A.id) = false := beq_false_of_ne (hne B (List.mem_append_right _ hB))
      simp only [SymExecEnv.insertBack, hbf, Bool.false_eq_true, ↓reduceIte]
      exact .rfl)
    iexact Hsuf

/-- Focus an abstraction `A` out of `InterpAbsDag` together with `wireKeys` for removal
    (`endAbs` or `mergeAbs`), advancing surviving abstractions along `SlotMapExtends` via
    `InterpAbsBackSpec_extends`. -/
theorem InterpAbsDag_focus_for_remove
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      ⌜SlotMapAllFired env_exec.slots firedKeysAll ∧
        SlotMapDisjoint env_exec.slots unfiredReservedKeys ∧
        (∀ k ∈ allUnfiredReservedKeys absMeta Ω.abs, k ∈ unfiredReservedKeys) ∧
        (∀ B ∈ Ω.abs, ∀ b ∈ (absMeta B.id).bypassReqs,
          b.DoneAt env_exec.slots ∨
            (∃ C ∈ Ω.abs, b ∈ (absMeta C.id).ownedBypasses ++ (absMeta C.id).reservedBypasses))⌝ ∗
      WireSlotBag env ctx bridge L γt slotRes wireKeys env_exec.slots ∗
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        (absMeta aid).isDirect (absMeta aid).firedSet (absMeta aid).guardKeys
        (absMeta aid).cancelKeys (absMeta aid).writtenKeys
        (absMeta aid).wireIn (absMeta aid).wireOut
        (absMeta aid).bypassReqs (absMeta aid).ownedBypasses (absMeta aid).guardInKeys
        (absMeta aid).postOldOutPairs (absMeta aid).depSum (absMeta aid).wireGroups
        (absMeta aid).rawOwnedBypasses (absMeta aid).reservedBypasses
        env_exec.slots A (F_abs aid) (env_exec.backs aid) ∗
      (∀ (firedKeysAll' unfiredReservedKeys' : List BackSlotKey)
          (wireKeys' : List (BackSlotKey × SymTy)) (env_exec' : SymExecEnv ctx),
        ⌜SlotMapAllFired env_exec'.slots firedKeysAll' ∧
          SlotMapDisjoint env_exec'.slots unfiredReservedKeys' ∧
          (∀ k ∈ allUnfiredReservedKeys absMeta (Ω.removeAbs aid).abs, k ∈ unfiredReservedKeys') ∧
          SlotMapExtends env_exec.slots env_exec'.slots ∧
          (∀ B ∈ (Ω.removeAbs aid).abs, ∀ k ∈ (absMeta B.id).guardKeys,
            env_exec.slots k = none → env_exec'.slots k = none) ∧
          (∀ B ∈ (Ω.removeAbs aid).abs, ∀ b ∈ (absMeta B.id).bypassReqs,
            b.DoneAt env_exec'.slots ∨
              ∃ C ∈ (Ω.removeAbs aid).abs,
                b ∈ (absMeta C.id).ownedBypasses ++ (absMeta C.id).reservedBypasses) ∧
          (∀ B ∈ (Ω.removeAbs aid).abs, env_exec'.backs B.id = env_exec.backs B.id)⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes wireKeys' env_exec'.slots -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
          firedKeysAll' unfiredReservedKeys' wireKeys' (Ω.removeAbs aid) env_exec') := by
  obtain ⟨pre, suf, habs, rfl, hne⟩ := symState_findAbs?_unique_split_dag Ω.abs hA huniq
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  irevert Hlist; rw [habs]
  have h1 := (BigSepL.bigSepL_append (PROP := IProp GF)
    (Φ := fun _ B =>
      let mt := absMeta B.id
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
        mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
        env_exec.slots B (F_abs B.id) (env_exec.backs B.id))
    (l₁ := pre ++ [A]) (l₂ := suf)).1
  iintro Hlist
  icases h1 $$ Hlist with ⟨Hpa, Hsuf⟩
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hpa with ⟨Hpre, Ha1⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Ha1 with ⟨Ha, _⟩
  isplitr; · ipureintro; rw [← habs]; exact ⟨hall, hdisj, hsub, hbyp⟩
  isplitl [Hwire]; · iexact Hwire
  isplitl [Ha]; · iexact Ha
  iintro %firedKeysAll' %unfiredReservedKeys' %wireKeys' %env_exec'
    %⟨hall', hdisj', hcov', hext, hpres, hbyp', hbacks⟩ Hwire'
  have hrem_eq : (Ω.removeAbs A.id).abs = pre ++ suf := by
    simp only [SymState.removeAbs, habs, List.filter_append, List.filter_cons, List.filter_nil,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hp : pre.filter (·.id != A.id) = pre := List.filter_eq_self.mpr fun B hB =>
      bne_iff_ne.mpr (hne B (List.mem_append_left _ hB))
    have hs : suf.filter (·.id != A.id) = suf := List.filter_eq_self.mpr fun B hB =>
      bne_iff_ne.mpr (hne B (List.mem_append_right _ hB))
    rw [hp, hs, List.append_nil]
  isplitr; · ipureintro; exact ⟨hall', hdisj', hcov', hbyp'⟩
  isplitl [Hwire']; · iexact Hwire'
  rw [hrem_eq]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hpre]
  · iapply (bigSepL_mono_mem
      (fun B => let mt := absMeta B.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots B (F_abs B.id) (env_exec.backs B.id))
      (fun B => let mt := absMeta B.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec'.slots B (F_abs B.id) (env_exec'.backs B.id))
      pre fun B hB => by
        have hm : B ∈ (Ω.removeAbs A.id).abs := by rw [hrem_eq]; exact List.mem_append_left _ hB
        rw [hbacks B hm]
        exact InterpAbsBackSpec_extends env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hext (hpres B hm))
    iexact Hpre
  · iapply (bigSepL_mono_mem
      (fun B => let mt := absMeta B.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots B (F_abs B.id) (env_exec.backs B.id))
      (fun B => let mt := absMeta B.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec'.slots B (F_abs B.id) (env_exec'.backs B.id))
      suf fun B hB => by
        have hm : B ∈ (Ω.removeAbs A.id).abs := by rw [hrem_eq]; exact List.mem_append_right _ hB
        rw [hbacks B hm]
        exact InterpAbsBackSpec_extends env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hext (hpres B hm))
    iexact Hsuf

/-- Specialized `focus_for_remove` when removing an abstraction `A` whose `firedSet` has
    fired (`firedKeysAll' ⊇ firedKeysAll ∪ (absMeta aid).firedSet`): automatically discharges
    peer bypass preservation for any surviving peer referencing `A`'s `ownedBypasses`. -/
theorem InterpAbsDag_focus_for_remove_fired
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      ⌜SlotMapAllFired env_exec.slots firedKeysAll ∧
        SlotMapDisjoint env_exec.slots unfiredReservedKeys ∧
        (∀ k ∈ allUnfiredReservedKeys absMeta Ω.abs, k ∈ unfiredReservedKeys)⌝ ∗
      WireSlotBag env ctx bridge L γt slotRes wireKeys env_exec.slots ∗
      InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        (absMeta aid).isDirect (absMeta aid).firedSet (absMeta aid).guardKeys
        (absMeta aid).cancelKeys (absMeta aid).writtenKeys
        (absMeta aid).wireIn (absMeta aid).wireOut
        (absMeta aid).bypassReqs (absMeta aid).ownedBypasses (absMeta aid).guardInKeys
        (absMeta aid).postOldOutPairs (absMeta aid).depSum (absMeta aid).wireGroups
        (absMeta aid).rawOwnedBypasses (absMeta aid).reservedBypasses
        env_exec.slots A (F_abs aid) (env_exec.backs aid) ∗
      (∀ (firedKeysAll' unfiredReservedKeys' : List BackSlotKey)
          (wireKeys' : List (BackSlotKey × SymTy)) (env_exec' : SymExecEnv ctx),
        ⌜SlotMapAllFired env_exec'.slots firedKeysAll' ∧
          SlotMapDisjoint env_exec'.slots unfiredReservedKeys' ∧
          (∀ k ∈ allUnfiredReservedKeys absMeta (Ω.removeAbs aid).abs, k ∈ unfiredReservedKeys') ∧
          (∀ b ∈ (absMeta aid).ownedBypasses ++ (absMeta aid).reservedBypasses, b.DoneAt env_exec'.slots) ∧
          SlotMapExtends env_exec.slots env_exec'.slots ∧
          (∀ B ∈ (Ω.removeAbs aid).abs, ∀ k ∈ (absMeta B.id).guardKeys,
            env_exec.slots k = none → env_exec'.slots k = none) ∧
          (∀ B ∈ (Ω.removeAbs aid).abs, env_exec'.backs B.id = env_exec.backs B.id)⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes wireKeys' env_exec'.slots -∗
        InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
          firedKeysAll' unfiredReservedKeys' wireKeys' (Ω.removeAbs aid) env_exec') := by
  obtain ⟨pre, suf, habs, rfl, hne⟩ := symState_findAbs?_unique_split_dag Ω.abs hA huniq
  refine (InterpAbsDag_focus_for_remove env ctx bridge MSpecs hA huniq).trans ?_
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hspec, Hclose⟩
  isplitr; · ipureintro; exact ⟨hall, hdisj, hsub⟩
  isplitl [Hwire]; · iexact Hwire
  isplitl [Hspec]; · iexact Hspec
  iintro %firedKeysAll' %unfiredReservedKeys' %wireKeys' %env_exec'
    %⟨hall', hdisj', hcov', hown_done, hext, hpres, hbacks⟩ Hwire'
  iapply Hclose $$ %firedKeysAll' %unfiredReservedKeys' %wireKeys' %env_exec' [] Hwire'
  · ipureintro
    refine ⟨hall', hdisj', hcov', hext, hpres, (fun B hB b hb => ?_), hbacks⟩
    have hB_orig : B ∈ Ω.abs := by
      have hrem_eq : (Ω.removeAbs A.id).abs = pre ++ suf := by
        simp only [SymState.removeAbs, habs, List.filter_append, List.filter_cons, List.filter_nil,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hp : pre.filter (·.id != A.id) = pre := List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr (hne C (List.mem_append_left _ hC))
        have hs : suf.filter (·.id != A.id) = suf := List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr (hne C (List.mem_append_right _ hC))
        rw [hp, hs, List.append_nil]
      rw [hrem_eq] at hB
      rcases List.mem_append.mp hB with hb1 | hb2
      · exact habs ▸ List.mem_append_left _ (List.mem_append_left _ hb1)
      · exact habs ▸ List.mem_append_right _ hb2
    rcases hbyp B hB_orig b hb with hd | ⟨C, hC, hbo⟩
    · exact Or.inl (BypassSig.doneAt_of_extendsOn hext.to_on hd)
    · by_cases hCA : C.id = A.id
      · rw [hCA] at hbo
        exact Or.inl (hown_done b hbo)
      · refine Or.inr ⟨C, ?_, hbo⟩
        simp only [SymState.removeAbs, List.mem_filter, bne_iff_ne]
        exact ⟨hC, hCA⟩

/-- Context congruence for `InterpAbsDag` (`L`, `Γ`, `Γ_symB`, `S`), lifting `WireSlotBag` and
    `InterpAbsBackSpec` pointwise across `Ω.abs`. -/
theorem InterpAbsDag_congr_ctx
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (hL_wire : ∀ p ∈ wireKeys, ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hL_meta_wire : ∀ A ∈ Ω.abs, ∀ p ∈ (absMeta A.id).wireIn ++ (absMeta A.id).wireOut,
      ∀ ℓ, p.1 = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_meta_wk : ∀ A ∈ Ω.abs,
      ∀ k ∈ (absMeta A.id).writtenKeys ++ (absMeta A.id).guardKeys ++
        (absMeta A.id).firedSet ++ (absMeta A.id).cancelKeys,
      ∀ ℓ, k = .loan ℓ → L₁ ℓ = L₂ ℓ)
    (hL_slots : ∀ ℓ, (env_exec.slots (.loan ℓ)).isSome = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ,
      ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', entry.valSym.containsSym σ' = true → Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hSymB_inner : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry v_in F_in,
      ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      (∀ ℓ, v_in.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ ℓ, (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ ℓ,
      (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsDag env ctx bridge MSpecs L₁ Γ₁ Γ_symB₁ S₁ γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L₂ Γ₂ Γ_symB₂ S₂ γt slotRes F_abs absMeta
        firedKeysAll unfiredReservedKeys wireKeys Ω env_exec := by
  unfold InterpAbsDag
  iintro ⟨%hp, Hwire, Hlist⟩
  isplitr; · ipureintro; exact hp
  isplitl [Hwire]
  · iapply (WireSlotBag_congr_loan env ctx bridge γt slotRes wireKeys env_exec.slots hL_wire).mp
    iexact Hwire
  · iapply (bigSepL_mono_mem _ _ Ω.abs fun A hA =>
      InterpAbsBackSpec_congr_ctx env ctx bridge γt slotRes MSpecs
        (hL A hA) (hL_meta_wire A hA) (hL_meta_wk A hA) hL_slots
        (hΓ A hA) (hΓ_symB A hA) (hSymB_ext A hA) (hSymB_inner A hA) (hS A hA))
    iexact Hlist

/-- Whole-DAG `substLoan ℓ_new ℓ_old` theorem (`M56`): transforms `InterpAbsDag` along
    `Ω.substLoan ℓ_new ℓ_old`, `env_exec.renameLoanKey ℓ_new ℓ_old`, and `L'`, using
    `env_exec.slots.renameLoan ℓ_new ℓ_old = env_exec.slots.swapLoan ℓ_new ℓ_old` at fresh `ℓ_new`. -/
theorem InterpAbsDag_substLoan_rename
    {L L' : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc}
    {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {F_abs : AbsId → List AbsEntryFrac}
    {absMeta : AbsId → AbsDagMeta}
    {firedKeysAll unfiredReservedKeys : List BackSlotKey}
    {wireKeys : List (BackSlotKey × SymTy)}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    (ℓ_new ℓ_old : LLBC.Loan) (hne : ℓ_new ≠ ℓ_old)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh_Ω : Ω.LoanFresh ℓ_new)
    (hfresh_wire : ∀ p ∈ wireKeys, p.1 ≠ .loan ℓ_new ∧ ∀ r, p.1 ≠ .loanInner ℓ_new r)
    (hfresh_fired : ∀ k ∈ firedKeysAll, k ≠ .loan ℓ_new ∧ ∀ r, k ≠ .loanInner ℓ_new r)
    (hfresh_unfired : ∀ k ∈ unfiredReservedKeys, k ≠ .loan ℓ_new ∧ ∀ r, k ≠ .loanInner ℓ_new r)
    (hfresh_slots : env_exec.slots (.loan ℓ_new) = none ∧ ∀ r, env_exec.slots (.loanInner ℓ_new r) = none)
    (hfresh_meta : ∀ A ∈ Ω.abs,
      (∀ p ∈ (absMeta A.id).wireIn ++ (absMeta A.id).wireOut, p.1 ≠ .loan ℓ_new) ∧
      (∀ k ∈ (absMeta A.id).writtenKeys ++ (absMeta A.id).guardKeys ++
        (absMeta A.id).firedSet ++ (absMeta A.id).cancelKeys, k ≠ .loan ℓ_new))
    (hfresh_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry,
      ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false)
    (hfresh_symB_in : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry v_in F_in,
      ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
      entry.innerSnap? = some (v_in, F_in) → v_in.containsLoan ℓ_new = false) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    let F_abs' : AbsId → List AbsEntryFrac := fun id => (F_abs id).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
    let absMeta' : AbsId → AbsDagMeta := fun id => (absMeta id).swapLoan ℓ_new ℓ_old
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt slotRes' F_abs' absMeta'
        (firedKeysAll.map (swapSlotKey ℓ_new ℓ_old))
        (unfiredReservedKeys.map (swapSlotKey ℓ_new ℓ_old))
        (wireKeys.map (swapSlotPair ℓ_new ℓ_old))
        (Ω.substLoan ℓ_new ℓ_old) (env_exec.renameLoanKey ℓ_new ℓ_old) := by
  intro slotRes' F_abs' absMeta'
  have hslots_eq : (env_exec.renameLoanKey ℓ_new ℓ_old).slots =
      env_exec.slots.swapLoan ℓ_new ℓ_old :=
    slotValMap_renameLoan_eq_swapLoan env_exec.slots hfresh_slots.1 hfresh_slots.2
  unfold InterpAbsDag
  iintro ⟨%⟨hall, hdisj, hsub, hbyp⟩, Hwire, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨(fun k hk => ?_), (fun k hk => ?_), (fun k hk => ?_), (fun A hA b hb => ?_)⟩
    · rw [List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      have hf := hfresh_fired k₀ hk₀
      dsimp only [SymExecEnv.renameLoanKey]
      rw [slotValMap_renameLoan_apply hne env_exec.slots k₀ hf.1 hf.2]; exact hall k₀ hk₀
    · rw [List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, rfl⟩
      have hf := hfresh_unfired k₀ hk₀
      dsimp only [SymExecEnv.renameLoanKey]
      rw [slotValMap_renameLoan_apply hne env_exec.slots k₀ hf.1 hf.2]; exact hdisj k₀ hk₀
    · simp only [allUnfiredReservedKeys, SymState.substLoan, List.flatMap_map, List.mem_flatMap] at hk
      rcases hk with ⟨A, hA, hkA⟩
      simp only [RegionAbs.substLoan_id, absMeta', AbsDagMeta.swapLoan, List.mem_append, List.mem_map] at hkA
      rw [List.mem_map]
      rcases hkA with ⟨k₀, hk₀, rfl⟩ | ⟨k₀, hk₀, rfl⟩
      · exact ⟨k₀, hsub k₀ (List.mem_flatMap.mpr ⟨A, hA, List.mem_append_left _ hk₀⟩), rfl⟩
      · exact ⟨k₀, hsub k₀ (List.mem_flatMap.mpr ⟨A, hA, List.mem_append_right _ hk₀⟩), rfl⟩
    · simp only [SymState.substLoan, List.mem_map] at hA
      rcases hA with ⟨A₀, hA₀, rfl⟩
      simp only [RegionAbs.substLoan_id, absMeta', AbsDagMeta.swapLoan, List.mem_map] at hb
      rcases hb with ⟨b₀, hb₀, rfl⟩
      rcases hbyp A₀ hA₀ b₀ hb₀ with hd | ⟨B, hB, hbo⟩
      · left; rw [hslots_eq]
        exact (doneAt_swapLoan_iff ℓ_new ℓ_old _ b₀).mpr
          (by simpa only [slotValMap_swapLoan_involutive] using hd)
      · right; refine ⟨B.substLoan ℓ_new ℓ_old,
          by simp only [SymState.substLoan]; exact List.mem_map.mpr ⟨B, hB, rfl⟩,
          by simp only [RegionAbs.substLoan_id, absMeta', AbsDagMeta.swapLoan, ← List.map_append]
             exact List.mem_map.mpr ⟨b₀, hbo, rfl⟩⟩
  isplitl [Hwire]
  · dsimp only [SymExecEnv.renameLoanKey]
    iapply (wireSlotBag_swapLoan_rename env ctx bridge γt hne hL_new hL_ne env_exec.slots wireKeys hfresh_wire)
    iexact Hwire
  · simp only [SymState.substLoan]
    iapply (bigSepL_map_const (RegionAbs.substLoan ℓ_new ℓ_old)
      (fun B => let mt := absMeta' B.id
        InterpAbsBackSpec env ctx bridge L' Γ Γ_symB S γt slotRes' MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          (env_exec.renameLoanKey ℓ_new ℓ_old).slots B (F_abs' B.id)
          ((env_exec.renameLoanKey ℓ_new ℓ_old).backs B.id)) Ω.abs)
    iapply (bigSepL_mono_mem
      (fun A => let mt := absMeta A.id
        InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          env_exec.slots A (F_abs A.id) (env_exec.backs A.id))
      (fun A => let mt := absMeta' (A.substLoan ℓ_new ℓ_old).id
        InterpAbsBackSpec env ctx bridge L' Γ Γ_symB S γt slotRes' MSpecs
          mt.isDirect mt.firedSet mt.guardKeys mt.cancelKeys mt.writtenKeys
          mt.wireIn mt.wireOut mt.bypassReqs mt.ownedBypasses mt.guardInKeys mt.postOldOutPairs
        mt.depSum mt.wireGroups mt.rawOwnedBypasses mt.reservedBypasses
          (env_exec.renameLoanKey ℓ_new ℓ_old).slots
          (A.substLoan ℓ_new ℓ_old) (F_abs' (A.substLoan ℓ_new ℓ_old).id)
          ((env_exec.renameLoanKey ℓ_new ℓ_old).backs (A.substLoan ℓ_new ℓ_old).id))
      Ω.abs fun A hA => by
        have hfr_A : ∀ e ∈ A.entries, e.containsLoan ℓ_new = false := fun e he => by
          cases hc : e.containsLoan ℓ_new with
          | false => rfl
          | true => exact False.elim (hfresh_Ω (Or.inr (Or.inr (Or.inr
              ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩))))
        have hm := hfresh_meta A hA
        have hsl : (env_exec.renameLoanKey ℓ_new ℓ_old).slots =
            env_exec.slots.swapLoan ℓ_new ℓ_old := hslots_eq
        simp only [RegionAbs.substLoan_id, absMeta', F_abs', AbsDagMeta.swapLoan]
        rw [hsl]
        exact InterpAbsBackSpec_swapLoan env ctx bridge MSpecs ℓ_new ℓ_old hL_new hL_ne
          hfr_A (hfresh_symB A hA) (hfresh_symB_in A hA) hm.1 hm.2 hfresh_slots.1)
    iexact Hlist

end AbsDagSection

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private example :
    (default : AbsDagMeta).swapLoan 0 1 = default := rfl

private example
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta) (env_exec : SymExecEnv ctx) :
    ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
        [] [] [] SymState.empty env_exec :=
  InterpAbsDag_empty env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
    SymState.empty env_exec rfl

private example
    (L L' : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap ctx GF) (F_abs : AbsId → List AbsEntryFrac)
    (absMeta : AbsId → AbsDagMeta)
    (firedKeysAll unfiredReservedKeys : List BackSlotKey)
    (wireKeys : List (BackSlotKey × SymTy))
    (Ω : SymState) (env_exec : SymExecEnv ctx)
    (hne : (7 : LLBC.Loan) ≠ 3)
    (hL_new : L' 7 = L 3) (hL_ne : ∀ ℓ, ℓ ≠ 7 → L' ℓ = L ℓ)
    (hfresh_Ω : Ω.LoanFresh 7)
    (hfresh_wire : ∀ p ∈ wireKeys, p.1 ≠ .loan 7 ∧ ∀ r, p.1 ≠ .loanInner 7 r)
    (hfresh_fired : ∀ k ∈ firedKeysAll, k ≠ .loan 7 ∧ ∀ r, k ≠ .loanInner 7 r)
    (hfresh_unfired : ∀ k ∈ unfiredReservedKeys, k ≠ .loan 7 ∧ ∀ r, k ≠ .loanInner 7 r)
    (hfresh_slots : env_exec.slots (.loan 7) = none ∧ ∀ r, env_exec.slots (.loanInner 7 r) = none)
    (hfresh_meta : ∀ A ∈ Ω.abs,
      (∀ p ∈ (absMeta A.id).wireIn ++ (absMeta A.id).wireOut, p.1 ≠ .loan 7) ∧
      (∀ k ∈ (absMeta A.id).writtenKeys ++ (absMeta A.id).guardKeys ++
        (absMeta A.id).firedSet ++ (absMeta A.id).cancelKeys, k ≠ .loan 7))
    (hfresh_symB : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry,
      ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan 7 = false)
    (hfresh_symB_in : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, ∀ σ entry v_in F_in,
      ovsAbsEntryContainsSymB e σ = true → Γ_symB.get? σ = some entry →
      entry.innerSnap? = some (v_in, F_in) → v_in.containsLoan 7 = false) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes F_abs absMeta
      firedKeysAll unfiredReservedKeys wireKeys Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L' Γ Γ_symB S γt
        (fun k τ a => slotRes (swapSlotKey 7 3 k) τ a)
        (fun id => (F_abs id).map (AbsEntryFrac.substLoan 7 3))
        (fun id => (absMeta id).swapLoan 7 3)
        (firedKeysAll.map (swapSlotKey 7 3))
        (unfiredReservedKeys.map (swapSlotKey 7 3))
        (wireKeys.map (swapSlotPair 7 3))
        (Ω.substLoan 7 3) (env_exec.renameLoanKey 7 3) :=
  InterpAbsDag_substLoan_rename env ctx bridge MSpecs 7 3 hne hL_new hL_ne hfresh_Ω
    hfresh_wire hfresh_fired hfresh_unfired hfresh_slots hfresh_meta hfresh_symB hfresh_symB_in

end SilentCanaries

end InterpAbsBackAndDag

end Aeneas.IrisWP
