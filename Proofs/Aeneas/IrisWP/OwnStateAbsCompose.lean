/-
  Wave-3A Backward-Closure Tree Composition & Wrapper Combinators
  (`Aeneas.IrisWP.OwnStateAbsCompose`, Stage B1 companion to `OwnStateAbsCombinators`).

  - **Section 0**: Pure key helpers, `InterpAbsBackSpecWf` (synced to `InterpAbsBackSpec` in
      `OwnStateBackDag.lean`), `.to_spec`, `.of_init`, `.of_direct`, and `InterpAbsBackSpecWf_extends`.
  - **Section 1**: `composeBacks`, `InterpAbsBackSpecWf_compose` (`BackTreePlan.compose_rlr`),
      `InterpAbsBackSpecWf_compose_rl`, `InterpAbsBackSpecWf_compose_lr`, and
      `InterpAbsBackSpecWf_compose_disjoint` (`edge₁ = []`, `edge₂ = []`, multi-group `wg₁ ++ wg₂`).
  - **Section 2**: Wrapper combinators `InterpAbsBackSpecWf_preWrap`,
      `InterpAbsBackSpecWf_postWrap`, and `InterpAbsBackSpecWf_scopedPreWrap`.
  - **Section 3**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackDag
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

section AbsComposeAndWrappers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 0: Pure Key Helpers, `InterpAbsBackSpecWf`, & Lift Lemmas -/

section PureKeyAndWfHelpers

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_of_count_le_pos {α : Type} [DecidableEq α] {xs ys : List α}
    (hle : ∀ q, xs.count q ≤ ys.count q) {p : α} (hp : p ∈ xs) : p ∈ ys :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hle p))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem nodup_fst_unique_pair {α β : Type} {l : List (α × β)}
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
private theorem nodup_fst_of_count_le {α β : Type} [DecidableEq α] [DecidableEq β]
    {sub sup : List (α × β)} (hnd : (sup.map Prod.fst).Nodup)
    (hle : ∀ q, sub.count q ≤ sup.count q) : (sub.map Prod.fst).Nodup := by
  induction sub with
  | nil => exact .nil
  | cons x xs ih =>
    have hx_sup : x ∈ sup := mem_of_count_le_pos hle (.head _)
    have hle_tl : ∀ q, xs.count q ≤ sup.count q := fun q => by
      have h := hle q; simp only [List.count_cons] at h; omega
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hle_tl⟩
    rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩
    by_cases hxy : x = y
    · subst hxy
      have h2 : 2 ≤ (x :: xs).count x := by
        have hp := List.count_pos_iff.mpr hy
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
      have hc := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd) x
      have hl := hle x
      omega
    · have hy_sup : y ∈ sup := mem_of_count_le_pos hle_tl hy
      exact hxy (nodup_fst_unique_pair hnd hx_sup hy_sup hyx.symm)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oac_removeSlotKeys?_mem_of_not_mem {p : BackSlotKey × SymTy}
    {rem need ext : List (BackSlotKey × SymTy)}
    (h : removeSlotKeys? rem need = some ext) (hp : p ∈ need) (hnot : p ∉ rem) : p ∈ ext := by
  have hc := removeSlotKeys?_count h p
  have hr0 : rem.count p = 0 := List.count_eq_zero.mpr hnot
  have hp0 := List.count_pos_iff.mpr hp
  exact List.count_pos_iff.mp (by omega)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem oac_firedSet_sub_writtenKeys {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.firedSet → k ∈ t.writtenKeys
  | .leaf _, _, hk => List.mem_append_left _ (List.mem_append_right _ hk)
  | .compose t₁ t₂, _, hk | .seq t₁ t₂, _, hk => by
    simp only [BackTree.firedSet, BackTree.writtenKeys, List.mem_append] at hk ⊢
    exact hk.imp (oac_firedSet_sub_writtenKeys t₁) (oac_firedSet_sub_writtenKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.firedSet, BackTree.writtenKeys, List.mem_append] at hk ⊢
    rcases hk with h1 | h2
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inr (oac_firedSet_sub_writtenKeys t h2)
  | .postWrap t _ _ _ _ _, _, hk =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (oac_firedSet_sub_writtenKeys t hk))))
  | .scopedPreWrap _ _ t, _, hk => oac_firedSet_sub_writtenKeys t hk
  | .bypass _ _ _, _, hk => by cases hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bwdCoerce_fwdCoerce_of_nodup {cs : List (BackSlotKey × SymTy × SymTy)}
    (hnd : (cs.map Prod.fst).Nodup) {p : BackSlotKey × SymTy}
    {c : BackSlotKey × SymTy × SymTy} (hc : c ∈ cs)
    (hfc : cs.find? (fun c' => (p.1 == c'.1) && (p.2 == c'.2.1)) = some c) :
    bwdCoerce cs (c.1, c.2.2) = p := by
  have hcf := List.find?_some hfc
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  unfold bwdCoerce
  cases hfb : cs.find? (fun c' => (c.1 == c'.1) && (c.2.2 == c'.2.2)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfb c hc
    simp at hnone
  | some c' =>
    have hcf' := List.find?_some hfb
    have hm' := List.mem_of_find?_eq_some hfb
    simp only [Bool.and_eq_true, beq_iff_eq] at hcf'
    have heqc := nodup_map_fst_eq hnd hc hm' hcf'.1
    subst heqc
    exact Prod.ext hcf.1.symm hcf.2.symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backDepSummary_compose_sound {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {t₁ t₂ : BackTree ctx GF}
    {remSelf s₁ edge₁ s₂ edge₂ : List (BackSlotKey × SymTy)}
    {nt₁ nt₂ ot₁ ot₂ : BackKeyTree} {ds₁ ds₂ : BackDepSummary}
    {out₁ out₂ outMerged : List (BackSlotKey × SymTy)}
    (hdep₁ : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ out₁) → ds₁.allows blocked readyOut →
      BackTreeUnblockedOut t₁ s₁ nt₁ ot₁ blocked readyOut)
    (hdep₂ : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ out₂) → ds₂.allows blocked readyOut →
      BackTreeUnblockedOut t₂ s₂ nt₂ ot₂ blocked readyOut)
    (hrem : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
    (hs1o : ∀ q, edge₂.count q + s₁.count q ≤ ot₁.flatten.count q)
    (hs2o : ∀ q, edge₁.count q + s₂.count q ≤ ot₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ nt₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ nt₁.flatten)
    (ho12 : ∀ p ∈ ot₁.flatten, p ∉ ot₂.flatten)
    (he2_sub : ∀ q ∈ edge₂, q ∈ out₁)
    (ho1_sub : ∀ q ∈ out₁, q ∈ ot₁.flatten)
    (ho2_sub : ∀ q ∈ out₂, q ∈ ot₂.flatten)
    (hout_m : ∀ q ∈ outMerged, q ∈ out₁ ∨ q ∈ out₂)
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (hr : ∀ q ∈ readyOut, q ∈ outMerged)
    (hall : (BackDepSummary.compose ds₁ ds₂ out₁ out₂ edge₁ edge₂).allows blocked readyOut) :
    BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose nt₁ nt₂) (.compose ot₁ ot₂)
      blocked readyOut := by
  rcases hall with rfl | hdisj
  · refine .mono_ready (fun q hq => ?_) .empty_blocked
    simp only [BackKeyTree.flatten, List.mem_append]
    exact (hout_m q (hr q hq)).imp (ho1_sub q) (ho2_sub q)
  · refine BackTreeUnblockedOut.of_forall_singleton fun q hq => ?_
    obtain ⟨hnp, hnd⟩ := hdisj q hq
    rcases hout_m q (hr q hq) with hq1 | hq2
    · refine .compose_left hrem hs1o hs2o hni2 hni1 ho12
        (hdep₁ (edge₁ ++ blocked) [q] (fun r hr0 => by simp at hr0; subst hr0; exact hq1) (Or.inr fun r hr0 => ?_))
      simp only [List.mem_singleton] at hr0; subst hr0
      refine ⟨fun hc => hnp (by simp [BackDepSummary.compose, hc]), fun p hp hdm => ?_⟩
      rcases List.mem_append.mp hp with hpe | hpb
      · exact hnp (by
          simp only [BackDepSummary.compose, List.mem_append, List.mem_filter, List.any_eq_true,
            List.contains_iff_mem]
          exact Or.inl (Or.inr ⟨hq1, p, hpe, hdm⟩))
      · exact hnd p hpb (by simp [BackDepSummary.compose, hdm])
    · refine .compose_right hrem hs1o hs2o hni2 hni1 ho12
        (hdep₁ (edge₁ ++ blocked) edge₂ he2_sub (Or.inr fun e₂ he2 => ?_))
        (hdep₂ blocked [q] (fun r hr0 => by simp at hr0; subst hr0; exact hq2) (Or.inr fun r hr0 => ?_))
      · have hif : ¬ (edge₂.any (fun e₂ => ds₁.pass3Out.contains e₂ ||
            edge₁.any (fun e₁ => ds₁.depPairs.contains (e₁, e₂))) = true) := by
          intro hcond
          exact hnp (by
            simp only [BackDepSummary.compose, List.mem_append, hcond, ↓reduceIte]
            exact Or.inr hq2)
        simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem,
          not_exists, not_and, not_or] at hif
        refine ⟨(hif e₂ he2).1, fun p hp hdm => ?_⟩
        rcases List.mem_append.mp hp with hpe1 | hpb
        · exact (hif e₂ he2).2 p hpe1 hdm
        · exact hnd p hpb (by
            simp only [BackDepSummary.compose, List.mem_append, List.mem_flatMap,
              List.mem_filter, List.mem_map, List.contains_iff_mem]
            exact Or.inr ⟨(p, e₂), ⟨hdm, he2⟩, q, hq2, rfl⟩)
      · simp only [List.mem_singleton] at hr0; subst hr0
        exact ⟨fun hc => hnp (by simp [BackDepSummary.compose, hc]),
          fun p hp hdm => hnd p hp (by simp [BackDepSummary.compose, hdm])⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backDepSummary_preWrap_sound {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {preNewIn preOldIn : List (BackSlotKey × SymTy)} {preFired preInternal : List BackSlotKey}
    {t : BackTree ctx GF} {cancel : List (BackSlotKey × SymTy)}
    {n_ext n_t o_t : BackKeyTree} {ds : BackDepSummary}
    {outKeys : List (BackSlotKey × SymTy)}
    (hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ outKeys) → ds.allows blocked readyOut →
      BackTreeUnblockedOut t cancel n_t o_t blocked readyOut)
    (ho_sub : ∀ q ∈ outKeys, q ∈ o_t.flatten)
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (hr : ∀ q ∈ readyOut, q ∈ outKeys)
    (hall : (ds.preWrap preNewIn outKeys).allows blocked readyOut) :
    BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t) cancel
      (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked readyOut := by
  rcases hall with rfl | hdisj
  · exact .mono_ready (fun q hq => by simpa [BackKeyTree.flatten] using ho_sub q (hr q hq)) .empty_blocked
  · cases readyOut with
    | nil => exact .nil
    | cons q₀ qs =>
      refine .preWrapFalse (fun p hp hpnew => ?_) (hdep blocked (q₀ :: qs) hr (Or.inr fun q hq => ?_))
      · exact (hdisj q₀ (.head _)).2 p hp (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨p, hpnew, List.mem_map.mpr ⟨q₀, hr q₀ (.head _), rfl⟩⟩))
      · obtain ⟨hnp, hnd⟩ := hdisj q hq
        exact ⟨hnp, fun p hp hdm => hnd p hp (List.mem_append_left _ hdm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backDepSummary_postWrap_sound {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {t : BackTree ctx GF} {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {postOldOut postNewOut : List (BackSlotKey × SymTy)}
    {postOverwrite postInternal : List BackSlotKey}
    {cancel : List (BackSlotKey × SymTy)} {n_t o_ext o_t : BackKeyTree} {ds : BackDepSummary}
    {outKeys outKeys' : List (BackSlotKey × SymTy)}
    (hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ outKeys) → ds.allows blocked readyOut →
      BackTreeUnblockedOut t cancel n_t o_t blocked readyOut)
    (hold_out : ∀ q, postOldOut.count q ≤ outKeys.count q)
    (hoext_new : ∀ q ∈ postNewOut, q ∈ o_ext.flatten)
    (hoext_sub : ∀ q ∈ outKeys', q ∈ o_ext.flatten)
    (hout'_sub : ∀ q ∈ outKeys', q ∈ postNewOut ∨ (q ∈ outKeys ∧ q ∉ postOldOut))
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (hr : ∀ q ∈ readyOut, q ∈ outKeys')
    (hall : (ds.postWrap postOldOut postNewOut).allows blocked readyOut) :
    BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
      cancel (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked readyOut := by
  rcases hall with rfl | hdisj
  · exact .mono_ready (fun q hq => hoext_sub q (hr q hq)) .empty_blocked
  · refine BackTreeUnblockedOut.of_forall_singleton fun q hq => ?_
    obtain ⟨hnp, hnd⟩ := hdisj q hq
    simp only [BackDepSummary.postWrap, List.mem_append, List.mem_filter, List.mem_flatMap,
      List.mem_map, not_or] at hnp hnd
    rcases hout'_sub q (hr q hq) with hnew | ⟨hq_out, hq_nold⟩
    · refine .mono_ready (fun r hr0 => by simp at hr0; subst hr0; exact hnew)
        (.postWrapFalse_conv hoext_new
          (hdep blocked postOldOut (fun p hp => mem_of_count_le_pos hold_out hp) (Or.inr fun p hp => ?_)))
      refine ⟨fun hp3 => ?_, fun b hb hdm => ?_⟩
      · have hany : postOldOut.any (ds.pass3Out.contains ·) = true :=
          List.any_eq_true.mpr ⟨p, hp, List.contains_iff_mem.mpr hp3⟩
        have hmem := hnp.2
        simp only [hany, ↓reduceIte] at hmem
        exact hmem hnew
      · exact (hnd b hb).2 ⟨(b, p), ⟨hdm, List.contains_iff_mem.mpr hp⟩, q, hnew, rfl⟩
    · refine .postWrapFalse (fun r hr0 => by rcases List.mem_singleton.mp hr0 with rfl; exact hq_nold)
        (fun r hr0 => by rcases List.mem_singleton.mp hr0 with rfl; exact hoext_sub r (hr r hq))
        (hdep blocked [q] (fun r hr0 => by rcases List.mem_singleton.mp hr0 with rfl; exact hq_out) (Or.inr fun r hr0 => ?_))
      rcases List.mem_singleton.mp hr0 with rfl
      exact ⟨hnp.1, fun b hb hdm => (hnd b hb).1 hdm⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem backDepSummary_scopedPreWrap_sound {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd}
    {wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {coercions : List (BackSlotKey × SymTy × SymTy)} {t : BackTree ctx GF}
    {cancel : List (BackSlotKey × SymTy)} {n_ext n_t o_t : BackKeyTree} {ds : BackDepSummary}
    {outKeys : List (BackSlotKey × SymTy)}
    (hnd_c : (coercions.map Prod.fst).Nodup)
    (hdep : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ outKeys) → ds.allows blocked readyOut →
      BackTreeUnblockedOut t cancel n_t o_t blocked readyOut)
    {blocked readyOut : List (BackSlotKey × SymTy)}
    (hr : ∀ q ∈ readyOut, q ∈ outKeys)
    (hall : (ds.scopedPreWrap coercions).allows blocked readyOut) :
    BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t) cancel
      (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked readyOut := by
  refine .scopedPreWrap (hdep (blocked.map (fwdCoerce coercions)) readyOut hr ?_)
  rcases hall with rfl | hdisj
  · exact Or.inl rfl
  · refine Or.inr fun q hq => ?_
    obtain ⟨hnp, hnd⟩ := hdisj q hq
    refine ⟨hnp, fun pf hpf hdm => ?_⟩
    rw [List.mem_map] at hpf; rcases hpf with ⟨p, hp, rfl⟩
    unfold fwdCoerce at hdm
    cases hfc : coercions.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) with
    | none =>
      rw [hfc] at hdm
      exact hnd p hp (by
        simp only [BackDepSummary.scopedPreWrap, List.mem_flatMap]
        exact ⟨(p, q), hdm, .head _⟩)
    | some c =>
      rw [hfc] at hdm
      have hbwd := bwdCoerce_fwdCoerce_of_nodup hnd_c (List.mem_of_find?_eq_some hfc) hfc
      exact hnd p hp (by
        simp only [BackDepSummary.scopedPreWrap, List.mem_flatMap]
        exact ⟨((c.1, c.2.2), q), hdm, List.mem_cons_of_mem _ (by simp [hbwd])⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem partitionable_of_cleanSingle_canon {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (m : SlotValMap ctx) (t : BackTree ctx GF)
    (ext : List (BackSlotKey × SymTy)) (hc : t.CleanWF) :
    t.Partitionable m ext (if ext.length ≤ 1 then [] else [ext]) :=
  BackTree.Partitionable.of_cleanSingle m t ext _ hc (by
    by_cases hlen1 : ext.length ≤ 1
    · exact Or.inl hlen1
    · exact Or.inr ⟨ext, ite_eq_right (fun h => False.elim (hlen1 h)) ▸ .head _, fun _ h => h⟩)

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Unified well-formed backward-closure specification: aliases `InterpAbsBackSpec` in
    `OwnStateBackDag.lean` directly. -/
noncomputable abbrev InterpAbsBackSpecWf (isDirect : Bool)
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

theorem InterpAbsBackSpecWf.to_spec {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wireGroups : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A : RegionAbs} {fs : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)} :
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back ⊢@{IProp GF}
    InterpAbsBackSpec env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m A fs back :=
  .rfl

theorem InterpAbsBackSpecWf.of_init {isDirect : Bool}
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
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect t.firedSet t.guardKeys (cancel.map Prod.fst) t.writtenKeys
      wireIn wireOut t.bypassReqs t.ownedBypasses t.guardInKeys t.postOldOutPairs depSum wireGroups
      t.rawOwnedBypasses [] m A fs t.fn :=
  InterpAbsBackSpec.of_init env ctx bridge L Γ Γ_symB S γt slotRes MSpecs t need cancel extIn
    wireIn wireOut depSum wireGroups hguard hlen hrm hext_cnt hplan hni hnd hco hcnt hnd_out hout_ni
    hdep hpart hzero_lf

theorem InterpAbsBackSpecWf.of_direct {firedSet internalKeys : List BackSlotKey}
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
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      true firedSet firedSet [] (internalKeys ++ firedSet ++ (absOutKeys A ++ wireOut).map Prod.fst)
      wireIn wireOut [] [] [] []
      (BackDepSummary.forLeaf (absInKeys A ++ wireIn) (absOutKeys A ++ wireOut))
      (if (absInKeys A ++ wireIn).length ≤ 1 then [] else [absInKeys A ++ wireIn]) [] [] m A fs back :=
  InterpAbsBackSpec.of_direct env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    absHeld hfs_or_in hdisj_m hlen hnd_out hout_ni hout_fired hpure hidem hint_nil

theorem InterpAbsBackSpecWf_extends {isDirect : Bool}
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
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m₁ A fs back ⊢@{IProp GF}
      InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
        isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
        guardInKeys postOldOutPairs depSum wireGroups rawOwnedBypasses reservedBypasses m₂ A fs back :=
  InterpAbsBackSpec_extends env ctx bridge L Γ Γ_symB S γt slotRes MSpecs hext hnone

end PureKeyAndWfHelpers

/-! ## Section 1: `composeBacks` Combinators (`compose`, `compose_rl`, `compose_lr`, `compose_disjoint`) -/

section ComposeCombinators

variable {krate : Crate} {fd : FunDecl}

/-- Symmetric 3-step composition `b₁; b₂; b₁` matching `BackTree.fn (.compose t₁ t₂)`. -/
def composeBacks {ctx : PolyTyCtx Eff krate fd}
    (b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) :
    SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
  fun m => do let m₁ ← b₁ m; let m₂ ← b₂ m₁; b₁ m₂

variable (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private theorem InterpAbsBackSpecWf_compose_core {isDirect : Bool}
    {fired₁ guard₁ cancelKeys₁ written₁ fired₂ guard₂ cancelKeys₂ written₂ : List BackSlotKey}
    {wireIn₁ wireOut₁ wireIn₂ wireOut₂ wireIn' wireOut' : List (BackSlotKey × SymTy)}
    {edge₁ edge₂ : List (BackSlotKey × SymTy)}
    {bypassReqs₁ owned₁ bypassReqs₂ owned₂ : List BypassSig}
    {guardIn₁ guardIn₂ : List BackSlotKey}
    {postOld₁ postOld₂ : List (BackSlotKey × SymTy)}
    {depSum₁ depSum₂ : BackDepSummary}
    {wg₁ wg₂ wg_out : List (List (BackSlotKey × SymTy))}
    {rawOwned₁ reserved₁ rawOwned₂ reserved₂ : List BypassSig}
    {m : SlotValMap ctx} {A₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_merged : List AbsEntryFrac}
    {b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hg21 : ∀ k ∈ guard₂, m k = none → k ∉ written₁)
    (hg12 : ∀ k ∈ guard₁, m k = none → k ∉ written₂)
    (hw12 : ∀ k ∈ written₁, k ∉ written₂)
    (hbp21 : ∀ b ∈ bypassReqs₂, b.DoneAt m ∨ b ∈ owned₁ ∨ b ∈ rawOwned₁ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₁)
    (hbp12 : ∀ b ∈ bypassReqs₁, b.DoneAt m ∨ b ∈ owned₂ ∨ b ∈ rawOwned₂ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₂)
    (hc1_in2 : ∀ k ∈ cancelKeys₁, ∀ p ∈ absInKeys A₂ ++ wireIn₂, k ≠ p.1)
    (hc2_in1 : ∀ k ∈ cancelKeys₂, ∀ p ∈ absInKeys A₁ ++ wireIn₁, k ≠ p.1)
    (he1_in : ∀ q, edge₁.count q ≤ (absInKeys A₁ ++ wireIn₁).count q)
    (he2_in : ∀ q, edge₂.count q ≤ (absInKeys A₂ ++ wireIn₂).count q)
    (he1_out : ∀ q, edge₁.count q ≤ (absOutKeys A₂ ++ wireOut₂).count q)
    (he2_out : ∀ q, edge₂.count q ≤ (absOutKeys A₁ ++ wireOut₁).count q)
    (he1_not_in2 : ∀ p ∈ edge₁, p ∉ absInKeys A₂ ++ wireIn₂)
    (he2_not_in1 : ∀ p ∈ edge₂, p ∉ absInKeys A₁ ++ wireIn₁)
    (hin_merged : ∀ q, (edge₁ ++ edge₂).count q + (absInKeys A_merged ++ wireIn').count q =
      (absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂).count q)
    (hout_merged : ∀ q, (edge₁ ++ edge₂).count q + (absOutKeys A_merged ++ wireOut').count q =
      (absOutKeys A₁ ++ wireOut₁ ++ absOutKeys A₂ ++ wireOut₂).count q)
    (hlen_m : A_merged.entries.length = fs_merged.length)
    (hunblocked : depSum₁.allows edge₁ edge₂)
    (hpart_mk : ∀ (t₁ t₂ : BackTree ctx GF) (c₁ c₂ : List (BackSlotKey × SymTy)),
      c₁.map Prod.fst = cancelKeys₁ →
      c₂.map Prod.fst = cancelKeys₂ →
      (∀ k ∈ t₁.guardKeys, (m k).isSome = true ∨ k ∈ guard₁) →
      (∀ k ∈ t₂.guardKeys, (m k).isSome = true ∨ k ∈ guard₂) →
      (∀ k ∈ t₁.writtenKeys, k ∈ written₁) →
      (∀ k ∈ t₂.writtenKeys, k ∈ written₂) →
      (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ bypassReqs₁) →
      (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ bypassReqs₂) →
      (∀ b ∈ owned₁, b ∈ t₁.ownedBypasses) →
      (∀ b ∈ owned₂, b ∈ t₂.ownedBypasses) →
      (∀ b ∈ t₁.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, (m k).isSome = true ∨
        k ∈ guard₁ ++ written₁ ++ cancelKeys₁ ++ (absInKeys A₁ ++ wireIn₁).map Prod.fst) →
      (∀ b ∈ t₂.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, (m k).isSome = true ∨
        k ∈ guard₂ ++ written₂ ++ cancelKeys₂ ++ (absInKeys A₂ ++ wireIn₂).map Prod.fst) →
      (∀ k ∈ t₁.zeroFiredLeafInKeys,
        (m k = none ∧ k ∈ t₁.internalKeys ∧ k ∈ guard₁) ∨
          k ∈ cancelKeys₁ ++ (absInKeys A₁ ++ wireIn₁).map Prod.fst) →
      (∀ k ∈ t₂.zeroFiredLeafInKeys,
        (m k = none ∧ k ∈ t₂.internalKeys ∧ k ∈ guard₂) ∨
          k ∈ cancelKeys₂ ++ (absInKeys A₂ ++ wireIn₂).map Prod.fst) →
      (∀ p ∈ c₁, p ∈ t₁.allOutKeys) →
      (∀ p ∈ c₂, p ∈ t₂.allOutKeys) →
      t₁.Partitionable m (absInKeys A₁ ++ wireIn₁) wg₁ →
      t₂.Partitionable m (absInKeys A₂ ++ wireIn₂) wg₂ →
      (t₁.compose t₂).Partitionable m (absInKeys A_merged ++ wireIn') wg_out) :
    let bypassReqs' := (bypassReqs₁.filter fun b => !owned₂.contains b) ++
      (bypassReqs₂.filter fun b => !owned₁.contains b)
    let owned' := (owned₁.filter fun b => b.guardKeys.all (!written₂.contains ·)) ++
      (owned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let rawOwned' := (rawOwned₁.filter fun b => b.doneKeys.all (!written₂.contains ·)) ++
      (rawOwned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let reserved' := reserved₁ ++ reserved₂
    let depSum' := BackDepSummary.compose depSum₁ depSum₂
      (absOutKeys A₁ ++ wireOut₁) (absOutKeys A₂ ++ wireOut₂) edge₁ edge₂
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₁ guard₁ cancelKeys₁ written₁ wireIn₁ wireOut₁ bypassReqs₁ owned₁
      guardIn₁ postOld₁ depSum₁ wg₁ rawOwned₁ reserved₁ m A₁ fs₁ b₁ -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₂ guard₂ cancelKeys₂ written₂ wireIn₂ wireOut₂ bypassReqs₂ owned₂
      guardIn₂ postOld₂ depSum₂ wg₂ rawOwned₂ reserved₂ m A₂ fs₂ b₂ -∗
    (if isDirect then
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged
    else
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged) -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (fired₁ ++ fired₂) (guard₁ ++ guard₂)
      (cancelKeys₁ ++ edge₁.map Prod.fst ++ cancelKeys₂ ++ edge₂.map Prod.fst)
      (written₁ ++ written₂) wireIn' wireOut' bypassReqs' owned'
      (guardIn₁ ++ guardIn₂) (postOld₁ ++ postOld₂) depSum' wg_out rawOwned' reserved'
      m A_merged fs_merged (composeBacks b₁ b₂) := by
  intro bypassReqs' owned' rawOwned' reserved' depSum'
  unfold InterpAbsBackSpecWf InterpAbsBackSpec
  iintro ⟨%t₁, %n₁, %o₁, %d₁, %c₁, %ext₁,
    %⟨hfn₁, hfs₁, hgk₁, hck₁, htw₁, hbr₁, hob₁, hrob₁, hresv₁, hused₁, hlen₁, hrm₁, hext_cnt₁, hplan₁,
      hni₁, hnd₁, hco₁, hcnt₁, hnd_unem₁, hfn_out₁, hout_ni₁, hraw₁, hgin₁, hpop₁, hdep₁,
      hzero_lf₁, hpart₁⟩,
    Hent₁, Hrun₁, Hpost₁⟩
  iintro ⟨%t₂, %n₂, %o₂, %d₂, %c₂, %ext₂,
    %⟨hfn₂, hfs₂, hgk₂, hck₂, htw₂, hbr₂, hob₂, hrob₂, hresv₂, hused₂, hlen₂, hrm₂, hext_cnt₂, hplan₂,
      hni₂, hnd₂, hco₂, hcnt₂, hnd_unem₂, hfn_out₂, hout_ni₂, hraw₂, hgin₂, hpop₂, hdep₂,
      hzero_lf₂, hpart₂⟩,
    Hent₂, Hrun₂, Hpost₂⟩
  iintro Hmerge
  icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t₁ m n₁ o₁ d₁) $$ Hrun₁ with
    ⟨%ho1_all, Hrun₁⟩
  icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t₂ m n₂ o₂ d₂) $$ Hrun₂ with
    ⟨%ho2_all, Hrun₂⟩
  let cancel := c₁ ++ edge₁ ++ c₂ ++ edge₂
  have hc1_sub : ∀ p ∈ c₁, p ∈ t₁.allOutKeys := fun p hp =>
    mem_of_count_le_pos ho1_all (mem_of_count_le_pos (fun q => by have := hcnt₁ q; omega) hp)
  have hc2_sub : ∀ p ∈ c₂, p ∈ t₂.allOutKeys := fun p hp =>
    mem_of_count_le_pos ho2_all (mem_of_count_le_pos (fun q => by have := hcnt₂ q; omega) hp)
  have he2_o1 : ∀ q, edge₂.count q ≤ o₁.flatten.count q := fun q => by
    have := he2_out q; have := hcnt₁ q; omega
  have he1_o2 : ∀ q, edge₁.count q ≤ o₂.flatten.count q := fun q => by
    have := he1_out q; have := hcnt₂ q; omega
  have he2_sub1 : ∀ p ∈ edge₂, p ∈ t₁.allOutKeys := fun p hp =>
    mem_of_count_le_pos ho1_all (mem_of_count_le_pos he2_o1 hp)
  have he1_sub2 : ∀ p ∈ edge₁, p ∈ t₂.allOutKeys := fun p hp =>
    mem_of_count_le_pos ho2_all (mem_of_count_le_pos he1_o2 hp)
  have h12_out : ∀ p ∈ t₁.allOutKeys, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1 := fun p hp q hq heq =>
    hw12 p.1 (htw₁ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ hp))
      (heq ▸ htw₂ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ hq))
  have hnd_unem_tot : ((BackKeyTree.compose o₁ o₂).flatten.map Prod.fst).Nodup := by
    simp only [BackKeyTree.flatten, List.map_append, List.nodup_append]
    exact ⟨hnd_unem₁, hnd_unem₂, fun k hk1 k' hk2 heq => by
      subst heq
      rw [List.mem_map] at hk1 hk2
      rcases hk1 with ⟨p, hp, rfl⟩; rcases hk2 with ⟨q, hq, hqp⟩
      exact h12_out p (mem_of_count_le_pos ho1_all hp) q (mem_of_count_le_pos ho2_all hq) hqp.symm⟩
  have hfn_out_tot : ∀ p ∈ (t₁.compose t₂).allOutKeys, ∀ q ∈ (t₁.compose t₂).allOutKeys, p.1 = q.1 → p = q := by
    intro p hp q hq heq
    simp only [BackTree.allOutKeys, List.mem_append] at hp hq
    rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
    · exact hfn_out₁ p hp1 q hq1 heq
    · exact False.elim (h12_out p hp1 q hq2 heq)
    · exact False.elim (h12_out q hq1 p hp2 heq.symm)
    · exact hfn_out₂ p hp2 q hq2 heq
  have hn1_cnt : ∀ q, c₁.count q + ext₁.count q = n₁.flatten.count q := fun q => by
    have := removeSlotKeys?_count hrm₁ q; omega
  have hn2_cnt : ∀ q, c₂.count q + ext₂.count q = n₂.flatten.count q := fun q => by
    have := removeSlotKeys?_count hrm₂ q; omega
  have hcancel_le : ∀ q, cancel.count q ≤ (n₁.flatten ++ n₂.flatten).count q := fun q => by
    have := hn1_cnt q; have := hn2_cnt q; have := hext_cnt₁ q; have := hext_cnt₂ q
    have := he1_in q; have := he2_in q; simp only [cancel, List.count_append]; omega
  obtain ⟨extIn, hrm_tot⟩ := removeSlotKeys?_of_count_le cancel (n₁.flatten ++ n₂.flatten) hcancel_le
  have hext_tot_cnt : ∀ q, extIn.count q = (absInKeys A_merged ++ wireIn').count q := fun q => by
    have hr := removeSlotKeys?_count hrm_tot q
    have h1 := hn1_cnt q; have h2 := hn2_cnt q
    have h3 := hext_cnt₁ q; have h4 := hext_cnt₂ q; have hm := hin_merged q
    simp only [cancel, List.count_append] at hr h3 h4 hm ⊢; omega
  have hni2 : ∀ p ∈ c₁ ++ edge₁, p ∉ n₂.flatten := fun p hp hc => by
    have hpn : p ∈ c₂ ∨ p ∈ ext₂ := by
      have hp_pos : 0 < c₂.count p + ext₂.count p := by rw [hn2_cnt p]; exact List.count_pos_iff.mpr hc
      by_cases hc2 : 0 < c₂.count p
      · exact Or.inl (List.count_pos_iff.mp hc2)
      · exact Or.inr (List.count_pos_iff.mp (by omega))
    have hpa : p ∈ c₂ ∨ p ∈ absInKeys A₂ ++ wireIn₂ := hpn.imp id fun h =>
      List.count_pos_iff.mp (by rw [← hext_cnt₂ p]; exact List.count_pos_iff.mpr h)
    rcases List.mem_append.mp hp with hp1 | hpe1
    · rcases hpa with hc2 | ha2
      · exact h12_out p (hc1_sub p hp1) p (hc2_sub p hc2) rfl
      · exact hc1_in2 p.1 (hck₁ ▸ List.mem_map.mpr ⟨p, hp1, rfl⟩) p ha2 rfl
    · rcases hpa with hc2 | ha2
      · have := hcnt₂ p; have := he1_out p; have := List.count_pos_iff.mpr hc2; have := List.count_pos_iff.mpr hpe1
        have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem₂) p; omega
      · exact he1_not_in2 p hpe1 ha2
  have hni1 : ∀ p ∈ c₂ ++ edge₂, p ∉ n₁.flatten := fun p hp hc => by
    have hpn : p ∈ c₁ ∨ p ∈ ext₁ := by
      have hp_pos : 0 < c₁.count p + ext₁.count p := by rw [hn1_cnt p]; exact List.count_pos_iff.mpr hc
      by_cases hc1 : 0 < c₁.count p
      · exact Or.inl (List.count_pos_iff.mp hc1)
      · exact Or.inr (List.count_pos_iff.mp (by omega))
    have hpa : p ∈ c₁ ∨ p ∈ absInKeys A₁ ++ wireIn₁ := hpn.imp id fun h =>
      List.count_pos_iff.mp (by rw [← hext_cnt₁ p]; exact List.count_pos_iff.mpr h)
    rcases List.mem_append.mp hp with hp2 | hpe2
    · rcases hpa with hc1 | ha1
      · exact h12_out p (hc1_sub p hc1) p (hc2_sub p hp2) rfl
      · exact hc2_in1 p.1 (hck₂ ▸ List.mem_map.mpr ⟨p, hp2, rfl⟩) p ha1 rfl
    · rcases hpa with hc1 | ha1
      · have := hcnt₁ p; have := he2_out p; have := List.count_pos_iff.mpr hc1; have := List.count_pos_iff.mpr hpe2
        have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem₁) p; omega
      · exact he2_not_in1 p hpe2 ha1
  have ho12 : ∀ p ∈ o₁.flatten, p ∉ o₂.flatten := fun p hp1 hp2 =>
    h12_out p (mem_of_count_le_pos ho1_all hp1) p (mem_of_count_le_pos ho2_all hp2) rfl
  have hunb := hdep₁ edge₁ edge₂ (fun q hq => mem_of_count_le_pos he2_out hq) hunblocked
  have hplan_comp : BackTreePlan (.compose t₁ t₂) cancel (.compose n₁ n₂) (.compose o₁ o₂) :=
    .compose_rlr hplan₁ hplan₂ (fun q => by simp [cancel, List.count_append]; omega)
      (fun q => by have := hcnt₁ q; have := he2_out q; omega)
      (fun q => by have := hcnt₂ q; have := he1_out q; omega)
      (fun q => by have := hn1_cnt q; have := hext_cnt₁ q; have := he1_in q; omega)
      (fun q => by have := hn2_cnt q; have := hext_cnt₂ q; have := he2_in q; omega)
      hni2 hni1 ho12 hunb
  have hnd_e1 : (edge₁.map Prod.fst).Nodup := nodup_fst_of_count_le hnd_unem₂ he1_o2
  have hnd_e2 : (edge₂.map Prod.fst).Nodup := nodup_fst_of_count_le hnd_unem₁ he2_o1
  have hdisj_c1_e1 : ∀ k ∈ c₁.map Prod.fst, k ∉ edge₁.map Prod.fst := fun k hk1 hk2 => by
    rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p, hp, rfl⟩; rcases hk2 with ⟨q, hq, hqp⟩
    exact h12_out p (hc1_sub p hp) q (he1_sub2 q hq) hqp.symm
  have hdisj_c1_e2 : ∀ k ∈ c₁.map Prod.fst, k ∉ edge₂.map Prod.fst := fun k hk1 hk2 => by
    rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p, hp, rfl⟩; rcases hk2 with ⟨q, hq, hqp⟩
    have hpq : p = q := nodup_fst_unique_pair hnd_unem₁
      (mem_of_count_le_pos (fun r => by have := hcnt₁ r; omega) hp)
      (mem_of_count_le_pos he2_o1 hq) hqp.symm
    subst hpq; have := hcnt₁ p; have := he2_out p; have := List.count_pos_iff.mpr hp
    have := List.count_pos_iff.mpr hq; have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem₁) p; omega
  have hdisj_c2_e1 : ∀ k ∈ c₂.map Prod.fst, k ∉ edge₁.map Prod.fst := fun k hk1 hk2 => by
    rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p, hp, rfl⟩; rcases hk2 with ⟨q, hq, hqp⟩
    have hpq : p = q := nodup_fst_unique_pair hnd_unem₂
      (mem_of_count_le_pos (fun r => by have := hcnt₂ r; omega) hp)
      (mem_of_count_le_pos he1_o2 hq) hqp.symm
    subst hpq; have := hcnt₂ p; have := he1_out p; have := List.count_pos_iff.mpr hp
    have := List.count_pos_iff.mpr hq; have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem₂) p; omega
  have hnd_cancel : (cancel.map Prod.fst).Nodup := by
    simp only [cancel, List.map_append, List.nodup_append]
    refine ⟨⟨⟨hnd₁, hnd_e1, fun k hk1 k' hk2 heq => hdisj_c1_e1 k hk1 (heq ▸ hk2)⟩, hnd₂, ?_⟩, hnd_e2, ?_⟩
    · intro k hk12 k' hk2 heq; subst heq; rw [List.mem_append] at hk12
      rcases hk12 with hk1 | hke1
      · rw [List.mem_map] at hk1 hk2; rcases hk1 with ⟨p, hp, rfl⟩; rcases hk2 with ⟨q, hq, hqp⟩
        exact h12_out p (hc1_sub p hp) q (hc2_sub q hq) hqp.symm
      · exact hdisj_c2_e1 k hk2 hke1
    · intro k hk122 k' hke2 heq; subst heq; simp only [List.mem_append] at hk122
      rcases hk122 with (hk1 | hke1) | hk2
      · exact hdisj_c1_e2 k hk1 hke2
      · rw [List.mem_map] at hke1 hke2; rcases hke1 with ⟨p, hp, rfl⟩; rcases hke2 with ⟨q, hq, hqp⟩
        exact h12_out q (he2_sub1 q hq) p (he1_sub2 p hp) hqp
      · rw [List.mem_map] at hk2 hke2; rcases hk2 with ⟨p, hp, rfl⟩; rcases hke2 with ⟨q, hq, hqp⟩
        exact h12_out q (he2_sub1 q hq) p (hc2_sub p hp) hqp
  have hg21_t : ∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys := fun k hk hm hw => by
    have hkw := htw₁ k hw
    rcases hgk₂ k hk with hs | hg
    · rw [hm] at hs; simp at hs
    · exact hg21 k hg hm hkw
  have hg12_t : ∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys := fun k hk hm hw => by
    have hkw := htw₂ k hw
    rcases hgk₁ k hk with hs | hg
    · rw [hm] at hs; simp at hs
    · exact hg12 k hg hm hkw
  have hbp21_t : ∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨
      b ∈ t₁.rawOwnedBypasses ∨ ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys := fun b hb =>
    match hbr₂ b hb with
    | Or.inl hd => Or.inl hd
    | Or.inr hmem => match hbp21 b hmem with
      | Or.inl hd => Or.inl hd
      | Or.inr (Or.inl ho) => Or.inr (Or.inl (hob₁ b ho))
      | Or.inr (Or.inr (Or.inl hr)) => Or.inr (Or.inr (Or.inl (hrob₁ b hr)))
      | Or.inr (Or.inr (Or.inr hn)) => Or.inr (Or.inr (Or.inr fun k hk hm hw => hn k hk hm (htw₁ k hw)))
  have hbp12_t : ∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨
      b ∈ t₂.rawOwnedBypasses ∨ ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys := fun b hb =>
    match hbr₁ b hb with
    | Or.inl hd => Or.inl hd
    | Or.inr hmem => match hbp12 b hmem with
      | Or.inl hd => Or.inl hd
      | Or.inr (Or.inl ho) => Or.inr (Or.inl (hob₂ b ho))
      | Or.inr (Or.inr (Or.inl hr)) => Or.inr (Or.inr (Or.inl (hrob₂ b hr)))
      | Or.inr (Or.inr (Or.inr hn)) => Or.inr (Or.inr (Or.inr fun k hk hm hw => hn k hk hm (htw₂ k hw)))
  have hout_ni_tot : ∀ q ∈ (BackKeyTree.compose o₁ o₂).flatten,
      q.1 ∉ (BackTree.compose t₁ t₂).internalKeys := by
    intro q hq hc
    simp only [BackTree.internalKeys, List.mem_append] at hc
    simp only [BackKeyTree.flatten, List.mem_append] at hq
    rcases hq with hq1 | hq2
    · have hqw1 := htw₁ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ (mem_of_count_le_pos ho1_all hq1))
      rcases hc with hc1 | hc2
      · exact hout_ni₁ q hq1 hc1
      · exact hw12 q.1 hqw1 (htw₂ q.1 (BackTree.internalKeys_sub_writtenKeys ctx t₂ hc2))
    · have hqw2 := htw₂ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (mem_of_count_le_pos ho2_all hq2))
      rcases hc with hc1 | hc2
      · exact hw12 q.1 (htw₁ q.1 (BackTree.internalKeys_sub_writtenKeys ctx t₁ hc1)) hqw2
      · exact hout_ni₂ q hq2 hc2
  have hni_tot : ∀ k ∈ cancel.map Prod.fst, (BackTree.compose t₁ t₂).KeyNonInterf k := by
    intro k hk
    have hmem_cancel : ∃ p ∈ cancel, p.1 = k := List.mem_map.mp hk
    rcases hmem_cancel with ⟨p, hp, rfl⟩
    have hp_out : p ∈ (BackTree.compose t₁ t₂).allOutKeys := by
      simp only [cancel, List.mem_append] at hp; simp only [BackTree.allOutKeys, List.mem_append]
      rcases hp with ((hp1 | hpe1) | hp2) | hpe2
      · exact Or.inl (hc1_sub p hp1)
      · exact Or.inr (he1_sub2 p hpe1)
      · exact Or.inr (hc2_sub p hp2)
      · exact Or.inl (he2_sub1 p hpe2)
    refine ⟨?_, fun _ => List.mem_map.mpr ⟨p, hp_out, rfl⟩⟩
    intro hc_int
    simp only [BackTree.internalKeys, List.mem_append] at hc_int
    simp only [cancel, List.mem_append] at hp
    rcases hp with ((hp1 | hpe1) | hp2) | hpe2
    · have hqw1 := htw₁ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ (hc1_sub p hp1))
      rcases hc_int with hc1 | hc2
      · exact (hni₁ p.1 (hck₁ ▸ (List.mem_map.mpr ⟨p, hp1, rfl⟩ : p.1 ∈ c₁.map Prod.fst))).1 hc1
      · exact hw12 p.1 hqw1 (htw₂ p.1 (BackTree.internalKeys_sub_writtenKeys ctx t₂ hc2))
    · have hqw2 := htw₂ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (he1_sub2 p hpe1))
      rcases hc_int with hc1 | hc2
      · exact hw12 p.1 (htw₁ p.1 (BackTree.internalKeys_sub_writtenKeys ctx t₁ hc1)) hqw2
      · exact hout_ni₂ p (mem_of_count_le_pos he1_o2 hpe1) hc2
    · have hqw2 := htw₂ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (hc2_sub p hp2))
      rcases hc_int with hc1 | hc2
      · exact hw12 p.1 (htw₁ p.1 (BackTree.internalKeys_sub_writtenKeys ctx t₁ hc1)) hqw2
      · exact (hni₂ p.1 (hck₂ ▸ (List.mem_map.mpr ⟨p, hp2, rfl⟩ : p.1 ∈ c₂.map Prod.fst))).1 hc2
    · have hqw1 := htw₁ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ (he2_sub1 p hpe2))
      rcases hc_int with hc1 | hc2
      · exact hout_ni₁ p (mem_of_count_le_pos he2_o1 hpe2) hc1
      · exact hw12 p.1 hqw1 (htw₂ p.1 (BackTree.internalKeys_sub_writtenKeys ctx t₂ hc2))
  have hdep_tot : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A_merged ++ wireOut') →
      depSum'.allows blocked readyOut →
      BackTreeUnblockedOut (.compose t₁ t₂) cancel (.compose n₁ n₂) (.compose o₁ o₂) blocked readyOut := by
    intro blocked readyOut hr hall
    refine backDepSummary_compose_sound hdep₁ hdep₂
      (fun q => by simp [cancel, List.count_append]; omega)
      (fun q => by have := hcnt₁ q; have := he2_out q; omega)
      (fun q => by have := hcnt₂ q; have := he1_out q; omega)
      hni2 hni1 ho12
      (fun q hq => mem_of_count_le_pos he2_out hq)
      (fun q hq => mem_of_count_le_pos (fun r => by have := hcnt₁ r; omega) hq)
      (fun q hq => mem_of_count_le_pos (fun r => by have := hcnt₂ r; omega) hq)
      (fun q hq => by
        have hm := hout_merged q; have hp := List.count_pos_iff.mpr hq
        simp only [List.count_append] at hm hp
        by_cases h1 : 0 < (absOutKeys A₁ ++ wireOut₁).count q
        · exact Or.inl (List.count_pos_iff.mp h1)
        · simp only [List.count_append] at h1
          exact Or.inr (List.count_pos_iff.mp (by simp only [List.count_append]; omega)))
      hr hall
  have hlift_in : ∀ p ∈ absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂,
      p.1 ∈ (cancelKeys₁ ++ edge₁.map Prod.fst ++ cancelKeys₂ ++ edge₂.map Prod.fst) ++
        (absInKeys A_merged ++ wireIn').map Prod.fst := fun p hp => by
    have := hin_merged p; have := List.count_pos_iff.mpr hp
    by_cases hpe : 0 < (edge₁ ++ edge₂).count p
    · rcases List.mem_append.mp (List.count_pos_iff.mp hpe) with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, h1, rfl⟩))))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, h2, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩)
  iexists (.compose t₁ t₂), (.compose n₁ n₂), (.compose o₁ o₂), (d₁ && d₂), cancel, extIn
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlen_m, hrm_tot, hext_tot_cnt, hplan_comp, hni_tot,
      hnd_cancel, ?_, ?_, hnd_unem_tot, hfn_out_tot, hout_ni_tot, ?_, ?_, ?_, hdep_tot, ?_, ?_⟩
    · show composeBacks t₁.fn t₂.fn = composeBacks b₁ b₂; rw [hfn₁, hfn₂]
    · simp only [BackTree.firedSet, hfs₁, hfs₂]
    · intro k hk; simp only [BackTree.guardKeys, List.mem_append] at hk ⊢
      exact hk.elim (fun h => (hgk₁ k h).imp id Or.inl) (fun h => (hgk₂ k h).imp id Or.inr)
    · simp only [cancel, List.map_append, hck₁, hck₂]
    · intro k hk; simp only [BackTree.writtenKeys, List.mem_append] at hk ⊢; exact hk.imp (htw₁ k) (htw₂ k)
    · intro b hb; simp only [bypassReqs', BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb ⊢
      rcases hb with ⟨hb1, hnot2⟩ | ⟨hb2, hnot1⟩
      · exact (hbr₁ b hb1).imp id fun hm => Or.inl ⟨hm, Bool.eq_false_iff.mpr fun hc =>
          by rw [List.contains_iff_mem.mpr (hob₂ b (List.contains_iff_mem.mp hc))] at hnot2; cases hnot2⟩
      · exact (hbr₂ b hb2).imp id fun hm => Or.inr ⟨hm, Bool.eq_false_iff.mpr fun hc =>
          by rw [List.contains_iff_mem.mpr (hob₁ b (List.contains_iff_mem.mp hc))] at hnot1; cases hnot1⟩
    · intro b hb; simp only [owned', BackTree.ownedBypasses, List.mem_append, List.mem_filter, List.all_eq_true] at hb ⊢
      rcases hb with ⟨hb1, hall2⟩ | ⟨hb2, hall1⟩
      · left; exact ⟨hob₁ b hb1, fun k hk => by
          have hfk := hall2 k hk; simp only [Bool.not_eq_true'] at hfk ⊢
          exact Bool.eq_false_iff.mpr fun hc => by rw [List.contains_iff_mem.mpr (htw₂ k (List.contains_iff_mem.mp hc))] at hfk; cases hfk⟩
      · right; exact ⟨hob₂ b hb2, fun k hk => by
          have hfk := hall1 k hk; simp only [Bool.not_eq_true'] at hfk ⊢
          exact Bool.eq_false_iff.mpr fun hc => by rw [List.contains_iff_mem.mpr (htw₁ k (List.contains_iff_mem.mp hc))] at hfk; cases hfk⟩
    · intro b hb; simp only [rawOwned', BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter, List.all_eq_true] at hb ⊢
      rcases hb with ⟨hb1, hall2⟩ | ⟨hb2, hall1⟩
      · left; exact ⟨hrob₁ b hb1, fun k hk => by
          have hfk := hall2 k hk; simp only [Bool.not_eq_true'] at hfk ⊢
          exact Bool.eq_false_iff.mpr fun hc => by rw [List.contains_iff_mem.mpr (htw₂ k (List.contains_iff_mem.mp hc))] at hfk; cases hfk⟩
      · right; exact ⟨hrob₂ b hb2, fun k hk => by
          have hfk := hall1 k hk; simp only [Bool.not_eq_true'] at hfk ⊢
          exact Bool.eq_false_iff.mpr fun hc => by rw [List.contains_iff_mem.mpr (htw₁ k (List.contains_iff_mem.mp hc))] at hfk; cases hfk⟩
    · intro b hb; simp only [reserved', List.mem_append] at hb
      rcases hb with h1 | h2
      · obtain ⟨hmem, hdone, p, hp, hpidle⟩ := hresv₁ b h1
        refine ⟨List.mem_append_left _ hmem, fun k hk => List.mem_append_left _ (hdone k hk), p, hp, ?_⟩
        rcases List.mem_append.mp hpidle with hg | hc
        · exact List.mem_append_left _ (List.mem_append_left _ hg)
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
      · obtain ⟨hmem, hdone, p, hp, hpidle⟩ := hresv₂ b h2
        refine ⟨List.mem_append_right _ hmem, fun k hk => List.mem_append_right _ (hdone k hk), p, hp, ?_⟩
        rcases List.mem_append.mp hpidle with hg | hc
        · exact List.mem_append_left _ (List.mem_append_right _ hg)
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc))
    · intro ℓ hℓ; simp only [BackTree.usedLoans, List.mem_append] at hℓ
      rcases hℓ with hl1 | hl2
      · exact (hused₁ ℓ hl1).elim (fun ⟨p, hp, hpk⟩ => Or.inl ⟨p, List.mem_append_left _ hp, hpk⟩) (fun h => Or.inr (h.imp (List.mem_append_left _) id))
      · exact (hused₂ ℓ hl2).elim (fun ⟨p, hp, hpk⟩ => Or.inl ⟨p, List.mem_append_right _ hp, hpk⟩) (fun h => Or.inr (h.imp (List.mem_append_right _) id))
    · intro p hp q hq heq
      have hp_out : p ∈ (BackTree.compose t₁ t₂).allOutKeys := by
        simp only [cancel, List.mem_append] at hp; simp only [BackTree.allOutKeys, List.mem_append]
        rcases hp with ((hp1 | hpe1) | hp2) | hpe2
        · exact Or.inl (hc1_sub p hp1)
        · exact Or.inr (he1_sub2 p hpe1)
        · exact Or.inr (hc2_sub p hp2)
        · exact Or.inl (he2_sub1 p hpe2)
      exact hfn_out_tot p hp_out q hq heq
    · intro q; have := hcnt₁ q; have := hcnt₂ q; have := hout_merged q
      simp only [cancel, BackKeyTree.flatten, List.count_append] at *; omega
    · intro b hb k hk
      simp only [BackTree.treeBypasses, List.mem_append] at hb
      rcases hb with hb1 | hb2
      · rcases hraw₁ b hb1 k hk with hs | hm
        · exact Or.inl hs
        · right; simp only [List.mem_append] at hm
          rcases hm with ((hg | hw) | hc) | hin
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg)))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hw)))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))
          · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
            exact (List.mem_append.mp (hlift_in p (List.mem_append_left _ (List.mem_append_left _ hp)))).elim
              (fun h => List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
      · rcases hraw₂ b hb2 k hk with hs | hm
        · exact Or.inl hs
        · right; simp only [List.mem_append] at hm
          rcases hm with ((hg | hw) | hc) | hin
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg)))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hw)))
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hc)))
          · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
            have hli := hlift_in p ((List.mem_append.mp hp).elim
              (fun ha => List.mem_append_left _ (List.mem_append_right _ ha)) (List.mem_append_right _))
            exact (List.mem_append.mp hli).elim
              (fun h => List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
    · intro k hk; simp only [BackTree.guardInKeys, List.mem_append] at hk
      rcases hk with hk1 | hk2
      · exact (hgin₁ k hk1).imp id fun h => List.mem_append_left _ h
      · exact (hgin₂ k hk2).imp id fun h => List.mem_append_right _ h
    · intro p hp; simp only [BackTree.postOldOutPairs, List.mem_append] at hp ⊢; exact hp.imp (hpop₁ p) (hpop₂ p)
    · intro k hk; simp only [BackTree.zeroFiredLeafInKeys, List.mem_append] at hk
      rcases hk with h1 | h2
      · rcases hzero_lf₁ k h1 with ⟨hm, hi, hg⟩ | hkc
        · exact Or.inl ⟨hm, List.mem_append_left _ hi, List.mem_append_left _ hg⟩
        · rcases List.mem_append.mp hkc with hc1 | hin1
          · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc1))))
          · rw [List.mem_map] at hin1; rcases hin1 with ⟨p, hp, rfl⟩
            exact Or.inr (hlift_in p (List.mem_append_left _ (List.mem_append_left _ hp)))
      · rcases hzero_lf₂ k h2 with ⟨hm, hi, hg⟩ | hkc
        · exact Or.inl ⟨hm, List.mem_append_right _ hi, List.mem_append_right _ hg⟩
        · rcases List.mem_append.mp hkc with hc2 | hin2
          · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc2)))
          · rw [List.mem_map] at hin2; rcases hin2 with ⟨p, hp, rfl⟩
            exact Or.inr (hlift_in p ((List.mem_append.mp hp).elim
              (fun ha => List.mem_append_left _ (List.mem_append_right _ ha)) (List.mem_append_right _)))
    · exact hpart_mk t₁ t₂ c₁ c₂ hck₁ hck₂ hgk₁ hgk₂ htw₁ htw₂ hbr₁ hbr₂ hob₁ hob₂
        hraw₁ hraw₂ hzero_lf₁ hzero_lf₂ hc1_sub hc2_sub hpart₁ hpart₂
  have hrun_ent :
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t₁ n₁ o₁ d₁ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t₂ n₂ o₂ d₂ ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m (.compose t₁ t₂)
        (.compose n₁ n₂) (.compose o₁ o₂) (d₁ && d₂) := by
    iintro ⟨H1, H2⟩; iapply BackTreeRun_compose_mpr
    iexists n₁, n₂, o₁, o₂, d₁, d₂
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hg21_t, hg12_t, hbp21_t, hbp12_t⟩
    iframe H1 H2
  ihave Hrun' := hrun_ent $$ [Hrun₁ Hrun₂]
  · iframe Hrun₁ Hrun₂
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    isplitl []; · itrivial
    isplitl [Hrun']; · iexact Hrun'
    dsimp only [BackTree.allPost]
    iintro ⟨Hp₁, Hp₂⟩
    ihave H1 := Hpost₁ $$ Hp₁
    ihave H2 := Hpost₂ $$ Hp₂
    ihave Hres := Hmerge $$ H1 H2
    iexact Hres
  · simp only [↓reduceIte] at *
    isplitl [Hent₁ Hent₂ Hmerge]
    · ihave Hres := Hmerge $$ Hent₁ Hent₂
      iexact Hres
    isplitl [Hrun']; · iexact Hrun'
    iintro _; itrivial

/-- Compose two `InterpAbsBackSpecWf` witnesses via `BackTree.compose t₁ t₂` and
    `BackTreePlan.compose_rlr`, supporting bidirectional edges `(edge₁, edge₂)` and
    producing a canonical single-group `Partitionable` witness. -/
theorem InterpAbsBackSpecWf_compose {isDirect : Bool}
    {fired₁ guard₁ cancelKeys₁ written₁ fired₂ guard₂ cancelKeys₂ written₂ : List BackSlotKey}
    {wireIn₁ wireOut₁ wireIn₂ wireOut₂ wireIn' wireOut' : List (BackSlotKey × SymTy)}
    {edge₁ edge₂ : List (BackSlotKey × SymTy)}
    {bypassReqs₁ owned₁ bypassReqs₂ owned₂ : List BypassSig}
    {guardIn₁ guardIn₂ : List BackSlotKey}
    {postOld₁ postOld₂ : List (BackSlotKey × SymTy)}
    {depSum₁ depSum₂ : BackDepSummary}
    {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    {rawOwned₁ reserved₁ rawOwned₂ reserved₂ : List BypassSig}
    {m : SlotValMap ctx} {A₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_merged : List AbsEntryFrac}
    {b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hg21 : ∀ k ∈ guard₂, m k = none → k ∉ written₁)
    (hg12 : ∀ k ∈ guard₁, m k = none → k ∉ written₂)
    (hw12 : ∀ k ∈ written₁, k ∉ written₂)
    (hbp21 : ∀ b ∈ bypassReqs₂, b.DoneAt m ∨ b ∈ owned₁ ∨ b ∈ rawOwned₁ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₁)
    (hbp12 : ∀ b ∈ bypassReqs₁, b.DoneAt m ∨ b ∈ owned₂ ∨ b ∈ rawOwned₂ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₂)
    (hc1_in2 : ∀ k ∈ cancelKeys₁, ∀ p ∈ absInKeys A₂ ++ wireIn₂, k ≠ p.1)
    (hc2_in1 : ∀ k ∈ cancelKeys₂, ∀ p ∈ absInKeys A₁ ++ wireIn₁, k ≠ p.1)
    (he1_in : ∀ q, edge₁.count q ≤ (absInKeys A₁ ++ wireIn₁).count q)
    (he2_in : ∀ q, edge₂.count q ≤ (absInKeys A₂ ++ wireIn₂).count q)
    (he1_out : ∀ q, edge₁.count q ≤ (absOutKeys A₂ ++ wireOut₂).count q)
    (he2_out : ∀ q, edge₂.count q ≤ (absOutKeys A₁ ++ wireOut₁).count q)
    (he1_not_in2 : ∀ p ∈ edge₁, p ∉ absInKeys A₂ ++ wireIn₂)
    (he2_not_in1 : ∀ p ∈ edge₂, p ∉ absInKeys A₁ ++ wireIn₁)
    (hin_merged : ∀ q, (edge₁ ++ edge₂).count q + (absInKeys A_merged ++ wireIn').count q =
      (absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂).count q)
    (hout_merged : ∀ q, (edge₁ ++ edge₂).count q + (absOutKeys A_merged ++ wireOut').count q =
      (absOutKeys A₁ ++ wireOut₁ ++ absOutKeys A₂ ++ wireOut₂).count q)
    (hlen_m : A_merged.entries.length = fs_merged.length)
    (hunblocked : depSum₁.allows edge₁ edge₂) :
    let bypassReqs' := (bypassReqs₁.filter fun b => !owned₂.contains b) ++
      (bypassReqs₂.filter fun b => !owned₁.contains b)
    let owned' := (owned₁.filter fun b => b.guardKeys.all (!written₂.contains ·)) ++
      (owned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let rawOwned' := (rawOwned₁.filter fun b => b.doneKeys.all (!written₂.contains ·)) ++
      (rawOwned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let reserved' := reserved₁ ++ reserved₂
    let depSum' := BackDepSummary.compose depSum₁ depSum₂
      (absOutKeys A₁ ++ wireOut₁) (absOutKeys A₂ ++ wireOut₂) edge₁ edge₂
    let wg' := if (absInKeys A_merged ++ wireIn').length ≤ 1 then [] else [absInKeys A_merged ++ wireIn']
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₁ guard₁ cancelKeys₁ written₁ wireIn₁ wireOut₁ bypassReqs₁ owned₁
      guardIn₁ postOld₁ depSum₁ wg₁ rawOwned₁ reserved₁ m A₁ fs₁ b₁ -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₂ guard₂ cancelKeys₂ written₂ wireIn₂ wireOut₂ bypassReqs₂ owned₂
      guardIn₂ postOld₂ depSum₂ wg₂ rawOwned₂ reserved₂ m A₂ fs₂ b₂ -∗
    (if isDirect then
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged
    else
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged) -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (fired₁ ++ fired₂) (guard₁ ++ guard₂)
      (cancelKeys₁ ++ edge₁.map Prod.fst ++ cancelKeys₂ ++ edge₂.map Prod.fst)
      (written₁ ++ written₂) wireIn' wireOut' bypassReqs' owned'
      (guardIn₁ ++ guardIn₂) (postOld₁ ++ postOld₂) depSum' wg' rawOwned' reserved'
      m A_merged fs_merged (composeBacks b₁ b₂) :=
  InterpAbsBackSpecWf_compose_core env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    hg21 hg12 hw12 hbp21 hbp12 hc1_in2 hc2_in1
    he1_in he2_in he1_out he2_out he1_not_in2 he2_not_in1 hin_merged hout_merged hlen_m hunblocked
    (fun t₁ t₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp₁ hp₂ =>
      partitionable_of_cleanSingle_canon m (.compose t₁ t₂) (absInKeys A_merged ++ wireIn')
        ⟨hp₁.cleanWF, hp₂.cleanWF⟩)

/-- Right-to-left one-way specialization of `InterpAbsBackSpecWf_compose` (`edge₂ = []`),
    discharging `BackDepSummary.allows` automatically. -/
theorem InterpAbsBackSpecWf_compose_rl {isDirect : Bool}
    {fired₁ guard₁ cancelKeys₁ written₁ fired₂ guard₂ cancelKeys₂ written₂ : List BackSlotKey}
    {wireIn₁ wireOut₁ wireIn₂ wireOut₂ wireIn' wireOut' edge : List (BackSlotKey × SymTy)}
    {bypassReqs₁ owned₁ bypassReqs₂ owned₂ : List BypassSig}
    {guardIn₁ guardIn₂ : List BackSlotKey}
    {postOld₁ postOld₂ : List (BackSlotKey × SymTy)}
    {depSum₁ depSum₂ : BackDepSummary}
    {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    {rawOwned₁ reserved₁ rawOwned₂ reserved₂ : List BypassSig}
    {m : SlotValMap ctx} {A₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_merged : List AbsEntryFrac}
    {b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hg21 : ∀ k ∈ guard₂, m k = none → k ∉ written₁)
    (hg12 : ∀ k ∈ guard₁, m k = none → k ∉ written₂)
    (hw12 : ∀ k ∈ written₁, k ∉ written₂)
    (hbp21 : ∀ b ∈ bypassReqs₂, b.DoneAt m ∨ b ∈ owned₁ ∨ b ∈ rawOwned₁ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₁)
    (hbp12 : ∀ b ∈ bypassReqs₁, b.DoneAt m ∨ b ∈ owned₂ ∨ b ∈ rawOwned₂ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₂)
    (hc1_in2 : ∀ k ∈ cancelKeys₁, ∀ p ∈ absInKeys A₂ ++ wireIn₂, k ≠ p.1)
    (hc2_in1 : ∀ k ∈ cancelKeys₂, ∀ p ∈ absInKeys A₁ ++ wireIn₁, k ≠ p.1)
    (he_in : ∀ q, edge.count q ≤ (absInKeys A₁ ++ wireIn₁).count q)
    (he_out : ∀ q, edge.count q ≤ (absOutKeys A₂ ++ wireOut₂).count q)
    (he_not_in2 : ∀ p ∈ edge, p ∉ absInKeys A₂ ++ wireIn₂)
    (hin_merged : ∀ q, edge.count q + (absInKeys A_merged ++ wireIn').count q =
      (absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂).count q)
    (hout_merged : ∀ q, edge.count q + (absOutKeys A_merged ++ wireOut').count q =
      (absOutKeys A₁ ++ wireOut₁ ++ absOutKeys A₂ ++ wireOut₂).count q)
    (hlen_m : A_merged.entries.length = fs_merged.length) :
    let bypassReqs' := (bypassReqs₁.filter fun b => !owned₂.contains b) ++
      (bypassReqs₂.filter fun b => !owned₁.contains b)
    let owned' := (owned₁.filter fun b => b.guardKeys.all (!written₂.contains ·)) ++
      (owned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let rawOwned' := (rawOwned₁.filter fun b => b.doneKeys.all (!written₂.contains ·)) ++
      (rawOwned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let reserved' := reserved₁ ++ reserved₂
    let depSum' := BackDepSummary.compose depSum₁ depSum₂
      (absOutKeys A₁ ++ wireOut₁) (absOutKeys A₂ ++ wireOut₂) edge []
    let wg' := if (absInKeys A_merged ++ wireIn').length ≤ 1 then [] else [absInKeys A_merged ++ wireIn']
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₁ guard₁ cancelKeys₁ written₁ wireIn₁ wireOut₁ bypassReqs₁ owned₁
      guardIn₁ postOld₁ depSum₁ wg₁ rawOwned₁ reserved₁ m A₁ fs₁ b₁ -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₂ guard₂ cancelKeys₂ written₂ wireIn₂ wireOut₂ bypassReqs₂ owned₂
      guardIn₂ postOld₂ depSum₂ wg₂ rawOwned₂ reserved₂ m A₂ fs₂ b₂ -∗
    (if isDirect then
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged
    else
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged) -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (fired₁ ++ fired₂) (guard₁ ++ guard₂)
      (cancelKeys₁ ++ edge.map Prod.fst ++ cancelKeys₂ ++ [])
      (written₁ ++ written₂) wireIn' wireOut' bypassReqs' owned'
      (guardIn₁ ++ guardIn₂) (postOld₁ ++ postOld₂) depSum' wg' rawOwned' reserved'
      m A_merged fs_merged (composeBacks b₁ b₂) :=
  InterpAbsBackSpecWf_compose env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (edge₁ := edge) (edge₂ := []) hg21 hg12 hw12 hbp21 hbp12 hc1_in2 hc2_in1
    he_in (fun _ => by simp) he_out (fun _ => by simp) he_not_in2 (fun _ h => by cases h)
    (fun q => by simpa using hin_merged q) (fun q => by simpa using hout_merged q)
    hlen_m (Or.inr fun _ h => by cases h)

/-- Left-to-right one-way specialization of `InterpAbsBackSpecWf_compose` (`edge₁ = []`),
    discharging `BackDepSummary.allows` automatically. -/
theorem InterpAbsBackSpecWf_compose_lr {isDirect : Bool}
    {fired₁ guard₁ cancelKeys₁ written₁ fired₂ guard₂ cancelKeys₂ written₂ : List BackSlotKey}
    {wireIn₁ wireOut₁ wireIn₂ wireOut₂ wireIn' wireOut' edge : List (BackSlotKey × SymTy)}
    {bypassReqs₁ owned₁ bypassReqs₂ owned₂ : List BypassSig}
    {guardIn₁ guardIn₂ : List BackSlotKey}
    {postOld₁ postOld₂ : List (BackSlotKey × SymTy)}
    {depSum₁ depSum₂ : BackDepSummary}
    {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    {rawOwned₁ reserved₁ rawOwned₂ reserved₂ : List BypassSig}
    {m : SlotValMap ctx} {A₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_merged : List AbsEntryFrac}
    {b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hg21 : ∀ k ∈ guard₂, m k = none → k ∉ written₁)
    (hg12 : ∀ k ∈ guard₁, m k = none → k ∉ written₂)
    (hw12 : ∀ k ∈ written₁, k ∉ written₂)
    (hbp21 : ∀ b ∈ bypassReqs₂, b.DoneAt m ∨ b ∈ owned₁ ∨ b ∈ rawOwned₁ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₁)
    (hbp12 : ∀ b ∈ bypassReqs₁, b.DoneAt m ∨ b ∈ owned₂ ∨ b ∈ rawOwned₂ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₂)
    (hc1_in2 : ∀ k ∈ cancelKeys₁, ∀ p ∈ absInKeys A₂ ++ wireIn₂, k ≠ p.1)
    (hc2_in1 : ∀ k ∈ cancelKeys₂, ∀ p ∈ absInKeys A₁ ++ wireIn₁, k ≠ p.1)
    (he_in : ∀ q, edge.count q ≤ (absInKeys A₂ ++ wireIn₂).count q)
    (he_out : ∀ q, edge.count q ≤ (absOutKeys A₁ ++ wireOut₁).count q)
    (he_not_in1 : ∀ p ∈ edge, p ∉ absInKeys A₁ ++ wireIn₁)
    (hin_merged : ∀ q, edge.count q + (absInKeys A_merged ++ wireIn').count q =
      (absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂).count q)
    (hout_merged : ∀ q, edge.count q + (absOutKeys A_merged ++ wireOut').count q =
      (absOutKeys A₁ ++ wireOut₁ ++ absOutKeys A₂ ++ wireOut₂).count q)
    (hlen_m : A_merged.entries.length = fs_merged.length) :
    let bypassReqs' := (bypassReqs₁.filter fun b => !owned₂.contains b) ++
      (bypassReqs₂.filter fun b => !owned₁.contains b)
    let owned' := (owned₁.filter fun b => b.guardKeys.all (!written₂.contains ·)) ++
      (owned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let rawOwned' := (rawOwned₁.filter fun b => b.doneKeys.all (!written₂.contains ·)) ++
      (rawOwned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let reserved' := reserved₁ ++ reserved₂
    let depSum' := BackDepSummary.compose depSum₁ depSum₂
      (absOutKeys A₁ ++ wireOut₁) (absOutKeys A₂ ++ wireOut₂) [] edge
    let wg' := if (absInKeys A_merged ++ wireIn').length ≤ 1 then [] else [absInKeys A_merged ++ wireIn']
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₁ guard₁ cancelKeys₁ written₁ wireIn₁ wireOut₁ bypassReqs₁ owned₁
      guardIn₁ postOld₁ depSum₁ wg₁ rawOwned₁ reserved₁ m A₁ fs₁ b₁ -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₂ guard₂ cancelKeys₂ written₂ wireIn₂ wireOut₂ bypassReqs₂ owned₂
      guardIn₂ postOld₂ depSum₂ wg₂ rawOwned₂ reserved₂ m A₂ fs₂ b₂ -∗
    (if isDirect then
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged
    else
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged) -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (fired₁ ++ fired₂) (guard₁ ++ guard₂)
      (cancelKeys₁ ++ [] ++ cancelKeys₂ ++ edge.map Prod.fst)
      (written₁ ++ written₂) wireIn' wireOut' bypassReqs' owned'
      (guardIn₁ ++ guardIn₂) (postOld₁ ++ postOld₂) depSum' wg' rawOwned' reserved'
      m A_merged fs_merged (composeBacks b₁ b₂) :=
  InterpAbsBackSpecWf_compose env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (edge₁ := []) (edge₂ := edge) hg21 hg12 hw12 hbp21 hbp12 hc1_in2 hc2_in1
    (fun _ => by simp) he_in (fun _ => by simp) he_out (fun _ h => by cases h) he_not_in1
    (fun q => by simpa using hin_merged q) (fun q => by simpa using hout_merged q)
    hlen_m (Or.inl rfl)

/-- Disjoint multi-group composition (`edge₁ = []`, `edge₂ = []`), preserving `wg₁ ++ wg₂` via
    `BackTree.Partitionable.compose_disjoint` for multi-region containers. -/
theorem InterpAbsBackSpecWf_compose_disjoint {isDirect : Bool}
    {fired₁ guard₁ cancelKeys₁ written₁ fired₂ guard₂ cancelKeys₂ written₂ : List BackSlotKey}
    {wireIn₁ wireOut₁ wireIn₂ wireOut₂ wireIn' wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs₁ owned₁ bypassReqs₂ owned₂ : List BypassSig}
    {guardIn₁ guardIn₂ : List BackSlotKey}
    {postOld₁ postOld₂ : List (BackSlotKey × SymTy)}
    {depSum₁ depSum₂ : BackDepSummary}
    {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    {rawOwned₁ reserved₁ rawOwned₂ reserved₂ : List BypassSig}
    {m : SlotValMap ctx} {A₁ A₂ A_merged : RegionAbs} {fs₁ fs₂ fs_merged : List AbsEntryFrac}
    {b₁ b₂ : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hg21 : ∀ k ∈ guard₂, m k = none → k ∉ written₁)
    (hg12 : ∀ k ∈ guard₁, m k = none → k ∉ written₂)
    (hw12 : ∀ k ∈ written₁, k ∉ written₂)
    (hbp21 : ∀ b ∈ bypassReqs₂, b.DoneAt m ∨ b ∈ owned₁ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₁)
    (hbp12 : ∀ b ∈ bypassReqs₁, b.DoneAt m ∨ b ∈ owned₂ ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ written₂)
    (hc1_in2 : ∀ k ∈ cancelKeys₁, ∀ p ∈ absInKeys A₂ ++ wireIn₂, k ≠ p.1)
    (hc2_in1 : ∀ k ∈ cancelKeys₂, ∀ p ∈ absInKeys A₁ ++ wireIn₁, k ≠ p.1)
    (hin2_nw1 : ∀ p ∈ absInKeys A₂ ++ wireIn₂, m p.1 = none → p.1 ∉ written₁)
    (hin1_nw2 : ∀ p ∈ absInKeys A₁ ++ wireIn₁, m p.1 = none → p.1 ∉ written₂)
    (hin_disj : ∀ k ∈ (absInKeys A₁ ++ wireIn₁).map Prod.fst, k ∉ (absInKeys A₂ ++ wireIn₂).map Prod.fst)
    (hg1_nin2 : ∀ k ∈ guard₁, m k = none → k ∉ (absInKeys A₂ ++ wireIn₂).map Prod.fst)
    (hg2_nin1 : ∀ k ∈ guard₂, m k = none → k ∉ (absInKeys A₁ ++ wireIn₁).map Prod.fst)
    (hin_merged : ∀ q, (absInKeys A_merged ++ wireIn').count q =
      (absInKeys A₁ ++ wireIn₁ ++ absInKeys A₂ ++ wireIn₂).count q)
    (hout_merged : ∀ q, (absOutKeys A_merged ++ wireOut').count q =
      (absOutKeys A₁ ++ wireOut₁ ++ absOutKeys A₂ ++ wireOut₂).count q)
    (hlen_m : A_merged.entries.length = fs_merged.length) :
    let bypassReqs' := (bypassReqs₁.filter fun b => !owned₂.contains b) ++
      (bypassReqs₂.filter fun b => !owned₁.contains b)
    let owned' := (owned₁.filter fun b => b.guardKeys.all (!written₂.contains ·)) ++
      (owned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let rawOwned' := (rawOwned₁.filter fun b => b.doneKeys.all (!written₂.contains ·)) ++
      (rawOwned₂.filter fun b => b.guardKeys.all (!written₁.contains ·))
    let reserved' := reserved₁ ++ reserved₂
    let depSum' := BackDepSummary.compose depSum₁ depSum₂
      (absOutKeys A₁ ++ wireOut₁) (absOutKeys A₂ ++ wireOut₂) [] []
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₁ guard₁ cancelKeys₁ written₁ wireIn₁ wireOut₁ bypassReqs₁ owned₁
      guardIn₁ postOld₁ depSum₁ wg₁ rawOwned₁ reserved₁ m A₁ fs₁ b₁ -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect fired₂ guard₂ cancelKeys₂ written₂ wireIn₂ wireOut₂ bypassReqs₂ owned₂
      guardIn₂ postOld₂ depSum₂ wg₂ rawOwned₂ reserved₂ m A₂ fs₂ b₂ -∗
    (if isDirect then
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged
    else
      InterpAbsEntriesF env L Γ Γ_symB S γt A₁.entries fs₁ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A₂.entries fs₂ -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A_merged.entries fs_merged) -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (fired₁ ++ fired₂) (guard₁ ++ guard₂)
      (cancelKeys₁ ++ ([] : List (BackSlotKey × SymTy)).map Prod.fst ++ cancelKeys₂ ++ ([] : List (BackSlotKey × SymTy)).map Prod.fst)
      (written₁ ++ written₂) wireIn' wireOut' bypassReqs' owned'
      (guardIn₁ ++ guardIn₂) (postOld₁ ++ postOld₂) depSum' (wg₁ ++ wg₂) rawOwned' reserved'
      m A_merged fs_merged (composeBacks b₁ b₂) := by
  refine InterpAbsBackSpecWf_compose_core env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
    (edge₁ := []) (edge₂ := []) hg21 hg12 hw12
    (fun b hb => (hbp21 b hb).imp id fun h => h.imp id (fun h => Or.inr h))
    (fun b hb => (hbp12 b hb).imp id fun h => h.imp id (fun h => Or.inr h))
    hc1_in2 hc2_in1
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun q => by simpa using hin_merged q) (fun q => by simpa using hout_merged q)
    hlen_m (Or.inl rfl) ?_
  intro t₁ t₂ c₁ c₂ hck₁ hck₂ _ _ htw₁ htw₂ hbr₁ hbr₂ hob₁ hob₂
    hraw₁ hraw₂ hzero_lf₁ hzero_lf₂ hc1_sub hc2_sub hp₁ hp₂
  refine BackTree.Partitionable.compose_disjoint
    (fun k hk1 _ hk2 => hw12 k (htw₁ k hk1) (htw₂ k hk2))
    (fun b hb => match hbr₂ b hb with
      | Or.inl hd => Or.inl hd
      | Or.inr hm => match hbp21 b hm with
        | Or.inl hd => Or.inl hd
        | Or.inr (Or.inl ho) => Or.inr (Or.inl (hob₁ b ho))
        | Or.inr (Or.inr hn) => Or.inr (Or.inr fun k hk hm0 hw => hn k hk hm0 (htw₁ k hw)))
    (fun b hb => match hbr₁ b hb with
      | Or.inl hd => Or.inl hd
      | Or.inr hm => match hbp12 b hm with
        | Or.inl hd => Or.inl hd
        | Or.inr (Or.inl ho) => Or.inr (Or.inl (hob₂ b ho))
        | Or.inr (Or.inr hn) => Or.inr (Or.inr fun k hk hm0 hw => hn k hk hm0 (htw₂ k hw)))
    (fun b hb k hk hm0 hw1 => by
      have hkw1 := htw₁ k hw1
      rcases hraw₂ b hb k hk with hsome | hmem
      · rw [hm0] at hsome; cases hsome
      · simp only [List.mem_append] at hmem
        rcases hmem with ((hg2 | hw2) | hc2) | hin2
        · exact hg21 k hg2 hm0 hkw1
        · exact hw12 k hkw1 hw2
        · rw [← hck₂, List.mem_map] at hc2; rcases hc2 with ⟨q, hq, rfl⟩
          exact hw12 q.1 hkw1 (htw₂ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (hc2_sub q hq)))
        · rw [List.mem_map] at hin2; rcases hin2 with ⟨p, hp, rfl⟩
          exact hin2_nw1 p hp hm0 hkw1)
    (fun b hb k hk hm0 hw2 => by
      have hkw2 := htw₂ k hw2
      rcases hraw₁ b hb k hk with hsome | hmem
      · rw [hm0] at hsome; cases hsome
      · simp only [List.mem_append] at hmem
        rcases hmem with ((hg1 | hw1) | hc1) | hin1
        · exact hg12 k hg1 hm0 hkw2
        · exact hw12 k hw1 hkw2
        · rw [← hck₁, List.mem_map] at hc1; rcases hc1 with ⟨q, hq, rfl⟩
          exact hw12 q.1 (htw₁ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ (hc1_sub q hq))) hkw2
        · rw [List.mem_map] at hin1; rcases hin1 with ⟨p, hp, rfl⟩
          exact hin1_nw2 p hp hm0 hkw2)
    (fun k hk1 hk2 => by
      rcases hzero_lf₁ k hk1 with ⟨hm0, hi1, hg1⟩ | hkc1
      · have hkw1 := htw₁ k (BackTree.internalKeys_sub_writtenKeys ctx t₁ hi1)
        rcases hzero_lf₂ k hk2 with ⟨_, hi2, _⟩ | hkc2
        · exact hw12 k hkw1 (htw₂ k (BackTree.internalKeys_sub_writtenKeys ctx t₂ hi2))
        · rcases List.mem_append.mp hkc2 with hc2 | hin2
          · rw [← hck₂, List.mem_map] at hc2; rcases hc2 with ⟨q, hq, rfl⟩
            exact hw12 q.1 hkw1 (htw₂ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (hc2_sub q hq)))
          · exact hg1_nin2 k hg1 hm0 hin2
      · rcases List.mem_append.mp hkc1 with hc1 | hin1
        · rw [← hck₁, List.mem_map] at hc1; rcases hc1 with ⟨p, hp, rfl⟩
          have hpw1 := htw₁ p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₁ (hc1_sub p hp))
          rcases hzero_lf₂ p.1 hk2 with ⟨_, hi2, _⟩ | hkc2
          · exact hw12 p.1 hpw1 (htw₂ p.1 (BackTree.internalKeys_sub_writtenKeys ctx t₂ hi2))
          · rcases List.mem_append.mp hkc2 with hc2 | hin2
            · rw [← hck₂, List.mem_map] at hc2; rcases hc2 with ⟨q, hq, hqp⟩
              exact hw12 p.1 hpw1 (hqp ▸ htw₂ q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t₂ (hc2_sub q hq)))
            · rw [List.mem_map] at hin2; rcases hin2 with ⟨q, hq, hqp⟩
              exact hc1_in2 p.1 (hck₁ ▸ List.mem_map.mpr ⟨p, hp, rfl⟩) q hq hqp.symm
        · rcases hzero_lf₂ k hk2 with ⟨hm0, _, hg2⟩ | hkc2
          · exact hg2_nin1 k hg2 hm0 hin1
          · rcases List.mem_append.mp hkc2 with hc2 | hin2
            · rw [← hck₂, List.mem_map] at hc2; rcases hc2 with ⟨q, hq, rfl⟩
              rw [List.mem_map] at hin1; rcases hin1 with ⟨p, hp, hqp⟩
              exact hc2_in1 q.1 (hck₂ ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) p hp hqp.symm
            · exact hin_disj k hin1 hin2)
    (fun q hq hm0 ⟨b, hb, hkb⟩ => by
      have hq_in12 : q ∈ absInKeys A₁ ++ wireIn₁ ∨ q ∈ absInKeys A₂ ++ wireIn₂ := by
        have hm := hin_merged q; have hp := List.count_pos_iff.mpr hq
        simp only [List.count_append] at hm hp
        by_cases h1 : 0 < (absInKeys A₁ ++ wireIn₁).count q
        · exact Or.inl (List.count_pos_iff.mp h1)
        · simp only [List.count_append] at h1
          exact Or.inr (List.count_pos_iff.mp (by simp only [List.count_append]; omega))
      refine hq_in12.resolve_right fun hq2 => ?_
      rcases hraw₁ b hb q.1 hkb with hsome | hmem
      · rw [hm0] at hsome; cases hsome
      · simp only [List.mem_append] at hmem
        rcases hmem with ((hg1 | hw1) | hc1) | hin1
        · exact hg1_nin2 q.1 hg1 hm0 (List.mem_map.mpr ⟨q, hq2, rfl⟩)
        · exact hin2_nw1 q hq2 hm0 hw1
        · exact hc1_in2 q.1 hc1 q hq2 rfl
        · exact hin_disj q.1 hin1 (List.mem_map.mpr ⟨q, hq2, rfl⟩))
    (fun q hq hm0 ⟨b, hb, hkb⟩ => by
      have hq_in12 : q ∈ absInKeys A₁ ++ wireIn₁ ∨ q ∈ absInKeys A₂ ++ wireIn₂ := by
        have hm := hin_merged q; have hp := List.count_pos_iff.mpr hq
        simp only [List.count_append] at hm hp
        by_cases h1 : 0 < (absInKeys A₁ ++ wireIn₁).count q
        · exact Or.inl (List.count_pos_iff.mp h1)
        · simp only [List.count_append] at h1
          exact Or.inr (List.count_pos_iff.mp (by simp only [List.count_append]; omega))
      refine hq_in12.resolve_left fun hq1 => ?_
      rcases hraw₂ b hb q.1 hkb with hsome | hmem
      · rw [hm0] at hsome; cases hsome
      · simp only [List.mem_append] at hmem
        rcases hmem with ((hg2 | hw2) | hc2) | hin2
        · exact hg2_nin1 q.1 hg2 hm0 (List.mem_map.mpr ⟨q, hq1, rfl⟩)
        · exact hin1_nw2 q hq1 hm0 hw2
        · exact hc2_in1 q.1 hc2 q hq1 rfl
        · exact hin_disj q.1 (List.mem_map.mpr ⟨q, hq1, rfl⟩) hin2)
    hp₁ hp₂

end ComposeCombinators

/-! ## Section 2: Wrapper Combinators (`preWrap`, `postWrap`, `scopedPreWrap`) -/

section WrapperCombinators

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
  (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Wrap an existing `InterpAbsBackSpecWf` with a `BackTree.preWrap` layer (`pre; back`),
    supporting arbitrary inner `done : Bool` and preserving `SlotMapDisjoint m guardKeys'` via
    the `(m ·).isNone` filter on promoted `treeBypasses` keys. -/
theorem InterpAbsBackSpecWf_preWrap {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut wireIn' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wg : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy)) (preFired preInternal : List BackSlotKey)
    (hpre_int : preInternal = [] := by rfl)
    (hne_ne : preNewIn ≠ [] → preOldIn ≠ [])
    (hdisj_pre : SlotMapDisjoint m (preInternal ++ preFired))
    (hpre_old_fired : ∀ p ∈ preOldIn, p.1 ∈ preFired) (hnd_old : (preOldIn.map Prod.fst).Nodup)
    (hold_ni : ∀ k ∈ preOldIn.map Prod.fst, k ∉ writtenKeys ++ guardKeys)
    (hguard_ni_pre : ∀ k ∈ guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)
    (hnew_nw : ∀ p ∈ preNewIn, p.1 ∉ writtenKeys) (hpf_nw : ∀ k ∈ preFired, k ∉ writtenKeys)
    (hbp_ni : ∀ b ∈ bypassReqs, b.DoneAt m ∨
      ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)
    (hold_in : ∀ q, preOldIn.count q ≤ (absInKeys A ++ wireIn).count q)
    (hnew_le : ∀ p ∈ preNewIn, (absInKeys A ++ wireIn).count p ≤ preOldIn.count p)
    (hin_eq : ∀ q, (absInKeys A' ++ wireIn').count q + preOldIn.count q =
      (absInKeys A ++ wireIn).count q + preNewIn.count q)
    (hout_eq : ∀ q, (absOutKeys A' ++ wireOut).count q = (absOutKeys A ++ wireOut).count q)
    (hlen' : A'.entries.length = fs'.length)
    (hpre_no : ∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀)
    (hpre_idem : ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext)
    (hpre_ok : ∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
      (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) → SlotMapHasKeys m₀ preNewIn →
      ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧ SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
        (∀ k, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst → (m' k).isSome = (m₀ k).isSome) ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))
    (hout_ni_pre : ∀ q ∈ absOutKeys A ++ wireOut, q.1 ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)
    (hc_ni_pre : ∀ k ∈ cancelKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) :
    let extraGuard := (writtenKeys ++ cancelKeys ++ (absInKeys A ++ wireIn).map Prod.fst).filter fun k => (m k).isNone
    let guardKeys' := preFired ++ guardKeys ++ extraGuard
    let guardInKeys' := guardInKeys ++ guardKeys'
    let owned' := (ownedBypasses.filter fun b =>
        b.guardKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k)) ++
      (rawOwnedBypasses.filter fun b =>
        b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
        b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1))
    let rawOwned' := preWrapBypassSig preFired preNewIn ::
      (rawOwnedBypasses.filter fun b =>
        b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
        (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k))
    let wg' := if (absInKeys A' ++ wireIn').length ≤ 1 then [] else [absInKeys A' ++ wireIn']
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wg rawOwnedBypasses reservedBypasses m A fs back -∗
    □ (∀ (m₀ m' : SlotValMap ctx),
        ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
        WireSlotBag env ctx bridge L γt slotRes preOldIn m') -∗
    (InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs') -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect (preFired ++ firedSet) guardKeys' cancelKeys
      (preInternal ++ preFired ++ preOldIn.map Prod.fst ++ writtenKeys)
      wireIn' wireOut bypassReqs owned' guardInKeys' postOldOutPairs
      (depSum.preWrap preNewIn (absOutKeys A ++ wireOut)) wg' rawOwned' reservedBypasses
      m A' fs' (fun m₀ => do let m₁ ← pre m₀; back m₁) := by
  intro extraGuard guardKeys' guardInKeys' owned' rawOwned' wg'
  unfold InterpAbsBackSpecWf InterpAbsBackSpec
  iintro ⟨%t, %n_t, %o_t, %d_t, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt, hplan,
      hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩ #Hconv Hent_tr
  icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t m n_t o_t d_t) $$ Hrun with ⟨%ho_all, Hrun⟩
  have hnt_cnt : ∀ q, cancel.count q + extIn.count q = n_t.flatten.count q := fun q => by
    have := removeSlotKeys?_count hrm q; omega
  have hold_le_nt : ∀ q, preOldIn.count q ≤ n_t.flatten.count q := fun q => by
    have := hnt_cnt q; have := hext_cnt q; have := hold_in q; omega
  have hold_le_ext : ∀ q, preOldIn.count q ≤ extIn.count q := fun q => by
    have := hext_cnt q; have := hold_in q; omega
  obtain ⟨ext_rem, hrm_old⟩ := removeSlotKeys?_of_count_le preOldIn extIn hold_le_ext
  have hc_disj_old : ∀ p ∈ cancel, p ∉ preOldIn := fun p hp hc =>
    hold_ni p.1 (List.mem_map.mpr ⟨p, hc, rfl⟩) (List.mem_append_left _ (htw p.1
      (BackTree.allOutKeys_sub_writtenKeys ctx t (mem_of_count_le_pos ho_all (mem_of_count_le_pos (fun q => by have := hcnt q; omega) hp)))))
  have hc_disj_new : ∀ p ∈ cancel, p ∉ preNewIn := fun p hp hc =>
    hnew_nw p hc (htw p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t
      (mem_of_count_le_pos ho_all (mem_of_count_le_pos (fun q => by have := hcnt q; omega) hp))))
  let n_ext : BackKeyTree := .leaf (cancel ++ ext_rem ++ preNewIn)
  have hnext_cnt : ∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q := fun q => by
    have := removeSlotKeys?_count hrm_old q; have := hnt_cnt q; simp only [n_ext, BackKeyTree.flatten, List.count_append]; omega
  have hrm_tot_le : ∀ q, cancel.count q ≤ n_ext.flatten.count q := fun q => by
    simp only [n_ext, BackKeyTree.flatten, List.count_append]; omega
  obtain ⟨extIn', hrm'⟩ := removeSlotKeys?_of_count_le cancel n_ext.flatten hrm_tot_le
  have hext'_cnt : ∀ q, extIn'.count q = (absInKeys A' ++ wireIn').count q := fun q => by
    have := removeSlotKeys?_count hrm' q; have := hnext_cnt q; have := hnt_cnt q; have := hext_cnt q; have := hin_eq q; omega
  let t' : BackTree ctx GF := .preWrap pre preNewIn preOldIn preFired preInternal t
  have hplan' : BackTreePlan t' cancel (.preWrap false n_ext n_t) (.preWrap false o_t o_t) :=
    .preWrapFalse pre preNewIn preOldIn preFired preInternal hplan
      (fun p hp hpc => hc_disj_old p hpc hp)
      (fun p hp hpc => hc_disj_new p hpc hp)
      hold_le_nt hnext_cnt
  have hold_ni_t : ∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys := fun k hk hc => by
    rcases List.mem_append.mp hc with hi | hg
    · exact hold_ni k hk (List.mem_append_left _ (htw k (BackTree.internalKeys_sub_writtenKeys ctx t hi)))
    · rcases hgk k hg with hsome | hgg
      · rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        rw [hdisj_pre p.1 (List.mem_append_right _ (hpre_old_fired p hp))] at hsome; simp at hsome
      · exact hold_ni k hk (List.mem_append_right _ hgg)
  have hok_t : ∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
      (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
      SlotMapHasKeys m₀ preNewIn →
      ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
        SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
        (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) := by
    intro m₀ F hdp hdf hnf hhas
    obtain ⟨m', hpr, hex, hal, hdf', hpres, hid⟩ := hpre_ok m₀ F hdp hdf hnf hhas
    refine ⟨m', hpr, hex, hal, hdf', (fun k hk => hpres k fun hc => ?_), hid⟩
    rcases hgk k hk with hsome | hgg
    · simp only [List.mem_append] at hc
      rcases hc with (hi | hf) | ho
      · rw [hdisj_pre k (List.mem_append_left _ hi)] at hsome; simp at hsome
      · rw [hdisj_pre k (List.mem_append_right _ hf)] at hsome; simp at hsome
      · rw [List.mem_map] at ho; rcases ho with ⟨p, hp, rfl⟩
        rw [hdisj_pre p.1 (List.mem_append_right _ (hpre_old_fired p hp))] at hsome; simp at hsome
    · exact hguard_ni_pre k hgg hc
  have hdep' : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A' ++ wireOut) →
      (depSum.preWrap preNewIn (absOutKeys A ++ wireOut)).allows blocked readyOut →
      BackTreeUnblockedOut t' cancel (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked readyOut := by
    intro blocked readyOut hr hall
    exact backDepSummary_preWrap_sound hdep
      (fun q hq => mem_of_count_le_pos (fun r => by have := hcnt r; omega) hq)
      (fun q hq => List.count_pos_iff.mp (by rw [← hout_eq q]; exact List.count_pos_iff.mpr (hr q hq)))
      hall
  have hmem_guardKeys' : ∀ k, (m k).isSome = true ∨ k ∈ guardKeys →
      (m k).isSome = true ∨ k ∈ guardKeys' := fun k h =>
    h.imp id fun hg => List.mem_append_left _ (List.mem_append_right _ hg)
  have hmem_raw_to_guard : ∀ b ∈ t.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst,
      (m k).isSome = true ∨ k ∈ guardKeys' := fun b hb k hk => by
    rcases hraw b hb k hk with hsome | hmem
    · exact Or.inl hsome
    · simp only [List.mem_append] at hmem
      rcases hmem with ((hgg | hw) | hc) | hin
      · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hgg))
      · cases hm : m k with
        | some _ => exact Or.inl (by simp)
        | none => exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr
            ⟨List.mem_append_left _ (List.mem_append_left _ hw), by simp [hm]⟩))
      · cases hm : m k with
        | some _ => exact Or.inl (by simp)
        | none => exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr
            ⟨List.mem_append_left _ (List.mem_append_right _ hc), by simp [hm]⟩))
      · cases hm : m k with
        | some _ => exact Or.inl (by simp)
        | none => exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr
            ⟨List.mem_append_right _ hin, by simp [hm]⟩))
  iexists t', (.preWrap false n_ext n_t), (.preWrap false o_t o_t), false, cancel, extIn'
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, hck, ?_, ?_, ?_, ?_, ?_, ?_, hlen', hrm', hext'_cnt, hplan', ?_, hnd, ?_, ?_,
      hnd_unem, hfn_out, ?_, ?_, ?_, hpop, hdep', ?_, ?_⟩
    · show (fun m₀ => do let m₁ ← pre m₀; t.fn m₁) = (fun m₀ => do let m₁ ← pre m₀; back m₁)
      rw [hfn]
    · simp only [t', BackTree.firedSet, hfs]
    · intro k hk
      simp only [t', BackTree.guardKeys, List.mem_append, List.mem_flatMap, List.mem_filter,
        Bool.and_eq_true] at hk
      rcases hk with (hf | hgt) | ⟨b, ⟨hraw_b, ⟨_, _⟩, _⟩, hkb⟩
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hf))
      · exact hmem_guardKeys' k (hgk k hgt)
      · simp only [BypassSig.guardKeys, List.mem_append] at hkb
        rcases hkb with (hkb1 | hkb2) | hkb3
        · exact hmem_guardKeys' k (hgk k (t.doneFiredKeys_sub_guardKeys
            ((t.rawOwnedBypasses_done_sub (List.mem_append_left _ hraw_b)).1 k hkb1)))
        · rw [List.mem_map] at hkb2; rcases hkb2 with ⟨p, hp, rfl⟩
          exact hmem_guardKeys' p.1 (hgk p.1 (t.postOldOutPairs_fst_sub_guardKeys
            ((t.rawOwnedBypasses_done_sub (List.mem_append_left _ hraw_b)).2 p hp)))
        · exact hmem_raw_to_guard b (t.rawOwnedBypasses_sub_treeBypasses hraw_b) k hkb3
    · intro k hk; simp only [t', BackTree.writtenKeys, List.mem_append] at hk ⊢
      rcases hk with ((h1 | h2) | h3) | h4
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
      · exact Or.inr (htw k h4)
    · exact hbr
    · intro b hb; simp only [owned', t', BackTree.ownedBypasses, List.mem_append, List.mem_filter,
        Bool.and_eq_true] at hb ⊢
      rcases hb with ⟨h1, ha⟩ | ⟨h2, ⟨ha1, ha2⟩, ha3⟩
      · exact Or.inl ⟨hob b h1, ha⟩
      · exact Or.inr ⟨hrob b h2, ⟨ha1, ha2⟩, ha3⟩
    · intro b hb; simp only [rawOwned', t', BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter,
        Bool.and_eq_true] at hb ⊢
      rcases hb with rfl | ⟨h1, ha⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hrob b h1, ha⟩
    · intro b hb; obtain ⟨hmem, hdone, p, hp, hpidle⟩ := hresv b hb
      refine ⟨.tail _ hmem, fun k hk => List.mem_append_left _ (List.mem_append_right _ (hdone k hk)), p, hp, ?_⟩
      rcases List.mem_append.mp hpidle with hg | hc
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg))
      · exact List.mem_append_right _ hc
    · intro ℓ hℓ; simp only [t', BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩ | hl
      · have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
        subst hkl'; simp only [List.mem_map] at hk
        rcases hk with (((h1 | h2) | h3) | ⟨p, hp, hpk⟩)
        · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h1))))
        · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h2))))
        · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr h3))))
        · exact Or.inl ⟨p, by simp [n_ext, BackKeyTree.flatten, hp], hpk⟩
      · rcases hused ℓ hl with ⟨p, hp, hpk⟩ | hw | hm
        · by_cases hpc : p ∈ cancel
          · exact Or.inl ⟨p, by simp [n_ext, BackKeyTree.flatten, hpc], hpk⟩
          · have hpe := oac_removeSlotKeys?_mem_of_not_mem hrm hp hpc
            by_cases hpo : p ∈ preOldIn
            · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_append_right _ (hpk ▸ List.mem_map.mpr ⟨p, hpo, rfl⟩))))
            · have := removeSlotKeys?_count hrm_old p; have := List.count_eq_zero.mpr hpo; have := List.count_pos_iff.mpr hpe
              exact Or.inl ⟨p, by simp [n_ext, BackKeyTree.flatten, List.count_pos_iff.mp (by omega : 0 < ext_rem.count p)], hpk⟩
        · exact Or.inr (Or.inl (List.mem_append_right _ hw))
        · exact Or.inr (Or.inr hm)
    · intro k hk
      refine ⟨fun hc => ?_, fun hf => ?_⟩
      · simp only [t', BackTree.internalKeys, List.mem_append] at hc
        rcases hc with (h1 | h2) | h3
        · exact hc_ni_pre k (hck ▸ hk) (List.mem_append_left _ (List.mem_append_left _ h1))
        · exact hc_ni_pre k (hck ▸ hk) (List.mem_append_right _ h2)
        · exact (hni k hk).1 h3
      · simp only [t', BackTree.firedSet, List.mem_append] at hf
        rcases hf with h4 | h5
        · exact absurd h4 (fun h4' => hc_ni_pre k (hck ▸ hk) (List.mem_append_left _ (List.mem_append_right _ h4')))
        · exact (hni k hk).2 h5
    · exact hco
    · intro q; have h1 := hcnt q; have h2 := hout_eq q; simp only [BackKeyTree.flatten] at *; omega
    · intro q hq hc; simp only [BackKeyTree.flatten] at hq
      simp only [t', BackTree.internalKeys, List.mem_append] at hc
      have hpa : q ∈ cancel ∨ q ∈ absOutKeys A ++ wireOut := by
        have : 0 < cancel.count q + (absOutKeys A ++ wireOut).count q := by rw [hcnt q]; exact List.count_pos_iff.mpr hq
        by_cases hqc : 0 < cancel.count q
        · exact Or.inl (List.count_pos_iff.mp hqc)
        · exact Or.inr (List.count_pos_iff.mp (by omega))
      rcases hc with (h1 | h2) | h3
      · exact hpa.elim (fun hc => hc_ni_pre q.1 (hck ▸ List.mem_map.mpr ⟨q, hc, rfl⟩) (List.mem_append_left _ (List.mem_append_left _ h1)))
          (fun ha => hout_ni_pre q ha (List.mem_append_left _ (List.mem_append_left _ h1)))
      · exact hpa.elim (fun hc => hc_ni_pre q.1 (hck ▸ List.mem_map.mpr ⟨q, hc, rfl⟩) (List.mem_append_right _ h2))
          (fun ha => hout_ni_pre q ha (List.mem_append_right _ h2))
      · exact hout_ni q hq h3
    · intro b hb k hk; simp only [t', BackTree.treeBypasses, List.mem_cons] at hb
      rcases hb with rfl | hbt
      · simp only [preWrapBypassSig, List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have := hin_eq p; have := List.count_pos_iff.mpr hp
        by_cases hpo : p ∈ preOldIn
        · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (hpre_old_fired p hpo))))))
        · have := List.count_eq_zero.mpr hpo
          exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩))
      · rcases hraw b hbt k hk with hsome | hmem
        · exact Or.inl hsome
        · right; simp only [List.mem_append] at hmem
          rcases hmem with ((hgg | hw) | hc) | hin
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hgg))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hw)))
          · exact List.mem_append_left _ (List.mem_append_right _ hc)
          · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
            have := hin_eq p; have := List.count_pos_iff.mpr hp
            by_cases hpo : p ∈ preOldIn
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpo, rfl⟩)))))
            · have := List.count_eq_zero.mpr hpo
              exact List.mem_append_right _ (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩)
    · intro k hk
      simp only [t', BackTree.guardInKeys, List.mem_append, List.mem_flatMap, List.mem_filter] at hk
      rcases hk with hgt | ⟨b, hb_f, hkb⟩
      · exact (hgin k hgt).imp id fun hg => List.mem_append_left _ hg
      · exact (hmem_raw_to_guard b (t.rawOwnedBypasses_sub_treeBypasses hb_f.1) k hkb).imp id
          fun hg => List.mem_append_right _ hg
    · intro k hk; rcases hzero_lf k hk with ⟨hm, hi, hg⟩ | hkc
      · exact Or.inl ⟨hm, List.mem_append_right _ hi, List.mem_append_left _ (List.mem_append_right _ hg)⟩
      · rcases List.mem_append.mp hkc with hck' | hin
        · exact Or.inr (List.mem_append_left _ hck')
        · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
          by_cases hpo : p ∈ preOldIn
          · exact Or.inl ⟨hdisj_pre p.1 (List.mem_append_right _ (hpre_old_fired p hpo)),
              List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hpo, rfl⟩)),
              List.mem_append_left _ (List.mem_append_left _ (hpre_old_fired p hpo))⟩
          · have := hin_eq p; have := List.count_pos_iff.mpr hp; have := List.count_eq_zero.mpr hpo
            exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩))
    · exact partitionable_of_cleanSingle_canon m t' (absInKeys A' ++ wireIn')
        ⟨hpre_int, hpre_old_fired, hpart.cleanWF⟩
  have hrun_ent :
      (□ ∀ (m₀ m' : SlotValMap ctx),
        ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
        WireSlotBag env ctx bridge L γt slotRes preOldIn m') ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t'
        (.preWrap false n_ext n_t) (.preWrap false o_t o_t) false := by
    iintro ⟨#Hc, Hr⟩; iapply BackTreeRun_preWrap_false_mpr
    iexists false, n_ext, n_t, o_t, d_t
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, hpre_old_fired, hne_ne, hpre_idem, hnd_old, hold_ni_t,
        (fun p hp q hq heq => hold_ni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          (List.mem_append_left _ (htw p.1 (heq ▸ BackTree.allOutKeys_sub_writtenKeys ctx t hq)))),
        (fun p hp hw => hold_ni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) (List.mem_append_left _ (htw p.1 hw))),
        (fun p hp hw => hnew_nw p hp (htw p.1 hw)),
        (fun k hk hw => hpf_nw k hk (htw k hw)),
        (fun _ => ⟨fun k hk => hdisj_pre k (List.mem_append_right _ hk),
          (fun p hp => by
            have h1 := hnt_cnt p; have h2 := hext_cnt p; have h3 := hnew_le p hp
            have h0 : cancel.count p = 0 := List.count_eq_zero.mpr fun hpc => hc_disj_new p hpc hp
            omega),
          hold_le_nt, hnext_cnt,
          fun b hb => match hbr b hb with
            | Or.inl hd => Or.inl hd
            | Or.inr hm => hbp_ni b hm⟩),
        (fun hc => by cases hc), hpre_no, hok_t⟩
    isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hc
    · iexact Hr
  ihave Hrun' := hrun_ent $$ [Hrun]
  · isplitl []; · imodintro; iexact Hconv
    · iexact Hrun
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    isplitl []; · itrivial
    isplitl [Hrun']; · iexact Hrun'
    dsimp only [t', BackTree.allPost]
    iintro Hp; iapply Hent_tr; iapply Hpost; iexact Hp
  · simp only [↓reduceIte] at *
    isplitl [Hent Hent_tr]; · iapply Hent_tr; iexact Hent
    isplitl [Hrun']; · iexact Hrun'
    iintro _; itrivial

/-- Wrap an existing `InterpAbsBackSpecWf` with a `BackTree.postWrap` layer (`back; post`),
    supporting arbitrary inner `done : Bool` and general `postOverwrite` (`[]` or transport). -/
theorem InterpAbsBackSpecWf_postWrap {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut wireOut' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wg : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite postInternal : List BackSlotKey)
    (hint_nil : postInternal = [] := by rfl)
    (hov_empty : postOverwrite = [] := by rfl)
    (hne_po : postNewOut ≠ [] → postOldOut ≠ [])
    (hlen_old : postOldOut.length ≤ 1) (hov_sub : ∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst)
    (hclean_new : postOverwrite ≠ [] → ∀ p ∈ postNewOut, p.1 ∈ postOldOut.map Prod.fst)
    (hno_coll : ∀ p ∈ postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
      ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p)
    (hdisj_old : SlotMapDisjoint m (postOldOut.map Prod.fst))
    (hdisj_new : SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []))
    (hold_ng : ∀ p ∈ postOldOut, p.1 ∉ guardKeys ++ guardInKeys)
    (hold_nin : ∀ p ∈ postOldOut, p.1 ∉ (absInKeys A ++ wireIn).map Prod.fst)
    (hnew_nw : ∀ p ∈ postNewOut,
      (p.1 ∉ writtenKeys ∨ (postOverwrite.isEmpty = false ∧ ∃ q ∈ postOldOut, p.1 = q.1 ∧ p ≠ q)) ∧
      p.1 ∉ postInternal)
    (hnew_nin : ∀ p ∈ postNewOut, p.1 ∉ cancelKeys ++ (absInKeys A ++ wireIn).map Prod.fst)
    (hnew_nd : (postNewOut.map Prod.fst).Nodup)
    (hint_nd : ∀ k ∈ postInternal, k ∉ cancelKeys ++ (absOutKeys A ++ wireOut).map Prod.fst)
    (hbp_ni : ∀ b ∈ bypassReqs, b.DoneAt m ∨
      ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)
    (hold_out : ∀ q, postOldOut.count q ≤ (absOutKeys A ++ wireOut).count q)
    (hout_eq : ∀ q, (absOutKeys A' ++ wireOut').count q + postOldOut.count q =
      (absOutKeys A ++ wireOut).count q + postNewOut.count q)
    (hin_eq : ∀ q, (absInKeys A' ++ wireIn).count q = (absInKeys A ++ wireIn).count q)
    (hlen' : A'.entries.length = fs'.length)
    (hpost_no : ∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁)
    (hno_done : ∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ →
      PureRelayEq (post m₁) m₁)
    (hpost_ok : ∀ m₁ F, SlotMapDisjoint m₁ F →
      SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
      (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
      SlotMapHasKeys m₁ postOldOut →
      ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧ SlotMapDisjoint m₂ F ∧
        (∀ k, k ∉ postOverwrite → m₁ k = none → m₂ k = none) ∧
        PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
        (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
          ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩)) :
    let wPost := postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
    let guardKeys' := guardKeys ++ postOldOut.map Prod.fst ++
      (if postOverwrite.isEmpty then postNewOut.map Prod.fst else [])
    let owned' := postWrapBypassSig postOldOut postNewOut postOverwrite ::
      (ownedBypasses.filter fun b => b.guardKeys.all (!wPost.contains ·))
    let rawOwned' := rawOwnedBypasses.filter fun b => b.guardKeys.all (!wPost.contains ·)
    let postOldOutPairs' := postOldOutPairs ++ (if postOverwrite.isEmpty then [] else postOldOut)
    let wg' := if (absInKeys A' ++ wireIn).length ≤ 1 then [] else [absInKeys A' ++ wireIn]
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wg rawOwnedBypasses reservedBypasses m A fs back -∗
    □ (∀ (m₁ m₂ : SlotValMap ctx),
        ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
          SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
          SlotMapHasKeys m₁ postOldOut⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
        WireSlotBag env ctx bridge L γt slotRes postNewOut m₂) -∗
    (InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗
      InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs') -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys' cancelKeys (writtenKeys ++ wPost)
      wireIn wireOut' bypassReqs owned' guardInKeys postOldOutPairs'
      (depSum.postWrap postOldOut postNewOut) wg' rawOwned' reservedBypasses
      m A' fs' (fun m₀ => do let m₁ ← back m₀; post m₁) := by
  intro wPost guardKeys' owned' rawOwned' postOldOutPairs' wg'
  unfold InterpAbsBackSpecWf InterpAbsBackSpec
  iintro ⟨%t, %n_t, %o_t, %d_t, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt, hplan,
      hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩ #Hconv Hent_tr
  icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t m n_t o_t d_t) $$ Hrun with ⟨%ho_all, Hrun⟩
  have hnd_old : (postOldOut.map Prod.fst).Nodup := by
    cases postOldOut with
    | nil => simp
    | cons _ xs => cases xs with | nil => simp | cons _ _ => simp at hlen_old
  have hold_le_ot : ∀ q, postOldOut.count q ≤ o_t.flatten.count q := fun q => by have := hold_out q; have := hcnt q; omega
  have hold_le_all : ∀ q, postOldOut.count q ≤ t.allOutKeys.count q := fun q => Nat.le_trans (hold_le_ot q) (ho_all q)
  have hold_sub_o : ∀ p ∈ postOldOut, p ∈ o_t.flatten := fun p hp => mem_of_count_le_pos hold_le_ot hp
  have hold_sub_all : ∀ p ∈ postOldOut, p ∈ t.allOutKeys := fun p hp => mem_of_count_le_pos hold_le_all hp
  have hold_disj_c : ∀ p ∈ postOldOut, p ∉ cancel := fun p hp hpc => by
    have := hcnt p; have := hold_out p; have := List.count_pos_iff.mpr hp; have := List.count_pos_iff.mpr hpc
    have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem) p; omega
  have hold_disj_ck : ∀ p ∈ postOldOut, p.1 ∉ cancelKeys := fun p hp hckp => by
    rw [← hck, List.mem_map] at hckp; rcases hckp with ⟨q, hq, hqp⟩
    have hpq : p = q := hfn_out p (hold_sub_all p hp) q
      (mem_of_count_le_pos ho_all (mem_of_count_le_pos (fun r => by have := hcnt r; omega) hq)) hqp.symm
    subst hpq; exact hold_disj_c p hp hq
  obtain ⟨o_rem, hrm_o⟩ := removeSlotKeys?_of_count_le postOldOut o_t.flatten hold_le_ot
  let o_ext : BackKeyTree := .leaf (o_rem ++ postNewOut)
  have hoext_cnt : ∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q := fun q => by
    have := removeSlotKeys?_count hrm_o q; simp only [o_ext, BackKeyTree.flatten, List.count_append]; omega
  have hc_disj_old : ∀ p ∈ cancel, p ∉ postOldOut := fun p hpc hp => hold_disj_c p hp hpc
  have hc_le_oext : ∀ q, cancel.count q ≤ o_ext.flatten.count q := fun q => by
    have := hoext_cnt q; have := hcnt q; have := hold_out q; omega
  have hnt_cnt : ∀ q, cancel.count q + extIn.count q = n_t.flatten.count q := fun q => by have := removeSlotKeys?_count hrm q; omega
  have hold_ng_t : ∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys := fun p hp hc => by
    rcases List.mem_append.mp hc with hi | hgi
    · exact hout_ni p (hold_sub_o p hp) hi
    · rcases hgin p.1 hgi with hsome | hgg
      · rw [hdisj_old p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)] at hsome; simp at hsome
      · exact hold_ng p hp (List.mem_append_right _ hgg)
  have hold_ng_guard : ∀ p ∈ postOldOut, p.1 ∉ t.guardKeys := fun p hp hg => by
    rcases hgk p.1 hg with hsome | hgg
    · rw [hdisj_old p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)] at hsome; simp at hsome
    · exact hold_ng p hp (List.mem_append_left _ hgg)
  have hold_nnt : ∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst := fun p hp hmn => by
    rw [List.mem_map] at hmn; rcases hmn with ⟨q, hq, hqp⟩
    have hpn : 0 < cancel.count q + extIn.count q := by
      rw [hnt_cnt q]; exact List.count_pos_iff.mpr hq
    by_cases hqc : 0 < cancel.count q
    · exact hold_disj_ck p hp (hck ▸ List.mem_map.mpr ⟨q, List.count_pos_iff.mp hqc, hqp⟩)
    · have hqe : q ∈ extIn := List.count_pos_iff.mp (by omega)
      have hqa : q ∈ absInKeys A ++ wireIn := List.count_pos_iff.mp (by rw [← hext_cnt q]; exact List.count_pos_iff.mpr hqe)
      exact hold_nin p hp (List.mem_map.mpr ⟨q, hqa, hqp⟩)
  have hnew_nall : ∀ q ∈ postNewOut, q ∉ t.allOutKeys := fun q hq hall => by
    rcases (hnew_nw q hq).1 with hnw | ⟨_, p, hp, hfst, hne⟩
    · exact hnw (htw q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t hall))
    · exact hne (hfn_out q hall p (hold_sub_all p hp) hfst)
  have hnew_ni : ∀ p ∈ postNewOut, p.1 ∉ t.internalKeys := fun p hp hi => by
    rcases (hnew_nw p hp).1 with hnw | ⟨_, q, hq, hfst, _⟩
    · exact hnw (htw p.1 (BackTree.internalKeys_sub_writtenKeys ctx t hi))
    · exact hout_ni q (hold_sub_o q hq) (hfst ▸ hi)
  have hnew_nf : ∀ p ∈ postNewOut, p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst := fun p hp hf => by
    rcases (hnew_nw p hp).1 with hnw | ⟨_, q, hq, hfst, _⟩
    · exact absurd (htw p.1 (oac_firedSet_sub_writtenKeys t hf)) hnw
    · exact List.mem_map.mpr ⟨q, hold_sub_all q hq, hfst.symm⟩
  have hnew_nw_t : ∀ p ∈ postNewOut, postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys := fun p hp he hw => by
    rcases (hnew_nw p hp).1 with hnw | ⟨hne, _⟩
    · exact hnw (htw p.1 hw)
    · rw [he] at hne; cases hne
  have hnew_nnt : ∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst := fun p hp hmn => by
    rw [List.mem_map] at hmn; rcases hmn with ⟨q, hq, hqp⟩
    have hpn : 0 < cancel.count q + extIn.count q := by
      rw [hnt_cnt q]; exact List.count_pos_iff.mpr hq
    by_cases hqc : 0 < cancel.count q
    · exact hnew_nin p hp (List.mem_append_left _ (hck ▸ List.mem_map.mpr ⟨q, List.count_pos_iff.mp hqc, hqp⟩))
    · have hqe : q ∈ extIn := List.count_pos_iff.mp (by omega)
      have hqa : q ∈ absInKeys A ++ wireIn := List.count_pos_iff.mp (by rw [← hext_cnt q]; exact List.count_pos_iff.mpr hqe)
      exact hnew_nin p hp (List.mem_append_right _ (List.mem_map.mpr ⟨q, hqa, hqp⟩))
  let t' : BackTree ctx GF := .postWrap t post postOldOut postNewOut postOverwrite postInternal
  have hplan' : BackTreePlan t' cancel (.postWrap false n_t n_t) (.postWrap false o_ext o_t) :=
    .postWrapFalse post postOldOut postNewOut postOverwrite postInternal hplan
      (fun p hp hpc => hc_disj_old p hpc hp) hold_le_ot hoext_cnt
  obtain ⟨rem_all, hrm_all⟩ := removeSlotKeys?_of_count_le postOldOut t.allOutKeys hold_le_all
  have hfn_out' : ∀ p ∈ t'.allOutKeys, ∀ q ∈ t'.allOutKeys, p.1 = q.1 → p = q := by
    intro p hp q hq heq
    have hall_eq : t'.allOutKeys = rem_all ++ postNewOut := by simp [t', BackTree.allOutKeys, hrm_all]
    rw [hall_eq, List.mem_append] at hp hq
    rcases hp with hpr | hpn <;> rcases hq with hqr | hqn
    · exact hfn_out p (mem_of_count_le_pos (fun r => by have := removeSlotKeys?_count hrm_all r; omega) hpr)
        q (mem_of_count_le_pos (fun r => by have := removeSlotKeys?_count hrm_all r; omega) hqr) heq
    · have hp_all : p ∈ t.allOutKeys := mem_of_count_le_pos
        (fun r => by have := removeSlotKeys?_count hrm_all r; omega) hpr
      rcases (hnew_nw q hqn).1 with hnw | ⟨hne, _⟩
      · exact absurd (heq ▸ htw p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t hp_all)) hnw
      · rw [hov_empty] at hne; cases hne
    · have hq_all : q ∈ t.allOutKeys := mem_of_count_le_pos
        (fun r => by have := removeSlotKeys?_count hrm_all r; omega) hqr
      rcases (hnew_nw p hpn).1 with hnw | ⟨hne, _⟩
      · exact absurd (heq.symm ▸ htw q.1 (BackTree.allOutKeys_sub_writtenKeys ctx t hq_all)) hnw
      · rw [hov_empty] at hne; cases hne
    · exact nodup_fst_unique_pair hnew_nd hpn hqn heq
  have hok_t : ∀ m₁ F, SlotMapDisjoint m₁ F →
      SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
      (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
      SlotMapHasKeys m₁ postOldOut →
      ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧ SlotMapDisjoint m₂ F ∧
        (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
        PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
        (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧ ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩) := by
    intro m₁ F hdf hdn hnf hhas
    obtain ⟨m₂, hpr, hex, hdf', hnone_tr, hid, hov_new⟩ := hpost_ok m₁ F hdf hdn hnf hhas
    refine ⟨m₂, hpr, hex, hdf', (fun k hk => ?_), hid, hov_new⟩
    have hnot_ov : k ∉ postOverwrite := fun hov => by
      have hm := hov_sub k hov
      rw [List.mem_map] at hm; rcases hm with ⟨p, hp, rfl⟩
      exact hold_ng_guard p hp hk
    cases hm1 : m₁ k with
    | none => simp [hnone_tr k hnot_ov hm1]
    | some v => simp [hex k hnot_ov v hm1]
  have hdep' : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A' ++ wireOut') →
      (depSum.postWrap postOldOut postNewOut).allows blocked readyOut →
      BackTreeUnblockedOut t' cancel (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked readyOut := by
    intro blocked readyOut hr hall
    exact backDepSummary_postWrap_sound hdep hold_out
      (fun q hq => by simp [o_ext, BackKeyTree.flatten, hq])
      (fun q hq => by
        have hpos : 0 < cancel.count q + (absOutKeys A' ++ wireOut').count q := by
          have := List.count_pos_iff.mpr hq; omega
        have hc := hc_le_oext q; have ho1 := hoext_cnt q; have hc1 := hcnt q; have hoe := hout_eq q
        exact List.count_pos_iff.mp (by omega))
      (fun q hq => by
        by_cases hqn : q ∈ postNewOut
        · exact Or.inl hqn
        · have h1 := hout_eq q; have h2 := List.count_pos_iff.mpr hq
          have h3 := List.count_eq_zero.mpr hqn
          have h4 := hold_out q
          right; refine ⟨List.count_pos_iff.mp (by omega), fun hqo => ?_⟩
          have h5 := List.count_pos_iff.mpr hqo
          have hnd_aw : ((absOutKeys A ++ wireOut).map Prod.fst).Nodup :=
            nodup_fst_of_count_le hnd_unem (fun r => by have := hcnt r; omega)
          have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_aw) q
          omega)
      hr hall
  iexists t', (.postWrap false n_t n_t), (.postWrap false o_ext o_t), false, cancel, extIn
  isplitr
  · ipureintro
    refine ⟨?_, ?_, ?_, hck, ?_, ?_, ?_, ?_, ?_, ?_, hlen', hrm, (fun q => (hext_cnt q).trans (hin_eq q).symm),
      hplan', ?_, hnd, ?_, ?_, ?_, hfn_out', ?_, ?_, ?_, ?_, hdep', ?_, ?_⟩
    · show (fun m₀ => do let m₁ ← t.fn m₀; post m₁) = (fun m₀ => do let m₁ ← back m₀; post m₁)
      rw [hfn]
    · simp only [t', BackTree.firedSet, hfs]
    · intro k hk; simp only [t', BackTree.guardKeys, guardKeys', List.mem_append] at hk ⊢
      rcases hk with (h1 | h2) | h3
      · exact (hgk k h1).imp id fun hg => Or.inl (Or.inl hg)
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inr (Or.inr h3)
    · intro k hk; simp only [t', BackTree.writtenKeys, wPost, List.mem_append] at hk ⊢
      rcases hk with (((hk | hk) | hk) | hk) | hk
      · exact Or.inl (htw k hk)
      · exact Or.inr (Or.inl (Or.inl (Or.inl hk)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hk)))
      · exact Or.inr (Or.inl (Or.inr hk))
      · exact Or.inr (Or.inr hk)
    · exact hbr
    · intro b hb; simp only [owned', t', BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb ⊢
      rcases hb with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hob b h1, h2⟩
    · intro b hb; simp only [rawOwned', t', BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢
      exact ⟨hrob b hb.1, hb.2⟩
    · intro b hb; obtain ⟨hmem, hdone, p, hp, hpidle⟩ := hresv b hb
      refine ⟨.tail _ hmem, fun k hk => List.mem_append_left _ (List.mem_append_left _ (hdone k hk)), p, hp, ?_⟩
      rcases List.mem_append.mp hpidle with hg | hc
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg))
      · exact List.mem_append_right _ hc
    · intro ℓ hℓ; simp only [t', BackTree.usedLoans, List.mem_append, List.mem_filterMap] at hℓ
      rcases hℓ with ⟨k, hk, hkl⟩ | hl
      · have hkl' : k = .loan ℓ := by cases k <;> simp at hkl ⊢; exact hkl
        subst hkl'; exact Or.inr (Or.inl (List.mem_append_right _ (by simp only [wPost, List.mem_append] at hk ⊢; exact hk)))
      · rcases hused ℓ hl with ⟨p, hp, hpk⟩ | hw | hm
        · exact Or.inl ⟨p, hp, hpk⟩
        · exact Or.inr (Or.inl (List.mem_append_left _ hw))
        · exact Or.inr (Or.inr hm)
    · intro k hk
      refine ⟨fun hc => ?_, fun hf => ?_⟩
      · simp only [t', BackTree.internalKeys, List.mem_append, List.mem_filter] at hc
        rcases hc with (h1 | h2) | ⟨h3, _⟩
        · exact (hni k hk).1 h1
        · exact hint_nd k h2 (List.mem_append_left _ (hck ▸ hk))
        · rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩; rw [List.mem_map] at h3; rcases h3 with ⟨q, hq, hqp⟩
          exact hold_disj_ck q hq (hck ▸ List.mem_map.mpr ⟨p, hp, hqp.symm⟩)
      · simp only [t', BackTree.firedSet] at hf
        have ha := (hni k hk).2 hf
        rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩
        have hpo : p ∉ postOldOut := fun hpm =>
          hold_disj_ck p hpm (hck ▸ hk)
        have hp_rem : p ∈ rem_all := oac_removeSlotKeys?_mem_of_not_mem hrm_all hp hpo
        have hall_eq : t'.allOutKeys = rem_all ++ postNewOut := by simp [t', BackTree.allOutKeys, hrm_all]
        exact List.mem_map.mpr ⟨p, by rw [hall_eq]; exact List.mem_append_left _ hp_rem, rfl⟩
    · intro p hp q hq heq
      have hall_eq : t'.allOutKeys = rem_all ++ postNewOut := by simp [t', BackTree.allOutKeys, hrm_all]
      rw [hall_eq, List.mem_append] at hq
      rcases hq with hqr | hqn
      · exact hco p hp q (mem_of_count_le_pos (xs := rem_all)
          (fun r => by have := removeSlotKeys?_count hrm_all r; omega) hqr) heq
      · have hp_all := mem_of_count_le_pos ho_all (mem_of_count_le_pos (fun r => by have := hcnt r; omega) hp)
        rcases (hnew_nw q hqn).1 with hnw | ⟨hne, _⟩
        · exact absurd (heq ▸ htw p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t hp_all)) hnw
        · rw [hov_empty] at hne; cases hne
    · intro q; have h1 := hcnt q; have h2 := hoext_cnt q; have h3 := hout_eq q
      change cancel.count q + (absOutKeys A' ++ wireOut').count q = o_ext.flatten.count q
      omega
    · dsimp only [BackKeyTree.flatten, o_ext]
      rw [List.map_append, List.nodup_append]
      refine ⟨nodup_fst_of_count_le hnd_unem (fun q => by have := removeSlotKeys?_count hrm_o q; omega), hnew_nd,
        fun k hkr k' hknew heq => by
          subst heq
          rw [List.mem_map] at hkr hknew; rcases hkr with ⟨p, hp, rfl⟩; rcases hknew with ⟨q, hq, hqp⟩
          have hp_o : p ∈ o_t.flatten := mem_of_count_le_pos (fun r => by have := removeSlotKeys?_count hrm_o r; omega) hp
          have hp_all : p ∈ t.allOutKeys := mem_of_count_le_pos ho_all hp_o
          rcases (hnew_nw q hq).1 with hnw | ⟨hne, _⟩
          · exact hnw (hqp ▸ htw p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t hp_all))
          · rw [hov_empty] at hne; cases hne⟩
    · intro q hq hc; simp only [BackKeyTree.flatten, o_ext, List.mem_append] at hq
      simp only [t', BackTree.internalKeys, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hc
      rcases hq with hq_rem | hq_new
      · have hq_o : q ∈ o_t.flatten := mem_of_count_le_pos (fun r => by have := removeSlotKeys?_count hrm_o r; omega) hq_rem
        have hq_all : q ∈ t.allOutKeys := mem_of_count_le_pos ho_all hq_o
        have hq_nold : q ∉ postOldOut := fun hqo => by
          have := removeSlotKeys?_count hrm_o q; have := List.count_pos_iff.mpr hq_rem; have := List.count_pos_iff.mpr hqo
          have := nodup_count_le_one (nodup_of_nodup_map Prod.fst hnd_unem) q; omega
        rcases hc with (h1 | h2) | ⟨h3, _⟩
        · exact hout_ni q hq_o h1
        · have : 0 < cancel.count q + (absOutKeys A ++ wireOut).count q := by rw [hcnt q]; exact List.count_pos_iff.mpr hq_o
          by_cases hqc : 0 < cancel.count q
          · exact hint_nd q.1 h2 (List.mem_append_left _ (hck ▸ List.mem_map.mpr ⟨q, List.count_pos_iff.mp hqc, rfl⟩))
          · exact hint_nd q.1 h2 (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.count_pos_iff.mp (by omega), rfl⟩))
        · rw [List.mem_map] at h3; rcases h3 with ⟨p, hp, hqp⟩
          exact hq_nold ((hfn_out q hq_all p (hold_sub_all p hp) hqp.symm) ▸ hp)
      · rcases hc with (h1 | h2) | ⟨_, hnot⟩
        · exact hnew_ni q hq_new h1
        · exact (hnew_nw q hq_new).2 h2
        · rw [List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hq_new, rfl⟩)] at hnot; cases hnot
    · intro b hb k hk; simp only [t', BackTree.treeBypasses, List.mem_cons] at hb
      rcases hb with rfl | hbt
      · simp only [postWrapBypassSig, List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        right; simp only [wPost, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))))))
      · rcases hraw b hbt k hk with hs | hm; · exact Or.inl hs
        · right; simp only [guardKeys', List.mem_append] at hm ⊢
          rcases hm with ((hg | hw) | hc) | hin
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hg))))
          · exact Or.inl (Or.inl (Or.inr (Or.inl hw)))
          · exact Or.inl (Or.inr hc)
          · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
            exact Or.inr (List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by rw [hin_eq p]; exact List.count_pos_iff.mpr hp), rfl⟩)
    · intro k hk; exact hgin k hk
    · intro p hp; simp only [t', BackTree.postOldOutPairs, postOldOutPairs', List.mem_append] at hp ⊢
      exact hp.imp (hpop p) id
    · intro k hk; dsimp only [t', BackTree.zeroFiredLeafInKeys] at hk
      rcases hzero_lf k hk with ⟨hm, hi, hg⟩ | hkc
      · exact Or.inl ⟨hm, List.mem_append_left _ (List.mem_append_left _ hi),
          List.mem_append_left _ (List.mem_append_left _ hg)⟩
      · rcases List.mem_append.mp hkc with hck' | hin
        · exact Or.inr (List.mem_append_left _ hck')
        · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
          exact Or.inr (List.mem_append_right _ (List.mem_map.mpr
            ⟨p, List.count_pos_iff.mp (by rw [hin_eq p]; exact List.count_pos_iff.mpr hp), rfl⟩))
    · exact partitionable_of_cleanSingle_canon m t' (absInKeys A' ++ wireIn)
        ⟨hint_nil, (fun p hp => BackTree.allOutKeys_sub_writtenKeys ctx t (hold_sub_all p hp)),
         hov_sub, hclean_new, hpart.cleanWF⟩
  have hrun_ent :
      (□ ∀ (m₁ m₂ : SlotValMap ctx),
        ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
          SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
          SlotMapHasKeys m₁ postOldOut⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
        WireSlotBag env ctx bridge L γt slotRes postNewOut m₂) ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t'
        (.postWrap false n_t n_t) (.postWrap false o_ext o_t) false := by
    iintro ⟨#Hc, Hr⟩; iapply BackTreeRun_postWrap_false_mpr
    iexists false, n_t, o_ext, o_t, d_t
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, hlen_old, hne_po, hnd_old, hov_sub, hold_ng_t, hold_nnt,
        (fun p hp => ⟨hnew_ni p hp, hnew_nf p hp, hnew_nw_t p hp⟩),
        hnew_nnt,
        (fun p hp q hq heq => hfn_out p (hold_sub_all p hp) q hq heq),
        (fun k hk => by rw [hov_empty] at hk; cases hk),
        hold_le_all,
        (fun q hq => by have h0 : t.allOutKeys.count q = 0 := List.count_eq_zero.mpr (hnew_nall q hq); omega),
        (fun p hp q hq hov heq m' ⟨a, hmq⟩ => hno_coll p (hpop p hp) q hq hov heq m' ⟨a, hmq⟩),
        (fun _ => ⟨hdisj_old, hdisj_new, hold_le_ot, ho_all, hoext_cnt, fun b hb =>
          match hbr b hb with
          | Or.inl hd => Or.inl hd
          | Or.inr hm => hbp_ni b hm⟩),
        (fun hc => by cases hc), hpost_no, hno_done, hok_t⟩
    isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hc
    · iexact Hr
  ihave Hrun' := hrun_ent $$ [Hrun]
  · isplitl []; · imodintro; iexact Hconv
    · iexact Hrun
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte] at *
    isplitl []; · itrivial
    isplitl [Hrun']; · iexact Hrun'
    dsimp only [t', BackTree.allPost]
    iintro Hp; iapply Hent_tr; iapply Hpost; iexact Hp
  · simp only [↓reduceIte] at *
    isplitl [Hent Hent_tr]; · iapply Hent_tr; iexact Hent
    isplitl [Hrun']; · iexact Hrun'
    iintro _; itrivial

/-- Wrap an existing `InterpAbsBackSpecWf` with a `BackTree.scopedPreWrap` layer (`wrapFn`),
    supporting arbitrary inner `done : Bool` and explicit coercion transport. -/
theorem InterpAbsBackSpecWf_scopedPreWrap {isDirect : Bool}
    {firedSet guardKeys cancelKeys writtenKeys : List BackSlotKey}
    {wireIn wireOut wireIn' : List (BackSlotKey × SymTy)}
    {bypassReqs ownedBypasses : List BypassSig}
    {guardInKeys : List BackSlotKey} {postOldOutPairs : List (BackSlotKey × SymTy)}
    {depSum : BackDepSummary} {wg : List (List (BackSlotKey × SymTy))}
    {rawOwnedBypasses reservedBypasses : List BypassSig}
    {m : SlotValMap ctx} {A A' : RegionAbs} {fs fs' : List AbsEntryFrac}
    {back : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy))
    (preOf : SlotValMap ctx → SlotValMap ctx) (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx)
    (hnd_c : (coercions.map Prod.fst).Nodup) (hne_c : ∀ c ∈ coercions, c.2.1 ≠ c.2.2)
    (hdisj_c : SlotMapDisjoint m (coercions.map Prod.fst))
    (hc_ngw : ∀ c ∈ coercions, c.1 ∉ writtenKeys ++ guardKeys)
    (hbp_nc : ∀ b ∈ bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst)
    (hc_uniq_in : ∀ c ∈ coercions, ∀ p ∈ absInKeys A ++ wireIn, p.1 = c.1 → p = (c.1, c.2.2))
    (hc_cnt_in : ∀ c ∈ coercions, (absInKeys A ++ wireIn).count (c.1, c.2.2) ≤ 1)
    (hused_c : ∀ c ∈ coercions, ∀ ℓ, c.1 = .loan ℓ → (c.1, c.2.2) ∈ absInKeys A ++ wireIn)
    (hin_eq : ∀ q, (absInKeys A' ++ wireIn').count q +
        ((coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)).map fun c => (c.1, c.2.2)).count q =
      (absInKeys A ++ wireIn).count q +
        ((coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)).map fun c => (c.1, c.2.1)).count q)
    (hout_eq : ∀ q, (absOutKeys A' ++ wireOut).count q = (absOutKeys A ++ wireOut).count q)
    (hlen' : A'.entries.length = fs'.length)
    (hwrap_fn : ∀ m₀, wrapFn m₀ = (do let m' ← back (preOf m₀); pure (restoreOf m₀ m')))
    (hpre_eq : ∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k)
    (hpre_none : ∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none)
    (hrestore : ∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
      (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧ (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1)) :
    let owned' := ownedBypasses.filter fun b => b.guardKeys.all (!(coercions.map Prod.fst).contains ·)
    let rawOwned' := rawOwnedBypasses.filter fun b => b.guardKeys.all (!(coercions.map Prod.fst).contains ·)
    let wg' := if (absInKeys A' ++ wireIn').length ≤ 1 then [] else [absInKeys A' ++ wireIn']
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn wireOut bypassReqs ownedBypasses
      guardInKeys postOldOutPairs depSum wg rawOwnedBypasses reservedBypasses m A fs back -∗
    □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)), ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
        WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) -∗
    □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
        ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧ (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
        WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
        WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) -∗
    (InterpAbsEntriesF env L Γ Γ_symB S γt A.entries fs -∗ InterpAbsEntriesF env L Γ Γ_symB S γt A'.entries fs') -∗
    InterpAbsBackSpecWf env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
      isDirect firedSet guardKeys cancelKeys writtenKeys wireIn' wireOut bypassReqs owned'
      guardInKeys postOldOutPairs (depSum.scopedPreWrap coercions) wg' rawOwned' reservedBypasses
      m A' fs' wrapFn := by
  intro owned' rawOwned' wg'
  unfold InterpAbsBackSpecWf InterpAbsBackSpec
  iintro ⟨%t, %n_t, %o_t, %d_t, %cancel, %extIn,
    %⟨hfn, hfs, hgk, hck, htw, hbr, hob, hrob, hresv, hused, hlen, hrm, hext_cnt, hplan,
      hni, hnd, hco, hcnt, hnd_unem, hfn_out, hout_ni, hraw, hgin, hpop, hdep,
      hzero_lf, hpart⟩,
    Hent, Hrun, Hpost⟩ #Hfwd #Hbak Hent_tr
  icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t m n_t o_t d_t) $$ Hrun with ⟨%ho_all, Hrun⟩
  have hnt_cnt : ∀ q, cancel.count q + extIn.count q = n_t.flatten.count q := fun q => by have := removeSlotKeys?_count hrm q; omega
  have hc_disj_c : ∀ c ∈ coercions, ∀ p ∈ cancel, p.1 ≠ c.1 := fun c hc p hp hpc =>
    hc_ngw c hc (List.mem_append_left _ (hpc ▸ htw p.1 (BackTree.allOutKeys_sub_writtenKeys ctx t
      (mem_of_count_le_pos ho_all (mem_of_count_le_pos (fun q => by have := hcnt q; omega) hp)))))
  let cs_rem := coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)
  have hcs_sub : ∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten := fun c hc => by
    rw [List.mem_filter] at hc
    have hm_ext : (c.1, c.2.2) ∈ extIn := List.count_pos_iff.mp (by rw [hext_cnt]; exact List.count_pos_iff.mpr (List.contains_iff_mem.mp hc.2))
    exact ⟨hc.1, List.count_pos_iff.mp (by rw [← hnt_cnt]; have := List.count_pos_iff.mpr hm_ext; omega)⟩
  have hcs_cov : ∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem := fun c hc hnt => by
    rw [List.mem_filter]; refine ⟨hc, List.contains_iff_mem.mpr ?_⟩
    have hc0 : cancel.count (c.1, c.2.2) = 0 := List.count_eq_zero.mpr fun hm => hc_disj_c c hc _ hm rfl
    have hext_pos : 0 < extIn.count (c.1, c.2.2) := by have := hnt_cnt (c.1, c.2.2); have := List.count_pos_iff.mpr hnt; omega
    exact List.count_pos_iff.mp (by rw [← hext_cnt]; exact hext_pos)
  have hcs_nd : (cs_rem.map Prod.fst).Nodup := by
    have aux : ∀ l : List (BackSlotKey × SymTy × SymTy), (l.map Prod.fst).Nodup →
        ∀ p : BackSlotKey × SymTy × SymTy → Bool, ((l.filter p).map Prod.fst).Nodup := fun l hl p => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at hl; rw [List.filter_cons]; split
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => hl.1 (by rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩; exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyx⟩), ih hl.2⟩
        · exact ih hl.2
    exact aux coercions hnd_c _
  have hc_uniq_nt : ∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2) := fun c hc p hp hpc => by
    have hc0 : cancel.count p = 0 := List.count_eq_zero.mpr fun hm => hc_disj_c c hc p hm hpc
    have hext_pos : 0 < extIn.count p := by
      have := hnt_cnt p; have := List.count_pos_iff.mpr hp; omega
    have haw : p ∈ absInKeys A ++ wireIn := List.count_pos_iff.mp (by rw [← hext_cnt]; exact hext_pos)
    exact hc_uniq_in c hc p haw hpc
  have hc_cnt_nt : ∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1 := fun c hc => by
    have hc0 : cancel.count (c.1, c.2.2) = 0 := List.count_eq_zero.mpr fun hm => hc_disj_c c hc _ hm rfl
    have := hnt_cnt (c.1, c.2.2); have := hext_cnt (c.1, c.2.2); have := hc_cnt_in c hc; omega
  let cs_old_pairs := cs_rem.map fun c => (c.1, c.2.2)
  let cs_new_pairs := cs_rem.map fun c => (c.1, c.2.1)
  have hcs_le_nt : ∀ q, cs_old_pairs.count q ≤ n_t.flatten.count q := fun q => by
    by_cases hq : q ∈ cs_old_pairs
    · have hnd_pairs : cs_old_pairs.Nodup := by
        have hcomp : cs_old_pairs.map Prod.fst = cs_rem.map Prod.fst := by
          simp [cs_old_pairs, List.map_map, Function.comp_def]
        exact nodup_of_nodup_map Prod.fst (hcomp ▸ hcs_nd)
      have h1 := nodup_count_le_one hnd_pairs q
      rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
      have hmem := (hcs_sub c hc).2
      have := List.count_pos_iff.mpr hmem; omega
    · simp [List.count_eq_zero.mpr hq]
  obtain ⟨n_base, hrm_cs⟩ := removeSlotKeys?_of_count_le cs_old_pairs n_t.flatten hcs_le_nt
  let n_ext : BackKeyTree := .leaf (n_base ++ cs_new_pairs)
  have hnext_cnt : ∀ q, n_ext.flatten.count q + cs_old_pairs.count q = n_t.flatten.count q + cs_new_pairs.count q := fun q => by
    have := removeSlotKeys?_count hrm_cs q
    simp only [n_ext, BackKeyTree.flatten, List.count_append]; omega
  have hc_disj_cs : ∀ p ∈ cancel, p ∉ cs_old_pairs := fun p hpc hp => by
    rw [List.mem_map] at hp; rcases hp with ⟨c, hc, hcp⟩
    exact hc_disj_c c (hcs_sub c hc).1 p hpc (congrArg Prod.fst hcp.symm)
  have hc_le_next : ∀ q, cancel.count q ≤ n_ext.flatten.count q := fun q => by
    by_cases hqc : q ∈ cancel
    · have h0 : cs_old_pairs.count q = 0 := List.count_eq_zero.mpr (hc_disj_cs q hqc)
      have := hnext_cnt q; have := hnt_cnt q; omega
    · simp [List.count_eq_zero.mpr hqc]
  obtain ⟨extIn', hrm'⟩ := removeSlotKeys?_of_count_le cancel n_ext.flatten hc_le_next
  have hext'_cnt : ∀ q, extIn'.count q = (absInKeys A' ++ wireIn').count q := fun q => by
    have h1 := removeSlotKeys?_count hrm' q
    have h2 := hnext_cnt q; have h3 := hnt_cnt q; have h4 := hext_cnt q; have h5 := hin_eq q
    simp only [cs_old_pairs, cs_new_pairs, cs_rem] at h2; omega
  let t' : BackTree ctx GF := .scopedPreWrap wrapFn coercions t
  have hplan' : BackTreePlan t' cancel (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) :=
    .scopedPreWrap wrapFn coercions cs_rem hplan
      (fun c hc => ⟨(hcs_sub c hc).1,
        (fun hm => hc_disj_c c (hcs_sub c hc).1 _ hm rfl),
        (fun hm => hc_disj_c c (hcs_sub c hc).1 _ hm rfl)⟩)
      hnext_cnt
  have hc_ni_t : ∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys := fun c hc mem => by
    simp only [List.mem_append] at mem
    rcases mem with (hi | hw) | hg
    · exact hc_ngw c hc (List.mem_append_left _ (htw c.1 (BackTree.internalKeys_sub_writtenKeys ctx t hi)))
    · exact hc_ngw c hc (List.mem_append_left _ (htw c.1 hw))
    · rcases hgk c.1 hg with hsome | hgg
      · rw [hdisj_c c.1 (List.mem_map.mpr ⟨c, hc, rfl⟩)] at hsome; simp at hsome
      · exact hc_ngw c hc (List.mem_append_right _ hgg)
  have hdep' : ∀ blocked readyOut, (∀ q ∈ readyOut, q ∈ absOutKeys A' ++ wireOut) →
      (depSum.scopedPreWrap coercions).allows blocked readyOut →
      BackTreeUnblockedOut t' cancel (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked readyOut := by
    intro blocked readyOut hr hall
    exact backDepSummary_scopedPreWrap_sound hnd_c hdep
      (fun q hq => List.count_pos_iff.mp (by rw [← hout_eq q]; exact List.count_pos_iff.mpr (hr q hq)))
      hall
  have hin_fst_sub : ∀ p ∈ absInKeys A ++ wireIn, p.1 ∈ (absInKeys A' ++ wireIn').map Prod.fst := by
    intro p hp
    by_cases hc : p.1 ∈ coercions.map Prod.fst
    · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      have hpeq := hc_uniq_in c hc p hp hce.symm
      subst hpeq
      have hc_rem : c ∈ cs_rem := List.mem_filter.mpr ⟨hc, List.contains_iff_mem.mpr hp⟩
      have h1 := hin_eq (c.1, c.2.1)
      have hpos : 0 < ((coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)).map
          fun c => (c.1, c.2.1)).count (c.1, c.2.1) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc_rem, rfl⟩)
      have h0 : ((coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)).map
          fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
        have heqc := nodup_map_fst_eq hnd_c (List.mem_filter.mp hc').1 hc
          (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
        subst heqc; exact hne_c c' (List.mem_filter.mp hc').1 (congrArg Prod.snd hce').symm
      exact List.mem_map.mpr ⟨(c.1, c.2.1), List.count_pos_iff.mp (by omega), rfl⟩
    · have h0 : ((coercions.filter fun c => (absInKeys A ++ wireIn).contains (c.1, c.2.2)).map
          fun c => (c.1, c.2.2)).count p = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc', hce⟩
        exact hc (hce ▸ List.mem_map.mpr ⟨c, (List.mem_filter.mp hc').1, rfl⟩)
      have := hin_eq p; have := List.count_pos_iff.mpr hp
      exact List.mem_map.mpr ⟨p, List.count_pos_iff.mp (by omega), rfl⟩
  iexists t', (.scopedPreWrap n_ext n_t), (.scopedPreWrap o_t o_t), false, cancel, extIn'
  isplitr
  · ipureintro
    refine ⟨rfl, hfs, hgk, hck, htw, hbr, ?_, ?_, hresv, ?_, hlen', hrm', hext'_cnt, hplan', hni, hnd, hco,
      (fun q => by have h1 := hcnt q; have h2 := hout_eq q; simp only [BackKeyTree.flatten] at *; omega),
      (by simpa only [BackKeyTree.flatten] using hnd_unem), hfn_out, hout_ni, ?_, hgin, hpop, hdep', ?_, ?_⟩
    · intro b hb; simp only [owned', t', BackTree.ownedBypasses, List.mem_filter] at hb ⊢; exact ⟨hob b hb.1, hb.2⟩
    · intro b hb; simp only [rawOwned', t', BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢; exact ⟨hrob b hb.1, hb.2⟩
    · intro ℓ hℓ; simp only [t', BackTree.usedLoans, List.mem_append, List.mem_filterMap, List.mem_map] at hℓ
      rcases hℓ with ⟨k, ⟨c, hc, rfl⟩, hkl⟩ | hl
      · have hkl' : c.1 = .loan ℓ := by cases hck' : c.1 <;> simp [hck'] at hkl ⊢; exact hkl
        have hcr : c ∈ cs_rem := List.mem_filter.mpr ⟨hc, List.contains_iff_mem.mpr (hused_c c hc ℓ hkl')⟩
        exact Or.inl ⟨(c.1, c.2.1), List.mem_append_right _ (List.mem_map.mpr ⟨c, hcr, rfl⟩), hkl'⟩
      · rcases hused ℓ hl with ⟨p, hp, hpk⟩ | hw | hm
        · by_cases hpo : p ∈ cs_old_pairs
          · rw [List.mem_map] at hpo; rcases hpo with ⟨c, hc, rfl⟩
            exact Or.inl ⟨(c.1, c.2.1), List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩), hpk⟩
          · have := removeSlotKeys?_count hrm_cs p; have := List.count_eq_zero.mpr hpo; have := List.count_pos_iff.mpr hp
            exact Or.inl ⟨p, List.mem_append_left _ (List.count_pos_iff.mp (by omega : 0 < n_base.count p)), hpk⟩
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr hm)
    · intro b hb k hk
      rcases hraw b hb k hk with hsome | hmem; · exact Or.inl hsome
      · right; simp only [List.mem_append] at hmem ⊢
        rcases hmem with ((hg | hw) | hc) | hin
        · exact Or.inl (Or.inl (Or.inl hg))
        · exact Or.inl (Or.inl (Or.inr hw))
        · exact Or.inl (Or.inr hc)
        · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
          exact Or.inr (hin_fst_sub p hp)
    · intro k hk; rcases hzero_lf k hk with ⟨hm, hi, hg⟩ | hkc
      · exact Or.inl ⟨hm, hi, hg⟩
      · rcases List.mem_append.mp hkc with hck' | hin
        · exact Or.inr (List.mem_append_left _ hck')
        · rw [List.mem_map] at hin; rcases hin with ⟨p, hp, rfl⟩
          exact Or.inr (List.mem_append_right _ (hin_fst_sub p hp))
    · exact partitionable_of_cleanSingle_canon m t' (absInKeys A' ++ wireIn') hpart.cleanWF
  have hrun_ent :
      (□ ∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)), ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
      (□ ∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
          ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧ (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t n_t o_t d_t ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t' (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) false := by
    iintro ⟨#Hf1, #Hb1, Hr⟩; iapply BackTreeRun_scopedPreWrap_false_mpr
    iexists n_ext, n_t, o_t, d_t, cs_rem, preOf, restoreOf
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, hnd_c, hne_c, hc_ni_t,
        (fun c hc q hq heq => hc_ngw c hc (List.mem_append_left _ (htw c.1 (heq ▸ BackTree.allOutKeys_sub_writtenKeys ctx t hq)))),
        (fun b hb k hk => by
          rcases hbr b hb with hd | hm
          · intro hkc
            have hnone := hdisj_c k hkc
            simp only [BypassSig.doneKeys, List.mem_append] at hk
            rcases hk with hf | ho
            · have hsome := hd.1 k hf; rw [hnone] at hsome; cases hsome
            · rw [List.mem_map] at ho; rcases ho with ⟨p, hp, rfl⟩
              have hsome := (hd.2 p hp).1
              rw [hnone] at hsome; cases hsome
          · exact hbp_nc b hm k hk),
        hcs_sub, hcs_cov, hcs_nd, hc_uniq_nt, hc_cnt_nt, hnext_cnt,
        (fun m₀ => by rw [hfn]; exact hwrap_fn m₀), hpre_eq, hpre_none, hrestore⟩
    isplitl []; · imodintro; iexact Hf1
    isplitl []; · imodintro; iexact Hb1
    iexact Hr
  ihave Hrun' := hrun_ent $$ [Hrun]
  · isplitl []; · imodintro; iexact Hfwd
    isplitl []; · imodintro; iexact Hbak
    iexact Hrun
  cases isDirect
  · simp only [Bool.false_eq_true, ↓reduceIte] at *; isplitl []; · itrivial
    isplitl [Hrun']; · iexact Hrun'
    dsimp only [t', BackTree.allPost]; iintro Hp; iapply Hent_tr; iapply Hpost; iexact Hp
  · simp only [↓reduceIte] at *; isplitl [Hent Hent_tr]; · iapply Hent_tr; iexact Hent
    isplitl [Hrun']; · iexact Hrun'
    iintro _; itrivial

end WrapperCombinators

/-! ## Section 3: Silent Kernel Sanity Canaries -/

section ComposeCanaries

variable {krate : Crate} {fd : FunDecl}

private example
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) : True := by
  let _ := @InterpAbsBackSpecWf.to_spec T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf.of_init T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf.of_direct T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_extends T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_compose T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_compose_rl T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_compose_lr T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_compose_disjoint T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_preWrap T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_postWrap T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  let _ := @InterpAbsBackSpecWf_scopedPreWrap T _ GF hlc _ _ _ Eff pc krate fd env ctx bridge L Γ Γ_symB S γt slotRes MSpecs
  trivial

end ComposeCanaries

end AbsComposeAndWrappers

end Aeneas.IrisWP
