/-
  Core `BackTree_exec_step` Branch Lemmas (`leaf`, `compose`, `bypass`, `preWrap`)
  (`Aeneas.IrisWP.OwnStateBackTreeSteps`).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackTreeRun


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

section BackTreeSemantics

omit [LLBCBaseGS GF] in
theorem allOutKeys_sub_writtenKeys_local {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (q : BackSlotKey × SymTy), q ∈ t.allOutKeys → q.1 ∈ t.writtenKeys
  | .leaf u, q, hq => List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  | .compose t₁ t₂, q, hq | .seq t₁ t₂, q, hq => by
    simp only [BackTree.allOutKeys, List.mem_append] at hq
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hq.imp (allOutKeys_sub_writtenKeys_local t₁ q) (allOutKeys_sub_writtenKeys_local t₂ q)
  | .preWrap _ _ _ _ _ t, q, hq =>
    List.mem_append_right _ (allOutKeys_sub_writtenKeys_local t q hq)
  | .postWrap t _ postOldOut postNewOut _ _, q, hq => by
    simp only [BackTree.allOutKeys, List.mem_append] at hq
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hq with h1 | h2
    · cases hrm : removeSlotKeys? postOldOut t.allOutKeys with
      | none =>
        rw [hrm, Option.getD_none] at h1
        exact Or.inl (Or.inl (Or.inl (Or.inl (allOutKeys_sub_writtenKeys_local t q h1))))
      | some rem =>
        rw [hrm, Option.getD_some] at h1
        have hq_sub : q ∈ t.allOutKeys := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrm q; have := List.count_pos_iff.mpr h1; omega)
        exact Or.inl (Or.inl (Or.inl (Or.inl (allOutKeys_sub_writtenKeys_local t q hq_sub))))
    · exact Or.inr (List.mem_map.mpr ⟨q, h2, rfl⟩)
  | .scopedPreWrap _ _ t, q, hq => allOutKeys_sub_writtenKeys_local t q hq
  | .bypass _ _ _, _, hq => by cases hq

omit [LLBCBaseGS GF] in
def bypassDoneBool {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (b : BypassSig) : Bool :=
  (b.firedKeys.all fun k => (m k).isSome) &&
    (b.overOldPairs.all fun p => (m p.1).isSome && !(m.getTyped? p.1 p.2).isSome)

omit [LLBCBaseGS GF] in
theorem bypassDoneBool_eq_true_iff {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (m : SlotValMap ctx) (b : BypassSig) :
    bypassDoneBool m b = true ↔ b.DoneAt m := by
  simp only [bypassDoneBool, BypassSig.DoneAt, SlotMapAllFired, SlotMapOverwritten,
    List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', SlotMapHasKey, Bool.eq_false_iff]

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

omit [LLBCBaseGS GF] in
theorem BackTree.internalKeys_sub_writtenKeys :
    ∀ (t : BackTree ctx GF) {k : BackSlotKey}, k ∈ t.internalKeys → k ∈ t.writtenKeys
  | .leaf u, _, hk => List.mem_append_left _ (List.mem_append_left _ hk)
  | .compose t₁ t₂, _, hk => by
    simp only [BackTree.internalKeys, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hk.imp (BackTree.internalKeys_sub_writtenKeys t₁) (BackTree.internalKeys_sub_writtenKeys t₂)
  | .seq t₁ t₂, _, hk => by
    simp only [BackTree.internalKeys, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hk.imp (BackTree.internalKeys_sub_writtenKeys t₁) (BackTree.internalKeys_sub_writtenKeys t₂)
  | .preWrap _ _ _ _ _ t, _, hk => by
    simp only [BackTree.internalKeys, List.mem_append] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hk with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (BackTree.internalKeys_sub_writtenKeys t h3)
  | .postWrap t _ _ _ _ _, _, hk => by
    simp only [BackTree.internalKeys, List.mem_append, List.mem_filter] at hk
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hk with (h1 | h2) | ⟨h3, _⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.internalKeys_sub_writtenKeys t h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inr h3)
  | .scopedPreWrap _ _ t, _, hk => BackTree.internalKeys_sub_writtenKeys t hk
  | .bypass _ _ _, _, hk => hk

theorem list_filter_contains_nil {α : Type} [BEq α] (l : List α) :
    l.filter ([].contains ·) = [] := by simp

theorem nodup_map_fst_eq {α β : Type} :
    ∀ {l : List (α × β)} {x y : α × β}, (l.map Prod.fst).Nodup → x ∈ l → y ∈ l → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | _ :: xs, x, y, hnd, hx, hy, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hxs <;> rcases List.mem_cons.mp hy with rfl | hys
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hys, heq.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨x, hxs, heq⟩) hnd.1
    · exact nodup_map_fst_eq hnd.2 hxs hys heq

abbrev BackTreeStepStmt (t : BackTree ctx GF) : Prop :=
  ∀ (m_in : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
    (extNeed remNeed remSelf extEdge : List (BackSlotKey × SymTy)) (F watch : List BackSlotKey)
    (TermPost' : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
    ⊢ (⌜SlotMapDisjoint m_in F ∧ (∀ k ∈ F, k ∉ t.writtenKeys) ∧
        SlotMapDisjoint m_in watch ∧ (∀ k ∈ watch, t.KeyNonInterf k) ∧
        (∀ k ∈ watch, k ∉ remNeed.map Prod.fst) ∧
        SlotMapDisjoint m_in (remNeed.map Prod.fst) ∧
        (∀ k ∈ remNeed.map Prod.fst, t.KeyNonInterf k) ∧
        (remNeed.map Prod.fst).Nodup ∧
        (∀ p ∈ remNeed, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
        removeSlotKeys? remNeed need.flatten = some extNeed ∧
        BackTreePlan t remSelf need unemOut ∧
        (∀ q, remNeed.count q = remSelf.count q + extEdge.count q) ∧
        (∀ p ∈ extEdge, p ∉ unemOut.flatten) ∧
        (∀ b ∈ t.bypassReqs, BypassReady m_in b)⌝ -∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m_in t need unemOut done -∗
      NaPool γt (↑unsyncN) -∗
      WireSlotBag env ctx bridge L γt slotRes extNeed m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (t.fn m_in) Ψ -∗
      |={⊤}=> ∃ m_out : SlotValMap ctx,
        BackTreeExecPost env ctx bridge L γt slotRes MSpecs t m_in need unemOut done
          remNeed remSelf extEdge F watch m_out ∗
        Ψ m_out)

omit [LLBCBaseGS GF] in
theorem bypassReady_of_extends_except_pair {m₁ m₂ : SlotValMap ctx} {over : List BackSlotKey}
    (hext : SlotMapExtendsExcept over m₁ m₂) {b : BypassSig}
    (hno : ∀ k ∈ b.guardKeys, k ∉ over)
    (hguard : ∀ k ∈ b.guardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (hb : BypassReady m₁ b) :
    BypassReady m₂ b :=
  BypassReady.of_extends_except_pair_guard hguard (fun p hp his hno_p => by
    have hnov := hno p.1 (by
      simp only [BypassSig.guardKeys, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp his
    have hm2 := hext p.1 hnov v hv
    refine ⟨by simp [hm2], fun hhas => hno_p ?_⟩
    unfold SlotMapHasKey SlotValMap.getTyped? at hhas ⊢
    rwa [hm2, ← hv] at hhas) hb

omit [LLBCBaseGS GF] in
theorem bypassReady_of_extends_except {m₁ m₂ : SlotValMap ctx} {over : List BackSlotKey}
    (hext : SlotMapExtendsExcept over m₁ m₂) {t : BackTree ctx GF}
    (hno : ∀ k ∈ t.bypassGuardKeys, k ∉ over)
    (hguard : ∀ k ∈ t.bypassGuardKeys, (m₂ k).isSome = (m₁ k).isSome)
    (hb : ∀ b ∈ t.bypassReqs, BypassReady m₁ b) :
    ∀ b ∈ t.bypassReqs, BypassReady m₂ b := fun b hmem =>
  bypassReady_of_extends_except_pair (ctx := ctx) hext
    (fun k hk => hno k (List.mem_flatMap.mpr ⟨b, hmem, hk⟩))
    (fun k hk => hguard k (List.mem_flatMap.mpr ⟨b, hmem, hk⟩))
    (hb b hmem)

omit [LLBCBaseGS GF] in
theorem removeSlotKey?_sublist {x : BackSlotKey × SymTy} :
    ∀ {xs mid : List (BackSlotKey × SymTy)}, removeSlotKey? x xs = some mid → List.Sublist mid xs
  | [], _, h => by simp [removeSlotKey?] at h
  | y :: ys, mid, h => by
    simp only [removeSlotKey?] at h
    split at h
    · cases h; exact .cons y (.refl ys)
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨tl, htl, rfl⟩
      exact .cons_cons y (removeSlotKey?_sublist htl)

omit [LLBCBaseGS GF] in
theorem removeSlotKeys?_sublist :
    ∀ {rem xs ext : List (BackSlotKey × SymTy)}, removeSlotKeys? rem xs = some ext → List.Sublist ext xs
  | [], _, _, h => by simp at h; subst h; exact .refl _
  | r :: rs, xs, ext, h => by
    simp only [removeSlotKeys?, Option.bind_eq_some_iff] at h
    rcases h with ⟨mid, hm1, hm2⟩
    exact (removeSlotKeys?_sublist hm2).trans (removeSlotKey?_sublist hm1)

omit [LLBCBaseGS GF] in
theorem fwdCoerce_eq_self_of_not_mem (cs : List (BackSlotKey × SymTy × SymTy))
    {p : BackSlotKey × SymTy} (h : p.1 ∉ cs.map Prod.fst) : fwdCoerce cs p = p := by
  unfold fwdCoerce
  cases hfn : cs.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) with
  | none => rfl
  | some c =>
    have hc := List.find?_some hfn
    have hmem := List.mem_of_find?_eq_some hfn
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact absurd (hc.1 ▸ List.mem_map.mpr ⟨c, hmem, rfl⟩) h

omit [LLBCBaseGS GF] in
theorem fwdCoerce_eq_of_mem {cs : List (BackSlotKey × SymTy × SymTy)}
    (hnd : (cs.map Prod.fst).Nodup) {c : BackSlotKey × SymTy × SymTy} (hc : c ∈ cs) :
    fwdCoerce cs (c.1, c.2.1) = (c.1, c.2.2) := by
  unfold fwdCoerce
  cases hfn : cs.find? (fun c' => (c.1 == c'.1) && (c.2.1 == c'.2.1)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfn c hc
    simp at hnone
  | some c' =>
    have hcf := List.find?_some hfn
    have hmem := List.mem_of_find?_eq_some hfn
    simp only [Bool.and_eq_true, beq_iff_eq] at hcf
    have heqc := nodup_map_fst_eq hnd hc hmem hcf.1
    subst heqc; rfl

omit [LLBCBaseGS GF] in
theorem count_map_filter_split {α β : Type} [DecidableEq β]
    (p : α → Bool) (f : α → β) :
    ∀ (l : List α) (q : β),
      (l.map f).count q = ((l.filter p).map f).count q + ((l.filter (!p ·)).map f).count q
  | [], _ => by simp
  | a :: l, q => by
    have ih := count_map_filter_split p f l q
    cases hpa : p a <;> simp only [List.map_cons, List.filter_cons, hpa, Bool.false_eq_true,
      Bool.not_false, Bool.not_true, ↓reduceIte, List.count_cons] <;> omega

omit [LLBCBaseGS GF] in
theorem removeSlotKeys?_append_self :
    ∀ (xs ys : List (BackSlotKey × SymTy)),
      removeSlotKeys? xs (xs ++ ys) = some ys
  | [], ys => rfl
  | x :: xs, ys => by
    simp only [List.cons_append, removeSlotKeys?, removeSlotKey?, beq_self_eq_true, ↓reduceIte,
      Option.bind_some]
    exact removeSlotKeys?_append_self xs ys

omit [LLBCBaseGS GF] in
theorem seq_unblocked_tot {t₁ t₂ : BackTree ctx GF}
    {remSelf s₁ edge₂ s₂ s₁' s₂' edge₂' ext₁ ext₂ ext₂' extEdge : List (BackSlotKey × SymTy)}
    {n₁ n₂ o₁ o₂ o₁' o₂' : BackKeyTree}
    (hrem_eq : ∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q)
    (hs1_o1 : ∀ q, edge₂.count q + s₁.count q ≤ o₁.flatten.count q)
    (hs2_o2 : ∀ q, s₂.count q ≤ o₂.flatten.count q)
    (hn1_le : ∀ q, s₁.count q ≤ n₁.flatten.count q)
    (hn2_le : ∀ q, edge₂.count q + s₂.count q ≤ n₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁, p ∉ n₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ n₁.flatten)
    (ho12_disj : ∀ p ∈ o₁.flatten, p ∉ o₂.flatten)
    (hext_cnt : ∀ q, ext₁.count q + ext₂.count q = extEdge.count q)
    (hs2_1 : ∀ q, s₂.count q ≤ 1)
    (hs2'_le : ∀ q, s₂'.count q ≤ s₂.count q)
    (he2'_le : ∀ q, edge₂'.count q ≤ edge₂.count q)
    (hex2'_le : ∀ q, ext₂'.count q ≤ ext₂.count q)
    (ho1'_le : ∀ q, o₁'.flatten.count q ≤ o₁.flatten.count q)
    (ho2'_le : ∀ q, o₂'.flatten.count q ≤ o₂.flatten.count q)
    (h_edge2'_o1' : ∀ q, edge₂'.count q + s₁'.count q ≤ o₁'.flatten.count q)
    (hfin_tot : extEdge = [] → (BackKeyTree.seq o₁' o₂').flatten = [])
    (hunblock1 : ∀ blocked readyOut, (∀ p ∈ ext₁, p ∈ blocked) →
      BackTreeUnblockedOut t₁ s₁ n₁ o₁ blocked readyOut →
      ∀ q ∈ readyOut, o₁'.flatten.count q = 0)
    (hunblock2 : ∀ blocked readyOut, (∀ p ∈ edge₂' ++ ext₂', p ∈ blocked) →
      BackTreeUnblockedOut t₂ s₂' n₂ o₂ blocked readyOut →
      ∀ q ∈ readyOut, o₂'.flatten.count q = 0) :
    ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
      BackTreeUnblockedOut (.seq t₁ t₂) remSelf (.seq n₁ n₂) (.seq o₁ o₂) blocked readyOut →
      ∀ q ∈ readyOut, (BackKeyTree.seq o₁' o₂').flatten.count q = 0 := by
  intro blocked readyOut hblocked hu
  have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
      {b ro : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
      (∀ p ∈ extEdge, p ∈ b) →
      t₀ = .seq t₁ t₂ → rs = remSelf → nt₀ = .seq n₁ n₂ → ot₀ = .seq o₁ o₂ →
      ∀ q ∈ ro, (BackKeyTree.seq o₁' o₂').flatten.count q = 0 := by
    intro t₀ rs nt₀ ot₀ b ro hu
    induction hu with
    | nil => intro _ _ _ _ _ _ hq; cases hq
    | empty_blocked =>
      intro hb _ _ _ _ _ _
      have hnil : extEdge = [] := by
        cases extEdge with | nil => rfl | cons p _ => exact absurd (hb p (.head _)) (by simp)
      rw [hfin_tot hnil, List.count_nil]
    | mono_ready hsub _ ih => exact fun hb ht hrs hnt hot q hq => ih hb ht hrs hnt hot q (hsub q hq)
    | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
        (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
    | @seq_left _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ _ _ hrem' hs1' hs2' hni2' hni1' _ h1 =>
      intro hb ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := h1.congr_remSelf (fun q => (hcm q).1)
      have ho1'_z := hunblock1 _ _ (fun p hp => hb p (List.count_pos_iff.mp (by
        have := hext_cnt p; have := List.count_pos_iff.mpr hp; omega))) h1'
      intro q hq
      have ho2_z : o₂'.flatten.count q = 0 := List.count_eq_zero.mpr fun hc =>
        ho12_disj q (h1.sub_out q hq) (List.count_pos_iff.mp (by
          have := ho2'_le q; have := List.count_pos_iff.mpr hc; omega))
      simp only [BackKeyTree.flatten, List.count_append, ho1'_z q hq, ho2_z]
    | @seq_right _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ _ _ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
      intro hb ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := h1.congr_remSelf (fun q => (hcm q).1)
      have ho1'_ed2 := hunblock1 _ edge₂' (fun p hp => hb p (List.count_pos_iff.mp (by
        have := hext_cnt p; have := List.count_pos_iff.mpr hp; omega)))
        (.mono_ready (fun q hq => List.count_pos_iff.mp (by
          have := he2'_le q; have := (hcm q).2.1; have := List.count_pos_iff.mpr hq; omega)) h1')
      have he2'_nil : edge₂' = [] := list_eq_nil_of_count_zero edge₂' fun q => by
        by_cases hq : q ∈ edge₂'
        · have := h_edge2'_o1' q; rw [ho1'_ed2 q hq] at this; omega
        · exact List.count_eq_zero.mpr hq
      have h2' := (h2.congr_remSelf (fun q => (hcm q).2.2)).mono_remSelf (ctx := ctx) hs2_1 hs2'_le
      have ho2'_z := hunblock2 _ _ (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · rw [he2'_nil] at h; cases h
        · exact hb p (List.count_pos_iff.mp (by
            have := hex2'_le p; have := hext_cnt p; have := List.count_pos_iff.mpr h; omega))) h2'
      intro q hq
      have ho1'_z : o₁'.flatten.count q = 0 := List.count_eq_zero.mpr fun hc =>
        ho12_disj q (List.count_pos_iff.mp (by have := ho1'_le q; have := List.count_pos_iff.mpr hc; omega))
          (h2.sub_out q hq)
      simp only [BackKeyTree.flatten, List.count_append, ho1'_z, ho2'_z q hq]
    | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
    | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _ =>
      intro _ ht; cases ht
  exact hgen hu hblocked rfl rfl rfl rfl

omit [LLBCBaseGS GF] in
theorem seq_unblocked_pres {t₁ t₂ : BackTree ctx GF}
    {remSelf s₁ edge₂ s₂ s₁' s₂' edge₂' s₂'' edge₂'' : List (BackSlotKey × SymTy)}
    {n₁ n₂ o₁ o₂ n₁' o₁' n₂' o₂' : BackKeyTree}
    (hrem_eq : ∀ q, remSelf.count q = s₁.count q + edge₂.count q + s₂.count q)
    (hs1_o1 : ∀ q, edge₂.count q + s₁.count q ≤ o₁.flatten.count q)
    (hs2_o2 : ∀ q, s₂.count q ≤ o₂.flatten.count q)
    (hn1_le : ∀ q, s₁.count q ≤ n₁.flatten.count q)
    (hn2_le : ∀ q, edge₂.count q + s₂.count q ≤ n₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁, p ∉ n₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ n₁.flatten)
    (ho12_disj : ∀ p ∈ o₁.flatten, p ∉ o₂.flatten)
    (hs2_1 : ∀ q, s₂.count q ≤ 1)
    (hs2'_le : ∀ q, s₂'.count q ≤ s₂.count q)
    (he2'_le : ∀ q, edge₂'.count q ≤ edge₂.count q)
    (he2''_le : ∀ q, edge₂''.count q ≤ edge₂'.count q)
    (ho1'_le : ∀ q, o₁'.flatten.count q ≤ o₁.flatten.count q)
    (ho2'_le : ∀ q, o₂'.flatten.count q ≤ o₂.flatten.count q)
    (hrem_out_cnt : ∀ q, (s₁' ++ edge₂'' ++ s₂'').count q = s₁'.count q + edge₂''.count q + s₂''.count q)
    (h_ed2''_o1' : ∀ q, edge₂''.count q + s₁'.count q ≤ o₁'.flatten.count q)
    (hs2''_o2' : ∀ q, s₂''.count q ≤ o₂'.flatten.count q)
    (h_s1_ni_n2' : ∀ p ∈ s₁', p ∉ n₂'.flatten)
    (h_s2e2_ni_n1' : ∀ p ∈ s₂'' ++ edge₂'', p ∉ n₁'.flatten)
    (ho12' : ∀ p ∈ o₁'.flatten, p ∉ o₂'.flatten)
    (hunblock1_pres : ∀ blocked₀ readyOut, BackTreeUnblockedOut t₁ s₁ n₁ o₁ blocked₀ readyOut →
      BackTreeUnblockedOut t₁ s₁' n₁' o₁' blocked₀ (readyOut.filter (o₁'.flatten.contains ·)))
    (hunblock2_pres : ∀ blocked₀ readyOut, BackTreeUnblockedOut t₂ s₂' n₂ o₂ blocked₀ readyOut →
      BackTreeUnblockedOut t₂ s₂'' n₂' o₂' blocked₀ (readyOut.filter (o₂'.flatten.contains ·))) :
    ∀ blocked₀ readyOut,
      BackTreeUnblockedOut (.seq t₁ t₂) remSelf (.seq n₁ n₂) (.seq o₁ o₂) blocked₀ readyOut →
      BackTreeUnblockedOut (.seq t₁ t₂) (s₁' ++ edge₂'' ++ s₂'')
        (.seq n₁' n₂') (.seq o₁' o₂') blocked₀
        (readyOut.filter ((BackKeyTree.seq o₁' o₂').flatten.contains ·)) := by
  intro blocked₀ readyOut hu
  have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
      {b ro : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
      t₀ = .seq t₁ t₂ → rs = remSelf → nt₀ = .seq n₁ n₂ → ot₀ = .seq o₁ o₂ →
      BackTreeUnblockedOut (.seq t₁ t₂) (s₁' ++ edge₂'' ++ s₂'')
        (.seq n₁' n₂') (.seq o₁' o₂') b
        (ro.filter ((BackKeyTree.seq o₁' o₂').flatten.contains ·)) := by
    intro t₀ rs nt₀ ot₀ b ro hu
    induction hu with
    | nil => exact fun _ _ _ _ => .nil
    | empty_blocked =>
      intro ht hrs hnt hot; cases ht; cases hrs; cases hnt; cases hot
      exact .mono_ready (fun _ hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) .empty_blocked
    | mono_ready hsub _ ih =>
      exact fun ht hrs hnt hot => .mono_ready (fun q hq => by
        rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
        exact List.mem_filter.mpr ⟨hsub q hq1, hq2⟩) (ih ht hrs hnt hot)
    | append _ _ ih1 ih2 =>
      exact fun ht hrs hnt hot => by
        rw [List.filter_append]
        exact .append (ih1 ht hrs hnt hot) (ih2 ht hrs hnt hot)
    | @seq_left _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ _ ro₀ hrem' hs1' hs2' hni2' hni1' _ h1 =>
      intro ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have hu1_raw := hunblock1_pres _ _ (h1.congr_remSelf (fun q => (hcm q).1))
      have hu1 : BackTreeUnblockedOut t₁ s₁' n₁' o₁' _
          (ro₀.filter ((BackKeyTree.seq o₁' o₂').flatten.contains ·)) :=
        hu1_raw.mono_ready (fun q hq => by
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          simp only [BackKeyTree.flatten, List.contains_iff_mem, List.mem_append] at hq2
          have hqo1' : q ∈ o₁'.flatten := hq2.elim id fun hc => absurd (h1.sub_out q hq1)
            (fun ho1 => ho12_disj q ho1 (List.count_pos_iff.mp (by
              have := ho2'_le q; have := List.count_pos_iff.mpr hc; omega)))
          exact List.mem_filter.mpr ⟨hq1, List.contains_iff_mem.mpr hqo1'⟩)
      exact .seq_left hrem_out_cnt h_ed2''_o1' hs2''_o2' h_s1_ni_n2' h_s2e2_ni_n1' ho12' hu1
    | @seq_right _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ _ ro₀ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
      intro ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have hu1_raw := hunblock1_pres _ _ (h1.congr_remSelf (fun q => (hcm q).1))
      have hu1 : BackTreeUnblockedOut t₁ s₁' n₁' o₁' _ edge₂'' :=
        hu1_raw.mono_ready (fun q hq =>
          List.mem_filter.mpr ⟨List.count_pos_iff.mp (by
            have := he2''_le q; have := he2'_le q; have := (hcm q).2.1
            have := List.count_pos_iff.mpr hq; omega),
            List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
              have := h_ed2''_o1' q; have := List.count_pos_iff.mpr hq; omega))⟩)
      have h2' := (h2.congr_remSelf (fun q => (hcm q).2.2)).mono_remSelf (ctx := ctx) hs2_1 hs2'_le
      have hu2_raw := hunblock2_pres _ _ h2'
      have hu2 : BackTreeUnblockedOut t₂ s₂'' n₂' o₂' _
          (ro₀.filter ((BackKeyTree.seq o₁' o₂').flatten.contains ·)) :=
        hu2_raw.mono_ready (fun q hq => by
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          simp only [BackKeyTree.flatten, List.contains_iff_mem, List.mem_append] at hq2
          have hqo2' : q ∈ o₂'.flatten := hq2.elim (fun hc => absurd (h2.sub_out q hq1)
            (fun ho2 => ho12_disj q (List.count_pos_iff.mp (by
              have := ho1'_le q; have := List.count_pos_iff.mpr hc; omega)) ho2)) id
          exact List.mem_filter.mpr ⟨hq1, List.contains_iff_mem.mpr hqo2'⟩)
      exact .seq_right hrem_out_cnt h_ed2''_o1' hs2''_o2' h_s1_ni_n2' h_s2e2_ni_n1' ho12' hu1 hu2
    | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
    | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _ =>
      intro ht; cases ht
  exact hgen hu rfl rfl rfl rfl

theorem BackTree_exec_step_leaf (u : BackLeaf ctx GF) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs (.leaf u) := by
    intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
    iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, _hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
        hrem_n, hplan, hcnt_re, _hext_nao, hbypass⟩
      Hrun Hpool Hext Hwp
    cases hplan
    have hrem_eq_ext : ∀ q, remNeed.count q = extEdge.count q := fun q => by
      have h := hcnt_re q; simp at h; exact h
    cases done
    · icases (BackTreeRun_leaf_false env ctx bridge L γt slotRes MSpecs m_in u need unemOut) $$ Hrun with
        ⟨%⟨hn_eq, ho_eq, hfired_disj⟩, Hheld, Hspec⟩
      subst hn_eq; subst ho_eq
      by_cases hready : hasKeysBool m_in u.inKeys = true
      · rw [hasKeysBool_eq_true_iff] at hready
        have hrem_nil : remNeed = [] := by
          refine (removeSlotKeys?_sub_of_all_disjoint remNeed u.inKeys extNeed (fun p hp hm => ?_) hrem_n).1
          have hd : m_in p.1 = none := hrem_disj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hready p hm)
          unfold SlotValMap.getTyped? at ha; rw [hd] at ha; cases ha
        subst hrem_nil
        simp only [BackKeyTree.flatten, removeSlotKeys?_nil, Option.some.injEq] at hrem_n; subst hrem_n
        icases (LeafReadySpec_unfold env ctx bridge L γt slotRes MSpecs u) $$ Hspec with
          ⟨%⟨hpure, hidem⟩, Hwand⟩
        let F_leaf := F ++ watch.filter fun k => !(u.outKeys.map Prod.fst).contains k
        have hFl_disj : SlotMapDisjoint m_in F_leaf := SlotMapDisjoint.append_iff.mpr
          ⟨hF_disj, fun k hk => hw_disj k (List.mem_filter.mp hk).1⟩
        have hFl_nw : ∀ k ∈ F_leaf, k ∉ u.writtenKeys := fun k hk hc => by
          rcases List.mem_append.mp hk with h1 | h2
          · exact hF_nw k h1 hc
          · have h2f := List.mem_filter.mp h2
            simp only [BackLeaf.writtenKeys, List.mem_append] at hc
            have hni := hw_ni k h2f.1
            rcases hc with (hc1 | hc2) | hc3
            · exact hni.1 hc1
            · have hco : (u.outKeys.map Prod.fst).contains k = true :=
                List.contains_iff_mem.mpr (hni.2 hc2)
              have hf := h2f.2; simp only [hco, Bool.not_true] at hf; cases hf
            · have hco : (u.outKeys.map Prod.fst).contains k = true := List.contains_iff_mem.mpr hc3
              have hf := h2f.2; simp only [hco, Bool.not_true] at hf; cases hf
        irevert Hwp; dsimp only [BackTree.fn]; iintro Hwp
        icases Hwand $$ %m_in %TermPost' %F_leaf %Ψ [] Hheld Hpool Hext Hwp with Hres
        · ipureintro; exact ⟨hfired_disj, hFl_disj, hFl_nw, hready⟩
        · imod Hres with ⟨%m_out, %⟨hext, hall, hFl_out⟩, Hpool', Hpost, Hout, HΨ⟩
          rw [SlotMapDisjoint.append_iff] at hFl_out
          have hw_out : ∀ k ∈ watch, m_out k = none ∨ k ∈ u.outKeys.map Prod.fst := fun k hk => by
            by_cases hc : (u.outKeys.map Prod.fst).contains k = true
            · exact Or.inr (List.contains_iff_mem.mp hc)
            · exact Or.inl (hFl_out.2 k (List.mem_filter.mpr ⟨hk, by simpa using hc⟩))
          imodintro
          iexists m_out
          isplitr [HΨ]
          · iexists (.leaf []), (.leaf []), true, [], u.outKeys, [], [], []
            isplitr
            · ipureintro; exact ⟨hext, hFl_out.1, hw_out, SlotMapDisjoint.nil m_out,
                (fun _ h => by cases h), .nil, (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ => rfl),
                (fun _ h => h), (fun q => ⟨Nat.le_refl _, by simp [BackKeyTree.flatten]⟩),
                rfl, (.leaf u _ _), (fun _ => by simp), (fun _ => ⟨by simp, by simp⟩),
                (fun _ => ⟨rfl, rfl, rfl⟩), (fun _ h => by cases h),
                (fun _ _ => by simp [BackKeyTree.flatten]),
                (fun _ _ _ _ q _ => by simp [BackKeyTree.flatten]),
                (fun _ _ _ => by simp only [BackKeyTree.flatten, list_filter_contains_nil]; exact .nil),
                (fun _ h => by cases h),
                (fun b hb => by
                  simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb
                  exact Or.inl ⟨hall, fun _ hp => by cases hp⟩),
                trivial, (by simp only [BackTree.zeroInFiredKeys]; split; exact hall; exact fun _ h => by cases h),
                BackTree.UnfiredHasRem.of_done (by simp [BackKeyTree.flatten]) hall,
                (fun _m _r _b _ro hunf _hm hr hu q hq => by
                  unfold BackTree.UnfiredHasRem at hunf
                  rcases hunf with ⟨ho, _⟩ | ⟨p, hp, hpr⟩
                  · simp only [BackKeyTree.flatten] at ho; rw [ho, List.count_nil]
                  · rcases hr p hpr with hm | hpb
                    · cases hm
                    · have := BackTreeUnblockedOut_leaf_eq_zero ctx (extEdge := [p])
                        (fun r hr' => by simp at hr'; subst hr'; exact hpb) (by simp)
                        (fun r hr' => by simp at hr'; subst hr'; exact hp) hu q hq
                      simpa [BackKeyTree.flatten] using this)⟩
            isplitl [Hpost]
            · iapply (BackTreeRun_leaf_true_mpr env ctx bridge L γt slotRes MSpecs m_out u (.leaf []) (.leaf []))
              unfold LeafFiredState
              isplitr; · ipureintro; exact ⟨rfl, rfl⟩
              isplitr; · ipureintro; exact ⟨hall, hidem⟩
              iexact Hpost
            isplitl [Hpool']; · iexact Hpool'
            isplitl []; · simp [WireSlotBag_nil]; itrivial
            iexact Hout
          · iexact HΨ
      · have hnot : ¬ SlotMapHasKeys m_in u.inKeys :=
          fun h => hready ((hasKeysBool_eq_true_iff m_in u.inKeys).mpr h)
        ihave %h_extKeys := WireSlotBag_to_hasKeys $$ Hext
        have hex_ne : extEdge ≠ [] := by
          intro hnil; subst hnil
          have hrem_nil : remNeed = [] := list_eq_nil_of_count_zero remNeed fun q => by
            simpa using hrem_eq_ext q
          subst hrem_nil
          simp only [BackKeyTree.flatten, removeSlotKeys?_nil, Option.some.injEq] at hrem_n
          subst hrem_n
          exact hnot h_extKeys
        icases (LeafReadySpec_unfold env ctx bridge L γt slotRes MSpecs u) $$ Hspec with
          ⟨%⟨hpure, hidem⟩, Hwand⟩
        have hp_eq := hpure m_in hfired_disj hnot
        irevert Hwp
        dsimp only [BackTree.fn]
        rw [hp_eq, _root_.Aeneas.ITree.wpWith_pure]
        iintro Hwp
        imod Hwp with HΨ
        imodintro
        iexists m_in
        isplitr [HΨ]
        · iexists (.leaf u.inKeys), (.leaf u.outKeys), false, extNeed, [], remNeed, [], extEdge
          isplitr
          · ipureintro
            refine ⟨SlotMapExtends.refl m_in, hF_disj, (fun k hk => Or.inl (hw_disj k hk)),
              hrem_disj, hrem_ni, hrem_nd, (fun _ h => h), (fun p hp hnot => absurd hp hnot),
              (fun hc => by cases hc), (fun _ h => by cases h),
              (fun q => ⟨Nat.le_refl _, by simp⟩), hrem_n, (.leaf u _ _), hcnt_re,
              (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩), (fun h => absurd h hex_ne), (fun _ h => Or.inl h),
              (fun _ _ => Nat.le_refl _),
              (fun blocked readyOut hsub hu => BackTreeUnblockedOut_leaf_eq_zero ctx hsub hex_ne
                (fun p hp => List.count_pos_iff.mp (by
                  have hrc := removeSlotKeys?_count hrem_n p
                  have hce := hrem_eq_ext p
                  have hpos := List.count_pos_iff.mpr hp
                  simp only [BackKeyTree.flatten] at *; omega)) hu),
              (fun _ _ hu => .mono_ready (fun _ hq => (List.mem_filter.mp hq).1) hu),
              (fun _ h => by cases h),
              (fun b hb => by
                simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb
                refine Or.inr ⟨(by simpa [BypassSig.doneKeys] using hfired_disj), ?_⟩
                by_cases hnil : remNeed = []
                · rw [hnil, BackKeyTree.flatten, removeSlotKeys?_nil, Option.some.injEq] at hrem_n
                  subst hrem_n; exact absurd h_extKeys hnot
                · obtain ⟨p₀, _, hp₀⟩ := List.exists_cons_of_ne_nil hnil
                  have hrm' := hrem_n
                  rw [hp₀, BackKeyTree.flatten, removeSlotKeys?, Option.bind_eq_some_iff] at hrm'
                  rcases hrm' with ⟨_, hm1, _⟩
                  exact ⟨p₀, (removeSlotKey?_mem hm1).1, hrem_disj p₀.1 (by simp [hp₀])⟩),
                trivial, (by
                  simp only [BackTree.zeroInFiredKeys]; split
                  · rename_i he; exact absurd (fun _ hm => by rw [List.isEmpty_iff.mp he] at hm; cases hm) hnot
                  · exact fun _ h => by cases h),
                (by
                  unfold BackTree.UnfiredHasRem
                  by_cases hnil : remNeed = []
                  · rw [hnil, BackKeyTree.flatten, removeSlotKeys?_nil, Option.some.injEq] at hrem_n
                    subst hrem_n; exact absurd h_extKeys hnot
                  · obtain ⟨p₀, _, hp₀⟩ := List.exists_cons_of_ne_nil hnil
                    have hrm' := hrem_n
                    rw [hp₀, BackKeyTree.flatten, removeSlotKeys?, Option.bind_eq_some_iff] at hrm'
                    rcases hrm' with ⟨_, hm1, _⟩
                    exact Or.inr ⟨p₀, (removeSlotKey?_mem hm1).1, by simp [hp₀]⟩),
                (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
          isplitl [Hheld Hwand]
          · iapply (BackTreeRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m_in u
                (.leaf u.inKeys) (.leaf u.outKeys))
            isplitr; · ipureintro; exact ⟨rfl, rfl, hfired_disj⟩
            isplitl [Hheld]; · iexact Hheld
            unfold LeafReadySpec
            isplitr; · ipureintro; exact ⟨hpure, hidem⟩
            iexact Hwand
          isplitl [Hpool]; · iexact Hpool
          isplitl [Hext]; · iexact Hext
          simp [WireSlotBag_nil]; itrivial
        · iexact HΨ
    · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
          (.leaf u) m_in need unemOut) $$ Hrun with ⟨%⟨hn_nil, ho_nil, hall, hov, hidem⟩, Hrun'⟩
      have ⟨hrem_nil, _⟩ := removeSlotKeys?_sub_of_all_disjoint remNeed need.flatten extNeed
        (fun p _ h => by rw [hn_nil] at h; cases h) hrem_n
      subst hrem_nil
      have hex_nil : extEdge = [] := list_eq_nil_of_count_zero extEdge fun q => by
        have h := hrem_eq_ext q; simp at h; exact h.symm
      subst hex_nil
      irevert Hwp
      rw [hidem m_in (SlotMapExtends.refl m_in).to_on hbypass, _root_.Aeneas.ITree.wpWith_pure]
      iintro Hwp
      imod Hwp with HΨ
      imodintro
      iexists m_in
      isplitr [HΨ]
      · iexists need, unemOut, true, extNeed, [], [], [], []
        isplitr
        · ipureintro; exact ⟨SlotMapExtends.refl m_in, hF_disj, (fun k hk => Or.inl (hw_disj k hk)),
            SlotMapDisjoint.nil m_in, (fun _ h => by cases h), .nil, (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h),
            (fun q => ⟨Nat.le_refl _, by simp⟩), hrem_n, (.leaf u _ _), (fun _ => by simp),
            (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩), (fun _ => ⟨rfl, rfl, ho_nil⟩), (fun _ h => Or.inl h),
            (fun _ _ => Nat.le_refl _),
            (fun _ _ _ _ q _ => by rw [ho_nil, List.count_nil]),
            (fun _ _ _ => by simp only [ho_nil, list_filter_contains_nil]; exact .nil),
            (fun _ h => by cases h),
            (fun b hb => Or.inl (by
              have hsub := (BackTree.leaf u).rawOwnedBypasses_done_sub (List.mem_append_left _ hb)
              exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩)),
            trivial, (fun _ hk => hall _ ((BackTree.leaf u).zeroInFiredKeys_sub_doneFiredKeys hk)),
            BackTree.UnfiredHasRem.of_done ho_nil hall,
            (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
        isplitl [Hrun']; · iexact Hrun'
        isplitl [Hpool]; · iexact Hpool
        isplitl [Hext]; · iexact Hext
        simp [WireSlotBag_nil]; itrivial
      · iexact HΨ

omit [LLBCBaseGS GF] in
private theorem compose_unblocked_tot {t₁ t₂ : BackTree ctx GF}
    {remSelf s₁ edge₁ s₂ edge₂ s₁' s₂' edge₂' ext₁ ext₂ ext₂' extEdge : List (BackSlotKey × SymTy)}
    {n₁ n₂ o₁ o₂ o₁' o₁'' o₂' : BackKeyTree}
    (hrem_eq : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
    (hs1_o1 : ∀ q, edge₂.count q + s₁.count q ≤ o₁.flatten.count q)
    (hs2_o2 : ∀ q, edge₁.count q + s₂.count q ≤ o₂.flatten.count q)
    (hn1_le : ∀ q, s₁.count q + edge₁.count q ≤ n₁.flatten.count q)
    (hn2_le : ∀ q, s₂.count q + edge₂.count q ≤ n₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ n₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ n₁.flatten)
    (ho12_disj : ∀ p ∈ o₁.flatten, p ∉ o₂.flatten)
    (hext_cnt : ∀ q, ext₁.count q + ext₂.count q = extEdge.count q)
    (hs2_1 : ∀ q, s₂.count q ≤ 1)
    (hs2'_le : ∀ q, s₂'.count q ≤ s₂.count q)
    (he2'_le : ∀ q, edge₂'.count q ≤ edge₂.count q)
    (hex2'_le : ∀ q, ext₂'.count q ≤ ext₂.count q)
    (ho1'_le : ∀ q, o₁'.flatten.count q ≤ o₁.flatten.count q)
    (ho2'_le : ∀ q, o₂'.flatten.count q ≤ o₂.flatten.count q)
    (ho1''_le : ∀ q, o₁''.flatten.count q ≤ o₁'.flatten.count q)
    (h_edge2'_o1' : ∀ q, edge₂'.count q + s₁'.count q ≤ o₁'.flatten.count q)
    (hfin_tot : extEdge = [] → (BackKeyTree.compose o₁'' o₂').flatten = [])
    (hunblock1 : ∀ blocked readyOut, (∀ p ∈ edge₁ ++ ext₁, p ∈ blocked) →
      BackTreeUnblockedOut t₁ s₁ n₁ o₁ blocked readyOut →
      ∀ q ∈ readyOut, o₁'.flatten.count q = 0)
    (hunblock2 : ∀ blocked readyOut, (∀ p ∈ edge₂' ++ ext₂', p ∈ blocked) →
      BackTreeUnblockedOut t₂ s₂' n₂ o₂ blocked readyOut →
      ∀ q ∈ readyOut, o₂'.flatten.count q = 0) :
    ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
      BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose n₁ n₂) (.compose o₁ o₂) blocked readyOut →
      ∀ q ∈ readyOut, (BackKeyTree.compose o₁'' o₂').flatten.count q = 0 := by
  intro blocked readyOut hblocked hu
  have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
      {b ro : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
      (∀ p ∈ extEdge, p ∈ b) →
      t₀ = .compose t₁ t₂ → rs = remSelf → nt₀ = .compose n₁ n₂ → ot₀ = .compose o₁ o₂ →
      ∀ q ∈ ro, (BackKeyTree.compose o₁'' o₂').flatten.count q = 0 := by
    intro t₀ rs nt₀ ot₀ b ro hu
    induction hu with
    | nil => intro _ _ _ _ _ _ hq; cases hq
    | empty_blocked =>
      intro hb _ _ _ _ _ _
      have hnil : extEdge = [] := by
        cases extEdge with | nil => rfl | cons p _ => exact absurd (hb p (.head _)) (by simp)
      rw [hfin_tot hnil, List.count_nil]
    | mono_ready hsub _ ih => exact fun hb ht hrs hnt hot q hq => ih hb ht hrs hnt hot q (hsub q hq)
    | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
        (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
    | @compose_left _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ _ _ hrem' hs1' hs2' hni2' hni1' _ h1 =>
      intro hb ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := (h1.congr_remSelf (fun q => (hcm q).1)).mono_blocked (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [(hcm p).2.1]; exact List.count_pos_iff.mpr hp1))
        · exact List.mem_append_right _ hp2)
      have ho1'_z := hunblock1 (edge₁ ++ _) _ (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (hb p (List.count_pos_iff.mp (by
            have := hext_cnt p; have := List.count_pos_iff.mpr h; omega)))) h1'
      intro q hq
      have hq1 : q ∈ o₁.flatten := h1.sub_out q hq
      have ho2_z : o₂'.flatten.count q = 0 := List.count_eq_zero.mpr fun hc =>
        ho12_disj q hq1 (List.count_pos_iff.mp (by have := ho2'_le q; have := List.count_pos_iff.mpr hc; omega))
      have ho1''_z : o₁''.flatten.count q = 0 := by
        have := ho1''_le q; have := ho1'_z q hq; omega
      simp only [BackKeyTree.flatten, List.count_append, ho1''_z, ho2_z]
    | @compose_right _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ _ _ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
      intro hb ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := (h1.congr_remSelf (fun q => (hcm q).1)).mono_blocked (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [(hcm p).2.1]; exact List.count_pos_iff.mpr hp1))
        · exact List.mem_append_right _ hp2)
      have ho1'_ed2 := hunblock1 (edge₁ ++ _) edge₂' (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (hb p (List.count_pos_iff.mp (by
            have := hext_cnt p; have := List.count_pos_iff.mpr h; omega))))
        (.mono_ready (fun q hq => List.count_pos_iff.mp (by
          have := he2'_le q; have := (hcm q).2.2.2; have := List.count_pos_iff.mpr hq; omega)) h1')
      have he2'_nil : edge₂' = [] := list_eq_nil_of_count_zero edge₂' fun q => by
        by_cases hq : q ∈ edge₂'
        · have := h_edge2'_o1' q; rw [ho1'_ed2 q hq] at this; omega
        · exact List.count_eq_zero.mpr hq
      have h2' := (h2.congr_remSelf (fun q => (hcm q).2.2.1)).mono_remSelf (ctx := ctx) hs2_1 hs2'_le
      have ho2'_z := hunblock2 _ _ (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · rw [he2'_nil] at h; cases h
        · exact hb p (List.count_pos_iff.mp (by
            have := hex2'_le p; have := hext_cnt p; have := List.count_pos_iff.mpr h; omega))) h2'
      intro q hq
      have hq2 : q ∈ o₂.flatten := h2.sub_out q hq
      have ho1''_z : o₁''.flatten.count q = 0 := List.count_eq_zero.mpr fun hc =>
        ho12_disj q (List.count_pos_iff.mp (by
          have := ho1''_le q; have := ho1'_le q; have := List.count_pos_iff.mpr hc; omega)) hq2
      simp only [BackKeyTree.flatten, List.count_append, ho1''_z, ho2'_z q hq]
    | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
    | postWrapTrue _ | scopedPreWrap _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
      intro _ ht; cases ht
  exact hgen hu hblocked rfl rfl rfl rfl

omit [LLBCBaseGS GF] in
private theorem compose_unblocked_pres {t₁ t₂ : BackTree ctx GF}
    {remSelf s₁ edge₁ s₂ edge₂ s₁' edge₁' s₂' edge₂' s₁'' edge₁'' s₂'' edge₂''
      s₁''' edge₁''' s₂''' edge₂''' : List (BackSlotKey × SymTy)}
    {n₁ n₂ o₁ o₂ n₁' o₁' n₂' o₂' n₁'' o₁'' : BackKeyTree}
    (hrem_eq : ∀ q, remSelf.count q = s₁.count q + edge₁.count q + s₂.count q + edge₂.count q)
    (hs1_o1 : ∀ q, edge₂.count q + s₁.count q ≤ o₁.flatten.count q)
    (hs2_o2 : ∀ q, edge₁.count q + s₂.count q ≤ o₂.flatten.count q)
    (hn1_le : ∀ q, s₁.count q + edge₁.count q ≤ n₁.flatten.count q)
    (hn2_le : ∀ q, s₂.count q + edge₂.count q ≤ n₂.flatten.count q)
    (hni2 : ∀ p ∈ s₁ ++ edge₁, p ∉ n₂.flatten)
    (hni1 : ∀ p ∈ s₂ ++ edge₂, p ∉ n₁.flatten)
    (ho12_disj : ∀ p ∈ o₁.flatten, p ∉ o₂.flatten)
    (hs1'_1 : ∀ q, s₁'.count q ≤ 1)
    (hs2_1 : ∀ q, s₂.count q ≤ 1)
    (hs2''_1 : ∀ q, s₂''.count q ≤ 1)
    (hs1''_le : ∀ q, s₁''.count q ≤ s₁'.count q)
    (hs2'_le : ∀ q, s₂'.count q ≤ s₂.count q)
    (hs2'''_le : ∀ q, s₂'''.count q ≤ s₂''.count q)
    (he1'_le : ∀ q, edge₁'.count q ≤ edge₁.count q)
    (he1''_le : ∀ q, edge₁''.count q ≤ edge₁'.count q)
    (he1'''_le : ∀ q, edge₁'''.count q ≤ edge₁''.count q)
    (he2'_le : ∀ q, edge₂'.count q ≤ edge₂.count q)
    (he2''_le : ∀ q, edge₂''.count q ≤ edge₂'.count q)
    (he2'''_le : ∀ q, edge₂'''.count q ≤ edge₂''.count q)
    (ho1'_le : ∀ q, o₁'.flatten.count q ≤ o₁.flatten.count q)
    (ho2'_le : ∀ q, o₂'.flatten.count q ≤ o₂.flatten.count q)
    (ho1''_le : ∀ q, o₁''.flatten.count q ≤ o₁'.flatten.count q)
    (h_edge2'''_o1'' : ∀ q, edge₂'''.count q + s₁'''.count q ≤ o₁''.flatten.count q)
    (h_edge1''_o2' : ∀ q, edge₁''.count q + s₂''.count q ≤ o₂'.flatten.count q)
    (h_s1e1_ni_n2' : ∀ p ∈ s₁''' ++ edge₁''', p ∉ n₂'.flatten)
    (h_s2e2_ni_n1'' : ∀ p ∈ s₂''' ++ edge₂''', p ∉ n₁''.flatten)
    (ho12' : ∀ p ∈ o₁''.flatten, p ∉ o₂'.flatten)
    (hunblock1_pres : ∀ blocked₀ readyOut, BackTreeUnblockedOut t₁ s₁ n₁ o₁ blocked₀ readyOut →
      BackTreeUnblockedOut t₁ s₁' n₁' o₁' blocked₀ (readyOut.filter (o₁'.flatten.contains ·)))
    (hunblock2_pres : ∀ blocked₀ readyOut, BackTreeUnblockedOut t₂ s₂' n₂ o₂ blocked₀ readyOut →
      BackTreeUnblockedOut t₂ s₂'' n₂' o₂' blocked₀ (readyOut.filter (o₂'.flatten.contains ·)))
    (hunblock3_pres : ∀ blocked₀ readyOut, BackTreeUnblockedOut t₁ s₁'' n₁' o₁' blocked₀ readyOut →
      BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' blocked₀ (readyOut.filter (o₁''.flatten.contains ·))) :
    ∀ blocked₀ readyOut,
      BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose n₁ n₂) (.compose o₁ o₂) blocked₀ readyOut →
      BackTreeUnblockedOut (.compose t₁ t₂) (s₁''' ++ edge₁''' ++ s₂''' ++ edge₂''')
        (.compose n₁'' n₂') (.compose o₁'' o₂') blocked₀
        (readyOut.filter ((BackKeyTree.compose o₁'' o₂').flatten.contains ·)) := by
  intro blocked₀ readyOut hu
  have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
      {b ro : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
      t₀ = .compose t₁ t₂ → rs = remSelf → nt₀ = .compose n₁ n₂ → ot₀ = .compose o₁ o₂ →
      BackTreeUnblockedOut (.compose t₁ t₂) (s₁''' ++ edge₁''' ++ s₂''' ++ edge₂''')
        (.compose n₁'' n₂') (.compose o₁'' o₂') b
        (ro.filter ((BackKeyTree.compose o₁'' o₂').flatten.contains ·)) := by
    intro t₀ rs nt₀ ot₀ b ro hu
    induction hu with
    | nil => exact fun _ _ _ _ => .nil
    | empty_blocked =>
      intro ht hrs hnt hot; cases ht; cases hrs; cases hnt; cases hot
      exact .mono_ready (fun _ hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) .empty_blocked
    | mono_ready hsub _ ih =>
      exact fun ht hrs hnt hot => .mono_ready (fun q hq => by
        rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
        exact List.mem_filter.mpr ⟨hsub q hq1, hq2⟩) (ih ht hrs hnt hot)
    | append _ _ ih1 ih2 =>
      exact fun ht hrs hnt hot => by
        rw [List.filter_append]
        exact .append (ih1 ht hrs hnt hot) (ih2 ht hrs hnt hot)
    | @compose_left _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ _ ro₀ hrem' hs1' hs2' hni2' hni1' _ h1 =>
      intro ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := (h1.congr_remSelf (fun q => (hcm q).1)).mono_blocked (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [(hcm p).2.1]; exact List.count_pos_iff.mpr hp1))
        · exact List.mem_append_right _ hp2)
      have hu1 := (hunblock1_pres (edge₁ ++ _) _ h1').mono_remSelf (ctx := ctx) hs1'_1 hs1''_le
      have hu2 : BackTreeUnblockedOut t₁ s₁'' n₁' o₁' (edge₁'' ++ _) _ :=
        hu1.mono_blocked (fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := he1''_le p; have := he1'_le p; have := List.count_pos_iff.mpr hp1; omega))
          · exact List.mem_append_right _ hp2)
      have hu3_raw := hunblock3_pres (edge₁'' ++ _) _ hu2
      have hu3_base : BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' (edge₁'' ++ _)
          (ro₀.filter ((BackKeyTree.compose o₁'' o₂').flatten.contains ·)) :=
        hu3_raw.mono_ready (fun q hq => by
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          simp only [BackKeyTree.flatten, List.contains_iff_mem, List.mem_append] at hq2
          have hqo1'' : q ∈ o₁''.flatten := hq2.elim id fun hc => absurd (h1.sub_out q hq1)
            (fun ho1 => ho12_disj q ho1 (List.count_pos_iff.mp (by
              have := ho2'_le q; have := List.count_pos_iff.mpr hc; omega)))
          exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hq1, List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
            have := ho1''_le q; have := List.count_pos_iff.mpr hqo1''; omega))⟩,
            List.contains_iff_mem.mpr hqo1''⟩)
      have hu3 : BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' (edge₁''' ++ _) _ :=
        hu3_base.mono_blocked (fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := he1'''_le p; have := List.count_pos_iff.mpr hp1; omega))
          · exact List.mem_append_right _ hp2)
      exact .compose_left (fun q => by simp only [List.count_append]) h_edge2'''_o1''
        (fun q => by have := he1'''_le q; have := hs2'''_le q; have := h_edge1''_o2' q; omega)
        h_s1e1_ni_n2' h_s2e2_ni_n1'' ho12' hu3
    | @compose_right _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ _ ro₀ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
      intro ht hrs hnt hot
      cases ht; cases hrs; cases hnt; cases hot
      have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hrem' hs1' hs2' hni2' hni1'
      have h1' := (h1.congr_remSelf (fun q => (hcm q).1)).mono_blocked (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact List.mem_append_left _ (List.count_pos_iff.mp (by rw [(hcm p).2.1]; exact List.count_pos_iff.mpr hp1))
        · exact List.mem_append_right _ hp2)
      have hu1 := (hunblock1_pres (edge₁ ++ _) _ h1').mono_remSelf (ctx := ctx) hs1'_1 hs1''_le
      have hu2 : BackTreeUnblockedOut t₁ s₁'' n₁' o₁' (edge₁'' ++ _) _ :=
        hu1.mono_blocked (fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := he1''_le p; have := he1'_le p; have := List.count_pos_iff.mpr hp1; omega))
          · exact List.mem_append_right _ hp2)
      have hu3_raw := hunblock3_pres (edge₁'' ++ _) _ hu2
      have hu3_base : BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' (edge₁'' ++ _) edge₂''' :=
        hu3_raw.mono_ready (fun q hq =>
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.count_pos_iff.mp (by
            have := he2'''_le q; have := he2''_le q; have := he2'_le q
            have := (hcm q).2.2.2; have := List.count_pos_iff.mpr hq; omega),
            List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
              have := ho1''_le q; have := h_edge2'''_o1'' q; have := List.count_pos_iff.mpr hq; omega))⟩,
            List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
              have := h_edge2'''_o1'' q; have := List.count_pos_iff.mpr hq; omega))⟩)
      have hu3 : BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' (edge₁''' ++ _) edge₂''' :=
        hu3_base.mono_blocked (fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := he1'''_le p; have := List.count_pos_iff.mpr hp1; omega))
          · exact List.mem_append_right _ hp2)
      have h2' := (h2.congr_remSelf (fun q => (hcm q).2.2.1)).mono_remSelf (ctx := ctx) hs2_1 hs2'_le
      have hu4 := (hunblock2_pres _ _ h2').mono_remSelf (ctx := ctx) hs2''_1 hs2'''_le
      have hu5 : BackTreeUnblockedOut t₂ s₂''' n₂' o₂' _
          (ro₀.filter ((BackKeyTree.compose o₁'' o₂').flatten.contains ·)) :=
        hu4.mono_ready (fun q hq => by
          rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
          simp only [BackKeyTree.flatten, List.contains_iff_mem, List.mem_append] at hq2
          have hqo2' : q ∈ o₂'.flatten := hq2.elim (fun hc => absurd (h2.sub_out q hq1)
            (fun ho2 => ho12_disj q (List.count_pos_iff.mp (by
              have := ho1''_le q; have := ho1'_le q; have := List.count_pos_iff.mpr hc; omega)) ho2)) id
          exact List.mem_filter.mpr ⟨hq1, List.contains_iff_mem.mpr hqo2'⟩)
      exact .compose_right (fun q => by simp only [List.count_append]) h_edge2'''_o1''
        (fun q => by have := he1'''_le q; have := hs2'''_le q; have := h_edge1''_o2' q; omega)
        h_s1e1_ni_n2' h_s2e2_ni_n1'' ho12' hu3 hu5
    | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
    | postWrapTrue _ | scopedPreWrap _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
      intro ht; cases ht
  exact hgen hu rfl rfl rfl rfl

theorem BackTree_exec_step_compose (t₁ t₂ : BackTree ctx GF)
    (ih₁ : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t₁)
    (ih₂ : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t₂) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs (.compose t₁ t₂) := by
    intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
    iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
        hrem_n, hplan, hcnt_re, hext_nao, hbypass⟩
      Hrun Hpool Hext Hwp
    cases done
    · icases (BackTreeRun_compose env ctx bridge L γt slotRes MSpecs m_in t₁ t₂ need unemOut false) $$ Hrun with
        ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn_eq, ho_eq, _, h12_guard, h21_guard, h12_bp, h21_bp⟩, H1, H2⟩
      subst hn_eq; subst ho_eq
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t₁ m_in n₁ o₁ d₁) $$ H1 with
        ⟨%⟨ho1_nil_of_d1, hres1_unf⟩, H1⟩
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t₂ m_in n₂ o₂ d₂) $$ H2 with
        ⟨%⟨ho2_nil_of_d2, hres2_unf⟩, H2⟩
      icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t₂ m_in n₂ o₂ d₂) $$ H2 with
        ⟨%howned2_init, H2⟩
      cases hplan with
      | @compose_rlr _ _ _ s₁ edge₁ s₂ edge₂ _ _ _ _ hp1_init hp2_init hrem_eq hs1_o1 hs2_o2
          hn1_le hn2_le hni2 hni1 ho12_disj hu_init =>
      simp only [BackKeyTree.flatten] at hrem_n
      obtain ⟨c₁, c₂, e₁, e₂, hc1, hc2, hext_eq, hc_mem, hc_cnt, hc_nd⟩ :=
        removeSlotKeys?_app_split remNeed n₁.flatten n₂.flatten extNeed hrem_n
      subst hext_eq
      have hnd12 := hc_nd hrem_nd
      rw [List.map_append, List.nodup_append] at hnd12
      obtain ⟨hc1_nd, hc2_nd, hc12_disj_raw⟩ := hnd12
      have hc12_disj : ∀ k ∈ c₁.map Prod.fst, k ∉ c₂.map Prod.fst :=
        fun k hk1 hk2 => hc12_disj_raw k hk1 k hk2 rfl
      have hrem_le1 : ∀ q, remNeed.count q ≤ 1 :=
        nodup_count_le_one (nodup_of_nodup_map Prod.fst hrem_nd)
      have hc1_le_tot : ∀ q, s₁.count q + edge₁.count q ≤ c₁.count q := fun q => by
        by_cases hmem : q ∈ s₁ ++ edge₁
        · have hc2_0 : c₂.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hni2 q hmem (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm)
              (by have := removeSlotKeys?_count hc2 q; omega)))
          have := hc_cnt q; have := hcnt_re q; have := hrem_eq q; omega
        · have hs0 : s₁.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_left _ hm)
          have he0 : edge₁.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_right _ hm)
          omega
      have hc2_le_tot : ∀ q, s₂.count q + edge₂.count q ≤ c₂.count q := fun q => by
        by_cases hmem : q ∈ s₂ ++ edge₂
        · have hc1_0 : c₁.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hni1 q hmem (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm)
              (by have := removeSlotKeys?_count hc1 q; omega)))
          have := hc_cnt q; have := hcnt_re q; have := hrem_eq q; omega
        · have hs0 : s₂.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_left _ hm)
          have he0 : edge₂.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_right _ hm)
          omega
      obtain ⟨ext₁, hext1_rm⟩ := removeSlotKeys?_of_count_le (s₁ ++ edge₁) c₁
        (fun q => by simpa [List.count_append] using hc1_le_tot q)
      obtain ⟨ext₂, hext2_rm⟩ := removeSlotKeys?_of_count_le (s₂ ++ edge₂) c₂
        (fun q => by simpa [List.count_append] using hc2_le_tot q)
      have hc1_cnt : ∀ q, c₁.count q = s₁.count q + (edge₁ ++ ext₁).count q := fun q => by
        have := removeSlotKeys?_count hext1_rm q; simp only [List.count_append] at *; omega
      have hc2_cnt : ∀ q, c₂.count q = s₂.count q + (edge₂ ++ ext₂).count q := fun q => by
        have := removeSlotKeys?_count hext2_rm q; simp only [List.count_append] at *; omega
      have hext_cnt : ∀ q, ext₁.count q + ext₂.count q = extEdge.count q := fun q => by
        have h1 := hc1_cnt q; have h2 := hc2_cnt q
        have := hc_cnt q; have := hcnt_re q; have := hrem_eq q
        simp only [List.count_append] at *; omega
      have hc1_le1 : ∀ q, c₁.count q ≤ 1 := fun q => by
        have := hc_cnt q; have := hrem_le1 q; omega
      have hc2_le1 : ∀ q, c₂.count q ≤ 1 := fun q => by
        have := hc_cnt q; have := hrem_le1 q; omega
      have hdisj_c2_m : SlotMapDisjoint m_in (c₂.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ hp), rfl⟩)
      have hdisj_c1_m : SlotMapDisjoint m_in (c₁.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ hp), rfl⟩)
      have hni_t1_of : ∀ {k}, (t₁.compose t₂).KeyNonInterf k → m_in k = none → t₁.KeyNonInterf k := by
        intro k hni hm
        refine ⟨fun hc => hni.1 (by simp [BackTree.internalKeys, hc]), fun hf => ?_⟩
        have hao := hni.2 (by simp [BackTree.firedSet, hf])
        simp only [BackTree.allOutKeys, List.map_append, List.mem_append] at hao
        refine hao.resolve_right fun hao2 => h21_guard k (t₁.firedSet_sub_guardKeys hf) hm ?_
        rw [List.mem_map] at hao2; rcases hao2 with ⟨q, hq, hqe⟩
        exact hqe ▸ allOutKeys_sub_writtenKeys_local t₂ q hq
      have hni_t2_of : ∀ {k}, (t₁.compose t₂).KeyNonInterf k → m_in k = none → t₂.KeyNonInterf k := by
        intro k hni hm
        refine ⟨fun hc => hni.1 (by simp [BackTree.internalKeys, hc]), fun hf => ?_⟩
        have hao := hni.2 (by simp [BackTree.firedSet, hf])
        simp only [BackTree.allOutKeys, List.map_append, List.mem_append] at hao
        refine hao.resolve_left fun hao1 => h12_guard k (t₂.firedSet_sub_guardKeys hf) hm ?_
        rw [List.mem_map] at hao1; rcases hao1 with ⟨q, hq, hqe⟩
        exact hqe ▸ allOutKeys_sub_writtenKeys_local t₁ q hq
      have hc1_ni : ∀ k ∈ c₁.map Prod.fst, t₁.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hni_t1_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ hp), rfl⟩))
          (hdisj_c1_m p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hc2_ni_t1 : ∀ k ∈ c₂.map Prod.fst, t₁.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hni_t1_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ hp), rfl⟩))
          (hdisj_c2_m p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
      icases (WireSlotBag_append env ctx bridge L γt slotRes e₁ e₂ m_in).1 $$ Hext with ⟨He1, He2⟩
      ihave %he1_has := WireSlotBag_to_hasKeys $$ He1
      ihave %he2_has := WireSlotBag_to_hasKeys $$ He2
      have hc1_of_n1 : ∀ p ∈ remNeed, p ∈ n₁.flatten → p ∈ c₁ := fun p hp hpn1 => by
        by_cases hnc1 : p ∈ c₁
        · exact hnc1
        · have hpe1 : p ∈ e₁ := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hc1 p; have := List.count_eq_zero.mpr hnc1
            have := List.count_pos_iff.mpr hpn1; omega)
          have hsome := (he1_has p hpe1).isSome
          rw [hrem_disj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)] at hsome; cases hsome
      have hc2_of_n2 : ∀ p ∈ remNeed, p ∈ n₂.flatten → p ∈ c₂ := fun p hp hpn2 => by
        by_cases hnc2 : p ∈ c₂
        · exact hnc2
        · have hpe2 : p ∈ e₂ := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hc2 p; have := List.count_eq_zero.mpr hnc2
            have := List.count_pos_iff.mpr hpn2; omega)
          have hsome := (he2_has p hpe2).isSome
          rw [hrem_disj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)] at hsome; cases hsome
      have hext1_nao : ∀ p ∈ edge₁ ++ ext₁, p ∉ o₁.flatten := fun p hp ho1 => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact ho12_disj p ho1 (List.count_pos_iff.mp (by
            have := hs2_o2 p; have := List.count_pos_iff.mpr h1; omega))
        · have hp_ex : p ∈ extEdge := List.count_pos_iff.mp (by
            have := hext_cnt p; have := List.count_pos_iff.mpr h2; omega)
          exact hext_nao p hp_ex (by simp [BackKeyTree.flatten, ho1])
      let bp2_ext := (t₂.bypassReqs.filter fun b =>
        !bypassDoneBool m_in b && !t₁.ownedBypasses.contains b &&
          !t₁.rawOwnedBypasses.contains b).flatMap BypassSig.guardKeys
      let bp1_ext := (t₁.bypassReqs.filter fun b =>
        !bypassDoneBool m_in b && !t₂.ownedBypasses.contains b &&
          !t₂.rawOwnedBypasses.contains b).flatMap BypassSig.guardKeys
      let raw2_ext := (t₂.rawOwnedBypasses.filter fun b =>
        b.guardKeys.all (!t₁.writtenKeys.contains ·)).flatMap BypassSig.guardKeys
      have h12_disj : ∀ k ∈ t₂.guardKeys.filter (fun k => (m_in k).isNone) ++ bp2_ext, m_in k = none → k ∉ t₁.writtenKeys := fun k hk hm => by
        rcases List.mem_append.mp hk with h1 | h2
        · have h1f := List.mem_filter.mp h1
          exact h12_guard k h1f.1 hm
        · rw [List.mem_flatMap] at h2; rcases h2 with ⟨b, hbf, hkb⟩
          have hbfm := List.mem_filter.mp hbf
          have hba := Bool.and_eq_true _ _ |>.mp hbfm.2
          have hba1 := Bool.and_eq_true _ _ |>.mp hba.1
          have hnot_done : ¬ b.DoneAt m_in := fun hd => by
            rw [(bypassDoneBool_eq_true_iff m_in b).mpr hd] at hba1; cases hba1.1
          have hnot_own : b ∉ t₁.ownedBypasses := fun hm' => by simp [hm'] at hba1
          have hnot_raw : b ∉ t₁.rawOwnedBypasses := fun hm' => by simp [hm'] at hba
          exact (((h12_bp b hbfm.1).resolve_left hnot_done).resolve_left hnot_own).resolve_left hnot_raw k hkb hm
      have hraw2_disj : ∀ k ∈ raw2_ext, k ∉ t₁.writtenKeys := fun k hk hc => by
        rw [List.mem_flatMap] at hk; rcases hk with ⟨b, hbf, hkb⟩
        have hall := List.all_eq_true.mp (List.mem_filter.mp hbf).2 k hkb
        exact absurd hc (by simpa using hall)
      have h21_disj : ∀ k ∈ t₁.guardKeys.filter (fun k => (m_in k).isNone) ++ bp1_ext, m_in k = none → k ∉ t₂.writtenKeys := fun k hk hm => by
        rcases List.mem_append.mp hk with h1 | h2
        · have h1f := List.mem_filter.mp h1
          exact h21_guard k h1f.1 hm
        · rw [List.mem_flatMap] at h2; rcases h2 with ⟨b, hbf, hkb⟩
          have hbfm := List.mem_filter.mp hbf
          have hba := Bool.and_eq_true _ _ |>.mp hbfm.2
          have hba1 := Bool.and_eq_true _ _ |>.mp hba.1
          have hnot_done : ¬ b.DoneAt m_in := fun hd => by
            rw [(bypassDoneBool_eq_true_iff m_in b).mpr hd] at hba1; cases hba1.1
          have hnot_own : b ∉ t₂.ownedBypasses := fun hm' => by simp [hm'] at hba1
          have hnot_raw : b ∉ t₂.rawOwnedBypasses := fun hm' => by simp [hm'] at hba
          exact (((h21_bp b hbfm.1).resolve_left hnot_done).resolve_left hnot_own).resolve_left hnot_raw k hkb hm
      let F₁ := F ++ (t₂.guardKeys.filter (fun k => (m_in k).isNone) ++ bp2_ext).filter fun k => (m_in k).isNone
      have hF1_disj : SlotMapDisjoint m_in F₁ := SlotMapDisjoint.append_iff.mpr
        ⟨hF_disj, fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
      have hF1_nw : ∀ k ∈ F₁, k ∉ t₁.writtenKeys := fun k hk hc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hF_nw k h1 (by simp [BackTree.writtenKeys, hc])
        · exact h12_disj k (List.mem_filter.mp h2).1 (Option.isNone_iff_eq_none.mp (List.mem_filter.mp h2).2) hc
      let w₁ := watch ++ c₂.map Prod.fst
      have hw1_disj : SlotMapDisjoint m_in w₁ := SlotMapDisjoint.append_iff.mpr ⟨hw_disj, hdisj_c2_m⟩
      have hw1_ni : ∀ k ∈ w₁, t₁.KeyNonInterf k := fun k hk => by
        rcases List.mem_append.mp hk with ha | hb
        · exact hni_t1_of (hw_ni k ha) (hw_disj k ha)
        · exact hc2_ni_t1 k hb
      have hw1_nr : ∀ k ∈ w₁, k ∉ c₁.map Prod.fst := fun k hk hkc => by
        rcases List.mem_append.mp hk with ha | hb
        · rw [List.mem_map] at hkc; rcases hkc with ⟨p, hp, rfl⟩
          exact hw_nr p.1 ha (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ hp), rfl⟩)
        · exact hc12_disj k hkc hb
      have hrem1_out : ∀ p ∈ c₁, ∀ q ∈ t₁.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq =>
        hrem_out p ((hc_mem p).mp (List.mem_append_left _ hp)) q (by simp [BackTree.allOutKeys, hq]) heq
      have hbypass₁ : ∀ b ∈ t₁.bypassReqs, BypassReady m_in b := fun b hb =>
        if hmem : b ∈ t₂.ownedBypasses then howned2_init b hmem
        else hbypass b (List.mem_append_left _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩))
      irevert Hwp
      dsimp only [BackTree.fn]
      rw [_root_.Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp
      icases (ih₁ m_in n₁ o₁ d₁ e₁ c₁ s₁ (edge₁ ++ ext₁) F₁ w₁ TermPost'
          (fun m₁ => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
            (do let m₂ ← t₂.fn m₁; t₁.fn m₂) Ψ)) $$ [] H1 Hpool He1 Hwp with Hres1
      · ipureintro; exact ⟨hF1_disj, hF1_nw, hw1_disj, hw1_ni, hw1_nr, hdisj_c1_m, hc1_ni,
          hc1_nd, hrem1_out, hc1, hp1_init, hc1_cnt, hext1_nao, hbypass₁⟩
      imod Hres1 with ⟨%m₁, ⟨%n₁', %o₁', %d₁', %e₁', %em₁, %c₁', %s₁', %edge_ext₁',
          %⟨hext₁, hF1_out, hw1_out, hc1'_disj, hc1'_ni, hc1'_nd, hc1'_sub, hc1'_ms, _,
            hem1_sub, hcnt1, hrm1', h1'_plan, hc1'_cnt, hc1'_le, hfin1, hn1'_sub, hn1'_cnt,
            hunblock1, hunblock1_pres, hbypass₁_m1, ⟨hbypass_raw₁_m1, _hnoempty₁, hzero₁, hunf₁, hq₁⟩⟩,
          H1', Hpool₁, He1', Hem1⟩, Hwp1⟩
      icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t₁ m₁ n₁' o₁' d₁') $$ H1' with
        ⟨%howned1_m1, H1'⟩
      rw [SlotMapDisjoint.append_iff] at hF1_out
      have hsame₂ : ∀ k ∈ t₂.guardKeys, (m₁ k).isSome = (m_in k).isSome := fun k hk => by
        cases hm : m_in k with
        | none => simp [hF1_out.2 k (List.mem_filter.mpr
            ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hm]⟩), by simp [hm]⟩)]
        | some v => simp [hext₁ k v hm]
      have hbypass₂ : ∀ b ∈ t₂.bypassReqs, BypassReady m₁ b := fun b hb =>
        if hmem : b ∈ t₁.ownedBypasses then howned1_m1 b hmem
        else if hraw : b ∈ t₁.rawOwnedBypasses then hbypass_raw₁_m1 b hraw
        else if hnf : bypassDoneBool m_in b = true then
          Or.inl (BypassSig.doneAt_of_extendsOn hext₁.to_on ((bypassDoneBool_eq_true_iff m_in b).mp hnf))
        else BypassReady.of_extends_pair hext₁
          (fun k hk => by
            cases hm : m_in k with
            | some v => simp [hext₁ k v hm]
            | none =>
              have hbf : b ∈ t₂.bypassReqs.filter fun b =>
                  !bypassDoneBool m_in b && !t₁.ownedBypasses.contains b &&
                    !t₁.rawOwnedBypasses.contains b :=
                List.mem_filter.mpr ⟨hb, Bool.and_eq_true _ _ |>.mpr
                  ⟨Bool.and_eq_true _ _ |>.mpr ⟨by simp [hnf], by simp [hmem]⟩, by simp [hraw]⟩⟩
              simp [hF1_out.2 k (List.mem_filter.mpr
                ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbf, hk⟩), by simp [hm]⟩)])
          (hbypass b (List.mem_append_right _ (List.mem_filter.mpr ⟨hb, by simp [hmem]⟩)))
      ihave H2_m1 := BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t₂ hext₁ hsame₂ n₂ o₂ d₂ $$ H2
      ihave He2_m1 := WireSlotBag_extends e₂ hext₁ $$ He2
      ihave %hem1_has := WireSlotBag_to_hasKeys $$ Hem1
      have hmem_c2_em1 : ∀ p ∈ c₂, m₁ p.1 = none ∨ p ∈ em₁ := fun p hp => by
        rcases hw1_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
        · exact Or.inl hn
        · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
          exact (hrem_out p ((hc_mem p).mp (List.mem_append_right _ hp)) q
            (by simp [BackTree.allOutKeys, hem1_sub q hq]) hqe.symm) ▸ hq
      icases (WireSlotBag_transferReady env ctx bridge L γt slotRes m₁ c₂ n₂.flatten e₂ em₁
          hmem_c2_em1 hc2_nd hc2) $$ [He2_m1 Hem1] with
        ⟨%c₂', %e₂', %em₁_rest, %⟨hc2'_sub, hc2'_none, hc2'_nd, hc2'_rm, hem1r_sub, hem1r_keep, hcnt_tr1⟩,
          He2', Hem1_rest⟩
      · iframe He2_m1 Hem1
      have hed1_le1 : ∀ q, edge₁.count q + ext₁.count q ≤ 1 := fun q => by
        have := hc1_cnt q; have := hc1_le1 q; simp only [List.count_append] at *; omega
      have hsp_e1 := splitDisjSub edge₁ ext₁ edge_ext₁' (fun q => by
        have := (hc1'_le q).2; simp only [List.count_append] at *; omega) hed1_le1
      let edge₁' := edge_ext₁'.filter (edge₁.contains ·)
      let ext₁' := edge_ext₁'.filter (!edge₁.contains ·)
      have hc2'_le_c2 : ∀ q, c₂'.count q ≤ c₂.count q := fun q => (hcnt_tr1 q).1
      have h_se2_1 : ∀ q, s₂.count q + (edge₂ ++ ext₂).count q ≤ 1 := fun q => by
        have := hc2_cnt q; have := hc2_le1 q; omega
      have hsp_c2 := splitDisjSub s₂ (edge₂ ++ ext₂) c₂'
        (fun q => by have := hc2'_le_c2 q; have := hc2_cnt q; omega) h_se2_1
      let s₂' := c₂'.filter (s₂.contains ·)
      let edge_ext₂' := c₂'.filter (!s₂.contains ·)
      have hed2_le1 : ∀ q, edge₂.count q + ext₂.count q ≤ 1 := fun q => by
        have := h_se2_1 q; simp only [List.count_append] at this; omega
      have hsp_e2 := splitDisjSub edge₂ ext₂ edge_ext₂'
        (fun q => by have := hsp_c2.2.2.1 q; simp only [List.count_append] at *; omega) hed2_le1
      let edge₂' := edge_ext₂'.filter (edge₂.contains ·)
      let ext₂' := edge_ext₂'.filter (!edge₂.contains ·)
      have hc2'_cnt : ∀ q, c₂'.count q = s₂'.count q + (edge₂' ++ ext₂').count q := fun q => by
        have := hsp_c2.1 q; have := hsp_e2.1 q
        dsimp only [s₂', edge_ext₂', edge₂', ext₂'] at *
        simp only [List.count_append] at *; omega
      have h2'_plan : BackTreePlan t₂ s₂' n₂ o₂ := BackTreePlan_mono (ctx := ctx) (hp := hp2_init)
        (fun q => by have := h_se2_1 q; omega) hsp_c2.2.1
      have hc2'_disj : SlotMapDisjoint m₁ (c₂'.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩; exact (hc2'_sub p hp).2
      have h_edge2'_o1' : ∀ q, edge₂'.count q + s₁'.count q ≤ o₁'.flatten.count q := fun q => by
        by_cases hq : 0 < edge₂'.count q
        · have hmem_q : q ∈ edge₂' := List.count_pos_iff.mp hq
          have hmem_c2' : q ∈ c₂' := hsp_c2.2.2.2.2 _ (hsp_e2.2.2.2.1 _ hmem_q)
          have hm1_none : m₁ q.1 = none := (hc2'_sub q hmem_c2').2
          have hem1_0 : em₁.count q = 0 := List.count_eq_zero.mpr fun hm => by
            have := (hem1_has q hm).isSome; rw [hm1_none] at this; simp at this
          have h_c1_0 : c₁.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hc12_disj q.1 (List.mem_map.mpr ⟨q, hm, rfl⟩)
              (List.mem_map.mpr ⟨q, (hc2'_sub q hmem_c2').1, rfl⟩)
          have h_c1'_0 : c₁'.count q = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (hcnt1 q).1 (Nat.le_of_eq h_c1_0))
          have h_s1'_0 : s₁'.count q = 0 := by have := hc1'_cnt q; omega
          have h_o1_eq := (hcnt1 q).2
          have := hsp_e2.2.1 q; have := hs1_o1 q
          dsimp only [edge₂', edge_ext₂'] at *
          omega
        · have he2'_0 : edge₂'.count q = 0 := by omega
          have := h1'_plan.count_le_out q
          omega
      have hc2'_ni_t2 : ∀ k ∈ c₂'.map Prod.fst, t₂.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have hm0 : m_in p.1 = none := hdisj_c2_m p.1 (List.mem_map.mpr ⟨p, (hc2'_sub p hp).1, rfl⟩)
        exact hni_t2_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ (hc2'_sub p hp).1), rfl⟩)) hm0
      have hc1'_ni_t2 : ∀ k ∈ c₁'.map Prod.fst, t₂.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have hm0 : m_in p.1 = none := hdisj_c1_m p.1 (List.mem_map.mpr ⟨p, hc1'_sub p hp, rfl⟩)
        exact hni_t2_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp)), rfl⟩)) hm0
      let F₂ := F ++ (t₁.guardKeys.filter (fun k => (m_in k).isNone) ++ bp1_ext).filter fun k => (m₁ k).isNone
      have hF2_disj : SlotMapDisjoint m₁ F₂ := SlotMapDisjoint.append_iff.mpr
        ⟨hF1_out.1, fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
      have hF2_nw : ∀ k ∈ F₂, k ∉ t₂.writtenKeys := fun k hk hc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hF_nw k h1 (by simp [BackTree.writtenKeys, hc])
        · exact h21_disj k (List.mem_filter.mp h2).1 (by
            cases hm : m_in k with
            | none => rfl
            | some v =>
              have hfn := Option.isNone_iff_eq_none.mp (List.mem_filter.mp h2).2
              rw [hext₁ k v hm] at hfn; cases hfn) hc
      let w₂ := (watch.filter fun k => (m₁ k).isNone) ++ c₁'.map Prod.fst
      have hw2_disj : SlotMapDisjoint m₁ w₂ := SlotMapDisjoint.append_iff.mpr
        ⟨(fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2), hc1'_disj⟩
      have hw2_ni : ∀ k ∈ w₂, t₂.KeyNonInterf k := fun k hk => by
        rcases List.mem_append.mp hk with ha | hb
        · have haf := List.mem_filter.mp ha
          exact hni_t2_of (hw_ni k haf.1) (hw_disj k haf.1)
        · exact hc1'_ni_t2 k hb
      have hw2_nr : ∀ k ∈ w₂, k ∉ c₂'.map Prod.fst := fun k hk hkc => by
        rw [List.mem_map] at hkc; rcases hkc with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hk with ha | hb
        · exact hw_nr p.1 (List.mem_filter.mp ha).1
            (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ (hc2'_sub p hp).1), rfl⟩)
        · rw [List.mem_map] at hb; rcases hb with ⟨q, hq, hqe⟩
          exact hc12_disj p.1 (List.mem_map.mpr ⟨q, hc1'_sub q hq, hqe⟩)
            (List.mem_map.mpr ⟨p, (hc2'_sub p hp).1, rfl⟩)
      have hrem2_out : ∀ p ∈ c₂', ∀ q ∈ t₂.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq =>
        hrem_out p ((hc_mem p).mp (List.mem_append_right _ (hc2'_sub p hp).1)) q
          (by simp [BackTree.allOutKeys, hq]) heq
      irevert Hwp1
      rw [_root_.Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp1
      have hext2_nao : ∀ p ∈ edge₂' ++ ext₂', p ∉ o₂.flatten := fun p hp ho2 => by
        rcases List.mem_append.mp hp with h1 | h2
        · have h1' : p ∈ edge₂ := List.count_pos_iff.mp (by
            have := hsp_e2.2.1 p; have := List.count_pos_iff.mpr h1; dsimp only [edge₂', edge_ext₂'] at *; omega)
          exact ho12_disj p (List.count_pos_iff.mp (by
            have := hs1_o1 p; have := List.count_pos_iff.mpr h1'; omega)) ho2
        · have hp_ex : p ∈ extEdge := List.count_pos_iff.mp (by
            have := hsp_e2.2.2.1 p; have := hext_cnt p; have := List.count_pos_iff.mpr h2
            dsimp only [ext₂', edge_ext₂'] at *; omega)
          exact hext_nao p hp_ex (by simp [BackKeyTree.flatten, ho2])
      icases (ih₂ m₁ n₂ o₂ d₂ e₂' c₂' s₂' (edge₂' ++ ext₂') F₂ w₂ TermPost'
          (fun m₂ => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (t₁.fn m₂) Ψ)) $$
          [] H2_m1 Hpool₁ He2' Hwp1 with Hres2
      · ipureintro; exact ⟨hF2_disj, hF2_nw, hw2_disj, hw2_ni, hw2_nr, hc2'_disj, hc2'_ni_t2,
          hc2'_nd, hrem2_out, hc2'_rm, h2'_plan, hc2'_cnt, hext2_nao, hbypass₂⟩
      imod Hres2 with ⟨%m₂, ⟨%n₂', %o₂', %d₂', %e₂'', %em₂, %c₂'', %s₂'', %edge_ext₂'',
          %⟨hext₂, hF2_out, hw2_out, hc2''_disj, hc2''_ni, hc2''_nd, hc2''_sub, hc2''_ms, _,
            hem2_sub, hcnt2, hrm2', h2''_plan, hc2''_cnt, hc2''_le, hfin2, hn2'_sub, hn2'_cnt,
            hunblock2, hunblock2_pres, hbypass₂_m2, ⟨hbypass_raw₂_m2, hnoempty₂, hzero₂, hunf₂, hq₂⟩⟩,
          H2', Hpool₂, He2'', Hem2⟩, Hwp2⟩
      icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t₂ m₂ n₂' o₂' d₂') $$ H2' with
        ⟨%howned2_m2, H2'⟩
      rw [SlotMapDisjoint.append_iff] at hF2_out
      have hsame₁ : ∀ k ∈ t₁.guardKeys, (m₂ k).isSome = (m₁ k).isSome := fun k hk => by
        cases hm1 : m₁ k with
        | some v => simp [hext₂ k v hm1]
        | none =>
          have hm0 : m_in k = none := by
            cases hm : m_in k with
            | none => rfl
            | some v => rw [hext₁ k v hm] at hm1; cases hm1
          simp [hF2_out.2 k (List.mem_filter.mpr
            ⟨List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hm0]⟩), by simp [hm1]⟩)]
      have hbypass₁' : ∀ b ∈ t₁.bypassReqs, BypassReady m₂ b := fun b hb =>
        if hmem : b ∈ t₂.ownedBypasses then howned2_m2 b hmem
        else if hraw : b ∈ t₂.rawOwnedBypasses then hbypass_raw₂_m2 b hraw
        else if hnf : bypassDoneBool m_in b = true then
          Or.inl (BypassSig.doneAt_of_extendsOn (hext₁.trans hext₂).to_on ((bypassDoneBool_eq_true_iff m_in b).mp hnf))
        else BypassReady.of_extends_pair hext₂
          (fun k hk => by
            cases hm1 : m₁ k with
            | some v => simp [hext₂ k v hm1]
            | none =>
              have hbf : b ∈ t₁.bypassReqs.filter fun b =>
                  !bypassDoneBool m_in b && !t₂.ownedBypasses.contains b &&
                    !t₂.rawOwnedBypasses.contains b :=
                List.mem_filter.mpr ⟨hb, Bool.and_eq_true _ _ |>.mpr
                  ⟨Bool.and_eq_true _ _ |>.mpr ⟨by simp [hnf], by simp [hmem]⟩, by simp [hraw]⟩⟩
              simp [hF2_out.2 k (List.mem_filter.mpr
                ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbf, hk⟩), by simp [hm1]⟩)])
          (hbypass₁_m1 b hb)
      ihave H1'_m2 := BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t₁ hext₂ hsame₁ n₁' o₁' d₁' $$ H1'
      ihave He1'_m2 := WireSlotBag_extends e₁' hext₂ $$ He1'
      ihave %hem2_has := WireSlotBag_to_hasKeys $$ Hem2
      have hmem_c1'_em2 : ∀ p ∈ c₁', m₂ p.1 = none ∨ p ∈ em₂ := fun p hp => by
        rcases hw2_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
        · exact Or.inl hn
        · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
          exact (hrem_out p ((hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp))) q
            (by simp [BackTree.allOutKeys, hem2_sub q hq]) hqe.symm) ▸ hq
      icases (WireSlotBag_transferReady env ctx bridge L γt slotRes m₂ c₁' n₁'.flatten e₁' em₂
          hmem_c1'_em2 hc1'_nd hrm1') $$ [He1'_m2 Hem2] with
        ⟨%c₁'', %e₁'', %em₂_rest, %⟨hc1''_sub, hc1''_none, hc1''_nd, hc1''_rm, hem2r_sub, hem2r_keep, hcnt_tr2⟩,
          He1'', Hem2_rest⟩
      · iframe He1'_m2 Hem2
      have h_se1'_1 : ∀ q, s₁'.count q + (edge₁' ++ ext₁').count q ≤ 1 := fun q => by
        have := hc1'_cnt q; have := (hcnt1 q).1; have := hc1_le1 q; have := hsp_e1.1 q
        dsimp only [edge₁', ext₁'] at *; simp only [List.count_append] at *; omega
      have hsp_c1'' := splitDisjSub s₁' (edge₁' ++ ext₁') c₁''
        (fun q => by
          have := (hcnt_tr2 q).1; have := hc1'_cnt q; have := hsp_e1.1 q
          dsimp only [edge₁', ext₁'] at *; simp only [List.count_append] at *; omega)
        h_se1'_1
      let s₁'' := c₁''.filter (s₁'.contains ·)
      let edge_ext₁'' := c₁''.filter (!s₁'.contains ·)
      have hed1'_le1 : ∀ q, edge₁'.count q + ext₁'.count q ≤ 1 := fun q => by
        have := h_se1'_1 q; simp only [List.count_append] at this; omega
      have hsp_e1'' := splitDisjSub edge₁' ext₁' edge_ext₁''
        (fun q => by have := hsp_c1''.2.2.1 q; simp only [List.count_append] at *; omega) hed1'_le1
      let edge₁'' := edge_ext₁''.filter (edge₁'.contains ·)
      let ext₁'' := edge_ext₁''.filter (!edge₁'.contains ·)
      have hc1''_cnt : ∀ q, c₁''.count q = s₁''.count q + (edge₁'' ++ ext₁'').count q := fun q => by
        have := hsp_c1''.1 q; have := hsp_e1''.1 q
        dsimp only [s₁'', edge_ext₁'', edge₁'', ext₁''] at *
        simp only [List.count_append] at *; omega
      have h1''_plan : BackTreePlan t₁ s₁'' n₁' o₁' := BackTreePlan_mono (ctx := ctx) (hp := h1'_plan)
        (fun q => by have := h_se1'_1 q; omega) hsp_c1''.2.1
      have h_ee2'_le1 : ∀ q, edge₂'.count q + ext₂'.count q ≤ 1 := fun q => by
        have := hc2'_cnt q; have := (hcnt_tr1 q).1; have := hc2_le1 q
        dsimp only [s₂', edge₂', ext₂'] at *; simp only [List.count_append] at *; omega
      have hsp_e2'' := splitDisjSub edge₂' ext₂' edge_ext₂''
        (fun q => by have := (hc2''_le q).2; simp only [List.count_append] at *; omega) h_ee2'_le1
      let edge₂'' := edge_ext₂''.filter (edge₂'.contains ·)
      let ext₂'' := edge_ext₂''.filter (!edge₂'.contains ·)
      have hc2''_cnt : ∀ q, c₂''.count q = s₂''.count q + (edge₂'' ++ ext₂'').count q := fun q => by
        have := hc2''_cnt q; have := hsp_e2''.1 q
        dsimp only [edge₂'', ext₂''] at *
        simp only [List.count_append] at *; omega
      have h_edge1''_o2' : ∀ q, edge₁''.count q + s₂''.count q ≤ o₂'.flatten.count q := fun q => by
        by_cases hq : 0 < edge₁''.count q
        · have hmem_q : q ∈ edge₁'' := List.count_pos_iff.mp hq
          have hmem_c1'' : q ∈ c₁'' := hsp_c1''.2.2.2.2 _ (hsp_e1''.2.2.2.1 _ hmem_q)
          have hm2_none : m₂ q.1 = none := (hc1''_sub q hmem_c1'').2
          have hem2_0 : em₂.count q = 0 := List.count_eq_zero.mpr fun hm => by
            have := (hem2_has q hm).isSome; rw [hm2_none] at this; simp at this
          have h_c2'_0 : c₂'.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hc12_disj q.1 (List.mem_map.mpr ⟨q, hc1'_sub q (hc1''_sub q hmem_c1'').1, rfl⟩)
              (List.mem_map.mpr ⟨q, (hc2'_sub q hm).1, rfl⟩)
          have h_c2''_0 : c₂''.count q = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (hcnt2 q).1 (Nat.le_of_eq h_c2'_0))
          have h_s2''_0 : s₂''.count q = 0 := by have := hc2''_cnt q; omega
          have h_o2_eq := (hcnt2 q).2
          have := hsp_e1''.2.1 q; have := (hsp_e1.2.1 q); have := hs2_o2 q; have := hsp_c2.2.1 q
          dsimp only [edge₁'', edge_ext₁'', edge₁', ext₁', s₂', edge_ext₂', edge₂', ext₂'] at *
          omega
        · have he1''_0 : edge₁''.count q = 0 := by omega
          have := h2''_plan.count_le_out q
          omega
      have hc1''_disj : SlotMapDisjoint m₂ (c₁''.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩; exact (hc1''_sub p hp).2
      have hc1''_ni_t1 : ∀ k ∈ c₁''.map Prod.fst, t₁.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hc1'_ni p.1 (List.mem_map.mpr ⟨p, (hc1''_sub p hp).1, rfl⟩)
      have hc2''_ni_t1 : ∀ k ∈ c₂''.map Prod.fst, t₁.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have hm0 : m_in p.1 = none := hdisj_c2_m p.1 (List.mem_map.mpr ⟨p, (hc2'_sub p (hc2''_sub p hp)).1, rfl⟩)
        exact hni_t1_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp
          (List.mem_append_right _ (hc2'_sub p (hc2''_sub p hp)).1), rfl⟩)) hm0
      let F₃ := F ++ (t₂.guardKeys.filter (fun k => (m_in k).isNone) ++ bp2_ext ++ raw2_ext).filter fun k => (m₂ k).isNone
      have hF3_disj : SlotMapDisjoint m₂ F₃ := SlotMapDisjoint.append_iff.mpr
        ⟨hF2_out.1, fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
      have hF3_nw : ∀ k ∈ F₃, k ∉ t₁.writtenKeys := fun k hk hc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hF_nw k h1 (by simp [BackTree.writtenKeys, hc])
        · rcases List.mem_append.mp (List.mem_filter.mp h2).1 with h2a | h2b
          · exact h12_disj k h2a (by
              cases hm : m_in k with
              | none => rfl
              | some v =>
                have hfn := Option.isNone_iff_eq_none.mp (List.mem_filter.mp h2).2
                rw [(hext₁.trans hext₂) k v hm] at hfn; cases hfn) hc
          · exact hraw2_disj k h2b hc
      let w₃ := (watch.filter fun k => (m₂ k).isNone) ++ c₂''.map Prod.fst
      have hw3_disj : SlotMapDisjoint m₂ w₃ := SlotMapDisjoint.append_iff.mpr
        ⟨(fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2), hc2''_disj⟩
      have hw3_ni : ∀ k ∈ w₃, t₁.KeyNonInterf k := fun k hk => by
        rcases List.mem_append.mp hk with ha | hb
        · have haf := List.mem_filter.mp ha
          exact hni_t1_of (hw_ni k haf.1) (hw_disj k haf.1)
        · exact hc2''_ni_t1 k hb
      have hw3_nr : ∀ k ∈ w₃, k ∉ c₁''.map Prod.fst := fun k hk hkc => by
        rw [List.mem_map] at hkc; rcases hkc with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hk with ha | hb
        · exact hw_nr p.1 (List.mem_filter.mp ha).1
            (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p (hc1''_sub p hp).1)), rfl⟩)
        · rw [List.mem_map] at hb; rcases hb with ⟨q, hq, hqe⟩
          exact hc12_disj p.1 (List.mem_map.mpr ⟨p, hc1'_sub p (hc1''_sub p hp).1, rfl⟩)
            (List.mem_map.mpr ⟨q, (hc2'_sub q (hc2''_sub q hq)).1, hqe⟩)
      have hrem1''_out : ∀ p ∈ c₁'', ∀ q ∈ t₁.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq =>
        hrem_out p ((hc_mem p).mp (List.mem_append_left _ (hc1'_sub p (hc1''_sub p hp).1)))
          q (by simp [BackTree.allOutKeys, hq]) heq
      have hext3_nao : ∀ p ∈ edge₁'' ++ ext₁'', p ∉ o₁'.flatten := fun p hp ho1' => by
        have ho1 : p ∈ o₁.flatten := List.count_pos_iff.mp (by
          have := (hcnt1 p).2; have := List.count_pos_iff.mpr ho1'; omega)
        rcases List.mem_append.mp hp with h1 | h2
        · have h1' : p ∈ edge₁ := List.count_pos_iff.mp (by
            have := hsp_e1''.2.1 p; have := hsp_e1.2.1 p; have := List.count_pos_iff.mpr h1
            dsimp only [edge₁'', edge_ext₁'', edge₁'] at *; omega)
          exact ho12_disj p ho1 (List.count_pos_iff.mp (by
            have := hs2_o2 p; have := List.count_pos_iff.mpr h1'; omega))
        · have hp_ex : p ∈ extEdge := List.count_pos_iff.mp (by
            have := hsp_e1''.2.2.1 p; have := hsp_e1.2.2.1 p; have := hext_cnt p
            have := List.count_pos_iff.mpr h2; dsimp only [ext₁'', edge_ext₁'', ext₁'] at *; omega)
          exact hext_nao p hp_ex (by simp [BackKeyTree.flatten, ho1])
      icases (ih₁ m₂ n₁' o₁' d₁' e₁'' c₁'' s₁'' (edge₁'' ++ ext₁'') F₃ w₃ TermPost' Ψ) $$
          [] H1'_m2 Hpool₂ He1'' Hwp2 with Hres3
      · ipureintro; exact ⟨hF3_disj, hF3_nw, hw3_disj, hw3_ni, hw3_nr, hc1''_disj, hc1''_ni_t1,
          hc1''_nd, hrem1''_out, hc1''_rm, h1''_plan, hc1''_cnt, hext3_nao, hbypass₁'⟩
      imod Hres3 with ⟨%m₃, ⟨%n₁'', %o₁'', %d₁'', %e₁''', %em₃, %c₁''', %s₁''', %edge_ext₁''',
          %⟨hext₃, hF3_out, hw3_out, hc1'''_disj, hc1'''_ni, hc1'''_nd, hc1'''_sub, hc1'''_ms, _,
            hem3_sub, hcnt3, hrm1'', h1'''_plan, hc1'''_cnt, hc1'''_le, hfin3, hn1''_sub, hn1''_cnt,
            hunblock3, hunblock3_pres, hbypass₁_m3, ⟨hbypass_raw₁_m3, hnoempty₁', hzero₁', hunf₁', hq₃⟩⟩,
          H1'', Hpool₃, He1''', Hem3⟩, HΨ⟩
      rw [SlotMapDisjoint.append_iff] at hF3_out
      have hsame₂' : ∀ k ∈ t₂.guardKeys, (m₃ k).isSome = (m₂ k).isSome := fun k hk => by
        cases hm2 : m₂ k with
        | some v => simp [hext₃ k v hm2]
        | none =>
          have hm0 : m_in k = none := by
            cases hm : m_in k with
            | none => rfl
            | some v => rw [(hext₁.trans hext₂) k v hm] at hm2; cases hm2
          simp [hF3_out.2 k (List.mem_filter.mpr
            ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hm0]⟩)),
              by simp [hm2]⟩)]
      have hbypass₂_m3 : ∀ b ∈ (BackTree.compose t₁ t₂).bypassReqs, BypassReady m₃ b := fun b hb => by
        simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter] at hb
        rcases hb with h1 | h2
        · exact hbypass₁_m3 b h1.1
        · by_cases hraw : b ∈ t₁.rawOwnedBypasses
          · exact hbypass_raw₁_m3 b hraw
          · by_cases hnf : bypassDoneBool m_in b = true
            · exact Or.inl (BypassSig.doneAt_of_extendsOn
                (hext₁.trans (hext₂.trans hext₃)).to_on ((bypassDoneBool_eq_true_iff m_in b).mp hnf))
            · exact BypassReady.of_extends_pair hext₃
                (fun k hk => by
                  cases hm2 : m₂ k with
                  | some v => simp [hext₃ k v hm2]
                  | none =>
                    have hbf : b ∈ t₂.bypassReqs.filter fun b =>
                        !bypassDoneBool m_in b && !t₁.ownedBypasses.contains b &&
                          !t₁.rawOwnedBypasses.contains b :=
                      List.mem_filter.mpr ⟨h2.1, Bool.and_eq_true _ _ |>.mpr
                        ⟨Bool.and_eq_true _ _ |>.mpr ⟨by simp [hnf], h2.2⟩, by simp [hraw]⟩⟩
                    simp [hF3_out.2 k (List.mem_filter.mpr
                      ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbf, hk⟩)),
                        by simp [hm2]⟩)])
                (hbypass₂_m2 b h2.1)
      have hbypass_raw_tot : ∀ b ∈ (BackTree.compose t₁ t₂).rawOwnedBypasses, BypassReady m₃ b := fun b hb => by
        simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
        rcases hb with h1 | h2
        · exact hbypass_raw₁_m3 b h1.1
        · exact BypassReady.of_extends_pair hext₃
            (fun k hk => by
              cases hm2 : m₂ k with
              | some v => simp [hext₃ k v hm2]
              | none =>
                simp [hF3_out.2 k (List.mem_filter.mpr
                  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr h2, hk⟩),
                    by simp [hm2]⟩)])
            (hbypass_raw₂_m2 b h2.1)
      ihave H2'_m3 := BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t₂ hext₃ hsame₂' n₂' o₂' d₂' $$ H2'
      ihave He2''_m3 := WireSlotBag_extends e₂'' hext₃ $$ He2''
      ihave Hem1r_m3 := WireSlotBag_extends em₁_rest (hext₂.trans hext₃) $$ Hem1_rest
      ihave Hem2r_m3 := WireSlotBag_extends em₂_rest hext₃ $$ Hem2_rest
      ihave %hem3_has := WireSlotBag_to_hasKeys $$ Hem3
      have hmem_c2''_em3 : ∀ p ∈ c₂'', m₃ p.1 = none ∨ p ∈ em₃ := fun p hp => by
        rcases hw3_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
        · exact Or.inl hn
        · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
          exact (hrem_out p ((hc_mem p).mp (List.mem_append_right _ (hc2'_sub p (hc2''_sub p hp)).1)) q
            (by simp [BackTree.allOutKeys, hem3_sub q hq]) hqe.symm) ▸ hq
      icases (WireSlotBag_transferReady env ctx bridge L γt slotRes m₃ c₂'' n₂'.flatten e₂'' em₃
          hmem_c2''_em3 hc2''_nd hrm2') $$ [He2''_m3 Hem3] with
        ⟨%c₂''', %e₂''', %em₃_rest, %⟨hc2'''_sub, hc2'''_none, hc2'''_nd, hc2'''_rm, hem3r_sub, hem3r_keep, hcnt_tr3⟩,
          He2''', Hem3_rest⟩
      · iframe He2''_m3 Hem3
      obtain ⟨ext_tot, hext_tot_rm, hext_tot_eq⟩ := WireSlotBag_removeSlotKeys?_combine
        env ctx bridge L γt slotRes m₃ hrm1'' hc2'''_rm
      have h_ee1''_le1 : ∀ q, edge₁''.count q + ext₁''.count q ≤ 1 := fun q => by
        have := hc1''_cnt q; have := (hcnt_tr2 q).1; have := (hcnt1 q).1; have := hc1_le1 q
        dsimp only [edge₁'', ext₁''] at *; simp only [List.count_append] at *; omega
      have hsp_e1''' := splitDisjSub edge₁'' ext₁'' edge_ext₁'''
        (fun q => by have := (hc1'''_le q).2; simp only [List.count_append] at *; omega) h_ee1''_le1
      let edge₁''' := edge_ext₁'''.filter (edge₁''.contains ·)
      let ext₁''' := edge_ext₁'''.filter (!edge₁''.contains ·)
      have hc1'''_cnt : ∀ q, c₁'''.count q = s₁'''.count q + (edge₁''' ++ ext₁''').count q := fun q => by
        have := hc1'''_cnt q; have := hsp_e1'''.1 q
        dsimp only [edge₁''', ext₁'''] at *; simp only [List.count_append] at *; omega
      have h_se2''_1 : ∀ q, s₂''.count q + (edge₂'' ++ ext₂'').count q ≤ 1 := fun q => by
        have := hc2''_cnt q; have := (hcnt2 q).1; have := (hcnt_tr1 q).1; have := hc2_le1 q
        dsimp only [edge₂'', ext₂''] at *; omega
      have hsp_c2''' := splitDisjSub s₂'' (edge₂'' ++ ext₂'') c₂'''
        (fun q => by have := (hcnt_tr3 q).1; have := hc2''_cnt q; omega) h_se2''_1
      let s₂''' := c₂'''.filter (s₂''.contains ·)
      let edge_ext₂''' := c₂'''.filter (!s₂''.contains ·)
      have h_ee2''_le1 : ∀ q, edge₂''.count q + ext₂''.count q ≤ 1 := fun q => by
        have := h_se2''_1 q; simp only [List.count_append] at this; omega
      have hsp_e2''' := splitDisjSub edge₂'' ext₂'' edge_ext₂'''
        (fun q => by have := hsp_c2'''.2.2.1 q; simp only [List.count_append] at *; omega) h_ee2''_le1
      let edge₂''' := edge_ext₂'''.filter (edge₂''.contains ·)
      let ext₂''' := edge_ext₂'''.filter (!edge₂''.contains ·)
      have hc2'''_cnt : ∀ q, c₂'''.count q = s₂'''.count q + (edge₂''' ++ ext₂''').count q := fun q => by
        have := hsp_c2'''.1 q; have := hsp_e2'''.1 q
        dsimp only [s₂''', edge_ext₂''', edge₂''', ext₂'''] at *
        simp only [List.count_append] at *; omega
      have h2'''_plan : BackTreePlan t₂ s₂''' n₂' o₂' := BackTreePlan_mono (ctx := ctx) (hp := h2''_plan)
        (fun q => by have := h_se2''_1 q; omega) hsp_c2'''.2.1
      have h_edge2'''_o1'' : ∀ q, edge₂'''.count q + s₁'''.count q ≤ o₁''.flatten.count q := fun q => by
        by_cases hq : 0 < edge₂'''.count q
        · have hmem_q : q ∈ edge₂''' := List.count_pos_iff.mp hq
          have hmem_c2''' : q ∈ c₂''' := hsp_c2'''.2.2.2.2 _ (hsp_e2'''.2.2.2.1 _ hmem_q)
          have hm3_none : m₃ q.1 = none := (hc2'''_sub q hmem_c2''').2
          have hem3_0 : em₃.count q = 0 := List.count_eq_zero.mpr fun hm => by
            have := (hem3_has q hm).isSome; rw [hm3_none] at this; simp at this
          have h_c1''_0 : c₁''.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hc12_disj q.1 (List.mem_map.mpr ⟨q, hc1'_sub q (hc1''_sub q hm).1, rfl⟩)
              (List.mem_map.mpr ⟨q, (hc2'_sub q (hc2''_sub q (hc2'''_sub q hmem_c2''').1)).1, rfl⟩)
          have h_c1'''_0 : c₁'''.count q = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans (hcnt3 q).1 (Nat.le_of_eq h_c1''_0))
          have h_s1'''_0 : s₁'''.count q = 0 := by have := hc1'''_cnt q; omega
          have h_o1''_eq := (hcnt3 q).2
          have := hsp_e2'''.2.1 q; have := hsp_e2''.2.1 q; have := h_edge2'_o1' q; have := hsp_c1''.2.1 q
          dsimp only [edge₂''', edge_ext₂''', edge₂'', edge₂', edge_ext₂', s₁'', edge₁'', ext₁''] at *
          omega
        · have he2'''_0 : edge₂'''.count q = 0 := by omega
          have := h1'''_plan.count_le_out q
          omega
      have hc12'''_nd : ((c₁''' ++ c₂''').map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hc1'''_nd, hc2'''_nd, fun k hk1 k2 hk2 hke => ?_⟩
        rw [List.mem_map] at hk1 hk2
        rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
        exact hc12_disj p1.1 (List.mem_map.mpr ⟨p1, hc1'_sub p1 (hc1''_sub p1 (hc1'''_sub p1 hp1)).1, rfl⟩)
          (List.mem_map.mpr ⟨p2, (hc2'_sub p2 (hc2''_sub p2 (hc2'''_sub p2 hp2).1)).1, hke.symm⟩)
      have hc12'''_disj : SlotMapDisjoint m₃ ((c₁''' ++ c₂''').map Prod.fst) := fun k hk => by
        rw [List.map_append, List.mem_append] at hk
        rcases hk with h1 | h2
        · exact hc1'''_disj k h1
        · rw [List.mem_map] at h2; rcases h2 with ⟨p, hp, rfl⟩; exact (hc2'''_sub p hp).2
      have hc12'''_ni : ∀ k ∈ (c₁''' ++ c₂''').map Prod.fst,
          (BackTree.compose t₁ t₂).KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp
            (List.mem_append_left _ (hc1'_sub p (hc1''_sub p (hc1'''_sub p hp1)).1)), rfl⟩)
        · exact hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp
            (List.mem_append_right _ (hc2'_sub p (hc2''_sub p (hc2'''_sub p hp2).1)).1), rfl⟩)
      have h_n1''_le : ∀ q, c₁'''.count q ≤ n₁''.flatten.count q := fun q => by
        have := removeSlotKeys?_count hrm1'' q; omega
      have h_n2'_le : ∀ q, c₂'''.count q ≤ n₂'.flatten.count q := fun q => by
        have := removeSlotKeys?_count hc2'''_rm q; omega
      have h_s1e1_ni_n2' : ∀ p ∈ s₁''' ++ edge₁''', p ∉ n₂'.flatten := fun p hp hc => by
        have hp_c1''' : p ∈ c₁''' := List.count_pos_iff.mp (by
          have := hc1'''_cnt p; have := List.count_pos_iff.mpr hp
          simp only [List.count_append] at *; omega)
        have hp_rem : p ∈ remNeed := (hc_mem p).mp
          (List.mem_append_left _ (hc1'_sub p (hc1''_sub p (hc1'''_sub p hp_c1''')).1))
        have hnot_i2 : p.1 ∉ t₂.internalKeys := fun hi =>
          (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)).1 (by simp [BackTree.internalKeys, hi])
        have hp_n2 := (hn2'_sub p hc).elim id (fun hi => absurd hi hnot_i2)
        have hp_s1e1 : p ∈ s₁ ++ edge₁ := by
          rcases List.mem_append.mp hp with hs | he
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := (hc1'''_le p).1; have := hsp_c1''.2.1 p; have := (hc1'_le p).1
              have := List.count_pos_iff.mpr hs; dsimp only [s₁''] at *; omega))
          · exact List.mem_append_right _ (List.count_pos_iff.mp (by
              have := hsp_e1'''.2.1 p; have := hsp_e1''.2.1 p; have := hsp_e1.2.1 p
              have := List.count_pos_iff.mpr he; dsimp only [edge₁''', edge₁'', edge₁'] at *; omega))
        exact hni2 p hp_s1e1 hp_n2
      have h_s2e2_ni_n1'' : ∀ p ∈ s₂''' ++ edge₂''', p ∉ n₁''.flatten := fun p hp hc => by
        have hp_c2''' : p ∈ c₂''' := List.count_pos_iff.mp (by
          have := hc2'''_cnt p; have := List.count_pos_iff.mpr hp
          simp only [List.count_append] at *; omega)
        have hp_rem : p ∈ remNeed := (hc_mem p).mp
          (List.mem_append_right _ (hc2'_sub p (hc2''_sub p (hc2'''_sub p hp_c2''').1)).1)
        have hnot_i1 : p.1 ∉ t₁.internalKeys := fun hi =>
          (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)).1 (by simp [BackTree.internalKeys, hi])
        have hp_n1' := (hn1''_sub p hc).elim id (fun hi => absurd hi hnot_i1)
        have hp_n1 := (hn1'_sub p hp_n1').elim id (fun hi => absurd hi hnot_i1)
        have hp_s2e2 : p ∈ s₂ ++ edge₂ := by
          rcases List.mem_append.mp hp with hs | he
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := hsp_c2'''.2.1 p; have := (hc2''_le p).1; have := hsp_c2.2.1 p
              have := List.count_pos_iff.mpr hs; dsimp only [s₂''', s₂'] at *; omega))
          · exact List.mem_append_right _ (List.count_pos_iff.mp (by
              have := hsp_e2'''.2.1 p; have := hsp_e2''.2.1 p; have := hsp_e2.2.1 p
              have := List.count_pos_iff.mpr he
              dsimp only [edge₂''', edge_ext₂''', edge₂'', edge_ext₂', edge₂'] at *; omega))
        exact hni1 p hp_s2e2 hp_n1
      have hs1'_1 : ∀ q, s₁'.count q ≤ 1 := fun q => by
        have := hc1'_cnt q; have := (hcnt1 q).1; have := hc1_le1 q; omega
      have hs1_1 : ∀ q, s₁.count q ≤ 1 := fun q => by
        have := hc1_cnt q; have := hc1_le1 q; omega
      have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by
        have := hc2_cnt q; have := hc2_le1 q; omega
      have hs2''_1 : ∀ q, s₂''.count q ≤ 1 := fun q => by
        have := hc2''_cnt q; have := (hcnt2 q).1; have := (hcnt_tr1 q).1; have := hc2_le1 q; omega
      have ho12' : ∀ p ∈ o₁''.flatten, p ∉ o₂'.flatten := fun p hp1 hp2 =>
        ho12_disj p
          (List.count_pos_iff.mp (by have := (hcnt3 p).2; have := (hcnt1 p).2; have := List.count_pos_iff.mpr hp1; omega))
          (List.count_pos_iff.mp (by have := (hcnt2 p).2; have := List.count_pos_iff.mpr hp2; omega))
      have hunblock_tot : BackTreeUnblockedOut t₁ s₁''' n₁'' o₁'' edge₁''' edge₂''' := by
        have hu1 : BackTreeUnblockedOut t₁ s₁' n₁' o₁' edge₁ edge₂' :=
          (hunblock1_pres edge₁ edge₂ hu_init).mono_ready (fun q hq =>
            List.mem_filter.mpr ⟨List.count_pos_iff.mp (by
                have := hsp_e2.2.1 q; have := List.count_pos_iff.mpr hq
                dsimp only [edge₂', edge_ext₂'] at *; omega),
              List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
                have := h_edge2'_o1' q; have := List.count_pos_iff.mpr hq; omega))⟩)
        have hu2 : BackTreeUnblockedOut t₁ s₁'' n₁' o₁' edge₁'' edge₂' :=
          (hu1.mono_remSelf (ctx := ctx) hs1'_1 hsp_c1''.2.1).mono_blocked (fun q hq =>
            List.count_pos_iff.mp (by
              have := hsp_e1''.2.1 q; have := hsp_e1.2.1 q; have := List.count_pos_iff.mpr hq
              dsimp only [edge₁'', edge_ext₁'', edge₁'] at *; omega))
        exact ((hunblock3_pres edge₁'' edge₂' hu2).mono_ready (fun q hq =>
          List.mem_filter.mpr ⟨List.count_pos_iff.mp (by
              have := hsp_e2'''.2.1 q; have := hsp_e2''.2.1 q; have := List.count_pos_iff.mpr hq
              dsimp only [edge₂''', edge_ext₂''', edge₂'', edge_ext₂'] at *; omega),
            List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
              have := h_edge2'''_o1'' q; have := List.count_pos_iff.mpr hq; omega))⟩)).mono_blocked
          (fun q hq => List.count_pos_iff.mp (by
            have := hsp_e1'''.2.1 q; have := List.count_pos_iff.mpr hq
            dsimp only [edge₁'''] at *; omega))
      have hplan_tot : BackTreePlan (.compose t₁ t₂) (s₁''' ++ edge₁''' ++ s₂''' ++ edge₂''')
          (.compose n₁'' n₂') (.compose o₁'' o₂') :=
        .compose_rlr h1'''_plan h2'''_plan
          (fun q => by simp only [List.count_append])
          h_edge2'''_o1''
          (fun q => by
            have := hsp_e1'''.2.1 q; have := hsp_c2'''.2.1 q; have := h_edge1''_o2' q
            dsimp only [edge₁''', s₂'''] at *; omega)
          (fun q => by
            have := h_n1''_le q; have := hc1'''_cnt q; have := hsp_e1'''.1 q
            dsimp only [edge₁''', ext₁'''] at *; simp only [List.count_append] at *; omega)
          (fun q => by
            have := h_n2'_le q; have := hc2'''_cnt q; have := hsp_e2'''.1 q
            dsimp only [s₂''', edge_ext₂''', edge₂''', ext₂'''] at *
            simp only [List.count_append] at *; omega)
          h_s1e1_ni_n2' h_s2e2_ni_n1'' ho12' hunblock_tot
      have hw_tot : ∀ k ∈ watch, m₃ k = none ∨ k ∈ (em₁_rest ++ em₂_rest ++ em₃_rest).map Prod.fst := by
        intro k hk
        by_cases hk1 : m₁ k = none
        · by_cases hk2 : m₂ k = none
          · rcases hw3_out k (List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hk2]⟩)) with hn | hin
            · exact Or.inl hn
            · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
              have hnot : q.1 ∉ c₂''.map Prod.fst := fun hc => by
                rw [List.mem_map] at hc; rcases hc with ⟨p2, hp2, hp2e⟩
                rw [← hp2e] at hqe
                exact hw_nr p2.1 (hqe ▸ hk) (List.mem_map.mpr ⟨p2, (hc_mem p2).mp
                  (List.mem_append_right _ (hc2'_sub p2 (hc2''_sub p2 hp2)).1), rfl⟩)
              exact List.mem_map.mpr ⟨q, List.mem_append_right _ (hem3r_keep q hq hnot), hqe⟩
          · have hk2_some : (m₁ k).isNone = true := by simp [hk1]
            rcases hw2_out k (List.mem_append_left _ (List.mem_filter.mpr ⟨hk, hk2_some⟩)) with hn | hin
            · exact absurd hn hk2
            · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
              have hnot : q.1 ∉ c₁'.map Prod.fst := fun hc => by
                rw [List.mem_map] at hc; rcases hc with ⟨p1, hp1, hp1e⟩
                rw [← hp1e] at hqe
                exact hw_nr p1.1 (hqe ▸ hk) (List.mem_map.mpr ⟨p1, (hc_mem p1).mp
                  (List.mem_append_left _ (hc1'_sub p1 hp1)), rfl⟩)
              exact List.mem_map.mpr ⟨q, List.mem_append_left _ (List.mem_append_right _ (hem2r_keep q hq hnot)), hqe⟩
        · rcases hw1_out k (List.mem_append_left _ hk) with hn | hin
          · exact absurd hn hk1
          · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
            have hnot : q.1 ∉ c₂.map Prod.fst := fun hc => by
              rw [List.mem_map] at hc; rcases hc with ⟨p2, hp2, hp2e⟩
              rw [← hp2e] at hqe
              exact hw_nr p2.1 (hqe ▸ hk) (List.mem_map.mpr ⟨p2, (hc_mem p2).mp (List.mem_append_right _ hp2), rfl⟩)
            exact List.mem_map.mpr ⟨q, List.mem_append_left _ (List.mem_append_left _ (hem1r_keep q hq hnot)), hqe⟩
      have hcnt_tot : ∀ q, (c₁''' ++ c₂''').count q ≤ remNeed.count q ∧
          (remNeed.count q - (c₁''' ++ c₂''').count q) + (BackKeyTree.compose o₁'' o₂').flatten.count q +
            (em₁_rest ++ em₂_rest ++ em₃_rest).count q = (BackKeyTree.compose o₁ o₂).flatten.count q := fun q => by
        have hcc := hc_cnt q
        have ha1 := hcnt1 q; have ha2 := hcnt2 q; have ha3 := hcnt3 q
        have ht1 := hcnt_tr1 q; have ht2 := hcnt_tr2 q; have ht3 := hcnt_tr3 q
        simp only [BackKeyTree.flatten, List.count_append] at *
        omega
      have hms_tot : ∀ p ∈ remNeed, p ∉ c₁''' ++ c₂''' → (m₃ p.1).isSome = true := fun p hp hnot => by
        rcases List.mem_append.mp ((hc_mem p).mpr hp) with hp1 | hp2
        · by_cases h1 : p ∈ c₁'
          · by_cases h11 : p ∈ c₁''
            · exact hc1'''_ms p h11 (fun hc => hnot (List.mem_append_left _ hc))
            · have hm2 : m₂ p.1 ≠ none := fun hn => h11 (hc1''_none p h1 hn)
              exact (hext₃).isSome (Option.isSome_iff_ne_none.mpr hm2)
          · exact (hext₂.trans hext₃).isSome (hc1'_ms p hp1 h1)
        · by_cases h2 : p ∈ c₂'
          · by_cases h22 : p ∈ c₂''
            · exact Option.isSome_iff_ne_none.mpr fun hn => hnot (List.mem_append_right _ (hc2'''_none p h22 hn))
            · exact (hext₃).isSome (hc2''_ms p h2 h22)
          · exact (hext₂.trans hext₃).isSome (Option.isSome_iff_ne_none.mpr fun hn => h2 (hc2'_none p hp2 hn))
      have hfin_tot : extEdge = [] → (d₁'' && d₂') = true ∧ c₁''' ++ c₂''' = [] ∧
          (BackKeyTree.compose o₁'' o₂').flatten = [] := by
        intro hnil; subst hnil
        have he1_nil : ext₁ = [] := list_eq_nil_of_count_zero ext₁ fun q => by have := hext_cnt q; simp at this; omega
        have he2_nil : ext₂ = [] := list_eq_nil_of_count_zero ext₂ fun q => by have := hext_cnt q; simp at this; omega
        have ho1'_ed2 := hunblock1 edge₁ edge₂ (fun p hp => by rw [he1_nil, List.append_nil] at hp; exact hp) hu_init
        have he2'_nil : edge₂' = [] := list_eq_nil_of_count_zero edge₂' fun q => by
          by_cases hq : q ∈ edge₂
          · have := h_edge2'_o1' q; rw [ho1'_ed2 q hq] at this; omega
          · have := hsp_e2.2.1 q; rw [List.count_eq_zero.mpr hq] at this
            dsimp only [edge₂', edge_ext₂'] at *; omega
        have hex_2' : edge₂' ++ ext₂' = [] := by
          rw [he2'_nil, list_eq_nil_of_count_zero ext₂' fun q => by
            have h1 := hsp_e2.2.2.1 q; dsimp only [ext₂', edge_ext₂'] at *; rw [he2_nil, List.count_nil] at h1; omega]; rfl
        obtain ⟨hd2, hc2''_nil, ho2'_nil⟩ := hfin2 hex_2'
        have he1''_nil : edge₁'' = [] := list_eq_nil_of_count_zero edge₁'' fun q => by
          have := h_edge1''_o2' q; rw [ho2'_nil, List.count_nil] at this; omega
        have hex_1'' : edge₁'' ++ ext₁'' = [] := by
          rw [he1''_nil, list_eq_nil_of_count_zero ext₁'' fun q => by
            have h1 := hsp_e1''.2.2.1 q; have h2 := hsp_e1.2.2.1 q
            dsimp only [ext₁'', edge_ext₁'', ext₁'] at *; rw [he1_nil, List.count_nil] at h2; omega]; rfl
        obtain ⟨hd1, hc1'''_nil, ho1''_nil⟩ := hfin3 hex_1''
        have hc2'''_nil : c₂''' = [] := by
          cases c₂''' with | nil => rfl | cons x _ => exact absurd (hc2'''_sub x (.head _)).1 (by rw [hc2''_nil]; simp)
        exact ⟨by simp [hd1, hd2], by simp [hc1'''_nil, hc2'''_nil],
          by simp [BackKeyTree.flatten, ho1''_nil, ho2'_nil]⟩
      have hunblock_tot_pred := compose_unblocked_tot (ctx := ctx) hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hext_cnt hs2_1
        (fun q => by have := hsp_c2.2.1 q; dsimp only [s₂'] at *; exact this)
        (fun q => by have := hsp_e2.2.1 q; dsimp only [edge₂', edge_ext₂'] at *; exact this)
        (fun q => by have := hsp_e2.2.2.1 q; dsimp only [ext₂', edge_ext₂'] at *; exact this)
        (fun q => by have := (hcnt1 q).2; omega)
        (fun q => by have := (hcnt2 q).2; omega)
        (fun q => by have := (hcnt3 q).2; omega)
        h_edge2'_o1' (fun h => (hfin_tot h).2.2) hunblock1 hunblock2
      have hunblock_pres_pred := compose_unblocked_pres (ctx := ctx) hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hs1'_1 hs2_1 hs2''_1
        (fun q => by have := hsp_c1''.2.1 q; dsimp only [s₁''] at *; exact this)
        (fun q => by have := hsp_c2.2.1 q; dsimp only [s₂'] at *; exact this)
        (fun q => by have := hsp_c2'''.2.1 q; dsimp only [s₂'''] at *; exact this)
        (fun q => by have := hsp_e1.2.1 q; dsimp only [edge₁'] at *; exact this)
        (fun q => by have := hsp_e1''.2.1 q; dsimp only [edge₁'', edge_ext₁''] at *; exact this)
        (fun q => by have := hsp_e1'''.2.1 q; dsimp only [edge₁'''] at *; exact this)
        (fun q => by have := hsp_e2.2.1 q; dsimp only [edge₂', edge_ext₂'] at *; exact this)
        (fun q => by have := hsp_e2''.2.1 q; dsimp only [edge₂''] at *; exact this)
        (fun q => by have := hsp_e2'''.2.1 q; dsimp only [edge₂''', edge_ext₂'''] at *; exact this)
        (fun q => by have := (hcnt1 q).2; omega)
        (fun q => by have := (hcnt2 q).2; omega)
        (fun q => by have := (hcnt3 q).2; omega)
        h_edge2'''_o1'' h_edge1''_o2' h_s1e1_ni_n2' h_s2e2_ni_n1'' ho12'
        hunblock1_pres hunblock2_pres hunblock3_pres
      have hc2_drop_edge2 : ∀ p ∈ c₂, p ∈ c₂' ∨ p ∈ edge₂ := fun p hp => by
        by_cases hmem : p ∈ c₂'
        · exact Or.inl hmem
        · right
          rcases hw1_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
          · exact absurd hn (fun h => hmem (hc2'_none p hp h))
          · rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
            have hpeq : p = q := hrem_out p ((hc_mem p).mp (List.mem_append_right _ hp)) q
              (by simp [BackTree.allOutKeys, hem1_sub q hq]) hqe.symm
            subst hpeq
            have ho1 : p ∈ o₁.flatten := List.count_pos_iff.mp (by
              have := (hcnt1 p).2; have := List.count_pos_iff.mpr hq; omega)
            have hs2_0 : s₂.count p = 0 := List.count_eq_zero.mpr fun hm => ho12_disj p ho1
              (List.count_pos_iff.mp (by have := hs2_o2 p; have := List.count_pos_iff.mpr hm; omega))
            have hex2_0 : ext₂.count p = 0 := List.count_eq_zero.mpr fun hm =>
              hext_nao p (List.count_pos_iff.mp (by have := hext_cnt p; have := List.count_pos_iff.mpr hm; omega))
                (by simp [BackKeyTree.flatten, ho1])
            exact List.count_pos_iff.mp (by
              have := hc2_cnt p; have := List.count_pos_iff.mpr hp; simp only [List.count_append] at *; omega)
      have hc1'_drop_edge1 : ∀ p ∈ c₁', p ∈ c₁'' ∨ p ∈ edge₁ := fun p hp => by
        by_cases hmem : p ∈ c₁''
        · exact Or.inl hmem
        · right
          rcases hw2_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
          · exact absurd hn (fun h => hmem (hc1''_none p hp h))
          · rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
            have hpeq : p = q := hrem_out p ((hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp))) q
              (by simp [BackTree.allOutKeys, hem2_sub q hq]) hqe.symm
            subst hpeq
            have ho2 : p ∈ o₂.flatten := List.count_pos_iff.mp (by
              have := (hcnt2 p).2; have := List.count_pos_iff.mpr hq; omega)
            have hs1'_0 : s₁'.count p = 0 := List.count_eq_zero.mpr fun hm => ho12_disj p
              (List.count_pos_iff.mp (by
                have := (hc1'_le p).1; have := hs1_o1 p; have := List.count_pos_iff.mpr hm; omega)) ho2
            have hex1'_0 : ext₁'.count p = 0 := List.count_eq_zero.mpr fun hm =>
              hext_nao p (List.count_pos_iff.mp (by
                have := hsp_e1.2.2.1 p; have := hext_cnt p; have := List.count_pos_iff.mpr hm
                dsimp only [ext₁'] at *; omega)) (by simp [BackKeyTree.flatten, ho2])
            exact List.count_pos_iff.mp (by
              have := hsp_e1.1 p; have := hsp_e1.2.1 p; have := hc1'_cnt p; have := List.count_pos_iff.mpr hp
              dsimp only [edge₁', ext₁'] at *; simp only [List.count_append] at *; omega)
      have hem3_edge2''_zero : ∀ q ∈ edge₂'', em₃.count q = 0 := fun q hq => by
        have hq_ed2' : q ∈ edge₂' := List.count_pos_iff.mp (by
          have := hsp_e2''.2.1 q; have := List.count_pos_iff.mpr hq; dsimp only [edge₂''] at *; omega)
        have hqo1' : q ∈ o₁'.flatten := List.count_pos_iff.mp (by
          have := h_edge2'_o1' q; have := List.count_pos_iff.mpr hq_ed2'; omega)
        have hq_ed2 : q ∈ edge₂ := List.count_pos_iff.mp (by
          have := hsp_e2.2.1 q; have := List.count_pos_iff.mpr hq_ed2'; dsimp only [edge₂', edge_ext₂'] at *; omega)
        have hu1_q : BackTreeUnblockedOut t₁ s₁'' n₁' o₁' edge₁ [q] :=
          ((hunblock1_pres edge₁ edge₂ hu_init).mono_ready fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact List.mem_filter.mpr ⟨hq_ed2, List.contains_iff_mem.mpr hqo1'⟩).mono_remSelf (ctx := ctx) hs1'_1 hsp_c1''.2.1
        exact hq₃ m₁ c₁' edge₁ [q] hunf₁ (fun _ h => hext₂.isSome h) hc1'_drop_edge1 hu1_q q (.head _)
      have hc2'''_eq_c2'' : ∀ q, c₂'''.count q = c₂''.count q := fun q => by
        have ht3 := hcnt_tr3 q
        by_cases hq : q ∈ c₂''
        · have hem3_0 : em₃.count q = 0 := by
            have hq_cnt := hc2''_cnt q; have hpos := List.count_pos_iff.mpr hq
            simp only [List.count_append] at hq_cnt
            rcases (by omega : 0 < s₂''.count q ∨ 0 < edge₂''.count q ∨ 0 < ext₂''.count q) with hs | he | hex
            · exact List.count_eq_zero.mpr fun hm => ho12_disj q
                (List.count_pos_iff.mp (by
                  have := (hcnt3 q).2; have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega))
                (List.count_pos_iff.mp (by
                  have := (hc2''_le q).1; have := hsp_c2.2.1 q; have := hs2_o2 q
                  have := List.count_pos_iff.mpr (List.count_pos_iff.mp hs)
                  dsimp only [s₂'] at *; omega))
            · exact hem3_edge2''_zero q (List.count_pos_iff.mp he)
            · have hq_ex : q ∈ extEdge := List.count_pos_iff.mp (by
                have := hsp_e2''.2.2.1 q; have := hsp_e2.2.2.1 q; have := hext_cnt q
                dsimp only [ext₂'', ext₂', edge_ext₂'] at *; omega)
              exact List.count_eq_zero.mpr fun hm => hext_nao q hq_ex (by
                simp only [BackKeyTree.flatten, List.mem_append]; exact Or.inl (List.count_pos_iff.mp (by
                  have := (hcnt3 q).2; have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega)))
          omega
        · have := List.count_eq_zero.mpr hq; omega
      have hquiesc_comp : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
          (t₁.compose t₂).UnfiredHasRem m_unf r_unf (.compose n₁ n₂) (.compose o₁ o₂) →
          (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
          (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
          BackTreeUnblockedOut (.compose t₁ t₂) remSelf (.compose n₁ n₂) (.compose o₁ o₂) blocked₀ readyOut →
          ∀ q ∈ readyOut, (em₁_rest ++ em₂_rest ++ em₃_rest).count q = 0 := by
        intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
        unfold BackTree.UnfiredHasRem at hunf
        rcases hunf with ⟨ho, _⟩ | ⟨hunf1_u, hunf2_u⟩
        · intro q _
          simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
          have ht1 := hcnt_tr1 q; have ht2 := hcnt_tr2 q; have ht3 := hcnt_tr3 q
          have ha1 := (hcnt1 q).2; have ha2 := (hcnt2 q).2; have ha3 := (hcnt3 q).2
          rw [ho.1, List.count_nil] at ha1; rw [ho.2, List.count_nil] at ha2
          simp only [List.count_append]; omega
        · have hem_le_sum : ∀ q, (em₁_rest ++ em₂_rest ++ em₃_rest).count q ≤ em₁.count q + em₂.count q + em₃.count q := fun q => by
            have := (hcnt_tr1 q).2; have := (hcnt_tr2 q).2; have := (hcnt_tr3 q).2
            simp only [List.count_append]; omega
          have hem1_tot : ∀ b ro, (∀ p ∈ r_unf.filter (n₁.flatten.contains ·), p ∈ c₁ ∨ p ∈ b) →
              BackTreeUnblockedOut t₁ s₁ n₁ o₁ b ro → ∀ q ∈ ro, em₁.count q = 0 := fun b ro hsub hu1 q hq => by
            cases hd1 : d₁
            · exact hq₁ m_in (r_unf.filter (n₁.flatten.contains ·)) b ro
                (hres1_unf r_unf _ (fun p hp hpn => List.mem_filter.mpr ⟨hp, List.contains_iff_mem.mpr hpn⟩)
                  (hunf1_u.mono hm_sub fun _ h => h))
                (fun _ h => h) hsub hu1 q hq
            · have := (hcnt1 q).2; rw [ho1_nil_of_d1 hd1, List.count_nil] at this; omega
          have hc2_eq_of : (∀ r ∈ edge₂, em₁.count r = 0) → ∀ p ∈ c₂, p ∈ c₂' := fun hem1_ed p hp => by
            by_cases hnc : p ∈ c₂'
            · exact hnc
            · rcases hw1_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
              · exact absurd (hc2'_none p hp hn) hnc
              · rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
                have hpeq : p = q := hrem_out p ((hc_mem p).mp (List.mem_append_right _ hp)) q
                  (by simp [BackTree.allOutKeys, hem1_sub q hq]) hqe.symm
                subst hpeq
                have := hem1_ed p ((hc2_drop_edge2 p hp).resolve_left hnc)
                have := List.count_pos_iff.mpr hq; omega
          have hem2_tot : ∀ b ro, (∀ r ∈ edge₂, em₁.count r = 0) →
              (∀ p ∈ r_unf.filter (n₂.flatten.contains ·), p ∈ c₂ ∨ p ∈ b) →
              BackTreeUnblockedOut t₂ s₂ n₂ o₂ b ro → ∀ q ∈ ro, em₂.count q = 0 := fun b ro hem1_ed hsub hu2 q hq => by
            cases hd2 : d₂
            · have hc2'_eq : ∀ p, c₂'.count p = c₂.count p := fun p =>
                Nat.le_antisymm (hc2'_le_c2 p) (by
                  by_cases hp : p ∈ c₂
                  · have := hc2_le1 p; have := List.count_pos_iff.mpr (hc2_eq_of hem1_ed p hp); omega
                  · rw [List.count_eq_zero.mpr hp]; exact Nat.zero_le _)
              have hs2'_eq : ∀ p, s₂'.count p = s₂.count p := fun p => by
                have := hc2'_eq p; have := hc2'_cnt p; have := hc2_cnt p
                have := hsp_c2.2.1 p; have := hsp_e2.2.1 p; have := hsp_e2.2.2.1 p
                dsimp only [s₂', edge₂', ext₂', edge_ext₂'] at *; simp only [List.count_append] at *; omega
              exact hq₂ m_in (r_unf.filter (n₂.flatten.contains ·)) b ro
                (hres2_unf r_unf _ (fun p hp hpn => List.mem_filter.mpr ⟨hp, List.contains_iff_mem.mpr hpn⟩)
                  (hunf2_u.mono hm_sub fun _ h => h))
                (fun _ h => hext₁.isSome h)
                (fun p hp => (hsub p hp).imp (hc2_eq_of hem1_ed p) id)
                (hu2.congr_remSelf fun p => (hs2'_eq p).symm) q hq
            · have := (hcnt2 q).2; rw [ho2_nil_of_d2 hd2, List.count_nil] at this; omega
          have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
              {b₀ ro : List (BackSlotKey × SymTy)},
              BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
              (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ b₀) →
              t₀ = .compose t₁ t₂ → rs = remSelf → nt₀ = .compose n₁ n₂ → ot₀ = .compose o₁ o₂ →
              ∀ q ∈ ro, em₁.count q = 0 ∧ em₂.count q = 0 ∧ em₃.count q = 0 := by
            intro t₀ rs nt₀ ot₀ b₀ ro hu
            induction hu with
            | nil => intro _ _ _ _ _ _ hq; cases hq
            | empty_blocked =>
              intro hr_nil ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              have hr1_c1 : ∀ p ∈ r_unf.filter (n₁.flatten.contains ·),
                  p ∈ c₁ ∨ p ∈ ([] : List (BackSlotKey × SymTy)) := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hr_nil p hpf.1 with hm | hnil
                · exact Or.inl (hc1_of_n1 p hm (List.contains_iff_mem.mp hpf.2))
                · cases hnil
              have hr2_c2 : ∀ p ∈ r_unf.filter (n₂.flatten.contains ·),
                  p ∈ c₂ ∨ p ∈ ([] : List (BackSlotKey × SymTy)) := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hr_nil p hpf.1 with hm | hnil
                · exact Or.inl (hc2_of_n2 p hm (List.contains_iff_mem.mp hpf.2))
                · cases hnil
              have hem1_z : ∀ r ∈ o₁.flatten, em₁.count r = 0 := fun r hr =>
                hem1_tot [] o₁.flatten hr1_c1 .empty_blocked r hr
              have hem1_all : ∀ r, em₁.count r = 0 := fun r =>
                if hr : r ∈ o₁.flatten then hem1_z r hr
                else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                  have := (hcnt1 r).2; have := List.count_pos_iff.mpr hm; omega))
              have hem2_z : ∀ r ∈ o₂.flatten, em₂.count r = 0 := fun r hr =>
                hem2_tot [] o₂.flatten (fun r _ => hem1_all r) hr2_c2 .empty_blocked r hr
              have hem2_all : ∀ r, em₂.count r = 0 := fun r =>
                if hr : r ∈ o₂.flatten then hem2_z r hr
                else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                  have := (hcnt2 r).2; have := List.count_pos_iff.mpr hm; omega))
              have hc1''_eq : ∀ r, c₁''.count r = c₁'.count r := fun r => by
                have := hcnt_tr2 r; have := hem2_all r; omega
              have hem3_all : ∀ r, em₃.count r = 0 := fun r =>
                if hr : r ∈ o₁'.flatten then
                  hq₃ m₁ c₁' [] o₁'.flatten hunf₁ (fun _ h => hext₂.isSome h)
                    (fun p hp => Or.inl (List.count_pos_iff.mp (by
                      rw [hc1''_eq p]; exact List.count_pos_iff.mpr hp))) .empty_blocked r hr
                else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                  have := (hcnt3 r).2; have := List.count_pos_iff.mpr hm; omega))
              exact ⟨hem1_all q, hem2_all q, hem3_all q⟩
            | mono_ready hs _ ih_u => exact fun hrb ht hrs hnt hot q hq => ih_u hrb ht hrs hnt hot q (hs q hq)
            | append _ _ il ir =>
              exact fun hrb ht hrs hnt hot q hq =>
                (List.mem_append.mp hq).elim (il hrb ht hrs hnt hot q) (ir hrb ht hrs hnt hot q)
            | @compose_left _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ b₁ _ hrem' hs1' hs2' hni2' hni1' _ h1 =>
              intro hrb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
                hrem' hs1' hs2' hni2' hni1'
              have h1' := (h1.congr_remSelf (fun r => (hcm r).1)).mono_blocked fun p hp =>
                (List.mem_append.mp hp).elim
                  (fun h => List.mem_append_left _ (List.count_pos_iff.mp (by
                    rw [(hcm p).2.1]; exact List.count_pos_iff.mpr h)))
                  (List.mem_append_right _)
              have hr1_sub : ∀ p ∈ r_unf.filter (n₁.flatten.contains ·), p ∈ c₁ ∨ p ∈ edge₁ ++ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc1_of_n1 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr (List.mem_append_right _ hb)
              have hem1_q : em₁.count q = 0 := hem1_tot (edge₁ ++ b₁) _ hr1_sub h1' q hq
              have hqo1 : q ∈ o₁.flatten := h1.sub_out q hq
              have hem2_q : em₂.count q = 0 := List.count_eq_zero.mpr fun hm => ho12_disj q hqo1
                (List.count_pos_iff.mp (by have := (hcnt2 q).2; have := List.count_pos_iff.mpr hm; omega))
              have hem3_q : em₃.count q = 0 := by
                if hqo1' : q ∈ o₁'.flatten then
                  have hu3 : BackTreeUnblockedOut t₁ s₁'' n₁' o₁' (edge₁ ++ b₁) [q] :=
                    ((hunblock1_pres (edge₁ ++ b₁) _ h1').mono_ready fun r hr => by
                      simp only [List.mem_singleton] at hr; subst hr
                      exact List.mem_filter.mpr ⟨hq, List.contains_iff_mem.mpr hqo1'⟩).mono_remSelf (ctx := ctx) hs1'_1 hsp_c1''.2.1
                  exact hq₃ m₁ c₁' (edge₁ ++ b₁) [q] hunf₁ (fun _ h => hext₂.isSome h)
                    (fun p hp => (hc1'_drop_edge1 p hp).imp id (List.mem_append_left _)) hu3 q (.head _)
                else
                  exact List.count_eq_zero.mpr fun hm => hqo1' (List.count_pos_iff.mp (by
                    have := (hcnt3 q).2; have := List.count_pos_iff.mpr hm; omega))
              exact ⟨hem1_q, hem2_q, hem3_q⟩
            | @compose_right _ _ _ s₁₀ edge₁₀ s₂₀ edge₂₀ _ _ _ _ b₁ _ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
              intro hrb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              have hcm := compose_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
                hrem' hs1' hs2' hni2' hni1'
              have h1' := (h1.congr_remSelf (fun r => (hcm r).1)).mono_blocked fun p hp =>
                (List.mem_append.mp hp).elim
                  (fun h => List.mem_append_left _ (List.count_pos_iff.mp (by
                    rw [(hcm p).2.1]; exact List.count_pos_iff.mpr h)))
                  (List.mem_append_right _)
              have hr1_sub : ∀ p ∈ r_unf.filter (n₁.flatten.contains ·), p ∈ c₁ ∨ p ∈ edge₁ ++ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc1_of_n1 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr (List.mem_append_right _ hb)
              have hem1_ed2 : ∀ r ∈ edge₂, em₁.count r = 0 := fun r hr =>
                hem1_tot (edge₁ ++ b₁) _ hr1_sub h1' r (List.count_pos_iff.mp (by
                  rw [(hcm r).2.2.2]; exact List.count_pos_iff.mpr hr))
              have hr2_sub : ∀ p ∈ r_unf.filter (n₂.flatten.contains ·), p ∈ c₂ ∨ p ∈ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc2_of_n2 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr hb
              have h2' := h2.congr_remSelf (fun r => (hcm r).2.2.1)
              have hem2_q : em₂.count q = 0 := hem2_tot b₁ _ hem1_ed2 hr2_sub h2' q hq
              have hqo2 : q ∈ o₂.flatten := h2.sub_out q hq
              have hem1_q : em₁.count q = 0 := List.count_eq_zero.mpr fun hm => ho12_disj q
                (List.count_pos_iff.mp (by have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega)) hqo2
              have hem3_q : em₃.count q = 0 := List.count_eq_zero.mpr fun hm => ho12_disj q
                (List.count_pos_iff.mp (by
                  have := (hcnt3 q).2; have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega)) hqo2
              exact ⟨hem1_q, hem2_q, hem3_q⟩
            | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
            | postWrapTrue _ | scopedPreWrap _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
              intro _ ht; cases ht
          exact fun q hq => by have := hgen hu hr_sub rfl rfl rfl rfl q hq; have := hem_le_sum q; omega
      imodintro
      iexists m₃
      isplitr [HΨ]
      · {
      iexists (.compose n₁'' n₂'), (.compose o₁'' o₂'), (d₁'' && d₂'), ext_tot,
        (em₁_rest ++ em₂_rest ++ em₃_rest), (c₁''' ++ c₂'''),
        (s₁''' ++ edge₁''' ++ s₂''' ++ edge₂'''), (ext₁''' ++ ext₂''')
      isplitr
      · ipureintro
        refine ⟨hext₁.trans (hext₂.trans hext₃), hF3_out.1, hw_tot, hc12'''_disj, hc12'''_ni, hc12'''_nd,
          (fun p hp => ?_), hms_tot, (fun hc => by cases hc), (fun q hq => ?_), hcnt_tot,
          hext_tot_rm, hplan_tot,
          (fun q => by
            have := hc1'''_cnt q; have := hc2'''_cnt q
            dsimp only [edge₁''', ext₁''', s₂''', edge_ext₂''', edge₂''', ext₂'''] at *
            simp only [List.count_append] at *; omega),
          (fun q => ⟨by have := (hc1'''_le q).1; have := hsp_c1''.2.1 q; have := (hc1'_le q).1
                        have := hsp_c2'''.2.1 q; have := (hc2''_le q).1; have := hsp_c2.2.1 q
                        have := hsp_e1'''.2.1 q; have := hsp_e1''.2.1 q; have := hsp_e1.2.1 q
                        have := hsp_e2'''.2.1 q; have := hsp_e2''.2.1 q; have := hsp_e2.2.1 q
                        have := hrem_eq q
                        dsimp only [edge₁''', ext₁''', s₂''', edge_ext₂''', edge₂''', ext₂''',
                          s₁'', edge_ext₁'', edge₁'', ext₁'', edge₂'', ext₂'', edge₁', ext₁', s₂', edge₂', ext₂'] at *
                        simp only [List.count_append] at *; omega,
                      by have := hsp_e1'''.2.2.1 q; have := hsp_e1''.2.2.1 q; have := hsp_e1.2.2.1 q
                         have := hsp_e2'''.2.2.1 q; have := hsp_e2''.2.2.1 q; have := hsp_e2.2.2.1 q
                         have := hext_cnt q
                         dsimp only [ext₁''', ext₂''', edge_ext₂''', ext₁'', edge_ext₁'',
                           ext₂'', ext₁', edge₁', ext₂', edge₂'] at *
                         simp only [List.count_append] at *; omega⟩),
          hfin_tot,
          (fun p hp => by
            simp only [BackKeyTree.flatten, List.mem_append, BackTree.internalKeys] at hp ⊢
            rcases hp with h1 | h2
            · rcases hn1''_sub p h1 with h1' | hi1
              · rcases hn1'_sub p h1' with hn1 | hi1'
                · exact Or.inl (Or.inl hn1)
                · exact Or.inr (Or.inl hi1')
              · exact Or.inr (Or.inl hi1)
            · rcases hn2'_sub p h2 with hn2 | hi2
              · exact Or.inl (Or.inr hn2)
              · exact Or.inr (Or.inr hi2)),
          (fun p hp => by
            simp only [BackKeyTree.flatten, BackTree.internalKeys, List.mem_append, List.count_append] at hp ⊢
            have h1 := hn1'_cnt p (fun h => hp (Or.inl h))
            have h3 := hn1''_cnt p (fun h => hp (Or.inl h))
            have h2 := hn2'_cnt p (fun h => hp (Or.inr h))
            omega),
          hunblock_tot_pred, hunblock_pres_pred, hbypass₂_m3, hbypass_raw_tot, ⟨hnoempty₁', hnoempty₂⟩,
          SlotMapAllFired.append_iff.mpr ⟨hzero₁', hext₃.allFired hzero₂⟩,
          Or.inr ⟨hunf₁'.mono (fun _ h => h) fun _ => List.mem_append_left _,
            hunf₂.mono (fun _ h => hext₃.isSome h) fun p hp =>
              List.mem_append_right _ (List.count_pos_iff.mp (by rw [hc2'''_eq_c2'' p]; exact List.count_pos_iff.mpr hp))⟩,
          hquiesc_comp⟩
        · rcases List.mem_append.mp hp with h1 | h2
          · exact (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p (hc1''_sub p (hc1'''_sub p h1)).1))
          · exact (hc_mem p).mp (List.mem_append_right _ (hc2'_sub p (hc2''_sub p (hc2'''_sub p h2).1)).1)
        · simp only [BackTree.allOutKeys, List.mem_append] at hq ⊢
          rcases hq with (h1 | h2) | h3
          · exact Or.inl (hem1_sub q (hem1r_sub q h1))
          · exact Or.inr (hem2_sub q (hem2r_sub q h2))
          · exact Or.inl (hem3_sub q (hem3r_sub q h3))
      isplitl [H1'' H2'_m3]
      · have hext_tot_13 : SlotMapExtends m_in m₃ := hext₁.trans (hext₂.trans hext₃)
        iapply (BackTreeRun_compose_mpr env ctx bridge L γt slotRes MSpecs m₃ t₁ t₂
            (.compose n₁'' n₂') (.compose o₁'' o₂') (d₁'' && d₂'))
        iexists n₁'', n₂', o₁'', o₂', d₁'', d₂'
        isplitr
        · ipureintro
          exact ⟨rfl, rfl, rfl,
            (fun k hk hm => h12_guard k hk (by
              cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_13 k v hm0] at hm; cases hm)),
            (fun k hk hm => h21_guard k hk (by
              cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_13 k v hm0] at hm; cases hm)),
            (fun b hb => (h12_bp b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext_tot_13.to_on hd)
              (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (by
                cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_13 k v hm0] at hm; cases hm))))),
            (fun b hb => (h21_bp b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext_tot_13.to_on hd)
              (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (by
                cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_13 k v hm0] at hm; cases hm)))))⟩
        iframe H1'' H2'_m3
      isplitl [Hpool₃]; · iexact Hpool₃
      isplitl [He1''' He2''']
      · iapply hext_tot_eq.mpr
        iapply (WireSlotBag_append env ctx bridge L γt slotRes e₁''' e₂''' m₃).mpr
        iframe He1''' He2'''
      · iapply (WireSlotBag_append env ctx bridge L γt slotRes (em₁_rest ++ em₂_rest) em₃_rest m₃).mpr
        isplitl [Hem1r_m3 Hem2r_m3]
        · iapply (WireSlotBag_append env ctx bridge L γt slotRes em₁_rest em₂_rest m₃).mpr
          iframe Hem1r_m3 Hem2r_m3
        · iexact Hem3_rest
      }
      · iexact HΨ
    · icases (BackTreeRun_done_noEmptyUnconvPre env ctx bridge L γt slotRes MSpecs
          (.compose t₁ t₂) m_in need unemOut) $$ Hrun with ⟨%hnoempty_done, Hrun⟩
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
          (.compose t₁ t₂) m_in need unemOut) $$ Hrun with ⟨%⟨hn_nil, ho_nil, hall, hov, hidem⟩, Hrun'⟩
      have ⟨hrem_nil, _⟩ := removeSlotKeys?_sub_of_all_disjoint remNeed need.flatten extNeed
        (fun p _ h => by rw [hn_nil] at h; cases h) hrem_n
      subst hrem_nil
      have hself_nil : remSelf = [] := hplan.remSelf_nil_of_out_nil ho_nil
      subst hself_nil
      have hex_nil : extEdge = [] := list_eq_nil_of_count_zero extEdge fun q => by
        have h := hcnt_re q; simp at h; exact h.symm
      subst hex_nil
      irevert Hwp
      rw [hidem m_in (SlotMapExtends.refl m_in).to_on hbypass, _root_.Aeneas.ITree.wpWith_pure]
      iintro Hwp
      imod Hwp with HΨ
      imodintro
      iexists m_in
      isplitr [HΨ]
      · iexists need, unemOut, true, extNeed, [], [], [], []
        isplitr
        · ipureintro; exact ⟨SlotMapExtends.refl m_in, hF_disj, (fun k hk => Or.inl (hw_disj k hk)),
            SlotMapDisjoint.nil m_in, (fun _ h => by cases h), .nil, (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h),
            (fun q => ⟨Nat.le_refl _, by simp⟩), hrem_n, hplan, (fun _ => by simp),
            (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩), (fun _ => ⟨rfl, rfl, ho_nil⟩),
            (fun _ h => Or.inl h), (fun _ _ => Nat.le_refl _),
            (fun _ _ _ _ q _ => by rw [ho_nil, List.count_nil]),
            (fun _ _ _ => by simp only [ho_nil, list_filter_contains_nil]; exact .nil),
            hbypass,
            (fun b hb => Or.inl (by
              have hsub := (BackTree.compose t₁ t₂).rawOwnedBypasses_done_sub (List.mem_append_left _ hb)
              exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩)),
            hnoempty_done, (fun _ hk => hall _ ((BackTree.compose t₁ t₂).zeroInFiredKeys_sub_doneFiredKeys hk)),
            BackTree.UnfiredHasRem.of_done ho_nil hall,
            (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
        isplitl [Hrun']; · iexact Hrun'
        isplitl [Hpool]; · iexact Hpool
        isplitl [Hext]; · iexact Hext
        simp [WireSlotBag_nil]; itrivial
      · iexact HΨ

theorem BackTree_exec_step_bypass
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (internalKeys : List BackSlotKey) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs
      (.bypass fn sig internalKeys) := by
    intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
    iintro %⟨_hF_disj, _hF_nw, hw_disj, _hw_ni, _hw_nr, _hrem_disj, _hrem_ni, _hrem_nd,
        _hrem_out, hrem_n, hplan, hcnt_re, _hext_nao, hbypass⟩
      Hrun Hpool Hext Hwp
    cases hplan
    icases (BackTreeRun_bypass env ctx bridge L γt slotRes MSpecs m_in
        fn sig internalKeys need unemOut done) $$ Hrun with
      %⟨hn_eq, ho_eq, hidle, hdone⟩
    subst hn_eq; subst ho_eq
    have ⟨hrem_nil, hext_eq⟩ := removeSlotKeys?_sub_of_all_disjoint remNeed [] extNeed
      (fun _ _ h => by cases h) hrem_n
    subst hrem_nil; subst hext_eq
    have hex_nil : extEdge = [] := list_eq_nil_of_count_zero extEdge fun q => by
      have h := hcnt_re q; simp at h; exact h.symm
    subst hex_nil
    have hp_eq : PureRelayEq (fn m_in) m_in := by
      rcases hbypass sig (.head _) with hd | hi
      · exact hdone m_in hd
      · exact hidle m_in hi
    irevert Hwp; dsimp only [BackTree.fn]; rw [hp_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
    imod Hwp with HΨ
    imodintro
    iexists m_in
    isplitr [HΨ]
    · iexists (.leaf []), (.leaf []), true, [], [], [], [], []
      isplitr
      · ipureintro; exact ⟨SlotMapExtends.refl m_in, _hF_disj, (fun k hk => Or.inl (hw_disj k hk)),
          SlotMapDisjoint.nil m_in, (fun _ h => by cases h), .nil, (fun _ h => by cases h),
          (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h),
          (fun q => ⟨Nat.le_refl _, by simp⟩), rfl, (.bypass fn sig internalKeys _ _),
          (fun _ => by simp), (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩),
          (fun _ => ⟨rfl, rfl, rfl⟩), (fun _ h => Or.inl h),
          (fun _ _ => by simp [BackKeyTree.flatten]),
          (fun _ _ _ _ q _ => by simp [BackKeyTree.flatten]),
          (fun _ _ _ => by simp only [BackKeyTree.flatten, list_filter_contains_nil]; exact .nil),
          hbypass, (fun _ h => by cases h), trivial, (fun _ h => by cases h),
          (by unfold BackTree.UnfiredHasRem; exact Or.inr trivial),
          (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
      isplitl []
      · iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m_in
            fn sig internalKeys (.leaf []) (.leaf []) true)
        ipureintro; exact ⟨rfl, rfl, hidle, hdone⟩
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hext]; · iexact Hext
      simp [WireSlotBag_nil]; itrivial
    · iexact HΨ

theorem BackTree_exec_step_preWrap
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy))
    (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF)
    (ih : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs
      (.preWrap pre preNewIn preOldIn preFired preInternal t) := by
    intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
    iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
        hrem_n, hplan, hcnt_re, hext_nao, hbypass⟩
      Hrun Hpool Hext Hwp
    cases done
    · icases (BackTreeRun_preWrap_false env ctx bridge L γt slotRes MSpecs m_in
          pre preNewIn preOldIn preFired preInternal t need unemOut) $$ Hrun with
        ⟨%preConv, %n_ext, %n_t, %o_t, %d_t,
          %⟨hn, ho, h_inF, hne_ne, hne_in, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf,
            hf, ht, hno_pre, hpre_ok⟩, Hconv, Ht⟩
      subst hn; subst ho
      have hF1_nw : ∀ k ∈ F, k ∉ t.writtenKeys := fun k hk hc =>
        hF_nw k hk (by simp [BackTree.writtenKeys, hc])
      have hni_t_of : ∀ {k}, (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).KeyNonInterf k →
          t.KeyNonInterf k := fun hni =>
        ⟨fun hc => hni.1 (by simp [BackTree.internalKeys, hc]),
         fun hf => hni.2 (by simp [BackTree.firedSet, hf])⟩
      have hw1_ni : ∀ k ∈ watch, t.KeyNonInterf k := fun k hk => hni_t_of (hw_ni k hk)
      have hrem1_ni : ∀ k ∈ remNeed.map Prod.fst, t.KeyNonInterf k := fun k hk => hni_t_of (hrem_ni k hk)
      have hrem1_out : ∀ p ∈ remNeed, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq =>
        hrem_out p hp q (by simp [BackTree.allOutKeys, hq]) heq
      cases preConv
      · cases hplan with
        | preWrapFalse _ _ _ _ _ hp_t hno_self hnn_self hle_old hcnt_ext =>
        obtain ⟨hfired_disj, h_new_cnt, h_old_le, h_ext_cnt, hbp_g⟩ := hf rfl
        irevert Hconv; simp only [Bool.false_eq_true, ↓reduceIte]; iintro #Hconv
        cases hrm_new : removeSlotKeys? preNewIn extNeed with
        | some extRest =>
          icases (WireSlotBag_removeSlotKeys?_iff env ctx bridge L γt slotRes m_in hrm_new).1 $$ Hext with
            ⟨Hnew, Hrest⟩
          ihave %hpre_ready := WireSlotBag_to_hasKeys $$ Hnew
          let F_pre := F ++ watch ++ remNeed.map Prod.fst ++
            ((t.bypassReqs.filter fun b => !bypassDoneBool m_in b).flatMap BypassSig.guardKeys).filter
              fun k => (m_in k).isNone
          have hFp_disj : SlotMapDisjoint m_in F_pre := SlotMapDisjoint.append_iff.mpr
            ⟨SlotMapDisjoint.append_iff.mpr ⟨SlotMapDisjoint.append_iff.mpr ⟨hF_disj, hw_disj⟩, hrem_disj⟩,
              fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
          have hFp_ni : ∀ k ∈ F_pre, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst := fun k hk hc => by
            simp only [F_pre, List.mem_append] at hk
            rcases hk with ((h1 | h2) | h3) | h4
            · exact hF_nw k h1 (by
                simp only [List.mem_append] at hc
                rcases hc with (ha | hb) | hc'
                · simp [BackTree.writtenKeys, ha]
                · simp [BackTree.writtenKeys, hb]
                · simp [BackTree.writtenKeys, hc'])
            · have hni := hw_ni k h2
              simp only [List.mem_append] at hc
              rcases hc with (ha | hb) | hc'
              · exact hni.1 (by simp [BackTree.internalKeys, ha])
              · have hao := hni.2 (by simp [BackTree.firedSet, hb])
                rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨q, hq, hqe⟩
                exact h_wf k hb (hqe ▸ allOutKeys_sub_writtenKeys_local t q hq)
              · exact hni.1 (by simp [BackTree.internalKeys, hc'])
            · have hni := hrem_ni k h3
              simp only [List.mem_append] at hc
              rcases hc with (ha | hb) | hc'
              · exact hni.1 (by simp [BackTree.internalKeys, ha])
              · have hao := hni.2 (by simp [BackTree.firedSet, hb])
                rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨q, hq, hqe⟩
                exact h_wf k hb (hqe ▸ allOutKeys_sub_writtenKeys_local t q hq)
              · exact hni.1 (by simp [BackTree.internalKeys, hc'])
            · rcases List.mem_flatMap.mp (List.mem_filter.mp h4).1 with ⟨b, hbf, hkb⟩
              have hbfm := List.mem_filter.mp hbf
              have hnot_done : ¬ b.DoneAt m_in := fun hd => by
                rw [(bypassDoneBool_eq_true_iff m_in b).mpr hd] at hbfm; simp at hbfm
              exact (hbp_g b hbfm.1).resolve_left hnot_done k hkb hc
          obtain ⟨m₁, hp1, hext1, hfired1, hFp_out, hsame_t, hpre_idem⟩ :=
            hpre_ok m_in F_pre hfired_disj hFp_disj hFp_ni hpre_ready
          rw [SlotMapDisjoint.append_iff, SlotMapDisjoint.append_iff, SlotMapDisjoint.append_iff] at hFp_out
          have hbypass_m1 : ∀ b ∈ t.bypassReqs, BypassReady m₁ b := fun b hb =>
            if hdone : bypassDoneBool m_in b = true then
              Or.inl (BypassSig.doneAt_of_extendsOn hext1.to_on ((bypassDoneBool_eq_true_iff m_in b).mp hdone))
            else BypassReady.of_extends_pair hext1
              (fun k hk => by
                cases hm : m_in k with
                | some v => simp [hext1 k v hm]
                | none =>
                  have hbf : b ∈ t.bypassReqs.filter (fun b => !bypassDoneBool m_in b) :=
                    List.mem_filter.mpr ⟨hb, by simp [hdone]⟩
                  simp [hFp_out.2 k (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b, hbf, hk⟩, by simp [hm]⟩)])
              (hbypass b hb)
          ihave Ht_m1 := BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t hext1 hsame_t n_t o_t d_t $$ Ht
          ihave Hold := Hconv $$ %m_in %m₁ [] Hnew
          · ipureintro; exact ⟨hp1, hext1, hfired_disj, hpre_ready⟩
          ihave Hrest_m1 := WireSlotBag_extends extRest hext1 $$ Hrest
          have hrem_le_nt : ∀ q, remNeed.count q ≤ n_t.flatten.count q := fun q => by
            have h1 := removeSlotKeys?_count hrm_new q
            have h2 := removeSlotKeys?_count hrem_n q
            have h3 := h_ext_cnt q
            simp only [BackKeyTree.flatten] at *; omega
          obtain ⟨ext_t, hext_t_rm⟩ := removeSlotKeys?_of_count_le remNeed n_t.flatten hrem_le_nt
          have hcnt_ext_t : ∀ q, (preOldIn ++ extRest).count q = ext_t.count q := fun q => by
            have h1 := removeSlotKeys?_count hrm_new q
            have h2 := removeSlotKeys?_count hrem_n q
            have h3 := removeSlotKeys?_count hext_t_rm q
            have h4 := h_ext_cnt q
            simp only [BackKeyTree.flatten, List.count_append] at *; omega
          ihave Hext_t0 := (WireSlotBag_append env ctx bridge L γt slotRes preOldIn extRest m₁).mpr $$ [Hold Hrest_m1]
          · iframe Hold Hrest_m1
          ihave Hext_t := (WireSlotBag_of_count_eq env ctx bridge L γt slotRes m₁ (preOldIn ++ extRest) ext_t hcnt_ext_t).1 $$ Hext_t0
          irevert Hwp
          dsimp only [BackTree.fn]
          rw [hp1, LawfulMonad.pure_bind]
          iintro Hwp
          icases (ih m₁ n_t o_t d_t ext_t remNeed remSelf extEdge F watch TermPost' Ψ) $$
              [] Ht_m1 Hpool Hext_t Hwp with Hres
          · ipureintro; exact ⟨hFp_out.1.1.1, hF1_nw, hFp_out.1.1.2, hw1_ni, hw_nr,
              hFp_out.1.2, hrem1_ni, hrem_nd, hrem1_out, hext_t_rm, hp_t, hcnt_re,
              (fun p hp ho => hext_nao p hp (by simp [BackKeyTree.flatten, ho])), hbypass_m1⟩
          imod Hres with ⟨%m_out, ⟨%need', %unemOut', %d_t', %extNeed', %em', %remNeed', %remSelf', %extEdge',
              %⟨hext2, hF_out, hw_out, hrem'_disj, hrem'_ni, hrem'_nd, hrem'_sub, hrem'_ms, _,
                hem'_sub, hcnt', hrm', hp_t', hcnt'_re, hle'_re, hfin_t', hn'_sub, hn'_cnt,
                hunblock_t, hunblock_t_pres, hbypass_out, ⟨hbypass_raw_out, hnoempty_t, hzero_t, hunf_t, _hq_t⟩⟩,
              Ht', Hpool', Hext', Hem'⟩, HΨ⟩
          have hpre_idem_out : ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext :=
            hpre_idem
          have hrem'_ni' : ∀ k ∈ remNeed'.map Prod.fst,
              (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).KeyNonInterf k :=
            fun k hk => hrem_ni k (by
              rw [List.mem_map] at hk ⊢; rcases hk with ⟨p, hp, rfl⟩
              exact ⟨p, hrem'_sub p hp, rfl⟩)
          have hn'_sub' : ∀ p, p ∈ (BackKeyTree.preWrap true need' need').flatten →
              p ∈ (BackKeyTree.preWrap false n_ext n_t).flatten ∨
                p.1 ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys := by
            intro p hp
            simp only [BackKeyTree.flatten] at hp ⊢
            rcases hn'_sub p hp with hnt | hi
            · by_cases hnew : p ∈ preNewIn
              · have hc0 : n_t.flatten.count p ≤ preOldIn.count p := h_new_cnt p hnew
                by_cases hold : p ∈ preOldIn
                · exact Or.inr (by simp [BackTree.internalKeys, List.mem_map.mpr ⟨p, hold, rfl⟩])
                · exact absurd hnt (List.count_eq_zero.mp (by rw [List.count_eq_zero.mpr hold] at hc0; omega))
              · have hc_ext : n_ext.flatten.count p + preOldIn.count p = n_t.flatten.count p := by
                  have := h_ext_cnt p; rw [List.count_eq_zero.mpr hnew] at this; exact this
                by_cases hold : p ∈ preOldIn
                · exact Or.inr (by simp [BackTree.internalKeys, List.mem_map.mpr ⟨p, hold, rfl⟩])
                · exact Or.inl (List.count_pos_iff.mp (by
                    have := List.count_pos_iff.mpr hnt; rw [List.count_eq_zero.mpr hold] at hc_ext; omega))
            · exact Or.inr (by simp [BackTree.internalKeys, hi])
          have hn'_cnt' : ∀ p, p.1 ∉ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys →
              (BackKeyTree.preWrap true need' need').flatten.count p ≤
                (BackKeyTree.preWrap false n_ext n_t).flatten.count p := by
            intro p hp
            simp only [BackTree.internalKeys, List.mem_append, List.mem_map] at hp
            have hni_t : p.1 ∉ t.internalKeys := fun h => hp (Or.inr h)
            have hno_old : p ∉ preOldIn := fun h => hp (Or.inl (Or.inr ⟨p, h, rfl⟩))
            have h1 := hn'_cnt p hni_t
            have h2 := h_ext_cnt p
            rw [List.count_eq_zero.mpr hno_old] at h2
            simp only [BackKeyTree.flatten] at *; omega
          have hunblock_tot : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked readyOut →
              ∀ q ∈ readyOut, (BackKeyTree.preWrap false unemOut' unemOut').flatten.count q = 0 := by
            intro blocked readyOut hblocked hu
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                (∀ p ∈ extEdge, p ∈ b) →
                t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                rs = remSelf → nt₀ = .preWrap false n_ext n_t → ot₀ = .preWrap false o_t o_t →
                ∀ q ∈ ro, unemOut'.flatten.count q = 0 := by
              intro t₀ rs nt₀ ot₀ b ro hu
              induction hu with
              | nil => intro _ _ _ _ _ _ hq; cases hq
              | empty_blocked =>
                intro hb _ _ _ _ _ _
                have hnil : extEdge = [] := by
                  cases extEdge with | nil => rfl | cons p _ => exact absurd (hb p (.head _)) (by simp)
                obtain ⟨_, _, ho⟩ := hfin_t' hnil; rw [ho, List.count_nil]
              | mono_ready hs _ ih_u => exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
              | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
                  (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
              | preWrapFalse _ h1 =>
                intro hb ht hrs hnt hot q hq
                cases ht; cases hrs; cases hnt; cases hot
                exact hunblock_t _ _ hb h1 q hq
              | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
              | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
              | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro _ ht _ hnt; try cases ht; try cases hnt
            exact hgen hu hblocked rfl rfl rfl rfl
          have hunblock_pres_tot : ∀ blocked₀ readyOut,
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked₀ readyOut →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf' (.preWrap true need' need') (.preWrap false unemOut' unemOut') blocked₀
                (readyOut.filter ((BackKeyTree.preWrap false unemOut' unemOut').flatten.contains ·)) := by
            intro blocked₀ readyOut hu
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                rs = remSelf → nt₀ = .preWrap false n_ext n_t → ot₀ = .preWrap false o_t o_t →
                BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                  remSelf' (.preWrap true need' need') (.preWrap false unemOut' unemOut') b
                  (ro.filter (unemOut'.flatten.contains ·)) := by
              intro t₀ rs nt₀ ot₀ b ro hu
              induction hu with
              | nil => exact fun _ _ _ _ => .nil
              | empty_blocked =>
                intro ht hrs hnt hot; cases ht; cases hrs; cases hnt; cases hot
                exact .mono_ready (fun _ hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) .empty_blocked
              | mono_ready hs _ ih_u =>
                exact fun ht hrs hnt hot => .mono_ready (fun q hq => by
                  rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩; exact List.mem_filter.mpr ⟨hs q hq1, hq2⟩)
                  (ih_u ht hrs hnt hot)
              | append _ _ ih1 ih2 =>
                exact fun ht hrs hnt hot => by
                  rw [List.filter_append]; exact .append (ih1 ht hrs hnt hot) (ih2 ht hrs hnt hot)
              | preWrapFalse _ h1 =>
                intro ht hrs hnt hot
                cases ht; cases hrs; cases hnt; cases hot
                exact .preWrapTrue (hunblock_t_pres _ _ h1)
              | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
              | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
              | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro ht _ hnt; try cases ht; try cases hnt
            exact hgen hu rfl rfl rfl rfl
          have hquiesc_some : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
              (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).UnfiredHasRem
                m_unf r_unf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) →
              (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
              (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked₀ readyOut →
              ∀ q ∈ readyOut, em'.count q = 0 := by
            intro m_unf r_unf blocked₀ readyOut hunf _ hr_sub hu q hq
            unfold BackTree.UnfiredHasRem at hunf
            rcases hunf with ⟨ho, _⟩ | ⟨hpre, _⟩
            · simp only [BackKeyTree.flatten] at ho; have := (hcnt' q).2; rw [ho, List.count_nil] at this; omega
            · obtain ⟨p, hp_new, hp_r⟩ := hpre rfl
              have hnp_rem : p ∉ remNeed := fun hm => by
                have hsome := (hpre_ready p hp_new).isSome
                rw [hrem_disj p.1 (List.mem_map.mpr ⟨p, hm, rfl⟩)] at hsome; cases hsome
              have hp_blk : p ∈ blocked₀ := (hr_sub p hp_r).resolve_left hnp_rem
              have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                  {b₀ ro : List (BackSlotKey × SymTy)},
                  BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                  t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                  nt₀ = .preWrap false n_ext n_t → p ∈ b₀ → q ∈ ro → False := by
                intro t₀ rs nt₀ ot₀ b₀ ro hu; induction hu with
                | nil => intro _ _ _ hq'; cases hq'
                | empty_blocked => intro _ _ hp _; cases hp
                | mono_ready hs _ ih_u => exact fun ht hnt hp hq' => ih_u ht hnt hp (hs q hq')
                | append _ _ il ir =>
                  exact fun ht hnt hp hq' => (List.mem_append.mp hq').elim (il ht hnt hp) (ir ht hnt hp)
                | preWrapFalse hdisjN _ => intro ht hnt hp _; cases ht; exact hdisjN p hp hp_new
                | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
                | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
                | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                  intro ht hnt; try cases ht; try cases hnt
              exact False.elim (hgen hu rfl rfl hp_blk hq)
          imodintro
          iexists m_out
          isplitr [HΨ]
          · cases d_t'
            · iexists (.preWrap true need' need'), (.preWrap false unemOut' unemOut'), false, extNeed', em',
                remNeed', remSelf', extEdge'
              isplitr
              · ipureintro; exact ⟨hext1.trans hext2, hF_out, hw_out, hrem'_disj, hrem'_ni', hrem'_nd,
                  hrem'_sub, hrem'_ms, (fun hc => by cases hc),
                  (fun q hq => by simp [BackTree.allOutKeys, hem'_sub q hq]),
                  hcnt', hrm', (.preWrapTrue pre preNewIn preOldIn preFired preInternal hp_t'),
                  hcnt'_re, hle'_re,
                  (fun hnil => by obtain ⟨hc, _⟩ := hfin_t' hnil; cases hc), hn'_sub', hn'_cnt',
                  hunblock_tot, hunblock_pres_tot, hbypass_out,
                  (fun b hb => by
                    simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
                    rcases hb with rfl | ⟨hb_t, _⟩
                    · exact Or.inl ⟨hext2.allFired hfired1, fun _ hp => by cases hp⟩
                    · exact hbypass_raw_out b hb_t),
                  ⟨(fun hc => by cases hc), hnoempty_t⟩, hzero_t,
                  (by unfold BackTree.UnfiredHasRem; exact Or.inr ⟨(fun hc => by cases hc), hunf_t⟩),
                  hquiesc_some⟩
              icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t m_out need' unemOut' false) $$ Ht' with
                ⟨%howned_t_out, Ht'⟩
              isplitl [Ht']
              · iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m_out
                    pre preNewIn preOldIn preFired preInternal t
                    (.preWrap true need' need') (.preWrap false unemOut' unemOut'))
                iexists true, need', need', unemOut', false
                isplitr
                · ipureintro; exact ⟨rfl, rfl, h_inF, hne_ne, hne_in, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf,
                    (fun hc => by cases hc),
                    (fun _ => ⟨rfl, hext2.allFired hfired1, (fun m_ext hx => hpre_idem_out m_ext hx),
                      fun b hb => by
                        simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
                        exact hb.elim (fun h => howned_t_out b h.1) (fun h => hbypass_raw_out b h.1)⟩),
                    hno_pre, hpre_ok⟩
                isplitl []; · simp only [↓reduceIte]; itrivial
                iexact Ht'
              iframe Hpool' Hext' Hem'
            · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
                  t m_out need' unemOut') $$ Ht' with ⟨%⟨hn_t_nil, ho_t_nil, hall_t, hov_t, _⟩, Ht'⟩
              iexists (.preWrap true need' need'), (.preWrap false unemOut' unemOut'), true, extNeed', em',
                remNeed', remSelf', extEdge'
              isplitr
              · ipureintro; exact ⟨hext1.trans hext2, hF_out, hw_out, hrem'_disj, hrem'_ni', hrem'_nd,
                  hrem'_sub, hrem'_ms, (fun _ => rfl),
                  (fun q hq => by simp [BackTree.allOutKeys, hem'_sub q hq]),
                  hcnt', hrm', (.preWrapTrue pre preNewIn preOldIn preFired preInternal hp_t'),
                  hcnt'_re, hle'_re,
                  (fun hnil => by obtain ⟨_, hr, ho⟩ := hfin_t' hnil; exact ⟨rfl, hr, ho⟩), hn'_sub', hn'_cnt',
                  hunblock_tot, (fun _ _ _ => by simp only [BackKeyTree.flatten, ho_t_nil, list_filter_contains_nil]; exact .nil),
                  hbypass_out,
                  fun b hb => Or.inl (by
                    have hall_wrap : SlotMapAllFired m_out
                        (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).doneFiredKeys :=
                      SlotMapAllFired.append_iff.mpr ⟨hext2.allFired hfired1, hall_t⟩
                    have hsub := (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses_done_sub
                      (List.mem_append_left _ hb)
                    exact ⟨fun k hk => hall_wrap k (hsub.1 k hk), fun p hp => hov_t p (hsub.2 p hp)⟩),
                  ⟨(fun hc => by cases hc), hnoempty_t⟩, hzero_t,
                  BackTree.UnfiredHasRem.of_done (by simp [BackKeyTree.flatten, ho_t_nil])
                    (SlotMapAllFired.append_iff.mpr ⟨hext2.allFired hfired1, hall_t⟩),
                  hquiesc_some⟩
              isplitl [Ht']
              · iapply (BackTreeRun_preWrap_true_mpr env ctx bridge L γt slotRes MSpecs m_out
                    pre preNewIn preOldIn preFired preInternal t
                    (.preWrap true need' need') (.preWrap false unemOut' unemOut'))
                iexists need', unemOut'
                isplitr; · ipureintro; exact ⟨hn_t_nil, (fun _ _ h => by cases h),
                  (fun _ _ h => by cases h; rfl), ho_t_nil, hext2.allFired hfired1, hpre_idem_out⟩
                iexact Ht'
              iframe Hpool' Hext' Hem'
          · iexact HΨ
        | none =>
          have hrem_new_ne : remNeed.filter (preNewIn.contains ·) ≠ [] := by
            intro hnil
            have hle_ext : ∀ p, preNewIn.count p ≤ extNeed.count p := fun p => by
              by_cases hp : p ∈ preNewIn
              · have h_r0 : remNeed.count p = 0 := by
                  have := List.filter_eq_nil_iff.mp hnil
                  exact List.count_eq_zero.mpr fun hm => by
                    have hc := this p hm; simp only [List.contains_iff_mem] at hc; exact absurd hp hc
                have h0 := h_old_le p
                have h1 := h_new_cnt p hp; have h2 := h_ext_cnt p
                have h3 := removeSlotKeys?_count hrem_n p; simp only [BackKeyTree.flatten] at h3; omega
              · rw [List.count_eq_zero.mpr hp]; exact Nat.zero_le _
            obtain ⟨_, hsome⟩ := removeSlotKeys?_of_count_le preNewIn extNeed hle_ext
            rw [hsome] at hrm_new; cases hrm_new
          have hnot_new : ¬ SlotMapHasKeys m_in preNewIn := by
            intro hhas
            obtain ⟨p, _l', hrest⟩ := List.exists_cons_of_ne_nil hrem_new_ne
            have hp_mem : p ∈ remNeed.filter (preNewIn.contains ·) := by rw [hrest]; exact .head _
            have hp_f := List.mem_filter.mp hp_mem
            have hp_in : p ∈ preNewIn := List.contains_iff_mem.mp hp_f.2
            have hnone := hrem_disj p.1 (List.mem_map.mpr ⟨p, hp_f.1, rfl⟩)
            have hsome := (hhas p hp_in).isSome
            rw [hnone] at hsome; cases hsome
          have hp0 := hno_pre m_in hnot_new
          let rem_new := remNeed.filter (preNewIn.contains ·)
          let rem_rest := remNeed.filter (!preNewIn.contains ·)
          let ext_new := extNeed.filter (preNewIn.contains ·)
          let ext_rest := extNeed.filter (!preNewIn.contains ·)
          let ed_new := extEdge.filter (preNewIn.contains ·)
          let ed_rest := extEdge.filter (!preNewIn.contains ·)
          have hrem_cnt_part : ∀ q, remNeed.count q = rem_new.count q + rem_rest.count q := fun q => by
            simp only [rem_new, rem_rest, count_filter_eq]; cases (preNewIn.contains q) <;> simp
          have hext_cnt_part : ∀ q, extNeed.count q = ext_new.count q + ext_rest.count q := fun q => by
            simp only [ext_new, ext_rest, count_filter_eq]; cases (preNewIn.contains q) <;> simp
          have hed_cnt_part : ∀ q, extEdge.count q = ed_new.count q + ed_rest.count q := fun q => by
            simp only [ed_new, ed_rest, count_filter_eq]; cases (preNewIn.contains q) <;> simp
          have hed_new_ne : ed_new ≠ [] := by
            intro hnil
            obtain ⟨p, _l', hp_mem⟩ := List.exists_cons_of_ne_nil hrem_new_ne
            have hp_rn : p ∈ rem_new := by change p ∈ remNeed.filter (preNewIn.contains ·); rw [hp_mem]; exact .head _
            have hp_f := List.mem_filter.mp hp_rn
            have hp_in : p ∈ preNewIn := List.contains_iff_mem.mp hp_f.2
            have h_no : remSelf.count p = 0 := List.count_eq_zero.mpr (hnn_self p hp_in)
            have h_re := hcnt_re p
            have h_rn : rem_new.count p = remNeed.count p := by
              dsimp only [rem_new]; rw [count_filter_eq, hp_f.2]; simp
            have h_en : ed_new.count p = extEdge.count p := by
              dsimp only [ed_new]; rw [count_filter_eq, hp_f.2]; simp
            have hpos := List.count_pos_iff.mpr hp_rn
            rw [hnil, List.count_nil] at h_en
            omega
          have hex_ne : extEdge ≠ [] := fun hnil => hed_new_ne (by simp [ed_new, hnil])
          have hrem_t_cnt : ∀ q, ext_rest.count q + (preOldIn ++ rem_rest).count q = n_t.flatten.count q := fun q => by
            have h1 := removeSlotKeys?_count hrem_n q
            have h2 := h_ext_cnt q
            have h3 := hrem_cnt_part q; have h4 := hext_cnt_part q
            cases hq : preNewIn.contains q
            · have hq_not : q ∉ preNewIn := fun hm => by rw [List.contains_iff_mem.mpr hm] at hq; cases hq
              have hrn0 : rem_new.count q = 0 := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen0 : ext_new.count q = 0 := by dsimp only [ext_new]; rw [count_filter_eq, hq]; simp
              have hp0' : preNewIn.count q = 0 := List.count_eq_zero.mpr hq_not
              simp only [BackKeyTree.flatten, List.count_append] at h1 ⊢; omega
            · have hq_in : q ∈ preNewIn := List.contains_iff_mem.mp hq
              have h_nt_le := h_new_cnt q hq_in
              have h_old_le := h_old_le q
              have hr0 : rem_rest.count q = 0 := by dsimp only [rem_rest]; rw [count_filter_eq, hq]; simp
              have he0 : ext_rest.count q = 0 := by dsimp only [ext_rest]; rw [count_filter_eq, hq]; simp
              simp only [List.count_append, hr0, he0]; omega
          obtain ⟨ext_t, hext_t_rm⟩ := removeSlotKeys?_of_count_le (preOldIn ++ rem_rest) n_t.flatten
            (fun q => by have := hrem_t_cnt q; omega)
          have hext_t_cnt : ∀ q, ext_rest.count q = ext_t.count q := fun q => by
            have := removeSlotKeys?_count hext_t_rm q; have := hrem_t_cnt q; omega
          have hext_split_cnt : ∀ q, extNeed.count q = (ext_new ++ ext_t).count q := fun q => by
            have := hext_cnt_part q; have := hext_t_cnt q; simp only [List.count_append]; omega
          ihave %h_ext_has := WireSlotBag_to_hasKeys $$ Hext
          have hnew_not_old : ∀ q ∈ preNewIn, q ∉ preOldIn := fun q hq_new hq_old => by
            have hq_ext0 : extNeed.count q = 0 := List.count_eq_zero.mpr fun hqm => by
              have hsome := h_ext_has q hqm
              unfold SlotMapHasKey SlotValMap.getTyped? at hsome
              rw [hfired_disj q.1 (h_inF q hq_old)] at hsome; cases hsome
            have h1 := h_old_le q
            have h2 := h_ext_cnt q
            have h3 := removeSlotKeys?_count hrem_n q
            have h_pnew := List.count_pos_iff.mpr hq_new
            have h_pold := List.count_pos_iff.mpr hq_old
            simp only [BackKeyTree.flatten] at h3
            have h_rem_pos : 0 < remNeed.count q := by omega
            have hao := (hrem_ni q.1 (List.mem_map.mpr ⟨q, List.count_pos_iff.mp h_rem_pos, rfl⟩)).2
              (by simp [BackTree.firedSet, h_inF q hq_old])
            rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
            exact h_wf q.1 (h_inF q hq_old) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
          icases (WireSlotBag_of_count_eq env ctx bridge L γt slotRes m_in extNeed (ext_new ++ ext_t) hext_split_cnt).1 $$ Hext with Hext_sp
          icases (WireSlotBag_append env ctx bridge L γt slotRes ext_new ext_t m_in).1 $$ Hext_sp with ⟨Hext_new, Hext_t⟩
          let F_t := F ++ preFired ++ rem_new.map Prod.fst
          have hFt_disj : SlotMapDisjoint m_in F_t := SlotMapDisjoint.append_iff.mpr
            ⟨SlotMapDisjoint.append_iff.mpr ⟨hF_disj, hfired_disj⟩,
              fun k hk => by
              rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
              exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)⟩
          have hFt_nw : ∀ k ∈ F_t, k ∉ t.writtenKeys := fun k hk hc => by
            simp only [F_t, List.mem_append] at hk
            rcases hk with (h1 | h2) | h3
            · exact hF1_nw k h1 hc
            · exact h_wf k h2 hc
            · rw [List.mem_map] at h3; rcases h3 with ⟨p, hp, rfl⟩
              exact h_w2 p (List.contains_iff_mem.mp (List.mem_filter.mp hp).2) hc
          have hw_nr_t : ∀ k ∈ watch, k ∉ (preOldIn ++ rem_rest).map Prod.fst := fun k hk hkc => by
            rw [List.map_append, List.mem_append] at hkc
            rcases hkc with ha | hb
            · rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩
              have hao := (hw_ni p.1 hk).2 (by simp [BackTree.firedSet, h_inF p hp])
              rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
              exact h_wf p.1 (h_inF p hp) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
            · rw [List.mem_map] at hb; rcases hb with ⟨p, hp, rfl⟩
              exact hw_nr p.1 hk (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
          have hrem_t_disj : SlotMapDisjoint m_in ((preOldIn ++ rem_rest).map Prod.fst) := fun k hk => by
            rw [List.map_append, List.mem_append] at hk
            rcases hk with ha | hb
            · rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩; exact hfired_disj p.1 (h_inF p hp)
            · rw [List.mem_map] at hb; rcases hb with ⟨p, hp, rfl⟩
              exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
          have hrem_t_ni : ∀ k ∈ (preOldIn ++ rem_rest).map Prod.fst, t.KeyNonInterf k := fun k hk => by
            rw [List.map_append, List.mem_append] at hk
            rcases hk with ha | hb
            · rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩
              refine ⟨fun h1 => h_o_ni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) (List.mem_append_left _ h1),
                fun h2 => absurd (BackTree.firedSet_sub_guardKeys t h2)
                  (fun hc => h_o_ni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) (List.mem_append_right _ hc))⟩
            · rw [List.mem_map] at hb; rcases hb with ⟨p, hp, rfl⟩
              exact hrem1_ni p.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩)
          have hrem_t_nd : ((preOldIn ++ rem_rest).map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append]
            refine ⟨h_o_nd, hrem_nd.sublist (List.Sublist.map _ List.filter_sublist), fun k hk1 k2 hk2 hke => ?_⟩
            rw [List.mem_map] at hk1 hk2
            rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
            have hao := (hrem_ni p2.1 (List.mem_map.mpr ⟨p2, (List.mem_filter.mp hp2).1, rfl⟩)).2
              (by simp [BackTree.firedSet, hke ▸ h_inF p1 hp1])
            rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
            exact h_wf p2.1 (hke ▸ h_inF p1 hp1) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
          have hrem_t_out : ∀ p ∈ preOldIn ++ rem_rest, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq => by
            rcases List.mem_append.mp hp with ha | hb
            · exact absurd heq (h_o_no p ha q hq)
            · exact hrem1_out p (List.mem_filter.mp hb).1 q hq heq
          have hcnt_t_re : ∀ q, (preOldIn ++ rem_rest).count q = remSelf.count q + (preOldIn ++ ed_rest).count q := fun q => by
            have h1 := hcnt_re q; have h2 := hrem_cnt_part q; have h3 := hed_cnt_part q
            cases hq : preNewIn.contains q
            · have hrn0 : rem_new.count q = 0 := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen0 : ed_new.count q = 0 := by dsimp only [ed_new]; rw [count_filter_eq, hq]; simp
              simp only [List.count_append] at *; omega
            · have hq_in : q ∈ preNewIn := List.contains_iff_mem.mp hq
              have h_no : remSelf.count q = 0 := List.count_eq_zero.mpr (hnn_self q hq_in)
              have hr0 : rem_rest.count q = 0 := by dsimp only [rem_rest]; rw [count_filter_eq, hq]; simp
              have he0 : ed_rest.count q = 0 := by dsimp only [ed_rest]; rw [count_filter_eq, hq]; simp
              simp only [List.count_append, hr0, he0, h_no]; omega
          icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t m_in n_t o_t d_t) $$ Ht with
            ⟨%⟨ho_t_nil_of_dt, hres_t_unf⟩, Ht⟩
          icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t m_in n_t o_t d_t) $$ Ht with ⟨%ho_t_ao, Ht⟩
          have hext_t_nao : ∀ p ∈ preOldIn ++ ed_rest, p ∉ o_t.flatten := fun p hp ho => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact h_o_no p h1 p (List.count_pos_iff.mp (by
                have := ho_t_ao p; have := List.count_pos_iff.mpr ho; omega)) rfl
            · exact hext_nao p (List.mem_filter.mp h2).1 (by simp [BackKeyTree.flatten, ho])
          irevert Hwp
          dsimp only [BackTree.fn]
          rw [hp0, LawfulMonad.pure_bind]
          iintro Hwp
          icases (ih m_in n_t o_t d_t ext_t (preOldIn ++ rem_rest) remSelf (preOldIn ++ ed_rest)
              F_t watch TermPost' Ψ) $$ [] Ht Hpool Hext_t Hwp with Hres
          · ipureintro; exact ⟨hFt_disj, hFt_nw, hw_disj, hw1_ni, hw_nr_t,
              hrem_t_disj, hrem_t_ni, hrem_t_nd, hrem_t_out, hext_t_rm, hp_t, hcnt_t_re, hext_t_nao, hbypass⟩
          imod Hres with ⟨%m_out, ⟨%need', %unemOut', %d_t', %extNeed_t', %em', %rem_t', %remSelf', %extEdge_t',
              %⟨hext, hFt_out, hw_out, hrem_t'_disj, hrem_t'_ni, hrem_t'_nd, hrem_t'_sub, hrem_t'_ms, _,
                hem'_sub, hcnt', hrm', hp_t', hcnt'_re, hle'_re, _hfin_t', hn'_sub, hn'_cnt,
                hunblock_t, hunblock_t_pres, hbypass_out, ⟨hbypass_raw_out, hnoempty_t, hzero_t, hunf_t, hq_t⟩⟩,
              Ht', Hpool', Hext_t', Hem'⟩, HΨ⟩
          rw [SlotMapDisjoint.append_iff, SlotMapDisjoint.append_iff] at hFt_out
          have h_old_in_rem' : ∀ p ∈ preOldIn, p ∈ rem_t' := fun p hp =>
            if hnin : p ∈ rem_t' then hnin else by
              have his := hrem_t'_ms p (List.mem_append_left _ hp) hnin
              rw [hFt_out.1.2 p.1 (h_inF p hp)] at his; cases his
          have h_old_cnt_le' : ∀ q, preOldIn.count q ≤ rem_t'.count q := fun q => by
            by_cases hq : q ∈ preOldIn
            · have hnd_o : preOldIn.Nodup := nodup_of_nodup_map Prod.fst h_o_nd
              have h1 : preOldIn.count q = 1 :=
                Nat.le_antisymm (nodup_count_le_one hnd_o q) (List.count_pos_iff.mpr hq)
              have h2 := List.count_pos_iff.mpr (h_old_in_rem' q hq)
              omega
            · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
          let rem_rest' := rem_t'.filter (!preOldIn.contains ·)
          let ed_rest' := extEdge_t'.filter (!preOldIn.contains ·)
          let remNeed' := rem_new ++ rem_rest'
          let extEdge' := ed_new ++ ed_rest'
          have hrem_t'_part : ∀ q, rem_t'.count q = preOldIn.count q + rem_rest'.count q := fun q => by
            simp only [rem_rest', count_filter_eq]
            cases hq : preOldIn.contains q
            · have hq_not : q ∉ preOldIn := fun hm => by rw [List.contains_iff_mem.mpr hm] at hq; cases hq
              simp [List.count_eq_zero.mpr hq_not]
            · have hq_in : q ∈ preOldIn := List.contains_iff_mem.mp hq
              have hr_rest0 : rem_rest.count q = 0 := List.count_eq_zero.mpr fun hm => by
                have hao := (hrem_ni q.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hm).1, rfl⟩)).2
                  (by simp [BackTree.firedSet, h_inF q hq_in])
                rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
                exact h_wf q.1 (h_inF q hq_in) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
              have hle1 : rem_t'.count q ≤ (preOldIn ++ rem_rest).count q := (hcnt' q).1
              have hle2 := h_old_cnt_le' q
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.count_append, hr_rest0] at hle1 ⊢
              omega
          have hed_t'_part : ∀ q, extEdge_t'.count q = preOldIn.count q + ed_rest'.count q := fun q => by
            simp only [ed_rest', count_filter_eq]
            cases hq : preOldIn.contains q
            · have hq_not : q ∉ preOldIn := fun hm => by rw [List.contains_iff_mem.mpr hm] at hq; cases hq
              simp [List.count_eq_zero.mpr hq_not]
            · have hq_in : q ∈ preOldIn := List.contains_iff_mem.mp hq
              have hno_rs : remSelf'.count q = 0 := List.count_eq_zero.mpr fun hm =>
                hno_self q hq_in (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle'_re q).1))
              have hre := hcnt'_re q; have ho := h_old_cnt_le' q
              have hed0 : ed_rest.count q = 0 := List.count_eq_zero.mpr fun hm => by
                have h1 := hcnt_t_re q
                have hno0 : remSelf.count q = 0 := List.count_eq_zero.mpr (hno_self q hq_in)
                have hrr0 : rem_rest.count q = 0 := List.count_eq_zero.mpr fun hm2 => by
                  have hao := (hrem_ni q.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hm2).1, rfl⟩)).2
                    (by simp [BackTree.firedSet, h_inF q hq_in])
                  rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
                  exact h_wf q.1 (h_inF q hq_in) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
                have hpos := List.count_pos_iff.mpr hm
                simp only [List.count_append, hno0, hrr0] at h1
                omega
              have hle2 : extEdge_t'.count q ≤ (preOldIn ++ ed_rest).count q := (hle'_re q).2
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.count_append, hed0] at hle2 ⊢
              omega
          have hrem'_sub_tot : ∀ p ∈ remNeed', p ∈ remNeed := fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · exact (List.mem_filter.mp h1).1
            · have h2f := List.mem_filter.mp h2
              rcases List.mem_append.mp (hrem_t'_sub p h2f.1) with ha | hb
              · exact absurd (List.contains_iff_mem.mpr ha) (by simpa using h2f.2)
              · exact (List.mem_filter.mp hb).1
          have hrem'_disj_tot : SlotMapDisjoint m_out (remNeed'.map Prod.fst) := fun k hk => by
            rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
            rcases List.mem_append.mp hp with h1 | h2
            · exact hFt_out.2 p.1 (List.mem_map.mpr ⟨p, h1, rfl⟩)
            · exact hrem_t'_disj p.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp h2).1, rfl⟩)
          have hrem'_ni_tot : ∀ k ∈ remNeed'.map Prod.fst,
              (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).KeyNonInterf k := fun k hk => by
            rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
            exact hrem_ni p.1 (List.mem_map.mpr ⟨p, hrem'_sub_tot p hp, rfl⟩)
          have hrem'_nd_tot : (remNeed'.map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append]
            refine ⟨hrem_nd.sublist (List.Sublist.map _ List.filter_sublist),
              hrem_t'_nd.sublist (List.Sublist.map _ List.filter_sublist), fun k hk1 k2 hk2 hke => ?_⟩
            rw [List.mem_map] at hk1 hk2
            rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
            have hp1_f := List.mem_filter.mp hp1
            have hp2_f := List.mem_filter.mp hp2
            have hp2_r : p2 ∈ rem_rest := by
              rcases List.mem_append.mp (hrem_t'_sub p2 hp2_f.1) with ha | hb
              · exact absurd (List.contains_iff_mem.mpr ha) (by simpa using hp2_f.2)
              · exact hb
            have hp2_f2 := List.mem_filter.mp hp2_r
            have heq_p := nodup_map_fst_eq hrem_nd hp1_f.1 hp2_f2.1 hke
            subst heq_p; have h2c := hp2_f2.2; rw [hp1_f.2] at h2c; cases h2c
          have hex_split_out : ∀ q, (ext_new ++ extNeed_t').count q + remNeed'.count q =
              (ext_new ++ extNeed_t' ++ remNeed').count q := fun q => by
            simp only [List.count_append]
          let n_ext' := BackKeyTree.leaf (ext_new ++ extNeed_t' ++ remNeed')
          obtain ⟨extNeed_wrap', hext_wrap_rm⟩ := removeSlotKeys?_of_count_le remNeed' n_ext'.flatten
            (fun q => by simp only [n_ext', BackKeyTree.flatten, List.count_append]; omega)
          have hext_wrap_cnt : ∀ q, (ext_new ++ extNeed_t').count q = extNeed_wrap'.count q := fun q => by
            have := removeSlotKeys?_count hext_wrap_rm q
            simp only [n_ext', BackKeyTree.flatten, List.count_append] at *; omega
          ihave Hext_new_out := WireSlotBag_extends ext_new hext $$ Hext_new
          ihave Hext_wrap0 := (WireSlotBag_append env ctx bridge L γt slotRes ext_new extNeed_t' m_out).mpr $$ [Hext_new_out Hext_t']
          · iframe Hext_new_out Hext_t'
          ihave Hext_wrap := (WireSlotBag_of_count_eq env ctx bridge L γt slotRes m_out
            (ext_new ++ extNeed_t') extNeed_wrap' hext_wrap_cnt).1 $$ Hext_wrap0
          have hn_ext'_sub : ∀ p, p ∈ (BackKeyTree.preWrap false n_ext' need').flatten →
              p ∈ (BackKeyTree.preWrap false n_ext n_t).flatten ∨
                p.1 ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys := by
            intro p hp
            simp only [BackKeyTree.flatten, n_ext', List.mem_append] at hp ⊢
            rcases hp with (h1 | h2) | h3
            · exact Or.inl (List.count_pos_iff.mp (by
                have h1p := removeSlotKeys?_count hrem_n p
                have := hext_cnt_part p; have := List.count_pos_iff.mpr (List.mem_filter.mp h1).1
                simp only [BackKeyTree.flatten] at h1p; omega))
            · have hp_nt : p ∈ need'.flatten := List.count_pos_iff.mp (by
                have := removeSlotKeys?_count hrm' p; have := List.count_pos_iff.mpr h2; omega)
              rcases hn'_sub p hp_nt with hnt | hi
              · by_cases hnew : p ∈ preNewIn
                · have hc0 := h_new_cnt p hnew
                  by_cases hold : p ∈ preOldIn
                  · exact Or.inr (by simp [BackTree.internalKeys, List.mem_map.mpr ⟨p, hold, rfl⟩])
                  · exact absurd hnt (List.count_eq_zero.mp (by rw [List.count_eq_zero.mpr hold] at hc0; omega))
                · have hce := h_ext_cnt p; rw [List.count_eq_zero.mpr hnew] at hce
                  by_cases hold : p ∈ preOldIn
                  · exact Or.inr (by simp [BackTree.internalKeys, List.mem_map.mpr ⟨p, hold, rfl⟩])
                  · exact Or.inl (List.count_pos_iff.mp (by
                      have := List.count_pos_iff.mpr hnt; rw [List.count_eq_zero.mpr hold] at hce; omega))
              · exact Or.inr (by simp [BackTree.internalKeys, hi])
            · exact Or.inl (List.count_pos_iff.mp (by
                have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr (hrem'_sub_tot p h3)
                simp only [BackKeyTree.flatten] at *; omega))
          have hn_ext'_cnt : ∀ p, p.1 ∉ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys →
              (BackKeyTree.preWrap false n_ext' need').flatten.count p ≤
                (BackKeyTree.preWrap false n_ext n_t).flatten.count p := by
            intro p hp
            simp only [BackTree.internalKeys, List.mem_append, List.mem_map] at hp
            have hni_t : p.1 ∉ t.internalKeys := fun h => hp (Or.inr h)
            have hno_old : p ∉ preOldIn := fun h => hp (Or.inl (Or.inr ⟨p, h, rfl⟩))
            have h1 := hn'_cnt p hni_t; have h2 := h_ext_cnt p
            have hr1 := removeSlotKeys?_count hrm' p; have hr0 := removeSlotKeys?_count hrem_n p
            have hrp := hrem_cnt_part p; have hep := hext_cnt_part p; have hrp' := hrem_t'_part p
            rw [List.count_eq_zero.mpr hno_old] at h2 hrp'
            simp only [BackKeyTree.flatten, n_ext', remNeed', List.count_append] at hr1 hr0 ⊢
            cases hq : preNewIn.contains p
            · have hrn0 : rem_new.count p = 0 := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen0 : ext_new.count p = 0 := by dsimp only [ext_new]; rw [count_filter_eq, hq]; simp
              omega
            · have hp_in : p ∈ preNewIn := List.contains_iff_mem.mp hq
              have hc0 : extNeed_t'.count p = 0 := by
                have hc_nt := h_new_cnt p hp_in
                rw [List.count_eq_zero.mpr hno_old] at hc_nt; omega
              have hr_r0 : rem_rest.count p = 0 := by dsimp only [rem_rest]; rw [count_filter_eq, hq]; simp
              have he_r0 : ext_rest.count p = 0 := by dsimp only [ext_rest]; rw [count_filter_eq, hq]; simp
              have hr_r'0 : rem_rest'.count p = 0 := by
                have h := (hcnt' p).1
                simp only [List.count_append, List.count_eq_zero.mpr hno_old, hr_r0] at h
                omega
              omega
          have hcnt_tot : ∀ q, remNeed'.count q ≤ remNeed.count q ∧
              (remNeed.count q - remNeed'.count q) + (BackKeyTree.preWrap false unemOut' unemOut').flatten.count q +
                em'.count q = (BackKeyTree.preWrap false o_t o_t).flatten.count q := fun q => by
            have := hcnt' q; have := hrem_cnt_part q; have := hrem_t'_part q
            dsimp only [remNeed'] at *
            simp only [BackKeyTree.flatten, List.count_append] at *; omega
          have hms_tot : ∀ p ∈ remNeed, p ∉ remNeed' → (m_out p.1).isSome = true := fun p hp hnot => by
            by_cases hq : preNewIn.contains p = true
            · exact absurd (List.mem_append_left _ (List.mem_filter.mpr ⟨hp, hq⟩)) hnot
            · have hno : p ∉ preOldIn := fun hm => by
                have hao := (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)).2
                  (by simp [BackTree.firedSet, h_inF p hm])
                rw [BackTree.allOutKeys, List.mem_map] at hao; rcases hao with ⟨r, hr, hre⟩
                exact h_wf p.1 (h_inF p hm) (hre ▸ allOutKeys_sub_writtenKeys_local t r hr)
              have hnin_t : p ∉ rem_t' := fun hm => hnot (List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simpa using hno⟩))
              exact hrem_t'_ms p (List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using hq⟩)) hnin_t
          have hle_re_tot : ∀ q, remSelf'.count q ≤ remSelf.count q ∧ extEdge'.count q ≤ extEdge.count q := fun q => by
            have := hle'_re q; have := hed_cnt_part q; have := hed_t'_part q
            dsimp only [extEdge'] at *; simp only [List.count_append] at *; omega
          have hcnt_re_tot : ∀ q, remNeed'.count q = remSelf'.count q + extEdge'.count q := fun q => by
            have := hcnt'_re q; have := hrem_t'_part q; have := hed_t'_part q
            have := hrem_cnt_part q; have := hed_cnt_part q; have := hcnt_re q
            cases hq : preNewIn.contains q
            · have hrn0 : rem_new.count q = 0 := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen0 : ed_new.count q = 0 := by dsimp only [ed_new]; rw [count_filter_eq, hq]; simp
              dsimp only [remNeed', extEdge'] at *
              simp only [List.count_append] at *; omega
            · have hq_in : q ∈ preNewIn := List.contains_iff_mem.mp hq
              have hno_s : remSelf.count q = 0 := List.count_eq_zero.mpr (hnn_self q hq_in)
              have hno_s' : remSelf'.count q = 0 := by have := (hle'_re q).1; omega
              have hrr0 : rem_rest.count q = 0 := by dsimp only [rem_rest]; rw [count_filter_eq, hq]; simp
              have her0 : ed_rest.count q = 0 := by dsimp only [ed_rest]; rw [count_filter_eq, hq]; simp
              have hrr'0 : rem_rest'.count q = 0 := by
                have h := (hcnt' q).1; have hrp' := hrem_t'_part q
                have hno_o : preOldIn.count q = 0 := List.count_eq_zero.mpr (hnew_not_old q hq_in)
                simp only [List.count_append, hno_o, hrr0] at h hrp' ⊢
                omega
              dsimp only [remNeed', extEdge'] at *
              simp only [List.count_append] at *; omega
          have hunblock_tot : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked readyOut →
              ∀ q ∈ readyOut, (BackKeyTree.preWrap false unemOut' unemOut').flatten.count q = 0 := by
            intro blocked readyOut hblocked hu
            obtain ⟨p₀, _l', hp₀_mem⟩ := List.exists_cons_of_ne_nil hed_new_ne
            have hp₀ : p₀ ∈ ed_new := by rw [hp₀_mem]; exact .head _
            have hp₀_f := List.mem_filter.mp hp₀
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                (∀ p ∈ extEdge, p ∈ b) →
                t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                rs = remSelf → nt₀ = .preWrap false n_ext n_t → ot₀ = .preWrap false o_t o_t →
                ∀ q ∈ ro, unemOut'.flatten.count q = 0 := by
              intro t₀ rs nt₀ ot₀ b ro hu
              induction hu with
              | nil => intro _ _ _ _ _ _ hq; cases hq
              | empty_blocked =>
                intro hb _ _ _ _ _ _; exact absurd (hb p₀ hp₀_f.1) (by simp)
              | mono_ready hs _ ih_u => exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
              | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
                  (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
              | preWrapFalse hdisjN _ =>
                intro hb ht _ _ _ _ _
                cases ht; exact absurd (List.contains_iff_mem.mp hp₀_f.2) (hdisjN p₀ (hb p₀ hp₀_f.1))
              | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
              | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
              | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro _ ht _ hnt; try cases ht; try cases hnt
            exact hgen hu hblocked rfl rfl rfl rfl
          have hunblock_pres_tot : ∀ blocked₀ readyOut,
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked₀ readyOut →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf' (.preWrap false n_ext' need') (.preWrap false unemOut' unemOut') blocked₀
                (readyOut.filter ((BackKeyTree.preWrap false unemOut' unemOut').flatten.contains ·)) := by
            intro blocked₀ readyOut hu
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                rs = remSelf → nt₀ = .preWrap false n_ext n_t → ot₀ = .preWrap false o_t o_t →
                BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                  remSelf' (.preWrap false n_ext' need') (.preWrap false unemOut' unemOut') b
                  (ro.filter (unemOut'.flatten.contains ·)) := by
              intro t₀ rs nt₀ ot₀ b ro hu
              induction hu with
              | nil => exact fun _ _ _ _ => .nil
              | empty_blocked =>
                intro ht hrs hnt hot; cases ht; cases hrs; cases hnt; cases hot
                exact .mono_ready (fun _ hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) .empty_blocked
              | mono_ready hs _ ih_u =>
                exact fun ht hrs hnt hot => .mono_ready (fun q hq => by
                  rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩; exact List.mem_filter.mpr ⟨hs q hq1, hq2⟩)
                  (ih_u ht hrs hnt hot)
              | append _ _ ih1 ih2 =>
                exact fun ht hrs hnt hot => by
                  rw [List.filter_append]; exact .append (ih1 ht hrs hnt hot) (ih2 ht hrs hnt hot)
              | preWrapFalse hdisjN h1 =>
                intro ht hrs hnt hot
                cases ht; cases hrs; cases hnt; cases hot
                exact .preWrapFalse hdisjN (hunblock_t_pres _ _ h1)
              | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
              | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
              | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro ht _ hnt; try cases ht; try cases hnt
            exact hgen hu rfl rfl rfl rfl
          have h_n_ext'_eq : ∀ q, n_ext'.flatten.count q + preOldIn.count q =
              need'.flatten.count q + preNewIn.count q := fun q => by
            have h1 := removeSlotKeys?_count hrm' q; have h2 := removeSlotKeys?_count hrem_n q
            have h3 := h_ext_cnt q; have hrp := hrem_cnt_part q; have hep := hext_cnt_part q
            have hrp' := hrem_t'_part q
            cases hq : preNewIn.contains q
            · have hq_not : q ∉ preNewIn := fun hm => by rw [List.contains_iff_mem.mpr hm] at hq; cases hq
              have hrn0 : rem_new.count q = 0 := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen0 : ext_new.count q = 0 := by dsimp only [ext_new]; rw [count_filter_eq, hq]; simp
              have hpn0 : preNewIn.count q = 0 := List.count_eq_zero.mpr hq_not
              simp only [n_ext', BackKeyTree.flatten, remNeed', List.count_append] at h1 h2 ⊢; omega
            · have hq_in : q ∈ preNewIn := List.contains_iff_mem.mp hq
              have hno_o : preOldIn.count q = 0 := List.count_eq_zero.mpr (hnew_not_old q hq_in)
              have h_nt0 : n_t.flatten.count q = 0 := by have := h_new_cnt q hq_in; omega
              have hq_ni : q.1 ∉ t.internalKeys := fun hc =>
                h_w2 q hq_in (BackTree.internalKeys_sub_writtenKeys (ctx := ctx) t hc)
              have hnd0 := hn'_cnt q hq_ni
              have hrn : rem_new.count q = remNeed.count q := by dsimp only [rem_new]; rw [count_filter_eq, hq]; simp
              have hen : ext_new.count q = extNeed.count q := by dsimp only [ext_new]; rw [count_filter_eq, hq]; simp
              simp only [n_ext', BackKeyTree.flatten, remNeed', List.count_append] at h1 h2 ⊢
              omega
          have hp_wrap : BackTreePlan (.preWrap pre preNewIn preOldIn preFired preInternal t)
              remSelf' (.preWrap false n_ext' need') (.preWrap false unemOut' unemOut') := by
            refine .preWrapFalse pre preNewIn preOldIn preFired preInternal hp_t'
              (fun p hp hm => hno_self p hp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle'_re p).1)))
              (fun p hp hm => hnn_self p hp (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle'_re p).1)))
              (fun q => by
                have := removeSlotKeys?_count hrm' q; have := h_old_cnt_le' q
                simp only [BackKeyTree.flatten] at *; omega)
              h_n_ext'_eq
          have hquiesc_none : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
              (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).UnfiredHasRem
                m_unf r_unf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) →
              (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
              (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf (.preWrap false n_ext n_t) (.preWrap false o_t o_t) blocked₀ readyOut →
              ∀ q ∈ readyOut, em'.count q = 0 := by
            intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
            unfold BackTree.UnfiredHasRem at hunf
            rcases hunf with ⟨ho, _⟩ | ⟨_, hunf_t_u⟩
            · intro q _; simp only [BackKeyTree.flatten] at ho
              have := (hcnt' q).2; rw [ho, List.count_nil] at this; omega
            · cases hd_t : d_t
              · let r_t := (preOldIn ++ r_unf).filter (n_t.flatten.contains ·)
                have hunf_t_c : t.UnfiredHasRem m_in r_t n_t o_t :=
                  hres_t_unf (preOldIn ++ r_unf) r_t
                    (fun p hp hpn => List.mem_filter.mpr ⟨hp, List.contains_iff_mem.mpr hpn⟩)
                    (hunf_t_u.mono hm_sub fun _ h => h)
                have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                    {b₀ ro : List (BackSlotKey × SymTy)},
                    BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                    (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ b₀) →
                    t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                    rs = remSelf → nt₀ = .preWrap false n_ext n_t → ot₀ = .preWrap false o_t o_t →
                    ∀ q ∈ ro, em'.count q = 0 := by
                  intro t₀ rs nt₀ ot₀ b₀ ro hu
                  induction hu with
                  | nil => intro _ _ _ _ _ _ hq; cases hq
                  | empty_blocked =>
                    intro hr0 ht hrs hnt hot q hq
                    cases ht; cases hrs; cases hnt; cases hot
                    refine hq_t m_in r_t [] o_t.flatten hunf_t_c (fun _ h => h) (fun p hp => ?_) .empty_blocked q hq
                    have hpf := List.mem_filter.mp hp
                    rcases List.mem_append.mp hpf.1 with hpo | hpr
                    · exact Or.inl (List.mem_append_left _ hpo)
                    · rcases hr0 p hpr with hm | hnil
                      · by_cases hpn : p ∈ preNewIn
                        · have := h_new_cnt p hpn; have := List.count_pos_iff.mpr (List.contains_iff_mem.mp hpf.2)
                          exact Or.inl (List.mem_append_left _ (List.count_pos_iff.mp (by omega)))
                        · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simp [hpn]⟩))
                      · cases hnil
                  | mono_ready hs _ ih_u => exact fun hr0 ht hrs hnt hot q hq => ih_u hr0 ht hrs hnt hot q (hs q hq)
                  | append _ _ il ir =>
                    exact fun hr0 ht hrs hnt hot q hq =>
                      (List.mem_append.mp hq).elim (il hr0 ht hrs hnt hot q) (ir hr0 ht hrs hnt hot q)
                  | preWrapFalse _ h1 =>
                    intro hr0 ht hrs hnt hot q hq
                    cases ht; cases hrs; cases hnt; cases hot
                    refine hq_t m_in r_t _ _ hunf_t_c (fun _ h => h) (fun p hp => ?_) h1 q hq
                    have hpf := List.mem_filter.mp hp
                    rcases List.mem_append.mp hpf.1 with hpo | hpr
                    · exact Or.inl (List.mem_append_left _ hpo)
                    · rcases hr0 p hpr with hm | hb
                      · by_cases hpn : p ∈ preNewIn
                        · have := h_new_cnt p hpn; have := List.count_pos_iff.mpr (List.contains_iff_mem.mp hpf.2)
                          exact Or.inl (List.mem_append_left _ (List.count_pos_iff.mp (by omega)))
                        · exact Or.inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hm, by simp [hpn]⟩))
                      · exact Or.inr hb
                  | leaf _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
                  | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
                  | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                    intro _ ht _ hnt; try cases ht; try cases hnt
                exact hgen hu hr_sub rfl rfl rfl rfl
              · intro q _; have := (hcnt' q).2
                rw [ho_t_nil_of_dt hd_t, List.count_nil] at this; omega
          imodintro
          iexists m_out
          isplitr [HΨ]
          · iexists (.preWrap false n_ext' need'), (.preWrap false unemOut' unemOut'), false, extNeed_wrap', em',
              remNeed', remSelf', extEdge'
            isplitr
            · ipureintro; exact ⟨hext, hFt_out.1.1, hw_out, hrem'_disj_tot, hrem'_ni_tot, hrem'_nd_tot,
                hrem'_sub_tot, hms_tot, (fun hc => by cases hc),
                (fun q hq => by simp [BackTree.allOutKeys, hem'_sub q hq]),
                hcnt_tot, hext_wrap_rm, hp_wrap, hcnt_re_tot, hle_re_tot,
                (fun h => absurd h hex_ne), hn_ext'_sub, hn_ext'_cnt,
                hunblock_tot, hunblock_pres_tot, hbypass_out,
                (fun b hb => by
                  simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
                  rcases hb with rfl | ⟨hb_t, _⟩
                  · obtain ⟨p₀, _l', hp₀_cons⟩ := List.exists_cons_of_ne_nil hrem_new_ne
                    have hp₀_mem : p₀ ∈ rem_new := by
                      change p₀ ∈ remNeed.filter (preNewIn.contains ·); rw [hp₀_cons]; exact .head _
                    have hp₀_new : p₀ ∈ preNewIn :=
                      List.contains_iff_mem.mp (List.mem_filter.mp hp₀_mem).2
                    exact Or.inr ⟨(by simpa [BypassSig.doneKeys, preWrapBypassSig] using hFt_out.1.2),
                      p₀, hp₀_new, hFt_out.2 p₀.1 (List.mem_map.mpr ⟨p₀, hp₀_mem, rfl⟩)⟩
                  · exact hbypass_raw_out b hb_t),
                ⟨(fun _ hnil => by
                  obtain ⟨p₀, _l', hp₀_cons⟩ := List.exists_cons_of_ne_nil hrem_new_ne
                  have hp₀_mem : p₀ ∈ rem_new := by
                    change p₀ ∈ remNeed.filter (preNewIn.contains ·); rw [hp₀_cons]; exact .head _
                  have hp₀_new : p₀ ∈ preNewIn :=
                    List.contains_iff_mem.mp (List.mem_filter.mp hp₀_mem).2
                  rw [hnil] at hp₀_new; cases hp₀_new), hnoempty_t⟩, hzero_t,
                (by
                  obtain ⟨p₀, _l', hp₀_cons⟩ := List.exists_cons_of_ne_nil hrem_new_ne
                  have hp₀_mem : p₀ ∈ rem_new := by
                    change p₀ ∈ remNeed.filter (preNewIn.contains ·); rw [hp₀_cons]; exact .head _
                  have hp₀_new : p₀ ∈ preNewIn := List.contains_iff_mem.mp (List.mem_filter.mp hp₀_mem).2
                  unfold BackTree.UnfiredHasRem
                  refine Or.inr ⟨(fun _ => ⟨p₀, hp₀_new, List.mem_append_left _ hp₀_mem⟩),
                    hunf_t.mono (fun _ h => h) fun p hp => ?_⟩
                  have hpc := hrem_t'_part p; have hpos := List.count_pos_iff.mpr hp
                  rcases (by omega : 0 < preOldIn.count p ∨ 0 < rem_rest'.count p) with h1 | h2
                  · exact List.mem_append_left _ (List.count_pos_iff.mp h1)
                  · exact List.mem_append_right _ (List.mem_append_right _ (List.count_pos_iff.mp h2))),
                hquiesc_none⟩
            isplitl [Hconv Ht']
            · iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m_out
                  pre preNewIn preOldIn preFired preInternal t
                  (.preWrap false n_ext' need') (.preWrap false unemOut' unemOut'))
              iexists false, n_ext', need', unemOut', d_t'
              isplitr
              · ipureintro; exact ⟨rfl, rfl, h_inF, hne_ne, hne_in, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf,
                  (fun _ => ⟨hFt_out.1.2,
                    (fun p hp => by
                      have hno_o : preOldIn.count p = 0 := List.count_eq_zero.mpr (hnew_not_old p hp)
                      have h_nt0 : n_t.flatten.count p = 0 := by have := h_new_cnt p hp; omega
                      have hp_ni : p.1 ∉ t.internalKeys := fun hc =>
                        h_w2 p hp (BackTree.internalKeys_sub_writtenKeys (ctx := ctx) t hc)
                      have := hn'_cnt p hp_ni; omega),
                    (fun q => Nat.le_trans (h_old_cnt_le' q) (by have := removeSlotKeys?_count hrm' q; omega)),
                    h_n_ext'_eq,
                    fun b hb => (hbp_g b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext.to_on hd) id⟩),
                  (fun hc => by cases hc), hno_pre, hpre_ok⟩
              isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hconv
              iexact Ht'
            iframe Hpool' Hext_wrap Hem'
          · iexact HΨ
      · cases hplan with
        | preWrapTrue _ _ _ _ _ hp_t =>
        obtain ⟨hnt_eq, hfired_all, hpre_conv, _⟩ := ht rfl
        have hpre_idem : ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext := hpre_conv
        icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t m_in n_ext o_t d_t) $$
          Ht with ⟨%⟨ho_t_nil_of_dt, hres_t_unf⟩, Ht_c⟩
        irevert Hwp
        dsimp only [BackTree.fn]
        rw [hpre_idem m_in hfired_all, LawfulMonad.pure_bind]
        iintro Hwp
        icases (ih m_in n_ext o_t d_t extNeed remNeed remSelf extEdge F watch TermPost' Ψ) $$
            [] Ht_c Hpool Hext Hwp with Hres
        · ipureintro; exact ⟨hF_disj, hF1_nw, hw_disj, hw1_ni, hw_nr,
            hrem_disj, hrem1_ni, hrem_nd, hrem1_out, hrem_n, hp_t, hcnt_re,
            (fun p hp ho => hext_nao p hp (by simp [BackKeyTree.flatten, ho])), hbypass⟩
        imod Hres with ⟨%m_out, ⟨%need', %unemOut', %d_t', %extNeed', %em', %remNeed', %remSelf', %extEdge',
            %⟨hext2, hF_out, hw_out, hrem'_disj, hrem'_ni, hrem'_nd, hrem'_sub, hrem'_ms, _,
              hem'_sub, hcnt', hrm', hp_t', hcnt'_re, hle'_re, hfin_t', hn'_sub, hn'_cnt,
              hunblock_t, hunblock_t_pres, hbypass_out, hbypass_raw_out, hnoempty_t, hzero_t, hunf_t, hq_t⟩,
            Ht', Hpool', Hext', Hem'⟩, HΨ⟩
        have hpre_idem_out : ∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext :=
          hpre_idem
        have hrem'_ni' : ∀ k ∈ remNeed'.map Prod.fst,
            (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).KeyNonInterf k :=
          fun k hk => hrem_ni k (by
            rw [List.mem_map] at hk ⊢; rcases hk with ⟨p, hp, rfl⟩
            exact ⟨p, hrem'_sub p hp, rfl⟩)
        have hn'_sub' : ∀ p, p ∈ (BackKeyTree.preWrap true need' need').flatten →
            p ∈ (BackKeyTree.preWrap true n_ext n_ext).flatten ∨
              p.1 ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys := fun p hp =>
          (hn'_sub p hp).imp id fun hi => by simp [BackTree.internalKeys, hi]
        have hn'_cnt' : ∀ p, p.1 ∉ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).internalKeys →
            (BackKeyTree.preWrap true need' need').flatten.count p ≤
              (BackKeyTree.preWrap true n_ext n_ext).flatten.count p := fun p hp =>
          hn'_cnt p fun hi => hp (by simp [BackTree.internalKeys, hi])
        have hunblock_tot : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
            BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
              remSelf (.preWrap true n_ext n_ext) (.preWrap false o_t o_t) blocked readyOut →
            ∀ q ∈ readyOut, (BackKeyTree.preWrap false unemOut' unemOut').flatten.count q = 0 := by
          intro blocked readyOut hblocked hu
          have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
              {b ro : List (BackSlotKey × SymTy)},
              BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
              (∀ p ∈ extEdge, p ∈ b) →
              t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
              rs = remSelf → nt₀ = .preWrap true n_ext n_ext → ot₀ = .preWrap false o_t o_t →
              ∀ q ∈ ro, unemOut'.flatten.count q = 0 := by
            intro t₀ rs nt₀ ot₀ b ro hu
            induction hu with
            | nil => intro _ _ _ _ _ _ hq; cases hq
            | empty_blocked =>
              intro hb _ _ _ _ _ _
              have hnil : extEdge = [] := by
                cases extEdge with | nil => rfl | cons p _ => exact absurd (hb p (.head _)) (by simp)
              obtain ⟨_, _, ho⟩ := hfin_t' hnil; rw [ho, List.count_nil]
            | mono_ready hs _ ih_u => exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
            | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
                (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
            | preWrapTrue h1 =>
              intro hb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              exact hunblock_t _ _ hb h1 q hq
            | leaf _ | preWrapFalse _ _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
            | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
            | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
              intro _ ht _ hnt; try cases ht; try cases hnt
          exact hgen hu hblocked rfl rfl rfl rfl
        have hunblock_pres_tot : ∀ blocked₀ readyOut,
            BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
              remSelf (.preWrap true n_ext n_ext) (.preWrap false o_t o_t) blocked₀ readyOut →
            BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
              remSelf' (.preWrap true need' need') (.preWrap false unemOut' unemOut') blocked₀
              (readyOut.filter ((BackKeyTree.preWrap false unemOut' unemOut').flatten.contains ·)) := by
          intro blocked₀ readyOut hu
          have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
              {b ro : List (BackSlotKey × SymTy)},
              BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
              t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
              rs = remSelf → nt₀ = .preWrap true n_ext n_ext → ot₀ = .preWrap false o_t o_t →
              BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
                remSelf' (.preWrap true need' need') (.preWrap false unemOut' unemOut') b
                (ro.filter (unemOut'.flatten.contains ·)) := by
            intro t₀ rs nt₀ ot₀ b ro hu
            induction hu with
            | nil => exact fun _ _ _ _ => .nil
            | empty_blocked =>
              intro ht hrs hnt hot; cases ht; cases hrs; cases hnt; cases hot
              exact .mono_ready (fun _ hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) .empty_blocked
            | mono_ready hs _ ih_u =>
              exact fun ht hrs hnt hot => .mono_ready (fun q hq => by
                rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩; exact List.mem_filter.mpr ⟨hs q hq1, hq2⟩)
                (ih_u ht hrs hnt hot)
            | append _ _ ih1 ih2 =>
              exact fun ht hrs hnt hot => by
                rw [List.filter_append]; exact .append (ih1 ht hrs hnt hot) (ih2 ht hrs hnt hot)
            | preWrapTrue h1 =>
              intro ht hrs hnt hot
              cases ht; cases hrs; cases hnt; cases hot
              exact .preWrapTrue (hunblock_t_pres _ _ h1)
            | leaf _ | preWrapFalse _ _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
            | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
            | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
              intro ht _ hnt; try cases ht; try cases hnt
          exact hgen hu rfl rfl rfl rfl
        have hquiesc_true : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
            (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).UnfiredHasRem
              m_unf r_unf (.preWrap true n_ext n_ext) (.preWrap false o_t o_t) →
            (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
            (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
            BackTreeUnblockedOut (.preWrap pre preNewIn preOldIn preFired preInternal t)
              remSelf (.preWrap true n_ext n_ext) (.preWrap false o_t o_t) blocked₀ readyOut →
            ∀ q ∈ readyOut, em'.count q = 0 := by
          intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
          unfold BackTree.UnfiredHasRem at hunf
          rcases hunf with ⟨ho, _⟩ | ⟨_, hunf_t_u⟩
          · intro q _; simp only [BackKeyTree.flatten] at ho; have := (hcnt' q).2; rw [ho, List.count_nil] at this; omega
          · cases hd_t : d_t
            · have hunf_t_c : t.UnfiredHasRem m_in r_unf n_ext o_t :=
                hres_t_unf r_unf r_unf (fun _ hp _ => hp) (hunf_t_u.mono hm_sub fun _ h => h)
              have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                  {b₀ ro : List (BackSlotKey × SymTy)},
                  BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                  (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ b₀) →
                  t₀ = .preWrap pre preNewIn preOldIn preFired preInternal t →
                  rs = remSelf → nt₀ = .preWrap true n_ext n_ext → ot₀ = .preWrap false o_t o_t →
                  ∀ q ∈ ro, em'.count q = 0 := by
                intro t₀ rs nt₀ ot₀ b₀ ro hu
                induction hu with
                | nil => intro _ _ _ _ _ _ hq; cases hq
                | empty_blocked =>
                  intro hr0 ht hrs hnt hot q hq
                  cases ht; cases hrs; cases hnt; cases hot
                  exact hq_t m_in r_unf [] o_t.flatten hunf_t_c (fun _ h => h) hr0 .empty_blocked q hq
                | mono_ready hs _ ih_u => exact fun hr0 ht hrs hnt hot q hq => ih_u hr0 ht hrs hnt hot q (hs q hq)
                | append _ _ il ir =>
                  exact fun hr0 ht hrs hnt hot q hq =>
                    (List.mem_append.mp hq).elim (il hr0 ht hrs hnt hot q) (ir hr0 ht hrs hnt hot q)
                | preWrapTrue h1 =>
                  intro hr0 ht hrs hnt hot q hq
                  cases ht; cases hrs; cases hnt; cases hot
                  exact hq_t m_in r_unf _ _ hunf_t_c (fun _ h => h) hr0 h1 q hq
                | leaf _ | preWrapFalse _ _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
                | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _
                | compose_right _ _ _ _ _ _ _ _ | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                  intro _ ht _ hnt; try cases ht; try cases hnt
              exact hgen hu hr_sub rfl rfl rfl rfl
            · intro q _; have := (hcnt' q).2
              rw [ho_t_nil_of_dt hd_t, List.count_nil] at this; omega
        imodintro
        iexists m_out
        isplitr [HΨ]
        · cases d_t'
          · iexists (.preWrap true need' need'), (.preWrap false unemOut' unemOut'), false, extNeed', em',
              remNeed', remSelf', extEdge'
            isplitr
            · ipureintro; exact ⟨hext2, hF_out, hw_out, hrem'_disj, hrem'_ni', hrem'_nd,
                hrem'_sub, hrem'_ms, (fun hc => by cases hc),
                (fun q hq => by simp [BackTree.allOutKeys, hem'_sub q hq]),
                hcnt', hrm', (.preWrapTrue pre preNewIn preOldIn preFired preInternal hp_t'),
                hcnt'_re, hle'_re,
                (fun hnil => by obtain ⟨hc, _⟩ := hfin_t' hnil; cases hc), hn'_sub', hn'_cnt',
                hunblock_tot, hunblock_pres_tot, hbypass_out,
                (fun b hb => by
                  simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
                  rcases hb with rfl | ⟨hb_t, _⟩
                  · exact Or.inl ⟨hext2.allFired hfired_all, fun _ hp => by cases hp⟩
                  · exact hbypass_raw_out b hb_t),
                ⟨(fun hc => by cases hc), hnoempty_t⟩, hzero_t,
                (by unfold BackTree.UnfiredHasRem; exact Or.inr ⟨(fun hc => by cases hc), hunf_t⟩),
                hquiesc_true⟩
            icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t m_out need' unemOut' false) $$ Ht' with
              ⟨%howned_t_out, Ht'⟩
            isplitl [Ht']
            · iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m_out
                  pre preNewIn preOldIn preFired preInternal t
                  (.preWrap true need' need') (.preWrap false unemOut' unemOut'))
              iexists true, need', need', unemOut', false
              isplitr; · ipureintro; exact ⟨rfl, rfl, h_inF, hne_ne, hne_in, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf,
                  (fun hc => by cases hc),
                  (fun _ => ⟨rfl, hext2.allFired hfired_all, hpre_idem_out,
                    fun b hb => by
                      simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
                      exact hb.elim (fun h => howned_t_out b h.1) (fun h => hbypass_raw_out b h.1)⟩),
                  hno_pre, hpre_ok⟩
              isplitl []; · simp only [↓reduceIte]; itrivial
              iexact Ht'
            iframe Hpool' Hext' Hem'
          · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
                t m_out need' unemOut') $$ Ht' with ⟨%⟨hn_t_nil, ho_t_nil, hall_t, hov_t, _⟩, Ht'⟩
            iexists (.preWrap true need' need'), (.preWrap false unemOut' unemOut'), true, extNeed', em',
              remNeed', remSelf', extEdge'
            isplitr
            · ipureintro; exact ⟨hext2, hF_out, hw_out, hrem'_disj, hrem'_ni', hrem'_nd,
                hrem'_sub, hrem'_ms, (fun _ => rfl),
                (fun q hq => by simp [BackTree.allOutKeys, hem'_sub q hq]),
                hcnt', hrm', (.preWrapTrue pre preNewIn preOldIn preFired preInternal hp_t'),
                hcnt'_re, hle'_re,
                (fun hnil => by obtain ⟨_, hr, ho⟩ := hfin_t' hnil; exact ⟨rfl, hr, ho⟩), hn'_sub', hn'_cnt',
                hunblock_tot, (fun _ _ _ => by simp only [BackKeyTree.flatten, ho_t_nil, list_filter_contains_nil]; exact .nil),
                hbypass_out,
                fun b hb => Or.inl (by
                  have hall_wrap : SlotMapAllFired m_out
                      (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).doneFiredKeys :=
                    SlotMapAllFired.append_iff.mpr ⟨hext2.allFired hfired_all, hall_t⟩
                  have hsub := (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses_done_sub
                    (List.mem_append_left _ hb)
                  exact ⟨fun k hk => hall_wrap k (hsub.1 k hk), fun p hp => hov_t p (hsub.2 p hp)⟩),
                ⟨(fun hc => by cases hc), hnoempty_t⟩, hzero_t,
                BackTree.UnfiredHasRem.of_done (by simp [BackKeyTree.flatten, ho_t_nil])
                  (SlotMapAllFired.append_iff.mpr ⟨hext2.allFired hfired_all, hall_t⟩),
                hquiesc_true⟩
            isplitl [Ht']
            · iapply (BackTreeRun_preWrap_true_mpr env ctx bridge L γt slotRes MSpecs m_out
                  pre preNewIn preOldIn preFired preInternal t
                  (.preWrap true need' need') (.preWrap false unemOut' unemOut'))
              iexists need', unemOut'
              isplitr; · ipureintro; exact ⟨hn_t_nil, (fun _ _ h => by cases h),
                (fun _ _ h => by cases h; rfl), ho_t_nil, hext2.allFired hfired_all, hpre_idem_out⟩
              iexact Ht'
            iframe Hpool' Hext' Hem'
        · iexact HΨ
    · icases (BackTreeRun_done_noEmptyUnconvPre env ctx bridge L γt slotRes MSpecs
          (.preWrap pre preNewIn preOldIn preFired preInternal t) m_in need unemOut) $$ Hrun with ⟨%hnoempty_done, Hrun⟩
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
          (.preWrap pre preNewIn preOldIn preFired preInternal t) m_in need unemOut) $$ Hrun with
        ⟨%⟨hn_nil, ho_nil, hall, hov, hidem⟩, Hrun'⟩
      have ⟨hrem_nil, _⟩ := removeSlotKeys?_sub_of_all_disjoint remNeed need.flatten extNeed
        (fun p _ h => by rw [hn_nil] at h; cases h) hrem_n
      subst hrem_nil
      have hself_nil : remSelf = [] := hplan.remSelf_nil_of_out_nil ho_nil
      subst hself_nil
      have hex_nil : extEdge = [] := list_eq_nil_of_count_zero extEdge fun q => by
        have h := hcnt_re q; simp at h; exact h.symm
      subst hex_nil
      irevert Hwp
      rw [hidem m_in (SlotMapExtends.refl m_in).to_on hbypass, _root_.Aeneas.ITree.wpWith_pure]
      iintro Hwp
      imod Hwp with HΨ
      imodintro
      iexists m_in
      isplitr [HΨ]
      · iexists need, unemOut, true, extNeed, [], [], [], []
        isplitr
        · ipureintro; exact ⟨SlotMapExtends.refl m_in, hF_disj, (fun k hk => Or.inl (hw_disj k hk)),
            SlotMapDisjoint.nil m_in, (fun _ h => by cases h), .nil, (fun _ h => by cases h),
            (fun _ h => by cases h), (fun _ => rfl), (fun _ h => by cases h),
            (fun q => ⟨Nat.le_refl _, by simp⟩), hrem_n, hplan, (fun _ => by simp),
            (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩), (fun _ => ⟨rfl, rfl, ho_nil⟩), (fun _ h => Or.inl h),
            (fun _ _ => Nat.le_refl _),
            (fun _ _ _ _ q _ => by rw [ho_nil, List.count_nil]),
            (fun _ _ _ => by simp only [ho_nil, list_filter_contains_nil]; exact .nil),
            hbypass,
            fun b hb => Or.inl (by
              have hsub := (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses_done_sub
                (List.mem_append_left _ hb)
              exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩),
            hnoempty_done, (fun _ hk => hall _ ((BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).zeroInFiredKeys_sub_doneFiredKeys hk)),
            BackTree.UnfiredHasRem.of_done ho_nil hall,
            (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
        isplitl [Hrun']; · iexact Hrun'
        isplitl [Hpool]; · iexact Hpool
        isplitl [Hext]; · iexact Hext
        simp [WireSlotBag_nil]; itrivial
      · iexact HΨ

end BackTreeSemantics


end InterpAbsBackAndDag

end Aeneas.IrisWP
