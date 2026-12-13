/-
  Compositional Backward-Closure Execution Step (`BackTree_exec_step_seq`,
  `BackTree_exec_step_postWrap`, `BackTree_exec_step_scopedPreWrap`, `BackTree_exec_step`)
  (`Aeneas.IrisWP.OwnStateBackTree`).
-/
import Proofs.Aeneas.IrisWP.OwnStateBackTreeSteps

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

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

theorem BackTree_exec_step_seq (t₁ t₂ : BackTree ctx GF)
    (ih₁ : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t₁)
    (ih₂ : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t₂) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs (.seq t₁ t₂) := by
    intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
    iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
        hrem_n, hplan, hcnt_re, hext_nao, hbypass⟩
      Hrun Hpool Hext Hwp
    cases done
    · icases (BackTreeRun_seq env ctx bridge L γt slotRes MSpecs m_in t₁ t₂ need unemOut false) $$ Hrun with
        ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn_eq, ho_eq, _, h12_guard, h21_guard, h12_bp, h21_bp, hn1o2, hi1o2⟩, H1, H2⟩
      subst hn_eq; subst ho_eq
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t₁ m_in n₁ o₁ d₁) $$ H1 with
        ⟨%⟨ho1_nil_of_d1, hres1_unf⟩, H1⟩
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t₂ m_in n₂ o₂ d₂) $$ H2 with
        ⟨%⟨ho2_nil_of_d2, hres2_unf⟩, H2⟩
      icases (BackTreeRun_ownedBypasses_ready env ctx bridge L γt slotRes MSpecs t₂ m_in n₂ o₂ d₂) $$ H2 with
        ⟨%howned2_init, H2⟩
      cases hplan with
      | @seq _ _ _ s₁ edge₂ s₂ _ _ _ _ hp1_init hp2_init hrem_eq hs1_o1 hs2_o2
          hn1_le hn2_le hni2 hni1 ho12_disj =>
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
      have hc1_le_tot : ∀ q, s₁.count q ≤ c₁.count q := fun q => by
        by_cases hmem : q ∈ s₁
        · have hc2_0 : c₂.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hni2 q hmem (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm)
              (by have := removeSlotKeys?_count hc2 q; omega)))
          have := hc_cnt q; have := hcnt_re q; have := hrem_eq q; omega
        · have hs0 : s₁.count q = 0 := List.count_eq_zero.mpr hmem; omega
      have hc2_le_tot : ∀ q, s₂.count q + edge₂.count q ≤ c₂.count q := fun q => by
        by_cases hmem : q ∈ s₂ ++ edge₂
        · have hc1_0 : c₁.count q = 0 := List.count_eq_zero.mpr fun hm =>
            hni1 q hmem (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm)
              (by have := removeSlotKeys?_count hc1 q; omega)))
          have := hc_cnt q; have := hcnt_re q; have := hrem_eq q; omega
        · have hs0 : s₂.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_left _ hm)
          have he0 : edge₂.count q = 0 := List.count_eq_zero.mpr fun hm => hmem (List.mem_append_right _ hm)
          omega
      obtain ⟨ext₁, hext1_rm⟩ := removeSlotKeys?_of_count_le s₁ c₁ hc1_le_tot
      obtain ⟨ext₂, hext2_rm⟩ := removeSlotKeys?_of_count_le (s₂ ++ edge₂) c₂
        (fun q => by simpa [List.count_append] using hc2_le_tot q)
      have hc1_cnt : ∀ q, c₁.count q = s₁.count q + ext₁.count q := fun q => by
        have := removeSlotKeys?_count hext1_rm q; omega
      have hc2_cnt : ∀ q, c₂.count q = s₂.count q + (edge₂ ++ ext₂).count q := fun q => by
        have := removeSlotKeys?_count hext2_rm q; simp only [List.count_append] at *; omega
      have hext_cnt : ∀ q, ext₁.count q + ext₂.count q = extEdge.count q := fun q => by
        have h1 := hc1_cnt q; have h2 := hc2_cnt q
        have := hc_cnt q; have := hcnt_re q; have := hrem_eq q
        simp only [List.count_append] at *; omega
      have hc1_le1 : ∀ q, c₁.count q ≤ 1 := fun q => by have := hc_cnt q; have := hrem_le1 q; omega
      have hc2_le1 : ∀ q, c₂.count q ≤ 1 := fun q => by have := hc_cnt q; have := hrem_le1 q; omega
      have hdisj_c2_m : SlotMapDisjoint m_in (c₂.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ hp), rfl⟩)
      have hdisj_c1_m : SlotMapDisjoint m_in (c₁.map Prod.fst) := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_disj p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ hp), rfl⟩)
      have hni_t1_of : ∀ {k}, (t₁.seq t₂).KeyNonInterf k → m_in k = none → t₁.KeyNonInterf k := by
        intro k hni hm
        refine ⟨fun hc => hni.1 (by simp [BackTree.internalKeys, hc]), fun hf => ?_⟩
        have hao := hni.2 (by simp [BackTree.firedSet, hf])
        simp only [BackTree.allOutKeys, List.map_append, List.mem_append] at hao
        refine hao.resolve_right fun hao2 => h21_guard k (t₁.firedSet_sub_guardKeys hf) hm ?_
        rw [List.mem_map] at hao2; rcases hao2 with ⟨q, hq, hqe⟩
        exact hqe ▸ allOutKeys_sub_writtenKeys_local t₂ q hq
      have hni_t2_of : ∀ {k}, (t₁.seq t₂).KeyNonInterf k → m_in k = none → t₂.KeyNonInterf k := by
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
      have hext1_nao : ∀ p ∈ ext₁, p ∉ o₁.flatten := fun p hp ho1 =>
        hext_nao p (List.count_pos_iff.mp (by have := hext_cnt p; have := List.count_pos_iff.mpr hp; omega))
          (by simp [BackKeyTree.flatten, ho1])
      let bp2_ext := (t₂.bypassReqs.filter fun b =>
        !bypassDoneBool m_in b && !t₁.ownedBypasses.contains b &&
          !t₁.rawOwnedBypasses.contains b).flatMap BypassSig.guardKeys
      let bp1_ext := (t₁.bypassReqs.filter fun b =>
        !bypassDoneBool m_in b && !t₂.ownedBypasses.contains b &&
          !t₂.rawOwnedBypasses.contains b).flatMap BypassSig.guardKeys
      let raw1_ext := (t₁.rawOwnedBypasses.filter fun b =>
        b.guardKeys.all (!t₂.writtenKeys.contains ·)).flatMap BypassSig.guardKeys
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
      have hraw1_disj : ∀ k ∈ raw1_ext, k ∉ t₂.writtenKeys := fun k hk hc => by
        rw [List.mem_flatMap] at hk; rcases hk with ⟨b, hbf, hkb⟩
        have hall := List.all_eq_true.mp (List.mem_filter.mp hbf).2 k hkb
        exact absurd hc (by simpa using hall)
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
      icases (ih₁ m_in n₁ o₁ d₁ e₁ c₁ s₁ ext₁ F₁ w₁ TermPost'
          (fun m₁ => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (t₂.fn m₁) Ψ)) $$
          [] H1 Hpool He1 Hwp with Hres1
      · ipureintro; exact ⟨hF1_disj, hF1_nw, hw1_disj, hw1_ni, hw1_nr, hdisj_c1_m, hc1_ni,
          hc1_nd, hrem1_out, hc1, hp1_init, hc1_cnt, hext1_nao, hbypass₁⟩
      imod Hres1 with ⟨%m₁, ⟨%n₁', %o₁', %d₁', %e₁', %em₁, %c₁', %s₁', %ext₁',
          %⟨hext₁, hF1_out, hw1_out, hc1'_disj, hc1'_ni, hc1'_nd, hc1'_sub, hc1'_ms, _,
            hem1_sub, hcnt1, hrm1', h1'_plan, hc1'_cnt, hc1'_le, hfin1, hn1'_sub, hn1'_cnt,
            hunblock1, hunblock1_pres, hbypass₁_m1, ⟨hbypass_raw₁_m1, hnoempty₁, hzero₁, hunf₁, hq₁⟩⟩,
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
        dsimp only [s₂', edge_ext₂', edge₂', ext₂'] at *; simp only [List.count_append] at *; omega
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
          dsimp only [edge₂', edge_ext₂'] at *; omega
        · have he2'_0 : edge₂'.count q = 0 := by omega
          have := h1'_plan.count_le_out q; omega
      have hc2'_ni_t2 : ∀ k ∈ c₂'.map Prod.fst, t₂.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have hm0 : m_in p.1 = none := hdisj_c2_m p.1 (List.mem_map.mpr ⟨p, (hc2'_sub p hp).1, rfl⟩)
        exact hni_t2_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_right _ (hc2'_sub p hp).1), rfl⟩)) hm0
      have hc1'_ni_t2 : ∀ k ∈ c₁'.map Prod.fst, t₂.KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        have hm0 : m_in p.1 = none := hdisj_c1_m p.1 (List.mem_map.mpr ⟨p, hc1'_sub p hp, rfl⟩)
        exact hni_t2_of (hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp)), rfl⟩)) hm0
      let F₂ := F ++ (t₁.guardKeys.filter (fun k => (m_in k).isNone) ++ bp1_ext ++ raw1_ext).filter fun k => (m₁ k).isNone
      have hF2_disj : SlotMapDisjoint m₁ F₂ := SlotMapDisjoint.append_iff.mpr
        ⟨hF1_out.1, fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
      have hF2_nw : ∀ k ∈ F₂, k ∉ t₂.writtenKeys := fun k hk hc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hF_nw k h1 (by simp [BackTree.writtenKeys, hc])
        · rcases List.mem_append.mp (List.mem_filter.mp h2).1 with h2a | h2b
          · exact h21_disj k h2a (by
              cases hm : m_in k with
              | none => rfl
              | some v =>
                have hfn := Option.isNone_iff_eq_none.mp (List.mem_filter.mp h2).2
                rw [hext₁ k v hm] at hfn; cases hfn) hc
          · exact hraw1_disj k h2b hc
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
      icases (ih₂ m₁ n₂ o₂ d₂ e₂' c₂' s₂' (edge₂' ++ ext₂') F₂ w₂ TermPost' Ψ) $$
          [] H2_m1 Hpool₁ He2' Hwp1 with Hres2
      · ipureintro; exact ⟨hF2_disj, hF2_nw, hw2_disj, hw2_ni, hw2_nr, hc2'_disj, hc2'_ni_t2,
          hc2'_nd, hrem2_out, hc2'_rm, h2'_plan, hc2'_cnt, hext2_nao, hbypass₂⟩
      imod Hres2 with ⟨%m₂, ⟨%n₂', %o₂', %d₂', %e₂'', %em₂, %c₂'', %s₂'', %edge_ext₂'',
          %⟨hext₂, hF2_out, hw2_out, hc2''_disj, hc2''_ni, hc2''_nd, hc2''_sub, hc2''_ms, _,
            hem2_sub, hcnt2, hrm2', h2''_plan, hc2''_cnt, hc2''_le, hfin2, hn2'_sub, hn2'_cnt,
            hunblock2, hunblock2_pres, hbypass₂_m2, ⟨hbypass_raw₂_m2, hnoempty₂, hzero₂, hunf₂, hq₂⟩⟩,
          H2', Hpool₂, He2'', Hem2⟩, HΨ⟩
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
            ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hm0]⟩)),
              by simp [hm1]⟩)]
      have hbypass_tot : ∀ b ∈ (BackTree.seq t₁ t₂).bypassReqs, BypassReady m₂ b := fun b hb => by
        simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter] at hb
        rcases hb with h1 | h2
        · by_cases hraw : b ∈ t₂.rawOwnedBypasses
          · exact hbypass_raw₂_m2 b hraw
          · by_cases hnf : bypassDoneBool m_in b = true
            · exact Or.inl (BypassSig.doneAt_of_extendsOn (hext₁.trans hext₂).to_on
                ((bypassDoneBool_eq_true_iff m_in b).mp hnf))
            · exact BypassReady.of_extends_pair hext₂
                (fun k hk => by
                  cases hm1 : m₁ k with
                  | some v => simp [hext₂ k v hm1]
                  | none =>
                    have hbf : b ∈ t₁.bypassReqs.filter fun b =>
                        !bypassDoneBool m_in b && !t₂.ownedBypasses.contains b &&
                          !t₂.rawOwnedBypasses.contains b :=
                      List.mem_filter.mpr ⟨h1.1, Bool.and_eq_true _ _ |>.mpr
                        ⟨Bool.and_eq_true _ _ |>.mpr ⟨by simp [hnf], h1.2⟩, by simp [hraw]⟩⟩
                    simp [hF2_out.2 k (List.mem_filter.mpr
                      ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbf, hk⟩)),
                        by simp [hm1]⟩)])
                (hbypass₁_m1 b h1.1)
        · exact hbypass₂_m2 b h2.1
      have hbypass_raw_tot : ∀ b ∈ (BackTree.seq t₁ t₂).rawOwnedBypasses, BypassReady m₂ b := fun b hb => by
        simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
        rcases hb with h1 | h2
        · exact BypassReady.of_extends_pair hext₂
            (fun k hk => by
              cases hm1 : m₁ k with
              | some v => simp [hext₂ k v hm1]
              | none =>
                simp [hF2_out.2 k (List.mem_filter.mpr
                  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_filter.mpr h1, hk⟩),
                    by simp [hm1]⟩)])
            (hbypass_raw₁_m1 b h1.1)
        · exact hbypass_raw₂_m2 b h2.1
      ihave H1'_m2 := BackTreeRun_extends env ctx bridge L γt slotRes MSpecs t₁ hext₂ hsame₁ n₁' o₁' d₁' $$ H1'
      ihave He1'_m2 := WireSlotBag_extends e₁' hext₂ $$ He1'
      ihave Hem1r_m2 := WireSlotBag_extends em₁_rest hext₂ $$ Hem1_rest
      obtain ⟨ext_tot, hext_tot_rm, hext_tot_eq⟩ := WireSlotBag_removeSlotKeys?_combine
        env ctx bridge L γt slotRes m₂ hrm1' hrm2'
      have h_ee2'_le1 : ∀ q, edge₂'.count q + ext₂'.count q ≤ 1 := fun q => by
        have := hc2'_cnt q; have := (hcnt_tr1 q).1; have := hc2_le1 q
        dsimp only [s₂', edge₂', ext₂'] at *; simp only [List.count_append] at *; omega
      have hsp_e2'' := splitDisjSub edge₂' ext₂' edge_ext₂''
        (fun q => by have := (hc2''_le q).2; simp only [List.count_append] at *; omega) h_ee2'_le1
      let edge₂'' := edge_ext₂''.filter (edge₂'.contains ·)
      let ext₂'' := edge_ext₂''.filter (!edge₂'.contains ·)
      have hc2''_cnt : ∀ q, c₂''.count q = s₂''.count q + (edge₂'' ++ ext₂'').count q := fun q => by
        have := hc2''_cnt q; have := hsp_e2''.1 q
        dsimp only [edge₂'', ext₂''] at *; simp only [List.count_append] at *; omega
      have hc12''_nd : ((c₁' ++ c₂'').map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hc1'_nd, hc2''_nd, fun k hk1 k2 hk2 hke => ?_⟩
        rw [List.mem_map] at hk1 hk2
        rcases hk1 with ⟨p1, hp1, rfl⟩; rcases hk2 with ⟨p2, hp2, rfl⟩
        exact hc12_disj p1.1 (List.mem_map.mpr ⟨p1, hc1'_sub p1 hp1, rfl⟩)
          (List.mem_map.mpr ⟨p2, (hc2'_sub p2 (hc2''_sub p2 hp2)).1, hke.symm⟩)
      have hc12''_disj : SlotMapDisjoint m₂ ((c₁' ++ c₂'').map Prod.fst) := fun k hk => by
        rw [List.map_append, List.mem_append] at hk
        rcases hk with h1 | h2
        · rw [List.mem_map] at h1; rcases h1 with ⟨p, hp, rfl⟩
          rcases hw2_out p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) with hn | hin
          · exact hn
          · rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
            have hq2 := hem2_sub q hq
            have hp_n1 : p ∈ n₁.flatten ∨ p.1 ∈ t₁.internalKeys := hn1'_sub p (List.count_pos_iff.mp (by
              have hrm := removeSlotKeys?_count hrm1' p
              have hc1p := List.count_pos_iff.mpr hp; omega))
            exact absurd hqe (hp_n1.elim (fun h => fun he => hn1o2 p h q hq2 he.symm)
              (fun h => fun he => hi1o2 p.1 h (List.mem_map.mpr ⟨q, hq2, he⟩)))
        · exact hc2''_disj k h2
      have hc12''_ni : ∀ k ∈ (c₁' ++ c₂'').map Prod.fst,
          (BackTree.seq t₁ t₂).KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp1)), rfl⟩)
        · exact hrem_ni p.1 (List.mem_map.mpr ⟨p, (hc_mem p).mp
            (List.mem_append_right _ (hc2'_sub p (hc2''_sub p hp2)).1), rfl⟩)
      have h_n1'_le : ∀ q, c₁'.count q ≤ n₁'.flatten.count q := fun q => by
        have := removeSlotKeys?_count hrm1' q; omega
      have h_n2'_le : ∀ q, c₂''.count q ≤ n₂'.flatten.count q := fun q => by
        have := removeSlotKeys?_count hrm2' q; omega
      have h_s1_ni_n2' : ∀ p ∈ s₁', p ∉ n₂'.flatten := fun p hp hc => by
        have hp_c1' : p ∈ c₁' := List.count_pos_iff.mp (by
          have := hc1'_cnt p; have := List.count_pos_iff.mpr hp; omega)
        have hp_rem : p ∈ remNeed := (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p hp_c1'))
        have hnot_i2 : p.1 ∉ t₂.internalKeys := fun hi =>
          (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)).1 (by simp [BackTree.internalKeys, hi])
        have hp_n2 := (hn2'_sub p hc).elim id (fun hi => absurd hi hnot_i2)
        have hp_s1 : p ∈ s₁ := List.count_pos_iff.mp (by
          have := (hc1'_le p).1; have := List.count_pos_iff.mpr hp; omega)
        exact hni2 p hp_s1 hp_n2
      have h_s2e2_ni_n1' : ∀ p ∈ s₂'' ++ edge₂'', p ∉ n₁'.flatten := fun p hp hc => by
        have hp_c2'' : p ∈ c₂'' := List.count_pos_iff.mp (by
          have := hc2''_cnt p; have := List.count_pos_iff.mpr hp; simp only [List.count_append] at *; omega)
        have hp_rem : p ∈ remNeed := (hc_mem p).mp
          (List.mem_append_right _ (hc2'_sub p (hc2''_sub p hp_c2'')).1)
        have hnot_i1 : p.1 ∉ t₁.internalKeys := fun hi =>
          (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)).1 (by simp [BackTree.internalKeys, hi])
        have hp_n1 := (hn1'_sub p hc).elim id (fun hi => absurd hi hnot_i1)
        have hp_s2e2 : p ∈ s₂ ++ edge₂ := by
          rcases List.mem_append.mp hp with hs | he
          · exact List.mem_append_left _ (List.count_pos_iff.mp (by
              have := (hc2''_le p).1; have := hsp_c2.2.1 p
              have := List.count_pos_iff.mpr hs; dsimp only [s₂'] at *; omega))
          · exact List.mem_append_right _ (List.count_pos_iff.mp (by
              have := hsp_e2''.2.1 p; have := hsp_e2.2.1 p
              have := List.count_pos_iff.mpr he; dsimp only [edge₂'', edge₂'] at *; omega))
        exact hni1 p hp_s2e2 hp_n1
      have ho12' : ∀ p ∈ o₁'.flatten, p ∉ o₂'.flatten := fun p hp1 hp2 =>
        ho12_disj p
          (List.count_pos_iff.mp (by have := (hcnt1 p).2; have := List.count_pos_iff.mpr hp1; omega))
          (List.count_pos_iff.mp (by have := (hcnt2 p).2; have := List.count_pos_iff.mpr hp2; omega))
      have h_ed2''_o1' : ∀ q, edge₂''.count q + s₁'.count q ≤ o₁'.flatten.count q := fun q => by
        have := hsp_e2''.2.1 q; have := h_edge2'_o1' q; dsimp only [edge₂''] at *; omega
      have hplan_tot : BackTreePlan (.seq t₁ t₂) (s₁' ++ edge₂'' ++ s₂'')
          (.seq n₁' n₂') (.seq o₁' o₂') :=
        .seq h1'_plan h2''_plan
          (fun q => by have := hc1'_cnt q; have := hc2''_cnt q; simp only [List.count_append] at *)
          h_ed2''_o1'
          (fun q => h2''_plan.count_le_out q)
          (fun q => by have := h_n1'_le q; have := hc1'_cnt q; omega)
          (fun q => by have := h_n2'_le q; have := hc2''_cnt q; simp only [List.count_append] at *; omega)
          h_s1_ni_n2' h_s2e2_ni_n1' ho12'
      have hw_tot : ∀ k ∈ watch, m₂ k = none ∨ k ∈ (em₁_rest ++ em₂).map Prod.fst := by
        intro k hk
        by_cases hk1 : m₁ k = none
        · rcases hw2_out k (List.mem_append_left _ (List.mem_filter.mpr ⟨hk, by simp [hk1]⟩)) with hn | hin
          · exact Or.inl hn
          · exact Or.inr (by rw [List.mem_map] at hin ⊢; rcases hin with ⟨q, hq, hqe⟩; exact ⟨q, List.mem_append_right _ hq, hqe⟩)
        · rcases hw1_out k (List.mem_append_left _ hk) with hn | hin
          · exact absurd hn hk1
          · right; rw [List.mem_map] at hin; rcases hin with ⟨q, hq, hqe⟩
            have hnot : q.1 ∉ c₂.map Prod.fst := fun hc => by
              rw [List.mem_map] at hc; rcases hc with ⟨p2, hp2, hp2e⟩
              rw [← hp2e] at hqe
              exact hw_nr p2.1 (hqe ▸ hk) (List.mem_map.mpr ⟨p2, (hc_mem p2).mp (List.mem_append_right _ hp2), rfl⟩)
            exact List.mem_map.mpr ⟨q, List.mem_append_left _ (hem1r_keep q hq hnot), hqe⟩
      have hcnt_tot : ∀ q, (c₁' ++ c₂'').count q ≤ remNeed.count q ∧
          (remNeed.count q - (c₁' ++ c₂'').count q) + (BackKeyTree.seq o₁' o₂').flatten.count q +
            (em₁_rest ++ em₂).count q = (BackKeyTree.seq o₁ o₂).flatten.count q := fun q => by
        have hcc := hc_cnt q; have ha1 := hcnt1 q; have ha2 := hcnt2 q; have ht1 := hcnt_tr1 q
        simp only [BackKeyTree.flatten, List.count_append] at *; omega
      have hms_tot : ∀ p ∈ remNeed, p ∉ c₁' ++ c₂'' → (m₂ p.1).isSome = true := fun p hp hnot => by
        rcases List.mem_append.mp ((hc_mem p).mpr hp) with hp1 | hp2
        · exact (hext₂).isSome (hc1'_ms p hp1 (fun hc => hnot (List.mem_append_left _ hc)))
        · by_cases h2 : p ∈ c₂'
          · exact hc2''_ms p h2 (fun hc => hnot (List.mem_append_right _ hc))
          · exact (hext₂).isSome (Option.isSome_iff_ne_none.mpr fun hn => h2 (hc2'_none p hp2 hn))
      have hfin_tot : extEdge = [] → (d₁' && d₂') = true ∧ c₁' ++ c₂'' = [] ∧
          (BackKeyTree.seq o₁' o₂').flatten = [] := by
        intro hnil; subst hnil
        have he1_nil : ext₁ = [] := list_eq_nil_of_count_zero ext₁ fun q => by have := hext_cnt q; simp at this; omega
        have he2_nil : ext₂ = [] := list_eq_nil_of_count_zero ext₂ fun q => by have := hext_cnt q; simp at this; omega
        obtain ⟨hd1, hc1'_nil, ho1'_nil⟩ := hfin1 he1_nil
        have he2'_0 : ∀ q, edge₂'.count q = 0 := fun q => by
          have := h_edge2'_o1' q; rw [ho1'_nil, List.count_nil] at this; omega
        have he2''_0 : ∀ q, ext₂'.count q = 0 := fun q => by
          have h1 := hsp_e2.2.2.1 q; dsimp only [ext₂', edge_ext₂'] at *; rw [he2_nil, List.count_nil] at h1; omega
        have hex_2' : edge₂' ++ ext₂' = [] := by
          rw [list_eq_nil_of_count_zero edge₂' he2'_0, list_eq_nil_of_count_zero ext₂' he2''_0]; rfl
        obtain ⟨hd2, hc2''_nil, ho2'_nil⟩ := hfin2 hex_2'
        exact ⟨by simp [hd1, hd2], by simp [hc1'_nil, hc2''_nil], by simp [BackKeyTree.flatten, ho1'_nil, ho2'_nil]⟩
      have hn1o2' : ∀ p ∈ n₁'.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1 := fun p hp q hq heq =>
        (hn1'_sub p hp).elim (fun h => hn1o2 p h q hq heq)
          (fun hi => hi1o2 p.1 hi (List.mem_map.mpr ⟨q, hq, heq.symm⟩))
      have hs2_1 : ∀ q, s₂.count q ≤ 1 := fun q => by have := hc2_cnt q; have := hc2_le1 q; omega
      have hunblock_tot := seq_unblocked_tot (ctx := ctx) hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hext_cnt hs2_1
        (fun q => by have := hsp_c2.2.1 q; dsimp only [s₂'] at *; exact this)
        (fun q => by have := hsp_e2.2.1 q; dsimp only [edge₂', edge_ext₂'] at *; exact this)
        (fun q => by have := hsp_e2.2.2.1 q; dsimp only [ext₂', edge_ext₂'] at *; exact this)
        (fun q => by have := (hcnt1 q).2; omega)
        (fun q => by have := (hcnt2 q).2; omega)
        h_edge2'_o1' (fun h => (hfin_tot h).2.2) hunblock1 hunblock2
      have hunblock_pres_pred := seq_unblocked_pres (ctx := ctx) hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
        hs2_1
        (fun q => by have := hsp_c2.2.1 q; dsimp only [s₂'] at *; exact this)
        (fun q => by have := hsp_e2.2.1 q; dsimp only [edge₂', edge_ext₂'] at *; exact this)
        (fun q => by have := hsp_e2''.2.1 q; dsimp only [edge₂''] at *; exact this)
        (fun q => by have := (hcnt1 q).2; omega)
        (fun q => by have := (hcnt2 q).2; omega)
        (fun q => by simp only [List.count_append])
        h_ed2''_o1' (fun q => h2''_plan.count_le_out q)
        h_s1_ni_n2' h_s2e2_ni_n1' ho12' hunblock1_pres hunblock2_pres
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
      have hquiesc_seq : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
          (t₁.seq t₂).UnfiredHasRem m_unf r_unf (.seq n₁ n₂) (.seq o₁ o₂) →
          (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
          (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
          BackTreeUnblockedOut (.seq t₁ t₂) remSelf (.seq n₁ n₂) (.seq o₁ o₂) blocked₀ readyOut →
          ∀ q ∈ readyOut, (em₁_rest ++ em₂).count q = 0 := by
        intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
        unfold BackTree.UnfiredHasRem at hunf
        rcases hunf with ⟨ho, _⟩ | ⟨hunf1_u, hunf2_u⟩
        · intro q _
          simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
          have ht1 := hcnt_tr1 q; have ha1 := (hcnt1 q).2; have ha2 := (hcnt2 q).2
          rw [ho.1, List.count_nil] at ha1; rw [ho.2, List.count_nil] at ha2
          simp only [List.count_append]; omega
        · have hem_le_sum : ∀ q, (em₁_rest ++ em₂).count q ≤ em₁.count q + em₂.count q := fun q => by
            have := (hcnt_tr1 q).2; simp only [List.count_append]; omega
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
                have := hem1_ed p ((hc2_drop_edge2 p hp).resolve_left hnc); have := List.count_pos_iff.mpr hq; omega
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
              t₀ = .seq t₁ t₂ → rs = remSelf → nt₀ = .seq n₁ n₂ → ot₀ = .seq o₁ o₂ →
              ∀ q ∈ ro, em₁.count q = 0 ∧ em₂.count q = 0 := by
            intro t₀ rs nt₀ ot₀ b₀ ro hu
            induction hu with
            | nil => intro _ _ _ _ _ _ hq; cases hq
            | empty_blocked =>
              intro hr_nil ht hrs hnt hot q _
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
              have hem1_all : ∀ r, em₁.count r = 0 := fun r =>
                if hr : r ∈ o₁.flatten then hem1_tot [] o₁.flatten hr1_c1 .empty_blocked r hr
                else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                  have := (hcnt1 r).2; have := List.count_pos_iff.mpr hm; omega))
              have hem2_all : ∀ r, em₂.count r = 0 := fun r =>
                if hr : r ∈ o₂.flatten then hem2_tot [] o₂.flatten (fun r _ => hem1_all r) hr2_c2 .empty_blocked r hr
                else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                  have := (hcnt2 r).2; have := List.count_pos_iff.mpr hm; omega))
              exact ⟨hem1_all q, hem2_all q⟩
            | mono_ready hs _ ih_u => exact fun hrb ht hrs hnt hot q hq => ih_u hrb ht hrs hnt hot q (hs q hq)
            | append _ _ il ir =>
              exact fun hrb ht hrs hnt hot q hq =>
                (List.mem_append.mp hq).elim (il hrb ht hrs hnt hot q) (ir hrb ht hrs hnt hot q)
            | @seq_left _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ b₁ _ hrem' hs1' hs2' hni2' hni1' _ h1 =>
              intro hrb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
                hrem' hs1' hs2' hni2' hni1'
              have hr1_sub : ∀ p ∈ r_unf.filter (n₁.flatten.contains ·), p ∈ c₁ ∨ p ∈ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc1_of_n1 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr hb
              have hem1_q := hem1_tot b₁ _ hr1_sub (h1.congr_remSelf fun r => (hcm r).1) q hq
              have hem2_q : em₂.count q = 0 := List.count_eq_zero.mpr fun hm => ho12_disj q (h1.sub_out q hq)
                (List.count_pos_iff.mp (by have := (hcnt2 q).2; have := List.count_pos_iff.mpr hm; omega))
              exact ⟨hem1_q, hem2_q⟩
            | @seq_right _ _ _ s₁₀ edge₂₀ s₂₀ _ _ _ _ b₁ _ hrem' hs1' hs2' hni2' hni1' _ h1 h2 =>
              intro hrb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              have hcm := seq_split_unique hrem_eq hs1_o1 hs2_o2 hn1_le hn2_le hni2 hni1 ho12_disj
                hrem' hs1' hs2' hni2' hni1'
              have hr1_sub : ∀ p ∈ r_unf.filter (n₁.flatten.contains ·), p ∈ c₁ ∨ p ∈ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc1_of_n1 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr hb
              have hem1_ed2 : ∀ r ∈ edge₂, em₁.count r = 0 := fun r hr =>
                hem1_tot b₁ _ hr1_sub (h1.congr_remSelf fun r => (hcm r).1) r
                  (List.count_pos_iff.mp (by rw [(hcm r).2.1]; exact List.count_pos_iff.mpr hr))
              have hr2_sub : ∀ p ∈ r_unf.filter (n₂.flatten.contains ·), p ∈ c₂ ∨ p ∈ b₁ := fun p hp => by
                have hpf := List.mem_filter.mp hp
                rcases hrb p hpf.1 with hm | hb
                · exact Or.inl (hc2_of_n2 p hm (List.contains_iff_mem.mp hpf.2))
                · exact Or.inr hb
              have hem2_q := hem2_tot b₁ _ hem1_ed2 hr2_sub (h2.congr_remSelf fun r => (hcm r).2.2) q hq
              have hem1_q : em₁.count q = 0 := List.count_eq_zero.mpr fun hm => ho12_disj q
                (List.count_pos_iff.mp (by have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega)) (h2.sub_out q hq)
              exact ⟨hem1_q, hem2_q⟩
            | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
            | postWrapTrue _ | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _ =>
              intro _ ht; cases ht
          exact fun q hq => by have := hgen hu hr_sub rfl rfl rfl rfl q hq; have := hem_le_sum q; omega
      imodintro
      iexists m₂
      isplitr [HΨ]
      · iexists (.seq n₁' n₂'), (.seq o₁' o₂'), (d₁' && d₂'), ext_tot,
          (em₁_rest ++ em₂), (c₁' ++ c₂''), (s₁' ++ edge₂'' ++ s₂''), (ext₁' ++ ext₂'')
        isplitr
        · ipureintro
          refine ⟨hext₁.trans hext₂, hF2_out.1, hw_tot, hc12''_disj, hc12''_ni, hc12''_nd,
            (fun p hp => ?_), hms_tot, (fun hc => by cases hc), (fun q hq => ?_), hcnt_tot,
            hext_tot_rm, hplan_tot,
            (fun q => by
              have := hc1'_cnt q; have := hc2''_cnt q
              dsimp only [edge₂'', ext₂''] at *; simp only [List.count_append] at *; omega),
            (fun q => ⟨by have := (hc1'_le q).1; have := (hc2''_le q).1; have := hsp_c2.2.1 q
                          have := hsp_e2''.2.1 q; have := hsp_e2.2.1 q; have := hrem_eq q
                          dsimp only [edge₂'', s₂', edge₂'] at *; simp only [List.count_append] at *; omega,
                        by have := (hc1'_le q).2; have := hsp_e2''.2.2.1 q; have := hsp_e2.2.2.1 q; have := hext_cnt q
                           dsimp only [ext₂'', ext₂', edge_ext₂'] at *; simp only [List.count_append] at *; omega⟩),
            hfin_tot,
            (fun p hp => by
              simp only [BackKeyTree.flatten, List.mem_append, BackTree.internalKeys] at hp ⊢
              rcases hp with h1 | h2
              · rcases hn1'_sub p h1 with hn1 | hi1
                · exact Or.inl (Or.inl hn1)
                · exact Or.inr (Or.inl hi1)
              · rcases hn2'_sub p h2 with hn2 | hi2
                · exact Or.inl (Or.inr hn2)
                · exact Or.inr (Or.inr hi2)),
            (fun p hp => by
              simp only [BackKeyTree.flatten, BackTree.internalKeys, List.mem_append, List.count_append] at hp ⊢
              have h1 := hn1'_cnt p (fun h => hp (Or.inl h))
              have h2 := hn2'_cnt p (fun h => hp (Or.inr h))
              omega),
            hunblock_tot, hunblock_pres_pred, hbypass_tot, hbypass_raw_tot, ⟨hnoempty₁, hnoempty₂⟩,
            SlotMapAllFired.append_iff.mpr ⟨hext₂.allFired hzero₁, hzero₂⟩,
            Or.inr ⟨hunf₁.mono (fun _ h => hext₂.isSome h) fun p hp => List.mem_append_left _ hp,
              hunf₂.mono (fun _ h => h) fun p hp => List.mem_append_right _ hp⟩,
            hquiesc_seq⟩
          · rcases List.mem_append.mp hp with h1 | h2
            · exact (hc_mem p).mp (List.mem_append_left _ (hc1'_sub p h1))
            · exact (hc_mem p).mp (List.mem_append_right _ (hc2'_sub p (hc2''_sub p h2)).1)
          · simp only [BackTree.allOutKeys, List.mem_append] at hq ⊢
            rcases hq with h1 | h2
            · exact Or.inl (hem1_sub q (hem1r_sub q h1))
            · exact Or.inr (hem2_sub q h2)
        isplitl [H1'_m2 H2']
        · have hext_tot_12 : SlotMapExtends m_in m₂ := hext₁.trans hext₂
          iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m₂ t₁ t₂
              (.seq n₁' n₂') (.seq o₁' o₂') (d₁' && d₂'))
          iexists n₁', n₂', o₁', o₂', d₁', d₂'
          isplitr
          · ipureintro
            exact ⟨rfl, rfl, rfl,
              (fun k hk hm => h12_guard k hk (by
                cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_12 k v hm0] at hm; cases hm)),
              (fun k hk hm => h21_guard k hk (by
                cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_12 k v hm0] at hm; cases hm)),
              (fun b hb => (h12_bp b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext_tot_12.to_on hd)
                (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (by
                  cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_12 k v hm0] at hm; cases hm))))),
              (fun b hb => (h21_bp b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext_tot_12.to_on hd)
                (fun h => h.imp id (fun h => h.imp id (fun hk k hkb hm => hk k hkb (by
                  cases hm0 : m_in k with | none => rfl | some v => rw [hext_tot_12 k v hm0] at hm; cases hm))))),
              hn1o2', hi1o2⟩
          iframe H1'_m2 H2'
        isplitl [Hpool₂]; · iexact Hpool₂
        isplitl [He1'_m2 He2'']
        · iapply hext_tot_eq.mpr
          iapply (WireSlotBag_append env ctx bridge L γt slotRes e₁' e₂'' m₂).mpr
          iframe He1'_m2 He2''
        · iapply (WireSlotBag_append env ctx bridge L γt slotRes em₁_rest em₂ m₂).mpr
          iframe Hem1r_m2 Hem2
      · iexact HΨ
    · icases (BackTreeRun_done_noEmptyUnconvPre env ctx bridge L γt slotRes MSpecs
          (.seq t₁ t₂) m_in need unemOut) $$ Hrun with ⟨%hnoempty_done, Hrun⟩
      icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
          (.seq t₁ t₂) m_in need unemOut) $$ Hrun with ⟨%⟨hn_nil, ho_nil, hall, hov, hidem⟩, Hrun'⟩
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
            (fun b hb => Or.inl (by
              have hsub := (BackTree.seq t₁ t₂).rawOwnedBypasses_done_sub (List.mem_append_left _ hb)
              exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩)),
            hnoempty_done, (fun _ hk => hall _ ((BackTree.seq t₁ t₂).zeroInFiredKeys_sub_doneFiredKeys hk)),
            BackTree.UnfiredHasRem.of_done ho_nil hall,
            (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
        isplitl [Hrun']; · iexact Hrun'
        isplitl [Hpool]; · iexact Hpool
        isplitl [Hext]; · iexact Hext
        simp [WireSlotBag_nil]; itrivial
      · iexact HΨ

theorem BackTree_exec_step_postWrap (t : BackTree ctx GF)
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy))
    (postOverwrite postInternal : List BackSlotKey)
    (ih : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs
      (.postWrap t post postOldOut postNewOut postOverwrite postInternal) := by
  intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
  iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
      hrem_n, hplan, hcnt_re, hext_nao, hbypass⟩
    Hrun Hpool Hext Hwp
  cases done
  · icases (BackTreeRun_postWrap_false env ctx bridge L γt slotRes MSpecs m_in
        t post postOldOut postNewOut postOverwrite postInternal need unemOut) $$ Hrun with
      ⟨%postConv, %n_t, %o_ext, %o_t, %d_t,
        %⟨hn, ho, hlen, hne_po, hnd_o, hov, h_o_ni, h_o_nn, h_n_ni, h_n_nn, h_o_ao, h_ov_cnt,
          h_o_le_ao, h_n_le_o, hno_coll, hf, ht, hno_post, hno_done, hpost_ok⟩, Hconv, Ht⟩
    subst hn; subst ho
    obtain ⟨ao_rest, hao_rm⟩ := removeSlotKeys?_of_count_le postOldOut t.allOutKeys h_o_le_ao
    have hao_eq : (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).allOutKeys =
        ao_rest ++ postNewOut := by
      simp [BackTree.allOutKeys, hao_rm]
    have hF1_nw : ∀ k ∈ F, k ∉ t.writtenKeys := fun k hk hc =>
      hF_nw k hk (by simp [BackTree.writtenKeys, hc])
    have hni_t_of : ∀ {k}, (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).KeyNonInterf k →
        t.KeyNonInterf k := fun hni => by
      refine ⟨fun h1 => hni.1 (by simp [BackTree.internalKeys, h1]), fun h2 => ?_⟩
      have hao := hni.2 h2
      rw [hao_eq, List.map_append, List.mem_append] at hao
      rcases hao with h1 | h2'
      · rw [List.mem_map] at h1 ⊢; rcases h1 with ⟨q, hq, hqe⟩
        exact ⟨q, (removeSlotKeys?_sublist hao_rm).mem hq, hqe⟩
      · rw [List.mem_map] at h2'; rcases h2' with ⟨p, hp, rfl⟩
        exact (h_n_ni p hp).2.1 h2
    have hw1_ni : ∀ k ∈ watch, t.KeyNonInterf k := fun k hk => hni_t_of (hw_ni k hk)
    have hrem1_ni : ∀ k ∈ remNeed.map Prod.fst, t.KeyNonInterf k := fun k hk => hni_t_of (hrem_ni k hk)
    have hrem1_out : ∀ p ∈ remNeed, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq => by
      have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hp
        simp only [BackKeyTree.flatten] at *; omega)
      have hq_not_old : q ∉ postOldOut := fun hqm =>
        h_o_nn q hqm (heq ▸ List.mem_map.mpr ⟨p, hp_nt, rfl⟩)
      have hq_ao : q ∈ ao_rest := removeSlotKeys?_mem_of_not_mem postOldOut t.allOutKeys ao_rest hao_rm hq hq_not_old
      exact hrem_out p hp q (by rw [hao_eq]; exact List.mem_append_left _ hq_ao) heq
    have hrem_no_old : ∀ p ∈ postOldOut, p ∉ remNeed := fun p hp hm => by
      have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hm
        simp only [BackKeyTree.flatten] at *; omega)
      exact h_o_nn p hp (List.mem_map.mpr ⟨p, hp_nt, rfl⟩)
    have hrem_no_new : ∀ p ∈ postNewOut, p.1 ∉ remNeed.map Prod.fst := fun p hp hm => by
      rw [List.mem_map] at hm; rcases hm with ⟨r, hr, hre⟩
      have hr_nt : r ∈ n_t.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrem_n r; have := List.count_pos_iff.mpr hr
        simp only [BackKeyTree.flatten] at *; omega)
      exact h_n_nn p hp (hre ▸ List.mem_map.mpr ⟨r, hr_nt, rfl⟩)
    cases postConv
    · cases hplan with
      | postWrapFalse _ _ _ _ _ hp_t hno_self h_o_le_ot ho_cnt_eq =>
      obtain ⟨h_o_disj, h_n_disj_in, h_o_le_ot', h_ot_le_ao, h_o_cnt', hbp_g⟩ := hf rfl
      irevert Hconv; simp only [Bool.false_eq_true, ↓reduceIte]; iintro #Hconv
      let F_t := F ++ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else [])
      have hFt_disj : SlotMapDisjoint m_in F_t := SlotMapDisjoint.append_iff.mpr ⟨hF_disj, h_n_disj_in⟩
      have hFt_nw : ∀ k ∈ F_t, k ∉ t.writtenKeys := fun k hk hc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hF1_nw k h1 hc
        · split at h2
          · rename_i he
            rw [List.mem_map] at h2; rcases h2 with ⟨p, hp, rfl⟩
            exact (h_n_ni p hp).2.2 he hc
          · cases h2
      let watch_t := watch ++ postOldOut.map Prod.fst
      have hwt_disj : SlotMapDisjoint m_in watch_t := SlotMapDisjoint.append_iff.mpr ⟨hw_disj, h_o_disj⟩
      have hwt_ni : ∀ k ∈ watch_t, t.KeyNonInterf k := fun k hk => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hw1_ni k h1
        · rw [List.mem_map] at h2; rcases h2 with ⟨p, hp, rfl⟩
          exact ⟨fun ha => h_o_ni p hp (List.mem_append_left _ ha),
            fun _ => List.mem_map.mpr ⟨p, List.count_pos_iff.mp
              (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (h_o_le_ao p)), rfl⟩⟩
      have hwt_nr : ∀ k ∈ watch_t, k ∉ remNeed.map Prod.fst := fun k hk hkc => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hw_nr k h1 hkc
        · rw [List.mem_map] at h2 hkc; rcases h2 with ⟨p, hp, rfl⟩; rcases hkc with ⟨r, hr, hre⟩
          have hr_nt : r ∈ n_t.flatten := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hrem_n r; have := List.count_pos_iff.mpr hr
            simp only [BackKeyTree.flatten] at *; omega)
          exact h_o_nn p hp (hre ▸ List.mem_map.mpr ⟨r, hr_nt, rfl⟩)
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t m_in n_t o_t d_t) $$ Ht with
        ⟨%⟨ho_t_nil_of_dt, hres_t_unf⟩, Ht⟩
      have hext_t_nao : ∀ p ∈ extEdge, p ∉ o_t.flatten := fun p hp ho => by
        have hp_rem : p ∈ remNeed := List.count_pos_iff.mp (by have := hcnt_re p; have := List.count_pos_iff.mpr hp; omega)
        have hpo_0 : postOldOut.count p = 0 := List.count_eq_zero.mpr fun hm => hrem_no_old p hm hp_rem
        exact hext_nao p hp (by
          simp only [BackKeyTree.flatten]
          exact List.count_pos_iff.mp (by have := h_o_cnt' p; have := List.count_pos_iff.mpr ho; omega))
      irevert Hwp
      dsimp only [BackTree.fn]
      rw [_root_.Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp
      icases (ih m_in n_t o_t d_t extNeed remNeed remSelf extEdge F_t watch_t TermPost'
          (fun m₁ => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (post m₁) Ψ)) $$
          [] Ht Hpool Hext Hwp with Hres
      · ipureintro; exact ⟨hFt_disj, hFt_nw, hwt_disj, hwt_ni, hwt_nr, hrem_disj, hrem1_ni, hrem_nd,
          hrem1_out, hrem_n, hp_t, hcnt_re, hext_t_nao, hbypass⟩
      imod Hres with ⟨%m₁, ⟨%need_t', %unem_t', %d_t', %extNeed_t', %em_t', %rem_t', %remSelf', %extEdge',
          %⟨hext1, hF_out1, hw1_out, hrem_t'_disj, hrem_t'_ni, hrem_t'_nd, hrem_t'_sub, hrem_t'_ms, _,
            hem'_sub, hcnt1, hrm1', hp_t', hcnt1_re, hle1_re, hfin_t', hn1'_sub, hn1'_cnt,
            hunblock_t, hunblock_t_pres, hbypass_m1, hbypass_raw_m1, hnoempty_t, hzero_t, hunf_t, hq_t⟩,
          Ht', Hpool', Hext_t', Hem_t'⟩, Hwp_post⟩
      rw [SlotMapDisjoint.append_iff] at hF_out1
      let rawPostKeys := ((BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).rawOwnedBypasses.flatMap
        BypassSig.guardKeys)
      have hraw_post_no : ∀ k ∈ rawPostKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst := fun k hk hc => by
        rw [List.mem_flatMap] at hk; rcases hk with ⟨b, hbf, hkb⟩
        simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hbf
        have hall := List.all_eq_true.mp hbf.2 k hkb
        have hcin : k ∈ postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst := by
          simp only [List.mem_append] at hc ⊢
          rcases hc with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inr h3
        exact absurd hcin (by simpa using hall)
      have hunem_le_ao : ∀ q, unem_t'.flatten.count q ≤ t.allOutKeys.count q := fun q => by
        have := (hcnt1 q).2; have := (hcnt1 q).1; have := h_ot_le_ao q; omega
      have hem_le_ao : ∀ q, em_t'.count q ≤ t.allOutKeys.count q := fun q => by
        have := (hcnt1 q).2; have := (hcnt1 q).1; have := h_ot_le_ao q; omega
      have hrem'_ni_wrap : ∀ k ∈ rem_t'.map Prod.fst,
          (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_ni p.1 (List.mem_map.mpr ⟨p, hrem_t'_sub p hp, rfl⟩)
      cases hrm_em : removeSlotKeys? postOldOut em_t' with
      | some em_rest =>
        icases (WireSlotBag_removeSlotKeys?_iff env ctx bridge L γt slotRes m₁ hrm_em).1 $$ Hem_t' with
          ⟨Hold, Hem_rest⟩
        ihave %hpost_ready := WireSlotBag_to_hasKeys $$ Hold
        let F_post := F ++ (watch.filter fun k => (m₁ k).isNone && !(postNewOut.map Prod.fst).contains k) ++
          rem_t'.map Prod.fst ++
          (((t.bypassReqs.filter fun b => !bypassDoneBool m_in b).flatMap BypassSig.guardKeys) ++
            rawPostKeys).filter fun k => (m₁ k).isNone
        have hFp_disj : SlotMapDisjoint m₁ F_post := SlotMapDisjoint.append_iff.mpr
          ⟨SlotMapDisjoint.append_iff.mpr ⟨SlotMapDisjoint.append_iff.mpr ⟨hF_out1.1,
            fun k hk => Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hk).2).1⟩,
            hrem_t'_disj⟩,
            fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
        have hFp_ni : ∀ k ∈ F_post, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst := fun k hk hc => by
          simp only [F_post, List.mem_append] at hk
          rcases hk with ((h1 | h2) | h3) | h4
          · apply hF_nw k h1
            simp only [BackTree.writtenKeys, List.mem_append] at hc ⊢
            rcases hc with (ha | hb) | hc'
            · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
            · exact Or.inl (Or.inl (Or.inr hb))
            · exact Or.inr hc'
          · have h2f := List.mem_filter.mp h2
            have h2_nnew : !(postNewOut.map Prod.fst).contains k = true := (Bool.and_eq_true _ _ |>.mp h2f.2).2
            simp only [List.mem_append] at hc
            rcases hc with (ha | hb) | hc'
            · exact (hw_ni k h2f.1).1 (by simp only [BackTree.internalKeys, List.mem_append]; exact Or.inl (Or.inr ha))
            · have hk_old := hov k hb
              exact (hw_ni k h2f.1).1 (by simp only [BackTree.internalKeys, List.mem_append, List.mem_filter]; exact Or.inr ⟨hk_old, h2_nnew⟩)
            · have hk_c : (postNewOut.map Prod.fst).contains k = true := List.contains_iff_mem.mpr hc'
              rw [hk_c] at h2_nnew; cases h2_nnew
          · rw [List.mem_map] at h3; rcases h3 with ⟨p, hp, rfl⟩
            have hp_rem := hrem_t'_sub p hp
            simp only [List.mem_append] at hc
            rcases hc with (ha | hb) | hc'
            · exact (hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)).1 (by simp [BackTree.internalKeys, ha])
            · have hk_old := hov p.1 hb
              rw [List.mem_map] at hk_old; rcases hk_old with ⟨r, hr, hre⟩
              have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
                have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hp_rem
                simp only [BackKeyTree.flatten] at *; omega)
              exact h_o_nn r hr (hre ▸ List.mem_map.mpr ⟨p, hp_nt, rfl⟩)
            · rw [List.mem_map] at hc'; rcases hc' with ⟨r, hr, hre⟩
              exact hrem_no_new r hr (hre ▸ List.mem_map.mpr ⟨p, hp_rem, rfl⟩)
          · rcases List.mem_append.mp (List.mem_filter.mp h4).1 with hbp | hraw
            · rcases List.mem_flatMap.mp hbp with ⟨b, hbf, hkb⟩
              have hbfm := List.mem_filter.mp hbf
              have hnot_done : ¬ b.DoneAt m_in := fun hd => by
                rw [(bypassDoneBool_eq_true_iff m_in b).mpr hd] at hbfm; simp at hbfm
              exact (hbp_g b hbfm.1).resolve_left hnot_done k hkb hc
            · exact hraw_post_no k hraw hc
        obtain ⟨m₂, hp2, hext2, hFp_out, hsame_t, hpost_idem, hpost_ov⟩ :=
          hpost_ok m₁ F_post hFp_disj hF_out1.2 hFp_ni hpost_ready
        simp only [F_post, SlotMapDisjoint.append_iff] at hFp_out
        have hext_tot : SlotMapExtends m_in m₂ := fun k v hm => by
          have hnov : k ∉ postOverwrite := fun hc => by
            have hk_old := hov k hc
            rw [h_o_disj k hk_old] at hm; cases hm
          rw [hext2 k hnov]; exact hext1 k v hm
        have hw_out : ∀ k ∈ watch, m₂ k = none ∨ k ∈ (em_rest ++ postNewOut).map Prod.fst := fun k hk => by
          by_cases hkn : (postNewOut.map Prod.fst).contains k = true
          · exact Or.inr (List.mem_map.mpr (by
              rw [List.contains_iff_mem, List.mem_map] at hkn; rcases hkn with ⟨q, hq, rfl⟩
              exact ⟨q, List.mem_append_right _ hq, rfl⟩))
          · cases hm1 : m₁ k with
            | none =>
              exact Or.inl (hFp_out.1.1.2 k (List.mem_filter.mpr ⟨hk,
                Bool.and_eq_true _ _ |>.mpr ⟨by simp [hm1], by rw [Bool.eq_false_iff.mpr hkn]; rfl⟩⟩))
            | some v =>
              rcases hw1_out k (List.mem_append_left _ hk) with hn1 | hin1
              · rw [hn1] at hm1; cases hm1
              · rw [List.mem_map] at hin1; rcases hin1 with ⟨q, hq, hqe⟩
                have hq_not_old : q ∉ postOldOut := fun hqo =>
                  (hw_ni q.1 (hqe ▸ hk)).1 (by
                    simp only [BackTree.internalKeys, List.mem_append, List.mem_filter]
                    exact Or.inr ⟨List.mem_map.mpr ⟨q, hqo, rfl⟩, by
                      simp only [Bool.not_eq_true']
                      exact Bool.eq_false_iff.mpr fun hc => hkn (hqe ▸ hc)⟩)
                have hq_rest : q ∈ em_rest :=
                  removeSlotKeys?_mem_of_not_mem postOldOut em_t' em_rest hrm_em hq hq_not_old
                exact Or.inr (List.mem_map.mpr ⟨q, List.mem_append_left _ hq_rest, hqe⟩)
        have hext_no_ov : ∀ p ∈ extNeed_t', p.1 ∉ postOverwrite := fun p hp hc => by
          have hk_old := hov p.1 hc
          rw [List.mem_map] at hk_old; rcases hk_old with ⟨r, hr, hre⟩
          have hp_nt : p ∈ need_t'.flatten := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hrm1' p; have := List.count_pos_iff.mpr hp; omega)
          rcases hn1'_sub p hp_nt with hnt | hi
          · exact h_o_nn r hr (hre ▸ List.mem_map.mpr ⟨p, hnt, rfl⟩)
          · exact h_o_ni r hr (List.mem_append_left _ (hre ▸ hi))
        have hem_rest_no_ov : ∀ p ∈ em_rest, p.1 ∉ postOverwrite := fun p hp hc => by
          have hk_old := hov p.1 hc
          rw [List.mem_map] at hk_old; rcases hk_old with ⟨r, hr, hre⟩
          have hp_em : p ∈ em_t' := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hrm_em p; have := List.count_pos_iff.mpr hp; omega)
          have heq_pr : p = r := (h_o_ao r hr p (hem'_sub p hp_em) hre).symm
          subst heq_pr
          have h1 := h_ov_cnt p.1 hc p hr rfl
          have h2 := removeSlotKeys?_count hrm_em p
          have h3 := hem_le_ao p
          have h4 := List.count_pos_iff.mpr hp
          have h5 := List.count_pos_iff.mpr hr
          omega
        have hbp_done_nov : ∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ postOverwrite := fun b hb k hk hc => by
          rcases hbp_g b hb with hdone | hng
          · have his := BypassSig.doneAt_doneKeys_isSome hdone k hk
            rw [h_o_disj k (hov k hc)] at his; cases his
          · exact hng k (by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk ⊢; exact Or.inl hk)
              (List.mem_append_left _ (List.mem_append_right _ hc))
        have hbypass_m2 : ∀ b ∈ t.bypassReqs, BypassReady m₂ b := fun b hb =>
          if hdone : bypassDoneBool m_in b = true then
            have hd_m1 := BypassSig.doneAt_of_extendsOn hext1.to_on ((bypassDoneBool_eq_true_iff m_in b).mp hdone)
            Or.inl (BypassSig.doneAt_of_extendsOn
              (fun k hk v hv => hext2 k (hbp_done_nov b hb k hk) v hv) hd_m1)
          else
            have hbf : b ∈ t.bypassReqs.filter (fun b => !bypassDoneBool m_in b) :=
              List.mem_filter.mpr ⟨hb, by simp [Bool.eq_false_iff.mpr hdone]⟩
            have hng : ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst :=
              (hbp_g b hb).resolve_left fun hd => hdone ((bypassDoneBool_eq_true_iff m_in b).mpr hd)
            bypassReady_of_extends_except_pair (ctx := ctx) hext2
              (fun k hk hc => hng k hk (List.mem_append_left _ (List.mem_append_right _ hc)))
              (fun k hk => by
                cases hm : m₁ k with
                | none =>
                  simp [hFp_out.2 k (List.mem_filter.mpr
                    ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hbf, hk⟩), by simp [hm]⟩)]
                | some v =>
                  have hnov : k ∉ postOverwrite := fun hc =>
                    hng k hk (List.mem_append_left _ (List.mem_append_right _ hc))
                  simp [hext2 k hnov v hm])
              (hbypass_m1 b hb)
        have hbypass_raw_m2 :
            ∀ b ∈ (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).rawOwnedBypasses,
              BypassReady m₂ b := fun b hb => by
          have hb_t : b ∈ t.rawOwnedBypasses := by
            simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb; exact hb.1
          exact bypassReady_of_extends_except_pair (ctx := ctx) hext2
            (fun k hk hc => hraw_post_no k (List.mem_flatMap.mpr ⟨b, hb, hk⟩)
              (List.mem_append_left _ (List.mem_append_right _ hc)))
            (fun k hk => by
              cases hm : m₁ k with
              | none =>
                simp [hFp_out.2 k (List.mem_filter.mpr
                  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, hk⟩), by simp [hm]⟩)]
              | some v =>
                have hnov : k ∉ postOverwrite := fun hc =>
                  hraw_post_no k (List.mem_flatMap.mpr ⟨b, hb, hk⟩)
                    (List.mem_append_left _ (List.mem_append_right _ hc))
                simp [hext2 k hnov v hm])
            (hbypass_raw_m1 b hb_t)
        have hnone_m2 : ∀ k, m₂ k = none → m₁ k = none := fun k hm2 => by
          by_cases hkov : k ∈ postOverwrite
          · obtain ⟨_, _, _, _, hmq⟩ := hpost_ov k hkov; rw [hmq] at hm2; cases hm2
          · cases hm1 : m₁ k with
            | none => rfl
            | some v => rw [hext2 k hkov v hm1] at hm2; cases hm2
        have h_tr_wand : ⊢ (BackTreeRun env ctx bridge L γt slotRes MSpecs m₁ t need_t' unem_t' d_t' -∗
            BackTreeRun env ctx bridge L γt slotRes MSpecs m₂ t need_t' unem_t' d_t') :=
          BI.entails_wand (BackTreeRun_extends_except env ctx bridge L γt slotRes MSpecs t
            (over := postOverwrite) hext2 hnone_m2 hsame_t
            (fun k hk hc => by
              have hko := hov k hc
              rw [List.mem_map] at hko; rcases hko with ⟨p, hp, hpe⟩
              exact h_o_ni p hp (List.mem_append_right _ (hpe ▸ hk)))
            (fun p hp hp_ov => by
              obtain ⟨q, hq, hqp, a, hmq⟩ := hpost_ov p.1 hp_ov
              exact ⟨by simp [hmq], hno_coll p hp q hq hp_ov hqp.symm m₂ ⟨a, hqp ▸ hmq⟩⟩)
            (fun b hb k hk => Or.inl (hbp_done_nov b hb k hk))
            (fun b hb p hp hp_ov => absurd hp_ov
              (hbp_done_nov b hb p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))))
            need_t' unem_t' d_t')
        ihave Ht_m2 := h_tr_wand $$ Ht'
        ihave Hext_m2 := WireSlotBag_extends_except env ctx bridge L γt slotRes extNeed_t' hext_no_ov hext2 $$ Hext_t'
        ihave Hem_rest_m2 := WireSlotBag_extends_except env ctx bridge L γt slotRes em_rest hem_rest_no_ov hext2 $$ Hem_rest
        ihave Hnew := Hconv $$ %m₁ %m₂ [] Hold
        · ipureintro; exact ⟨hp2, hext2, hF_out1.2, hpost_ready⟩
        ihave Hem_tot := (WireSlotBag_append env ctx bridge L γt slotRes em_rest postNewOut m₂).mpr $$ [Hem_rest_m2 Hnew]
        · iframe Hem_rest_m2 Hnew
        irevert Hwp_post
        rw [hp2, _root_.Aeneas.ITree.wpWith_pure]
        iintro Hwp_post
        imod Hwp_post with HΨ
        have hrem_ms_m2 : ∀ p ∈ remNeed, p ∉ rem_t' → (m₂ p.1).isSome = true := fun p hp hnot => by
          have hs := hrem_t'_ms p hp hnot
          have hnov : p.1 ∉ postOverwrite := fun hc => by
            have hk_old := hov p.1 hc
            rw [List.mem_map] at hk_old; rcases hk_old with ⟨r, hr, hre⟩
            have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
              have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hp
              simp only [BackKeyTree.flatten] at *; omega)
            exact h_o_nn r hr (hre ▸ List.mem_map.mpr ⟨p, hp_nt, rfl⟩)
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
          simp [hext2 p.1 hnov v hv]
        have hem_sub_tot : ∀ q ∈ em_rest ++ postNewOut,
            q ∈ (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).allOutKeys := fun q hq => by
          rw [hao_eq, List.mem_append]
          rcases List.mem_append.mp hq with h1 | h2
          · left
            by_cases hqo : q ∈ postOldOut
            · refine List.count_pos_iff.mp (by
                have h1c := removeSlotKeys?_count hao_rm q
                have h2c := removeSlotKeys?_count hrm_em q
                have h3c := hem_le_ao q
                have h4c := List.count_pos_iff.mpr h1
                omega)
            · have hqm : q ∈ em_t' := List.count_pos_iff.mp (by
                have := removeSlotKeys?_count hrm_em q; have := List.count_pos_iff.mpr h1; omega)
              exact removeSlotKeys?_mem_of_not_mem postOldOut t.allOutKeys ao_rest hao_rm (hem'_sub q hqm) hqo
          · exact Or.inr h2
        have hcnt_tot : ∀ q, rem_t'.count q ≤ remNeed.count q ∧
            (remNeed.count q - rem_t'.count q) + (BackKeyTree.postWrap true unem_t' unem_t').flatten.count q +
              (em_rest ++ postNewOut).count q =
              (BackKeyTree.postWrap false o_ext o_t).flatten.count q := fun q => by
          have h1 := hcnt1 q; have h2 := removeSlotKeys?_count hrm_em q; have h3 := h_o_cnt' q
          simp only [BackKeyTree.flatten, List.count_append] at *; omega
        have hn_sub_tot : ∀ p, p ∈ (BackKeyTree.postWrap false need_t' need_t').flatten →
            p ∈ (BackKeyTree.postWrap false n_t n_t).flatten ∨
              p.1 ∈ (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).internalKeys := fun p hp =>
          (hn1'_sub p hp).imp id fun hi => by simp [BackTree.internalKeys, hi]
        have hn_cnt_tot : ∀ p, p.1 ∉ (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).internalKeys →
            (BackKeyTree.postWrap false need_t' need_t').flatten.count p ≤
              (BackKeyTree.postWrap false n_t n_t).flatten.count p := fun p hp =>
          hn1'_cnt p fun hi => hp (by simp [BackTree.internalKeys, hi])
        have hunem_new_zero : ∀ q ∈ postNewOut, unem_t'.flatten.count q = 0 := fun q hq => by
          by_cases hqo : q ∈ postOldOut
          · have h1 := removeSlotKeys?_count hrm_em q
            have h2 := (hcnt1 q).1; have h3 := (hcnt1 q).2
            have h4 := h_ot_le_ao q
            have h5 := h_n_le_o q hq
            omega
          · have h1 := h_n_le_o q hq
            have h2 := List.count_eq_zero.mpr hqo
            have h3 := hunem_le_ao q
            omega
        have hunblock_tot : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
            BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
              remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked readyOut →
            ∀ q ∈ readyOut, (BackKeyTree.postWrap true unem_t' unem_t').flatten.count q = 0 := by
          intro blocked readyOut hblocked hu
          have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
              {b ro : List (BackSlotKey × SymTy)},
              BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
              (∀ p ∈ extEdge, p ∈ b) →
              t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
              rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
              ∀ q ∈ ro, unem_t'.flatten.count q = 0 := by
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
            | postWrapFalse _ _ h1 =>
              intro hb ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              exact hunblock_t _ _ hb h1 q hq
            | postWrapFalse_conv _ _ =>
              intro _ ht hrs hnt hot q hq
              cases ht; cases hrs; cases hnt; cases hot
              exact hunem_new_zero q hq
            | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
            | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
            | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
              intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
          exact hgen hu hblocked rfl rfl rfl rfl
        have hunblock_pres_tot : ∀ blocked₀ readyOut,
            BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
              remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked₀ readyOut →
            BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
              remSelf' (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t') blocked₀
              (readyOut.filter ((BackKeyTree.postWrap true unem_t' unem_t').flatten.contains ·)) := by
          intro blocked₀ readyOut hu
          have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
              {b ro : List (BackSlotKey × SymTy)},
              BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
              t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
              rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
              BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
                remSelf' (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t') b
                (ro.filter (unem_t'.flatten.contains ·)) := by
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
            | postWrapFalse _ _ h1 =>
              intro ht hrs hnt hot
              cases ht; cases hrs; cases hnt; cases hot
              exact .postWrapTrue (hunblock_t_pres _ _ h1)
            | postWrapFalse_conv _ _ =>
              intro ht hrs hnt hot
              cases ht; cases hrs; cases hnt; cases hot
              have hnil : postNewOut.filter (unem_t'.flatten.contains ·) = [] :=
                List.filter_eq_nil_iff.mpr fun q hq => by
                  rw [List.contains_iff_mem, ← List.count_pos_iff]
                  have := hunem_new_zero q hq
                  omega
              rw [hnil]; exact .nil
            | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
            | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
            | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
              intro ht _ hnt hot; try cases ht; try cases hnt; try cases hot
          exact hgen hu rfl rfl rfl rfl
        have hot'_ao : ∀ q, unem_t'.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q := fun q => by
          have h1 := removeSlotKeys?_count hrm_em q
          have h2 := (hcnt1 q).1; have h3 := (hcnt1 q).2
          have h4 := h_ot_le_ao q
          omega
        have hzero_m2 : SlotMapAllFired m₂ t.zeroInFiredKeys := fun k hk => by
          by_cases hkov : k ∈ postOverwrite
          · obtain ⟨_, _, _, _, hmq⟩ := hpost_ov k hkov; simp [hmq]
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hzero_t k hk)
            simp [hext2 k hkov v hv]
        have hquiesc_some : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
            (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).UnfiredHasRem
              m_unf r_unf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) →
            (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
            (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
            BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
              remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked₀ readyOut →
            ∀ q ∈ readyOut, (em_rest ++ postNewOut).count q = 0 := by
          intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
          unfold BackTree.UnfiredHasRem at hunf
          rcases hunf with ⟨ho, _⟩ | hunf_t_u
          · intro q _; have := (hcnt_tot q).2; simp only [BackKeyTree.flatten] at ho this
            rw [ho, List.count_nil] at this; omega
          · cases hd_t : d_t
            · have hunf_t_c : t.UnfiredHasRem m_in r_unf n_t o_t :=
                hres_t_unf r_unf r_unf (fun _ hp _ => hp) (hunf_t_u.mono hm_sub fun _ h => h)
              have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                  {b₀ ro : List (BackSlotKey × SymTy)},
                  BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                  (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ b₀) →
                  t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
                  rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
                  ∀ q ∈ ro, (em_rest ++ postNewOut).count q = 0 := by
                intro t₀ rs nt₀ ot₀ b₀ ro hu
                induction hu with
                | nil => intro _ _ _ _ _ _ hq; cases hq
                | empty_blocked =>
                  intro hr0 ht hrs hnt hot q _
                  cases ht; cases hrs; cases hnt; cases hot
                  have hem_t_0 : ∀ r ∈ o_t.flatten, em_t'.count r = 0 := fun r hr =>
                    hq_t m_in r_unf [] o_t.flatten hunf_t_c (fun _ h => h) hr0 .empty_blocked r hr
                  have hem_t_nil : em_t' = [] := list_eq_nil_of_count_zero em_t' fun r =>
                    if hr : r ∈ o_t.flatten then hem_t_0 r hr
                    else List.count_eq_zero.mpr fun hm => hr (List.count_pos_iff.mp (by
                      have := (hcnt1 r).2; have := List.count_pos_iff.mpr hm; omega))
                  cases hpo : postOldOut with
                  | nil =>
                    have hpn : postNewOut = [] := by
                      cases postNewOut with | nil => rfl | cons _ _ => exact absurd (hne_po (by simp)) (by simp [hpo])
                    rw [hpo, removeSlotKeys?_nil, Option.some.injEq] at hrm_em
                    rw [← hrm_em, hem_t_nil, hpn, List.append_nil, List.count_nil]
                  | cons p₀ _ =>
                    have hrm' := hrm_em; rw [hpo, removeSlotKeys?, Option.bind_eq_some_iff] at hrm'
                    rcases hrm' with ⟨_, hm1, _⟩
                    exact absurd (removeSlotKey?_mem hm1).1 (by rw [hem_t_nil]; simp)
                | mono_ready hs _ ih_u => exact fun hr0 ht hrs hnt hot q hq => ih_u hr0 ht hrs hnt hot q (hs q hq)
                | append _ _ il ir =>
                  exact fun hr0 ht hrs hnt hot q hq =>
                    (List.mem_append.mp hq).elim (il hr0 ht hrs hnt hot q) (ir hr0 ht hrs hnt hot q)
                | postWrapFalse hdisjOld _ h1 =>
                  intro hr0 ht hrs hnt hot q hq
                  cases ht; cases hrs; cases hnt; cases hot
                  have hem_t_q := hq_t m_in r_unf _ _ hunf_t_c (fun _ h => h) hr0 h1 q hq
                  have hrm_c := removeSlotKeys?_count hrm_em q
                  have hno_new : postNewOut.count q = 0 := List.count_eq_zero.mpr fun hqn => by
                    have := h_ot_le_ao q; have := h_n_le_o q hqn; have := List.count_pos_iff.mpr (h1.sub_out q hq)
                    exact absurd (List.count_pos_iff.mp (by omega)) (hdisjOld q hq)
                  simp only [List.count_append]; omega
                | postWrapFalse_conv _ h1 =>
                  intro hr0 ht hrs hnt hot q hq
                  cases ht; cases hrs; cases hnt; cases hot
                  obtain ⟨p₀, _tl, hp₀_eq⟩ := List.exists_cons_of_ne_nil (hne_po (List.ne_nil_of_mem hq))
                  have hp₀ : p₀ ∈ postOldOut := by rw [hp₀_eq]; exact .head _
                  have hem_t_0 := hq_t m_in r_unf _ _ hunf_t_c (fun _ h => h) hr0 h1 p₀ hp₀
                  have hrm_c := removeSlotKeys?_count hrm_em p₀
                  have hpos := List.count_pos_iff.mpr hp₀
                  omega
                | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
                | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
                | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                  intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
              exact hgen hu hr_sub rfl rfl rfl rfl
            · intro q _
              have hem_t_nil : em_t' = [] := list_eq_nil_of_count_zero em_t' fun r => by
                have := (hcnt1 r).2; rw [ho_t_nil_of_dt hd_t, List.count_nil] at this; omega
              cases hpo : postOldOut with
              | nil =>
                have hpn : postNewOut = [] := by
                  cases postNewOut with | nil => rfl | cons _ _ => exact absurd (hne_po (by simp)) (by simp [hpo])
                rw [hpo, removeSlotKeys?_nil, Option.some.injEq] at hrm_em
                rw [← hrm_em, hem_t_nil, hpn, List.append_nil, List.count_nil]
              | cons p₀ _ =>
                have hrm' := hrm_em; rw [hpo, removeSlotKeys?, Option.bind_eq_some_iff] at hrm'
                rcases hrm' with ⟨_, hm1, _⟩
                exact absurd (removeSlotKey?_mem hm1).1 (by rw [hem_t_nil]; simp)
        have hm_m1_m2 : ∀ k, (m₁ k).isSome = true → (m₂ k).isSome = true := fun k hk => by
          by_cases hkov : k ∈ postOverwrite
          · obtain ⟨_, _, _, _, hmq⟩ := hpost_ov k hkov; simp [hmq]
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk; simp [hext2 k hkov v hv]
        have hdone_post_m2 : SlotMapAllFired m₂ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) := by
          rcases hpost_idem with ⟨hemp, hfired, _⟩ | ⟨hne_ov, _⟩
          · simpa [hemp] using hfired
          · have hovef : postOverwrite.isEmpty = false := by cases postOverwrite with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
            simp [hovef]
        imodintro
        iexists m₂
        isplitr [HΨ]
        · cases d_t'
          · iexists (.postWrap false need_t' need_t'), (.postWrap true unem_t' unem_t'), false,
              extNeed_t', (em_rest ++ postNewOut), rem_t', remSelf', extEdge'
            isplitr
            · ipureintro; exact ⟨hext_tot, hFp_out.1.1.1, hw_out, hFp_out.1.2, hrem'_ni_wrap, hrem_t'_nd,
                hrem_t'_sub, hrem_ms_m2, (fun hc => by cases hc), hem_sub_tot, hcnt_tot, hrm1',
                (.postWrapTrue post postOldOut postNewOut postOverwrite postInternal hp_t'),
                hcnt1_re, hle1_re, (fun hnil => by obtain ⟨hc, _⟩ := hfin_t' hnil; cases hc),
                hn_sub_tot, hn_cnt_tot, hunblock_tot, hunblock_pres_tot, hbypass_m2, hbypass_raw_m2,
                hnoempty_t, hzero_m2,
                (by unfold BackTree.UnfiredHasRem; exact Or.inr (hunf_t.mono hm_m1_m2 fun _ h => h)),
                hquiesc_some⟩
            isplitl [Ht_m2]
            · iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m₂
                  t post postOldOut postNewOut postOverwrite postInternal
                  (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t'))
              iexists true, need_t', unem_t', unem_t', false
              isplitr
              · ipureintro; exact ⟨rfl, rfl, hlen, hne_po, hnd_o, hov, h_o_ni,
                  (fun p hp hm => h_o_nn p hp (by
                    rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                    rcases hn1'_sub r hr with hr_nt | hi
                    · exact ⟨r, hr_nt, hre⟩
                    · exact absurd (hre ▸ hi) (fun hi' => h_o_ni p hp (List.mem_append_left _ hi')))),
                  h_n_ni,
                  (fun p hp hm => h_n_nn p hp (by
                    rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                    rcases hn1'_sub r hr with hr_nt | hi
                    · exact ⟨r, hr_nt, hre⟩
                    · exact absurd (hre ▸ hi) (fun hi' => (h_n_ni p hp).1 hi'))),
                  h_o_ao, h_ov_cnt, h_o_le_ao, h_n_le_o, hno_coll,
                  (fun hc => by cases hc),
                  (fun _ => ⟨rfl, hot'_ao, hpost_idem⟩), hno_post, hno_done, hpost_ok⟩
              isplitl []; · simp only [↓reduceIte]; itrivial
              iexact Ht_m2
            iframe Hpool' Hext_m2 Hem_tot
          · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
                  t m₂ need_t' unem_t') $$ Ht_m2 with ⟨%⟨hn_t_nil, ho_t_nil, hall_t, hov_t, _⟩, Ht_m2'⟩
            iexists (.postWrap false need_t' need_t'), (.postWrap true unem_t' unem_t'), true,
              extNeed_t', (em_rest ++ postNewOut), rem_t', remSelf', extEdge'
            isplitr
            · ipureintro; exact ⟨hext_tot, hFp_out.1.1.1, hw_out, hFp_out.1.2, hrem'_ni_wrap, hrem_t'_nd,
                hrem_t'_sub, hrem_ms_m2, (fun _ => rfl), hem_sub_tot, hcnt_tot, hrm1',
                (.postWrapTrue post postOldOut postNewOut postOverwrite postInternal hp_t'),
                hcnt1_re, hle1_re, (fun hnil => by obtain ⟨_, hr, ho⟩ := hfin_t' hnil; exact ⟨rfl, hr, ho⟩),
                hn_sub_tot, hn_cnt_tot, hunblock_tot,
                (fun _ _ _ => by simp only [BackKeyTree.flatten, ho_t_nil, list_filter_contains_nil]; exact .nil),
                hbypass_m2, hbypass_raw_m2, hnoempty_t, hzero_m2,
                BackTree.UnfiredHasRem.of_done (by simp [BackKeyTree.flatten, ho_t_nil])
                  (SlotMapAllFired.append_iff.mpr ⟨hall_t, hdone_post_m2⟩),
                hquiesc_some⟩
            isplitl [Ht_m2']
            · iapply (BackTreeRun_postWrap_true_mpr env ctx bridge L γt slotRes MSpecs m₂
                  t post postOldOut postNewOut postOverwrite postInternal
                  (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t'))
              iexists need_t', unem_t'
              isplitr; · ipureintro; exact ⟨hn_t_nil, (fun _ _ _ h => by cases h; rfl), ho_t_nil, hpost_idem⟩
              iexact Ht_m2'
            iframe Hpool' Hext_m2 Hem_tot
        · iexact HΨ
      | none =>
        have hpo_ne : postOldOut ≠ [] := fun hnil => by
          rw [hnil, removeSlotKeys?_nil] at hrm_em; cases hrm_em
        cases hpo : postOldOut with
        | nil => exact absurd hpo hpo_ne
        | cons p rest =>
          have hrest_nil : rest = [] := by
            rw [hpo, List.length_cons] at hlen
            cases rest with | nil => rfl | cons _ _ => simp at hlen
          subst hrest_nil; subst hpo
          have hp_not_em : p ∉ em_t' := fun hpm => by
            have h1 := List.count_pos_iff.mpr hpm
            obtain ⟨_, hsome⟩ := removeSlotKeys?_of_count_le [p] em_t' (fun q => by
              by_cases hqp : q = p
              · subst hqp; simp; omega
              · simp [List.count_cons, beq_false_of_ne (Ne.symm hqp)])
            rw [hsome] at hrm_em; cases hrm_em
          have hem_p0 : em_t'.count p = 0 := List.count_eq_zero.mpr hp_not_em
          have hrem_p0 : remNeed.count p = 0 := List.count_eq_zero.mpr (hrem_no_old p (.head _))
          have hrem'_p0 : rem_t'.count p = 0 := by have := (hcnt1 p).1; omega
          have hunem_p_pos : 0 < unem_t'.flatten.count p := by
            have h1 := (hcnt1 p).2
            have h2 := h_o_le_ot' p
            simp only [hrem_p0, hrem'_p0, hem_p0, Nat.sub_zero, Nat.zero_add, Nat.add_zero] at h1
            simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil, Nat.zero_add] at h2
            omega
          have hp_not_em_fst : p.1 ∉ em_t'.map Prod.fst := fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨q, hq, hqe⟩
            have heq := h_o_ao p (.head _) q (hem'_sub q hq) hqe.symm
            exact hp_not_em (heq ▸ hq)
          have hm1_p_none : m₁ p.1 = none := by
            rcases hw1_out p.1 (List.mem_append_right _ (.head _)) with hn1 | hin1
            · exact hn1
            · exact absurd hin1 hp_not_em_fst
          have hnot_old : ¬ SlotMapHasKeys m₁ [p] := fun hhas => by
            have hsome := (hhas p (.head _)).isSome
            unfold SlotValMap.getTyped? at hsome
            rw [hm1_p_none] at hsome; cases hsome
          have hp1 := hno_post m₁ hnot_old
          irevert Hwp_post
          rw [hp1, _root_.Aeneas.ITree.wpWith_pure]
          iintro Hwp_post
          imod Hwp_post with HΨ
          have hle_ext_wrap : ∀ q, ([p] : List (BackSlotKey × SymTy)).count q ≤ (unem_t'.flatten ++ postNewOut).count q :=
            fun q => by
              by_cases hqp : q = p
              · subst hqp; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil, List.count_append]; omega
              · simp [Ne.symm hqp]
          obtain ⟨o_ext_wrap', ho_ext_rm⟩ := removeSlotKeys?_of_count_le [p] (unem_t'.flatten ++ postNewOut) hle_ext_wrap
          have ho_ext_cnt : ∀ q, o_ext_wrap'.count q + ([p] : List (BackSlotKey × SymTy)).count q =
              unem_t'.flatten.count q + postNewOut.count q := fun q => by
            have := removeSlotKeys?_count ho_ext_rm q
            simp only [List.count_append] at this; exact this
          have h_o_le_unem : ∀ q, ([p] : List (BackSlotKey × SymTy)).count q ≤ unem_t'.flatten.count q := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil]; omega
            · simp [Ne.symm hqp]
          have hw_out_none : ∀ k ∈ watch, m₁ k = none ∨ k ∈ em_t'.map Prod.fst := fun k hk =>
            hw1_out k (List.mem_append_left _ hk)
          have hem_sub_none : ∀ q ∈ em_t',
              q ∈ (BackTree.postWrap t post [p] postNewOut postOverwrite postInternal).allOutKeys := fun q hq => by
            rw [hao_eq, List.mem_append]; left
            have hne : q ≠ p := fun heq => hp_not_em (heq ▸ hq)
            exact removeSlotKeys?_mem_of_not_mem [p] t.allOutKeys ao_rest hao_rm (hem'_sub q hq)
              (by simpa using hne)
          have hcnt_none : ∀ q, rem_t'.count q ≤ remNeed.count q ∧
              (remNeed.count q - rem_t'.count q) +
                (BackKeyTree.postWrap false (.leaf o_ext_wrap') unem_t').flatten.count q + em_t'.count q =
                (BackKeyTree.postWrap false o_ext o_t).flatten.count q := fun q => by
            have h1 := (hcnt1 q).1; have h2 := (hcnt1 q).2
            have h3 := ho_ext_cnt q; have h4 := h_o_cnt' q
            simp only [BackKeyTree.flatten] at h3 h4 ⊢
            exact ⟨h1, by omega⟩
          have hp_wrap_none : BackTreePlan (.postWrap t post [p] postNewOut postOverwrite postInternal)
              remSelf' (.postWrap false need_t' need_t') (.postWrap false (.leaf o_ext_wrap') unem_t') :=
            .postWrapFalse post [p] postNewOut postOverwrite postInternal hp_t'
              (fun q hqm hm => hno_self q hqm (List.count_pos_iff.mp
                (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle1_re q).1)))
              h_o_le_unem
              (fun q => by simpa [BackKeyTree.flatten] using ho_ext_cnt q)
          have hne_ext_none : extEdge ≠ [] := fun hnil => by
            obtain ⟨_, _, ho⟩ := hfin_t' hnil
            rw [ho, List.count_nil] at hunem_p_pos; cases hunem_p_pos
          have hunblock_none : ∀ blocked readyOut, (∀ q ∈ extEdge, q ∈ blocked) →
              BackTreeUnblockedOut (.postWrap t post [p] postNewOut postOverwrite postInternal)
                remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked readyOut →
              ∀ q ∈ readyOut, (BackKeyTree.postWrap false (.leaf o_ext_wrap') unem_t').flatten.count q = 0 := by
            intro blocked readyOut hblocked hu
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                (∀ q ∈ extEdge, q ∈ b) →
                t₀ = .postWrap t post [p] postNewOut postOverwrite postInternal →
                rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
                ∀ q ∈ ro, o_ext_wrap'.count q = 0 := by
              intro t₀ rs nt₀ ot₀ b ro hu
              induction hu with
              | nil => intro _ _ _ _ _ _ hq; cases hq
              | empty_blocked =>
                intro hb _ _ _ _ _ _
                obtain ⟨q, _, hq⟩ := List.exists_cons_of_ne_nil hne_ext_none
                exact absurd (hb q (by rw [hq]; exact .head _)) (by simp)
              | mono_ready hs _ ih_u => exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
              | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
                  (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
              | postWrapFalse hdisjOld _ h1 =>
                intro hb ht hrs hnt hot q hq
                cases ht; cases hrs; cases hnt; cases hot
                have hz := hunblock_t _ _ hb h1 q hq
                have hno_old : ([p] : List (BackSlotKey × SymTy)).count q = 0 :=
                  List.count_eq_zero.mpr (hdisjOld q hq)
                have hno_new : postNewOut.count q = 0 := List.count_eq_zero.mpr fun hqn => by
                  have hq_sub := h1.sub_out q hq
                  have hle1 := h_ot_le_ao q
                  have hle2 := h_n_le_o q hqn
                  have hpos := List.count_pos_iff.mpr hq_sub
                  omega
                have := ho_ext_cnt q; omega
              | postWrapFalse_conv _ h1 =>
                intro hb ht hrs hnt hot _ _
                cases ht; cases hrs; cases hnt; cases hot
                have hz := hunblock_t _ _ hb h1 p (.head _)
                omega
              | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
              | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
              | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
            exact hgen hu hblocked rfl rfl rfl rfl
          have hunblock_pres_none : ∀ blocked₀ readyOut,
              BackTreeUnblockedOut (.postWrap t post [p] postNewOut postOverwrite postInternal)
                remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked₀ readyOut →
              BackTreeUnblockedOut (.postWrap t post [p] postNewOut postOverwrite postInternal)
                remSelf' (.postWrap false need_t' need_t')
                (.postWrap false (.leaf o_ext_wrap') unem_t') blocked₀
                (readyOut.filter ((BackKeyTree.postWrap false (.leaf o_ext_wrap') unem_t').flatten.contains ·)) := by
            intro blocked₀ readyOut hu
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
                t₀ = .postWrap t post [p] postNewOut postOverwrite postInternal →
                rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
                BackTreeUnblockedOut (.postWrap t post [p] postNewOut postOverwrite postInternal)
                  remSelf' (.postWrap false need_t' need_t')
                  (.postWrap false (.leaf o_ext_wrap') unem_t') b
                  (ro.filter (o_ext_wrap'.contains ·)) := by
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
              | postWrapFalse hdisjOld _ h1 =>
                intro ht hrs hnt hot
                cases ht; cases hrs; cases hnt; cases hot
                refine .postWrapFalse (fun q hq => hdisjOld q (List.mem_filter.mp hq).1)
                  (fun q hq => List.contains_iff_mem.mp (List.mem_filter.mp hq).2) ?_
                exact (hunblock_t_pres _ _ h1).mono_ready fun q hq => by
                  rcases List.mem_filter.mp hq with ⟨hq1, hq2⟩
                  have hq_oext : q ∈ o_ext_wrap' := List.contains_iff_mem.mp hq2
                  have hq_not_old : q ∉ ([p] : List (BackSlotKey × SymTy)) := hdisjOld q hq1
                  have hq_not_new : q ∉ postNewOut := fun hqn => by
                    have h_ao := h1.sub_out q hq1; have := h_ot_le_ao q; have := h_n_le_o q hqn
                    have := List.count_eq_zero.mpr hq_not_old; have := List.count_pos_iff.mpr h_ao; omega
                  have hq_unem : q ∈ unem_t'.flatten := List.count_pos_iff.mp (by
                    have h1c := ho_ext_cnt q; have h2c := List.count_eq_zero.mpr hq_not_old
                    have h3c := List.count_eq_zero.mpr hq_not_new; have h4c := List.count_pos_iff.mpr hq_oext; omega)
                  exact List.mem_filter.mpr ⟨hq1, List.contains_iff_mem.mpr hq_unem⟩
              | postWrapFalse_conv _ h1 =>
                intro ht hrs hnt hot
                cases ht; cases hrs; cases hnt; cases hot
                refine .mono_ready (fun _ hq => (List.mem_filter.mp hq).1)
                  (.postWrapFalse_conv (fun q hq => List.count_pos_iff.mp (by
                    have h1c := ho_ext_cnt q; have h2c := h_o_le_unem q
                    have h3c := List.count_pos_iff.mpr hq
                    have h4c : ([p] : List (BackSlotKey × SymTy)).count q ≤ 1 := by
                      by_cases hqp : p = q <;> simp [hqp]
                    simp only [BackKeyTree.flatten]
                    omega)) ?_)
                exact (hunblock_t_pres _ _ h1).mono_ready fun q hq =>
                  List.mem_filter.mpr ⟨hq, List.contains_iff_mem.mpr (List.count_pos_iff.mp (by
                    have := h_o_le_unem q; have := List.count_pos_iff.mpr hq; omega))⟩
              | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
              | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
              | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro ht _ hnt hot; try cases ht; try cases hnt; try cases hot
            exact hgen hu rfl rfl rfl rfl
          cases hd : d_t' with
          | true =>
            icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
                  t m₁ need_t' unem_t') $$ Ht' with ⟨%⟨_, ho_nil, _⟩, _⟩
            exfalso
            rw [ho_nil, List.count_nil] at hunem_p_pos; exact Nat.lt_irrefl 0 hunem_p_pos
          | false =>
            have hquiesc_none : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
                (BackTree.postWrap t post [p] postNewOut postOverwrite postInternal).UnfiredHasRem
                  m_unf r_unf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) →
                (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
                (∀ q ∈ r_unf, q ∈ remNeed ∨ q ∈ blocked₀) →
                BackTreeUnblockedOut (.postWrap t post [p] postNewOut postOverwrite postInternal)
                  remSelf (.postWrap false n_t n_t) (.postWrap false o_ext o_t) blocked₀ readyOut →
                ∀ q ∈ readyOut, em_t'.count q = 0 := by
              intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
              unfold BackTree.UnfiredHasRem at hunf
              rcases hunf with ⟨ho, _⟩ | hunf_t_u
              · intro q _
                simp only [BackKeyTree.flatten] at ho
                by_cases hqp : q = p
                · subst hqp; exact List.count_eq_zero.mpr hp_not_em
                · have ho' : o_ext.flatten.count q = 0 := by rw [ho, List.count_nil]
                  have hpo0 : ([p] : List (BackSlotKey × SymTy)).count q = 0 := by simp [Ne.symm hqp]
                  have hot0 : o_t.flatten.count q = 0 := by have := h_o_cnt' q; omega
                  have := (hcnt1 q).2; omega
              · cases hd_t : d_t
                · have hunf_t_c : t.UnfiredHasRem m_in r_unf n_t o_t :=
                    hres_t_unf r_unf r_unf (fun _ h _ => h) (hunf_t_u.mono hm_sub fun _ h => h)
                  have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                      {b₀ ro : List (BackSlotKey × SymTy)},
                      BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                      (∀ r ∈ r_unf, r ∈ remNeed ∨ r ∈ b₀) →
                      t₀ = .postWrap t post [p] postNewOut postOverwrite postInternal →
                      rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap false o_ext o_t →
                      ∀ q ∈ ro, em_t'.count q = 0 := by
                    intro t₀ rs nt₀ ot₀ b₀ ro hu
                    induction hu with
                    | nil => intro _ _ _ _ _ _ hq; cases hq
                    | empty_blocked =>
                      intro hr0 ht hrs hnt hot q _
                      cases ht; cases hrs; cases hnt; cases hot
                      exact if hqo : q ∈ o_t.flatten then
                        hq_t m_in r_unf [] o_t.flatten hunf_t_c (fun _ h => h) hr0 .empty_blocked q hqo
                      else List.count_eq_zero.mpr fun hm => hqo (List.count_pos_iff.mp (by
                        have := (hcnt1 q).2; have := List.count_pos_iff.mpr hm; omega))
                    | mono_ready hs _ ih_u => exact fun hr0 ht hrs hnt hot q hq => ih_u hr0 ht hrs hnt hot q (hs q hq)
                    | append _ _ il ir =>
                      exact fun hr0 ht hrs hnt hot q hq =>
                        (List.mem_append.mp hq).elim (il hr0 ht hrs hnt hot q) (ir hr0 ht hrs hnt hot q)
                    | postWrapFalse _ _ h1 =>
                      intro hr0 ht hrs hnt hot q hq
                      cases ht; cases hrs; cases hnt; cases hot
                      exact hq_t m_in r_unf _ _ hunf_t_c (fun _ h => h) hr0 h1 q hq
                    | postWrapFalse_conv _ _ =>
                      intro _ ht hrs hnt hot q hq
                      cases ht; cases hrs; cases hnt; cases hot
                      by_cases hqp : q = p
                      · subst hqp; exact List.count_eq_zero.mpr hp_not_em
                      · exact List.count_eq_zero.mpr fun hm => by
                          have := h_n_le_o q hq; have := List.count_pos_iff.mpr (hem'_sub q hm)
                          have hpo0 : ([p] : List (BackSlotKey × SymTy)).count q = 0 := by simp [Ne.symm hqp]
                          omega
                    | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapTrue _ | scopedPreWrap _
                    | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
                    | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                      intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
                  exact hgen hu hr_sub rfl rfl rfl rfl
                · intro q _; have := (hcnt1 q).2; rw [ho_t_nil_of_dt hd_t, List.count_nil] at this; omega
            imodintro
            iexists m₁
            isplitr [HΨ]
            · iexists (.postWrap false need_t' need_t'), (.postWrap false (.leaf o_ext_wrap') unem_t'), false,
                extNeed_t', em_t', rem_t', remSelf', extEdge'
              isplitr
              · ipureintro; exact ⟨hext1, hF_out1.1, hw_out_none, hrem_t'_disj, hrem'_ni_wrap, hrem_t'_nd,
                  hrem_t'_sub, hrem_t'_ms, (fun hc => by cases hc), hem_sub_none, hcnt_none, hrm1',
                  hp_wrap_none, hcnt1_re, hle1_re, (fun hnil => absurd hnil hne_ext_none),
                  (fun q hq => (hn1'_sub q hq).imp id fun hi => by simp [BackTree.internalKeys, hi]),
                  (fun q hq => hn1'_cnt q fun hi => hq (by simp [BackTree.internalKeys, hi])),
                  hunblock_none, hunblock_pres_none, hbypass_m1,
                  (fun b hb => hbypass_raw_m1 b (by simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb; exact hb.1)),
                  hnoempty_t, hzero_t,
                  (by unfold BackTree.UnfiredHasRem; exact Or.inr hunf_t),
                  hquiesc_none⟩
              isplitl [Ht']
              · iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m₁
                    t post [p] postNewOut postOverwrite postInternal
                    (.postWrap false need_t' need_t') (.postWrap false (.leaf o_ext_wrap') unem_t'))
                iexists false, need_t', (.leaf o_ext_wrap'), unem_t', false
                isplitr
                · ipureintro; exact ⟨rfl, rfl, hlen, hne_po, hnd_o, hov, h_o_ni,
                    (fun q hqm hm => h_o_nn q hqm (by
                      rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                      rcases hn1'_sub r hr with hr_nt | hi
                      · exact ⟨r, hr_nt, hre⟩
                      · exact absurd (hre ▸ hi) (fun hi' => h_o_ni q hqm (List.mem_append_left _ hi')))),
                    h_n_ni,
                    (fun q hqm hm => h_n_nn q hqm (by
                      rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                      rcases hn1'_sub r hr with hr_nt | hi
                      · exact ⟨r, hr_nt, hre⟩
                      · exact absurd (hre ▸ hi) (fun hi' => (h_n_ni q hqm).1 hi'))),
                    h_o_ao, h_ov_cnt, h_o_le_ao, h_n_le_o, hno_coll,
                    (fun _ => ⟨(fun k hk => by
                        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk; subst hk; exact hm1_p_none),
                      hF_out1.2, h_o_le_unem, hunem_le_ao, (fun q => by simpa [BackKeyTree.flatten] using ho_ext_cnt q),
                      fun b hb => (hbp_g b hb).imp (fun hd => BypassSig.doneAt_of_extendsOn hext1.to_on hd) id⟩),
                    (fun hc => by cases hc), hno_post, hno_done, hpost_ok⟩
                isplitl []; · simp only [Bool.false_eq_true, ↓reduceIte]; imodintro; iexact Hconv
                iexact Ht'
              iframe Hpool' Hext_t' Hem_t'
            · iexact HΨ
    · obtain ⟨ho_eq, hot_ao, hpost_idem⟩ := ht rfl
      subst o_ext
      have hp_t : BackTreePlan t remSelf n_t o_t := by cases hplan; assumption
      icases (BackTreeRun_unfiredHasRem_restrict_or_done env ctx bridge L γt slotRes MSpecs t m_in n_t o_t d_t) $$ Ht with
        ⟨%⟨ho_t_nil_of_dt, hres_t_unf⟩, Ht⟩
      irevert Hwp
      dsimp only [BackTree.fn]
      rw [_root_.Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp
      icases (ih m_in n_t o_t d_t extNeed remNeed remSelf extEdge F watch TermPost'
          (fun m₁ => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (post m₁) Ψ)) $$
          [] Ht Hpool Hext Hwp with Hres
      · ipureintro; exact ⟨hF_disj, hF1_nw, hw_disj, hw1_ni, hw_nr, hrem_disj, hrem1_ni, hrem_nd,
          hrem1_out, hrem_n, hp_t, hcnt_re,
          (fun p hp ho => hext_nao p hp (by simp [BackKeyTree.flatten, ho])), hbypass⟩
      imod Hres with ⟨%m₁, ⟨%need_t', %unem_t', %d_t', %extNeed_t', %em_t', %rem_t', %remSelf', %extEdge',
          %⟨hext1, hF_out1, hw1_out, hrem_t'_disj, hrem_t'_ni, hrem_t'_nd, hrem_t'_sub, hrem_t'_ms, _,
            hem'_sub, hcnt1, hrm1', hp_t', hcnt1_re, hle1_re, hfin_t', hn1'_sub, hn1'_cnt,
            hunblock_t, hunblock_t_pres, hbypass_m1, hbypass_raw_m1, hnoempty_t, hzero_t, hunf_t, hq_t⟩,
          Ht', Hpool', Hext_t', Hem_t'⟩, Hwp_post⟩
      have hpost_idem_m1 : PostDoneIdem m₁ post postOldOut postNewOut postOverwrite := by
        rcases hpost_idem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1, hext1.allFired h2, h3⟩
        · exact Or.inr ⟨h1, h2, h3.of_extendsOn hext1.to_on, h4⟩
      irevert Hwp_post
      rw [hpost_idem_m1.idem (SlotMapExtends.refl m₁), _root_.Aeneas.ITree.wpWith_pure]
      iintro Hwp_post
      imod Hwp_post with HΨ
      have hrem'_ni_wrap : ∀ k ∈ rem_t'.map Prod.fst,
          (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).KeyNonInterf k := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        exact hrem_ni p.1 (List.mem_map.mpr ⟨p, hrem_t'_sub p hp, rfl⟩)
      have hem_sub_tot : ∀ q ∈ em_t',
          q ∈ (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).allOutKeys := fun q hq => by
        rw [hao_eq, List.mem_append]; left
        by_cases hqo : q ∈ postOldOut
        · refine List.count_pos_iff.mp (by
            have h1 := removeSlotKeys?_count hao_rm q
            have h2 := (hcnt1 q).2; have h3 := (hcnt1 q).1
            have h4 := hot_ao q; have h5 := List.count_pos_iff.mpr hq
            omega)
        · exact removeSlotKeys?_mem_of_not_mem postOldOut t.allOutKeys ao_rest hao_rm (hem'_sub q hq) hqo
      have hot'_ao : ∀ q, unem_t'.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q := fun q => by
        have h1 := (hcnt1 q).2; have h2 := (hcnt1 q).1; have h3 := hot_ao q; omega
      have hunblock_tot : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
          BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
            remSelf (.postWrap false n_t n_t) (.postWrap true o_t o_t) blocked readyOut →
          ∀ q ∈ readyOut, (BackKeyTree.postWrap true unem_t' unem_t').flatten.count q = 0 := by
        intro blocked readyOut hblocked hu
        have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
            {b ro : List (BackSlotKey × SymTy)},
            BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
            (∀ p ∈ extEdge, p ∈ b) →
            t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
            rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap true o_t o_t →
            ∀ q ∈ ro, unem_t'.flatten.count q = 0 := by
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
          | postWrapTrue h1 =>
            intro hb ht hrs hnt hot q hq
            cases ht; cases hrs; cases hnt; cases hot
            exact hunblock_t _ _ hb h1 q hq
          | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
          | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
          | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
            intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
        exact hgen hu hblocked rfl rfl rfl rfl
      have hunblock_pres_tot : ∀ blocked₀ readyOut,
          BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
            remSelf (.postWrap false n_t n_t) (.postWrap true o_t o_t) blocked₀ readyOut →
          BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
            remSelf' (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t') blocked₀
            (readyOut.filter ((BackKeyTree.postWrap true unem_t' unem_t').flatten.contains ·)) := by
        intro blocked₀ readyOut hu
        have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
            {b ro : List (BackSlotKey × SymTy)},
            BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
            t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
            rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap true o_t o_t →
            BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
              remSelf' (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t') b
              (ro.filter (unem_t'.flatten.contains ·)) := by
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
          | postWrapTrue h1 =>
            intro ht hrs hnt hot
            cases ht; cases hrs; cases hnt; cases hot
            exact .postWrapTrue (hunblock_t_pres _ _ h1)
          | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
          | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
          | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
            intro ht _ hnt hot; try cases ht; try cases hnt; try cases hot
        exact hgen hu rfl rfl rfl rfl
      have hquiesc_true : ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
          (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).UnfiredHasRem
            m_unf r_unf (.postWrap false n_t n_t) (.postWrap true o_t o_t) →
          (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
          (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
          BackTreeUnblockedOut (.postWrap t post postOldOut postNewOut postOverwrite postInternal)
            remSelf (.postWrap false n_t n_t) (.postWrap true o_t o_t) blocked₀ readyOut →
          ∀ q ∈ readyOut, em_t'.count q = 0 := by
        intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu
        unfold BackTree.UnfiredHasRem at hunf
        rcases hunf with ⟨ho, _⟩ | hunf_t_u
        · intro q _; simp only [BackKeyTree.flatten] at ho
          have := (hcnt1 q).2; rw [ho, List.count_nil] at this; omega
        · cases hd_t : d_t
          · have hunf_t_c : t.UnfiredHasRem m_in r_unf n_t o_t :=
              hres_t_unf r_unf r_unf (fun _ h _ => h) (hunf_t_u.mono hm_sub fun _ h => h)
            have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
                {b₀ ro : List (BackSlotKey × SymTy)},
                BackTreeUnblockedOut t₀ rs nt₀ ot₀ b₀ ro →
                (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ b₀) →
                t₀ = .postWrap t post postOldOut postNewOut postOverwrite postInternal →
                rs = remSelf → nt₀ = .postWrap false n_t n_t → ot₀ = .postWrap true o_t o_t →
                ∀ q ∈ ro, em_t'.count q = 0 := by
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
              | postWrapTrue h1 =>
                intro hr0 ht hrs hnt hot q hq
                cases ht; cases hrs; cases hnt; cases hot
                exact hq_t m_in r_unf _ _ hunf_t_c (fun _ h => h) hr0 h1 q hq
              | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
              | scopedPreWrap _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
              | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
                intro _ ht _ hnt hot; try cases ht; try cases hnt; try cases hot
            exact hgen hu hr_sub rfl rfl rfl rfl
          · intro q _; have := (hcnt1 q).2; rw [ho_t_nil_of_dt hd_t, List.count_nil] at this; omega
      have hdone_post_m1 : SlotMapAllFired m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) := by
        rcases hpost_idem_m1 with ⟨hemp, hfired, _⟩ | ⟨hne_ov, _⟩
        · simpa [hemp] using hfired
        · have hovef : postOverwrite.isEmpty = false := by cases postOverwrite with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
          simp [hovef]
      imodintro
      iexists m₁
      isplitr [HΨ]
      · cases d_t'
        · iexists (.postWrap false need_t' need_t'), (.postWrap true unem_t' unem_t'), false,
            extNeed_t', em_t', rem_t', remSelf', extEdge'
          isplitr
          · ipureintro; exact ⟨hext1, hF_out1, hw1_out, hrem_t'_disj, hrem'_ni_wrap, hrem_t'_nd,
              hrem_t'_sub, hrem_t'_ms, (fun hc => by cases hc), hem_sub_tot, hcnt1, hrm1',
              (.postWrapTrue post postOldOut postNewOut postOverwrite postInternal hp_t'),
              hcnt1_re, hle1_re, (fun hnil => by obtain ⟨hc, _⟩ := hfin_t' hnil; cases hc),
              (fun p hp => (hn1'_sub p hp).imp id fun hi => by simp [BackTree.internalKeys, hi]),
              (fun p hp => hn1'_cnt p fun hi => hp (by simp [BackTree.internalKeys, hi])),
              hunblock_tot, hunblock_pres_tot, hbypass_m1,
              (fun b hb => hbypass_raw_m1 b (by simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb; exact hb.1)),
              hnoempty_t, hzero_t,
              (by unfold BackTree.UnfiredHasRem; exact Or.inr hunf_t),
              hquiesc_true⟩
          isplitl [Ht']
          · iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m₁
                t post postOldOut postNewOut postOverwrite postInternal
                (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t'))
            iexists true, need_t', unem_t', unem_t', false
            isplitr
            · ipureintro; exact ⟨rfl, rfl, hlen, hne_po, hnd_o, hov, h_o_ni,
                (fun p hp hm => h_o_nn p hp (by
                  rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                  rcases hn1'_sub r hr with hr_nt | hi
                  · exact ⟨r, hr_nt, hre⟩
                  · exact absurd (hre ▸ hi) (fun hi' => h_o_ni p hp (List.mem_append_left _ hi')))),
                h_n_ni,
                (fun p hp hm => h_n_nn p hp (by
                  rw [List.mem_map] at hm ⊢; rcases hm with ⟨r, hr, hre⟩
                  rcases hn1'_sub r hr with hr_nt | hi
                  · exact ⟨r, hr_nt, hre⟩
                  · exact absurd (hre ▸ hi) (fun hi' => (h_n_ni p hp).1 hi'))),
                h_o_ao, h_ov_cnt, h_o_le_ao, h_n_le_o, hno_coll,
                (fun hc => by cases hc),
                (fun _ => ⟨rfl, hot'_ao, hpost_idem_m1⟩), hno_post, hno_done, hpost_ok⟩
            isplitl []; · simp only [↓reduceIte]; itrivial
            iexact Ht'
          iframe Hpool' Hext_t' Hem_t'
        · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
                t m₁ need_t' unem_t') $$ Ht' with ⟨%⟨hn_t_nil, ho_t_nil, hall_t, _⟩, Ht'⟩
          iexists (.postWrap false need_t' need_t'), (.postWrap true unem_t' unem_t'), true,
            extNeed_t', em_t', rem_t', remSelf', extEdge'
          isplitr
          · ipureintro; exact ⟨hext1, hF_out1, hw1_out, hrem_t'_disj, hrem'_ni_wrap, hrem_t'_nd,
              hrem_t'_sub, hrem_t'_ms, (fun _ => rfl), hem_sub_tot, hcnt1, hrm1',
              (.postWrapTrue post postOldOut postNewOut postOverwrite postInternal hp_t'),
              hcnt1_re, hle1_re, (fun hnil => by obtain ⟨_, hr, ho⟩ := hfin_t' hnil; exact ⟨rfl, hr, ho⟩),
              (fun p hp => (hn1'_sub p hp).imp id fun hi => by simp [BackTree.internalKeys, hi]),
              (fun p hp => hn1'_cnt p fun hi => hp (by simp [BackTree.internalKeys, hi])),
              hunblock_tot,
              (fun _ _ _ => by simp only [BackKeyTree.flatten, ho_t_nil, list_filter_contains_nil]; exact .nil),
              hbypass_m1,
              (fun b hb => hbypass_raw_m1 b (by simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb; exact hb.1)),
              hnoempty_t, hzero_t,
              BackTree.UnfiredHasRem.of_done (by simp [BackKeyTree.flatten, ho_t_nil])
                (SlotMapAllFired.append_iff.mpr ⟨hall_t, hdone_post_m1⟩),
              hquiesc_true⟩
          isplitl [Ht']
          · iapply (BackTreeRun_postWrap_true_mpr env ctx bridge L γt slotRes MSpecs m₁
                t post postOldOut postNewOut postOverwrite postInternal
                (.postWrap false need_t' need_t') (.postWrap true unem_t' unem_t'))
            iexists need_t', unem_t'
            isplitr; · ipureintro; exact ⟨hn_t_nil, (fun _ _ _ h => by cases h; rfl), ho_t_nil, hpost_idem_m1⟩
            iexact Ht'
          iframe Hpool' Hext_t' Hem_t'
      · iexact HΨ
  · icases (BackTreeRun_done_noEmptyUnconvPre env ctx bridge L γt slotRes MSpecs
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) m_in need unemOut) $$ Hrun with
      ⟨%hnoempty, Hrun₀⟩
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) m_in need unemOut) $$ Hrun₀ with
      ⟨%⟨hn_nil, ho_nil, hall, hov_m, hidem⟩, Hrun'⟩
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
          (fun b hb => Or.inl (by
            have hsub := (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).rawOwnedBypasses_done_sub
              (List.mem_append_left _ hb)
            exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov_m p (hsub.2 p hp)⟩)),
          hnoempty,
          (fun _ hk => hall _ ((BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).zeroInFiredKeys_sub_doneFiredKeys hk)),
          BackTree.UnfiredHasRem.of_done ho_nil hall,
          (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
      isplitl [Hrun']; · iexact Hrun'
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hext]; · iexact Hext
      simp [WireSlotBag_nil]; itrivial
    · iexact HΨ

theorem BackTree_exec_step_scopedPreWrap
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions : List (BackSlotKey × SymTy × SymTy))
    (t : BackTree ctx GF)
    (ih : BackTreeStepStmt env ctx bridge L γt slotRes MSpecs t) :
    BackTreeStepStmt env ctx bridge L γt slotRes MSpecs
      (.scopedPreWrap wrapFn coercions t) := by
  intro m_in need unemOut done extNeed remNeed remSelf extEdge F watch TermPost' Ψ
  iintro %⟨hF_disj, hF_nw, hw_disj, hw_ni, hw_nr, hrem_disj, hrem_ni, hrem_nd, hrem_out,
      hrem_n, hplan, hcnt_re, hext_nao, hbypass⟩
    Hrun Hpool Hext Hwp
  cases done
  · icases (BackTreeRun_scopedPreWrap_false env ctx bridge L γt slotRes MSpecs m_in
        wrapFn coercions t need unemOut) $$ Hrun with
      ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
        %⟨hn, ho, hnd_c, hne_c, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all, hcsr_nd, hnt_c, hnt_cnt1,
          hcnt_n, hwrap_eq, hpre_out, hpre_none, hres_spec⟩, #Hf, #Hb, Ht⟩
    subst hn; subst ho
    have hneed_eq : (BackKeyTree.scopedPreWrap n_ext n_t).flatten = n_ext.flatten := rfl
    rw [hneed_eq] at hrem_n
    cases hplan with
    | scopedPreWrap _ _ cs_rem_p hp_t hc_p hcnt_p =>
    have hc_not_self : ∀ c ∈ cs_rem, (c.1, c.2.1) ∉ remSelf ∧ (c.1, c.2.2) ∉ remSelf := fun c hc => by
      have hcs := hcsr_sub c hc
      have hne := hne_c c hcs.1
      have hnot1 : (c.1, c.2.1) ∉ n_t.flatten := fun hm =>
        hne (congrArg Prod.snd (hnt_c c hcs.1 _ hm rfl))
      have h1 := hcnt_n (c.1, c.2.1)
      have h2 := hcnt_p (c.1, c.2.1)
      have hc1_mem : (c.1, c.2.1) ∈ cs_rem.map fun c => (c.1, c.2.1) := List.mem_map.mpr ⟨c, hc, rfl⟩
      have hc1_cnt := List.count_pos_iff.mpr hc1_mem
      have hc2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce⟩
          have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hcs.1 (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce)
          subst heqc; exact hne (congrArg Prod.snd hce).symm
      have hnt0 := List.count_eq_zero.mpr hnot1
      have hp2_0 : (cs_rem_p.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce⟩
          have heqc := nodup_map_fst_eq hnd_c (hc_p c' hc').1 hcs.1 (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce)
          subst heqc; exact hne (congrArg Prod.snd hce).symm
      have hp1_pos : 0 < (cs_rem_p.map fun c => (c.1, c.2.1)).count (c.1, c.2.1) := by omega
      have hp1_mem : (c.1, c.2.1) ∈ cs_rem_p.map fun c => (c.1, c.2.1) := List.count_pos_iff.mp hp1_pos
      rw [List.mem_map] at hp1_mem; rcases hp1_mem with ⟨c', hc', hce⟩
      have heqc := nodup_map_fst_eq hnd_c (hc_p c' hc').1 hcs.1 (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce)
      subst heqc; exact (hc_p c' hc').2
    let cs_ext := cs_rem.filter (fun c => extNeed.contains (c.1, c.2.1))
    let cs_rem_part := cs_rem.filter (fun c => !extNeed.contains (c.1, c.2.1))
    have hcs_part : ∀ q, (cs_rem.map fun c => (c.1, c.2.1)).count q =
        (cs_ext.map fun c => (c.1, c.2.1)).count q + (cs_rem_part.map fun c => (c.1, c.2.1)).count q :=
      count_map_filter_split (fun c => extNeed.contains (c.1, c.2.1)) (fun c => (c.1, c.2.1)) cs_rem
    have hcs_part2 : ∀ q, (cs_rem.map fun c => (c.1, c.2.2)).count q =
        (cs_ext.map fun c => (c.1, c.2.2)).count q + (cs_rem_part.map fun c => (c.1, c.2.2)).count q :=
      count_map_filter_split (fun c => extNeed.contains (c.1, c.2.1)) (fun c => (c.1, c.2.2)) cs_rem
    have hnd_cs1 : (cs_rem.map fun c => (c.1, c.2.1)).Nodup := by
      have hm : (cs_rem.map fun c => (c.1, c.2.1)).map Prod.fst = cs_rem.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      exact nodup_of_nodup_map Prod.fst (hm ▸ hcsr_nd)
    have hnd_cs2 : (cs_rem.map fun c => (c.1, c.2.2)).Nodup := by
      have hm : (cs_rem.map fun c => (c.1, c.2.2)).map Prod.fst = cs_rem.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      exact nodup_of_nodup_map Prod.fst (hm ▸ hcsr_nd)
    let ext_c := cs_ext.map fun c => (c.1, c.2.1)
    let ext_c_t := cs_ext.map fun c => (c.1, c.2.2)
    let rem_c := cs_rem_part.map fun c => (c.1, c.2.1)
    let rem_c_t := cs_rem_part.map fun c => (c.1, c.2.2)
    have hext_c_le : ∀ q, ext_c.count q ≤ extNeed.count q := fun q => by
      by_cases hq : q ∈ ext_c
      · have hnd : ext_c.Nodup := hnd_cs1.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : ext_c.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have hmem : (c.1, c.2.1) ∈ extNeed := List.contains_iff_mem.mp (List.mem_filter.mp hc).2
        have h2 := List.count_pos_iff.mpr hmem
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨ext_r, hext_rm⟩ := removeSlotKeys?_of_count_le ext_c extNeed hext_c_le
    have hrem_c_in : ∀ c ∈ cs_rem_part, (c.1, c.2.1) ∈ remNeed := fun c hc => by
      have hcf := List.mem_filter.mp hc
      have hcoer := (hcsr_sub c hcf.1).1
      have hne := hne_c c hcoer
      have hnot1 : (c.1, c.2.1) ∉ n_t.flatten := fun hm =>
        hne (congrArg Prod.snd (hnt_c c hcoer _ hm rfl))
      have hnt0 := List.count_eq_zero.mpr hnot1
      have hc2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce⟩
          have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hcoer (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce)
          subst heqc; exact hne (congrArg Prod.snd hce).symm
      have h1 := hcnt_n (c.1, c.2.1)
      have h2 := removeSlotKeys?_count hrem_n (c.1, c.2.1)
      have hc1_pos : 0 < (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.1) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hcf.1, rfl⟩)
      have hext_0 : extNeed.count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hm => by
        have hcf2 := (List.mem_filter.mp hc).2
        have hct : extNeed.contains (c.1, c.2.1) = true := List.contains_iff_mem.mpr hm
        rw [hct] at hcf2; simp at hcf2
      simp only [hext_0, Nat.zero_add] at h2
      exact List.count_pos_iff.mp (by omega)
    have hrem_c_le : ∀ q, rem_c.count q ≤ remNeed.count q := fun q => by
      by_cases hq : q ∈ rem_c
      · have hnd : rem_c.Nodup := hnd_cs1.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : rem_c.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have h2 := List.count_pos_iff.mpr (hrem_c_in c hc)
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨rem_r, hrem_rm⟩ := removeSlotKeys?_of_count_le rem_c remNeed hrem_c_le
    have hed_c_le : ∀ q, rem_c.count q ≤ extEdge.count q := fun q => by
      by_cases hq : q ∈ rem_c
      · have hnd : rem_c.Nodup := hnd_cs1.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : rem_c.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have h_no_s : remSelf.count (c.1, c.2.1) = 0 :=
          List.count_eq_zero.mpr (hc_not_self c (List.mem_filter.mp hc).1).1
        have h2 := hcnt_re (c.1, c.2.1)
        have h3 := List.count_pos_iff.mpr (hrem_c_in c hc)
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨ed_r, hed_rm⟩ := removeSlotKeys?_of_count_le rem_c extEdge hed_c_le
    let rem_t := rem_c_t ++ rem_r
    let extNeed_t := ext_c_t ++ ext_r
    let extEdge_t := rem_c_t ++ ed_r
    ihave %h_ext_has := WireSlotBag_to_hasKeys $$ Hext
    have hext_r_no_c : ∀ p ∈ ext_r, p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      have hp_ext : p ∈ extNeed := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hext_rm p; have := List.count_pos_iff.mpr hp; omega)
      have hp_next : p ∈ n_ext.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hp_ext
        simp only [BackKeyTree.flatten] at *; omega)
      have hne := hne_c c hc
      by_cases hcsr : c ∈ cs_rem
      · by_cases hcext : extNeed.contains (c.1, c.2.1) = true
        · have hp_ne : p ≠ (c.1, c.2.1) := fun hpe => by
            subst hpe
            have h1 := removeSlotKeys?_count hext_rm (c.1, c.2.1)
            have h2 := removeSlotKeys?_count hrem_n (c.1, c.2.1)
            have h3 := hcnt_n (c.1, c.2.1)
            have hnot1 : (c.1, c.2.1) ∉ n_t.flatten := fun hm => hne (congrArg Prod.snd (hnt_c c hc _ hm rfl))
            have hnt0 := List.count_eq_zero.mpr hnot1
            have hc2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
              List.count_eq_zero.mpr fun hm => by
                rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
                have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
                subst heqc; exact hne (congrArg Prod.snd hce').symm
            have hc1_le1 : (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.1) ≤ 1 :=
              nodup_count_le_one hnd_cs1 (c.1, c.2.1)
            have hec_pos : 0 < ext_c.count (c.1, c.2.1) := List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcsr, hcext⟩, rfl⟩)
            have hp_pos := List.count_pos_iff.mpr hp
            omega
          have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
            have h1 := hcnt_n p
            have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count p = 0 := List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
              have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (hce.symm ▸ (congrArg Prod.fst hce'))
              subst heqc; exact hp_ne hce'.symm
            have hp_pos := List.count_pos_iff.mpr hp_next
            omega)
          have hpeq := hnt_c c hc p hp_nt hce.symm
          subst hpeq
          have h1 := hcnt_n (c.1, c.2.2)
          have h2 := hnt_cnt1 c hc
          have hc2_pos : 0 < (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.2) :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hcsr, rfl⟩)
          have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.2) = 0 :=
            List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
              have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
              rw [heqc] at hce'; exact hne (congrArg Prod.snd hce')
          have hp_pos := List.count_pos_iff.mpr hp_next
          omega
        · have hc_rp : c ∈ cs_rem_part := List.mem_filter.mpr
            ⟨hcsr, by rw [Bool.eq_false_iff.mpr hcext]; rfl⟩
          have hm_none : m_in c.1 = none := hrem_disj c.1 (List.mem_map.mpr ⟨_, hrem_c_in c hc_rp, rfl⟩)
          have hhas := (h_ext_has p hp_ext).isSome
          unfold SlotValMap.getTyped? at hhas
          rw [← hce, hm_none] at hhas; cases hhas
      · have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
          have h1 := hcnt_n p
          have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count p = 0 := List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
            have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (hce.symm ▸ (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce'))
            subst heqc; exact hcsr hc'
          have hp_pos := List.count_pos_iff.mpr hp_next
          omega)
        have hpeq := hnt_c c hc p hp_nt hce.symm
        exact hcsr (hcsr_all c hc (hpeq ▸ hp_nt))
    have hrem_r_no_c : ∀ p ∈ rem_r, p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      have hp_rem : p ∈ remNeed := (removeSlotKeys?_sublist hrem_rm).mem hp
      have hp_next : p ∈ n_ext.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrem_n p; have := List.count_pos_iff.mpr hp_rem; omega)
      have hne := hne_c c hc
      by_cases hcsr : c ∈ cs_rem
      · by_cases hcext : extNeed.contains (c.1, c.2.1) = true
        · have hp_ne : p ≠ (c.1, c.2.1) := fun hpe => by
            subst hpe
            have h1 := removeSlotKeys?_count hrem_n (c.1, c.2.1)
            have h2 := hcnt_n (c.1, c.2.1)
            have hnot1 : (c.1, c.2.1) ∉ n_t.flatten := fun hm => hne (congrArg Prod.snd (hnt_c c hc _ hm rfl))
            have hnt0 := List.count_eq_zero.mpr hnot1
            have hc2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
              List.count_eq_zero.mpr fun hm => by
                rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
                have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
                rw [heqc] at hce'; exact hne (congrArg Prod.snd hce').symm
            have hc1_le1 : (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.1) ≤ 1 :=
              nodup_count_le_one hnd_cs1 (c.1, c.2.1)
            have hrem_pos := List.count_pos_iff.mpr hp_rem
            have hext_pos := List.count_pos_iff.mpr (List.contains_iff_mem.mp hcext)
            omega
          have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
            have h1 := hcnt_n p
            have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count p = 0 := List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
              have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (hce.symm ▸ (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce'))
              subst heqc; exact hp_ne hce'.symm
            have hp_pos := List.count_pos_iff.mpr hp_next
            omega)
          have hpeq := hnt_c c hc p hp_nt hce.symm
          subst hpeq
          have h1 := hcnt_n (c.1, c.2.2)
          have h2 := hnt_cnt1 c hc
          have hc2_pos : 0 < (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.2) :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hcsr, rfl⟩)
          have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.2) = 0 :=
            List.count_eq_zero.mpr fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
              have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
              rw [heqc] at hce'; exact hne (congrArg Prod.snd hce')
          have hp_pos := List.count_pos_iff.mpr hp_next
          omega
        · have hc_rp : c ∈ cs_rem_part := List.mem_filter.mpr
            ⟨hcsr, by rw [Bool.eq_false_iff.mpr hcext]; rfl⟩
          have hp1_rem := hrem_c_in c hc_rp
          have heqp := nodup_map_fst_eq hrem_nd hp_rem hp1_rem hce.symm
          subst heqp
          have hcnt_rm := removeSlotKeys?_count hrem_rm (c.1, c.2.1)
          have hp_pos := List.count_pos_iff.mpr hp
          have hpc_pos : 0 < rem_c.count (c.1, c.2.1) :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc_rp, rfl⟩)
          have hnd_rem := nodup_count_le_one (nodup_of_nodup_map Prod.fst hrem_nd) (c.1, c.2.1)
          omega
      · have hp_nt : p ∈ n_t.flatten := List.count_pos_iff.mp (by
          have h1 := hcnt_n p
          have hc1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count p = 0 := List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
            have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hc (hce.symm ▸ (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce'))
            subst heqc; exact hcsr hc'
          have hp_pos := List.count_pos_iff.mpr hp_next
          omega)
        have hpeq := hnt_c c hc p hp_nt hce.symm
        exact hcsr (hcsr_all c hc (hpeq ▸ hp_nt))
    have hrem_t_le : ∀ q, rem_t.count q ≤ n_t.flatten.count q := fun q => by
      have h1 := removeSlotKeys?_count hrem_n q
      have h2 := removeSlotKeys?_count hrem_rm q
      have h3 := hcnt_n q
      have h4 := hcs_part q
      have h5 := hcs_part2 q
      by_cases hct : q ∈ rem_c_t
      · rw [List.mem_map] at hct; rcases hct with ⟨c, hc, rfl⟩
        have hmem_c := List.mem_filter.mp hc
        have hnt_mem := (hcsr_sub c hmem_c.1).2
        have hnd_rt : rem_c_t.Nodup := hnd_cs2.sublist (List.Sublist.map _ List.filter_sublist)
        have hle1 := nodup_count_le_one hnd_rt (c.1, c.2.2)
        have hpos_nt := List.count_pos_iff.mpr hnt_mem
        have hnot_r : (c.1, c.2.2) ∉ rem_r := fun hr =>
          hrem_r_no_c (c.1, c.2.2) hr (List.mem_map.mpr ⟨c, (hcsr_sub c hmem_c.1).1, rfl⟩)
        have hr0 := List.count_eq_zero.mpr hnot_r
        simp only [rem_t, List.count_append, hr0]; omega
      · have hct0 := List.count_eq_zero.mpr hct
        by_cases hc1 : q ∈ cs_rem.map fun c => (c.1, c.2.1)
        · rw [List.mem_map] at hc1; rcases hc1 with ⟨c, hc, rfl⟩
          have hr0 : rem_r.count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hr =>
            hrem_r_no_c (c.1, c.2.1) hr (List.mem_map.mpr ⟨c, (hcsr_sub c hc).1, rfl⟩)
          simp only [rem_t, List.count_append, hct0, hr0]; omega
        · have hc1_0 := List.count_eq_zero.mpr hc1
          by_cases hcr : q ∈ cs_rem.map fun c => (c.1, c.2.2)
          · rw [List.mem_map] at hcr; rcases hcr with ⟨c, hc, rfl⟩
            have hnt_mem := (hcsr_sub c hc).2
            have hcs2_pos : 0 < (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.2) :=
              List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
            have hnt_pos := List.count_pos_iff.mpr hnt_mem
            have hnt_le1 := hnt_cnt1 c (hcsr_sub c hc).1
            have hne_0 : n_ext.flatten.count (c.1, c.2.2) = 0 := by omega
            simp only [rem_t, List.count_append, hct0]; omega
          · have hcr0 := List.count_eq_zero.mpr hcr
            simp only [rem_t, List.count_append, hct0]; omega
    obtain ⟨extNeed_t_canon, hrem_t_rm⟩ := removeSlotKeys?_of_count_le rem_t n_t.flatten hrem_t_le
    have hext_t_canon_cnt : ∀ q, extNeed_t.count q = extNeed_t_canon.count q := fun q => by
      have h1 := removeSlotKeys?_count hrem_n q
      have h2 := removeSlotKeys?_count hext_rm q
      have h3 := removeSlotKeys?_count hrem_rm q
      have h4 := removeSlotKeys?_count hrem_t_rm q
      have h5 := hcnt_n q
      have h6 := hcs_part q
      have h7 := hcs_part2 q
      simp only [rem_t, extNeed_t, ext_c, ext_c_t, rem_c, rem_c_t, List.count_append] at *
      omega
    have h_m_in_pre_ex : SlotMapExtendsExcept (coercions.map Prod.fst) m_in (preOf m_in) := fun k hnot v hm => by
      rw [hpre_out m_in k hnot]; exact hm
    have h_same_guard_pre : ∀ k ∈ t.guardKeys, (preOf m_in k).isSome = (m_in k).isSome := fun k hk => by
      have hnot : k ∉ coercions.map Prod.fst := fun hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce.symm ▸ hk))
      rw [hpre_out m_in k hnot]
    have hbypass_pre : ∀ b ∈ t.bypassReqs, BypassReady (preOf m_in) b := fun b hb =>
      (BypassReady.congr_of_done_and_none
        (fun k hk => hpre_out m_in k (hbp_g b hb k hk))
        (fun p _ => by
          by_cases hc : p.1 ∈ coercions.map Prod.fst
          · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
            rw [← hce]; exact hpre_none m_in c hc
          · simp [hpre_out m_in p.1 hc])).mpr (hbypass b hb)
    ihave Ht_pre := BackTreeRun_extends_except env ctx bridge L γt slotRes MSpecs t
      (over := coercions.map Prod.fst) h_m_in_pre_ex
      (fun k hk => by
        by_cases hc : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
          exact (hpre_none m_in c hc).mp hk
        · rwa [hpre_out m_in k hc] at hk)
      h_same_guard_pre
      (fun k hk hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce ▸ t.guardInKeys_sub_guardKeys hk)))
      (fun p hp hc => by
        exfalso
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce ▸ t.postOldOutPairs_fst_sub_guardKeys hp)))
      (fun b hb k hk => Or.inl (hbp_g b hb k hk))
      (fun b hb p hp hc => by
        exfalso
        exact hbp_g b hb p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hc)
      n_t o_t d_t $$ Ht
    icases (WireSlotBag_removeSlotKeys?_iff env ctx bridge L γt slotRes m_in hext_rm).1 $$ Hext with
      ⟨Hext_c, Hext_r⟩
    ihave Hext_c_pre := Hf $$ %m_in %cs_ext [] Hext_c
    · ipureintro; exact fun c hc => (hcsr_sub c (List.mem_filter.mp hc).1).1
    ihave Hext_r_pre := WireSlotBag_extends_except env ctx bridge L γt slotRes ext_r hext_r_no_c h_m_in_pre_ex $$ Hext_r
    ihave Hext_t := (WireSlotBag_append env ctx bridge L γt slotRes ext_c_t ext_r (preOf m_in)).mpr $$ [Hext_c_pre Hext_r_pre]
    · iframe Hext_c_pre Hext_r_pre
    ihave Hext_t_canon := (WireSlotBag_of_count_eq env ctx bridge L γt slotRes (preOf m_in)
      extNeed_t extNeed_t_canon hext_t_canon_cnt).1 $$ Hext_t
    let F_t := F ++ (coercions.map Prod.fst).filter fun k => (preOf m_in k).isNone
    have hFt_disj : SlotMapDisjoint (preOf m_in) F_t := SlotMapDisjoint.append_iff.mpr
      ⟨fun k hk => by
        by_cases hc : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
          exact (hpre_none m_in c hc).mpr (hF_disj c.1 hk)
        · rw [hpre_out m_in k hc]; exact hF_disj k hk,
       fun k hk => Option.isNone_iff_eq_none.mp (List.mem_filter.mp hk).2⟩
    have hFt_nw : ∀ k ∈ F_t, k ∉ t.writtenKeys := fun k hk hcw => by
      rcases List.mem_append.mp hk with h1 | h2
      · exact hF_nw k h1 hcw
      · have h2m := (List.mem_filter.mp h2).1
        rw [List.mem_map] at h2m; rcases h2m with ⟨c, hc, rfl⟩
        exact hc_ni c hc (List.mem_append_left _ (List.mem_append_right _ hcw))
    have hw_t_disj : SlotMapDisjoint (preOf m_in) watch := fun k hk => by
      by_cases hc : k ∈ coercions.map Prod.fst
      · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
        exact (hpre_none m_in c hc).mpr (hw_disj c.1 hk)
      · rw [hpre_out m_in k hc]; exact hw_disj k hk
    have hw_t_nr : ∀ k ∈ watch, k ∉ rem_t.map Prod.fst := fun k hk hkc => by
      rw [List.map_append, List.mem_append] at hkc
      rcases hkc with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨p, hp, rfl⟩
        rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩
        exact hw_nr c.1 hk (List.mem_map.mpr ⟨(c.1, c.2.1), hrem_c_in c hc, rfl⟩)
      · rw [List.mem_map] at hb; rcases hb with ⟨p, hp, rfl⟩
        have hp_rem : p ∈ remNeed := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrem_rm p; have := List.count_pos_iff.mpr hp; omega)
        exact hw_nr p.1 hk (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)
    have hrem_t_disj : SlotMapDisjoint (preOf m_in) (rem_t.map Prod.fst) := fun k hk => by
      have hm_none : m_in k = none := by
        rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
        rcases List.mem_append.mp hp with ha | hb
        · rw [List.mem_map] at ha; rcases ha with ⟨c, hc, rfl⟩
          exact hrem_disj c.1 (List.mem_map.mpr ⟨(c.1, c.2.1), hrem_c_in c hc, rfl⟩)
        · have hp_rem : p ∈ remNeed := List.count_pos_iff.mp (by
            have := removeSlotKeys?_count hrem_rm p; have := List.count_pos_iff.mpr hb; omega)
          exact hrem_disj p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)
      by_cases hc : k ∈ coercions.map Prod.fst
      · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩; exact (hpre_none m_in c hc).mpr hm_none
      · rw [hpre_out m_in k hc]; exact hm_none
    have hrem_t_ni : ∀ k ∈ rem_t.map Prod.fst, t.KeyNonInterf k := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hp with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨c, hc', rfl⟩
        have hco := (hcsr_sub c (List.mem_filter.mp hc').1).1
        exact ⟨fun h1 => hc_ni c hco (List.mem_append_left _ (List.mem_append_left _ h1)),
          fun h2 => absurd (BackTree.firedSet_sub_guardKeys t h2)
            fun hc2 => hc_ni c hco (List.mem_append_right _ hc2)⟩
      · have hp_rem : p ∈ remNeed := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrem_rm p; have := List.count_pos_iff.mpr hb; omega)
        exact hrem_ni p.1 (List.mem_map.mpr ⟨p, hp_rem, rfl⟩)
    have hrem_t_nd : (rem_t.map Prod.fst).Nodup := by
      have h1 : (rem_c_t.map Prod.fst).Nodup := by
        have hm : rem_c_t.map Prod.fst = cs_rem_part.map Prod.fst := by
          simp [rem_c_t, List.map_map, Function.comp_def]
        exact hm ▸ hcsr_nd.sublist (List.Sublist.map _ List.filter_sublist)
      have h2 : (rem_r.map Prod.fst).Nodup :=
        hrem_nd.sublist (List.Sublist.map _ (removeSlotKeys?_sublist hrem_rm))
      rw [show rem_t = rem_c_t ++ rem_r from rfl, List.map_append, List.nodup_append]
      refine ⟨h1, h2, fun k hk1 k' hk2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at hk1 hk2
      rcases hk1 with ⟨p₁, hp1, rfl⟩
      rcases hk2 with ⟨p₂, hp2, hk_eq⟩
      rw [List.mem_map] at hp1; rcases hp1 with ⟨c, hc, rfl⟩
      have hp1_rem : (c.1, c.2.1) ∈ remNeed := hrem_c_in c hc
      have hp2_rem : p₂ ∈ remNeed := (removeSlotKeys?_sublist hrem_rm).mem hp2
      have heqp := nodup_map_fst_eq hrem_nd hp2_rem hp1_rem hk_eq
      subst heqp
      have hcnt_rm := removeSlotKeys?_count hrem_rm (c.1, c.2.1)
      have hp2_pos := List.count_pos_iff.mpr hp2
      have hpc_pos : 0 < rem_c.count (c.1, c.2.1) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hnd_rem := nodup_count_le_one (nodup_of_nodup_map Prod.fst hrem_nd) (c.1, c.2.1)
      omega
    have hrem_t_out : ∀ p ∈ rem_t, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q := fun p hp q hq heq => by
      rcases List.mem_append.mp hp with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨c, hc, rfl⟩
        exact absurd heq (hc_ao c (hcsr_sub c (List.mem_filter.mp hc).1).1 q hq)
      · have hp_rem : p ∈ remNeed := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrem_rm p; have := List.count_pos_iff.mpr hb; omega)
        exact hrem_out p hp_rem q hq heq
    have hcnt_t_re : ∀ q, rem_t.count q = remSelf.count q + extEdge_t.count q := fun q => by
      have h1 := removeSlotKeys?_count hrem_rm q
      have h2 := removeSlotKeys?_count hed_rm q
      have h3 := hcnt_re q
      simp only [rem_t, extEdge_t, List.count_append] at *
      omega
    icases (BackTreeRun_unemOut_count_le_allOutKeys env ctx bridge L γt slotRes MSpecs t
        (preOf m_in) n_t o_t d_t) $$ Ht_pre with ⟨%hot_le_ao, Ht_pre⟩
    have hext_t_nao : ∀ p ∈ extEdge_t, p ∉ o_t.flatten := fun p hp ho => by
      rcases List.mem_append.mp hp with hct | her
      · rw [List.mem_map] at hct; rcases hct with ⟨c, hc, rfl⟩
        have h_ao : (c.1, c.2.2) ∈ t.allOutKeys := List.count_pos_iff.mp (Nat.lt_of_lt_of_le
          (List.count_pos_iff.mpr ho) (hot_le_ao _))
        exact hc_ao c (hcsr_sub c (List.mem_filter.mp hc).1).1 _ h_ao rfl
      · exact hext_nao p ((removeSlotKeys?_sublist hed_rm).mem her)
          (by simpa [BackKeyTree.flatten] using ho)
    irevert Hwp
    dsimp only [BackTree.fn]
    rw [hwrap_eq m_in, _root_.Aeneas.ITree.wpWith_bind_eq]
    iintro Hwp
    icases (ih (preOf m_in) n_t o_t d_t extNeed_t_canon rem_t remSelf extEdge_t F_t watch TermPost'
        (fun m' => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (pure (restoreOf m_in m')) Ψ)) $$
        [] Ht_pre Hpool Hext_t_canon Hwp with Hres
    · ipureintro; exact ⟨hFt_disj, hFt_nw, hw_t_disj, hw_ni, hw_t_nr, hrem_t_disj, hrem_t_ni,
        hrem_t_nd, hrem_t_out, hrem_t_rm, hp_t, hcnt_t_re, hext_t_nao, hbypass_pre⟩
    imod Hres with ⟨%m', ⟨%need_t', %unem_t', %d_t', %extNeed_t', %em', %rem_t', %remSelf', %extEdge_t',
        %⟨hext1, hFt_out, hw1_out, hrem_t'_disj, hrem_t'_ni, hrem_t'_nd, hrem_t'_sub, hrem_t'_ms, _,
          hem'_sub, hcnt1, hrm1', hp_t', hcnt1_re, hle1_re, hfin_t', hn1'_sub, hn1'_cnt,
          hunblock_t, hunblock_t_pres, hbypass_m', hbypass_raw_m', hnoempty_t, hzero_t, hunf_t, hq_t⟩,
        Ht', Hpool', Hext_t', Hem'⟩, Hwp_rest⟩
    rw [SlotMapDisjoint.append_iff] at hFt_out
    have hm'_c_eq : ∀ c ∈ coercions, m' c.1 = preOf m_in c.1 := fun c hc => by
      cases hp : preOf m_in c.1 with
      | none => exact hFt_out.2 c.1 (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, by simp [hp]⟩)
      | some v => exact hext1 c.1 v hp
    obtain ⟨hres_out, hres_in⟩ := hres_spec m_in m' hext1 hm'_c_eq
    let m_out := restoreOf m_in m'
    irevert Hwp_rest; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_rest
    imod Hwp_rest with HΨ
    have hext_tot : SlotMapExtends m_in m_out := fun k v hm => by
      by_cases hc : k ∈ coercions.map Prod.fst
      · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
        dsimp only [m_out]; rw [hres_in c hc]; exact hm
      · dsimp only [m_out]; rw [hres_out k hc]; exact hext1 k v ((hpre_out m_in k hc).symm ▸ hm)
    have hm'_res_ex : SlotMapExtendsExcept (coercions.map Prod.fst) m' m_out := fun k hk v hm => by
      dsimp only [m_out]; rw [hres_out k hk]; exact hm
    have hsame_guard_res : ∀ k ∈ t.guardKeys, (m_out k).isSome = (m' k).isSome := fun k hk => by
      have hnot : k ∉ coercions.map Prod.fst := fun hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce.symm ▸ hk))
      dsimp only [m_out]; rw [hres_out k hnot]
    have hbypass_out : ∀ b ∈ t.bypassReqs, BypassReady m_out b := fun b hb =>
      (BypassReady.congr_of_done_and_none
        (fun k hk => by dsimp only [m_out]; rw [hres_out k (hbp_g b hb k hk)])
        (fun p _ => by
          by_cases hc : p.1 ∈ coercions.map Prod.fst
          · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
            rw [← hce]; dsimp only [m_out]
            rw [hres_in c hc, hm'_c_eq c hc]
            exact (hpre_none m_in c hc).symm
          · dsimp only [m_out]; rw [hres_out p.1 hc])).mpr (hbypass_m' b hb)
    ihave Ht_res := BackTreeRun_extends_except env ctx bridge L γt slotRes MSpecs t
      (over := coercions.map Prod.fst) hm'_res_ex
      (fun k hk => by
        by_cases hc : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
          dsimp only [m_out] at hk; rw [hres_in c hc] at hk
          rw [hm'_c_eq c hc]; exact (hpre_none m_in c hc).mpr hk
        · dsimp only [m_out] at hk; rwa [hres_out k hc] at hk)
      hsame_guard_res
      (fun k hk hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce ▸ t.guardInKeys_sub_guardKeys hk)))
      (fun p hp hc => by
        exfalso
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce ▸ t.postOldOutPairs_fst_sub_guardKeys hp)))
      (fun b hb k hk => Or.inl (hbp_g b hb k hk))
      (fun b hb p hp hc => by
        exfalso
        exact hbp_g b hb p.1 (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hc)
      need_t' unem_t' d_t' $$ Ht'
    have hem'_no_c : ∀ p ∈ em', p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      exact hc_ao c hc p (hem'_sub p hp) hce
    ihave Hem_out := WireSlotBag_extends_except env ctx bridge L γt slotRes em' hem'_no_c hm'_res_ex $$ Hem'
    let cs_rem' := cs_rem.filter (fun c => need_t'.flatten.contains (c.1, c.2.2))
    let cs_ext' := cs_rem'.filter (fun c => extNeed_t'.contains (c.1, c.2.2))
    let cs_rem_part' := cs_rem'.filter (fun c => !extNeed_t'.contains (c.1, c.2.2))
    have hcsr'_sub : ∀ c ∈ cs_rem', c ∈ coercions ∧ (c.1, c.2.2) ∈ need_t'.flatten := fun c hc =>
      let hcf := List.mem_filter.mp hc
      ⟨(hcsr_sub c hcf.1).1, List.contains_iff_mem.mp hcf.2⟩
    have hcsr'_nd : (cs_rem'.map Prod.fst).Nodup :=
      hcsr_nd.sublist (List.Sublist.map _ List.filter_sublist)
    have hnt'_cnt1 : ∀ c ∈ coercions, need_t'.flatten.count (c.1, c.2.2) ≤ 1 := fun c hc => by
      have hni : (c.1, c.2.2).1 ∉ t.internalKeys := fun hi =>
        hc_ni c hc (List.mem_append_left _ (List.mem_append_left _ hi))
      exact Nat.le_trans (hn1'_cnt _ hni) (hnt_cnt1 c hc)
    have hnt'_c : ∀ c ∈ coercions, ∀ p ∈ need_t'.flatten, p.1 = c.1 → p = (c.1, c.2.2) := fun c hc p hp heq => by
      rcases hn1'_sub p hp with hp_nt | hp_int
      · exact hnt_c c hc p hp_nt heq
      · exact absurd (heq ▸ hp_int) fun hi => hc_ni c hc (List.mem_append_left _ (List.mem_append_left _ hi))
    have hnd_cs1' : (cs_rem'.map fun c => (c.1, c.2.1)).Nodup := by
      have hm : (cs_rem'.map fun c => (c.1, c.2.1)).map Prod.fst = cs_rem'.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      exact nodup_of_nodup_map Prod.fst (hm ▸ hcsr'_nd)
    have hnd_cs2' : (cs_rem'.map fun c => (c.1, c.2.2)).Nodup := by
      have hm : (cs_rem'.map fun c => (c.1, c.2.2)).map Prod.fst = cs_rem'.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      exact nodup_of_nodup_map Prod.fst (hm ▸ hcsr'_nd)
    have hcs_part' : ∀ q, (cs_rem'.map fun c => (c.1, c.2.1)).count q =
        (cs_ext'.map fun c => (c.1, c.2.1)).count q + (cs_rem_part'.map fun c => (c.1, c.2.1)).count q :=
      count_map_filter_split (fun c => extNeed_t'.contains (c.1, c.2.2)) (fun c => (c.1, c.2.1)) cs_rem'
    have hcs_part2' : ∀ q, (cs_rem'.map fun c => (c.1, c.2.2)).count q =
        (cs_ext'.map fun c => (c.1, c.2.2)).count q + (cs_rem_part'.map fun c => (c.1, c.2.2)).count q :=
      count_map_filter_split (fun c => extNeed_t'.contains (c.1, c.2.2)) (fun c => (c.1, c.2.2)) cs_rem'
    let ext_c' := cs_ext'.map fun c => (c.1, c.2.1)
    let ext_c_t' := cs_ext'.map fun c => (c.1, c.2.2)
    let rem_c' := cs_rem_part'.map fun c => (c.1, c.2.1)
    let rem_c_t' := cs_rem_part'.map fun c => (c.1, c.2.2)
    have hext_c_t'_le : ∀ q, ext_c_t'.count q ≤ extNeed_t'.count q := fun q => by
      by_cases hq : q ∈ ext_c_t'
      · have hnd : ext_c_t'.Nodup := hnd_cs2'.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : ext_c_t'.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have hmem : (c.1, c.2.2) ∈ extNeed_t' := List.contains_iff_mem.mp (List.mem_filter.mp hc).2
        have h2 := List.count_pos_iff.mpr hmem
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨ext_r', hext_rm'⟩ := removeSlotKeys?_of_count_le ext_c_t' extNeed_t' hext_c_t'_le
    have hext_r'_no_c : ∀ p ∈ ext_r', p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      have hp_ext : p ∈ extNeed_t' := (removeSlotKeys?_sublist hext_rm').mem hp
      have hp_nt' : p ∈ need_t'.flatten := List.count_pos_iff.mp (by
        have := removeSlotKeys?_count hrm1' p; have := List.count_pos_iff.mpr hp_ext; omega)
      have hpeq := hnt'_c c hc p hp_nt' hce.symm
      subst hpeq
      have hp_nt : (c.1, c.2.2) ∈ n_t.flatten := by
        rcases hn1'_sub (c.1, c.2.2) hp_nt' with h1 | h2
        · exact h1
        · exact absurd h2 fun hi => hc_ni c hc (List.mem_append_left _ (List.mem_append_left _ hi))
      have hc_csr : c ∈ cs_rem := hcsr_all c hc hp_nt
      have hc_csr' : c ∈ cs_rem' := List.mem_filter.mpr ⟨hc_csr, List.contains_iff_mem.mpr hp_nt'⟩
      have hc_ext' : c ∈ cs_ext' := List.mem_filter.mpr ⟨hc_csr', List.contains_iff_mem.mpr hp_ext⟩
      have hcnt_rm := removeSlotKeys?_count hext_rm' (c.1, c.2.2)
      have hp_pos := List.count_pos_iff.mpr hp
      have hc_pos : 0 < ext_c_t'.count (c.1, c.2.2) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc_ext', rfl⟩)
      have hle_n : extNeed_t'.count (c.1, c.2.2) ≤ need_t'.flatten.count (c.1, c.2.2) := by
        have := removeSlotKeys?_count hrm1' (c.1, c.2.2); omega
      have hle1 := hnt'_cnt1 c hc
      omega
    have hrem_c_t'_in : ∀ c ∈ cs_rem_part', (c.1, c.2.2) ∈ rem_t' := fun c hc => by
      have hcf := List.mem_filter.mp hc
      have hmem := (hcsr'_sub c hcf.1).2
      have h1 := removeSlotKeys?_count hrm1' (c.1, c.2.2)
      have h2 := List.count_pos_iff.mpr hmem
      have h3 : extNeed_t'.count (c.1, c.2.2) = 0 := List.count_eq_zero.mpr fun hm => by
        have hcf2 := (List.mem_filter.mp hc).2
        have hct : extNeed_t'.contains (c.1, c.2.2) = true := List.contains_iff_mem.mpr hm
        rw [hct] at hcf2; simp at hcf2
      exact List.count_pos_iff.mp (by omega)
    have hrem_c_t'_le : ∀ q, rem_c_t'.count q ≤ rem_t'.count q := fun q => by
      by_cases hq : q ∈ rem_c_t'
      · have hnd : rem_c_t'.Nodup := hnd_cs2'.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : rem_c_t'.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have h2 := List.count_pos_iff.mpr (hrem_c_t'_in c hc)
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨rem_r', hrem_rm'⟩ := removeSlotKeys?_of_count_le rem_c_t' rem_t' hrem_c_t'_le
    have hcsr_part'_eq : ∀ c, c ∈ cs_rem_part' ↔ c ∈ cs_rem_part := fun c => by
      constructor
      · intro hc
        have hcf := List.mem_filter.mp hc
        have hrem_mem := hrem_t'_sub (c.1, c.2.2) (hrem_c_t'_in c hc)
        have hnot_r : (c.1, c.2.2) ∉ rem_r := fun hm =>
          hrem_r_no_c (c.1, c.2.2) hm (List.mem_map.mpr ⟨c, (hcsr_sub c (List.mem_filter.mp hcf.1).1).1, rfl⟩)
        rcases List.mem_append.mp hrem_mem with hct | hr
        · rw [List.mem_map] at hct; rcases hct with ⟨c', hc', hce⟩
          have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' (List.mem_filter.mp hc').1).1
            (hcsr_sub c (List.mem_filter.mp hcf.1).1).1 (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce)
          subst heqc; exact hc'
        · exact absurd hr hnot_r
      · intro hc
        have hcf := List.mem_filter.mp hc
        have hcoer := (hcsr_sub c hcf.1).1
        have hm_none : m_in c.1 = none := hrem_disj c.1 (List.mem_map.mpr ⟨_, hrem_c_in c hc, rfl⟩)
        have hm'_none : m' c.1 = none := by
          rw [hm'_c_eq c hcoer]; exact (hpre_none m_in c hcoer).mpr hm_none
        have hmem_rem_t : (c.1, c.2.2) ∈ rem_t :=
          List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        have hmem_rem_t' : (c.1, c.2.2) ∈ rem_t' := by
          by_cases hm : (c.1, c.2.2) ∈ rem_t'
          · exact hm
          · have hs := hrem_t'_ms (c.1, c.2.2) hmem_rem_t hm
            rw [hm'_none] at hs; cases hs
        have hmem_nt' : (c.1, c.2.2) ∈ need_t'.flatten := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrm1' (c.1, c.2.2)
          have := List.count_pos_iff.mpr hmem_rem_t'; omega)
        have hnot_ext' : (c.1, c.2.2) ∉ extNeed_t' := fun hm => by
          have h1 := removeSlotKeys?_count hrm1' (c.1, c.2.2)
          have h2 := hnt'_cnt1 c hcoer
          have h3 := List.count_pos_iff.mpr hmem_rem_t'
          have h4 := List.count_pos_iff.mpr hm
          omega
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hcf.1, List.contains_iff_mem.mpr hmem_nt'⟩,
          by simp [hnot_ext']⟩
    have hrem_c'_cnt_eq : ∀ q, rem_c'.count q = rem_c.count q := fun q => by
      dsimp only [rem_c', rem_c]
      have hc1 : (cs_rem_part'.map fun c => (c.1, c.2.1)).Nodup :=
        hnd_cs1'.sublist (List.Sublist.map _ List.filter_sublist)
      have hc2 : (cs_rem_part.map fun c => (c.1, c.2.1)).Nodup :=
        hnd_cs1.sublist (List.Sublist.map _ List.filter_sublist)
      by_cases hmem : q ∈ cs_rem_part'.map fun c => (c.1, c.2.1)
      · have hmem2 : q ∈ cs_rem_part.map fun c => (c.1, c.2.1) := by
          rw [List.mem_map] at hmem ⊢; rcases hmem with ⟨c, hc, rfl⟩
          exact ⟨c, (hcsr_part'_eq c).mp hc, rfl⟩
        have h1 := nodup_count_le_one hc1 q; have h1p := List.count_pos_iff.mpr hmem
        have h2 := nodup_count_le_one hc2 q; have h2p := List.count_pos_iff.mpr hmem2
        omega
      · have hnot2 : q ∉ cs_rem_part.map fun c => (c.1, c.2.1) := fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc, rfl⟩
          exact hmem (List.mem_map.mpr ⟨c, (hcsr_part'_eq c).mpr hc, rfl⟩)
        rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hnot2]
    have hrem_c_t'_cnt_eq : ∀ q, rem_c_t'.count q = rem_c_t.count q := fun q => by
      dsimp only [rem_c_t', rem_c_t]
      have hc1 : (cs_rem_part'.map fun c => (c.1, c.2.2)).Nodup :=
        hnd_cs2'.sublist (List.Sublist.map _ List.filter_sublist)
      have hc2 : (cs_rem_part.map fun c => (c.1, c.2.2)).Nodup :=
        hnd_cs2.sublist (List.Sublist.map _ List.filter_sublist)
      by_cases hmem : q ∈ cs_rem_part'.map fun c => (c.1, c.2.2)
      · have hmem2 : q ∈ cs_rem_part.map fun c => (c.1, c.2.2) := by
          rw [List.mem_map] at hmem ⊢; rcases hmem with ⟨c, hc, rfl⟩
          exact ⟨c, (hcsr_part'_eq c).mp hc, rfl⟩
        have h1 := nodup_count_le_one hc1 q; have h1p := List.count_pos_iff.mpr hmem
        have h2 := nodup_count_le_one hc2 q; have h2p := List.count_pos_iff.mpr hmem2
        omega
      · have hnot2 : q ∉ cs_rem_part.map fun c => (c.1, c.2.2) := fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc, rfl⟩
          exact hmem (List.mem_map.mpr ⟨c, (hcsr_part'_eq c).mpr hc, rfl⟩)
        rw [List.count_eq_zero.mpr hmem, List.count_eq_zero.mpr hnot2]
    have hrem_r'_no_c : ∀ p ∈ rem_r', p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
      have hp_t' : p ∈ rem_t' := (removeSlotKeys?_sublist hrem_rm').mem hp
      have hp_t : p ∈ rem_t := hrem_t'_sub p hp_t'
      have hnot_r : p ∉ rem_r := fun hm => hrem_r_no_c p hm (hce ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
      rcases List.mem_append.mp hp_t with hct | hr
      · rw [List.mem_map] at hct; rcases hct with ⟨c', hc', rfl⟩
        have hc'' : c' ∈ cs_rem_part' := (hcsr_part'_eq c').mpr hc'
        have h1 := removeSlotKeys?_count hrem_rm' (c'.1, c'.2.2)
        have hp_pos := List.count_pos_iff.mpr hp
        have hct_pos : 0 < rem_c_t'.count (c'.1, c'.2.2) :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨c', hc'', rfl⟩)
        have hnd_rt := nodup_count_le_one (nodup_of_nodup_map Prod.fst hrem_t'_nd) (c'.1, c'.2.2)
        omega
      · exact absurd hr hnot_r
    have hed_c'_le : ∀ q, rem_c_t'.count q ≤ extEdge_t'.count q := fun q => by
      by_cases hq : q ∈ rem_c_t'
      · have hnd : rem_c_t'.Nodup := hnd_cs2'.sublist (List.Sublist.map _ List.filter_sublist)
        have h1 : rem_c_t'.count q ≤ 1 := nodup_count_le_one hnd q
        rw [List.mem_map] at hq; rcases hq with ⟨c, hc, rfl⟩
        have hcf := List.mem_filter.mp (List.mem_filter.mp hc).1
        have h_no_s : remSelf'.count (c.1, c.2.2) = 0 := List.count_eq_zero.mpr fun hm => by
          have := (hle1_re (c.1, c.2.2)).1
          have := List.count_eq_zero.mpr (hc_not_self c hcf.1).2
          have := List.count_pos_iff.mpr hm
          omega
        have h2 := hcnt1_re (c.1, c.2.2)
        have h3 := List.count_pos_iff.mpr (hrem_c_t'_in c hc)
        omega
      · rw [List.count_eq_zero.mpr hq]; exact Nat.zero_le _
    obtain ⟨ed_r', hed_rm'⟩ := removeSlotKeys?_of_count_le rem_c_t' extEdge_t' hed_c'_le
    have hed_r'_no_c : ∀ p ∈ ed_r', p.1 ∉ coercions.map Prod.fst := fun p hp hc => by
      have hp_ed : p ∈ extEdge_t' := (removeSlotKeys?_sublist hed_rm').mem hp
      have hp_t' : p ∈ rem_t' := List.count_pos_iff.mp (by
        have := hcnt1_re p; have := List.count_pos_iff.mpr hp_ed; omega)
      have hp_c : p ∈ rem_c_t' := by
        by_cases hm : p ∈ rem_c_t'
        · exact hm
        · have hnot_r : p ∉ rem_r' := fun hr => hrem_r'_no_c p hr hc
          have h1 := removeSlotKeys?_count hrem_rm' p
          have h2 := List.count_eq_zero.mpr hm
          have h3 := List.count_eq_zero.mpr hnot_r
          have h4 := List.count_pos_iff.mpr hp_t'
          omega
      have h1 := removeSlotKeys?_count hed_rm' p
      have h2 := hcnt1_re p
      have hp_pos := List.count_pos_iff.mpr hp
      have hc_pos := List.count_pos_iff.mpr hp_c
      have hnd_rt := nodup_count_le_one (nodup_of_nodup_map Prod.fst hrem_t'_nd) p
      omega
    icases (WireSlotBag_removeSlotKeys?_iff env ctx bridge L γt slotRes m' hext_rm').1 $$ Hext_t' with
      ⟨Hext_c_t', Hext_r'⟩
    ihave Hext_c' := Hb $$ %m_in %m' %cs_ext' [] Hext_c_t'
    · ipureintro
      exact ⟨(fun c hc => (hcsr'_sub c (List.mem_filter.mp hc).1).1), hext1, hm'_c_eq⟩
    ihave Hext_r'_out := WireSlotBag_extends_except env ctx bridge L γt slotRes ext_r' hext_r'_no_c hm'_res_ex $$ Hext_r'
    let extNeed' := ext_c' ++ ext_r'
    let remNeed' := rem_c' ++ rem_r'
    let extEdge'_wrap := rem_c' ++ ed_r'
    let n_ext' := BackKeyTree.leaf (remNeed' ++ extNeed')
    ihave Hext_out := (WireSlotBag_append env ctx bridge L γt slotRes ext_c' ext_r' m_out).mpr $$ [Hext_c' Hext_r'_out]
    · iframe Hext_c' Hext_r'_out
    have hrm_wrap : removeSlotKeys? remNeed' (BackKeyTree.scopedPreWrap n_ext' need_t').flatten = some extNeed' := by
      simpa [BackKeyTree.flatten, n_ext'] using removeSlotKeys?_append_self remNeed' extNeed'
    have hn_ext'_cnt : ∀ q, n_ext'.flatten.count q + (cs_rem'.map fun c => (c.1, c.2.2)).count q =
        need_t'.flatten.count q + (cs_rem'.map fun c => (c.1, c.2.1)).count q := fun q => by
      have h1 := hcs_part' q
      have h2 := hcs_part2' q
      have h3 := removeSlotKeys?_count hrm1' q
      have h4 := removeSlotKeys?_count hext_rm' q
      have h5 := removeSlotKeys?_count hrem_rm' q
      simp only [n_ext', BackKeyTree.flatten, List.count_append, remNeed', extNeed',
        ext_c', ext_c_t', rem_c', rem_c_t'] at *
      omega
    have hF_out_wrap : SlotMapDisjoint m_out F := fun k hk => by
      by_cases hc : k ∈ coercions.map Prod.fst
      · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
        dsimp only [m_out]; rw [hres_in c hc]; exact hF_disj c.1 hk
      · dsimp only [m_out]; rw [hres_out k hc]; exact hFt_out.1 k hk
    have hw_out_wrap : ∀ k ∈ watch, m_out k = none ∨ k ∈ em'.map Prod.fst := fun k hk => by
      rcases hw1_out k hk with hnone | hmem
      · left
        by_cases hc : k ∈ coercions.map Prod.fst
        · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
          dsimp only [m_out]; rw [hres_in c hc]; exact hw_disj c.1 hk
        · dsimp only [m_out]; rw [hres_out k hc]; exact hnone
      · exact Or.inr hmem
    have hrem_out_disj : SlotMapDisjoint m_out (remNeed'.map Prod.fst) := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hp with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨c, hc, rfl⟩
        have hc_rp := (hcsr_part'_eq c).mp hc
        dsimp only [m_out]; rw [hres_in c (hcsr_sub c (List.mem_filter.mp hc_rp).1).1]
        exact hrem_disj c.1 (List.mem_map.mpr ⟨_, hrem_c_in c hc_rp, rfl⟩)
      · have hp_t' : p ∈ rem_t' := (removeSlotKeys?_sublist hrem_rm').mem hb
        dsimp only [m_out]; rw [hres_out p.1 (hrem_r'_no_c p hb)]
        exact hrem_t'_disj p.1 (List.mem_map.mpr ⟨p, hp_t', rfl⟩)
    have hrem'_ni_wrap : ∀ k ∈ remNeed'.map Prod.fst,
        (BackTree.scopedPreWrap wrapFn coercions t).KeyNonInterf k := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hp with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨c, hc, rfl⟩
        exact hrem_t'_ni c.1 (List.mem_map.mpr ⟨(c.1, c.2.2), hrem_c_t'_in c hc, rfl⟩)
      · exact hrem_t'_ni p.1 (List.mem_map.mpr ⟨p, (removeSlotKeys?_sublist hrem_rm').mem hb, rfl⟩)
    have hrem'_nd_wrap : (remNeed'.map Prod.fst).Nodup := by
      have h1 : (rem_c'.map Prod.fst).Nodup := by
        have hm : rem_c'.map Prod.fst = cs_rem_part'.map Prod.fst := by
          simp [rem_c', List.map_map, Function.comp_def]
        exact hm ▸ hcsr'_nd.sublist (List.Sublist.map _ List.filter_sublist)
      have h2 : (rem_r'.map Prod.fst).Nodup :=
        hrem_t'_nd.sublist (List.Sublist.map _ (removeSlotKeys?_sublist hrem_rm'))
      rw [show remNeed' = rem_c' ++ rem_r' from rfl, List.map_append, List.nodup_append]
      refine ⟨h1, h2, fun k hk1 k' hk2 heq => ?_⟩
      subst heq
      rw [List.mem_map] at hk1 hk2
      rcases hk1 with ⟨p₁, hp1, rfl⟩; rcases hk2 with ⟨p₂, hp2, hk_eq⟩
      rw [List.mem_map] at hp1; rcases hp1 with ⟨c, hc, rfl⟩
      exact hrem_r'_no_c p₂ hp2 (hk_eq ▸ List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc).1).1, rfl⟩)
    have hrem'_sub_wrap : ∀ p ∈ remNeed', p ∈ remNeed := fun p hp => by
      rcases List.mem_append.mp hp with ha | hb
      · rw [List.mem_map] at ha; rcases ha with ⟨c, hc, rfl⟩
        exact hrem_c_in c ((hcsr_part'_eq c).mp hc)
      · have hp_t : p ∈ rem_t := hrem_t'_sub p ((removeSlotKeys?_sublist hrem_rm').mem hb)
        rcases List.mem_append.mp hp_t with hct | hr
        · rw [List.mem_map] at hct; rcases hct with ⟨c, hc, hce⟩
          exact absurd (hce ▸ List.mem_map.mpr ⟨c, (hcsr_sub c (List.mem_filter.mp hc).1).1, rfl⟩)
            (hrem_r'_no_c p hb)
        · exact (removeSlotKeys?_sublist hrem_rm).mem hr
    have hrem'_ms_wrap : ∀ p ∈ remNeed, p ∉ remNeed' → (m_out p.1).isSome = true := fun p hp hnot => by
      by_cases hc : p.1 ∈ coercions.map Prod.fst
      · exfalso
        rw [List.mem_map] at hc; rcases hc with ⟨c, hc, hce⟩
        have hp_not_r : p ∉ rem_r := fun hm => hrem_r_no_c p hm (hce ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
        have hp_c : p ∈ rem_c := by
          have h1 := removeSlotKeys?_count hrem_rm p
          have h2 := List.count_eq_zero.mpr hp_not_r
          have h3 := List.count_pos_iff.mpr hp
          exact List.count_pos_iff.mp (by omega)
        rw [List.mem_map] at hp_c; rcases hp_c with ⟨c', hc', rfl⟩
        exact hnot (List.mem_append_left _ (List.mem_map.mpr ⟨c', (hcsr_part'_eq c').mpr hc', rfl⟩))
      · have hp_not_c : p ∉ rem_c := fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', rfl⟩
          exact hc (List.mem_map.mpr ⟨c, (hcsr_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
        have hp_r : p ∈ rem_r := by
          have h1 := removeSlotKeys?_count hrem_rm p
          have h2 := List.count_eq_zero.mpr hp_not_c
          have h3 := List.count_pos_iff.mpr hp
          exact List.count_pos_iff.mp (by omega)
        have hp_t : p ∈ rem_t := List.mem_append_right _ hp_r
        have hp_not_t' : p ∉ rem_t' := fun hm => by
          have hp_not_ct' : p ∉ rem_c_t' := fun hct => by
            rw [List.mem_map] at hct; rcases hct with ⟨c, hc', rfl⟩
            exact hc (List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
          have h1 := removeSlotKeys?_count hrem_rm' p
          have h2 := List.count_eq_zero.mpr hp_not_ct'
          have h3 := List.count_pos_iff.mpr hm
          exact hnot (List.mem_append_right _ (List.count_pos_iff.mp (by omega)))
        have hs := hrem_t'_ms p hp_t hp_not_t'
        dsimp only [m_out]; rw [hres_out p.1 hc]; exact hs
    have hcnt_wrap : ∀ q, remNeed'.count q ≤ remNeed.count q ∧
        (remNeed.count q - remNeed'.count q) + (BackKeyTree.scopedPreWrap unem_t' unem_t').flatten.count q + em'.count q =
          (BackKeyTree.scopedPreWrap o_t o_t).flatten.count q := fun q => by
      have h1 := removeSlotKeys?_count hrem_rm q
      have h2 := removeSlotKeys?_count hrem_rm' q
      have h3 := hcnt1 q
      have h4 := hrem_c'_cnt_eq q
      have h5 := hrem_c_t'_cnt_eq q
      simp only [BackKeyTree.flatten, remNeed', rem_t, List.count_append] at *
      omega
    have hplan_wrap : BackTreePlan (.scopedPreWrap wrapFn coercions t) remSelf'
        (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t') :=
      .scopedPreWrap wrapFn coercions cs_rem' hp_t' (fun c hc =>
        ⟨(hcsr'_sub c hc).1,
         fun hm => (hc_not_self c (List.mem_filter.mp hc).1).1 (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle1_re _).1)),
         fun hm => (hc_not_self c (List.mem_filter.mp hc).1).2 (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle1_re _).1))⟩)
        hn_ext'_cnt
    have hcnt_re_wrap : ∀ q, remNeed'.count q = remSelf'.count q + extEdge'_wrap.count q := fun q => by
      have h1 := removeSlotKeys?_count hrem_rm' q
      have h2 := removeSlotKeys?_count hed_rm' q
      have h3 := hcnt1_re q
      simp only [remNeed', extEdge'_wrap, List.count_append] at *
      omega
    have hle_re_wrap : ∀ q, remSelf'.count q ≤ remSelf.count q ∧ extEdge'_wrap.count q ≤ extEdge.count q := fun q => by
      have h1 := (hle1_re q).1
      have h2 := (hle1_re q).2
      have h3 := removeSlotKeys?_count hed_rm q
      have h4 := removeSlotKeys?_count hed_rm' q
      have h5 := hrem_c'_cnt_eq q
      have h6 := hrem_c_t'_cnt_eq q
      simp only [extEdge_t, extEdge'_wrap, List.count_append] at *
      omega
    have hn_sub_wrap : ∀ p, p ∈ (BackKeyTree.scopedPreWrap n_ext' need_t').flatten →
        p ∈ (BackKeyTree.scopedPreWrap n_ext n_t).flatten ∨
          p.1 ∈ (BackTree.scopedPreWrap wrapFn coercions t).internalKeys := fun p hp => by
      simp only [BackKeyTree.flatten, n_ext', remNeed', extNeed', List.mem_append] at hp
      rcases hp with (hrc | hrr) | (hec | her)
      · rw [List.mem_map] at hrc; rcases hrc with ⟨c, hc, rfl⟩
        left
        have hc_rp := (hcsr_part'_eq c).mp hc
        have hrem_mem := hrem_c_in c hc_rp
        exact List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrem_n (c.1, c.2.1)
          have := List.count_pos_iff.mpr hrem_mem
          simp only [BackKeyTree.flatten] at *; omega)
      · have hp_not_c := hrem_r'_no_c p hrr
        have hp_nt' : p ∈ need_t'.flatten := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrm1' p
          have := List.count_pos_iff.mpr ((removeSlotKeys?_sublist hrem_rm').mem hrr); omega)
        rcases hn1'_sub p hp_nt' with hp_nt | hp_int
        · left
          have h0 : (cs_rem.map fun c => (c.1, c.2.2)).count p = 0 := List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hce⟩
            exact hp_not_c (hce ▸ List.mem_map.mpr ⟨c, (hcsr_sub c hc).1, rfl⟩)
          exact List.count_pos_iff.mp (by
            have := hcnt_n p; have := List.count_pos_iff.mpr hp_nt
            simp only [BackKeyTree.flatten]; omega)
        · exact Or.inr hp_int
      · rw [List.mem_map] at hec; rcases hec with ⟨c, hc, rfl⟩
        left
        have hcf := List.mem_filter.mp hc
        have hc_csr := (List.mem_filter.mp hcf.1).1
        have h1 := hcnt_n (c.1, c.2.1)
        have hc1_pos : 0 < (cs_rem.map fun c => (c.1, c.2.1)).count (c.1, c.2.1) :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc_csr, rfl⟩)
        have hcoer := (hcsr_sub c hc_csr).1
        have hc2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count (c.1, c.2.1) = 0 :=
          List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c', hc', hce'⟩
            have heqc := nodup_map_fst_eq hnd_c (hcsr_sub c' hc').1 hcoer (congrArg (Prod.fst : BackSlotKey × SymTy → BackSlotKey) hce')
            rw [heqc] at hce'; exact hne_c c hcoer (congrArg Prod.snd hce').symm
        exact List.count_pos_iff.mp (by simp only [BackKeyTree.flatten]; omega)
      · have hp_not_c := hext_r'_no_c p her
        have hp_nt' : p ∈ need_t'.flatten := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hrm1' p
          have := List.count_pos_iff.mpr ((removeSlotKeys?_sublist hext_rm').mem her); omega)
        rcases hn1'_sub p hp_nt' with hp_nt | hp_int
        · left
          have h0 : (cs_rem.map fun c => (c.1, c.2.2)).count p = 0 := List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hce⟩
            exact hp_not_c (hce ▸ List.mem_map.mpr ⟨c, (hcsr_sub c hc).1, rfl⟩)
          exact List.count_pos_iff.mp (by
            have := hcnt_n p; have := List.count_pos_iff.mpr hp_nt
            simp only [BackKeyTree.flatten]; omega)
        · exact Or.inr hp_int
    have hn_cnt_wrap : ∀ p, p.1 ∉ (BackTree.scopedPreWrap wrapFn coercions t).internalKeys →
        (BackKeyTree.scopedPreWrap n_ext' need_t').flatten.count p ≤
          (BackKeyTree.scopedPreWrap n_ext n_t).flatten.count p := fun p hp => by
      by_cases hc : p.1 ∈ coercions.map Prod.fst
      · have hr_0 : rem_r'.count p = 0 := List.count_eq_zero.mpr fun hm => hrem_r'_no_c p hm hc
        have he_0 : ext_r'.count p = 0 := List.count_eq_zero.mpr fun hm => hext_r'_no_c p hm hc
        have hpart := hcs_part' p
        have hcsr_le : (cs_rem'.map fun c => (c.1, c.2.1)).count p ≤ (cs_rem.map fun c => (c.1, c.2.1)).count p :=
          List.Sublist.count_le p (List.Sublist.map (fun c => (c.1, c.2.1)) (List.filter_sublist (l := cs_rem)))
        have hrem_c_le := removeSlotKeys?_count hrem_rm p
        have hext_c_le' := removeSlotKeys?_count hext_rm p
        have hrm_n := removeSlotKeys?_count hrem_n p
        have hpart0 := hcs_part p
        simp only [BackKeyTree.flatten, n_ext', remNeed', extNeed', ext_c', rem_c', ext_c, rem_c, List.count_append] at *
        omega
      · have hrc_0 : rem_c'.count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', rfl⟩
          exact hc (List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
        have hec_0 : ext_c'.count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', rfl⟩
          exact hc (List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
        have hrct_0 : rem_c_t'.count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', rfl⟩
          exact hc (List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
        have hect_0 : ext_c_t'.count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', rfl⟩
          exact hc (List.mem_map.mpr ⟨c, (hcsr'_sub c (List.mem_filter.mp hc').1).1, rfl⟩)
        have hcs1_0 : (cs_rem.map fun c => (c.1, c.2.1)).count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', hce⟩
          exact hc (hce ▸ List.mem_map.mpr ⟨c, (hcsr_sub c hc').1, rfl⟩)
        have hcs2_0 : (cs_rem.map fun c => (c.1, c.2.2)).count p = 0 := List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc', hce⟩
          exact hc (hce ▸ List.mem_map.mpr ⟨c, (hcsr_sub c hc').1, rfl⟩)
        have h1 := removeSlotKeys?_count hrem_rm' p
        have h2 := removeSlotKeys?_count hext_rm' p
        have h3 := removeSlotKeys?_count hrm1' p
        have h4 := hn1'_cnt p hp
        have h5 := hcnt_n p
        simp only [BackKeyTree.flatten, n_ext', remNeed', extNeed', List.count_append] at *
        omega
    have hed_sub_blocked : ∀ blocked : List (BackSlotKey × SymTy), (∀ p ∈ extEdge, p ∈ blocked) →
        ∀ p ∈ extEdge_t, p ∈ blocked.map (fwdCoerce coercions) := fun blocked hb p hp => by
      rcases List.mem_append.mp hp with hct | her
      · rw [List.mem_map] at hct; rcases hct with ⟨c, hc, rfl⟩
        have hc1_mem : (c.1, c.2.1) ∈ extEdge := List.count_pos_iff.mp (by
          have := removeSlotKeys?_count hed_rm (c.1, c.2.1)
          have hpos_rc : 0 < rem_c.count (c.1, c.2.1) :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
          omega)
        have hcoer := (hcsr_sub c (List.mem_filter.mp hc).1).1
        rw [← fwdCoerce_eq_of_mem hnd_c hcoer]
        exact List.mem_map.mpr ⟨(c.1, c.2.1), hb _ hc1_mem, rfl⟩
      · have hp_ed : p ∈ extEdge := (removeSlotKeys?_sublist hed_rm).mem her
        have hp_not_c : p.1 ∉ coercions.map Prod.fst := fun hcm => by
          have h1 := hcnt_re p
          have h2 := removeSlotKeys?_count hed_rm p
          have h3 := removeSlotKeys?_count hrem_rm p
          have h4 : rem_r.count p = 0 := List.count_eq_zero.mpr fun hm => hrem_r_no_c p hm hcm
          have h5 := List.count_pos_iff.mpr her
          omega
        rw [← fwdCoerce_eq_self_of_not_mem coercions hp_not_c]
        exact List.mem_map.mpr ⟨p, hb p hp_ed, rfl⟩
    have hext_ed_nil : extEdge = [] → extEdge_t = [] := fun hed_nil => by
      have hrm_nil : rem_c = [] := list_eq_nil_of_count_zero rem_c fun q => by
        have := removeSlotKeys?_count hed_rm q; rw [hed_nil] at this; simp at this; omega
      have hcsrp_nil : cs_rem_part = [] := by
        cases hsp : cs_rem_part with
        | nil => rfl
        | cons c _ => simp [rem_c, hsp] at hrm_nil
      exact list_eq_nil_of_count_zero extEdge_t fun q => by
        have := removeSlotKeys?_count hed_rm q
        have := List.count_eq_zero.mpr (by rw [hed_nil]; simp : q ∉ extEdge)
        simp only [extEdge_t, rem_c_t, rem_c, hcsrp_nil, List.map_nil, List.nil_append] at *
        omega
    have hunblock_wrap : ∀ blocked readyOut, (∀ p ∈ extEdge, p ∈ blocked) →
        BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t)
          remSelf (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked readyOut →
        ∀ q ∈ readyOut, (BackKeyTree.scopedPreWrap unem_t' unem_t').flatten.count q = 0 := by
      intro blocked readyOut hblocked hu
      have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
          {b ro : List (BackSlotKey × SymTy)},
          BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
          (∀ p ∈ extEdge, p ∈ b) →
          t₀ = .scopedPreWrap wrapFn coercions t →
          rs = remSelf → nt₀ = .scopedPreWrap n_ext n_t → ot₀ = .scopedPreWrap o_t o_t →
          ∀ q ∈ ro, unem_t'.flatten.count q = 0 := by
        intro t₀ rs nt₀ ot₀ b ro hu
        induction hu with
        | nil => intro _ _ _ _ _ _ hq; cases hq
        | empty_blocked =>
          intro hb _ _ _ _ _ _
          have hed_nil : extEdge = [] := by
            cases extEdge with | nil => rfl | cons p _ => exact absurd (hb p (.head _)) (by simp)
          obtain ⟨_, _, ho⟩ := hfin_t' (hext_ed_nil hed_nil); rw [ho, List.count_nil]
        | mono_ready hs _ ih_u => exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
        | append _ _ ih1 ih2 => exact fun hb ht hrs hnt hot q hq =>
            (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
        | scopedPreWrap h1 =>
          intro hb ht hrs hnt hot q hq
          cases ht; cases hrs; cases hnt; cases hot
          exact hunblock_t _ _ (hed_sub_blocked _ hb) h1 q hq
        | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
        | postWrapTrue _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
        | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
          intro _ ht _ _ _; cases ht
      exact hgen hu hblocked rfl rfl rfl rfl
    have hunblock_pres_wrap : ∀ blocked₀ readyOut,
        BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t)
          remSelf (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked₀ readyOut →
        BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t)
          remSelf' (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t') blocked₀
          (readyOut.filter ((BackKeyTree.scopedPreWrap unem_t' unem_t').flatten.contains ·)) := by
      intro blocked₀ readyOut hu
      have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
          {b ro : List (BackSlotKey × SymTy)},
          BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
          t₀ = .scopedPreWrap wrapFn coercions t →
          rs = remSelf → nt₀ = .scopedPreWrap n_ext n_t → ot₀ = .scopedPreWrap o_t o_t →
          BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t)
            remSelf' (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t') b
            (ro.filter (unem_t'.flatten.contains ·)) := by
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
        | scopedPreWrap h1 =>
          intro ht hrs hnt hot
          cases ht; cases hrs; cases hnt; cases hot
          exact .scopedPreWrap (hunblock_t_pres _ _ h1)
        | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
        | postWrapTrue _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
        | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
          intro ht _ _ _; cases ht
      exact hgen hu rfl rfl rfl rfl
    have hzero_out : SlotMapAllFired m_out t.zeroInFiredKeys := fun k hk => by
      have hnot : k ∉ coercions.map Prod.fst := fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, hce⟩
        exact hc_ni c hc (List.mem_append_right _ (hce.symm ▸ t.zeroInFiredKeys_sub_guardKeys hk))
      dsimp only [m_out]; rw [hres_out k hnot]; exact hzero_t k hk
    have hm'_sub_mout : ∀ k, (m' k).isSome = true → (m_out k).isSome = true := fun k hk => by
      by_cases hc : k ∈ coercions.map Prod.fst
      · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
        dsimp only [m_out]; rw [hres_in c hc]; rw [hm'_c_eq c hc] at hk
        cases hm : m_in c.1 with
        | none => rw [(hpre_none m_in c hc).mpr hm] at hk; cases hk
        | some _ => simp
      · dsimp only [m_out]; rw [hres_out k hc]; exact hk
    have hquiesc_wrap :
        ∀ (m_unf : SlotValMap ctx) (r_unf blocked₀ readyOut : List (BackSlotKey × SymTy)),
          (BackTree.scopedPreWrap wrapFn coercions t).UnfiredHasRem m_unf r_unf
            (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) →
          (∀ k, (m_unf k).isSome = true → (m_in k).isSome = true) →
          (∀ p ∈ r_unf, p ∈ remNeed ∨ p ∈ blocked₀) →
          BackTreeUnblockedOut (.scopedPreWrap wrapFn coercions t) remSelf
            (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t) blocked₀ readyOut →
          ∀ q ∈ readyOut, em'.count q = 0 := by
      intro m_unf r_unf blocked₀ readyOut hunf hm_sub hr_sub hu q hq
      rcases hunf with ⟨ho_nil, _⟩ | hunf_t0
      · exact absurd (hu.sub_out q hq) (by rw [ho_nil]; simp)
      · have hm_pre_sub : ∀ k, (m_unf k).isSome = true → (preOf m_in k).isSome = true := fun k hk => by
          have hm1 := hm_sub k hk
          by_cases hc : k ∈ coercions.map Prod.fst
          · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
            cases hp : preOf m_in c.1 with
            | none => rw [(hpre_none m_in c hc).mp hp] at hm1; cases hm1
            | some _ => simp
          · rw [hpre_out m_in k hc]; exact hm1
        have hrem_map : ∀ p ∈ remNeed, fwdCoerce coercions p ∈ rem_t := fun p hp => by
          by_cases hc : p ∈ rem_c
          · rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
            rw [fwdCoerce_eq_of_mem hnd_c (hcsr_sub c (List.mem_filter.mp hc).1).1]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
          · have hp_r : p ∈ rem_r := List.count_pos_iff.mp (by
              have := removeSlotKeys?_count hrem_rm p; have := List.count_eq_zero.mpr hc
              have := List.count_pos_iff.mpr hp; omega)
            rw [fwdCoerce_eq_self_of_not_mem coercions (hrem_r_no_c p hp_r)]
            exact List.mem_append_right _ hp_r
        let r_unf_t := (r_unf.filter (n_ext.flatten.contains ·)).map (fwdCoerce coercions)
        have hr_t_sub : ∀ p ∈ r_unf_t, p ∈ rem_t ∨ p ∈ blocked₀.map (fwdCoerce coercions) := by
          intro p hp
          rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
          exact (hr_sub a (List.mem_filter.mp ha).1).imp (hrem_map a)
            fun hb => List.mem_map.mpr ⟨a, hb, rfl⟩
        have hgen : ∀ {t₀ : BackTree ctx GF} {rs : List (BackSlotKey × SymTy)} {nt₀ ot₀ : BackKeyTree}
            {b ro : List (BackSlotKey × SymTy)},
            BackTreeUnblockedOut t₀ rs nt₀ ot₀ b ro →
            (∀ p ∈ r_unf_t, p ∈ rem_t ∨ p ∈ b.map (fwdCoerce coercions)) →
            t₀ = .scopedPreWrap wrapFn coercions t →
            rs = remSelf → nt₀ = .scopedPreWrap n_ext n_t → ot₀ = .scopedPreWrap o_t o_t →
            ∀ q ∈ ro, em'.count q = 0 := by
          intro t₀ rs nt₀ ot₀ b ro hu_ind
          induction hu_ind with
          | nil => intro _ _ _ _ _ _ hq; cases hq
          | empty_blocked =>
            intro hb ht hrs hnt hot q hq
            cases ht; cases hrs; cases hnt; cases hot
            exact hq_t m_unf r_unf_t [] o_t.flatten hunf_t0 hm_pre_sub
              (fun p hp => by simpa using hb p hp) .empty_blocked q hq
          | mono_ready hs _ ih_u =>
            exact fun hb ht hrs hnt hot q hq => ih_u hb ht hrs hnt hot q (hs q hq)
          | append _ _ ih1 ih2 =>
            exact fun hb ht hrs hnt hot q hq =>
              (List.mem_append.mp hq).elim (ih1 hb ht hrs hnt hot q) (ih2 hb ht hrs hnt hot q)
          | scopedPreWrap h1 =>
            intro hb ht hrs hnt hot q hq
            cases ht; cases hrs; cases hnt; cases hot
            exact hq_t m_unf r_unf_t _ _ hunf_t0 hm_pre_sub hb h1 q hq
          | leaf _ | preWrapFalse _ _ | preWrapTrue _ | postWrapFalse _ _ _ | postWrapFalse_conv _ _
          | postWrapTrue _ | compose_left _ _ _ _ _ _ _ | compose_right _ _ _ _ _ _ _ _
          | seq_left _ _ _ _ _ _ _ | seq_right _ _ _ _ _ _ _ _ =>
            intro _ ht _ _ _; cases ht
        exact hgen hu hr_t_sub rfl rfl rfl rfl q hq
    cases d_t'
    · have hunf_wrap : (BackTree.scopedPreWrap wrapFn coercions t).UnfiredHasRem m_out remNeed'
          (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t') := by
        unfold BackTree.UnfiredHasRem; refine Or.inr ?_
        refine hunf_t.mono hm'_sub_mout (fun p hp => ?_)
        have hcnt_p : 0 < rem_c_t'.count p + rem_r'.count p := by
          have := removeSlotKeys?_count hrem_rm' p; have := List.count_pos_iff.mpr hp; omega
        have hp_rem : p ∈ remNeed'.map (fwdCoerce coercions) := by
          by_cases hct : p ∈ rem_c_t'
          · rw [List.mem_map] at hct; rcases hct with ⟨c, hc, rfl⟩
            rw [← fwdCoerce_eq_of_mem hnd_c (hcsr'_sub c (List.mem_filter.mp hc).1).1]
            exact List.mem_map.mpr ⟨(c.1, c.2.1), List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩), rfl⟩
          · have hr : p ∈ rem_r' := List.count_pos_iff.mp (by
              have := List.count_eq_zero.mpr hct; omega)
            rw [← fwdCoerce_eq_self_of_not_mem coercions (hrem_r'_no_c p hr)]
            exact List.mem_map.mpr ⟨p, List.mem_append_right _ hr, rfl⟩
        rw [List.mem_map] at hp_rem; rcases hp_rem with ⟨a, ha, rfl⟩
        refine List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩
        exact List.contains_iff_mem.mpr (by simp only [n_ext', BackKeyTree.flatten]; exact List.mem_append_left _ ha)
      imodintro
      iexists m_out
      isplitr [HΨ]
      · iexists (.scopedPreWrap n_ext' need_t'), (.scopedPreWrap unem_t' unem_t'), false,
          extNeed', em', remNeed', remSelf', extEdge'_wrap
        isplitr
        · ipureintro; exact ⟨hext_tot, hF_out_wrap, hw_out_wrap, hrem_out_disj, hrem'_ni_wrap, hrem'_nd_wrap,
            hrem'_sub_wrap, hrem'_ms_wrap, (fun hc => by cases hc), hem'_sub, hcnt_wrap, hrm_wrap,
            hplan_wrap, hcnt_re_wrap, hle_re_wrap,
            (fun hed_nil => by obtain ⟨hc, _⟩ := hfin_t' (hext_ed_nil hed_nil); cases hc),
            hn_sub_wrap, hn_cnt_wrap, hunblock_wrap, hunblock_pres_wrap, hbypass_out,
            (fun b hb => by
              simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
              have hno_b : ∀ k ∈ b.guardKeys, k ∉ coercions.map Prod.fst := fun k hk hc => by
                have hall := List.all_eq_true.mp hb.2 k hk
                exact absurd hc (by simpa using hall)
              exact bypassReady_of_extends_except_pair (ctx := ctx) hm'_res_ex hno_b
                (fun k hk => by dsimp only [m_out]; rw [hres_out k (hno_b k hk)])
                (hbypass_raw_m' b hb.1)),
            hnoempty_t, hzero_out, hunf_wrap, hquiesc_wrap⟩
        isplitl [Ht_res]
        · iapply (BackTreeRun_scopedPreWrap_false_mpr env ctx bridge L γt slotRes MSpecs m_out
              wrapFn coercions t (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t'))
          iexists n_ext', need_t', unem_t', false, cs_rem', preOf, restoreOf
          isplitr
          · ipureintro; exact ⟨rfl, rfl, hnd_c, hne_c, hc_ni, hc_ao, hbp_g, hcsr'_sub,
              (fun c hc hc_nt' => List.mem_filter.mpr ⟨hcsr_all c hc (by
                rcases hn1'_sub (c.1, c.2.2) hc_nt' with h1 | h2
                · exact h1
                · exact absurd h2 fun hi => hc_ni c hc (List.mem_append_left _ (List.mem_append_left _ hi))),
                List.contains_iff_mem.mpr hc_nt'⟩),
              hcsr'_nd, hnt'_c, hnt'_cnt1, hn_ext'_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩
          isplitl []; · imodintro; iexact Hf
          isplitl []; · imodintro; iexact Hb
          iexact Ht_res
        iframe Hpool' Hext_out Hem_out
      · iexact HΨ
    · icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
            t m_out need_t' unem_t') $$ Ht_res with ⟨%⟨hn_t'_nil, ho_t'_nil, hall_t, hov_t, _⟩, Ht_res'⟩
      have hcsr'_nil : cs_rem' = [] := by
        cases hcs : cs_rem' with
        | nil => rfl
        | cons c _ =>
          have hmem := (hcsr'_sub c (hcs ▸ .head _)).2
          rw [hn_t'_nil] at hmem; cases hmem
      have hrem'_nil_t : rem_t' = [] := by
        have := removeSlotKeys?_sub_of_all_disjoint rem_t' need_t'.flatten extNeed_t'
          (fun p _ h => by rw [hn_t'_nil] at h; cases h) hrm1'
        exact this.1
      have hcsrp'_nil : cs_rem_part' = [] := by simp [cs_rem_part', hcsr'_nil]
      have hrem_r'_nil : rem_r' = [] := list_eq_nil_of_count_zero rem_r' fun q => by
        have := removeSlotKeys?_count hrem_rm' q; rw [hrem'_nil_t] at this; simp at this; omega
      have hrem_wrap_nil : remNeed' = [] := by
        simp [remNeed', rem_c', hcsrp'_nil, hrem_r'_nil]
      imodintro
      iexists m_out
      isplitr [HΨ]
      · iexists (.scopedPreWrap n_ext' need_t'), (.scopedPreWrap unem_t' unem_t'), true,
          extNeed', em', remNeed', remSelf', extEdge'_wrap
        isplitr
        · ipureintro; exact ⟨hext_tot, hF_out_wrap, hw_out_wrap, hrem_out_disj, hrem'_ni_wrap, hrem'_nd_wrap,
            hrem'_sub_wrap, hrem'_ms_wrap, (fun _ => rfl), hem'_sub, hcnt_wrap, hrm_wrap,
            hplan_wrap, hcnt_re_wrap, hle_re_wrap,
            (fun _ => ⟨rfl, hrem_wrap_nil, by simpa [BackKeyTree.flatten] using ho_t'_nil⟩),
            hn_sub_wrap, hn_cnt_wrap, hunblock_wrap,
            (fun _ _ _ => by simp only [BackKeyTree.flatten, ho_t'_nil, list_filter_contains_nil]; exact .nil),
            hbypass_out,
            (fun b hb => Or.inl (by
              have hsub := (BackTree.scopedPreWrap wrapFn coercions t).rawOwnedBypasses_done_sub
                (List.mem_append_left _ hb)
              exact ⟨fun k hk => hall_t k (hsub.1 k hk), fun p hp => hov_t p (hsub.2 p hp)⟩)),
            hnoempty_t, hzero_out,
            BackTree.UnfiredHasRem.of_done (by simpa [BackKeyTree.flatten] using ho_t'_nil) hall_t,
            hquiesc_wrap⟩
        isplitl [Ht_res']
        · iapply (BackTreeRun_scopedPreWrap_true_mpr env ctx bridge L γt slotRes MSpecs m_out
              wrapFn coercions t (.scopedPreWrap n_ext' need_t') (.scopedPreWrap unem_t' unem_t'))
          iexists need_t', unem_t', preOf, restoreOf
          isplitr
          · ipureintro
            have hn_ext'_nil : n_ext'.flatten = [] := by
              refine list_eq_nil_of_count_zero n_ext'.flatten fun q => ?_
              have := hn_ext'_cnt q
              simp [hn_t'_nil, hcsr'_nil] at this; exact this
            exact ⟨by simp [BackKeyTree.flatten, hn_ext'_nil],
              (fun _ _ h => by cases h; rfl),
              ho_t'_nil, hc_ni, hbp_g, hwrap_eq, hpre_out, hpre_none, hres_spec⟩
          · iexact Ht_res'
        iframe Hpool' Hext_out Hem_out
      · iexact HΨ
  · icases (BackTreeRun_done_noEmptyUnconvPre env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn coercions t) m_in need unemOut) $$ Hrun with
      ⟨%hnoempty, Hrun₀⟩
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn coercions t) m_in need unemOut) $$ Hrun₀ with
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
          (fun b hb => Or.inl (by
            have hsub := (BackTree.scopedPreWrap wrapFn coercions t).rawOwnedBypasses_done_sub
              (List.mem_append_left _ hb)
            exact ⟨fun k hk => hall k (hsub.1 k hk), fun p hp => hov p (hsub.2 p hp)⟩)),
          hnoempty,
          (fun _ hk => hall _ ((BackTree.scopedPreWrap wrapFn coercions t).zeroInFiredKeys_sub_doneFiredKeys hk)),
          BackTree.UnfiredHasRem.of_done ho_nil hall,
          (fun _ _ _ _ _ _ _ _ _ _ => List.count_nil)⟩
      isplitl [Hrun']; · iexact Hrun'
      isplitl [Hpool]; · iexact Hpool
      isplitl [Hext]; · iexact Hext
      simp [WireSlotBag_nil]; itrivial
    · iexact HΨ

theorem BackTree_exec_step (t : BackTree ctx GF) :
    ∀ (m_in : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
      (extNeed remNeed remSelf extEdge : List (BackSlotKey × SymTy)) (F watch : List BackSlotKey)
      (TermPost' : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF),
      ⌜SlotMapDisjoint m_in F ∧ (∀ k ∈ F, k ∉ t.writtenKeys) ∧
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
        Ψ m_out := by
  induction t with
  | leaf u => exact BackTree_exec_step_leaf env ctx bridge L γt slotRes MSpecs u
  | compose t₁ t₂ ih₁ ih₂ => exact BackTree_exec_step_compose env ctx bridge L γt slotRes MSpecs t₁ t₂ ih₁ ih₂
  | seq t₁ t₂ ih₁ ih₂ => exact BackTree_exec_step_seq env ctx bridge L γt slotRes MSpecs t₁ t₂ ih₁ ih₂
  | preWrap pre pNew pOld pF pInt t ih => exact BackTree_exec_step_preWrap env ctx bridge L γt slotRes MSpecs pre pNew pOld pF pInt t ih
  | postWrap t post pOld pNew pOver pInt ih => exact BackTree_exec_step_postWrap env ctx bridge L γt slotRes MSpecs t post pOld pNew pOver pInt ih
  | scopedPreWrap wrapFn cs t ih => exact BackTree_exec_step_scopedPreWrap env ctx bridge L γt slotRes MSpecs wrapFn cs t ih
  | bypass fn sig ik => exact BackTree_exec_step_bypass env ctx bridge L γt slotRes MSpecs fn sig ik

/-- Execute a `BackTreeRun` completely when all external inputs beyond `cancel` are present
    (`extEdge = []`), advancing `m_in → m_out`, marking `t.doneFiredKeys` fired and
    `t.postOldOutPairs` overwritten, ensuring `PureRelayEq (t.fn m_ext) m_ext` for extensions
    preserving `bypassReqs`, and emitting `t.allPost ∗ WireSlotBag ... emitted' m_out`. -/
theorem BackTree_exec (t : BackTree ctx GF)
    (m_in : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
    (extNeed cancel : List (BackSlotKey × SymTy)) (F : List BackSlotKey)
    (TermPost' : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF) :
    ⊢ (⌜SlotMapDisjoint m_in F ∧ (∀ k ∈ F, k ∉ t.writtenKeys) ∧
        SlotMapDisjoint m_in (cancel.map Prod.fst) ∧
        (∀ k ∈ cancel.map Prod.fst, t.KeyNonInterf k) ∧
        (cancel.map Prod.fst).Nodup ∧
        (∀ p ∈ cancel, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
        removeSlotKeys? cancel need.flatten = some extNeed ∧
        BackTreePlan t cancel need unemOut ∧
        (∀ b ∈ t.bypassReqs, BypassReady m_in b)⌝ -∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m_in t need unemOut done -∗
      NaPool γt (↑unsyncN) -∗
      WireSlotBag env ctx bridge L γt slotRes extNeed m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (t.fn m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx) (emitted' : List (BackSlotKey × SymTy)),
        ⌜SlotMapExtends m_in m_out ∧ SlotMapDisjoint m_out F ∧
          SlotMapAllFired m_out t.firedSet ∧
          SlotMapAllFired m_out t.doneFiredKeys ∧
          SlotMapOverwritten m_out t.postOldOutPairs ∧
          (∀ q ∈ emitted', q ∈ t.allOutKeys) ∧
          (∀ q, cancel.count q + emitted'.count q = unemOut.flatten.count q) ∧
          (∀ b ∈ t.bypassReqs, BypassReady m_out b) ∧
          (∀ b ∈ t.rawOwnedBypasses, BypassReady m_out b) ∧
          (∀ m_ext, SlotMapExtends m_out m_ext →
            (∀ b ∈ t.bypassReqs, BypassReady m_ext b) →
            PureRelayEq (t.fn m_ext) m_ext)⌝ ∗
        NaPool γt (↑unsyncN) ∗
        t.allPost ∗
        WireSlotBag env ctx bridge L γt slotRes emitted' m_out ∗
        Ψ m_out) := by
  iintro %⟨hF_disj, hF_nw, hc_disj, hc_ni, hc_nd, hc_out, hrm, hplan, hbypass⟩ Hrun Hpool Hext Hwp
  ihave Hres := BackTree_exec_step env ctx bridge L γt slotRes MSpecs t m_in need unemOut done
      extNeed cancel cancel [] F [] TermPost' Ψ $$ [] Hrun Hpool Hext Hwp
  · ipureintro; exact ⟨hF_disj, hF_nw, SlotMapDisjoint.nil m_in, (fun _ h => by cases h),
      (fun _ h => by cases h), hc_disj, hc_ni, hc_nd, hc_out, hrm, hplan, (fun _ => by simp),
      (fun _ h => by cases h), hbypass⟩
  imod Hres with ⟨%m_out, ⟨%need', %unemOut', %done', %extNeed', %emitted', %remNeed', %remSelf', %extEdge',
      %⟨hext, hF_out, _, _, _, _, _, _, _, hem_sub, hcnt, _, _, _, _, hfin, _, _, _, _,
        hbypass_out, hbypass_raw_out, _hnoempty, _hzero, _hunf, _hq⟩,
      Hrun', Hpool', _Hext', Hem'⟩, HΨ⟩
  obtain ⟨hd_true, _hrem_nil, hunem_nil⟩ := hfin rfl; subst hd_true
  icases (BackTreeRun_done_allFired_idem env ctx bridge L γt slotRes MSpecs t m_out need' unemOut') $$
      Hrun' with ⟨%⟨_, _, hall, hov, hidem⟩, HallPost⟩
  imodintro; iexists m_out, emitted'
  isplitr
  · ipureintro
    refine ⟨hext, hF_out, (fun _ hk => hall _ (t.firedSet_sub_doneFiredKeys hk)), hall, hov,
      hem_sub, (fun q => ?_), hbypass_out, hbypass_raw_out, fun m_ext hx hbp => hidem m_ext hx.to_on hbp⟩
    have hq := (hcnt q).2; rw [_hrem_nil, hunem_nil, List.count_nil] at hq; omega
  · iframe Hpool' HallPost Hem' HΨ

/-- Convenience wrapper executing an initial `InterpBackTreeInit` to completion (`extEdge = []`). -/
theorem BackTree_exec_init (t : BackTree ctx GF)
    (m_in : SlotValMap ctx) (need : BackKeyTree)
    (extNeed cancel : List (BackSlotKey × SymTy)) (F : List BackSlotKey)
    (TermPost' : TerminationInfo → IProp GF) (Ψ : SlotValMap ctx → IProp GF) :
    ⊢ (⌜SlotMapDisjoint m_in t.guardKeys ∧ SlotMapDisjoint m_in F ∧ (∀ k ∈ F, k ∉ t.writtenKeys) ∧
        SlotMapDisjoint m_in (cancel.map Prod.fst) ∧ (∀ k ∈ cancel.map Prod.fst, t.KeyNonInterf k) ∧
        (cancel.map Prod.fst).Nodup ∧ (∀ p ∈ cancel, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
        removeSlotKeys? cancel need.flatten = some extNeed ∧
        BackTreePlan t cancel need t.allOutKeyTree ∧ (∀ b ∈ t.bypassReqs, BypassReady m_in b)⌝ -∗
      InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need -∗
      NaPool γt (↑unsyncN) -∗ WireSlotBag env ctx bridge L γt slotRes extNeed m_in -∗
      _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (t.fn m_in) Ψ -∗
      |={⊤}=> ∃ (m_out : SlotValMap ctx) (emitted' : List (BackSlotKey × SymTy)),
        ⌜SlotMapExtends m_in m_out ∧ SlotMapDisjoint m_out F ∧
          SlotMapAllFired m_out t.firedSet ∧ SlotMapAllFired m_out t.doneFiredKeys ∧
          SlotMapOverwritten m_out t.postOldOutPairs ∧ (∀ q ∈ emitted', q ∈ t.allOutKeys) ∧
          (∀ q, cancel.count q + emitted'.count q = t.allOutKeys.count q) ∧
          (∀ b ∈ t.bypassReqs, BypassReady m_out b) ∧ (∀ b ∈ t.rawOwnedBypasses, BypassReady m_out b) ∧
          (∀ m_ext, SlotMapExtends m_out m_ext → (∀ b ∈ t.bypassReqs, BypassReady m_ext b) →
            PureRelayEq (t.fn m_ext) m_ext)⌝ ∗
        NaPool γt (↑unsyncN) ∗ t.allPost ∗
        WireSlotBag env ctx bridge L γt slotRes emitted' m_out ∗ Ψ m_out) := by
  iintro %⟨hguard, hF_disj, hF_nw, hc_disj, hc_ni, hc_nd, hc_out, hrm, hplan, hbypass⟩ Hinit Hpool Hext Hwp
  ihave Hrun := InterpBackTreeInit_to_run env ctx bridge L γt slotRes MSpecs t need m_in hguard $$ Hinit
  ihave Hres := BackTree_exec env ctx bridge L γt slotRes MSpecs t m_in need t.allOutKeyTree false
    extNeed cancel F TermPost' Ψ $$ [] Hrun Hpool Hext Hwp
  · ipureintro; exact ⟨hF_disj, hF_nw, hc_disj, hc_ni, hc_nd, hc_out, hrm, hplan, hbypass⟩
  imod Hres with ⟨%m_out, %emitted', %⟨h1, h2, h3, h3d, h3o, h4, h5, h6, h7, h8⟩, Hrest⟩
  imodintro; iexists m_out, emitted'
  isplitr [Hrest]
  · ipureintro; refine ⟨h1, h2, h3, h3d, h3o, h4, (fun q => ?_), h6, h7, h8⟩
    simpa [BackTree.allOutKeyTree_flatten] using h5 q
  · iexact Hrest

end BackTreeSemantics

end InterpAbsBackAndDag

end Aeneas.IrisWP