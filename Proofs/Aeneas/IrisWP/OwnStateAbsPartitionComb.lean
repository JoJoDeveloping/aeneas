/-
  Stage-3A Compositional `BackTreePartitionSpec` Combinators & Fired Zero-Leaf Pruning
  (`Aeneas.IrisWP.OwnStateAbsPartitionComb`, Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateAbsPartitionSpec`:
  - **Section 1**: Pure key-bound helpers on `BackTree` and `partitionForChild`
    (`need_mem_treeBypasses_idleInKeys`, `unemOut_count_le_allOutKeys`,
    `partitionForChild_bypassReqs_sub_or_treeBypasses`,
    `partitionForChild_allOutKeys_sub_or_removedOutPairs`,
    `treeBypasses_doneKeys_sub_writtenKeys`).
  - **Section 2**: Self-reproducing inductive `BackTree.Partitionable` with
    `of_cleanSingle`, `extends`, `mono_ext`, `mono_wireGroups`, `compose_disjoint`,
    `seq_disjoint`, and `BackTree.Partitionable.to_spec`.
  - **Section 3**: Post-partition fired zero-leaf pruning `BackTree.pruneDoneZeroLeaves`,
    `BackKeyTree.pruneZero`, `BackTreePlan.pruneDoneZeroLeaves`,
    `BackTreeMaskRun_to_pruned_run`, and `BackTree_partition_of_partitionable`.
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartitionSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure Key-Bound Helpers on `BackTree` & `partitionForChild` -/

section KeyBoundHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- All `postOldOut` slot pairs removed by `.postWrap` nodes in `t` (whether `postOverwrite`
    is empty or non-empty); strictly contains `t.postOldOutPairs` and sits inside `t.writtenKeys`. -/
def BackTree.removedOutPairs {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → List (BackSlotKey × SymTy)
  | .leaf _ | .bypass _ _ _ => []
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.removedOutPairs ++ t₂.removedOutPairs
  | .preWrap _ _ _ _ _ t₀ | .scopedPreWrap _ _ t₀ => t₀.removedOutPairs
  | .postWrap t₀ _ postOldOut _ _ _ => t₀.removedOutPairs ++ postOldOut

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.postOldOutPairs_sub_removedOutPairs {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {q : BackSlotKey × SymTy},
      q ∈ t.postOldOutPairs → q ∈ t.removedOutPairs
  | .leaf _, _, hq | .bypass _ _ _, _, hq => by cases hq
  | .compose t₁ t₂, _, hq | .seq t₁ t₂, _, hq => by
    simp only [BackTree.postOldOutPairs, BackTree.removedOutPairs, List.mem_append] at hq ⊢
    exact hq.imp BackTree.postOldOutPairs_sub_removedOutPairs BackTree.postOldOutPairs_sub_removedOutPairs
  | .preWrap _ _ _ _ _ t₀, _, hq | .scopedPreWrap _ _ t₀, _, hq =>
    BackTree.postOldOutPairs_sub_removedOutPairs (t := t₀) hq
  | .postWrap t₀ _ postOldOut _ postOverwrite _, _, hq => by
    simp only [BackTree.postOldOutPairs, BackTree.removedOutPairs, List.mem_append] at hq ⊢
    rcases hq with h0 | hpo
    · exact Or.inl (BackTree.postOldOutPairs_sub_removedOutPairs h0)
    · split at hpo
      · cases hpo
      · exact Or.inr hpo

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.removedOutPairs_fst_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {q : BackSlotKey × SymTy},
      q ∈ t.removedOutPairs → q.1 ∈ t.writtenKeys
  | .leaf _, _, hq | .bypass _ _ _, _, hq => by cases hq
  | .compose t₁ t₂, _, hq | .seq t₁ t₂, _, hq => by
    simp only [BackTree.removedOutPairs, BackTree.writtenKeys, List.mem_append] at hq ⊢
    exact hq.imp BackTree.removedOutPairs_fst_sub_writtenKeys BackTree.removedOutPairs_fst_sub_writtenKeys
  | .preWrap _ _ _ _ _ t₀, _, hq =>
    List.mem_append_right _ (BackTree.removedOutPairs_fst_sub_writtenKeys (t := t₀) hq)
  | .scopedPreWrap _ _ t₀, _, hq =>
    BackTree.removedOutPairs_fst_sub_writtenKeys (t := t₀) hq
  | .postWrap t₀ _ postOldOut _ _ _, _, hq => by
    simp only [BackTree.removedOutPairs, BackTree.writtenKeys, List.mem_append] at hq ⊢
    rcases hq with h0 | hpo
    · exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.removedOutPairs_fst_sub_writtenKeys h0))))
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, hpo, rfl⟩))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_removedOutPairs {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.removedOutPairs = t.removedOutPairs
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.removedOutPairs,
      t₁.stripAllPosts_removedOutPairs, t₂.stripAllPosts_removedOutPairs]
  | .preWrap _ _ _ _ _ t₀ | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.stripAllPosts, BackTree.removedOutPairs, t₀.stripAllPosts_removedOutPairs]
  | .postWrap t₀ _ _ _ _ _ => by
    simp [BackTree.stripAllPosts, BackTree.removedOutPairs, t₀.stripAllPosts_removedOutPairs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_removedOutPairs {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).removedOutPairs = t.removedOutPairs
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_removedOutPairs
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.removedOutPairs, t₁.stripFiredPosts_removedOutPairs dl,
              t₂.stripFiredPosts_removedOutPairs dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.removedOutPairs, t₁.stripFiredPosts_removedOutPairs dl,
              t₂.stripFiredPosts_removedOutPairs dr]
          | _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact t₀.stripFiredPosts_removedOutPairs di
          | _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.removedOutPairs, t₀.stripFiredPosts_removedOutPairs di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact t₀.stripFiredPosts_removedOutPairs di
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.allOutKeys_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {q : BackSlotKey × SymTy}, q ∈ t.allOutKeys → q.1 ∈ t.writtenKeys
  | .leaf u, _, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, BackLeaf.writtenKeys, List.mem_append] at hq ⊢
    exact Or.inr (List.mem_map.mpr ⟨_, hq, rfl⟩)
  | .bypass _ _ _, _, hq => by cases hq
  | .compose t₁ t₂, _, hq | .seq t₁ t₂, _, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
    exact hq.imp BackTree.allOutKeys_sub_writtenKeys BackTree.allOutKeys_sub_writtenKeys
  | .preWrap _ _ _ _ _ t₀, _, hq =>
    List.mem_append_right _ (BackTree.allOutKeys_sub_writtenKeys (t := t₀) hq)
  | .scopedPreWrap _ _ t₀, _, hq => BackTree.allOutKeys_sub_writtenKeys (t := t₀) hq
  | .postWrap t₀ _ postOldOut postNewOut _ _, q, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
    rcases hq with hrem | hnew
    · cases hrm : removeSlotKeys? postOldOut t₀.allOutKeys with
      | none =>
        rw [hrm] at hrem; exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.allOutKeys_sub_writtenKeys hrem))))
      | some rem =>
        rw [hrm, Option.getD_some] at hrem
        have hpos : 0 < t₀.allOutKeys.count q := by
          have := removeSlotKeys?_count hrm q
          have := List.count_pos_iff.mpr hrem
          omega
        exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.allOutKeys_sub_writtenKeys (List.count_pos_iff.mp hpos)))))
    · exact Or.inr (List.mem_map.mpr ⟨_, hnew, rfl⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.need_mem_treeBypasses_idleInKeys {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
      {cancel : List (BackSlotKey × SymTy)} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      BackTreePlan t cancel need unemOut →
      ∀ q ∈ need.flatten, ∃ b ∈ t.treeBypasses, q.1 ∈ b.idleInKeys.map Prod.fst
  | dm, t, _, cancel, need, unemOut, hm, hcons, hwf, hplan, q, hq => by
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; rw [hcons.2.1] at hq; cases hq
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            rw [hcons.2.1] at hq
            exact ⟨{ firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys },
              by simp [BackTree.treeBypasses],
              List.mem_map.mpr ⟨q, by simpa [BackKeyTree.flatten] using hq, rfl⟩⟩
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ => simp [hcons.1, BackKeyTree.flatten] at hq
          | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                cases hplan with
                | compose_rlr hp1 hp2 _ _ _ _ _ _ _ _ _ =>
                  simp only [BackKeyTree.flatten, List.mem_append] at hq
                  simp only [BackTree.treeBypasses, List.mem_append]
                  rcases hq with h1 | h2
                  · obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                      hm.2.1 hcons.1 hwf.2.2.2.2.1 hp1 q h1
                    exact ⟨b, Or.inl hb, hkb⟩
                  · obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                      hm.2.2 hcons.2 hwf.2.2.2.2.2 hp2 q h2
                    exact ⟨b, Or.inr hb, hkb⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                cases hplan with
                | seq hp1 hp2 _ _ _ _ _ _ _ _ =>
                  simp only [BackKeyTree.flatten, List.mem_append] at hq
                  simp only [BackTree.treeBypasses, List.mem_append]
                  rcases hq with h1 | h2
                  · obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                      hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1 hp1 q h1
                    exact ⟨b, Or.inl hb, hkb⟩
                  · obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                      hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2 hp2 q h2
                    exact ⟨b, Or.inr hb, hkb⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew pOld pF _ t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap _ o_ext o_t =>
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2
                cases hplan with
                | preWrapFalse _ _ _ _ _ hp0 _ _ _ hcnt =>
                  dsimp only [BackKeyTree.flatten] at hq
                  have hpos : 0 < n_t.flatten.count q + pNew.count q := by
                    have := hcnt q; have := List.count_pos_iff.mpr hq; omega
                  rcases Nat.eq_zero_or_pos (pNew.count q) with h0 | hpn
                  · have hqn : q ∈ n_t.flatten := List.count_pos_iff.mp (by omega)
                    obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                      hm.2 hcons.2.2.2.2 hwf0 hp0 q hqn
                    exact ⟨b, by simp [BackTree.treeBypasses, hb], hkb⟩
                  · refine ⟨preWrapBypassSig pF pNew, by simp [BackTree.treeBypasses], ?_⟩
                    simp only [preWrapBypassSig]
                    exact List.mem_map.mpr ⟨q, List.count_pos_iff.mp hpn, rfl⟩
                | preWrapTrue _ _ _ _ _ hp0 =>
                  dsimp only [BackKeyTree.flatten] at hq
                  obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                    hm.2 hcons.2.2.2.2 hwf0 hp0 q hq
                  exact ⟨b, by simp [BackTree.treeBypasses, hb], hkb⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap _ n_ext n_t =>
              cases unemOut with
              | postWrap _ o_ext o_t =>
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                rw [hcons.1.2] at hq
                dsimp only [BackKeyTree.flatten] at hq
                cases hplan with
                | postWrapFalse _ _ _ _ _ hp0 _ _ _ =>
                  obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                    hm.2 hcons.2.2.2.2 hwf0 hp0 q hq
                  exact ⟨b, by simp [BackTree.treeBypasses, hb], hkb⟩
                | postWrapTrue _ _ _ _ _ hp0 =>
                  obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                    hm.2 hcons.2.2.2.2 hwf0 hp0 q hq
                  exact ⟨b, by simp [BackTree.treeBypasses, hb], hkb⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                have hpres_back := hwf.2.2.2.2.2.2.2.1
                have hwf0 := hwf.2.2.2.2.2.2.2.2
                dsimp only [BackKeyTree.flatten] at hq
                obtain ⟨q', hq', hqq'⟩ := hpres_back q hq
                cases hplan with
                | scopedPreWrap _ _ _ hp0 _ _ =>
                  obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys
                    hm.2 hcons.2.2.2 hwf0 hp0 q' hq'
                  exact ⟨b, hb, hqq' ▸ hkb⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unemOut_count_le_allOutKeys {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {dm : BackDoneMask} {t : BackTree ctx GF}
    {done : Bool} {need unemOut : BackKeyTree}
    (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need unemOut)
    (hwf : dm.WellFormedRun m t need unemOut) :
    ∀ q, unemOut.flatten.count q ≤ t.allOutKeys.count q :=
  BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys hm hcons hwf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {b : BypassSig},
      b ∈ (t.partitionForChild owns dm).bypassReqs →
      b ∈ t.bypassReqs ∨ b ∈ t.treeBypasses
  | t, dm, b, hb => by
    unfold BackTree.partitionForChild at hb
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hb; exact Or.inl hb
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            by_cases ho : owns u = true <;>
              simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.bypassReqs] at hb
            · cases hb
            · simp only [List.mem_singleton] at hb; subst hb
              exact Or.inr (by simp [BackTree.treeBypasses])
          | _ => exact Or.inl hb
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact Or.inl hb
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb ⊢
            simp only [BackTree.treeBypasses, List.mem_append]
            rcases hb with ⟨hb1, _⟩ | ⟨hb2, _⟩
            · rcases BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb1 with hbr | htb
              · by_cases hm2 : b ∈ t₂.ownedBypasses
                · exact Or.inr (Or.inr (t₂.ownedBypasses_sub_treeBypasses hm2))
                · exact Or.inl (Or.inl ⟨hbr, Bool.eq_false_iff.mpr fun h => hm2 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inl htb)
            · rcases BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb2 with hbr | htb
              · by_cases hm1 : b ∈ t₁.ownedBypasses
                · exact Or.inr (Or.inl (t₁.ownedBypasses_sub_treeBypasses hm1))
                · exact Or.inl (Or.inr ⟨hbr, Bool.eq_false_iff.mpr fun h => hm1 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inr htb)
          | _ => exact Or.inl hb
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb ⊢
            simp only [BackTree.treeBypasses, List.mem_append]
            rcases hb with ⟨hb1, _⟩ | ⟨hb2, _⟩
            · rcases BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb1 with hbr | htb
              · by_cases hm2 : b ∈ t₂.ownedBypasses
                · exact Or.inr (Or.inr (t₂.ownedBypasses_sub_treeBypasses hm2))
                · exact Or.inl (Or.inl ⟨hbr, Bool.eq_false_iff.mpr fun h => hm2 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inl htb)
            · rcases BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb2 with hbr | htb
              · by_cases hm1 : b ∈ t₁.ownedBypasses
                · exact Or.inr (Or.inl (t₁.ownedBypasses_sub_treeBypasses hm1))
                · exact Or.inl (Or.inr ⟨hbr, Bool.eq_false_iff.mpr fun h => hm1 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inr htb)
          | _ => exact Or.inl hb
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew _ pF _ t₀ =>
            by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hall, ↓reduceIte, Bool.false_eq_true, BackTree.bypassReqs,
                List.mem_append, List.mem_filter, List.mem_singleton] at hb
            · exact (BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb).imp id (.tail _)
            · rcases hb with ⟨rfl, _⟩ | ⟨hb0, _⟩
              · exact Or.inr (.head _)
              · exact (BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb0).imp id (.tail _)
          | _ => exact Or.inl hb
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew pOver _ =>
            by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hall, ↓reduceIte, Bool.false_eq_true, BackTree.bypassReqs,
                List.mem_append, List.mem_filter, List.mem_singleton] at hb
            · exact (BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb).imp id (.tail _)
            · rcases hb with ⟨hb0, _⟩ | ⟨rfl, _⟩
              · exact (BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb0).imp id (.tail _)
              · exact Or.inr (.head _)
          | _ => exact Or.inl hb
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            exact BackTree.partitionForChild_bypassReqs_sub_or_treeBypasses owns (t := t₀) (dm := di) hb
          | _ => exact Or.inl hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_allOutKeys_sub_or_removedOutPairs {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {q : BackSlotKey × SymTy},
      q ∈ (t.partitionForChild owns dm).allOutKeys →
      q ∈ t.allOutKeys ∨ q ∈ t.removedOutPairs
  | t, dm, q, hq => by
    unfold BackTree.partitionForChild at hq
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hq; exact Or.inl hq
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hq
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            by_cases ho : owns u = true <;> simp [ho, BackTree.allOutKeys] at hq
            exact Or.inl hq
          | _ => exact Or.inl hq
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact Or.inl hq
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.allOutKeys, BackTree.removedOutPairs, List.mem_append] at hq ⊢
            rcases hq with h1 | h2
            · exact (t₁.partitionForChild_allOutKeys_sub_or_removedOutPairs owns h1).imp Or.inl Or.inl
            · exact (t₂.partitionForChild_allOutKeys_sub_or_removedOutPairs owns h2).imp Or.inr Or.inr
          | _ => exact Or.inl hq
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.allOutKeys, BackTree.removedOutPairs, List.mem_append] at hq ⊢
            rcases hq with h1 | h2
            · exact (t₁.partitionForChild_allOutKeys_sub_or_removedOutPairs owns h1).imp Or.inl Or.inl
            · exact (t₂.partitionForChild_allOutKeys_sub_or_removedOutPairs owns h2).imp Or.inr Or.inr
          | _ => exact Or.inl hq
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            by_cases ho : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.allOutKeys, List.nil_append] at hq
            · exact t₀.partitionForChild_allOutKeys_sub_or_removedOutPairs owns hq
            · exact t₀.partitionForChild_allOutKeys_sub_or_removedOutPairs owns hq
          | _ => exact Or.inl hq
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            have lift0 : q ∈ (t₀.partitionForChild owns di).allOutKeys →
                q ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).allOutKeys ∨
                q ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).removedOutPairs := fun h0 => by
              rcases t₀.partitionForChild_allOutKeys_sub_or_removedOutPairs owns h0 with ht0 | hrm0
              · cases hrm : removeSlotKeys? pOld t₀.allOutKeys with
                | none => exact Or.inl (List.mem_append_left _ (by simp [hrm, ht0]))
                | some rem =>
                  by_cases hpo : q ∈ pOld
                  · exact Or.inr (List.mem_append_right _ hpo)
                  · have := removeSlotKeys?_count hrm q
                    have := List.count_pos_iff.mpr ht0
                    have := List.count_eq_zero.mpr hpo
                    exact Or.inl (List.mem_append_left _ (by simp [hrm, List.count_pos_iff.mp (by omega : 0 < rem.count q)]))
              · exact Or.inr (List.mem_append_left _ hrm0)
            by_cases ho : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.allOutKeys, List.append_nil] at hq
            · rcases List.mem_append.mp hq with h_rem | h_new
              · cases hrm' : removeSlotKeys? pOld (t₀.partitionForChild owns di).allOutKeys with
                | none => rw [hrm'] at h_rem; exact lift0 h_rem
                | some rem' =>
                  rw [hrm'] at h_rem; simp only [Option.getD_some] at h_rem
                  have := removeSlotKeys?_count hrm' q
                  have := List.count_pos_iff.mpr h_rem
                  exact lift0 (List.count_pos_iff.mp (by omega))
              · exact Or.inl (List.mem_append_right _ h_new)
            · exact lift0 hq
          | _ => exact Or.inl hq
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            exact t₀.partitionForChild_allOutKeys_sub_or_removedOutPairs owns hq
          | _ => exact Or.inl hq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.treeBypasses_doneKeys_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {b : BypassSig},
      b ∈ t.treeBypasses → ∀ k ∈ b.doneKeys, k ∈ t.writtenKeys
  | .leaf u, _, hb, k, hk => by
    simp only [BackTree.treeBypasses, List.mem_singleton] at hb; subst hb
    simp only [BypassSig.doneKeys, List.map_nil, List.append_nil] at hk
    simp only [BackTree.writtenKeys, BackLeaf.writtenKeys, List.mem_append]
    exact Or.inl (Or.inr hk)
  | .bypass _ _ _, _, hb, _, _ => by cases hb
  | .compose t₁ t₂, _, hb, k, hk | .seq t₁ t₂, _, hb, k, hk => by
    simp only [BackTree.treeBypasses, List.mem_append] at hb
    simp only [BackTree.writtenKeys, List.mem_append]
    exact hb.imp (fun h => BackTree.treeBypasses_doneKeys_sub_writtenKeys h k hk)
      (fun h => BackTree.treeBypasses_doneKeys_sub_writtenKeys h k hk)
  | .preWrap _ pNew _ pF _ t₀, _, hb, k, hk => by
    simp only [BackTree.treeBypasses, List.mem_cons] at hb
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hb with rfl | hb0
    · simp only [BypassSig.doneKeys, preWrapBypassSig, List.map_nil, List.append_nil] at hk
      exact Or.inl (Or.inl (Or.inr hk))
    · exact Or.inr (BackTree.treeBypasses_doneKeys_sub_writtenKeys hb0 k hk)
  | .postWrap t₀ _ pOld pNew pOver _, _, hb, k, hk => by
    simp only [BackTree.treeBypasses, List.mem_cons] at hb
    simp only [BackTree.writtenKeys, List.mem_append]
    rcases hb with rfl | hb0
    · simp only [BypassSig.doneKeys, postWrapBypassSig, List.mem_append] at hk
      rcases hk with hnew | hold
      · split at hnew
        · exact Or.inr hnew
        · cases hnew
      · split at hold
        · cases hold
        · exact Or.inl (Or.inr hold)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (BackTree.treeBypasses_doneKeys_sub_writtenKeys hb0 k hk))))
  | .scopedPreWrap _ _ t₀, _, hb, k, hk =>
    BackTree.treeBypasses_doneKeys_sub_writtenKeys (t := t₀) hb k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackTree.leaves {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → List (BackLeaf ctx GF)
  | .leaf u => [u]
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.leaves ++ t₂.leaves
  | .preWrap _ _ _ _ _ t₀ | .postWrap t₀ _ _ _ _ _ | .scopedPreWrap _ _ t₀ => t₀.leaves
  | .bypass _ _ _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_mem_leaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {u : BackLeaf ctx GF},
      u ∈ (t.stripFiredPosts dm).unfiredLeaves dm → u ∈ t.leaves
  | t, dm, u, hu => by
    rw [t.unfiredLeaves_stripFiredPosts dm] at hu
    unfold BackTree.unfiredLeaves at hu
    by_cases hd : dm.isDone = true
    · simp [hd] at hu
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf v => simp at hu; subst hu; exact .head _ | _ => cases hu
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t <;> cases hu
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          dsimp only at hu
          rw [← t₁.unfiredLeaves_stripFiredPosts dl, ← t₂.unfiredLeaves_stripFiredPosts dr] at hu
          simp only [BackTree.leaves, List.mem_append]
          exact (List.mem_append.mp hu).imp BackTree.unfiredLeaves_mem_leaves BackTree.unfiredLeaves_mem_leaves
        | _ => cases hu
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          dsimp only at hu
          rw [← t₁.unfiredLeaves_stripFiredPosts dl, ← t₂.unfiredLeaves_stripFiredPosts dr] at hu
          simp only [BackTree.leaves, List.mem_append]
          exact (List.mem_append.mp hu).imp BackTree.unfiredLeaves_mem_leaves BackTree.unfiredLeaves_mem_leaves
        | _ => cases hu
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          dsimp only at hu; rw [← t₀.unfiredLeaves_stripFiredPosts di] at hu
          exact BackTree.unfiredLeaves_mem_leaves (t := t₀) (dm := di) hu
        | _ => cases hu
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          dsimp only at hu; rw [← t₀.unfiredLeaves_stripFiredPosts di] at hu
          exact BackTree.unfiredLeaves_mem_leaves (t := t₀) (dm := di) hu
        | _ => cases hu
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          dsimp only at hu; rw [← t₀.unfiredLeaves_stripFiredPosts di] at hu
          exact BackTree.unfiredLeaves_mem_leaves (t := t₀) (dm := di) hu
        | _ => cases hu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.leaves_firedSet_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {u : BackLeaf ctx GF},
      u ∈ t.leaves → ∀ k ∈ u.firedSet, k ∈ t.writtenKeys
  | .leaf _, _, hu, k, hk => by
    simp only [BackTree.leaves, List.mem_singleton] at hu; subst hu
    simp only [BackTree.writtenKeys, BackLeaf.writtenKeys, List.mem_append]
    exact Or.inl (Or.inr hk)
  | .bypass _ _ _, _, hu, _, _ => by cases hu
  | .compose t₁ t₂, _, hu, k, hk | .seq t₁ t₂, _, hu, k, hk => by
    simp only [BackTree.leaves, BackTree.writtenKeys, List.mem_append] at hu ⊢
    exact hu.imp (fun h => BackTree.leaves_firedSet_sub_writtenKeys h k hk)
      (fun h => BackTree.leaves_firedSet_sub_writtenKeys h k hk)
  | .preWrap _ _ _ _ _ t₀, _, hu, k, hk =>
    List.mem_append_right _ (BackTree.leaves_firedSet_sub_writtenKeys (t := t₀) hu k hk)
  | .postWrap t₀ _ _ _ _ _, _, hu, k, hk =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (BackTree.leaves_firedSet_sub_writtenKeys (t := t₀) hu k hk))))
  | .scopedPreWrap _ _ t₀, _, hu, k, hk =>
    BackTree.leaves_firedSet_sub_writtenKeys (t := t₀) hu k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_firedSet_none {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done → dm.ConsistentWith m t need unemOut →
      ∀ u ∈ t.unfiredLeaves dm, ∀ k ∈ u.firedSet, m k = none
  | dm, t, _, need, unemOut, hm, hcons, u, hu, k, hk => by
    unfold BackTree.unfiredLeaves at hu
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp [hd] at hu
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu hcons
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf v => simp at hu; subst hu; exact hcons.1 k hk | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t <;> simp at hu
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact BackTree.unfiredLeaves_firedSet_none hm.2.1 hcons.1 u h1 k hk
              · exact BackTree.unfiredLeaves_firedSet_none hm.2.2 hcons.2 u h2 k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact BackTree.unfiredLeaves_firedSet_none hm.2.1 hcons.1 u h1 k hk
              · exact BackTree.unfiredLeaves_firedSet_none hm.2.2 hcons.2 u h2 k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap _ _ n_t =>
            cases unemOut with
            | preWrap _ _ o_t => exact BackTree.unfiredLeaves_firedSet_none hm.2 hcons.2.2.2.2 u hu k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with
          | postWrap _ _ n_t =>
            cases unemOut with
            | postWrap _ _ o_t => exact BackTree.unfiredLeaves_firedSet_none hm.2 hcons.2.2.2.2 u hu k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases need with
          | scopedPreWrap _ n_t =>
            cases unemOut with
            | scopedPreWrap _ o_t => exact BackTree.unfiredLeaves_firedSet_none hm.2 hcons.2.2.2 u hu k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {u : BackLeaf ctx GF},
      u ∈ (t.stripFiredPosts dm).unfiredLeaves dm →
      u.firedSet = [] →
      ∀ k ∈ u.inKeys.map Prod.fst, k ∈ t.zeroFiredLeafInKeys
  | t, dm, u, hu, hfs, k, hk => by
    have hu_l : u ∈ t.leaves := BackTree.unfiredLeaves_mem_leaves hu
    clear hu
    induction t with
    | leaf v =>
      simp only [BackTree.leaves, List.mem_singleton] at hu_l; subst hu_l
      simp [BackTree.zeroFiredLeafInKeys, hfs, hk]
    | bypass _ _ _ => cases hu_l
    | compose t₁ t₂ ih1 ih2 | seq t₁ t₂ ih1 ih2 =>
      simp only [BackTree.leaves, BackTree.zeroFiredLeafInKeys, List.mem_append] at hu_l ⊢
      exact hu_l.imp ih1 ih2
    | preWrap _ _ _ _ _ t₀ ih | postWrap t₀ _ _ _ _ _ ih | scopedPreWrap _ _ t₀ ih =>
      exact ih hu_l

end KeyBoundHelpers

/-! ## Section 2: Self-Reproducing `BackTree.Partitionable` & `Partitionable.to_spec` -/

section PartitionableSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Self-reproducing inductive multi-child partitionability judgment on `(m, t, extScope, wireGroups)`,
    closed under `of_cleanSingle`, `extends`, `mono_ext`, `mono_wireGroups`, `compose_disjoint`,
    and `seq_disjoint`, and compiling cleanly into `BackTreePartitionSpec`. -/
inductive BackTree.Partitionable {ctx : PolyTyCtx Eff krate fd} :
    SlotValMap ctx → BackTree ctx GF →
    List (BackSlotKey × SymTy) → List (List (BackSlotKey × SymTy)) → Prop where
  | of_cleanSingle (m : SlotValMap ctx) (t : BackTree ctx GF)
      (extScope : List (BackSlotKey × SymTy))
      (wireGroups : List (List (BackSlotKey × SymTy))) :
      t.CleanWF →
      (extScope.length ≤ 1 ∨ ∃ g ∈ wireGroups, ∀ q ∈ extScope, q ∈ g) →
      BackTree.Partitionable m t extScope wireGroups
  | extends {m₁ m₂ : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)}
      {wireGroups : List (List (BackSlotKey × SymTy))} :
      SlotMapExtends m₁ m₂ →
      BackTree.Partitionable m₁ t extScope wireGroups →
      BackTree.Partitionable m₂ t extScope wireGroups
  | mono_ext {m : SlotValMap ctx} {t : BackTree ctx GF}
      {ext₁ ext₂ : List (BackSlotKey × SymTy)}
      {wireGroups : List (List (BackSlotKey × SymTy))} :
      (∀ q ∈ ext₂, q ∈ ext₁) →
      BackTree.Partitionable m t ext₁ wireGroups →
      BackTree.Partitionable m t ext₂ wireGroups
  | mono_wireGroups {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)}
      {wg₁ wg₂ : List (List (BackSlotKey × SymTy))} :
      (∀ g ∈ wg₁, g.length ≤ 1 ∨ ∃ g' ∈ wg₂, ∀ q ∈ g, q ∈ g') →
      BackTree.Partitionable m t extScope wg₁ →
      BackTree.Partitionable m t extScope wg₂
  | compose_disjoint {m : SlotValMap ctx} {t₁ t₂ : BackTree ctx GF}
      {ext₁ ext₂ ext : List (BackSlotKey × SymTy)}
      {wg₁ wg₂ : List (List (BackSlotKey × SymTy))} :
      (∀ k ∈ t₁.writtenKeys, m k = none → k ∉ t₂.writtenKeys) →
      (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨
        ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) →
      (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨
        ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) →
      (∀ b ∈ t₂.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, m k = none → k ∉ t₁.writtenKeys) →
      (∀ b ∈ t₁.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, m k = none → k ∉ t₂.writtenKeys) →
      (∀ k ∈ t₁.zeroFiredLeafInKeys, k ∉ t₂.zeroFiredLeafInKeys) →
      (∀ q ∈ ext, m q.1 = none →
        (∃ b ∈ t₁.treeBypasses, q.1 ∈ b.idleInKeys.map Prod.fst) → q ∈ ext₁) →
      (∀ q ∈ ext, m q.1 = none →
        (∃ b ∈ t₂.treeBypasses, q.1 ∈ b.idleInKeys.map Prod.fst) → q ∈ ext₂) →
      BackTree.Partitionable m t₁ ext₁ wg₁ →
      BackTree.Partitionable m t₂ ext₂ wg₂ →
      BackTree.Partitionable m (.compose t₁ t₂) ext (wg₁ ++ wg₂)
  | seq_disjoint {m : SlotValMap ctx} {t₁ t₂ : BackTree ctx GF}
      {ext₁ ext₂ ext : List (BackSlotKey × SymTy)}
      {wg₁ wg₂ : List (List (BackSlotKey × SymTy))} :
      (∀ k ∈ t₁.internalKeys, k ∉ t₂.writtenKeys) →
      (∀ b ∈ t₁.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, k ∉ t₂.removedOutPairs.map Prod.fst) →
      (∀ k ∈ t₁.writtenKeys, m k = none → k ∉ t₂.writtenKeys) →
      (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨
        ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) →
      (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨
        ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) →
      (∀ b ∈ t₂.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, m k = none → k ∉ t₁.writtenKeys) →
      (∀ b ∈ t₁.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, m k = none → k ∉ t₂.writtenKeys) →
      (∀ k ∈ t₁.zeroFiredLeafInKeys, k ∉ t₂.zeroFiredLeafInKeys) →
      (∀ q ∈ ext, m q.1 = none →
        (∃ b ∈ t₁.treeBypasses, q.1 ∈ b.idleInKeys.map Prod.fst) → q ∈ ext₁) →
      (∀ q ∈ ext, m q.1 = none →
        (∃ b ∈ t₂.treeBypasses, q.1 ∈ b.idleInKeys.map Prod.fst) → q ∈ ext₂) →
      BackTree.Partitionable m t₁ ext₁ wg₁ →
      BackTree.Partitionable m t₂ ext₂ wg₂ →
      BackTree.Partitionable m (.seq t₁ t₂) ext (wg₁ ++ wg₂)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.cleanWF {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)} {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups → t.CleanWF
  | _, _, _, _, .of_cleanSingle _ _ _ _ hc _ => hc
  | _, _, _, _, .extends _ hp => hp.cleanWF
  | _, _, _, _, .mono_ext _ hp => hp.cleanWF
  | _, _, _, _, .mono_wireGroups _ hp => hp.cleanWF
  | _, _, _, _, .compose_disjoint _ _ _ _ _ _ _ _ hp1 hp2 => ⟨hp1.cleanWF, hp2.cleanWF⟩
  | _, _, _, _, .seq_disjoint hi _ _ _ _ _ _ _ _ _ hp1 hp2 => ⟨hi, hp1.cleanWF, hp2.cleanWF⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BypassSig.DoneAt.of_extends {ctx : PolyTyCtx Eff krate fd}
    {m₁ m₂ : SlotValMap ctx} {b : BypassSig}
    (hext : SlotMapExtends m₁ m₂) (hd : b.DoneAt m₁) : b.DoneAt m₂ :=
  ⟨hext.to_on.allFired (fun _ h => h) hd.1, hd.2.of_extendsOn hext.to_on⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_finRange_replicate_nil_comb (n : Nat) (q : BackSlotKey × SymTy) :
    (List.finRange (List.replicate n ([] : List (BackSlotKey × SymTy))).length).foldr
      (fun idx acc => (List.replicate n ([] : List (BackSlotKey × SymTy)))[idx.val].count q + acc) 0 = 0 := by
  have h : ∀ xs : List (Fin (List.replicate n ([] : List (BackSlotKey × SymTy))).length),
      xs.foldr (fun idx acc => (List.replicate n ([] : List (BackSlotKey × SymTy)))[idx.val].count q + acc) 0 = 0 := by
    intro xs; induction xs with | nil => rfl | cons idx xs ih =>
      rw [List.foldr_cons, List.getElem_replicate, List.count_nil, Nat.zero_add, ih]
  exact h _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_finRange_add_distrib {n : Nat} (f g : Fin n → Nat) :
    ∀ xs : List (Fin n),
      xs.foldr (fun idx acc => (f idx + g idx) + acc) 0 =
        xs.foldr (fun idx acc => f idx + acc) 0 + xs.foldr (fun idx acc => g idx + acc) 0
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, foldr_finRange_add_distrib f g xs]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem mem_of_foldr_finRange_count_eq {α : Type} [DecidableEq α]
    {xs : List (List α)} {s : List α} {i : Nat} (hi : i < xs.length) {p : α}
    (hp : p ∈ xs[i])
    (hsum : (List.finRange xs.length).foldr (fun idx acc => xs[idx.val].count p + acc) 0 = s.count p) :
    p ∈ s := by
  have hle : xs[i].count p ≤
      (List.finRange xs.length).foldr (fun idx acc => xs[idx.val].count p + acc) 0 := by
    have hfold : ∀ ys : List (Fin xs.length), (⟨i, hi⟩ : Fin xs.length) ∈ ys →
        xs[i].count p ≤ ys.foldr (fun idx acc => xs[idx.val].count p + acc) 0 := by
      intro ys; induction ys with
      | nil => intro h; cases h
      | cons y ys ih =>
        intro hy; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hy with rfl | htl
        · dsimp only; omega
        · have := ih htl; omega
    exact hfold _ (List.mem_finRange ⟨i, hi⟩)
  rw [hsum] at hle
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) hle)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_all_congr_comb {α : Type} {p₁ p₂ : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, p₁ x = p₂ x) → xs.all p₁ = xs.all p₂
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (.head _), list_all_congr_comb xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.hasOwnedUnfired_congr_comb {ctx : PolyTyCtx Eff krate fd}
    {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) →
      t.hasOwnedUnfired o₁ dm = t.hasOwnedUnfired o₂ dm := by
  intro t dm h
  apply Bool.eq_iff_iff.mpr
  simp only [BackTree.hasOwnedUnfired_eq_true_iff]
  constructor <;> rintro ⟨u, hu, ho⟩
  · exact ⟨u, hu, (h u hu) ▸ ho⟩
  · exact ⟨u, hu, (h u hu).trans ho⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.partitionForChild_congr_comb {ctx : PolyTyCtx Eff krate fd}
    {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) →
      t.partitionForChild o₁ dm = t.partitionForChild o₂ dm
  | t, dm, h => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackTree.unfiredLeaves at h; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf u => dsimp only; simp [h u (.head _)] | _ => rfl
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | compose t₁ t₂ =>
          dsimp only
          rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => h u (List.mem_append_left _ hu)),
            BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => h u (List.mem_append_right _ hu))] | _ => rfl
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | seq t₁ t₂ =>
          dsimp only
          rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => h u (List.mem_append_left _ hu)),
            BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => h u (List.mem_append_right _ hu))] | _ => rfl
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | preWrap _ _ _ _ _ t₀ =>
          dsimp only; rw [list_all_congr_comb _ h, BackTree.partitionForChild_congr_comb t₀ di h] | _ => rfl
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | postWrap t₀ _ _ _ _ _ =>
          dsimp only; rw [list_all_congr_comb _ h, BackTree.partitionForChild_congr_comb t₀ di h] | _ => rfl
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | scopedPreWrap _ _ t₀ =>
          dsimp only; rw [BackTree.partitionForChild_congr_comb t₀ di h] | _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.partitionNeedForChild_congr_comb {ctx : PolyTyCtx Eff krate fd}
    {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ (k : BackKeyTree) (dm : BackDoneMask) (t : BackTree ctx GF),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) →
      k.partitionNeedForChild o₁ dm t = k.partitionNeedForChild o₂ dm t
  | k, dm, t, h => by
    unfold BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackTree.unfiredLeaves at h; simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf u => dsimp only; simp [h u (.head _)] | _ => rfl
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases k with
          | compose k₁ k₂ =>
            dsimp only
            rw [BackKeyTree.partitionNeedForChild_congr_comb k₁ dl t₁ (fun u hu => h u (List.mem_append_left _ hu)),
              BackKeyTree.partitionNeedForChild_congr_comb k₂ dr t₂ (fun u hu => h u (List.mem_append_right _ hu))]
          | _ => rfl
        | _ => rfl
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases k with
          | seq k₁ k₂ =>
            dsimp only
            rw [BackKeyTree.partitionNeedForChild_congr_comb k₁ dl t₁ (fun u hu => h u (List.mem_append_left _ hu)),
              BackKeyTree.partitionNeedForChild_congr_comb k₂ dr t₂ (fun u hu => h u (List.mem_append_right _ hu))]
          | _ => rfl
        | _ => rfl
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases k with
          | preWrap _ _ k_t =>
            dsimp only; rw [list_all_congr_comb _ h, BackKeyTree.partitionNeedForChild_congr_comb k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases k with
          | postWrap _ _ k_t =>
            dsimp only; rw [list_all_congr_comb _ h, BackKeyTree.partitionNeedForChild_congr_comb k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases k with
          | scopedPreWrap _ k_t =>
            dsimp only
            rw [list_all_congr_comb _ h, BackTree.hasOwnedUnfired_congr_comb di h,
              BackKeyTree.partitionNeedForChild_congr_comb k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe.congr_owners_comb {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners₁ owners₂ : List (BackLeaf ctx GF → Bool)}
    (hlen : owners₁.length = owners₂.length) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      (∀ (i : Nat) (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t.unfiredLeaves dm,
        owners₁[i] u = owners₂[i] u) →
      MultiPartitionSafe m owners₁ dm t need unemOut →
      MultiPartitionSafe m owners₂ dm t need unemOut
  | dm, t, need, unemOut, heq, hs => by
    unfold MultiPartitionSafe at hs ⊢
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hfilt : ∀ (P : (BackLeaf ctx GF → Bool) → Bool)
          (hP : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), P owners₁[i] = P owners₂[i]),
          (owners₂.filter P).length = (owners₁.filter P).length := by
        intro P hP; clear hs hd heq
        induction owners₁ generalizing owners₂ with
        | nil => cases owners₂ with | nil => rfl | cons _ _ => simp at hlen
        | cons a tl ih =>
          cases owners₂ with
          | nil => simp at hlen
          | cons b tl' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have h0 := hP 0 (by simp) (by simp)
            simp only [List.getElem_cons_zero] at h0
            have htl : ∀ i (hi1 : i < tl.length) (hi2 : i < tl'.length), P tl[i] = P tl'[i] := fun i hi1 hi2 => by
              have hi' := hP (i + 1) (by simp; omega) (by simp; omega)
              simpa only [List.getElem_cons_succ] using hi'
            simp only [List.filter_cons, h0]
            split <;> simp [ih hlen htl]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          dsimp only at hs ⊢
          rw [hfilt (fun p => p u) (fun i hi1 hi2 =>
            heq i hi1 hi2 u (by simp [BackTree.unfiredLeaves, BackDoneMask.isDone]))]
          exact hs
        | _ => exact False.elim hs
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => trivial | _ => exact False.elim hs
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              have h1_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₁.unfiredLeaves dl,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              have h2_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₂.unfiredLeaves dr,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              refine ⟨MultiPartitionSafe.congr_owners_comb hlen h1_eq hs.1,
                MultiPartitionSafe.congr_owners_comb hlen h2_eq hs.2.1, ?_, ?_⟩
              · intro o ho b hb
                obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)]
                rw [BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho b hb
                obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.2 _ (List.getElem_mem hi1) b hb
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
              have h1_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₁.unfiredLeaves dl,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              have h2_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₂.unfiredLeaves dr,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              refine ⟨MultiPartitionSafe.congr_owners_comb hlen h1_eq hs.1,
                MultiPartitionSafe.congr_owners_comb hlen h2_eq hs.2.1, ?_, ?_, ?_⟩
              · intro o ho b hb
                obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)]
                rw [BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho b hb
                obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                rw [BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho
                obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [BackKeyTree.partitionNeedForChild_congr_comb n₁ dl t₁ (fun u hu => (h1_eq i hi1 hi2 u hu).symm),
                  BackTree.partitionForChild_congr_comb t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm),
                  BackTree.partitionForChild_congr_comb t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                exact hs.2.2.2.2 _ (List.getElem_mem hi1)
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap preConv _ n_t =>
            cases unemOut with
            | preWrap _ _ o_t =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt (fun owns => t₀.hasOwnedUnfired owns di) fun i hi1 hi2 =>
                  BackTree.hasOwnedUnfired_congr_comb di (h0_eq i hi1 hi2)
              refine ⟨MultiPartitionSafe.congr_owners_comb hlen h0_eq hs.1, fun hc => ?_⟩
              rw [hlen_eq]; exact hs.2 hc
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ pOld pNew pOver _ =>
          cases need with
          | postWrap _ _ n_t =>
            cases unemOut with
            | postWrap postConv _ o_t =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt (fun owns => t₀.hasOwnedUnfired owns di) fun i hi1 hi2 =>
                  BackTree.hasOwnedUnfired_congr_comb di (h0_eq i hi1 hi2)
              refine ⟨MultiPartitionSafe.congr_owners_comb hlen h0_eq hs.1, (fun hc => ?_), hs.2.2⟩
              rcases hs.2.1 hc with ⟨h1, h2, h3, h4⟩
              refine ⟨hlen_eq ▸ h1, (fun hp => hlen_eq ▸ h2 hp), h3, fun o ho hall => ?_⟩
              obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
              have hi1 : i < owners₁.length := hlen ▸ hi2
              have hall1 : (t₀.unfiredLeaves di).all owners₁[i] = false := by
                rw [list_all_congr_comb _ (h0_eq i hi1 hi2)]; exact hall
              rw [BackTree.partitionForChild_congr_comb t₀ di (fun u hu => (h0_eq i hi1 hi2 u hu).symm)]
              exact h4 _ (List.getElem_mem hi1) hall1
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases need with
          | scopedPreWrap _ n_t =>
            cases unemOut with
            | scopedPreWrap _ o_t =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt (fun owns => t₀.hasOwnedUnfired owns di) fun i hi1 hi2 =>
                  BackTree.hasOwnedUnfired_congr_comb di (h0_eq i hi1 hi2)
              refine ⟨MultiPartitionSafe.congr_owners_comb hlen h0_eq hs.1,
                (fun hex => hlen_eq ▸ hs.2.1 hex), hs.2.2.1, fun o ho b hb => ?_⟩
              obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
              have hi1 : i < owners₁.length := hlen ▸ hi2
              rw [BackTree.partitionForChild_congr_comb t₀ di (fun u hu => (h0_eq i hi1 hi2 u hu).symm)] at hb
              exact hs.2.2.2 _ (List.getElem_mem hi1) b hb
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.NoEmptyUnconvPre.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {need : BackKeyTree},
      t.NoEmptyUnconvPre need → t.stripAllPosts.NoEmptyUnconvPre need
  | .leaf _, _ => id
  | .bypass _ _ _, _ => id
  | .compose _ _, .compose _ _ => fun h =>
    ⟨BackTree.NoEmptyUnconvPre.stripAllPosts h.1, BackTree.NoEmptyUnconvPre.stripAllPosts h.2⟩
  | .seq _ _, .seq _ _ => fun h =>
    ⟨BackTree.NoEmptyUnconvPre.stripAllPosts h.1, BackTree.NoEmptyUnconvPre.stripAllPosts h.2⟩
  | .preWrap _ _ _ _ _ _, .preWrap _ _ _ => fun h =>
    ⟨h.1, BackTree.NoEmptyUnconvPre.stripAllPosts h.2⟩
  | .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t => fun h =>
    BackTree.NoEmptyUnconvPre.stripAllPosts (t := t₀) (need := n_t) h
  | .scopedPreWrap _ _ t₀, .scopedPreWrap _ n_t => fun h =>
    BackTree.NoEmptyUnconvPre.stripAllPosts (t := t₀) (need := n_t) h
  | .compose _ _, .leaf _ | .compose _ _, .seq _ _ | .compose _ _, .preWrap _ _ _
  | .compose _ _, .postWrap _ _ _ | .compose _ _, .scopedPreWrap _ _ => id
  | .seq _ _, .leaf _ | .seq _ _, .compose _ _ | .seq _ _, .preWrap _ _ _
  | .seq _ _, .postWrap _ _ _ | .seq _ _, .scopedPreWrap _ _ => id
  | .preWrap _ _ _ _ _ _, .leaf _ | .preWrap _ _ _ _ _ _, .compose _ _ | .preWrap _ _ _ _ _ _, .seq _ _
  | .preWrap _ _ _ _ _ _, .postWrap _ _ _ | .preWrap _ _ _ _ _ _, .scopedPreWrap _ _ => id
  | .postWrap _ _ _ _ _ _, .leaf _ | .postWrap _ _ _ _ _ _, .compose _ _ | .postWrap _ _ _ _ _ _, .seq _ _
  | .postWrap _ _ _ _ _ _, .preWrap _ _ _ | .postWrap _ _ _ _ _ _, .scopedPreWrap _ _ => id
  | .scopedPreWrap _ _ _, .leaf _ | .scopedPreWrap _ _ _, .compose _ _ | .scopedPreWrap _ _ _, .seq _ _
  | .scopedPreWrap _ _ _, .preWrap _ _ _ | .scopedPreWrap _ _ _, .postWrap _ _ _ => id

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.NoEmptyUnconvPre.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {need : BackKeyTree},
      t.NoEmptyUnconvPre need → (t.stripFiredPosts dm).NoEmptyUnconvPre need
  | t, dm, need, h => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact h.stripAllPosts
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact h
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose _ _ => cases need with | compose _ _ => exact ⟨h.1.stripFiredPosts dl, h.2.stripFiredPosts dr⟩ | _ => exact h
          | _ => exact h
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq _ _ => cases need with | seq _ _ => exact ⟨h.1.stripFiredPosts dl, h.2.stripFiredPosts dr⟩ | _ => exact h
          | _ => exact h
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ _ => cases need with | preWrap _ _ _ => exact ⟨h.1, h.2.stripFiredPosts di⟩ | _ => exact h
          | _ => exact h
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap _ _ _ _ _ _ => cases need with | postWrap _ _ _ => exact BackTree.NoEmptyUnconvPre.stripFiredPosts di h | _ => exact h
          | _ => exact h
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ _ => cases need with | scopedPreWrap _ _ => exact BackTree.NoEmptyUnconvPre.stripFiredPosts di h | _ => exact h
          | _ => exact h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreeUnblockedOut.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut t.stripAllPosts remSelf nt ot blocked readyOut := by
  intro t remSelf nt ot blocked readyOut hu
  induction hu with
  | nil => exact .nil
  | empty_blocked => exact .empty_blocked
  | mono_ready hs _ ih => exact .mono_ready hs ih
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | leaf hdisj => exact .leaf hdisj
  | preWrapFalse hdisj _ ih => exact .preWrapFalse hdisj ih
  | preWrapTrue _ ih => exact .preWrapTrue ih
  | postWrapFalse hdisj hs _ ih => exact .postWrapFalse hdisj hs ih
  | postWrapFalse_conv hs _ ih => exact .postWrapFalse_conv hs ih
  | postWrapTrue _ ih => exact .postWrapTrue ih
  | scopedPreWrap _ ih => exact .scopedPreWrap ih
  | compose_left hrem hs1 hs2 hni2 hni1 ho12 _ ih => exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | compose_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 => exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2
  | seq_left hrem hs1 hs2 hni2 hni1 ho12 _ ih => exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | seq_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 => exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreeUnblockedOut.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.stripFiredPosts dm) remSelf nt ot blocked readyOut
  | t, dm, remSelf, nt, ot, blocked, readyOut, hu => by
    induction hu generalizing dm with
    | nil => exact .nil
    | empty_blocked => exact .empty_blocked
    | mono_ready hs _ ih => exact .mono_ready hs (ih dm)
    | append _ _ ih1 ih2 => exact .append (ih1 dm) (ih2 dm)
    | @leaf u _ _ _ _ hdisj =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact .leaf hdisj
      · cases dm with
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.leaf u) _ _ _ _ _; exact .leaf hdisj
    | preWrapFalse hdisj hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.preWrapFalse hdisj hu_sub)
      · cases dm with
        | preWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .preWrapFalse hdisj (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _; exact .preWrapFalse hdisj hu_sub
    | preWrapTrue hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.preWrapTrue hu_sub)
      · cases dm with
        | preWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .preWrapTrue (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _; exact .preWrapTrue hu_sub
    | postWrapFalse hdisj hs hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.postWrapFalse hdisj hs hu_sub)
      · cases dm with
        | postWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse hdisj hs (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapFalse hdisj hs hu_sub
    | postWrapFalse_conv hs hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.postWrapFalse_conv hs hu_sub)
      · cases dm with
        | postWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse_conv hs (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapFalse_conv hs hu_sub
    | postWrapTrue hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.postWrapTrue hu_sub)
      · cases dm with
        | postWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapTrue (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapTrue hu_sub
    | scopedPreWrap hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.scopedPreWrap hu_sub)
      · cases dm with
        | scopedPreWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.scopedPreWrap _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .scopedPreWrap (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | postWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.scopedPreWrap _ _ _) _ _ _ _ _; exact .scopedPreWrap hu_sub
    | compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub)
      · cases dm with
        | compose d dl dr =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 (ih dl)
        | leaf d | bypass d | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _; exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
    | compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2)
      · cases dm with
        | compose d dl dr =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 (ih1 dl) (ih2 dr)
        | leaf d | bypass d | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _; exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2
    | seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub)
      · cases dm with
        | seq d dl dr =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 (ih dl)
        | leaf d | bypass d | compose d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _; exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
    | seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact BackTreeUnblockedOut.stripAllPosts (.seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2)
      · cases dm with
        | seq d dl dr =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 (ih1 dl) (ih2 dr)
        | leaf d | bypass d | compose d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _; exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → BackTreePlan t.stripAllPosts remSelf nt ot
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _
  | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 => .preWrapFalse _ _ _ _ _ hp.stripAllPosts h1 h2 h3 h4
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp => .preWrapTrue _ _ _ _ _ hp.stripAllPosts
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 => .postWrapFalse _ _ _ _ _ hp.stripAllPosts h1 h2 h3
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp => .postWrapTrue _ _ _ _ _ hp.stripAllPosts
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt => .scopedPreWrap _ _ cs_rem hp.stripAllPosts hcs hcnt
  | _, _, _, _, .compose_rlr h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
    .compose_rlr h1.stripAllPosts h2.stripAllPosts hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu.stripAllPosts
  | _, _, _, _, .seq h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
    .seq h1.stripAllPosts h2.stripAllPosts hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → BackTreePlan (t.stripFiredPosts dm) remSelf nt ot
  | t, dm, remSelf, nt, ot, hp => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact hp.stripAllPosts
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact hp
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose _ _ =>
            cases hp with | compose_rlr h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
              exact .compose_rlr (h1.stripFiredPosts dl) (h2.stripFiredPosts dr)
                hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 (hu.stripFiredPosts dl)
          | _ => exact hp
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq _ _ =>
            cases hp with | seq h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
              exact .seq (h1.stripFiredPosts dl) (h2.stripFiredPosts dr)
                hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12
          | _ => exact hp
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ _ =>
            cases hp with
            | preWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 h4 => exact .preWrapFalse _ _ _ _ _ (hp₀.stripFiredPosts di) h1 h2 h3 h4
            | preWrapTrue _ _ _ _ _ hp₀ => exact .preWrapTrue _ _ _ _ _ (hp₀.stripFiredPosts di)
          | _ => exact hp
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap _ _ _ _ _ _ =>
            cases hp with
            | postWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 => exact .postWrapFalse _ _ _ _ _ (hp₀.stripFiredPosts di) h1 h2 h3
            | postWrapTrue _ _ _ _ _ hp₀ => exact .postWrapTrue _ _ _ _ _ (hp₀.stripFiredPosts di)
          | _ => exact hp
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ _ =>
            cases hp with | scopedPreWrap _ _ cs_rem hp₀ hcs hcnt =>
              exact .scopedPreWrap _ _ cs_rem (hp₀.stripFiredPosts di) hcs hcnt
          | _ => exact hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.count_le_need_comb {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → ∀ q, remSelf.count q ≤ nt.flatten.count q
  | .leaf _, _, _, _, .leaf _ _ _, _ => by simp
  | .bypass _ _ _, _, _, _, .bypass _ _ _ _ _, _ => by simp
  | .preWrap _ _ preOldIn _ _ _, remSelf, _, _, .preWrapFalse _ _ _ _ _ hp hno _ _ hcnt, q => by
    have ih := hp.count_le_need_comb q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : preOldIn.count q = 0 := List.count_eq_zero.mpr fun hm => hno q hm (List.count_pos_iff.mp hrem)
      have hcntq := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢; omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapTrue _ _ _ _ _ hp, q => by simpa [BackKeyTree.flatten] using hp.count_le_need_comb q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapFalse _ _ _ _ _ hp _ _ _, q => by simpa [BackKeyTree.flatten] using hp.count_le_need_comb q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapTrue _ _ _ _ _ hp, q => by simpa [BackKeyTree.flatten] using hp.count_le_need_comb q
  | .scopedPreWrap _ _ _, remSelf, _, _, .scopedPreWrap _ _ cs_rem₀ hp hcs hcnt, q => by
    have ih := hp.count_le_need_comb q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : (cs_rem₀.map fun c => (c.1, c.2.1)).count q = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; exact (hcs c hc).2.1 (heq ▸ List.count_pos_iff.mp hrem)
      have hq1 : (cs_rem₀.map fun c => (c.1, c.2.2)).count q = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; exact (hcs c hc).2.2 (heq ▸ List.count_pos_iff.mp hrem)
      have hcntq := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢; rw [hq0, hq1, Nat.add_zero, Nat.add_zero] at hcntq; omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .compose _ _, _, _, _, .compose_rlr _ _ hrem _ _ hn1 hn2 _ _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q; simp only [BackKeyTree.flatten, List.count_append]; omega
  | .seq _ _, _, _, _, .seq _ _ hrem _ _ hn1 hn2 _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q; simp only [BackKeyTree.flatten, List.count_append]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.hasOwnedUnfired_false_const_comb {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      t.hasOwnedUnfired (fun _ => false) dm = false := fun t dm => by
  cases ho : t.hasOwnedUnfired (fun _ => false) dm with
  | false => rfl
  | true =>
    obtain ⟨u, _, hfu⟩ := (BackTree.hasOwnedUnfired_eq_true_iff _ t dm).mp ho
    cases hfu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.partitionForChild_false_comb {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool}
      {cancel : List (BackSlotKey × SymTy)} {need unemOut : BackKeyTree},
      dm.Matches t done →
      t.NoEmptyUnconvPre need →
      dm.ConsistentWith m t need unemOut →
      BackTreePlan t cancel need unemOut →
      BackTreePlan (t.partitionForChild (fun _ => false) dm) []
        (need.partitionNeedForChild (fun _ => false) dm t)
        (unemOut.partitionNeedForChild (fun _ => false) dm t)
  | t, dm, _, cancel, need, unemOut, hm, hne, hcons, hp => by
    unfold BackTree.partitionForChild BackKeyTree.partitionNeedForChild
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons ⊢
      have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil hcons.2.2.1
      rwa [hcnil] at hp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u => exact .bypass _ _ _ _ _
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | bypass _ _ _ => exact .bypass _ _ _ _ _ | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                cases hp with
                | compose_rlr hp1 hp2 _ _ _ _ _ _ _ _ _ =>
                  have ih1 := BackTreePlan.partitionForChild_false_comb hm.2.1 hne.1 hcons.1 hp1
                  have ih2 := BackTreePlan.partitionForChild_false_comb hm.2.2 hne.2 hcons.2 hp2
                  have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const_comb dl)
                  have hnil2 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.2 hcons.2 (t₂.hasOwnedUnfired_false_const_comb dr)
                  exact .compose_rlr (edge₁ := []) (edge₂ := []) ih1 ih2
                    (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                    (fun _ => by simp) (fun _ => by simp) (fun _ h => by cases h) (fun _ h => by cases h)
                    (fun _ h => by rw [hnil1.2] at h; cases h) .nil
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                cases hp with
                | seq hp1 hp2 _ _ _ _ _ _ _ _ =>
                  have ih1 := BackTreePlan.partitionForChild_false_comb hm.2.1 hne.1 hcons.1 hp1
                  have ih2 := BackTreePlan.partitionForChild_false_comb hm.2.2 hne.2 hcons.2 hp2
                  have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const_comb dl)
                  exact .seq (edge₂ := []) ih1 ih2
                    (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                    (fun _ => by simp) (fun _ => by simp) (fun _ h => by cases h) (fun _ h => by cases h)
                    (fun _ h => by rw [hnil1.2] at h; cases h)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap pre pNew pOld pF pInt t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap c_o o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
                · have hu_nil : t₀.unfiredLeaves di = [] := by
                    cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                  have ⟨hn0, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu_nil
                  have hconv_t : preConv = true := by
                    cases preConv
                    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 rfl))
                      have := (hpf rfl).2.1 p₀; rw [hn0, List.count_nil] at this
                      exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                    · rfl
                  subst hconv_t
                  have hnt_ext : n_t = n_ext := (hpt rfl).1; subst hnt_ext
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0; subst hcnil
                  simp only [hall, ↓reduceIte, beq_self_eq_true, Bool.or_true,
                    t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall]
                  exact hp
                · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                  cases hp with
                  | preWrapFalse _ _ _ _ _ hp₀ _ _ _ _ =>
                    exact .seq (edge₂ := []) (.bypass _ _ _ _ _)
                      (BackTreePlan.partitionForChild_false_comb hm.2 hne.2 hci hp₀)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                  | preWrapTrue _ _ _ _ _ hp₀ =>
                    exact .seq (edge₂ := []) (.bypass _ _ _ _ _)
                      (BackTreePlan.partitionForChild_false_comb hm.2 hne.2 hci hp₀)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
                · have hu_nil : t₀.unfiredLeaves di = [] := by
                    cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                  have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu_nil
                  have hoext0 : o_ext.flatten = [] := by
                    cases postConv
                    · have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp₀ => by
                        have := (hpf rfl).2.2.1 p; rw [ho0, List.count_nil] at this
                        exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                      have hpnew : pNew = [] := by
                        cases hpn : pNew with
                        | nil => rfl
                        | cons a tl => exact absurd (hne_in (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                      exact List.eq_nil_iff_forall_not_mem.mpr fun p hp₀ => by
                        have hcnt := (hpf rfl).2.2.2 p; rw [hpold, hpnew, ho0, List.count_nil] at hcnt
                        have := List.count_pos_iff.mpr hp₀; omega
                    · rw [(hpt rfl).1]; exact ho0
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil hoext0; subst hcnil
                  have hpart_t := t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall
                  have hpart_n := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall
                  have hpart_o := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall
                  by_cases hc_o : (postConv || (o_ext == o_t)) = true
                  · have hoeq : o_ext = o_t := by
                      rcases Bool.or_eq_true_iff.mp hc_o with rfl | heqb
                      · exact (hpt rfl).1
                      · exact beq_iff_eq.mp heqb
                    simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_o, hpart_t, hpart_n, hpart_o]
                    simpa [hoeq] using hp
                  · have hc_of : (postConv || (o_ext == o_t)) = false := Bool.eq_false_iff.mpr hc_o
                    simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_of,
                      Bool.false_eq_true, hpart_t, hpart_n, hpart_o]
                    exact hp
                · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                  have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2 hci (t₀.hasOwnedUnfired_false_const_comb di)
                  cases hp with
                  | postWrapFalse _ _ _ _ _ hp₀ _ _ _ =>
                    exact .seq (edge₂ := []) (BackTreePlan.partitionForChild_false_comb hm.2 hne hci hp₀) (.bypass _ _ _ _ _)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by rw [hnil0.2] at h; cases h)
                  | postWrapTrue _ _ _ _ _ hp₀ =>
                    exact .seq (edge₂ := []) (BackTreePlan.partitionForChild_false_comb hm.2 hne hci hp₀) (.bypass _ _ _ _ _)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by rw [hnil0.2] at h; cases h)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap wrapFn cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rcases hcons with ⟨rfl, _, hnone, hci⟩
                by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
                · have hu_nil : t₀.unfiredLeaves di = [] := by
                    cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                  have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu_nil
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0; subst hcnil
                  simp only [hall, Bool.true_or, ↓reduceIte,
                    t₀.partitionForChild_eq_self_of_all_unfired _ di hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall]
                  exact hp
                · simp only [hall, t₀.hasOwnedUnfired_false_const_comb di, Bool.and_false, Bool.or_self]
                  cases hp with
                  | scopedPreWrap _ _ _ hp₀ _ _ =>
                    have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      (fun _ => false) hm.2 hci (t₀.hasOwnedUnfired_false_const_comb di)
                    exact .scopedPreWrap wrapFn cs []
                      (BackTreePlan.partitionForChild_false_comb hm.2 hne hci hp₀)
                      (fun _ h => by cases h) (fun q => by simp [hnil0.1])
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem finRange_filter_eq_length_comb (n : Nat) (i₀ : Fin n) :
    ((List.finRange n).filter (fun i => decide (i = i₀))).length = 1 := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hmem : i₀ ∈ (List.finRange n).filter (fun i => decide (i = i₀)) :=
    List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true rfl⟩
  have hndf : ((List.finRange n).filter (fun i => decide (i = i₀))).Nodup := hnd.filter _
  cases h : (List.finRange n).filter (fun i => decide (i = i₀)) with
  | nil => rw [h] at hmem; cases hmem
  | cons a tl =>
    cases tl with
    | nil => rfl
    | cons b tl' =>
      rw [h, List.nodup_cons] at hndf
      have ha := (List.mem_filter.mp (h ▸ List.Mem.head (b :: tl'))).2
      have hb := (List.mem_filter.mp (h ▸ List.Mem.tail a (List.Mem.head tl'))).2
      simp only [decide_eq_true_eq] at ha hb
      exact absurd (ha.trans hb.symm) (fun he => hndf.1 (he ▸ .head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_finRange_owner_le_one_comb {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
    (P : (BackLeaf ctx GF → Bool) → Bool) (hfalse : P (fun _ => false) = false) :
    (((List.finRange n).map fun idx _ => decide (idx = i₀)).filter P).length ≤ 1 := by
  rw [List.filter_map, List.length_map]
  have hnd : ((List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀))).Nodup :=
    (List.nodup_finRange n).filter _
  cases hf : (List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀)) with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      rw [hf, List.nodup_cons] at hnd
      have ha := (List.mem_filter.mp (hf ▸ List.Mem.head (b :: tl'))).2
      have hb := (List.mem_filter.mp (hf ▸ List.Mem.tail a (List.Mem.head tl'))).2
      dsimp only [Function.comp_def] at ha hb
      have ha0 : a = i₀ := Classical.byContradiction fun hne => by simp [hne, hfalse] at ha
      have hb0 : b = i₀ := Classical.byContradiction fun hne => by simp [hne, hfalse] at hb
      exact absurd (ha0.trans hb0.symm) (fun he => hnd.1 (he ▸ .head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_finRange_owner_eq_one_comb {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
    (P : (BackLeaf ctx GF → Bool) → Bool)
    (hfalse : P (fun _ => false) = false) (htrue : P (fun _ => true) = true) :
    (((List.finRange n).map fun idx _ => decide (idx = i₀)).filter P).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hfc : ((List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀))) =
      (List.finRange n).filter fun idx => decide (idx = i₀) :=
    List.filter_congr fun idx _ => by
      dsimp only [Function.comp_def]
      by_cases heq : idx = i₀ <;> simp [heq, htrue, hfalse]
  rw [hfc]; exact finRange_filter_eq_length_comb n i₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe_of_singleOwner_comb {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {n : Nat} (i₀ : Fin n) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → t.NoEmptyUnconvPre need → dm.Matches t done →
      dm.ConsistentWith m t need unemOut → dm.WellFormedRun m t need unemOut →
      MultiPartitionSafe m ((List.finRange n).map fun idx _ => decide (idx = i₀)) dm t need unemOut
  | dm, t, done, need, unemOut, hc, hne, hm, hcons, hwf => by
    unfold MultiPartitionSafe; unfold BackDoneMask.ConsistentWith at hcons; unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf ⊢
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          dsimp only; rw [List.filter_map, List.length_map]; exact finRange_filter_eq_length_comb n i₀
        | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => trivial | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
          refine ⟨MultiPartitionSafe_of_singleOwner_comb i₀ hc.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.1,
            MultiPartitionSafe_of_singleOwner_comb i₀ hc.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2, ?_, ?_⟩
          · intro owns how b hb
            rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot, t₁.partitionForChild_all_true hm.2.1]; rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb
              exact hwf.2.2.1 b hb
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.1 hne.1 hcons.1 hwf.2.2.2.2.1
              exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
          · intro owns how b hb
            rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot, t₂.partitionForChild_all_true hm.2.2]; rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb
              exact hwf.2.2.2.1 b hb
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2 hne.2 hcons.2 hwf.2.2.2.2.2
              exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
          refine ⟨MultiPartitionSafe_of_singleOwner_comb i₀ hc.2.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1,
            MultiPartitionSafe_of_singleOwner_comb i₀ hc.2.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
          · intro owns how b hb
            rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot, t₁.partitionForChild_all_true hm.2.1]; rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb
              exact hwf.2.2.1 b hb
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.1 hne.1 hcons.1 hwf.2.2.2.2.2.2.1
              exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
          · intro owns how b hb
            rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot, t₂.partitionForChild_all_true hm.2.2]; rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb
              exact hwf.2.2.2.1 b hb
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2 hne.2 hcons.2 hwf.2.2.2.2.2.2.2
              exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
          · intro owns how
            rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot, t₁.partitionForChild_all_true hm.2.1, t₂.partitionForChild_all_true hm.2.2,
                BackKeyTree.partitionNeedForChild_of_all_owned _ hm.2.1 hcons.1 (.inl rfl)
                  (List.all_eq_true.mpr fun _ _ => rfl)]
              exact ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const_comb dl)
              refine ⟨(fun p hp => by rw [hnil1.1] at hp; cases hp), fun k hk hmem => ?_⟩
              have hk1 : k ∈ t₁.internalKeys := (t₁.partitionForChild_keys_sub _ dl).2.1 k hk
              rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, hqk⟩
              rcases t₂.partitionForChild_allOutKeys_sub_or_written (fun _ => false) dr hq with hq2 | hw2
              · exact hwf.2.2.2.2.2.1 k hk1 (List.mem_map.mpr ⟨q, hq2, hqk⟩)
              · exact hc.1 k hk1 (hqk ▸ hw2)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ pNew pOld pF _ t₀ =>
          cases need with
          | preWrap preConv n_ext n_t =>
            cases unemOut with
            | preWrap _ o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2
              refine ⟨MultiPartitionSafe_of_singleOwner_comb i₀ hc.2.2 hne.2 hm.2 hci hwf0, fun hc_f =>
                ⟨filter_finRange_owner_le_one_comb n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const_comb di),
                 fun _ => ⟨hne.1 hc_f, filter_finRange_owner_eq_one_comb n i₀
                   (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const_comb di) ?_⟩⟩⟩
              cases hu : t₀.unfiredLeaves di with
              | nil =>
                have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu
                obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 hc_f))
                have := (hpf hc_f).2.1 p₀; rw [hn0, List.count_nil] at this
                exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
              | cons u₀ _ => exact (BackTree.hasOwnedUnfired_eq_true_iff _ t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ pOld pNew pOver _ =>
          cases need with
          | postWrap _ n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
          rcases hcons with ⟨⟨rfl, rfl⟩, _, hpf, _, hci⟩
          have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨MultiPartitionSafe_of_singleOwner_comb i₀ hc.2.2.2.2 hne hm.2 hci hwf0, fun hc_f => ?_, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          refine ⟨filter_finRange_owner_le_one_comb n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const_comb di),
            (fun hpold_ne => filter_finRange_owner_eq_one_comb n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const_comb di) ?_),
            (fun hpold_nil => List.eq_nil_iff_forall_not_mem.mpr fun k hk => by have := hc.2.2.1 k hk; simp [hpold_nil] at this),
            fun owns how hall_f => ?_⟩
          · cases hu : t₀.unfiredLeaves di with
            | nil =>
              have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu
              obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld hpold_ne
              have := (hpf hc_f).2.2.1 p₀; rw [ho0, List.count_nil] at this
              exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
            | cons u₀ _ => exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
          · rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
            by_cases heq : idx = i₀
            · exfalso
              have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
              rw [hot] at hall_f; simp at hall_f
            · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
              rw [hof]
              have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2.2.2 hne hci hwf0
              exact Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ cs t₀ =>
          cases need with
          | scopedPreWrap n_ext n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
          rcases hcons with ⟨rfl, _, _, hci⟩
          rcases hwf with ⟨_, _, _, hc_ni, hc_ao, hbp_g, _, _, hwf0⟩
          refine ⟨MultiPartitionSafe_of_singleOwner_comb i₀ (t := t₀) (dm := di) hc hne hm.2 hci hwf0,
            (fun ⟨c, _, hcm⟩ => filter_finRange_owner_eq_one_comb n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const_comb di) ?_),
            (fun c hc_m hmem => ?_), (fun owns _ b hb k hk hmem => ?_)⟩
          · cases hu : t₀.unfiredLeaves di with
            | nil =>
              have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu
              rw [hn0] at hcm; cases hcm
            | cons u₀ _ => exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
          · have hcnt := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys hm.2 hci hwf0 (c.1, c.2.2)
            have hm_ao := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hmem) hcnt)
            exact hc_ao c hc_m (c.1, c.2.2) hm_ao rfl
          · rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc_m, rfl⟩
            rcases t₀.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb with hreq | htb
            · exact hbp_g b hreq c.1 hk (List.mem_map.mpr ⟨c, hc_m, rfl⟩)
            · exact hc_ni c hc_m (List.mem_append_left _ (List.mem_append_right _
                (t₀.treeBypasses_doneKeys_sub_writtenKeys htb c.1 hk)))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_add_eq_zero_comb {α : Type} (f : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x = 0) → xs.foldr (fun x acc => f x + acc) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldr_cons, h x (.head _), foldr_add_eq_zero_comb f xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_add_eq_of_filter_one_comb {α : Type} (p : α → Bool) (f : α → Nat) (c : Nat) :
    ∀ xs : List α, (xs.filter p).length = 1 →
      (∀ x ∈ xs, p x = false → f x = 0) →
      (∀ x ∈ xs, p x = true → f x = c) →
      xs.foldr (fun x acc => f x + acc) 0 = c
  | [], hl, _, _ => by simp at hl
  | x :: xs, hl, hf, ht => by
    simp only [List.foldr_cons]
    by_cases hpx : p x = true
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons] at hl
      have hl0 : (xs.filter p).length = 0 := by omega
      have hxs : ∀ y ∈ xs, f y = 0 := fun y hy => by
        have hpy : p y = false := by
          cases hp : p y with
          | false => rfl
          | true =>
            have hmem : y ∈ xs.filter p := List.mem_filter.mpr ⟨hy, hp⟩
            rw [List.length_eq_zero_iff.mp hl0] at hmem; cases hmem
        exact hf y (.tail _ hy) hpy
      rw [ht x (.head _) hpx, foldr_add_eq_zero_comb f xs hxs, Nat.add_zero]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte] at hl
      rw [hf x (.head _) hpf, Nat.zero_add]
      exact foldr_add_eq_of_filter_one_comb p f c xs hl
        (fun y hy => hf y (.tail _ hy)) (fun y hy => ht y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem unemOut_flatten_none {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → dm.Matches t done → dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      ∀ q ∈ unemOut.flatten, m q.1 = none
  | t, dm, _, need, unemOut, hc, hm, hcons, hwf, q, hq => by
    unfold BackDoneMask.ConsistentWith at hcons; unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; rw [hcons.2.2.1] at hq; cases hq
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          rw [hcons.2.2] at hq; exact hcons.1 q.1 (hc.2.1 q (by simpa [BackKeyTree.flatten] using hq))
        | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => simp [hcons.2, BackKeyTree.flatten] at hq | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
          simp only [BackKeyTree.flatten, List.mem_append] at hq
          rcases hq with h1 | h2
          · exact unemOut_flatten_none hc.1 hm.2.1 hcons.1 hwf.2.2.2.2.1 q h1
          · exact unemOut_flatten_none hc.2 hm.2.2 hcons.2 hwf.2.2.2.2.2 q h2
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
          simp only [BackKeyTree.flatten, List.mem_append] at hq
          rcases hq with h1 | h2
          · exact unemOut_flatten_none hc.2.1 hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1 q h1
          · exact unemOut_flatten_none hc.2.2 hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2 q h2
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap _ _ n_t =>
            cases unemOut with
            | preWrap _ o_ext o_t =>
          rw [hcons.1.2] at hq
          exact unemOut_flatten_none hc.2.2 hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2 q
            (by simpa [BackKeyTree.flatten] using hq)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ pOld pNew pOver _ =>
          cases need with
          | postWrap _ _ n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, hpf, hpt, hci⟩
              have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              cases postConv
              · have hc' := hpf rfl
                have hcnt := hc'.2.2.2 q
                have hq0 := List.count_pos_iff.mpr (by simpa [BackKeyTree.flatten] using hq : q ∈ o_ext.flatten)
                by_cases hnew : 0 < pNew.count q
                · cases hov : pOver.isEmpty
                  · have hpne : pOver ≠ [] := fun h => by simp [h] at hov
                    have hmem := hc.2.2.2.1 hpne q (List.count_pos_iff.mp hnew)
                    exact hc'.1 q.1 hmem
                  · exact hc'.2.1 q.1 (by simp only [hov, ↓reduceIte, List.mem_map]; exact ⟨q, List.count_pos_iff.mp hnew, rfl⟩)
                · exact unemOut_flatten_none hc.2.2.2.2 hm.2 hci hwf0 q (List.count_pos_iff.mp (by omega))
              · rw [(hpt rfl).1] at hq
                exact unemOut_flatten_none hc.2.2.2.2 hm.2 hci hwf0 q (by simpa [BackKeyTree.flatten] using hq)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases need with
          | scopedPreWrap _ n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
              rw [hcons.1] at hq
              exact unemOut_flatten_none (t := t₀) (dm := di) hc hm.2 hcons.2.2.2 hwf.2.2.2.2.2.2.2.2 q
                (by simpa [BackKeyTree.flatten] using hq)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_finRange_zipWith_append {α : Type} [DecidableEq α] (q : α) :
    ∀ (xs ys : List (List α)), xs.length = ys.length →
      (List.finRange (List.zipWith (· ++ ·) xs ys).length).foldr
        (fun idx acc => (List.zipWith (· ++ ·) xs ys)[idx.val].count q + acc) 0 =
      (List.finRange xs.length).foldr (fun idx acc => xs[idx.val].count q + acc) 0 +
      (List.finRange ys.length).foldr (fun idx acc => ys[idx.val].count q + acc) 0
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := foldr_finRange_zipWith_append q xs ys h
    simp only [List.zipWith_cons_cons, List.length_cons, List.finRange_succ, List.foldr_cons,
      List.foldr_map, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.count_append]
    omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem SlotMapExtends.none_of_extends {ctx : PolyTyCtx Eff krate fd}
    {m₁ m₂ : SlotValMap ctx} (hext : SlotMapExtends m₁ m₂) {k : BackSlotKey}
    (h : m₂ k = none) : m₁ k = none := by
  cases hm : m₁ k with
  | none => rfl
  | some v => exact absurd (hext k v hm) (by simp [h])

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def BackTreePartitionSpecAux {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (t : BackTree ctx GF)
    (extScope : List (BackSlotKey × SymTy))
    (wireGroups : List (List (BackSlotKey × SymTy))) : Prop :=
  ∀ (m_st : SlotValMap ctx) (need_st unem_st : BackKeyTree) (done_st : Bool)
      (dm : BackDoneMask) (cancel_st : List (BackSlotKey × SymTy))
      (childWireIns : List (List (BackSlotKey × SymTy))),
    SlotMapExtends m m_st →
    childWireIns ≠ [] →
    SlotMapAllFired m_st t.zeroInFiredKeys →
    t.NoEmptyUnconvPre need_st →
    dm.Matches t done_st →
    dm.ConsistentWith m_st t need_st unem_st →
    dm.WellFormedRun m_st t need_st unem_st →
    BackTreePlan t cancel_st need_st unem_st →
    SlotMapDisjoint m_st (cancel_st.map Prod.fst) →
    dm.UnfiredIdleAt m_st t need_st →
    (unem_st.flatten.map Prod.fst).Nodup →
    (∀ q ∈ need_st.flatten, (m_st q.1).isSome = true ∨ q ∈ cancel_st ∨ q ∈ extScope) →
    (∀ q ∈ need_st.flatten, (m_st q.1).isSome = true ∨ q ∈ cancel_st ∨ ∃ wi ∈ childWireIns, q ∈ wi) →
    (∀ g ∈ wireGroups, ∃ wi ∈ childWireIns,
      ∀ q ∈ g, q ∈ need_st.flatten → m_st q.1 = none → q ∉ cancel_st → q ∈ wi) →
    ∃ (owners : List (BackLeaf ctx GF → Bool)) (remSelfs : List (List (BackSlotKey × SymTy))),
      owners.length = childWireIns.length ∧
      remSelfs.length = childWireIns.length ∧
      MultiPartitionSafe m_st owners dm (t.stripFiredPosts dm) need_st unem_st ∧
      (∀ u ∈ (t.stripFiredPosts dm).unfiredLeaves dm, u.inKeys ≠ [] ∨ u.firedSet = []) ∧
      (∀ owns ∈ owners, ∀ b ∈ (t.stripFiredPosts dm).ownedBypasses,
        b.DoneAt m_st ∨ b ∈ ((t.stripFiredPosts dm).partitionForChild owns dm).ownedBypasses ∨
        ∀ k ∈ b.guardKeys, m_st k = none → k ∉ ((t.stripFiredPosts dm).partitionForChild owns dm).writtenKeys) ∧
      (∀ (i : Nat) (hi1 : i < owners.length) (hi2 : i < remSelfs.length) (hi3 : i < childWireIns.length),
        let t_i := (t.stripFiredPosts dm).partitionForChild owners[i] dm
        let n_i := need_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
        let o_i := unem_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
        BackTreePlan t_i remSelfs[i] n_i o_i ∧
        (∀ q, remSelfs[i].count q ≤ o_i.flatten.count q) ∧
        (∀ q, remSelfs[i].count q ≤ n_i.flatten.count q) ∧
        (∀ q ∈ n_i.flatten, m_st q.1 = none → q ∈ remSelfs[i] ∨ q ∈ childWireIns[i])) ∧
      (∀ q, (List.finRange remSelfs.length).foldr (fun idx acc => remSelfs[idx.val].count q + acc) 0 =
        cancel_st.count q)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem comb_cross_bypass {ctx : PolyTyCtx Eff krate fd}
    {m m_st : SlotValMap ctx} {tA tB : BackTree ctx GF} {dA dB : BackDoneMask}
    {ownsA ownsB : BackLeaf ctx GF → Bool}
    (hext : SlotMapExtends m m_st)
    (hwBA : ∀ k ∈ tB.writtenKeys, m k = none → k ∉ tA.writtenKeys)
    (hbAB : ∀ b ∈ tA.bypassReqs, b.DoneAt m ∨ b ∈ tB.ownedBypasses ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ tB.writtenKeys)
    (htbAB : ∀ b ∈ tA.treeBypasses, ∀ k ∈ b.idleInKeys.map Prod.fst, m k = none → k ∉ tB.writtenKeys)
    (hownB : ∀ b ∈ (tB.stripFiredPosts dB).ownedBypasses,
      b.DoneAt m_st ∨ b ∈ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).ownedBypasses ∨
      ∀ k ∈ b.guardKeys, m_st k = none → k ∉ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).writtenKeys) :
    ∀ b ∈ ((tA.stripFiredPosts dA).partitionForChild ownsA dA).bypassReqs,
      b.DoneAt m_st ∨
      b ∈ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).ownedBypasses ∨
      b ∈ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).rawOwnedBypasses ∨
      ∀ k ∈ b.guardKeys, m_st k = none → k ∉ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).writtenKeys := by
  intro b hb
  have kB := tB.stripFiredPosts_keys dB
  have hsubW : ∀ k ∈ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).writtenKeys, k ∈ tB.writtenKeys := fun k hk =>
    kB.2.2.1 ▸ ((tB.stripFiredPosts dB).partitionForChild_keys_sub ownsB dB).2.2 k hk
  rcases (tA.stripFiredPosts dA).partitionForChild_bypassReqs_sub_or_treeBypasses ownsA hb with hreq | htb
  · rw [(tA.stripFiredPosts_keys dA).2.2.2.2.2.2.2.2.1] at hreq
    rcases hbAB b hreq with hdone | hown | hdisj
    · exact Or.inl (BypassSig.DoneAt.of_extends hext hdone)
    · rw [← kB.2.2.2.2.2.2.1] at hown
      rcases hownB b hown with hdone | hownp | hdisj
      · exact Or.inl hdone
      · exact Or.inr (Or.inl hownp)
      · exact Or.inr (Or.inr (Or.inr hdisj))
    · exact Or.inr (Or.inr (Or.inr fun k hk hm_st hw =>
        hdisj k hk (hext.none_of_extends hm_st) (hsubW k hw)))
  · rw [tA.stripFiredPosts_treeBypasses dA] at htb
    refine Or.inr (Or.inr (Or.inr fun k hk hm_st hw => ?_))
    have hm : m k = none := hext.none_of_extends hm_st
    simp only [BypassSig.guardKeys, List.mem_append] at hk
    rcases hk with (hf | hov) | hi
    · exact hwBA k (hsubW k hw) hm
        (tA.treeBypasses_doneKeys_sub_writtenKeys htb k (List.mem_append_left _ hf))
    · exact hwBA k (hsubW k hw) hm
        (tA.treeBypasses_doneKeys_sub_writtenKeys htb k (List.mem_append_right _ hov))
    · exact htbAB b htb k hi hm (hsubW k hw)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem comb_extra_ownedBypass {ctx : PolyTyCtx Eff krate fd}
    {m_st : SlotValMap ctx} {tA' tB' : BackTree ctx GF} {dA dB : BackDoneMask}
    {ownsA ownsB : BackLeaf ctx GF → Bool} {b : BypassSig}
    (hnoW : b.guardKeys.all (!tB'.writtenKeys.contains ·) = true)
    (hownA : b.DoneAt m_st ∨ b ∈ (tA'.partitionForChild ownsA dA).ownedBypasses ∨
      ∀ k ∈ b.guardKeys, m_st k = none → k ∉ (tA'.partitionForChild ownsA dA).writtenKeys) :
    b.DoneAt m_st ∨
    (b ∈ (tA'.partitionForChild ownsA dA).ownedBypasses ∧
     b.guardKeys.all (!(tB'.partitionForChild ownsB dB).writtenKeys.contains ·) = true) ∨
    ∀ k ∈ b.guardKeys, m_st k = none →
      k ∉ (tA'.partitionForChild ownsA dA).writtenKeys ∧
      k ∉ (tB'.partitionForChild ownsB dB).writtenKeys := by
  have hdisjB : ∀ k ∈ b.guardKeys, k ∉ (tB'.partitionForChild ownsB dB).writtenKeys := fun k hk hw => by
    have hall := List.all_eq_true.mp hnoW k hk
    have hm : tB'.writtenKeys.contains k = true :=
      List.contains_iff_mem.mpr ((tB'.partitionForChild_keys_sub ownsB dB).2.2 k hw)
    rw [hm, Bool.not_true] at hall; cases hall
  rcases hownA with hdone | hownp | hdisj
  · exact Or.inl hdone
  · exact Or.inr (Or.inl ⟨hownp, List.all_eq_true.mpr fun k hk => by simp [hdisjB k hk]⟩)
  · exact Or.inr (Or.inr fun k hk hm => ⟨hdisj k hk hm, hdisjB k hk⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.CleanWF.leaves_fired_or_in {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF → ∀ u ∈ t.leaves, u.firedSet = [] → u.inKeys ≠ [] := by
  intro t hc u hu hfs
  induction t with
  | leaf v => simp only [BackTree.leaves, List.mem_singleton] at hu; subst hu; exact hc.2.2 hfs
  | bypass _ _ _ => cases hu
  | compose _ _ ih1 ih2 =>
    rcases List.mem_append.mp hu with h1 | h2
    · exact ih1 hc.1 h1
    · exact ih2 hc.2 h2
  | seq _ _ ih1 ih2 =>
    rcases List.mem_append.mp hu with h1 | h2
    · exact ih1 hc.2.1 h1
    · exact ih2 hc.2.2 h2
  | preWrap _ _ _ _ _ _ ih => exact ih hc.2.2 hu
  | postWrap _ _ _ _ _ _ ih => exact ih hc.2.2.2.2 hu
  | scopedPreWrap _ _ _ ih => exact ih hc hu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.Partitionable.to_spec_aux {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)}
      {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups →
      BackTreePartitionSpecAux m t extScope wireGroups
  | _, _, _, _, .of_cleanSingle m t extScope wireGroups hclean hsingle => by
    intro m_st need_st unem_st done_st dm cancel_st childWireIns _hext hcw_ne hzero hne_pre hm hcons hwf
      hplan _hcanc_disj _hunf_idle _hunem_nd hext_cov hcov hgrp
    have hex_i0 : ∃ i₀ : Fin childWireIns.length,
        ∀ q ∈ need_st.flatten, m_st q.1 = none → q ∉ cancel_st → q ∈ childWireIns[i₀] := by
      rcases hsingle with hlen | ⟨g, hg, hgg⟩
      · by_cases hex_q : ∃ q₀ ∈ need_st.flatten, m_st q₀.1 = none ∧ q₀ ∉ cancel_st
        · rcases hex_q with ⟨q₀, hqn, hm0, hqc⟩
          have hq0_ext : q₀ ∈ extScope := by
            rcases hext_cov q₀ hqn with hs | hc | he
            · simp [hm0] at hs
            · exact absurd hc hqc
            · exact he
          rcases hcov q₀ hqn with hs | hc | ⟨wi, hwi, hqw⟩
          · simp [hm0] at hs
          · exact absurd hc hqc
          · obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hwi
            refine ⟨⟨idx, hlt⟩, fun q hqn' hm0' hqc' => ?_⟩
            have hq_ext : q ∈ extScope := by
              rcases hext_cov q hqn' with hs' | hc' | he'
              · simp [hm0'] at hs'
              · exact absurd hc' hqc'
              · exact he'
            cases hext_l : extScope with
            | nil => rw [hext_l] at hq0_ext; cases hq0_ext
            | cons a tl => cases tl with
              | nil => rw [hext_l, List.mem_singleton] at hq0_ext hq_ext; rw [hq_ext, ← hq0_ext]; exact hqw
              | cons _ _ => simp [hext_l] at hlen
        · have hpos : 0 < childWireIns.length :=
            Nat.pos_of_ne_zero (fun h => hcw_ne (List.eq_nil_of_length_eq_zero h))
          exact ⟨⟨0, hpos⟩, fun q hqn hm0 hqc => absurd ⟨q, hqn, hm0, hqc⟩ hex_q⟩
      · obtain ⟨wi, hwi, hmem⟩ := hgrp g hg
        obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hwi
        refine ⟨⟨idx, hlt⟩, fun q hqn hm0 hqc => ?_⟩
        have hq_ext : q ∈ extScope := by
          rcases hext_cov q hqn with hs | hc | he
          · simp [hm0] at hs
          · exact absurd hc hqc
          · exact he
        exact hmem q (hgg q hq_ext) hqn hm0 hqc
    rcases hex_i0 with ⟨i₀, hi₀_cov⟩
    let owners : List (BackLeaf ctx GF → Bool) :=
      (List.finRange childWireIns.length).map fun idx _ => decide (idx = i₀)
    let remSelfs : List (List (BackSlotKey × SymTy)) :=
      (List.finRange childWireIns.length).map fun idx => if idx = i₀ then cancel_st else []
    have hlen_o : owners.length = childWireIns.length := by simp [owners]
    have hlen_r : remSelfs.length = childWireIns.length := by simp [remSelfs]
    have hm_st : dm.Matches (t.stripFiredPosts dm) done_st := BackDoneMask.Matches.stripFiredPosts hm
    have hcons_st : dm.ConsistentWith m_st (t.stripFiredPosts dm) need_st unem_st :=
      (BackDoneMask.ConsistentWith.stripFiredPosts m_st dm t need_st unem_st).mpr hcons
    have hwf_st : dm.WellFormedRun m_st (t.stripFiredPosts dm) need_st unem_st :=
      (BackDoneMask.WellFormedRun.stripFiredPosts m_st dm t need_st unem_st).mpr hwf
    have hclean_st : (t.stripFiredPosts dm).CleanWF := hclean.stripFiredPosts dm
    have hne_st : (t.stripFiredPosts dm).NoEmptyUnconvPre need_st := hne_pre.stripFiredPosts dm
    have hsafe := MultiPartitionSafe_of_singleOwner_comb i₀ hclean_st hne_st hm_st hcons_st hwf_st
    refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe,
      BackTree.stripFiredPosts_unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm hcons, ?_, ?_, ?_⟩
    · intro owns how b hb
      rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
      by_cases heq : idx = i₀
      · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
        rw [hot, (t.stripFiredPosts dm).partitionForChild_all_true hm_st]; exact Or.inr (Or.inl hb)
      · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
        rw [hof]
        have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hclean_st hne_st hcons_st hwf_st
        exact Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs)
    · intro i hi1 hi2 hi3
      have ho_eq : owners[i] = fun _ => decide ((⟨i, hi3⟩ : Fin childWireIns.length) = i₀) := by dsimp only [owners]; simp
      have hr_eq : remSelfs[i] = if (⟨i, hi3⟩ : Fin childWireIns.length) = i₀ then cancel_st else [] := by dsimp only [remSelfs]; simp
      by_cases heq : (⟨i, hi3⟩ : Fin childWireIns.length) = i₀
      · have hot : owners[i] = fun _ => true := by rw [ho_eq]; funext _; simp [heq]
        have hrt : remSelfs[i] = cancel_st := by rw [hr_eq]; simp [heq]
        have hival : i = i₀.val := congrArg Fin.val heq
        have ht_i : (t.stripFiredPosts dm).partitionForChild owners[i] dm = t.stripFiredPosts dm := by
          rw [hot]; exact (t.stripFiredPosts dm).partitionForChild_all_true hm_st
        have hn_i : need_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm) = need_st := by
          rw [hot]; exact BackKeyTree.partitionNeedForChild_of_all_owned _ hm_st hcons_st (.inl rfl) (List.all_eq_true.mpr fun _ _ => rfl)
        have ho_i : unem_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm) = unem_st := by
          rw [hot]; exact BackKeyTree.partitionNeedForChild_of_all_owned _ hm_st hcons_st (.inr rfl) (List.all_eq_true.mpr fun _ _ => rfl)
        dsimp only; rw [ht_i, hn_i, ho_i, hrt]
        have hp_st := hplan.stripFiredPosts dm
        refine ⟨hp_st, hp_st.count_le_out, hp_st.count_le_need_comb, fun q hq hqm => ?_⟩
        by_cases hqc : q ∈ cancel_st
        · exact Or.inl hqc
        · exact Or.inr (hival ▸ hi₀_cov q hq hqm hqc)
      · have hof : owners[i] = fun _ => false := by rw [ho_eq]; funext _; simp [heq]
        have hrf : remSelfs[i] = [] := by rw [hr_eq]; simp [heq]
        have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
          (fun _ => false) hm_st hcons_st ((t.stripFiredPosts dm).hasOwnedUnfired_false_const_comb dm)
        dsimp only; rw [hof, hrf]
        refine ⟨BackTreePlan.partitionForChild_false_comb hm_st hne_st hcons_st (hplan.stripFiredPosts dm),
          (fun q => by simp), (fun q => by simp), fun q hq _ => by rw [hnil.1] at hq; cases hq⟩
    · intro q
      let i₀' : Fin remSelfs.length := ⟨i₀.val, by rw [hlen_r]; exact i₀.isLt⟩
      refine foldr_add_eq_of_filter_one_comb (fun idx => decide (idx = i₀'))
        (fun idx => remSelfs[idx.val].count q) (cancel_st.count q) (List.finRange remSelfs.length)
        (finRange_filter_eq_length_comb remSelfs.length i₀') ?_ ?_
      · intro idx _ hpf
        have hne : idx.val ≠ i₀.val := fun h => by have : idx = i₀' := Fin.ext h; simp [this] at hpf
        have hr : remSelfs[idx.val] = [] := by dsimp only [remSelfs]; simp [Fin.ext_iff, hne]
        simp [hr]
      · intro idx _ hpt
        have heqv : idx.val = i₀.val := congrArg Fin.val (decide_eq_true_iff.mp hpt)
        have hr : remSelfs[idx.val] = cancel_st := by dsimp only [remSelfs]; simp [Fin.ext_iff, heqv]
        rw [hr]
  | _, _, _, _, .extends h12 hp => by
    have ih := hp.to_spec_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns h2m
    exact ih m_st need_st unem_st done_st dm cancel_st childWireIns (h12.trans h2m)
  | _, _, _, _, .mono_ext hsub hp => by
    have ih := hp.to_spec_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    exact ih m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd (fun q hq => (hext_cov q hq).imp id (fun h => h.imp id (hsub q))) hcov hgrp
  | _, _, _, _, .mono_wireGroups hsub hp => by
    have ih := hp.to_spec_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    apply ih m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov
    intro g hg
    rcases hsub g hg with hlen | ⟨g', hg', hgg'⟩
    · cases g with
      | nil => obtain ⟨wi, hwi⟩ := List.exists_mem_of_ne_nil childWireIns hcw_ne; exact ⟨wi, hwi, fun _ h => by cases h⟩
      | cons q₀ tl => cases tl with
        | nil =>
          by_cases hq : q₀ ∈ need_st.flatten ∧ m_st q₀.1 = none ∧ q₀ ∉ cancel_st
          · rcases hcov q₀ hq.1 with hsome | hc | ⟨wi, hwi, hqw⟩
            · simp [hq.2.1] at hsome
            · exact absurd hc hq.2.2
            · refine ⟨wi, hwi, fun q hq_mem _ _ _ => ?_⟩
              simp only [List.mem_singleton] at hq_mem; subst hq_mem; exact hqw
          · obtain ⟨wi, hwi⟩ := List.exists_mem_of_ne_nil childWireIns hcw_ne
            refine ⟨wi, hwi, fun q hq_mem hn hm0 hc => ?_⟩
            simp only [List.mem_singleton] at hq_mem; subst hq_mem; exact absurd ⟨hn, hm0, hc⟩ hq
        | cons _ _ => simp at hlen
    · obtain ⟨wi, hwi, hmem⟩ := hgrp g' hg'
      exact ⟨wi, hwi, fun q hq hn hm0 hc => hmem q (hgg' q hq) hn hm0 hc⟩
  | m, _, _, _, .compose_disjoint (t₁ := t₁) (t₂ := t₂) (ext₁ := ext₁) (ext₂ := ext₂) (ext := ext)
      (wg₁ := wg₁) (wg₂ := wg₂) hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    have ih1 := hp1.to_spec_aux
    have ih2 := hp2.to_spec_aux
    have hc1 := hp1.cleanWF
    have hc2 := hp2.cleanWF
    have hw21 : ∀ k ∈ t₂.writtenKeys, m k = none → k ∉ t₁.writtenKeys := fun k hk2 hm hk1 => hw12 k hk1 hm hk2
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, ↓reduceIte] at hcons
      have hcnil : cancel_st = [] := hplan.remSelf_nil_of_out_nil hcons.2.2.1
      subst hcnil
      refine ⟨List.replicate childWireIns.length (fun _ => false), List.replicate childWireIns.length [],
        by simp, by simp, (by unfold MultiPartitionSafe; simp [hd]),
        (by unfold BackTree.unfiredLeaves; simp [hd]), ?_, ?_,
        (fun q => by simpa using foldr_finRange_replicate_nil_comb childWireIns.length q)⟩
      · intro owns _ b hb
        have hp : ((t₁.compose t₂).stripFiredPosts dm).partitionForChild owns dm = (t₁.compose t₂).stripFiredPosts dm := by
          unfold BackTree.partitionForChild; simp [hd]
        rw [hp]; exact Or.inr (Or.inl hb)
      · intro i _ _ _
        have htp : ((t₁.compose t₂).stripFiredPosts dm).partitionForChild (fun _ => false) dm =
            (t₁.compose t₂).stripFiredPosts dm := by unfold BackTree.partitionForChild; simp [hd]
        have hnp : need_st.partitionNeedForChild (fun _ => false) dm ((t₁.compose t₂).stripFiredPosts dm) = need_st := by
          unfold BackKeyTree.partitionNeedForChild; simp [hd]
        have hop : unem_st.partitionNeedForChild (fun _ => false) dm ((t₁.compose t₂).stripFiredPosts dm) = unem_st := by
          unfold BackKeyTree.partitionNeedForChild; simp [hd]
        simp only [List.getElem_replicate, htp, hnp, hop]
        refine ⟨(hplan.stripFiredPosts dm), (fun q => by simp), (fun q => by simp),
          fun q hq _ => by rw [hcons.2.1] at hq; cases hq⟩
    · have hd_f : dm.isDone = false := Bool.eq_false_iff.mpr hd
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackDoneMask.WellFormedRun at hwf; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hwf
      unfold BackDoneMask.UnfiredIdleAt at hunf_idle; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hunf_idle
      cases dm with
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases need_st with
        | compose n₁ n₂ =>
          cases unem_st with
          | compose o₁ o₂ =>
            cases hplan with
            | @compose_rlr _ _ _ s₁ edge₁ s₂ edge₂ _ _ _ _
                hp1_p hp2_p hrem_cnt hs1 hs2 hn1_cnt hn2_cnt hni2 hni1 ho12 _ =>
              have hwf1 := hwf.2.2.2.2.1
              have hwf2 := hwf.2.2.2.2.2
              have hedge2 : ∀ p ∈ edge₂, False := fun p hp => by
                have hp_o1 : p ∈ o₁.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hs1 p; omega))
                have hp_n2 : p ∈ n₂.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hn2_cnt p; omega))
                have hm_none : m p.1 = none := hext.none_of_extends (unemOut_flatten_none hc1 hm.2.1 hcons.1 hwf1 p hp_o1)
                have hw_1 : p.1 ∈ t₁.writtenKeys := BackTree.allOutKeys_sub_writtenKeys
                  (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp_o1)
                    (BackTree.unemOut_count_le_allOutKeys hm.2.1 hcons.1 hwf1 p)))
                obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.2 hcons.2 hwf2 hp2_p p hp_n2
                exact htb21 b hb p.1 hkb hm_none hw_1
              have hedge1 : ∀ p ∈ edge₁, False := fun p hp => by
                have hp_o2 : p ∈ o₂.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hs2 p; omega))
                have hp_n1 : p ∈ n₁.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hn1_cnt p; omega))
                have hm_none : m p.1 = none := hext.none_of_extends (unemOut_flatten_none hc2 hm.2.2 hcons.2 hwf2 p hp_o2)
                have hw_2 : p.1 ∈ t₂.writtenKeys := BackTree.allOutKeys_sub_writtenKeys
                  (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp_o2)
                    (BackTree.unemOut_count_le_allOutKeys hm.2.2 hcons.2 hwf2 p)))
                obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.1 hcons.1 hwf1 hp1_p p hp_n1
                exact htb12 b hb p.1 hkb hm_none hw_2
              have he1_nil : edge₁ = [] := List.eq_nil_iff_forall_not_mem.mpr hedge1
              have he2_nil : edge₂ = [] := List.eq_nil_iff_forall_not_mem.mpr hedge2
              have hrem_cnt' : ∀ q, cancel_st.count q = s₁.count q + s₂.count q := fun q => by
                have := hrem_cnt q; rw [he1_nil, he2_nil, List.count_nil] at this; omega
              have hcanc1 : SlotMapDisjoint m_st (s₁.map Prod.fst) := fun k hk => by
                rw [List.mem_map] at hk; rcases hk with ⟨q, hq, rfl⟩
                have hq_c : q ∈ cancel_st := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hq; omega)
                exact hcanc_disj q.1 (List.mem_map.mpr ⟨q, hq_c, rfl⟩)
              have hcanc2 : SlotMapDisjoint m_st (s₂.map Prod.fst) := fun k hk => by
                rw [List.mem_map] at hk; rcases hk with ⟨q, hq, rfl⟩
                have hq_c : q ∈ cancel_st := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hq; omega)
                exact hcanc_disj q.1 (List.mem_map.mpr ⟨q, hq_c, rfl⟩)
              have hund : (o₁.flatten.map Prod.fst).Nodup ∧ (o₂.flatten.map Prod.fst).Nodup := by
                simp only [BackKeyTree.flatten, List.map_append, List.nodup_append] at hunem_nd
                exact ⟨hunem_nd.1, hunem_nd.2.1⟩
              have hz := SlotMapAllFired.append_iff.mp hzero
              obtain ⟨owners₁, rem₁s, hlen_o1, hlen_r1, hsafe₁, hunf₁, hown₁, hper₁, hsum₁⟩ :=
                ih1 m_st n₁ o₁ dl.isDone dl s₁ childWireIns hext hcw_ne hz.1 hne_pre.1
                  hm.2.1 hcons.1 hwf1 hp1_p hcanc1 hunf_idle.1 hund.1
                  (fun q hq => by
                    rcases hext_cov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqe
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₁
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni1 q (List.mem_append_left _ hq2))
                    · by_cases hms : (m_st q.1).isSome = true
                      · exact Or.inl hms
                      · have hm_none : m q.1 = none := hext.none_of_extends (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
                        obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.1 hcons.1 hwf1 hp1_p q hq
                        exact Or.inr (Or.inr (hext1 q hqe hm_none ⟨b, hb, hkb⟩)))
                  (fun q hq => by
                    rcases hcov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqw
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₁
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni1 q (List.mem_append_left _ hq2))
                    · exact Or.inr (Or.inr hqw))
                  (fun g hg => by
                    obtain ⟨wi, hwi, hmem⟩ := hgrp g (List.mem_append_left _ hg)
                    refine ⟨wi, hwi, fun q hqg hqn hm_q hqr => hmem q hqg (by simp [BackKeyTree.flatten, hqn]) hm_q fun hqc => ?_⟩
                    have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                    have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                    exact absurd hqn (hni1 q (List.mem_append_left _ hq2)))
              obtain ⟨owners₂, rem₂s, hlen_o2, hlen_r2, hsafe₂, hunf₂, hown₂, hper₂, hsum₂⟩ :=
                ih2 m_st n₂ o₂ dr.isDone dr s₂ childWireIns hext hcw_ne hz.2 hne_pre.2
                  hm.2.2 hcons.2 hwf2 hp2_p hcanc2 hunf_idle.2 hund.2
                  (fun q hq => by
                    rcases hext_cov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqe
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₂
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni2 q (List.mem_append_left _ hq1))
                    · by_cases hms : (m_st q.1).isSome = true
                      · exact Or.inl hms
                      · have hm_none : m q.1 = none := hext.none_of_extends (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
                        obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.2 hcons.2 hwf2 hp2_p q hq
                        exact Or.inr (Or.inr (hext2 q hqe hm_none ⟨b, hb, hkb⟩)))
                  (fun q hq => by
                    rcases hcov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqw
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₂
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni2 q (List.mem_append_left _ hq1))
                    · exact Or.inr (Or.inr hqw))
                  (fun g hg => by
                    obtain ⟨wi, hwi, hmem⟩ := hgrp g (List.mem_append_right _ hg)
                    refine ⟨wi, hwi, fun q hqg hqn hm_q hqr => hmem q hqg (by simp [BackKeyTree.flatten, hqn]) hm_q fun hqc => ?_⟩
                    have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                    have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                    exact absurd hqn (hni2 q (List.mem_append_left _ hq1)))
              let t₁' := t₁.stripFiredPosts dl
              let t₂' := t₂.stripFiredPosts dr
              have hdisj_leaf : ∀ u, u ∈ t₁'.unfiredLeaves dl → u ∈ t₂'.unfiredLeaves dr → False := fun u hu1 hu2 => by
                cases hfs : u.firedSet with
                | nil =>
                  have hin : u.inKeys ≠ [] := hc1.leaves_fired_or_in u (BackTree.unfiredLeaves_mem_leaves hu1) hfs
                  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil u.inKeys hin
                  exact hzf12 p.1 (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu1 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu2 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                | cons k _ =>
                  have hk : k ∈ u.firedSet := hfs ▸ .head _
                  have hm_none : m k = none := hext.none_of_extends
                    (BackTree.unfiredLeaves_firedSet_none hm.2.1 hcons.1 u
                      (by rwa [← t₁.unfiredLeaves_stripFiredPosts dl]) k hk)
                  exact hw12 k (BackTree.leaves_firedSet_sub_writtenKeys (BackTree.unfiredLeaves_mem_leaves hu1) k hk)
                    hm_none (BackTree.leaves_firedSet_sub_writtenKeys (BackTree.unfiredLeaves_mem_leaves hu2) k hk)
              let owners : List (BackLeaf ctx GF → Bool) :=
                List.zipWith (fun o₁ o₂ u => (open Classical in if u ∈ t₁'.unfiredLeaves dl then o₁ u else o₂ u))
                  owners₁ owners₂
              let remSelfs : List (List (BackSlotKey × SymTy)) := List.zipWith (· ++ ·) rem₁s rem₂s
              have hlen_o : owners.length = childWireIns.length := by simp [owners, hlen_o1, hlen_o2]
              have hlen_r : remSelfs.length = childWireIns.length := by simp [remSelfs, hlen_r1, hlen_r2]
              have heq_o1 : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners.length), ∀ u ∈ t₁'.unfiredLeaves dl,
                  owners₁[i] u = owners[i] u := fun i hi1 hi2 u hu => by
                dsimp only [owners]; rw [List.getElem_zipWith]; simp only [hu, ↓reduceIte]
              have heq_o2 : ∀ i (hi1 : i < owners₂.length) (hi2 : i < owners.length), ∀ u ∈ t₂'.unfiredLeaves dr,
                  owners₂[i] u = owners[i] u := fun i hi1 hi2 u hu => by
                dsimp only [owners]; rw [List.getElem_zipWith]
                simp only [show ¬(u ∈ t₁'.unfiredLeaves dl) from fun h1 => hdisj_leaf u h1 hu, ↓reduceIte]
              have hm_st1 : dl.Matches t₁' dl.isDone := BackDoneMask.Matches.stripFiredPosts hm.2.1
              have hm_st2 : dr.Matches t₂' dr.isDone := BackDoneMask.Matches.stripFiredPosts hm.2.2
              have hcons_st1 : dl.ConsistentWith m_st t₁' n₁ o₁ :=
                (BackDoneMask.ConsistentWith.stripFiredPosts m_st dl t₁ n₁ o₁).mpr hcons.1
              have hcons_st2 : dr.ConsistentWith m_st t₂' n₂ o₂ :=
                (BackDoneMask.ConsistentWith.stripFiredPosts m_st dr t₂ n₂ o₂).mpr hcons.2
              have hwf_st1 : dl.WellFormedRun m_st t₁' n₁ o₁ :=
                (BackDoneMask.WellFormedRun.stripFiredPosts m_st dl t₁ n₁ o₁).mpr hwf1
              have hwf_st2 : dr.WellFormedRun m_st t₂' n₂ o₂ :=
                (BackDoneMask.WellFormedRun.stripFiredPosts m_st dr t₂ n₂ o₂).mpr hwf2
              have hsafe1' := MultiPartitionSafe.congr_owners_comb (hlen_o1.trans hlen_o.symm) heq_o1 hsafe₁
              have hsafe2' := MultiPartitionSafe.congr_owners_comb (hlen_o2.trans hlen_o.symm) heq_o2 hsafe₂
              have hsafe : MultiPartitionSafe m_st owners (.compose false dl dr)
                  ((t₁.compose t₂).stripFiredPosts (.compose false dl dr)) (.compose n₁ n₂) (.compose o₁ o₂) := by
                unfold BackTree.stripFiredPosts MultiPartitionSafe
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hsafe1', hsafe2', ?_, ?_⟩
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi2 : i < owners₂.length := by omega
                  have hi1 : i < owners₁.length := by omega
                  have hp1 := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  rcases comb_cross_bypass hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi1)) b hb
                    with hd_b | ho_b | hr_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp1]; exact Or.inr (Or.inl ho_b)
                  · rw [hp1]; exact Or.inr (Or.inr (Or.inl hr_b))
                  · rw [hp1]; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hi2 : i < owners₂.length := by omega
                  have hp2 := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                  rcases comb_cross_bypass hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi2)) b hb
                    with hd_b | ho_b | hr_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp2]; exact Or.inr (Or.inl ho_b)
                  · rw [hp2]; exact Or.inr (Or.inr (Or.inl hr_b))
                  · rw [hp2]; exact Or.inr (Or.inr (Or.inr hw_b))
              refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, ?_, ?_, ?_, ?_⟩
              · intro u hu
                unfold BackTree.stripFiredPosts BackTree.unfiredLeaves at hu
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
                exact hu.elim (hunf₁ u) (hunf₂ u)
              · intro owns ho b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := by omega
                have hi2 : i < owners₂.length := by omega
                have hp1 := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                have hp2 := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                unfold BackTree.stripFiredPosts at hb ⊢
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                unfold BackTree.partitionForChild; simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
                rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
                · rcases comb_extra_ownedBypass (tB' := t₂') (dB := dr) (ownsB := owners[i]) hall (hown₁ _ (List.getElem_mem hi1) b h1) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inl ⟨hp1 ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp1]; exact hdisj k hk hm_k)
                · rcases comb_extra_ownedBypass (tB' := t₁') (dB := dl) (ownsB := owners[i]) hall (hown₂ _ (List.getElem_mem hi2) b h2) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inr ⟨hp2 ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp2]; exact (hdisj k hk hm_k).symm)
              · intro i hi1 hi2 hi3
                have hi_1 : i < owners₁.length := by omega
                have hi_r1 : i < rem₁s.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hi_r2 : i < rem₂s.length := by omega
                obtain ⟨hp1_i, hco1, hcn1, hcov1⟩ := hper₁ i hi_1 hi_r1 hi3
                obtain ⟨hp2_i, hco2, hcn2, hcov2⟩ := hper₂ i hi_2 hi_r2 hi3
                have ht1_eq := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ht2_eq := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have hn1_eq := BackKeyTree.partitionNeedForChild_congr_comb n₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have hn2_eq := BackKeyTree.partitionNeedForChild_congr_comb n₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have ho1_eq := BackKeyTree.partitionNeedForChild_congr_comb o₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ho2_eq := BackKeyTree.partitionNeedForChild_congr_comb o₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                dsimp only; unfold BackTree.stripFiredPosts BackTree.partitionForChild BackKeyTree.partitionNeedForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                have hri : remSelfs[i] = rem₁s[i] ++ rem₂s[i] := by dsimp only [remSelfs]; simp
                rw [hri, ht1_eq, ht2_eq, hn1_eq, hn2_eq, ho1_eq, ho2_eq]
                refine ⟨?_, ?_, ?_, ?_⟩
                · refine .compose_rlr (edge₁ := []) (edge₂ := []) hp1_i hp2_i
                    (fun q => by simp [List.count_append]) (fun q => by simpa using hco1 q)
                    (fun q => by simpa using hco2 q) (fun q => by simpa using hcn1 q)
                    (fun q => by simpa using hcn2 q) (fun p hp hp2n => ?_) (fun p hp hp1n => ?_)
                    (fun p hp1o hp2o => ?_) .nil
                  · simp only [List.append_nil] at hp
                    exact hni2 p (List.mem_append_left _ (mem_of_foldr_finRange_count_eq hi_r1 hp (hsum₁ p)))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inl rfl) hp2n)
                  · simp only [List.append_nil] at hp
                    exact hni1 p (List.mem_append_left _ (mem_of_foldr_finRange_count_eq hi_r2 hp (hsum₂ p)))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_1) hm_st1 hcons_st1 hsafe₁ (.inl rfl) hp1n)
                  · exact ho12 p
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_1) hm_st1 hcons_st1 hsafe₁ (.inr rfl) hp1o)
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inr rfl) hp2o)
                · intro q; simp only [BackKeyTree.flatten, List.count_append]
                  exact Nat.add_le_add (by simpa [t₁'] using hco1 q) (by simpa [t₂'] using hco2 q)
                · intro q; simp only [BackKeyTree.flatten, List.count_append]
                  exact Nat.add_le_add (by simpa [t₁'] using hcn1 q) (by simpa [t₂'] using hcn2 q)
                · intro q hq hm_q
                  simp only [BackKeyTree.flatten, List.mem_append] at hq ⊢
                  rcases hq with h1 | h2
                  · exact (hcov1 q h1 hm_q).imp Or.inl id
                  · exact (hcov2 q h2 hm_q).imp Or.inr id
              · intro q
                dsimp only [remSelfs]
                rw [foldr_finRange_zipWith_append q rem₁s rem₂s (hlen_r1.trans hlen_r2.symm),
                  hsum₁ q, hsum₂ q, hrem_cnt' q]
          | _ => exact False.elim hcons
        | _ => exact False.elim hcons
      | _ => exact False.elim hm.2
  | m, _, _, _, .seq_disjoint (t₁ := t₁) (t₂ := t₂) (ext₁ := ext₁) (ext₂ := ext₂) (ext := ext)
      (wg₁ := wg₁) (wg₂ := wg₂) hi12 hno_out12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    have ih1 := hp1.to_spec_aux
    have ih2 := hp2.to_spec_aux
    have hc1 := hp1.cleanWF
    have hc2 := hp2.cleanWF
    have hw21 : ∀ k ∈ t₂.writtenKeys, m k = none → k ∉ t₁.writtenKeys := fun k hk2 hm hk1 => hw12 k hk1 hm hk2
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, ↓reduceIte] at hcons
      have hcnil : cancel_st = [] := hplan.remSelf_nil_of_out_nil hcons.2.2.1
      subst hcnil
      refine ⟨List.replicate childWireIns.length (fun _ => false), List.replicate childWireIns.length [],
        by simp, by simp, (by unfold MultiPartitionSafe; simp [hd]),
        (by unfold BackTree.unfiredLeaves; simp [hd]), ?_, ?_,
        (fun q => by simpa using foldr_finRange_replicate_nil_comb childWireIns.length q)⟩
      · intro owns _ b hb
        have hp : ((t₁.seq t₂).stripFiredPosts dm).partitionForChild owns dm = (t₁.seq t₂).stripFiredPosts dm := by
          unfold BackTree.partitionForChild; simp [hd]
        rw [hp]; exact Or.inr (Or.inl hb)
      · intro i _ _ _
        have htp : ((t₁.seq t₂).stripFiredPosts dm).partitionForChild (fun _ => false) dm =
            (t₁.seq t₂).stripFiredPosts dm := by unfold BackTree.partitionForChild; simp [hd]
        have hnp : need_st.partitionNeedForChild (fun _ => false) dm ((t₁.seq t₂).stripFiredPosts dm) = need_st := by
          unfold BackKeyTree.partitionNeedForChild; simp [hd]
        have hop : unem_st.partitionNeedForChild (fun _ => false) dm ((t₁.seq t₂).stripFiredPosts dm) = unem_st := by
          unfold BackKeyTree.partitionNeedForChild; simp [hd]
        simp only [List.getElem_replicate, htp, hnp, hop]
        refine ⟨(hplan.stripFiredPosts dm), (fun q => by simp), (fun q => by simp),
          fun q hq _ => by rw [hcons.2.1] at hq; cases hq⟩
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackDoneMask.WellFormedRun at hwf; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hwf
      unfold BackDoneMask.UnfiredIdleAt at hunf_idle; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hunf_idle
      cases dm with
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases need_st with
        | seq n₁ n₂ =>
          cases unem_st with
          | seq o₁ o₂ =>
            cases hplan with
            | @seq _ _ _ s₁ edge₂ s₂ _ _ _ _
                hp1_p hp2_p hrem_cnt hs1 hs2 hn1_cnt hn2_cnt hni2 hni1 ho12 =>
              have hwf1 := hwf.2.2.2.2.2.2.1
              have hwf2 := hwf.2.2.2.2.2.2.2
              have hedge2 : ∀ p ∈ edge₂, False := fun p hp => by
                have hp_o1 : p ∈ o₁.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hs1 p; omega))
                have hp_n2 : p ∈ n₂.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hn2_cnt p; omega))
                have hm_none : m p.1 = none := hext.none_of_extends (unemOut_flatten_none hc1 hm.2.1 hcons.1 hwf1 p hp_o1)
                have hw_1 : p.1 ∈ t₁.writtenKeys := BackTree.allOutKeys_sub_writtenKeys
                  (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp_o1)
                    (BackTree.unemOut_count_le_allOutKeys hm.2.1 hcons.1 hwf1 p)))
                obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.2 hcons.2 hwf2 hp2_p p hp_n2
                exact htb21 b hb p.1 hkb hm_none hw_1
              have he2_nil : edge₂ = [] := List.eq_nil_iff_forall_not_mem.mpr hedge2
              have hrem_cnt' : ∀ q, cancel_st.count q = s₁.count q + s₂.count q := fun q => by
                have := hrem_cnt q; rw [he2_nil, List.count_nil] at this; omega
              have hcanc1 : SlotMapDisjoint m_st (s₁.map Prod.fst) := fun k hk => by
                rw [List.mem_map] at hk; rcases hk with ⟨q, hq, rfl⟩
                have hq_c : q ∈ cancel_st := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hq; omega)
                exact hcanc_disj q.1 (List.mem_map.mpr ⟨q, hq_c, rfl⟩)
              have hcanc2 : SlotMapDisjoint m_st (s₂.map Prod.fst) := fun k hk => by
                rw [List.mem_map] at hk; rcases hk with ⟨q, hq, rfl⟩
                have hq_c : q ∈ cancel_st := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hq; omega)
                exact hcanc_disj q.1 (List.mem_map.mpr ⟨q, hq_c, rfl⟩)
              have hund : (o₁.flatten.map Prod.fst).Nodup ∧ (o₂.flatten.map Prod.fst).Nodup := by
                simp only [BackKeyTree.flatten, List.map_append, List.nodup_append] at hunem_nd
                exact ⟨hunem_nd.1, hunem_nd.2.1⟩
              have hz := SlotMapAllFired.append_iff.mp hzero
              obtain ⟨owners₁, rem₁s, hlen_o1, hlen_r1, hsafe₁, hunf₁, hown₁, hper₁, hsum₁⟩ :=
                ih1 m_st n₁ o₁ dl.isDone dl s₁ childWireIns hext hcw_ne hz.1 hne_pre.1
                  hm.2.1 hcons.1 hwf1 hp1_p hcanc1 hunf_idle.1 hund.1
                  (fun q hq => by
                    rcases hext_cov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqe
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₁
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni1 q (List.mem_append_left _ hq2))
                    · by_cases hms : (m_st q.1).isSome = true
                      · exact Or.inl hms
                      · have hm_none : m q.1 = none := hext.none_of_extends (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
                        obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.1 hcons.1 hwf1 hp1_p q hq
                        exact Or.inr (Or.inr (hext1 q hqe hm_none ⟨b, hb, hkb⟩)))
                  (fun q hq => by
                    rcases hcov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqw
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₁
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni1 q (List.mem_append_left _ hq2))
                    · exact Or.inr (Or.inr hqw))
                  (fun g hg => by
                    obtain ⟨wi, hwi, hmem⟩ := hgrp g (List.mem_append_left _ hg)
                    refine ⟨wi, hwi, fun q hqg hqn hm_q hqr => hmem q hqg (by simp [BackKeyTree.flatten, hqn]) hm_q fun hqc => ?_⟩
                    have hq0 : s₁.count q = 0 := List.count_eq_zero.mpr hqr
                    have hq2 : q ∈ s₂ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                    exact absurd hqn (hni1 q (List.mem_append_left _ hq2)))
              obtain ⟨owners₂, rem₂s, hlen_o2, hlen_r2, hsafe₂, hunf₂, hown₂, hper₂, hsum₂⟩ :=
                ih2 m_st n₂ o₂ dr.isDone dr s₂ childWireIns hext hcw_ne hz.2 hne_pre.2
                  hm.2.2 hcons.2 hwf2 hp2_p hcanc2 hunf_idle.2 hund.2
                  (fun q hq => by
                    rcases hext_cov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqe
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₂
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni2 q hq1)
                    · by_cases hms : (m_st q.1).isSome = true
                      · exact Or.inl hms
                      · have hm_none : m q.1 = none := hext.none_of_extends (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
                        obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.2 hcons.2 hwf2 hp2_p q hq
                        exact Or.inr (Or.inr (hext2 q hqe hm_none ⟨b, hb, hkb⟩)))
                  (fun q hq => by
                    rcases hcov q (by simp [BackKeyTree.flatten, hq]) with hsome | hqc | hqw
                    · exact Or.inl hsome
                    · by_cases hqr : q ∈ s₂
                      · exact Or.inr (Or.inl hqr)
                      · have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                        have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                        exact absurd hq (hni2 q hq1)
                    · exact Or.inr (Or.inr hqw))
                  (fun g hg => by
                    obtain ⟨wi, hwi, hmem⟩ := hgrp g (List.mem_append_right _ hg)
                    refine ⟨wi, hwi, fun q hqg hqn hm_q hqr => hmem q hqg (by simp [BackKeyTree.flatten, hqn]) hm_q fun hqc => ?_⟩
                    have hq0 : s₂.count q = 0 := List.count_eq_zero.mpr hqr
                    have hq1 : q ∈ s₁ := List.count_pos_iff.mp (by have := hrem_cnt' q; have := List.count_pos_iff.mpr hqc; omega)
                    exact absurd hqn (hni2 q hq1))
              let t₁' := t₁.stripFiredPosts dl
              let t₂' := t₂.stripFiredPosts dr
              have hdisj_leaf : ∀ u, u ∈ t₁'.unfiredLeaves dl → u ∈ t₂'.unfiredLeaves dr → False := fun u hu1 hu2 => by
                cases hfs : u.firedSet with
                | nil =>
                  have hin : u.inKeys ≠ [] := hc1.leaves_fired_or_in u (BackTree.unfiredLeaves_mem_leaves hu1) hfs
                  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil u.inKeys hin
                  exact hzf12 p.1 (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu1 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu2 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                | cons k _ =>
                  have hk : k ∈ u.firedSet := hfs ▸ .head _
                  have hm_none : m k = none := hext.none_of_extends
                    (BackTree.unfiredLeaves_firedSet_none hm.2.1 hcons.1 u
                      (by rwa [← t₁.unfiredLeaves_stripFiredPosts dl]) k hk)
                  exact hw12 k (BackTree.leaves_firedSet_sub_writtenKeys (BackTree.unfiredLeaves_mem_leaves hu1) k hk)
                    hm_none (BackTree.leaves_firedSet_sub_writtenKeys (BackTree.unfiredLeaves_mem_leaves hu2) k hk)
              let owners : List (BackLeaf ctx GF → Bool) :=
                List.zipWith (fun o₁ o₂ u => (open Classical in if u ∈ t₁'.unfiredLeaves dl then o₁ u else o₂ u))
                  owners₁ owners₂
              let remSelfs : List (List (BackSlotKey × SymTy)) := List.zipWith (· ++ ·) rem₁s rem₂s
              have hlen_o : owners.length = childWireIns.length := by simp [owners, hlen_o1, hlen_o2]
              have hlen_r : remSelfs.length = childWireIns.length := by simp [remSelfs, hlen_r1, hlen_r2]
              have heq_o1 : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners.length), ∀ u ∈ t₁'.unfiredLeaves dl,
                  owners₁[i] u = owners[i] u := fun i hi1 hi2 u hu => by
                dsimp only [owners]; rw [List.getElem_zipWith]; simp only [hu, ↓reduceIte]
              have heq_o2 : ∀ i (hi1 : i < owners₂.length) (hi2 : i < owners.length), ∀ u ∈ t₂'.unfiredLeaves dr,
                  owners₂[i] u = owners[i] u := fun i hi1 hi2 u hu => by
                dsimp only [owners]; rw [List.getElem_zipWith]
                simp only [show ¬(u ∈ t₁'.unfiredLeaves dl) from fun h1 => hdisj_leaf u h1 hu, ↓reduceIte]
              have hm_st1 : dl.Matches t₁' dl.isDone := BackDoneMask.Matches.stripFiredPosts hm.2.1
              have hm_st2 : dr.Matches t₂' dr.isDone := BackDoneMask.Matches.stripFiredPosts hm.2.2
              have hcons_st1 : dl.ConsistentWith m_st t₁' n₁ o₁ :=
                (BackDoneMask.ConsistentWith.stripFiredPosts m_st dl t₁ n₁ o₁).mpr hcons.1
              have hcons_st2 : dr.ConsistentWith m_st t₂' n₂ o₂ :=
                (BackDoneMask.ConsistentWith.stripFiredPosts m_st dr t₂ n₂ o₂).mpr hcons.2
              have hwf_st1 : dl.WellFormedRun m_st t₁' n₁ o₁ :=
                (BackDoneMask.WellFormedRun.stripFiredPosts m_st dl t₁ n₁ o₁).mpr hwf1
              have hwf_st2 : dr.WellFormedRun m_st t₂' n₂ o₂ :=
                (BackDoneMask.WellFormedRun.stripFiredPosts m_st dr t₂ n₂ o₂).mpr hwf2
              have hsafe1' := MultiPartitionSafe.congr_owners_comb (hlen_o1.trans hlen_o.symm) heq_o1 hsafe₁
              have hsafe2' := MultiPartitionSafe.congr_owners_comb (hlen_o2.trans hlen_o.symm) heq_o2 hsafe₂
              have hsafe : MultiPartitionSafe m_st owners (.seq false dl dr)
                  ((t₁.seq t₂).stripFiredPosts (.seq false dl dr)) (.seq n₁ n₂) (.seq o₁ o₂) := by
                unfold BackTree.stripFiredPosts MultiPartitionSafe
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hsafe1', hsafe2', ?_, ?_, ?_⟩
                · intro owns ho
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi2 : i < owners₂.length := by omega
                  have hi1 : i < owners₁.length := by omega
                  have hp1 := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  intro b hb
                  rcases comb_cross_bypass hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi1)) b hb
                    with hd_b | ho_b | hr_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp1]; exact Or.inr (Or.inl ho_b)
                  · rw [hp1]; exact Or.inr (Or.inr (Or.inl hr_b))
                  · rw [hp1]; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hi2 : i < owners₂.length := by omega
                  have hp2 := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                  intro b hb
                  rcases comb_cross_bypass hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi2)) b hb
                    with hd_b | ho_b | hr_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp2]; exact Or.inr (Or.inl ho_b)
                  · rw [hp2]; exact Or.inr (Or.inr (Or.inl hr_b))
                  · rw [hp2]; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hi2 : i < owners₂.length := by omega
                  have hn1_eq := BackKeyTree.partitionNeedForChild_congr_comb n₁ dl t₁' (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  refine ⟨fun p hp q hq heq_k => ?_, fun k hk hmem => ?_⟩
                  · change p ∈ (n₁.partitionNeedForChild owners[i] dl t₁').flatten at hp
                    rw [hn1_eq] at hp
                    have hpn1 : p ∈ n₁.flatten := BackKeyTree.partitionNeedForChild_mem_of_safe
                      (List.getElem_mem hi1) hm_st1 hcons_st1 hsafe₁ (.inl rfl) hp
                    rcases t₂'.partitionForChild_allOutKeys_sub_or_removedOutPairs owners[i] hq with hq2 | hrm2
                    · rw [(t₂.stripFiredPosts_keys dr).2.2.2.1] at hq2
                      exact hwf.2.2.2.2.1 p hpn1 q hq2 heq_k
                    · rw [t₂.stripFiredPosts_removedOutPairs dr] at hrm2
                      obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.1 hcons.1 hwf1 hp1_p p hpn1
                      exact hno_out12 b hb p.1 hkb (heq_k ▸ List.mem_map.mpr ⟨q, hrm2, rfl⟩)
                  · have hk1 : k ∈ t₁.internalKeys := (t₁.stripFiredPosts_keys dl).2.1 ▸
                      (t₁'.partitionForChild_keys_sub owners[i] dl).2.1 k hk
                    rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, hqk⟩
                    rcases t₂'.partitionForChild_allOutKeys_sub_or_removedOutPairs owners[i] hq with hq2 | hrm2
                    · rw [(t₂.stripFiredPosts_keys dr).2.2.2.1] at hq2
                      exact hwf.2.2.2.2.2.1 k hk1 (List.mem_map.mpr ⟨q, hq2, hqk⟩)
                    · rw [t₂.stripFiredPosts_removedOutPairs dr] at hrm2
                      exact hi12 k hk1 (hqk ▸ BackTree.removedOutPairs_fst_sub_writtenKeys hrm2)
              refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, ?_, ?_, ?_, ?_⟩
              · intro u hu
                unfold BackTree.stripFiredPosts BackTree.unfiredLeaves at hu
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
                exact hu.elim (hunf₁ u) (hunf₂ u)
              · intro owns ho b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := by omega
                have hi2 : i < owners₂.length := by omega
                have hp1 := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                have hp2 := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                unfold BackTree.stripFiredPosts at hb ⊢
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                unfold BackTree.partitionForChild; simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
                rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
                · rcases comb_extra_ownedBypass (tB' := t₂') (dB := dr) (ownsB := owners[i]) hall (hown₁ _ (List.getElem_mem hi1) b h1) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inl ⟨hp1 ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp1]; exact hdisj k hk hm_k)
                · rcases comb_extra_ownedBypass (tB' := t₁') (dB := dl) (ownsB := owners[i]) hall (hown₂ _ (List.getElem_mem hi2) b h2) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inr ⟨hp2 ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp2]; exact (hdisj k hk hm_k).symm)
              · intro i hi1 hi2 hi3
                have hi_1 : i < owners₁.length := by omega
                have hi_r1 : i < rem₁s.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hi_r2 : i < rem₂s.length := by omega
                obtain ⟨hp1_i, hco1, hcn1, hcov1⟩ := hper₁ i hi_1 hi_r1 hi3
                obtain ⟨hp2_i, hco2, hcn2, hcov2⟩ := hper₂ i hi_2 hi_r2 hi3
                have ht1_eq := BackTree.partitionForChild_congr_comb t₁' dl (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ht2_eq := BackTree.partitionForChild_congr_comb t₂' dr (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have hn1_eq := BackKeyTree.partitionNeedForChild_congr_comb n₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have hn2_eq := BackKeyTree.partitionNeedForChild_congr_comb n₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have ho1_eq := BackKeyTree.partitionNeedForChild_congr_comb o₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ho2_eq := BackKeyTree.partitionNeedForChild_congr_comb o₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                dsimp only; unfold BackTree.stripFiredPosts BackTree.partitionForChild BackKeyTree.partitionNeedForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                have hri : remSelfs[i] = rem₁s[i] ++ rem₂s[i] := by dsimp only [remSelfs]; simp
                rw [hri, ht1_eq, ht2_eq, hn1_eq, hn2_eq, ho1_eq, ho2_eq]
                refine ⟨?_, ?_, ?_, ?_⟩
                · refine .seq (edge₂ := []) hp1_i hp2_i
                    (fun q => by simp [List.count_append]) (fun q => by simpa using hco1 q)
                    (fun q => by simpa using hco2 q) (fun q => by simpa using hcn1 q)
                    (fun q => by simpa using hcn2 q) (fun p hp hp2n => ?_) (fun p hp hp1n => ?_)
                    (fun p hp1o hp2o => ?_)
                  · exact hni2 p (mem_of_foldr_finRange_count_eq hi_r1 hp (hsum₁ p))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inl rfl) hp2n)
                  · simp only [List.append_nil] at hp
                    exact hni1 p (List.mem_append_left _ (mem_of_foldr_finRange_count_eq hi_r2 hp (hsum₂ p)))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_1) hm_st1 hcons_st1 hsafe₁ (.inl rfl) hp1n)
                  · exact ho12 p
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_1) hm_st1 hcons_st1 hsafe₁ (.inr rfl) hp1o)
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inr rfl) hp2o)
                · intro q; simp only [BackKeyTree.flatten, List.count_append]
                  exact Nat.add_le_add (by simpa [t₁'] using hco1 q) (by simpa [t₂'] using hco2 q)
                · intro q; simp only [BackKeyTree.flatten, List.count_append]
                  exact Nat.add_le_add (by simpa [t₁'] using hcn1 q) (by simpa [t₂'] using hcn2 q)
                · intro q hq hm_q
                  simp only [BackKeyTree.flatten, List.mem_append] at hq ⊢
                  rcases hq with h1 | h2
                  · exact (hcov1 q h1 hm_q).imp Or.inl id
                  · exact (hcov2 q h2 hm_q).imp Or.inr id
              · intro q
                dsimp only [remSelfs]
                rw [foldr_finRange_zipWith_append q rem₁s rem₂s (hlen_r1.trans hlen_r2.symm),
                  hsum₁ q, hsum₂ q, hrem_cnt' q]
          | _ => exact False.elim hcons
        | _ => exact False.elim hcons
      | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Compile any compositional `t.Partitionable m extScope wireGroups` derivation into
    `BackTreePartitionSpec m t extScope wireGroups`. -/
theorem BackTree.Partitionable.to_spec {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hp : t.Partitionable m extScope wireGroups) :
    BackTreePartitionSpec m t extScope wireGroups := by
  intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  obtain ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, _, hper, hsum⟩ :=
    hp.to_spec_aux m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  exact ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hper, hsum⟩

end PartitionableSection

end Aeneas.IrisWP
