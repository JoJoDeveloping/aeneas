/-
  Post-Pruning `MultiPartitionSafe`, `Partitionable`, & Top-Level Consumer
  (`Aeneas.IrisWP.OwnStateAbsPartitionTop`, Milestone `M47b`, Stage 3A).
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartitionPrune

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section TopPartitionSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-! ## Section 1: Key/Tree/Mask Pruning Helpers & `MultiPartitionSafe.pruneDoneZeroLeaves` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_allOutKeys_sub_writtenKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {q : BackSlotKey × SymTy}, q ∈ t.allOutKeys → q.1 ∈ t.writtenKeys
  | .leaf u, _, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, BackLeaf.writtenKeys, List.mem_append] at hq ⊢
    exact Or.inr (List.mem_map.mpr ⟨_, hq, rfl⟩)
  | .bypass _ _ _, _, hq => by cases hq
  | .compose t₁ t₂, _, hq | .seq t₁ t₂, _, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
    exact hq.imp top_allOutKeys_sub_writtenKeys top_allOutKeys_sub_writtenKeys
  | .preWrap _ _ _ _ _ t₀, _, hq =>
    List.mem_append_right _ (top_allOutKeys_sub_writtenKeys (t := t₀) hq)
  | .scopedPreWrap _ _ t₀, _, hq => top_allOutKeys_sub_writtenKeys (t := t₀) hq
  | .postWrap t₀ _ postOldOut _ _ _, q, hq => by
    simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
    rcases hq with hrem | hnew
    · cases hrm : removeSlotKeys? postOldOut t₀.allOutKeys with
      | none => rw [hrm] at hrem; exact Or.inl (Or.inl (Or.inl (Or.inl (top_allOutKeys_sub_writtenKeys hrem))))
      | some rem =>
        rw [hrm, Option.getD_some] at hrem
        have hpos : 0 < t₀.allOutKeys.count q := by
          have := removeSlotKeys?_count hrm q; have := List.count_pos_iff.mpr hrem; omega
        exact Or.inl (Or.inl (Or.inl (Or.inl (top_allOutKeys_sub_writtenKeys (List.count_pos_iff.mp hpos)))))
    · exact Or.inr (List.mem_map.mpr ⟨_, hnew, rfl⟩)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_removedOutPairs_sub {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {q : BackSlotKey × SymTy},
      q ∈ (t.partitionForChild owns dm).removedOutPairs → q ∈ t.removedOutPairs
  | t, dm, q, hq => by
    unfold BackTree.partitionForChild at hq
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hq; exact hq
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hq
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => by_cases ho : owns u = true <;> simp [ho, BackTree.removedOutPairs] at hq
        | _ => exact hq
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact hq
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.removedOutPairs, List.mem_append] at hq ⊢
          exact hq.imp (t₁.partitionForChild_removedOutPairs_sub owns dl)
            (t₂.partitionForChild_removedOutPairs_sub owns dr)
        | _ => exact hq
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.removedOutPairs, List.mem_append] at hq ⊢
          exact hq.imp (t₁.partitionForChild_removedOutPairs_sub owns dl)
            (t₂.partitionForChild_removedOutPairs_sub owns dr)
        | _ => exact hq
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
            simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.removedOutPairs, List.nil_append] at hq ⊢ <;>
            exact t₀.partitionForChild_removedOutPairs_sub owns di hq
        | _ => exact hq
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
            simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.removedOutPairs,
              List.mem_append, List.append_nil] at hq ⊢
          · exact hq.imp (t₀.partitionForChild_removedOutPairs_sub owns di) id
          · exact Or.inl (t₀.partitionForChild_removedOutPairs_sub owns di hq)
        | _ => exact hq
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_removedOutPairs_sub owns di hq
        | _ => exact hq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneAllZeroLeaves_treeBypasses_sub {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {b : BypassSig},
      b ∈ t.pruneAllZeroLeaves.treeBypasses → b.idleInKeys = [] ∨ b ∈ t.treeBypasses
  | .leaf u, b, hb => by
    unfold BackTree.pruneAllZeroLeaves at hb; split at hb
    · simp only [BackTree.treeBypasses] at hb; cases hb
    · exact Or.inr hb
  | .bypass _ _ _, _, hb => Or.inr hb
  | .compose t₁ t₂, b, hb | .seq t₁ t₂, b, hb => by
    simp only [BackTree.pruneAllZeroLeaves, BackTree.treeBypasses, List.mem_append] at hb ⊢
    rcases hb with h1 | h2
    · exact (t₁.pruneAllZeroLeaves_treeBypasses_sub h1).imp id Or.inl
    · exact (t₂.pruneAllZeroLeaves_treeBypasses_sub h2).imp id Or.inr
  | .preWrap _ _ _ _ _ t₀, b, hb | .postWrap t₀ _ _ _ _ _, b, hb => by
    simp only [BackTree.pruneAllZeroLeaves, BackTree.treeBypasses, List.mem_cons] at hb ⊢
    rcases hb with rfl | h0
    · exact Or.inr (Or.inl rfl)
    · exact (t₀.pruneAllZeroLeaves_treeBypasses_sub h0).imp id Or.inr
  | .scopedPreWrap _ _ t₀, b, hb => t₀.pruneAllZeroLeaves_treeBypasses_sub hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_treeBypasses_sub {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {b : BypassSig},
      b ∈ (t.pruneDoneZeroLeaves dm).treeBypasses → b.idleInKeys = [] ∨ b ∈ t.treeBypasses
  | t, dm, b, hb => by
    unfold BackTree.pruneDoneZeroLeaves at hb
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hb; exact t.pruneAllZeroLeaves_treeBypasses_sub hb
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb
      cases dm with
      | leaf _ | bypass _ => exact Or.inr hb
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.treeBypasses, List.mem_append] at hb ⊢
          rcases hb with h1 | h2
          · exact (t₁.pruneDoneZeroLeaves_treeBypasses_sub dl h1).imp id Or.inl
          · exact (t₂.pruneDoneZeroLeaves_treeBypasses_sub dr h2).imp id Or.inr
        | _ => exact Or.inr hb
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.treeBypasses, List.mem_append] at hb ⊢
          rcases hb with h1 | h2
          · exact (t₁.pruneDoneZeroLeaves_treeBypasses_sub dl h1).imp id Or.inl
          · exact (t₂.pruneDoneZeroLeaves_treeBypasses_sub dr h2).imp id Or.inr
        | _ => exact Or.inr hb
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          simp only [BackTree.treeBypasses, List.mem_cons] at hb ⊢
          rcases hb with rfl | h0
          · exact Or.inr (Or.inl rfl)
          · exact (t₀.pruneDoneZeroLeaves_treeBypasses_sub di h0).imp id Or.inr
        | _ => exact Or.inr hb
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          simp only [BackTree.treeBypasses, List.mem_cons] at hb ⊢
          rcases hb with rfl | h0
          · exact Or.inr (Or.inl rfl)
          · exact (t₀.pruneDoneZeroLeaves_treeBypasses_sub di h0).imp id Or.inr
        | _ => exact Or.inr hb
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.pruneDoneZeroLeaves_treeBypasses_sub di hb
        | _ => exact Or.inr hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {k : BackSlotKey},
      k ∈ (t.pruneDoneZeroLeaves dm).zeroFiredLeafInKeys → k ∈ t.zeroFiredLeafInKeys
  | t, dm, k, hk => by
    unfold BackTree.pruneDoneZeroLeaves at hk
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte, t.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hk; cases hk
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
      cases dm with
      | leaf _ | bypass _ => exact hk
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.zeroFiredLeafInKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dl)
            (t₂.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dr)
        | _ => exact hk
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.zeroFiredLeafInKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dl)
            (t₂.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dr)
        | _ => exact hk
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ => exact t₀.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub di hk
        | _ => exact hk
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ => exact t₀.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub di hk
        | _ => exact hk
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub di hk
        | _ => exact hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_zeroFiredLeafInKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.zeroFiredLeafInKeys = t.zeroFiredLeafInKeys
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.zeroFiredLeafInKeys,
      t₁.stripAllPosts_zeroFiredLeafInKeys, t₂.stripAllPosts_zeroFiredLeafInKeys]
  | .preWrap _ _ _ _ _ t₀ | .postWrap t₀ _ _ _ _ _ | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.stripAllPosts, BackTree.zeroFiredLeafInKeys, t₀.stripAllPosts_zeroFiredLeafInKeys]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_zeroFiredLeafInKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).zeroFiredLeafInKeys = t.zeroFiredLeafInKeys
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_zeroFiredLeafInKeys
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => rfl
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.zeroFiredLeafInKeys, t₁.stripFiredPosts_zeroFiredLeafInKeys dl,
            t₂.stripFiredPosts_zeroFiredLeafInKeys dr]
        | _ => rfl
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.zeroFiredLeafInKeys, t₁.stripFiredPosts_zeroFiredLeafInKeys dl,
            t₂.stripFiredPosts_zeroFiredLeafInKeys dr]
        | _ => rfl
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ => exact t₀.stripFiredPosts_zeroFiredLeafInKeys di
        | _ => rfl
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ => exact t₀.stripFiredPosts_zeroFiredLeafInKeys di
        | _ => rfl
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.stripFiredPosts_zeroFiredLeafInKeys di
        | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_pruneZero_cross_bypass {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {tA tA' tB tB' : BackTree ctx GF}
    (hwA : tA'.writtenKeys = tA.writtenKeys)
    (hbrB : ∀ b ∈ tB'.bypassReqs, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ tB.bypassReqs)
    (hobA : ∀ b ∈ tA.ownedBypasses, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ tA'.ownedBypasses)
    (hrbA : ∀ b ∈ tA.rawOwnedBypasses, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ tA'.rawOwnedBypasses)
    (hcross : ∀ b ∈ tB.bypassReqs,
      b.DoneAt m ∨ b ∈ tA.ownedBypasses ∨ b ∈ tA.rawOwnedBypasses ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ tA.writtenKeys) :
    ∀ b ∈ tB'.bypassReqs,
      b.DoneAt m ∨ b ∈ tA'.ownedBypasses ∨ b ∈ tA'.rawOwnedBypasses ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ tA'.writtenKeys := fun b hb => by
  rcases hbrB b hb with ⟨hf0, ho0⟩ | hbB
  · exact Or.inl (BypassSig.doneAt_of_empty hf0 ho0)
  · rcases hcross b hbB with hdone | hown | hraw | hdisj
    · exact Or.inl hdone
    · rcases hobA b hown with ⟨hf0, ho0⟩ | hown'
      · exact Or.inl (BypassSig.doneAt_of_empty hf0 ho0)
      · exact Or.inr (Or.inl hown')
    · rcases hrbA b hraw with ⟨hf0, ho0⟩ | hraw'
      · exact Or.inl (BypassSig.doneAt_of_empty hf0 ho0)
      · exact Or.inr (Or.inr (Or.inl hraw'))
    · exact Or.inr (Or.inr (Or.inr fun k hk hm hw => hdisj k hk hm (hwA ▸ hw)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem MultiPartitionSafe.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → dm.Matches t done → dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm t need unemOut →
      MultiPartitionSafe m owners (dm.pruneZero t) (t.pruneDoneZeroLeaves dm)
        (need.pruneZero dm t) (unemOut.pruneZero dm t)
  | dm, t, _, need, unemOut, hc, hm, hcons, hsafe => by
    by_cases hd : dm.isDone = true
    · unfold MultiPartitionSafe; simp [BackDoneMask.pruneZero_isDone, hd]
    · unfold MultiPartitionSafe at hsafe ⊢
      rw [BackDoneMask.pruneZero_isDone]; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsafe ⊢
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => exact hsafe
        | _ => exact False.elim hm.2
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | bypass _ _ _ => exact hsafe
        | _ => exact False.elim hm.2
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              refine ⟨hsafe.1.pruneDoneZeroLeaves hc.1 hm.2.1 hcons.1,
                hsafe.2.1.pruneDoneZeroLeaves hc.2 hm.2.2 hcons.2, ?_, ?_⟩
              · intro owns how b hb
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₁ dl]
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₂ dr] at hb
                obtain ⟨_, _, w₁, _, _, _, _, _, _, _, _, rb₁', _, ob₁', _⟩ :=
                  (t₁.partitionForChild owns dl).pruneDoneZeroLeaves_keys (t₁.partitionMask owns dl)
                    (hc.1.partitionForChild owns dl)
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, br₂⟩ :=
                  (t₂.partitionForChild owns dr).pruneDoneZeroLeaves_keys (t₂.partitionMask owns dr)
                    (hc.2.partitionForChild owns dr)
                exact top_pruneZero_cross_bypass w₁ br₂ ob₁' rb₁' (hsafe.2.2.1 owns how) b hb
              · intro owns how b hb
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₂ dr]
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₁ dl] at hb
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, br₁⟩ :=
                  (t₁.partitionForChild owns dl).pruneDoneZeroLeaves_keys (t₁.partitionMask owns dl)
                    (hc.1.partitionForChild owns dl)
                obtain ⟨_, _, w₂, _, _, _, _, _, _, _, _, rb₂', _, ob₂', _⟩ :=
                  (t₂.partitionForChild owns dr).pruneDoneZeroLeaves_keys (t₂.partitionMask owns dr)
                    (hc.2.partitionForChild owns dr)
                exact top_pruneZero_cross_bypass w₂ br₁ ob₂' rb₂' (hsafe.2.2.2 owns how) b hb
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
              refine ⟨hsafe.1.pruneDoneZeroLeaves hc.2.1 hm.2.1 hcons.1,
                hsafe.2.1.pruneDoneZeroLeaves hc.2.2 hm.2.2 hcons.2, ?_, ?_, ?_⟩
              · intro owns how b hb
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₁ dl]
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₂ dr] at hb
                obtain ⟨_, _, w₁, _, _, _, _, _, _, _, _, rb₁', _, ob₁', _⟩ :=
                  (t₁.partitionForChild owns dl).pruneDoneZeroLeaves_keys (t₁.partitionMask owns dl)
                    (hc.2.1.partitionForChild owns dl)
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, br₂⟩ :=
                  (t₂.partitionForChild owns dr).pruneDoneZeroLeaves_keys (t₂.partitionMask owns dr)
                    (hc.2.2.partitionForChild owns dr)
                exact top_pruneZero_cross_bypass w₁ br₂ ob₁' rb₁' (hsafe.2.2.1 owns how) b hb
              · intro owns how b hb
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₂ dr]
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₁ dl] at hb
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, br₁⟩ :=
                  (t₁.partitionForChild owns dl).pruneDoneZeroLeaves_keys (t₁.partitionMask owns dl)
                    (hc.2.1.partitionForChild owns dl)
                obtain ⟨_, _, w₂, _, _, _, _, _, _, _, _, rb₂', _, ob₂', _⟩ :=
                  (t₂.partitionForChild owns dr).pruneDoneZeroLeaves_keys (t₂.partitionMask owns dr)
                    (hc.2.2.partitionForChild owns dr)
                exact top_pruneZero_cross_bypass w₂ br₁ ob₂' rb₂' (hsafe.2.2.2.1 owns how) b hb
              · intro owns how
                have heqv1 := BackKeyTree.pruneZero_partitionNeedForChild_need how hc.2.1 hm.2.1 hcons.1 hsafe.1
                have hfl1_eq := BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.1 hcons.1 (.inl rfl)
                have k₁ := (t₁.partitionForChild owns dl).pruneDoneZeroLeaves_keys
                  (t₁.partitionMask owns dl) (hc.2.1.partitionForChild owns dl)
                have k₂ := (t₂.partitionForChild owns dr).pruneDoneZeroLeaves_keys
                  (t₂.partitionMask owns dr) (hc.2.2.partitionForChild owns dr)
                rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₁ dl,
                    BackTree.pruneDoneZeroLeaves_partitionForChild owns t₂ dr,
                    k₁.2.1, k₂.2.2.2.1]
                refine ⟨fun p hp q hq => ?_, (hsafe.2.2.2.2 owns how).2⟩
                rw [← heqv1.flatten_eq, hfl1_eq] at hp
                exact (hsafe.2.2.2.2 owns how).1 p hp q hq
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap pre pNew pOld pF pInt t₀ =>
          cases need with
          | preWrap preConv n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hhas_eq : ∀ owns, (t₀.pruneDoneZeroLeaves di).hasOwnedUnfired owns (di.pruneZero t₀) =
                  t₀.hasOwnedUnfired owns di := fun owns =>
                Bool.eq_iff_iff.mpr (by simp only [BackTree.hasOwnedUnfired_eq_true_iff, t₀.pruneDoneZeroLeaves_unfiredLeaves di])
              unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
              simp only [hd, Bool.false_eq_true, ↓reduceIte, hhas_eq]
              exact ⟨hsafe.1.pruneDoneZeroLeaves hc.2.2 hm.2 hci, hsafe.2⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ post pOld pNew pOver pInt =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hhas_eq : ∀ owns, (t₀.pruneDoneZeroLeaves di).hasOwnedUnfired owns (di.pruneZero t₀) =
                  t₀.hasOwnedUnfired owns di := fun owns =>
                Bool.eq_iff_iff.mpr (by simp only [BackTree.hasOwnedUnfired_eq_true_iff, t₀.pruneDoneZeroLeaves_unfiredLeaves di])
              have k₀ := t₀.pruneDoneZeroLeaves_keys di hc.2.2.2.2
              unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
              simp only [hd, Bool.false_eq_true, ↓reduceIte, hhas_eq, t₀.pruneDoneZeroLeaves_unfiredLeaves di, k₀.2.2.2.1]
              refine ⟨hsafe.1.pruneDoneZeroLeaves hc.2.2.2.2 hm.2 hci, fun hpc => ?_, hsafe.2.2⟩
              rcases hsafe.2.1 hpc with ⟨hl, heq1, heq2, hdisj⟩
              refine ⟨hl, heq1, heq2, fun owns how hall => ?_⟩
              rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₀ di,
                ((t₀.partitionForChild owns di).pruneDoneZeroLeaves_keys (t₀.partitionMask owns di)
                  (hc.2.2.2.2.partitionForChild owns di)).2.2.1]
              exact hdisj owns how hall
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap wrapFn cs t₀ =>
          cases need with
          | scopedPreWrap n_ext n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
              rcases hcons with ⟨rfl, _, _, hci⟩
              have hc0 : t₀.CleanWF := hc
              have hhas_eq : ∀ owns, (t₀.pruneDoneZeroLeaves di).hasOwnedUnfired owns (di.pruneZero t₀) =
                  t₀.hasOwnedUnfired owns di := fun owns =>
                Bool.eq_iff_iff.mpr (by simp only [BackTree.hasOwnedUnfired_eq_true_iff, t₀.pruneDoneZeroLeaves_unfiredLeaves di])
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
              simp only [hd, Bool.false_eq_true, ↓reduceIte, hf0.1, hf0.2, hhas_eq]
              refine ⟨hsafe.1.pruneDoneZeroLeaves hc0 hm.2 hci, hsafe.2.1, hsafe.2.2.1, fun owns how b hb k hk => ?_⟩
              rw [BackTree.pruneDoneZeroLeaves_partitionForChild owns t₀ di] at hb
              rcases ((t₀.partitionForChild owns di).pruneDoneZeroLeaves_keys (t₀.partitionMask owns di)
                  (hc0.partitionForChild owns di)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 b hb with ⟨hf0_b, ho0_b⟩ | hb0
              · simp only [BypassSig.doneKeys, List.mem_append, List.mem_map] at hk
                rcases hk with hfz | ⟨p, hp, _⟩
                · rw [hf0_b] at hfz; cases hfz
                · rw [ho0_b] at hp; cases hp
              · exact hsafe.2.2.2 owns how b hb0 k hk
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

/-! ## Section 2: `BackTree.Partitionable` Closure, `to_spec_children`, & `BackTree_partition_of_partitionable` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_cleanWF_stripAllPosts {ctx : PolyTyCtx Eff krate fd} {t : BackTree ctx GF}
    (hc : t.CleanWF) : t.stripAllPosts.CleanWF := by
  have h := hc.stripFiredPosts t.fullDoneMask
  unfold BackTree.stripFiredPosts at h
  rw [t.fullDoneMask_isDone] at h
  simpa only [↓reduceIte] using h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)} {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups → t.stripAllPosts.Partitionable m extScope wireGroups
  | _, _, _, _, .of_cleanSingle m t ext wg hc hsingle =>
    .of_cleanSingle m t.stripAllPosts ext wg (top_cleanWF_stripAllPosts hc) hsingle
  | _, _, _, _, .extends h12 hp => .extends h12 hp.stripAllPosts
  | _, _, _, _, .mono_ext hsub hp => .mono_ext hsub hp.stripAllPosts
  | _, _, _, _, .mono_wireGroups hsub hp => .mono_wireGroups hsub hp.stripAllPosts
  | _, _, _, _, .compose_disjoint hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp1.stripAllPosts hp2.stripAllPosts <;>
      simp only [BackTree.stripAllPosts_keys, BackTree.stripAllPosts_treeBypasses,
        BackTree.stripAllPosts_zeroFiredLeafInKeys] at *
    · exact hw12
    · exact hb21
    · exact hb12
    · exact htb21
    · exact htb12
    · exact hzf12
    · exact hext1
    · exact hext2
  | _, _, _, _, .seq_disjoint hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp1.stripAllPosts hp2.stripAllPosts <;>
      simp only [BackTree.stripAllPosts_keys, BackTree.stripAllPosts_removedOutPairs,
        BackTree.stripAllPosts_treeBypasses, BackTree.stripAllPosts_zeroFiredLeafInKeys]
    · exact hi12
    · exact hro12
    · exact hw12
    · exact hb21
    · exact hb12
    · exact htb21
    · exact htb12
    · exact hzf12
    · exact hext1
    · exact hext2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF} (dm : BackDoneMask)
      {extScope : List (BackSlotKey × SymTy)} {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups →
      (t.stripFiredPosts dm).Partitionable m extScope wireGroups
  | m, t, dm, ext, wg, hp => by
    by_cases hd : dm.isDone = true
    · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact hp.stripAllPosts
    · induction hp generalizing dm with
      | of_cleanSingle m t ext wg hc hsingle =>
        exact .of_cleanSingle m (t.stripFiredPosts dm) ext wg (hc.stripFiredPosts dm) hsingle
      | «extends» h12 _ ih => exact .extends h12 (ih dm hd)
      | mono_ext hsub _ ih => exact .mono_ext hsub (ih dm hd)
      | mono_wireGroups hsub _ ih => exact .mono_wireGroups hsub (ih dm hd)
      | @compose_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 _ _ ih1 ih2 =>
        unfold BackTree.stripFiredPosts; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases dm with
        | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          have ih1' : (t₁.stripFiredPosts dl).Partitionable m ext₁ wg₁ := by
            by_cases hdl : dl.isDone = true
            · unfold BackTree.stripFiredPosts; simp only [hdl, ↓reduceIte]; exact ‹BackTree.Partitionable m t₁ ext₁ wg₁›.stripAllPosts
            · exact ih1 dl hdl
          have ih2' : (t₂.stripFiredPosts dr).Partitionable m ext₂ wg₂ := by
            by_cases hdr : dr.isDone = true
            · unfold BackTree.stripFiredPosts; simp only [hdr, ↓reduceIte]; exact ‹BackTree.Partitionable m t₂ ext₂ wg₂›.stripAllPosts
            · exact ih2 dr hdr
          refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1' ih2' <;>
            simp only [BackTree.stripFiredPosts_keys, BackTree.stripFiredPosts_treeBypasses,
              BackTree.stripFiredPosts_zeroFiredLeafInKeys]
          · exact hw12
          · exact hb21
          · exact hb12
          · exact htb21
          · exact htb12
          · exact hzf12
          · exact hext1
          · exact hext2
        | leaf b | bypass b | seq b _ _ | preWrap b _ | postWrap b _ | scopedPreWrap b _ =>
          cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          exact .compose_disjoint hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 ‹_› ‹_›
      | @seq_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 _ _ ih1 ih2 =>
        unfold BackTree.stripFiredPosts; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases dm with
        | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          have ih1' : (t₁.stripFiredPosts dl).Partitionable m ext₁ wg₁ := by
            by_cases hdl : dl.isDone = true
            · unfold BackTree.stripFiredPosts; simp only [hdl, ↓reduceIte]; exact ‹BackTree.Partitionable m t₁ ext₁ wg₁›.stripAllPosts
            · exact ih1 dl hdl
          have ih2' : (t₂.stripFiredPosts dr).Partitionable m ext₂ wg₂ := by
            by_cases hdr : dr.isDone = true
            · unfold BackTree.stripFiredPosts; simp only [hdr, ↓reduceIte]; exact ‹BackTree.Partitionable m t₂ ext₂ wg₂›.stripAllPosts
            · exact ih2 dr hdr
          refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1' ih2' <;>
            simp only [BackTree.stripFiredPosts_keys, BackTree.stripFiredPosts_removedOutPairs,
              BackTree.stripFiredPosts_treeBypasses, BackTree.stripFiredPosts_zeroFiredLeafInKeys]
          · exact hi12
          · exact hro12
          · exact hw12
          · exact hb21
          · exact hb12
          · exact htb21
          · exact htb12
          · exact hzf12
          · exact hext1
          · exact hext2
        | leaf b | bypass b | compose b _ _ | preWrap b _ | postWrap b _ | scopedPreWrap b _ =>
          cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          exact .seq_disjoint hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 ‹_› ‹_›

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.pruneAllZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)} {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups → t.pruneAllZeroLeaves.Partitionable m extScope wireGroups
  | _, _, _, _, .of_cleanSingle m t ext wg hc hsingle =>
    .of_cleanSingle m t.pruneAllZeroLeaves ext wg hc.pruneAllZeroLeaves hsingle
  | _, _, _, _, .extends h12 hp => .extends h12 hp.pruneAllZeroLeaves
  | _, _, _, _, .mono_ext hsub hp => .mono_ext hsub hp.pruneAllZeroLeaves
  | _, _, _, _, .mono_wireGroups hsub hp => .mono_wireGroups hsub hp.pruneAllZeroLeaves
  | _, _, _, _, .compose_disjoint (t₁ := t₁) (t₂ := t₂)
      hw12 hb21 hb12 htb21 htb12 _ hext1 hext2 hp1 hp2 => by
    obtain ⟨_, _, w1, _, _, _, _, _, _, _, _, _, _, ob1', br1⟩ := t₁.pruneAllZeroLeaves_keys hp1.cleanWF
    obtain ⟨_, _, w2, _, _, _, _, _, _, _, _, _, _, ob2', br2⟩ := t₂.pruneAllZeroLeaves_keys hp2.cleanWF
    refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp1.pruneAllZeroLeaves hp2.pruneAllZeroLeaves
    · intro k hk hm hw; exact hw12 k (w1 ▸ hk) hm (w2 ▸ hw)
    · exact top_pruneZero_cross_bypass_clean w1 br2 ob1' hb21
    · exact top_pruneZero_cross_bypass_clean w2 br1 ob2' hb12
    · intro b hb k hk hm hw
      rcases t₂.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact htb21 b hb' k hk hm (w1 ▸ hw)
    · intro b hb k hk hm hw
      rcases t₁.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact htb12 b hb' k hk hm (w2 ▸ hw)
    · intro k hk; rw [t₁.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hk; cases hk
    · intro q hq hm ⟨b, hb, hk⟩
      rcases t₁.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact hext1 q hq hm ⟨b, hb', hk⟩
    · intro q hq hm ⟨b, hb, hk⟩
      rcases t₂.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact hext2 q hq hm ⟨b, hb', hk⟩
  | _, _, _, _, .seq_disjoint (t₁ := t₁) (t₂ := t₂)
      hi12 hro12 hw12 hb21 hb12 htb21 htb12 _ hext1 hext2 hp1 hp2 => by
    obtain ⟨_, i1, w1, _, _, _, _, _, _, _, _, _, _, ob1', br1⟩ := t₁.pruneAllZeroLeaves_keys hp1.cleanWF
    obtain ⟨_, _, w2, _, _, _, _, ro2, _, _, _, _, _, ob2', br2⟩ := t₂.pruneAllZeroLeaves_keys hp2.cleanWF
    refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp1.pruneAllZeroLeaves hp2.pruneAllZeroLeaves
    · intro k hk hw; exact hi12 k (i1 ▸ hk) (w2 ▸ hw)
    · intro b hb k hk hm_ro
      rw [ro2] at hm_ro
      rcases t₁.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact hro12 b hb' k hk hm_ro
    · intro k hk hm hw; exact hw12 k (w1 ▸ hk) hm (w2 ▸ hw)
    · exact top_pruneZero_cross_bypass_clean w1 br2 ob1' hb21
    · exact top_pruneZero_cross_bypass_clean w2 br1 ob2' hb12
    · intro b hb k hk hm hw
      rcases t₂.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact htb21 b hb' k hk hm (w1 ▸ hw)
    · intro b hb k hk hm hw
      rcases t₁.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact htb12 b hb' k hk hm (w2 ▸ hw)
    · intro k hk; rw [t₁.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hk; cases hk
    · intro q hq hm ⟨b, hb, hk⟩
      rcases t₁.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact hext1 q hq hm ⟨b, hb', hk⟩
    · intro q hq hm ⟨b, hb, hk⟩
      rcases t₂.pruneAllZeroLeaves_treeBypasses_sub hb with hnil | hb'
      · rw [hnil] at hk; cases hk
      · exact hext2 q hq hm ⟨b, hb', hk⟩
where
  top_pruneZero_cross_bypass_clean {m : SlotValMap ctx} {tA tA' tB tB' : BackTree ctx GF}
      (hwA : tA'.writtenKeys = tA.writtenKeys)
      (hbrB : ∀ b ∈ tB'.bypassReqs, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ tB.bypassReqs)
      (hobA : ∀ b ∈ tA.ownedBypasses, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ tA'.ownedBypasses)
      (hcross : ∀ b ∈ tB.bypassReqs,
        b.DoneAt m ∨ b ∈ tA.ownedBypasses ∨ ∀ k ∈ b.guardKeys, m k = none → k ∉ tA.writtenKeys) :
      ∀ b ∈ tB'.bypassReqs,
        b.DoneAt m ∨ b ∈ tA'.ownedBypasses ∨ ∀ k ∈ b.guardKeys, m k = none → k ∉ tA'.writtenKeys :=
    fun b hb => by
      rcases hbrB b hb with ⟨hf0, ho0⟩ | hbB
      · exact Or.inl (BypassSig.doneAt_of_empty hf0 ho0)
      · rcases hcross b hbB with hdone | hown | hdisj
        · exact Or.inl hdone
        · rcases hobA b hown with ⟨hf0, ho0⟩ | hown'
          · exact Or.inl (BypassSig.doneAt_of_empty hf0 ho0)
          · exact Or.inr (Or.inl hown')
        · exact Or.inr (Or.inr fun k hk hm hw => hdisj k hk hm (hwA ▸ hw))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF} (dm : BackDoneMask)
      {extScope : List (BackSlotKey × SymTy)} {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups →
      (t.pruneDoneZeroLeaves dm).Partitionable m extScope wireGroups
  | m, t, dm, ext, wg, hp => by
    by_cases hd : dm.isDone = true
    · unfold BackTree.pruneDoneZeroLeaves; simp only [hd, ↓reduceIte]; exact hp.pruneAllZeroLeaves
    · induction hp generalizing dm with
      | of_cleanSingle m t ext wg hc hsingle =>
        exact .of_cleanSingle m (t.pruneDoneZeroLeaves dm) ext wg (hc.pruneDoneZeroLeaves dm) hsingle
      | «extends» h12 _ ih => exact .extends h12 (ih dm hd)
      | mono_ext hsub _ ih => exact .mono_ext hsub (ih dm hd)
      | mono_wireGroups hsub _ ih => exact .mono_wireGroups hsub (ih dm hd)
      | @compose_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 ih1 ih2 =>
        unfold BackTree.pruneDoneZeroLeaves; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases dm with
        | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          have ih1' : (t₁.pruneDoneZeroLeaves dl).Partitionable m ext₁ wg₁ := by
            by_cases hdl : dl.isDone = true
            · unfold BackTree.pruneDoneZeroLeaves; simp only [hdl, ↓reduceIte]; exact hp1.pruneAllZeroLeaves
            · exact ih1 dl hdl
          have ih2' : (t₂.pruneDoneZeroLeaves dr).Partitionable m ext₂ wg₂ := by
            by_cases hdr : dr.isDone = true
            · unfold BackTree.pruneDoneZeroLeaves; simp only [hdr, ↓reduceIte]; exact hp2.pruneAllZeroLeaves
            · exact ih2 dr hdr
          obtain ⟨_, _, w1, _, _, _, _, _, _, _, _, _, _, ob1', br1⟩ := t₁.pruneDoneZeroLeaves_keys dl hp1.cleanWF
          obtain ⟨_, _, w2, _, _, _, _, _, _, _, _, _, _, ob2', br2⟩ := t₂.pruneDoneZeroLeaves_keys dr hp2.cleanWF
          refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1' ih2'
          · intro k hk hm hw; exact hw12 k (w1 ▸ hk) hm (w2 ▸ hw)
          · exact BackTree.Partitionable.pruneAllZeroLeaves.top_pruneZero_cross_bypass_clean w1 br2 ob1' hb21
          · exact BackTree.Partitionable.pruneAllZeroLeaves.top_pruneZero_cross_bypass_clean w2 br1 ob2' hb12
          · intro b hb k hk hm hw
            rcases t₂.pruneDoneZeroLeaves_treeBypasses_sub dr hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact htb21 b hb' k hk hm (w1 ▸ hw)
          · intro b hb k hk hm hw
            rcases t₁.pruneDoneZeroLeaves_treeBypasses_sub dl hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact htb12 b hb' k hk hm (w2 ▸ hw)
          · intro k hk1 hk2
            exact hzf12 k (t₁.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dl hk1)
              (t₂.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dr hk2)
          · intro q hq hm ⟨b, hb, hk⟩
            rcases t₁.pruneDoneZeroLeaves_treeBypasses_sub dl hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact hext1 q hq hm ⟨b, hb', hk⟩
          · intro q hq hm ⟨b, hb, hk⟩
            rcases t₂.pruneDoneZeroLeaves_treeBypasses_sub dr hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact hext2 q hq hm ⟨b, hb', hk⟩
        | leaf b | bypass b | seq b _ _ | preWrap b _ | postWrap b _ | scopedPreWrap b _ =>
          cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          exact .compose_disjoint hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2
      | @seq_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 ih1 ih2 =>
        unfold BackTree.pruneDoneZeroLeaves; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases dm with
        | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          have ih1' : (t₁.pruneDoneZeroLeaves dl).Partitionable m ext₁ wg₁ := by
            by_cases hdl : dl.isDone = true
            · unfold BackTree.pruneDoneZeroLeaves; simp only [hdl, ↓reduceIte]; exact hp1.pruneAllZeroLeaves
            · exact ih1 dl hdl
          have ih2' : (t₂.pruneDoneZeroLeaves dr).Partitionable m ext₂ wg₂ := by
            by_cases hdr : dr.isDone = true
            · unfold BackTree.pruneDoneZeroLeaves; simp only [hdr, ↓reduceIte]; exact hp2.pruneAllZeroLeaves
            · exact ih2 dr hdr
          obtain ⟨_, i1, w1, _, _, _, _, _, _, _, _, _, _, ob1', br1⟩ := t₁.pruneDoneZeroLeaves_keys dl hp1.cleanWF
          obtain ⟨_, _, w2, _, _, _, _, ro2, _, _, _, _, _, ob2', br2⟩ := t₂.pruneDoneZeroLeaves_keys dr hp2.cleanWF
          refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1' ih2'
          · intro k hk hw; exact hi12 k (i1 ▸ hk) (w2 ▸ hw)
          · intro b hb k hk hm_ro
            rw [ro2] at hm_ro
            rcases t₁.pruneDoneZeroLeaves_treeBypasses_sub dl hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact hro12 b hb' k hk hm_ro
          · intro k hk hm hw; exact hw12 k (w1 ▸ hk) hm (w2 ▸ hw)
          · exact BackTree.Partitionable.pruneAllZeroLeaves.top_pruneZero_cross_bypass_clean w1 br2 ob1' hb21
          · exact BackTree.Partitionable.pruneAllZeroLeaves.top_pruneZero_cross_bypass_clean w2 br1 ob2' hb12
          · intro b hb k hk hm hw
            rcases t₂.pruneDoneZeroLeaves_treeBypasses_sub dr hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact htb21 b hb' k hk hm (w1 ▸ hw)
          · intro b hb k hk hm hw
            rcases t₁.pruneDoneZeroLeaves_treeBypasses_sub dl hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact htb12 b hb' k hk hm (w2 ▸ hw)
          · intro k hk1 hk2
            exact hzf12 k (t₁.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dl hk1)
              (t₂.pruneDoneZeroLeaves_zeroFiredLeafInKeys_sub dr hk2)
          · intro q hq hm ⟨b, hb, hk⟩
            rcases t₁.pruneDoneZeroLeaves_treeBypasses_sub dl hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact hext1 q hq hm ⟨b, hb', hk⟩
          · intro q hq hm ⟨b, hb, hk⟩
            rcases t₂.pruneDoneZeroLeaves_treeBypasses_sub dr hb with hnil | hb'
            · rw [hnil] at hk; cases hk
            · exact hext2 q hq hm ⟨b, hb', hk⟩
        | leaf b | bypass b | compose b _ _ | preWrap b _ | postWrap b _ | scopedPreWrap b _ =>
          cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
          exact .seq_disjoint hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_doneAt_of_extends {ctx : PolyTyCtx Eff krate fd} {m₁ m₂ : SlotValMap ctx}
    {b : BypassSig} (hext : SlotMapExtends m₁ m₂) (hd : b.DoneAt m₁) : b.DoneAt m₂ :=
  ⟨hext.to_on.allFired (fun _ h => h) hd.1, hd.2.of_extendsOn hext.to_on⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_none_of_extends {ctx : PolyTyCtx Eff krate fd} {m₁ m₂ : SlotValMap ctx}
    (hext : SlotMapExtends m₁ m₂) {k : BackSlotKey} (h : m₂ k = none) : m₁ k = none := by
  cases hm : m₁ k with
  | none => rfl
  | some v => exact absurd (hext k v hm) (by simp [h])

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_foldr_finRange_replicate_nil (n : Nat) (q : BackSlotKey × SymTy) :
    (List.finRange (List.replicate n ([] : List (BackSlotKey × SymTy))).length).foldr
      (fun idx acc => (List.replicate n ([] : List (BackSlotKey × SymTy)))[idx.val].count q + acc) 0 = 0 := by
  have h : ∀ xs : List (Fin (List.replicate n ([] : List (BackSlotKey × SymTy))).length),
      xs.foldr (fun idx acc => (List.replicate n ([] : List (BackSlotKey × SymTy)))[idx.val].count q + acc) 0 = 0 := by
    intro xs; induction xs with | nil => rfl | cons idx xs ih =>
      rw [List.foldr_cons, List.getElem_replicate, List.count_nil, Nat.zero_add, ih]
  exact h _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_mem_of_foldr_finRange_count_eq {α : Type} [DecidableEq α]
    {xs : List (List α)} {s : List α} {i : Nat} (hi : i < xs.length) {p : α} (hp : p ∈ xs[i])
    (hsum : (List.finRange xs.length).foldr (fun idx acc => xs[idx.val].count p + acc) 0 = s.count p) :
    p ∈ s := by
  have hle : xs[i].count p ≤
      (List.finRange xs.length).foldr (fun idx acc => xs[idx.val].count p + acc) 0 := by
    have hfold : ∀ ys : List (Fin xs.length), (⟨i, hi⟩ : Fin xs.length) ∈ ys →
        xs[i].count p ≤ ys.foldr (fun idx acc => xs[idx.val].count p + acc) 0 := by
      intro ys; induction ys with | nil => intro h; cases h | cons y ys ih =>
        intro hy; simp only [List.foldr_cons]
        rcases List.mem_cons.mp hy with rfl | htl
        · dsimp only; omega
        · have := ih htl; omega
    exact hfold _ (List.mem_finRange ⟨i, hi⟩)
  rw [hsum] at hle
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) hle)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_foldr_finRange_zipWith_append {α : Type} [DecidableEq α] (q : α) :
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
    have ih := top_foldr_finRange_zipWith_append q xs ys h
    simp only [List.zipWith_cons_cons, List.length_cons, List.finRange_succ, List.foldr_cons,
      List.foldr_map, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      List.count_append]
    omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_finRange_filter_eq_length (n : Nat) (i₀ : Fin n) :
    ((List.finRange n).filter (fun i => decide (i = i₀))).length = 1 := by
  have hmem : i₀ ∈ (List.finRange n).filter (fun i => decide (i = i₀)) :=
    List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true rfl⟩
  have hndf : ((List.finRange n).filter (fun i => decide (i = i₀))).Nodup := (List.nodup_finRange n).filter _
  cases h : (List.finRange n).filter (fun i => decide (i = i₀)) with
  | nil => rw [h] at hmem; cases hmem
  | cons a tl => cases tl with
    | nil => rfl
    | cons b tl' =>
      rw [h, List.nodup_cons] at hndf
      have ha := (List.mem_filter.mp (h ▸ List.Mem.head (b :: tl'))).2
      have hb := (List.mem_filter.mp (h ▸ List.Mem.tail a (List.Mem.head tl'))).2
      simp only [decide_eq_true_eq] at ha hb
      exact absurd (ha.trans hb.symm) (fun he => hndf.1 (he ▸ .head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_foldr_add_eq_zero {α : Type} (f : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x = 0) → xs.foldr (fun x acc => f x + acc) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by simp only [List.foldr_cons, h x (.head _), top_foldr_add_eq_zero f xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_foldr_add_eq_of_filter_one {α : Type} (p : α → Bool) (f : α → Nat) (c : Nat) :
    ∀ xs : List α, (xs.filter p).length = 1 →
      (∀ x ∈ xs, p x = false → f x = 0) → (∀ x ∈ xs, p x = true → f x = c) →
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
      rw [ht x (.head _) hpx, top_foldr_add_eq_zero f xs hxs, Nat.add_zero]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte] at hl
      rw [hf x (.head _) hpf, Nat.zero_add]
      exact top_foldr_add_eq_of_filter_one p f c xs hl (fun y hy => hf y (.tail _ hy)) (fun y hy => ht y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_unemOut_flatten_none {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → dm.Matches t done → dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut → ∀ q ∈ unemOut.flatten, m q.1 = none
  | t, dm, _, need, unemOut, hc, hm, hcons, hwf, q, hq => by
    unfold BackDoneMask.ConsistentWith at hcons; unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; rw [hcons.2.2.1] at hq; cases hq
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => rw [hcons.2.2] at hq; exact hcons.1 q.1 (hc.2.1 q (by simpa [BackKeyTree.flatten] using hq))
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
              exact hq.elim (top_unemOut_flatten_none hc.1 hm.2.1 hcons.1 hwf.2.2.2.2.1 q)
                (top_unemOut_flatten_none hc.2 hm.2.2 hcons.2 hwf.2.2.2.2.2 q)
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
              exact hq.elim (top_unemOut_flatten_none hc.2.1 hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1 q)
                (top_unemOut_flatten_none hc.2.2 hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2 q)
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
              exact top_unemOut_flatten_none hc.2.2 hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2 q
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
                    exact hc'.1 q.1 (hc.2.2.2.1 hpne q (List.count_pos_iff.mp hnew))
                  · exact hc'.2.1 q.1 (by simp only [hov, ↓reduceIte, List.mem_map]; exact ⟨q, List.count_pos_iff.mp hnew, rfl⟩)
                · exact top_unemOut_flatten_none hc.2.2.2.2 hm.2 hci hwf0 q (List.count_pos_iff.mp (by omega))
              · rw [(hpt rfl).1] at hq
                exact top_unemOut_flatten_none hc.2.2.2.2 hm.2 hci hwf0 q (by simpa [BackKeyTree.flatten] using hq)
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
              exact top_unemOut_flatten_none (t := t₀) (dm := di) hc hm.2 hcons.2.2.2 hwf.2.2.2.2.2.2.2.2 q
                (by simpa [BackKeyTree.flatten] using hq)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_list_all_congr {α : Type} {p₁ p₂ : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, p₁ x = p₂ x) → xs.all p₁ = xs.all p₂
  | [], _ => rfl
  | x :: xs, h => by simp only [List.all_cons, h x (.head _), top_list_all_congr xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_hasOwnedUnfired_congr {ctx : PolyTyCtx Eff krate fd} {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) → t.hasOwnedUnfired o₁ dm = t.hasOwnedUnfired o₂ dm := by
  intro t dm h; apply Bool.eq_iff_iff.mpr; simp only [BackTree.hasOwnedUnfired_eq_true_iff]
  constructor <;> rintro ⟨u, hu, ho⟩
  · exact ⟨u, hu, (h u hu) ▸ ho⟩
  · exact ⟨u, hu, (h u hu).trans ho⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_partitionForChild_congr {ctx : PolyTyCtx Eff krate fd} {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) → t.partitionForChild o₁ dm = t.partitionForChild o₂ dm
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
          rw [top_partitionForChild_congr t₁ dl (fun u hu => h u (List.mem_append_left _ hu)),
            top_partitionForChild_congr t₂ dr (fun u hu => h u (List.mem_append_right _ hu))] | _ => rfl
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | seq t₁ t₂ =>
          dsimp only
          rw [top_partitionForChild_congr t₁ dl (fun u hu => h u (List.mem_append_left _ hu)),
            top_partitionForChild_congr t₂ dr (fun u hu => h u (List.mem_append_right _ hu))] | _ => rfl
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | preWrap _ _ _ _ _ t₀ =>
          dsimp only; rw [top_list_all_congr _ h, top_partitionForChild_congr t₀ di h] | _ => rfl
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | postWrap t₀ _ _ _ _ _ =>
          dsimp only; rw [top_list_all_congr _ h, top_partitionForChild_congr t₀ di h] | _ => rfl
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | scopedPreWrap _ _ t₀ => dsimp only; rw [top_partitionForChild_congr t₀ di h] | _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_partitionNeedForChild_congr {ctx : PolyTyCtx Eff krate fd} {o₁ o₂ : BackLeaf ctx GF → Bool} :
    ∀ (k : BackKeyTree) (dm : BackDoneMask) (t : BackTree ctx GF),
      (∀ u ∈ t.unfiredLeaves dm, o₁ u = o₂ u) → k.partitionNeedForChild o₁ dm t = k.partitionNeedForChild o₂ dm t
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
        | compose t₁ t₂ => cases k with
          | compose k₁ k₂ =>
            dsimp only
            rw [top_partitionNeedForChild_congr k₁ dl t₁ (fun u hu => h u (List.mem_append_left _ hu)),
              top_partitionNeedForChild_congr k₂ dr t₂ (fun u hu => h u (List.mem_append_right _ hu))]
          | _ => rfl
        | _ => rfl
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => cases k with
          | seq k₁ k₂ =>
            dsimp only
            rw [top_partitionNeedForChild_congr k₁ dl t₁ (fun u hu => h u (List.mem_append_left _ hu)),
              top_partitionNeedForChild_congr k₂ dr t₂ (fun u hu => h u (List.mem_append_right _ hu))]
          | _ => rfl
        | _ => rfl
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ => cases k with
          | preWrap _ _ k_t => dsimp only; rw [top_list_all_congr _ h, top_partitionNeedForChild_congr k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ => cases k with
          | postWrap _ _ k_t => dsimp only; rw [top_list_all_congr _ h, top_partitionNeedForChild_congr k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => cases k with
          | scopedPreWrap _ k_t =>
            dsimp only; rw [top_list_all_congr _ h, top_hasOwnedUnfired_congr di h, top_partitionNeedForChild_congr k_t di t₀ h]
          | _ => rfl
        | _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_congr_owners {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners₁ owners₂ : List (BackLeaf ctx GF → Bool)}
    (hlen : owners₁.length = owners₂.length) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      (∀ (i : Nat) (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t.unfiredLeaves dm,
        owners₁[i] u = owners₂[i] u) →
      MultiPartitionSafe m owners₁ dm t need unemOut → MultiPartitionSafe m owners₂ dm t need unemOut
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
          cases owners₂ with | nil => simp at hlen | cons b tl' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have h0 := hP 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at h0
            have htl : ∀ i (hi1 : i < tl.length) (hi2 : i < tl'.length), P tl[i] = P tl'[i] := fun i hi1 hi2 => by
              have hi1' : i + 1 < (a :: tl).length := by simp; omega
              have hi2' : i + 1 < (b :: tl').length := by simp; omega
              have h1 := hP (i + 1) hi1' hi2'
              simp only [List.getElem_cons_succ] at h1
              exact h1
            simp only [List.filter_cons, h0]; split <;> simp [ih hlen htl]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          dsimp only at hs ⊢
          rw [hfilt (fun p => p u) (fun i hi1 hi2 => heq i hi1 hi2 u (by simp [BackTree.unfiredLeaves, BackDoneMask.isDone]))]
          exact hs
        | _ => exact False.elim hs
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => trivial | _ => exact False.elim hs
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ => cases need with
          | compose n₁ n₂ => cases unemOut with
            | compose o₁ o₂ =>
              have h1_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₁.unfiredLeaves dl,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              have h2_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₂.unfiredLeaves dr,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              refine ⟨top_congr_owners hlen h1_eq hs.1, top_congr_owners hlen h2_eq hs.2.1, ?_, ?_⟩
              · intro o ho b hb; obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [top_partitionForChild_congr t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)]
                rw [top_partitionForChild_congr t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho b hb; obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [top_partitionForChild_congr t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                rw [top_partitionForChild_congr t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.2 _ (List.getElem_mem hi1) b hb
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => cases need with
          | seq n₁ n₂ => cases unemOut with
            | seq o₁ o₂ =>
              have h1_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₁.unfiredLeaves dl,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              have h2_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₂.unfiredLeaves dr,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu =>
                heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; simp [BackDoneMask.isDone, List.mem_append, hu])
              refine ⟨top_congr_owners hlen h1_eq hs.1, top_congr_owners hlen h2_eq hs.2.1, ?_, ?_, ?_⟩
              · intro o ho b hb; obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [top_partitionForChild_congr t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)]
                rw [top_partitionForChild_congr t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho b hb; obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [top_partitionForChild_congr t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                rw [top_partitionForChild_congr t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm)] at hb
                exact hs.2.2.2.1 _ (List.getElem_mem hi1) b hb
              · intro o ho; obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := hlen ▸ hi2
                rw [top_partitionNeedForChild_congr n₁ dl t₁ (fun u hu => (h1_eq i hi1 hi2 u hu).symm),
                  top_partitionForChild_congr t₁ dl (fun u hu => (h1_eq i hi1 hi2 u hu).symm),
                  top_partitionForChild_congr t₂ dr (fun u hu => (h2_eq i hi1 hi2 u hu).symm)]
                exact hs.2.2.2.2 _ (List.getElem_mem hi1)
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ => cases need with
          | preWrap _ _ _ => cases unemOut with
            | preWrap _ _ _ =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu => heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt _ fun i hi1 hi2 => top_hasOwnedUnfired_congr di (h0_eq i hi1 hi2)
              refine ⟨top_congr_owners hlen h0_eq hs.1, fun hc => ?_⟩; rw [hlen_eq]; exact hs.2 hc
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ => cases need with
          | postWrap _ _ _ => cases unemOut with
            | postWrap _ _ _ =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu => heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt _ fun i hi1 hi2 => top_hasOwnedUnfired_congr di (h0_eq i hi1 hi2)
              refine ⟨top_congr_owners hlen h0_eq hs.1, (fun hc => ?_), hs.2.2⟩
              rcases hs.2.1 hc with ⟨h1, h2, h3, h4⟩
              refine ⟨hlen_eq ▸ h1, (fun hp => hlen_eq ▸ h2 hp), h3, fun o ho hall => ?_⟩
              obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
              have hi1 : i < owners₁.length := hlen ▸ hi2
              have hall1 : (t₀.unfiredLeaves di).all owners₁[i] = false := by rw [top_list_all_congr _ (h0_eq i hi1 hi2)]; exact hall
              rw [top_partitionForChild_congr t₀ di (fun u hu => (h0_eq i hi1 hi2 u hu).symm)]
              exact h4 _ (List.getElem_mem hi1) hall1
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => cases need with
          | scopedPreWrap _ _ => cases unemOut with
            | scopedPreWrap _ _ =>
              have h0_eq : ∀ i (hi1 : i < owners₁.length) (hi2 : i < owners₂.length), ∀ u ∈ t₀.unfiredLeaves di,
                  owners₁[i] u = owners₂[i] u := fun i hi1 hi2 u hu => heq i hi1 hi2 u (by unfold BackTree.unfiredLeaves; exact hu)
              have hlen_eq : (owners₂.filter fun owns => t₀.hasOwnedUnfired owns di).length =
                  (owners₁.filter fun owns => t₀.hasOwnedUnfired owns di).length :=
                hfilt _ fun i hi1 hi2 => top_hasOwnedUnfired_congr di (h0_eq i hi1 hi2)
              refine ⟨top_congr_owners hlen h0_eq hs.1, (fun hex => hlen_eq ▸ hs.2.1 hex), hs.2.2.1, fun o ho b hb => ?_⟩
              obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.mp ho
              have hi1 : i < owners₁.length := hlen ▸ hi2
              rw [top_partitionForChild_congr t₀ di (fun u hu => (h0_eq i hi1 hi2 u hu).symm)] at hb
              exact hs.2.2.2 _ (List.getElem_mem hi1) b hb
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hs

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_comb_extra_ownedBypass {ctx : PolyTyCtx Eff krate fd}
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
private theorem top_leaves_fired_or_in {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF → ∀ u ∈ t.leaves, u.firedSet = [] → u.inKeys ≠ [] := by
  intro t hc u hu hfs
  induction t with
  | leaf v => simp only [BackTree.leaves, List.mem_singleton] at hu; subst hu; exact hc.2.2 hfs
  | bypass _ _ _ => cases hu
  | compose _ _ ih1 ih2 =>
    simp only [BackTree.leaves, List.mem_append] at hu; exact hu.elim (ih1 hc.1) (ih2 hc.2)
  | seq _ _ ih1 ih2 =>
    simp only [BackTree.leaves, List.mem_append] at hu; exact hu.elim (ih1 hc.2.1) (ih2 hc.2.2)
  | preWrap _ _ _ _ _ _ ih => exact ih hc.2.2 hu
  | postWrap _ _ _ _ _ _ ih => exact ih hc.2.2.2.2 hu
  | scopedPreWrap _ _ _ ih => exact ih hc hu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_noEmptyUnconvPre_stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {need : BackKeyTree},
      t.NoEmptyUnconvPre need → t.stripAllPosts.NoEmptyUnconvPre need
  | .leaf _, _ | .bypass _ _ _, _ => id
  | .compose _ _, .compose _ _ | .seq _ _, .seq _ _ => fun h =>
    ⟨top_noEmptyUnconvPre_stripAllPosts h.1, top_noEmptyUnconvPre_stripAllPosts h.2⟩
  | .preWrap _ _ _ _ _ _, .preWrap _ _ _ => fun h => ⟨h.1, top_noEmptyUnconvPre_stripAllPosts h.2⟩
  | .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t => fun h =>
    top_noEmptyUnconvPre_stripAllPosts (t := t₀) (need := n_t) h
  | .scopedPreWrap _ _ t₀, .scopedPreWrap _ n_t => fun h =>
    top_noEmptyUnconvPre_stripAllPosts (t := t₀) (need := n_t) h
  | .compose _ _, .leaf _ | .compose _ _, .seq _ _ | .compose _ _, .preWrap _ _ _
  | .compose _ _, .postWrap _ _ _ | .compose _ _, .scopedPreWrap _ _
  | .seq _ _, .leaf _ | .seq _ _, .compose _ _ | .seq _ _, .preWrap _ _ _
  | .seq _ _, .postWrap _ _ _ | .seq _ _, .scopedPreWrap _ _
  | .preWrap _ _ _ _ _ _, .leaf _ | .preWrap _ _ _ _ _ _, .compose _ _ | .preWrap _ _ _ _ _ _, .seq _ _
  | .preWrap _ _ _ _ _ _, .postWrap _ _ _ | .preWrap _ _ _ _ _ _, .scopedPreWrap _ _
  | .postWrap _ _ _ _ _ _, .leaf _ | .postWrap _ _ _ _ _ _, .compose _ _ | .postWrap _ _ _ _ _ _, .seq _ _
  | .postWrap _ _ _ _ _ _, .preWrap _ _ _ | .postWrap _ _ _ _ _ _, .scopedPreWrap _ _
  | .scopedPreWrap _ _ _, .leaf _ | .scopedPreWrap _ _ _, .compose _ _ | .scopedPreWrap _ _ _, .seq _ _
  | .scopedPreWrap _ _ _, .preWrap _ _ _ | .scopedPreWrap _ _ _, .postWrap _ _ _ => id

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_noEmptyUnconvPre_stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {need : BackKeyTree},
      t.NoEmptyUnconvPre need → (t.stripFiredPosts dm).NoEmptyUnconvPre need
  | t, dm, need, h => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact top_noEmptyUnconvPre_stripAllPosts h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact h
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose _ _ => cases need with | compose _ _ => exact ⟨top_noEmptyUnconvPre_stripFiredPosts dl h.1, top_noEmptyUnconvPre_stripFiredPosts dr h.2⟩ | _ => exact h
        | _ => exact h
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq _ _ => cases need with | seq _ _ => exact ⟨top_noEmptyUnconvPre_stripFiredPosts dl h.1, top_noEmptyUnconvPre_stripFiredPosts dr h.2⟩ | _ => exact h
        | _ => exact h
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ _ => cases need with | preWrap _ _ _ => exact ⟨h.1, top_noEmptyUnconvPre_stripFiredPosts di h.2⟩ | _ => exact h
        | _ => exact h
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap _ _ _ _ _ _ => cases need with | postWrap _ _ _ => exact top_noEmptyUnconvPre_stripFiredPosts di h | _ => exact h
        | _ => exact h
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ _ => cases need with | scopedPreWrap _ _ => exact top_noEmptyUnconvPre_stripFiredPosts di h | _ => exact h
        | _ => exact h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_unblockedOut_stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut t.stripAllPosts remSelf nt ot blocked readyOut := by
  intro t remSelf nt ot blocked readyOut hu
  induction hu with
  | nil => exact .nil | empty_blocked => exact .empty_blocked
  | mono_ready hs _ ih => exact .mono_ready hs ih | append _ _ ih1 ih2 => exact .append ih1 ih2
  | leaf hdisj => exact .leaf hdisj | preWrapFalse hdisj _ ih => exact .preWrapFalse hdisj ih
  | preWrapTrue _ ih => exact .preWrapTrue ih
  | postWrapFalse hdisj hs _ ih => exact .postWrapFalse hdisj hs ih
  | postWrapFalse_conv hs _ ih => exact .postWrapFalse_conv hs ih | postWrapTrue _ ih => exact .postWrapTrue ih
  | scopedPreWrap _ ih => exact .scopedPreWrap ih
  | compose_left hrem hs1 hs2 hni2 hni1 ho12 _ ih => exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | compose_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 => exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2
  | seq_left hrem hs1 hs2 hni2 hni1 ho12 _ ih => exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | seq_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 => exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_unblockedOut_stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.stripFiredPosts dm) remSelf nt ot blocked readyOut
  | t, dm, remSelf, nt, ot, blocked, readyOut, hu => by
    induction hu generalizing dm with
    | nil => exact .nil | empty_blocked => exact .empty_blocked
    | mono_ready hs _ ih => exact .mono_ready hs (ih dm) | append _ _ ih1 ih2 => exact .append (ih1 dm) (ih2 dm)
    | @leaf u _ _ _ _ hdisj =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact .leaf hdisj
      · cases dm with | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.leaf u) _ _ _ _ _; exact .leaf hdisj
    | preWrapFalse hdisj hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.preWrapFalse hdisj hu_sub)
      · cases dm with
        | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .preWrapFalse hdisj (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _; exact .preWrapFalse hdisj hu_sub
    | preWrapTrue hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.preWrapTrue hu_sub)
      · cases dm with
        | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .preWrapTrue (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _; exact .preWrapTrue hu_sub
    | postWrapFalse hdisj hs hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.postWrapFalse hdisj hs hu_sub)
      · cases dm with
        | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse hdisj hs (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapFalse hdisj hs hu_sub
    | postWrapFalse_conv hs hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.postWrapFalse_conv hs hu_sub)
      · cases dm with
        | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse_conv hs (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapFalse_conv hs hu_sub
    | postWrapTrue hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.postWrapTrue hu_sub)
      · cases dm with
        | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap (BackTree.stripFiredPosts _ di) _ _ _ _ _) _ _ _ _ _
            exact .postWrapTrue (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _; exact .postWrapTrue hu_sub
    | scopedPreWrap hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]; exact top_unblockedOut_stripAllPosts (.scopedPreWrap hu_sub)
      · cases dm with
        | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.scopedPreWrap _ _ (BackTree.stripFiredPosts _ di)) _ _ _ _ _
            exact .scopedPreWrap (ih di)
        | leaf d | bypass d | compose d _ _ | seq d _ _ | preWrap d _ | postWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.scopedPreWrap _ _ _) _ _ _ _ _; exact .scopedPreWrap hu_sub
    | compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact top_unblockedOut_stripAllPosts (.compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub)
      · cases dm with
        | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 (ih dl)
        | leaf d | bypass d | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _; exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
    | compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact top_unblockedOut_stripAllPosts (.compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2)
      · cases dm with
        | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 (ih1 dl) (ih2 dr)
        | leaf d | bypass d | seq d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _; exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2
    | seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub ih =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact top_unblockedOut_stripAllPosts (.seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub)
      · cases dm with
        | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 (ih dl)
        | leaf d | bypass d | compose d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _; exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
    | seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      by_cases hd : dm.isDone = true
      · unfold BackTree.stripFiredPosts; simp only [hd, ↓reduceIte]
        exact top_unblockedOut_stripAllPosts (.seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2)
      · cases dm with
        | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq (BackTree.stripFiredPosts _ dl) (BackTree.stripFiredPosts _ dr)) _ _ _ _ _
            exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 (ih1 dl) (ih2 dr)
        | leaf d | bypass d | compose d _ _ | preWrap d _ | postWrap d _ | scopedPreWrap d _ =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _; exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_treePlan_stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → BackTreePlan t.stripAllPosts remSelf nt ot
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _ | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 => .preWrapFalse _ _ _ _ _ (top_treePlan_stripAllPosts hp) h1 h2 h3 h4
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp => .preWrapTrue _ _ _ _ _ (top_treePlan_stripAllPosts hp)
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 => .postWrapFalse _ _ _ _ _ (top_treePlan_stripAllPosts hp) h1 h2 h3
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp => .postWrapTrue _ _ _ _ _ (top_treePlan_stripAllPosts hp)
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt => .scopedPreWrap _ _ cs_rem (top_treePlan_stripAllPosts hp) hcs hcnt
  | _, _, _, _, .compose_rlr h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
    .compose_rlr (top_treePlan_stripAllPosts h1) (top_treePlan_stripAllPosts h2) hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12
      (top_unblockedOut_stripAllPosts hu)
  | _, _, _, _, .seq h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
    .seq (top_treePlan_stripAllPosts h1) (top_treePlan_stripAllPosts h2) hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_treePlan_stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask) {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → BackTreePlan (t.stripFiredPosts dm) remSelf nt ot
  | t, dm, remSelf, nt, ot, hp => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact top_treePlan_stripAllPosts hp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact hp
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose _ _ => cases hp with | compose_rlr h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
          exact .compose_rlr (top_treePlan_stripFiredPosts dl h1) (top_treePlan_stripFiredPosts dr h2)
            hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 (top_unblockedOut_stripFiredPosts dl hu)
        | _ => exact hp
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq _ _ => cases hp with | seq h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
          exact .seq (top_treePlan_stripFiredPosts dl h1) (top_treePlan_stripFiredPosts dr h2) hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12
        | _ => exact hp
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ _ => cases hp with
          | preWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 h4 => exact .preWrapFalse _ _ _ _ _ (top_treePlan_stripFiredPosts di hp₀) h1 h2 h3 h4
          | preWrapTrue _ _ _ _ _ hp₀ => exact .preWrapTrue _ _ _ _ _ (top_treePlan_stripFiredPosts di hp₀)
        | _ => exact hp
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap _ _ _ _ _ _ => cases hp with
          | postWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 => exact .postWrapFalse _ _ _ _ _ (top_treePlan_stripFiredPosts di hp₀) h1 h2 h3
          | postWrapTrue _ _ _ _ _ hp₀ => exact .postWrapTrue _ _ _ _ _ (top_treePlan_stripFiredPosts di hp₀)
        | _ => exact hp
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ _ => cases hp with | scopedPreWrap _ _ cs_rem hp₀ hcs hcnt =>
          exact .scopedPreWrap _ _ cs_rem (top_treePlan_stripFiredPosts di hp₀) hcs hcnt
        | _ => exact hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_count_le_need {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → ∀ q, remSelf.count q ≤ nt.flatten.count q
  | .leaf _, _, _, _, .leaf _ _ _, _ | .bypass _ _ _, _, _, _, .bypass _ _ _ _ _, _ => by simp
  | .preWrap _ _ preOldIn _ _ _, remSelf, _, _, .preWrapFalse _ _ _ _ _ hp hno _ _ hcnt, q => by
    have ih := top_count_le_need hp q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : preOldIn.count q = 0 := List.count_eq_zero.mpr fun hm => hno q hm (List.count_pos_iff.mp hrem)
      have hcntq := hcnt q; simp only [BackKeyTree.flatten] at ih ⊢; omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapTrue _ _ _ _ _ hp, q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapFalse _ _ _ _ _ hp _ _ _, q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapTrue _ _ _ _ _ hp, q => by
    simpa [BackKeyTree.flatten] using top_count_le_need hp q
  | .scopedPreWrap _ _ _, remSelf, _, _, .scopedPreWrap _ _ cs_rem₀ hp hcs hcnt, q => by
    have ih := top_count_le_need hp q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : (cs_rem₀.map fun c => (c.1, c.2.1)).count q = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; exact (hcs c hc).2.1 (heq ▸ List.count_pos_iff.mp hrem)
      have hq1 : (cs_rem₀.map fun c => (c.1, c.2.2)).count q = 0 := List.count_eq_zero.mpr fun hm => by
        rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩; exact (hcs c hc).2.2 (heq ▸ List.count_pos_iff.mp hrem)
      have hcntq := hcnt q; simp only [BackKeyTree.flatten] at ih ⊢; rw [hq0, hq1, Nat.add_zero, Nat.add_zero] at hcntq; omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .compose _ _, _, _, _, .compose_rlr _ _ hrem _ _ hn1 hn2 _ _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q; simp only [BackKeyTree.flatten, List.count_append]; omega
  | .seq _ _, _, _, _, .seq _ _ hrem _ _ hn1 hn2 _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q; simp only [BackKeyTree.flatten, List.count_append]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_hasOwnedUnfired_false_const {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask), t.hasOwnedUnfired (fun _ => false) dm = false := fun t dm => by
  cases ho : t.hasOwnedUnfired (fun _ => false) dm with
  | false => rfl
  | true => obtain ⟨u, _, hfu⟩ := (BackTree.hasOwnedUnfired_eq_true_iff _ t dm).mp ho; cases hfu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_partitionForChild_false {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool}
      {cancel : List (BackSlotKey × SymTy)} {need unemOut : BackKeyTree},
      dm.Matches t done → t.NoEmptyUnconvPre need → dm.ConsistentWith m t need unemOut →
      BackTreePlan t cancel need unemOut →
      BackTreePlan (t.partitionForChild (fun _ => false) dm) []
        (need.partitionNeedForChild (fun _ => false) dm t) (unemOut.partitionNeedForChild (fun _ => false) dm t)
  | t, dm, _, cancel, need, unemOut, hm, hne, hcons, hp => by
    unfold BackTree.partitionForChild BackKeyTree.partitionNeedForChild
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons ⊢
      have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil hcons.2.2.1
      rwa [hcnil] at hp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf _ => exact .bypass _ _ _ _ _ | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => exact .bypass _ _ _ _ _ | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              cases hp with
              | compose_rlr hp1 hp2 _ _ _ _ _ _ _ _ _ =>
                have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  (fun _ => false) hm.2.1 hcons.1 (top_hasOwnedUnfired_false_const t₁ dl)
                exact .compose_rlr (edge₁ := []) (edge₂ := [])
                  (top_partitionForChild_false hm.2.1 hne.1 hcons.1 hp1) (top_partitionForChild_false hm.2.2 hne.2 hcons.2 hp2)
                  (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
                  (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by rw [hnil1.2] at h; cases h) .nil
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
              cases hp with
              | seq hp1 hp2 _ _ _ _ _ _ _ _ =>
                have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  (fun _ => false) hm.2.1 hcons.1 (top_hasOwnedUnfired_false_const t₁ dl)
                exact .seq (edge₂ := [])
                  (top_partitionForChild_false hm.2.1 hne.1 hcons.1 hp1) (top_partitionForChild_false hm.2.2 hne.2 hcons.2 hp2)
                  (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
                  (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by rw [hnil1.2] at h; cases h)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap pre pNew pOld pF pInt t₀ =>
          cases need with
          | preWrap preConv n_ext n_t =>
            cases unemOut with
            | preWrap c_o o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
              · have hu_nil : t₀.unfiredLeaves di = [] := by cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                have ⟨hn0, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu_nil
                have hconv_t : preConv = true := by
                  cases preConv
                  · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 rfl))
                    have := (hpf rfl).2.1 p₀; rw [hn0, List.count_nil] at this; exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                  · rfl
                subst hconv_t; have hnt_ext : n_t = n_ext := (hpt rfl).1; subst hnt_ext
                have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0; subst hcnil
                simp only [hall, ↓reduceIte, beq_self_eq_true, Bool.or_true,
                  t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall,
                  BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall,
                  BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall]
                exact hp
              · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                cases hp with
                | preWrapFalse _ _ _ _ _ hp₀ _ _ _ _ | preWrapTrue _ _ _ _ _ hp₀ =>
                  exact .seq (edge₂ := []) (.bypass _ _ _ _ _) (top_partitionForChild_false hm.2 hne.2 hci hp₀)
                    (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
                    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ post pOld pNew pOver pInt =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
              · have hu_nil : t₀.unfiredLeaves di = [] := by cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu_nil
                have hoext0 : o_ext.flatten = [] := by
                  cases postConv
                  · have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp₀ => by
                      have := (hpf rfl).2.2.1 p; rw [ho0, List.count_nil] at this; exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                    have hpnew : pNew = [] := by cases hpn : pNew with | nil => rfl | cons a tl => exact absurd (hne_in (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                    exact List.eq_nil_iff_forall_not_mem.mpr fun p hp₀ => by
                      have hcnt := (hpf rfl).2.2.2 p; rw [hpold, hpnew, ho0, List.count_nil] at hcnt
                      have := List.count_pos_iff.mpr hp₀; omega
                  · rw [(hpt rfl).1]; exact ho0
                have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil hoext0; subst hcnil
                have hpart_t := t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall
                have hpart_n := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall
                have hpart_o := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall
                by_cases hc_o : (postConv || (o_ext == o_t)) = true
                · have hoeq : o_ext = o_t := by rcases Bool.or_eq_true_iff.mp hc_o with rfl | heqb; exact (hpt rfl).1; exact beq_iff_eq.mp heqb
                  simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_o, hpart_t, hpart_n, hpart_o]; simpa [hoeq] using hp
                · have hc_of : (postConv || (o_ext == o_t)) = false := Bool.eq_false_iff.mpr hc_o
                  simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_of, Bool.false_eq_true, hpart_t, hpart_n, hpart_o]; exact hp
              · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  (fun _ => false) hm.2 hci (top_hasOwnedUnfired_false_const t₀ di)
                cases hp with
                | postWrapFalse _ _ _ _ _ hp₀ _ _ _ | postWrapTrue _ _ _ _ _ hp₀ =>
                  exact .seq (edge₂ := []) (top_partitionForChild_false hm.2 hne hci hp₀) (.bypass _ _ _ _ _)
                    (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
                    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by rw [hnil0.2] at h; cases h)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap wrapFn cs t₀ =>
          cases need with
          | scopedPreWrap _ _ =>
            cases unemOut with
            | scopedPreWrap _ _ =>
              rcases hcons with ⟨rfl, _, hnone, hci⟩
              by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
              · have hu_nil : t₀.unfiredLeaves di = [] := by cases hu : t₀.unfiredLeaves di with | nil => rfl | cons u _ => simp [hu] at hall
                have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu_nil
                have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0; subst hcnil
                simp only [hall, Bool.true_or, ↓reduceIte, t₀.partitionForChild_eq_self_of_all_unfired _ di hall,
                  BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall,
                  BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall]
                exact hp
              · simp only [hall, top_hasOwnedUnfired_false_const t₀ di, Bool.and_false, Bool.or_self]
                cases hp with | scopedPreWrap _ _ _ hp₀ _ _ =>
                  have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2 hci (top_hasOwnedUnfired_false_const t₀ di)
                  exact .scopedPreWrap wrapFn cs [] (top_partitionForChild_false hm.2 hne hci hp₀)
                    (fun _ h => by cases h) (fun q => by simp [hnil0.1])
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_partitionMask_matches {ctx : PolyTyCtx Eff krate fd} (owns : BackLeaf ctx GF → Bool) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done → (t.partitionMask owns dm).Matches (t.partitionForChild owns dm) (t.partitionMask owns dm).isDone
  | dm, t, done, hm => by
    unfold BackTree.partitionMask BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · have hdt : done = true := hm.isDone.symm.trans hd
      subst hdt; simp only [hd, ↓reduceIte]; simpa [hd] using hm
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => by_cases ho : owns u = true <;> simp [ho, BackDoneMask.Matches, BackDoneMask.isDone]
        | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => exact ⟨rfl, trivial⟩ | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ => exact ⟨rfl, top_partitionMask_matches owns hm.2.1, top_partitionMask_matches owns hm.2.2⟩
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => exact ⟨rfl, top_partitionMask_matches owns hm.2.1, top_partitionMask_matches owns hm.2.2⟩
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          by_cases ho : (t₀.unfiredLeaves di).all owns = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true]
          · exact ⟨rfl, top_partitionMask_matches owns hm.2⟩
          · exact ⟨rfl, ⟨rfl, trivial⟩, top_partitionMask_matches owns hm.2⟩
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          by_cases ho : (t₀.unfiredLeaves di).all owns = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true]
          · exact ⟨rfl, top_partitionMask_matches owns hm.2⟩
          · exact ⟨rfl, top_partitionMask_matches owns hm.2, ⟨rfl, trivial⟩⟩
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact ⟨rfl, top_partitionMask_matches owns hm.2⟩
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_leaf_owned {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done → MultiPartitionSafe m owners dm t need unemOut →
      ∀ u ∈ t.unfiredLeaves dm, (owners.filter fun p => p u).length = 1
  | dm, t, _, need, unemOut, hm, hs, u, hu => by
    unfold BackTree.unfiredLeaves at hu; unfold MultiPartitionSafe at hs
    by_cases hd : dm.isDone = true
    · simp [hd] at hu
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu hs
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf v => simp at hu; subst hu; exact hs | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> simp at hu
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ => cases need with
          | compose _ _ => cases unemOut with
            | compose _ _ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact top_leaf_owned hm.2.1 hs.1 u h1
              · exact top_leaf_owned hm.2.2 hs.2.1 u h2
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => cases need with
          | seq _ _ => cases unemOut with
            | seq _ _ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact top_leaf_owned hm.2.1 hs.1 u h1
              · exact top_leaf_owned hm.2.2 hs.2.1 u h2
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ => cases need with
          | preWrap _ _ _ => cases unemOut with
            | preWrap _ _ _ => exact top_leaf_owned hm.2 hs.1 u hu
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ => cases need with
          | postWrap _ _ _ => cases unemOut with
            | postWrap _ _ _ => exact top_leaf_owned hm.2 hs.1 u hu
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => cases need with
          | scopedPreWrap _ _ => cases unemOut with
            | scopedPreWrap _ _ => exact top_leaf_owned hm.2 hs.1 u hu
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_all_owned_of_filter_le_one {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree}
    (hm : dm.Matches t done) (hs : MultiPartitionSafe m owners dm t need unemOut)
    (hlen : (owners.filter fun o => t.hasOwnedUnfired o dm).length ≤ 1)
    {owns : BackLeaf ctx GF → Bool} (how : owns ∈ owners)
    (hown : t.hasOwnedUnfired owns dm = true) :
    ∀ u ∈ t.unfiredLeaves dm, owns u = true := fun u hu => by
  by_cases hnu : owns u = true
  · exact hnu
  · have huf : owns u = false := Bool.eq_false_iff.mpr hnu
    have h1 := top_leaf_owned hm hs u hu
    obtain ⟨owns', hmem'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < (owners.filter fun p => p u).length))
    obtain ⟨how', hou'⟩ := List.mem_filter.mp hmem'
    have hm1 : owns ∈ owners.filter (fun o => t.hasOwnedUnfired o dm) := List.mem_filter.mpr ⟨how, hown⟩
    have hm2 : owns' ∈ owners.filter (fun o => t.hasOwnedUnfired o dm) :=
      List.mem_filter.mpr ⟨how', (BackTree.hasOwnedUnfired_eq_true_iff owns' t dm).mpr ⟨u, hu, hou'⟩⟩
    cases hf_eq : owners.filter (fun o => t.hasOwnedUnfired o dm) with
    | nil => rw [hf_eq] at hm1; cases hm1
    | cons a tl => cases tl with
      | nil => rw [hf_eq, List.mem_singleton] at hm1 hm2; subst hm1; subst hm2; simp [hou'] at huf
      | cons _ _ => rw [hf_eq] at hlen; simp at hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_partitionNeedForChild_consistentWith {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} {owns : BackLeaf ctx GF → Bool}
    (how : owns ∈ owners) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done → dm.ConsistentWith m t need unemOut → MultiPartitionSafe m owners dm t need unemOut →
      (t.partitionMask owns dm).ConsistentWith m (t.partitionForChild owns dm)
        (need.partitionNeedForChild owns dm t) (unemOut.partitionNeedForChild owns dm t)
  | dm, t, _, need, unemOut, hm, hcons, hsafe => by
    unfold BackDoneMask.ConsistentWith at hcons ⊢
    unfold BackTree.partitionMask BackTree.partitionForChild BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons ⊢; exact hcons
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
      unfold MultiPartitionSafe at hsafe; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsafe
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => by_cases ho : owns u = true <;> simp [ho, BackDoneMask.isDone, hcons]
        | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => exact hcons | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              exact ⟨top_partitionNeedForChild_consistentWith how hm.2.1 hcons.1 hsafe.1,
                top_partitionNeedForChild_consistentWith how hm.2.2 hcons.2 hsafe.2.1⟩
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
              exact ⟨top_partitionNeedForChild_consistentWith how hm.2.1 hcons.1 hsafe.1,
                top_partitionNeedForChild_consistentWith how hm.2.2 hcons.2 hsafe.2.1⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap pre pNew pOld pF pInt t₀ =>
          cases need with
          | preWrap conv n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              by_cases ho : (t₀.unfiredLeaves di).all owns = true
              · simp only [ho, ↓reduceIte, BackDoneMask.isDone, Bool.false_eq_true]
                have hn_eq : (if (conv || n_ext == n_t) = true then n_t.partitionNeedForChild owns di t₀ else n_ext) = n_ext := by
                  rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) ho]
                  by_cases hc : conv = true
                  · subst hc; simp [hpt rfl]
                  · have hcf : conv = false := Bool.eq_false_iff.mpr hc
                    by_cases hnt : n_ext = n_t <;> simp [hcf, hnt]
                have ho_eq : (if (false || o_ext == o_ext) = true then o_ext.partitionNeedForChild owns di t₀ else o_ext) = o_ext := by
                  rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) ho]; simp
                rw [t₀.partitionForChild_eq_self_of_all_unfired owns di ho,
                  t₀.partitionMask_of_all_owned owns hm.2 ho,
                  hn_eq, ho_eq,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) ho,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) ho]
                exact ⟨⟨trivial, rfl⟩, hne_in, hpf, hpt, hci⟩
              · simp only [ho, Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact ⟨⟨rfl, rfl⟩, top_partitionNeedForChild_consistentWith how hm.2 hci hsafe.1⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ post pOld pNew pOver pInt =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              by_cases ho : (t₀.unfiredLeaves di).all owns = true
              · simp only [ho, ↓reduceIte, BackDoneMask.isDone, Bool.false_eq_true]
                have hn_eq : (if (false || n_ext == n_ext) = true then n_ext.partitionNeedForChild owns di t₀ else n_ext) = n_ext := by
                  rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) ho]; simp
                have ho_eq : (if (postConv || o_ext == o_t) = true then o_t.partitionNeedForChild owns di t₀ else o_ext) = o_ext := by
                  rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) ho]
                  by_cases hc : postConv = true
                  · subst hc; simp [hpt rfl]
                  · have hcf : postConv = false := Bool.eq_false_iff.mpr hc
                    by_cases hot : o_ext = o_t <;> simp [hcf, hot]
                rw [t₀.partitionForChild_eq_self_of_all_unfired owns di ho,
                  t₀.partitionMask_of_all_owned owns hm.2 ho,
                  hn_eq, ho_eq,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) ho,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) ho]
                exact ⟨⟨trivial, rfl⟩, hne_in, hpf, hpt, hci⟩
              · simp only [ho, Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact ⟨top_partitionNeedForChild_consistentWith how hm.2 hci hsafe.1, ⟨rfl, rfl⟩⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap wrapFn cs t₀ =>
          cases need with
          | scopedPreWrap n_ext n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
              rcases hcons with ⟨rfl, h1, h2, hci⟩
              dsimp only
              simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
              have hcso : cs.any (fun c => o_ext.flatten.contains (c.1, c.2.2)) = false :=
                List.any_eq_false.mpr fun c hcm hct => hsafe.2.2.1 c hcm (List.contains_iff_mem.mp hct)
              by_cases ho : (t₀.unfiredLeaves di).all owns = true
              · simp only [ho, Bool.true_or, ↓reduceIte]
                rw [t₀.partitionForChild_eq_self_of_all_unfired owns di ho,
                  t₀.partitionMask_of_all_owned owns hm.2 ho,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) ho,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) ho]
                exact ⟨rfl, h1, h2, hci⟩
              · simp only [ho, hcso, Bool.false_and, Bool.or_self, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                have hfalse_n : (cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) && t₀.hasOwnedUnfired owns di) = false := by
                  by_cases hnt : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true
                  · rcases List.any_eq_true.mp hnt with ⟨c, hcm, hct⟩
                    have hlen1 := hsafe.2.1 ⟨c, hcm, List.contains_iff_mem.mp hct⟩
                    cases hown : t₀.hasOwnedUnfired owns di with
                    | false => simp
                    | true =>
                      exact absurd (List.all_eq_true.mpr (top_all_owned_of_filter_le_one
                        hm.2 hsafe.1 (by omega) how hown)) ho
                  · rw [Bool.eq_false_iff.mpr hnt, Bool.false_and]
                simp only [hfalse_n, Bool.false_eq_true, ↓reduceIte]
                have hno_nt : ∀ c ∈ cs, (c.1, c.2.2) ∉ (n_t.partitionNeedForChild owns di t₀).flatten := by
                  intro c hcm hm_nt
                  have hm_orig := BackKeyTree.partitionNeedForChild_mem_of_safe how hm.2 hci hsafe.1 (.inl rfl) hm_nt
                  have htrue : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true :=
                    List.any_eq_true.mpr ⟨c, hcm, List.contains_iff_mem.mpr hm_orig⟩
                  have hown : t₀.hasOwnedUnfired owns di = false := by
                    cases hu : t₀.hasOwnedUnfired owns di with
                    | false => rfl
                    | true => rw [htrue, hu] at hfalse_n; cases hfalse_n
                  have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false owns hm.2 hci hown
                  rw [hnil.1] at hm_nt; cases hm_nt
                refine ⟨trivial, (fun c hc hm_nt => False.elim (hno_nt c hc hm_nt)), (fun _ _ => trivial),
                  top_partitionNeedForChild_consistentWith how hm.2 hci hsafe.1⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_filter_finRange_owner_le_one {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
    (P : (BackLeaf ctx GF → Bool) → Bool) (hfalse : P (fun _ => false) = false) :
    (((List.finRange n).map fun idx _ => decide (idx = i₀)).filter P).length ≤ 1 := by
  rw [List.filter_map, List.length_map]
  have hnd : ((List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀))).Nodup := (List.nodup_finRange n).filter _
  cases hf : (List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀)) with
  | nil => simp
  | cons a tl => cases tl with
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
private theorem top_filter_finRange_owner_eq_one {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
    (P : (BackLeaf ctx GF → Bool) → Bool) (hfalse : P (fun _ => false) = false) (htrue : P (fun _ => true) = true) :
    (((List.finRange n).map fun idx _ => decide (idx = i₀)).filter P).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hfc : ((List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀))) =
      (List.finRange n).filter fun idx => decide (idx = i₀) :=
    List.filter_congr fun idx _ => by dsimp only [Function.comp_def]; by_cases heq : idx = i₀ <;> simp [heq, htrue, hfalse]
  rw [hfc]; exact top_finRange_filter_eq_length n i₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_multiPartitionSafe_of_singleOwner {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {n : Nat} (i₀ : Fin n) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → t.NoEmptyUnconvPre need → dm.Matches t done →
      dm.ConsistentWith m t need unemOut → dm.WellFormedRun m t need unemOut →
      MultiPartitionSafe m ((List.finRange n).map fun idx _ => decide (idx = i₀)) dm t need unemOut
  | dm, t, _, need, unemOut, hc, hne, hm, hcons, hwf => by
    unfold MultiPartitionSafe; unfold BackDoneMask.ConsistentWith at hcons; unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf ⊢
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => dsimp only; rw [List.filter_map, List.length_map]; exact top_finRange_filter_eq_length n i₀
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
              refine ⟨top_multiPartitionSafe_of_singleOwner i₀ hc.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.1,
                top_multiPartitionSafe_of_singleOwner i₀ hc.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2, ?_, ?_⟩
              · intro owns how b hb; rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot, t₁.partitionForChild_all_true hm.2.1]; rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb; exact hwf.2.2.1 b hb
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]; have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.1 hne.1 hcons.1 hwf.2.2.2.2.1
                  exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
              · intro owns how b hb; rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot, t₂.partitionForChild_all_true hm.2.2]; rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb; exact hwf.2.2.2.1 b hb
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]; have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2 hne.2 hcons.2 hwf.2.2.2.2.2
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
              refine ⟨top_multiPartitionSafe_of_singleOwner i₀ hc.2.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1,
                top_multiPartitionSafe_of_singleOwner i₀ hc.2.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
              · intro owns how b hb; rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot, t₁.partitionForChild_all_true hm.2.1]; rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb; exact hwf.2.2.1 b hb
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]; have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.1 hne.1 hcons.1 hwf.2.2.2.2.2.2.1
                  exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
              · intro owns how b hb; rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot, t₂.partitionForChild_all_true hm.2.2]; rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb; exact hwf.2.2.2.1 b hb
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]; have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2 hne.2 hcons.2 hwf.2.2.2.2.2.2.2
                  exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by have hs := hsome k hw; simp [hnone] at hs))
              · intro owns how; rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot, t₁.partitionForChild_all_true hm.2.1, t₂.partitionForChild_all_true hm.2.2,
                    BackKeyTree.partitionNeedForChild_of_all_owned _ hm.2.1 hcons.1 (.inl rfl) (List.all_eq_true.mpr fun _ _ => rfl)]
                  exact ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]
                  have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.1 hcons.1 (top_hasOwnedUnfired_false_const t₁ dl)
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
              refine ⟨top_multiPartitionSafe_of_singleOwner i₀ hc.2.2 hne.2 hm.2 hci hwf0, fun hc_f =>
                ⟨top_filter_finRange_owner_le_one n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (top_hasOwnedUnfired_false_const t₀ di),
                 fun _ => ⟨hne.1 hc_f, top_filter_finRange_owner_eq_one n i₀
                   (fun owns => t₀.hasOwnedUnfired owns di) (top_hasOwnedUnfired_false_const t₀ di) ?_⟩⟩⟩
              cases hu : t₀.unfiredLeaves di with
              | nil =>
                have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu
                obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 hc_f))
                have := (hpf hc_f).2.1 p₀; rw [hn0, List.count_nil] at this; exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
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
              refine ⟨top_multiPartitionSafe_of_singleOwner i₀ hc.2.2.2.2 hne hm.2 hci hwf0, fun hc_f => ?_, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
              refine ⟨top_filter_finRange_owner_le_one n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (top_hasOwnedUnfired_false_const t₀ di),
                (fun hpold_ne => top_filter_finRange_owner_eq_one n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (top_hasOwnedUnfired_false_const t₀ di) ?_),
                (fun hpold_nil => List.eq_nil_iff_forall_not_mem.mpr fun k hk => by have := hc.2.2.1 k hk; simp [hpold_nil] at this),
                fun owns how hall_f => ?_⟩
              · cases hu : t₀.unfiredLeaves di with
                | nil =>
                  have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu
                  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld hpold_ne
                  have := (hpf hc_f).2.2.1 p₀; rw [ho0, List.count_nil] at this; exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                | cons u₀ _ => exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
              · rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                by_cases heq : idx = i₀
                · exfalso; have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by funext _; simp [heq]
                  rw [hot] at hall_f; simp at hall_f
                · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by funext _; simp [heq]
                  rw [hof]; have hsome := BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2.2.2 hne hci hwf0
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
              refine ⟨top_multiPartitionSafe_of_singleOwner i₀ (t := t₀) (dm := di) hc hne hm.2 hci hwf0,
                (fun ⟨c, _, hcm⟩ => top_filter_finRange_owner_eq_one n i₀ (fun owns => t₀.hasOwnedUnfired owns di) (top_hasOwnedUnfired_false_const t₀ di) ?_),
                (fun c hc_m hmem => ?_), (fun owns _ b hb k hk hmem => ?_)⟩
              · cases hu : t₀.unfiredLeaves di with
                | nil => have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hu; rw [hn0] at hcm; cases hcm
                | cons u₀ _ => exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
              · have hcnt := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys hm.2 hci hwf0 (c.1, c.2.2)
                have hm_ao := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hmem) hcnt)
                exact hc_ao c hc_m (c.1, c.2.2) hm_ao rfl
              · rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc_m, rfl⟩
                rcases t₀.partitionForChild_bypassReqs_sub_or_treeBypasses owns hb with hreq | htb
                · exact hbp_g b hreq c.1 hk (List.mem_map.mpr ⟨c, hc_m, rfl⟩)
                · exact hc_ni c hc_m (List.mem_append_left _ (List.mem_append_right _ (t₀.treeBypasses_doneKeys_sub_writtenKeys htb c.1 hk)))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_comb_cross_bypass_clean {ctx : PolyTyCtx Eff krate fd}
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
      ∀ k ∈ b.guardKeys, m_st k = none → k ∉ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).writtenKeys := by
  intro b hb
  have kB := tB.stripFiredPosts_keys dB
  have hsubW : ∀ k ∈ ((tB.stripFiredPosts dB).partitionForChild ownsB dB).writtenKeys, k ∈ tB.writtenKeys := fun k hk =>
    kB.2.2.1 ▸ ((tB.stripFiredPosts dB).partitionForChild_keys_sub ownsB dB).2.2 k hk
  rcases (tA.stripFiredPosts dA).partitionForChild_bypassReqs_sub_or_treeBypasses ownsA hb with hreq | htb
  · rw [(tA.stripFiredPosts_keys dA).2.2.2.2.2.2.2.2.1] at hreq
    rcases hbAB b hreq with hdone | hown | hdisj
    · exact Or.inl (top_doneAt_of_extends hext hdone)
    · rw [← kB.2.2.2.2.2.2.1] at hown
      exact hownB b hown
    · exact Or.inr (Or.inr fun k hk hm_st hw =>
        hdisj k hk (top_none_of_extends hext hm_st) (hsubW k hw))
  · rw [tA.stripFiredPosts_treeBypasses dA] at htb
    refine Or.inr (Or.inr fun k hk hm_st hw => ?_)
    have hm : m k = none := top_none_of_extends hext hm_st
    simp only [BypassSig.guardKeys, List.mem_append] at hk
    rcases hk with (hf | hov) | hi
    · exact hwBA k (hsubW k hw) hm
        (tA.treeBypasses_doneKeys_sub_writtenKeys htb k (List.mem_append_left _ hf))
    · exact hwBA k (hsubW k hw) hm
        (tA.treeBypasses_doneKeys_sub_writtenKeys htb k (List.mem_append_right _ hov))
    · exact htbAB b htb k hi hm (hsubW k hw)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def BackTreePartitionTopAux {ctx : PolyTyCtx Eff krate fd}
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
        let t_i_pr := ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm).partitionForChild owners[i]
          (dm.pruneZero (t.stripFiredPosts dm))
        BackTreePlan t_i remSelfs[i] n_i o_i ∧
        (∀ q, remSelfs[i].count q ≤ o_i.flatten.count q) ∧
        (∀ q, remSelfs[i].count q ≤ n_i.flatten.count q) ∧
        (∀ q ∈ n_i.flatten, m_st q.1 = none → q ∈ remSelfs[i] ∨ q ∈ childWireIns[i]) ∧
        t_i_pr.Partitionable m_st extScope wireGroups) ∧
      (∀ i j (hi : i < owners.length) (hj : j < owners.length), i ≠ j →
        let t_pr := (t.stripFiredPosts dm).pruneDoneZeroLeaves dm
        let dm_pr := dm.pruneZero (t.stripFiredPosts dm)
        ∀ k ∈ (t_pr.partitionForChild owners[i] dm_pr).zeroFiredLeafInKeys,
          k ∉ (t_pr.partitionForChild owners[j] dm_pr).zeroFiredLeafInKeys) ∧
      (∀ q, (List.finRange remSelfs.length).foldr (fun idx acc => remSelfs[idx.val].count q + acc) 0 =
        cancel_st.count q)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem top_pruneDoneZeroLeaves_cross_bypass_clean {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {tA tB : BackTree ctx GF} {dA dB : BackDoneMask}
    {hcA : tA.CleanWF} {hcB : tB.CleanWF}
    (hcross : ∀ b ∈ tB.bypassReqs, b.DoneAt m ∨ b ∈ tA.ownedBypasses ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ tA.writtenKeys) :
    ∀ b ∈ (tB.pruneDoneZeroLeaves dB).bypassReqs,
      b.DoneAt m ∨ b ∈ (tA.pruneDoneZeroLeaves dA).ownedBypasses ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ (tA.pruneDoneZeroLeaves dA).writtenKeys := fun b hb => by
  obtain ⟨_, _, wA, _, _, _, _, _, _, _, _, _, _, obA', _⟩ := tA.pruneDoneZeroLeaves_keys dA hcA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, brB⟩ := tB.pruneDoneZeroLeaves_keys dB hcB
  exact BackTree.Partitionable.pruneAllZeroLeaves.top_pruneZero_cross_bypass_clean wA brB obA' hcross b hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.Partitionable.to_top_aux {ctx : PolyTyCtx Eff krate fd} :
    ∀ {m : SlotValMap ctx} {t : BackTree ctx GF}
      {extScope : List (BackSlotKey × SymTy)}
      {wireGroups : List (List (BackSlotKey × SymTy))},
      t.Partitionable m extScope wireGroups →
      BackTreePartitionTopAux m t extScope wireGroups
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
    have hne_st : (t.stripFiredPosts dm).NoEmptyUnconvPre need_st := top_noEmptyUnconvPre_stripFiredPosts dm hne_pre
    have hsafe := top_multiPartitionSafe_of_singleOwner i₀ hclean_st hne_st hm_st hcons_st hwf_st
    refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe,
      BackTree.stripFiredPosts_unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm hcons, ?_, ?_, ?_, ?_⟩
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
      have hc_i_pr : (((t.stripFiredPosts dm).pruneDoneZeroLeaves dm).partitionForChild owners[i]
          (dm.pruneZero (t.stripFiredPosts dm))).CleanWF :=
        ((hclean_st.pruneDoneZeroLeaves dm).partitionForChild owners[i] (dm.pruneZero (t.stripFiredPosts dm)))
      have hp_i_pr : (((t.stripFiredPosts dm).pruneDoneZeroLeaves dm).partitionForChild owners[i]
          (dm.pruneZero (t.stripFiredPosts dm))).Partitionable m_st extScope wireGroups :=
        .of_cleanSingle m_st _ extScope wireGroups hc_i_pr hsingle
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
        have hp_st := top_treePlan_stripFiredPosts dm hplan
        refine ⟨hp_st, hp_st.count_le_out, top_count_le_need hp_st, ?_, hp_i_pr⟩
        intro q hq hqm
        by_cases hqc : q ∈ cancel_st
        · exact Or.inl hqc
        · exact Or.inr (hival ▸ hi₀_cov q hq hqm hqc)
      · have hof : owners[i] = fun _ => false := by rw [ho_eq]; funext _; simp [heq]
        have hrf : remSelfs[i] = [] := by rw [hr_eq]; simp [heq]
        have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
          (fun _ => false) hm_st hcons_st (top_hasOwnedUnfired_false_const (t.stripFiredPosts dm) dm)
        dsimp only; rw [hof, hrf]; rw [hof] at hp_i_pr
        refine ⟨top_partitionForChild_false hm_st hne_st hcons_st (top_treePlan_stripFiredPosts dm hplan),
          (fun q => by simp), (fun q => by simp), (fun q hq _ => by rw [hnil.1] at hq; cases hq), hp_i_pr⟩
    · intro i j hi hj hij
      dsimp only
      intro k hki hkj
      have hi3 : i < childWireIns.length := hlen_o ▸ hi
      have hj3 : j < childWireIns.length := hlen_o ▸ hj
      obtain ⟨u₁, _, ho1, _, _⟩ :=
        BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners[i] hm_st hki
      obtain ⟨u₂, _, ho2, _, _⟩ :=
        BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners[j] hm_st hkj
      dsimp only [owners] at ho1 ho2
      rw [List.getElem_map, List.getElem_finRange] at ho1 ho2
      simp only [decide_eq_true_eq, Fin.ext_iff] at ho1 ho2
      exact hij (ho1.trans ho2.symm)
    · intro q
      let i₀' : Fin remSelfs.length := ⟨i₀.val, by rw [hlen_r]; exact i₀.isLt⟩
      refine top_foldr_add_eq_of_filter_one (fun idx => decide (idx = i₀'))
        (fun idx => remSelfs[idx.val].count q) (cancel_st.count q) (List.finRange remSelfs.length)
        (top_finRange_filter_eq_length remSelfs.length i₀') ?_ ?_
      · intro idx _ hpf
        have hne : idx.val ≠ i₀.val := fun h => by have : idx = i₀' := Fin.ext h; simp [this] at hpf
        have hr : remSelfs[idx.val] = [] := by dsimp only [remSelfs]; simp [Fin.ext_iff, hne]
        simp [hr]
      · intro idx _ hpt
        have heqv : idx.val = i₀.val := congrArg Fin.val (decide_eq_true_iff.mp hpt)
        have hr : remSelfs[idx.val] = cancel_st := by dsimp only [remSelfs]; simp [Fin.ext_iff, heqv]
        rw [hr]
  | _, _, _, _, .extends h12 hp => by
    have ih := hp.to_top_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns h2m
    exact ih m_st need_st unem_st done_st dm cancel_st childWireIns (h12.trans h2m)
  | _, _, _, _, .mono_ext hsub hp => by
    have ih := hp.to_top_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    obtain ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hown, hper, hzf_disj, hsum⟩ :=
      ih m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
        hplan hcanc_disj hunf_idle hunem_nd (fun q hq => (hext_cov q hq).imp id (fun h => h.imp id (hsub q))) hcov hgrp
    exact ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hown,
      (fun i hi1 hi2 hi3 => let h := hper i hi1 hi2 hi3; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .mono_ext hsub h.2.2.2.2⟩),
      hzf_disj, hsum⟩
  | _, _, _, _, .mono_wireGroups hsub hp => by
    have ih := hp.to_top_aux
    intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
    obtain ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hown, hper, hzf_disj, hsum⟩ := by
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
    exact ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hown,
      (fun i hi1 hi2 hi3 => let h := hper i hi1 hi2 hi3; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .mono_wireGroups hsub h.2.2.2.2⟩),
      hzf_disj, hsum⟩
  | m, _, _, _, .compose_disjoint (t₁ := t₁) (t₂ := t₂) (ext₁ := ext₁) (ext₂ := ext₂) (ext := ext)
      (wg₁ := wg₁) (wg₂ := wg₂) hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    have ih1 := hp1.to_top_aux
    have ih2 := hp2.to_top_aux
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
        (by unfold BackTree.unfiredLeaves; simp [hd]), ?_, ?_, ?_,
        (fun q => by simpa using top_foldr_finRange_replicate_nil childWireIns.length q)⟩
      · intro owns _ b hb; unfold BackTree.partitionForChild; simp only [hd, ↓reduceIte]; exact Or.inr (Or.inl hb)
      · intro i _ _ _
        simp only [List.getElem_replicate]
        unfold BackTree.partitionForChild BackKeyTree.partitionNeedForChild
        simp only [hd, ↓reduceIte, BackDoneMask.pruneZero_isDone]
        have hp_pr : (((t₁.compose t₂).stripFiredPosts dm).pruneDoneZeroLeaves dm).Partitionable m_st ext (wg₁ ++ wg₂) :=
          (((.compose_disjoint hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 :
            (t₁.compose t₂).Partitionable m ext (wg₁ ++ wg₂)).stripFiredPosts dm).pruneDoneZeroLeaves dm).extends hext
        exact ⟨top_treePlan_stripFiredPosts dm hplan, (fun q => by simp), (fun q => by simp),
          (fun q hq _ => by rw [hcons.2.1] at hq; cases hq), hp_pr⟩
      · intro i j _ _ _; dsimp only; intro k hki
        unfold BackTree.partitionForChild BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves at hki
        simp only [BackDoneMask.pruneZero_isDone, hd, ↓reduceIte, BackTree.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hki
        cases hki
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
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
                have hm_none : m p.1 = none := top_none_of_extends hext (top_unemOut_flatten_none hc1 hm.2.1 hcons.1 hwf1 p hp_o1)
                have hw_1 : p.1 ∈ t₁.writtenKeys := top_allOutKeys_sub_writtenKeys
                  (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp_o1)
                    (BackTree.unemOut_count_le_allOutKeys hm.2.1 hcons.1 hwf1 p)))
                obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.2 hcons.2 hwf2 hp2_p p hp_n2
                exact htb21 b hb p.1 hkb hm_none hw_1
              have hedge1 : ∀ p ∈ edge₁, False := fun p hp => by
                have hp_o2 : p ∈ o₂.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hs2 p; omega))
                have hp_n1 : p ∈ n₁.flatten := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (by have := hn1_cnt p; omega))
                have hm_none : m p.1 = none := top_none_of_extends hext (top_unemOut_flatten_none hc2 hm.2.2 hcons.2 hwf2 p hp_o2)
                have hw_2 : p.1 ∈ t₂.writtenKeys := top_allOutKeys_sub_writtenKeys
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
              obtain ⟨owners₁, rem₁s, hlen_o1, hlen_r1, hsafe₁, hunf₁, hown₁, hper₁, hzf_disj₁, hsum₁⟩ :=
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
                      · have hm_none : m q.1 = none := top_none_of_extends hext (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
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
              obtain ⟨owners₂, rem₂s, hlen_o2, hlen_r2, hsafe₂, hunf₂, hown₂, hper₂, hzf_disj₂, hsum₂⟩ :=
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
                      · have hm_none : m q.1 = none := top_none_of_extends hext (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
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
                  have hin : u.inKeys ≠ [] := top_leaves_fired_or_in hc1 u (BackTree.unfiredLeaves_mem_leaves hu1) hfs
                  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil u.inKeys hin
                  exact hzf12 p.1 (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu1 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu2 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                | cons k _ =>
                  have hk : k ∈ u.firedSet := hfs ▸ .head _
                  have hm_none : m k = none := top_none_of_extends hext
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
              have hsafe1' := top_congr_owners (hlen_o1.trans hlen_o.symm) heq_o1 hsafe₁
              have hsafe2' := top_congr_owners (hlen_o2.trans hlen_o.symm) heq_o2 hsafe₂
              have hsafe : MultiPartitionSafe m_st owners (.compose false dl dr)
                  ((t₁.compose t₂).stripFiredPosts (.compose false dl dr)) (.compose n₁ n₂) (.compose o₁ o₂) := by
                unfold BackTree.stripFiredPosts MultiPartitionSafe
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hsafe1', hsafe2', ?_, ?_⟩
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hp1' := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  rcases top_comb_cross_bypass_clean hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi1)) b hb
                    with hd_b | ho_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp1']; exact Or.inr (Or.inl ho_b)
                  · rw [hp1']; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi2 : i < owners₂.length := by omega
                  have hp2' := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                  rcases top_comb_cross_bypass_clean hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi2)) b hb
                    with hd_b | ho_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp2']; exact Or.inr (Or.inl ho_b)
                  · rw [hp2']; exact Or.inr (Or.inr (Or.inr hw_b))
              have hchild1_eq : ∀ i (hi1 : i < owners₁.length) (hi : i < owners.length),
                  (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners[i] (dl.pruneZero t₁') =
                  (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners₁[i] (dl.pruneZero t₁') := fun i hi1 hi =>
                top_partitionForChild_congr _ _ (fun u hu => by
                  rw [t₁'.pruneDoneZeroLeaves_unfiredLeaves dl] at hu; exact (heq_o1 i hi1 hi u hu).symm)
              have hchild2_eq : ∀ i (hi2 : i < owners₂.length) (hi : i < owners.length),
                  (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners[i] (dr.pruneZero t₂') =
                  (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners₂[i] (dr.pruneZero t₂') := fun i hi2 hi =>
                top_partitionForChild_congr _ _ (fun u hu => by
                  rw [t₂'.pruneDoneZeroLeaves_unfiredLeaves dr] at hu; exact (heq_o2 i hi2 hi u hu).symm)
              refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, ?_, ?_, ?_, ?_, ?_⟩
              · intro u hu
                unfold BackTree.stripFiredPosts BackTree.unfiredLeaves at hu
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
                exact hu.elim (hunf₁ u) (hunf₂ u)
              · intro owns ho b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := by omega
                have hi2 : i < owners₂.length := by omega
                have hp1' := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                have hp2' := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                unfold BackTree.stripFiredPosts at hb ⊢
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                unfold BackTree.partitionForChild; simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
                rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
                · rcases top_comb_extra_ownedBypass (tB' := t₂') (dB := dr) (ownsB := owners[i]) hall (hown₁ _ (List.getElem_mem hi1) b h1) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inl ⟨hp1' ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp1']; exact hdisj k hk hm_k)
                · rcases top_comb_extra_ownedBypass (tB' := t₁') (dB := dl) (ownsB := owners[i]) hall (hown₂ _ (List.getElem_mem hi2) b h2) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inr ⟨hp2' ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp2']; exact (hdisj k hk hm_k).symm)
              · intro i hi1 hi2 hi3
                have hi_1 : i < owners₁.length := by omega
                have hi_r1 : i < rem₁s.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hi_r2 : i < rem₂s.length := by omega
                obtain ⟨hp1_i, hco1, hcn1, hcov1, hp_pr1⟩ := hper₁ i hi_1 hi_r1 hi3
                obtain ⟨hp2_i, hco2, hcn2, hcov2, hp_pr2⟩ := hper₂ i hi_2 hi_r2 hi3
                have ht1_eq := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ht2_eq := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have hn1_eq := top_partitionNeedForChild_congr n₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have hn2_eq := top_partitionNeedForChild_congr n₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have ho1_eq := top_partitionNeedForChild_congr o₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ho2_eq := top_partitionNeedForChild_congr o₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                dsimp only; unfold BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                  BackTree.partitionForChild BackKeyTree.partitionNeedForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                have hri : remSelfs[i] = rem₁s[i] ++ rem₂s[i] := by dsimp only [remSelfs]; simp
                rw [hri, ht1_eq, ht2_eq, hn1_eq, hn2_eq, ho1_eq, ho2_eq,
                  hchild1_eq i hi_1 hi1, hchild2_eq i hi_2 hi1]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · refine .compose_rlr (edge₁ := []) (edge₂ := []) hp1_i hp2_i
                    (fun q => by simp [List.count_append]) (fun q => by simpa using hco1 q)
                    (fun q => by simpa using hco2 q) (fun q => by simpa using hcn1 q)
                    (fun q => by simpa using hcn2 q) (fun p hp hp2n => ?_) (fun p hp hp1n => ?_)
                    (fun p hp1o hp2o => ?_) .nil
                  · simp only [List.append_nil] at hp
                    exact hni2 p (List.mem_append_left _ (top_mem_of_foldr_finRange_count_eq hi_r1 hp (hsum₁ p)))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inl rfl) hp2n)
                  · simp only [List.append_nil] at hp
                    exact hni1 p (List.mem_append_left _ (top_mem_of_foldr_finRange_count_eq hi_r2 hp (hsum₂ p)))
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
                · let c₁ := (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners₁[i] (dl.pruneZero t₁')
                  let c₂ := (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners₂[i] (dr.pruneZero t₂')
                  have hc1_st : t₁'.CleanWF := hc1.stripFiredPosts dl
                  have hc2_st : t₂'.CleanWF := hc2.stripFiredPosts dr
                  have hsubW₁ : ∀ k ∈ c₁.writtenKeys, k ∈ t₁.writtenKeys := fun k hk =>
                    (t₁.stripFiredPosts_keys dl).2.2.1 ▸ (t₁'.pruneDoneZeroLeaves_keys dl hc1_st).2.2.1 ▸
                      ((t₁'.pruneDoneZeroLeaves dl).partitionForChild_keys_sub owners₁[i] (dl.pruneZero t₁')).2.2 k hk
                  have hsubW₂ : ∀ k ∈ c₂.writtenKeys, k ∈ t₂.writtenKeys := fun k hk =>
                    (t₂.stripFiredPosts_keys dr).2.2.1 ▸ (t₂'.pruneDoneZeroLeaves_keys dr hc2_st).2.2.1 ▸
                      ((t₂'.pruneDoneZeroLeaves dr).partitionForChild_keys_sub owners₂[i] (dr.pruneZero t₂')).2.2 k hk
                  refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_pr1 hp_pr2
                  · intro k hk hm_k hw; exact hw12 k (hsubW₁ k hk) (top_none_of_extends hext hm_k) (hsubW₂ k hw)
                  · rw [BackTree.pruneDoneZeroLeaves_partitionForChild owners₁[i] t₁' dl,
                        BackTree.pruneDoneZeroLeaves_partitionForChild owners₂[i] t₂' dr]
                    exact top_pruneDoneZeroLeaves_cross_bypass_clean (hcA := hc1_st.partitionForChild owners₁[i] dl)
                      (hcB := hc2_st.partitionForChild owners₂[i] dr)
                      (top_comb_cross_bypass_clean hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi_1)))
                  · rw [BackTree.pruneDoneZeroLeaves_partitionForChild owners₁[i] t₁' dl,
                        BackTree.pruneDoneZeroLeaves_partitionForChild owners₂[i] t₂' dr]
                    exact top_pruneDoneZeroLeaves_cross_bypass_clean (hcA := hc2_st.partitionForChild owners₂[i] dr)
                      (hcB := hc1_st.partitionForChild owners₁[i] dl)
                      (top_comb_cross_bypass_clean hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi_2)))
                  · intro b hb k hk hm_k hw
                    have hb' := (t₂'.pruneDoneZeroLeaves dr).partitionForChild_treeBypasses_sub owners₂[i] (dr.pruneZero t₂') hb
                    rcases t₂'.pruneDoneZeroLeaves_treeBypasses_sub dr hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₂.stripFiredPosts_treeBypasses dr] at hb''
                      exact htb21 b hb'' k hk (top_none_of_extends hext hm_k) (hsubW₁ k hw)
                  · intro b hb k hk hm_k hw
                    have hb' := (t₁'.pruneDoneZeroLeaves dl).partitionForChild_treeBypasses_sub owners₁[i] (dl.pruneZero t₁') hb
                    rcases t₁'.pruneDoneZeroLeaves_treeBypasses_sub dl hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₁.stripFiredPosts_treeBypasses dl] at hb''
                      exact htb12 b hb'' k hk (top_none_of_extends hext hm_k) (hsubW₂ k hw)
                  · intro k hk1 hk2
                    obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                      BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[i] hm_st1 hk1
                    obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                      BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[i] hm_st2 hk2
                    exact hzf12 k
                      (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                      (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
                  · intro q hq hm_q ⟨b, hb, hk⟩
                    have hb' := (t₁'.pruneDoneZeroLeaves dl).partitionForChild_treeBypasses_sub owners₁[i] (dl.pruneZero t₁') hb
                    rcases t₁'.pruneDoneZeroLeaves_treeBypasses_sub dl hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₁.stripFiredPosts_treeBypasses dl] at hb''
                      exact hext1 q hq (top_none_of_extends hext hm_q) ⟨b, hb'', hk⟩
                  · intro q hq hm_q ⟨b, hb, hk⟩
                    have hb' := (t₂'.pruneDoneZeroLeaves dr).partitionForChild_treeBypasses_sub owners₂[i] (dr.pruneZero t₂') hb
                    rcases t₂'.pruneDoneZeroLeaves_treeBypasses_sub dr hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₂.stripFiredPosts_treeBypasses dr] at hb''
                      exact hext2 q hq (top_none_of_extends hext hm_q) ⟨b, hb'', hk⟩
              · intro i j hi hj hij
                have hi_1 : i < owners₁.length := by omega
                have hj_1 : j < owners₁.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hj_2 : j < owners₂.length := by omega
                dsimp only; unfold BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackTree.partitionForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                rw [hchild1_eq i hi_1 hi, hchild1_eq j hj_1 hj, hchild2_eq i hi_2 hi, hchild2_eq j hj_2 hj]
                simp only [BackTree.zeroFiredLeafInKeys, List.mem_append, not_or]
                intro k hk
                rcases hk with h1 | h2
                · refine ⟨hzf_disj₁ i j hi_1 hj_1 hij k h1, fun hk2 => ?_⟩
                  obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[i] hm_st1 h1
                  obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[j] hm_st2 hk2
                  exact hzf12 k
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
                · refine ⟨fun hk1 => ?_, hzf_disj₂ i j hi_2 hj_2 hij k h2⟩
                  obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[j] hm_st1 hk1
                  obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[i] hm_st2 h2
                  exact hzf12 k
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
              · intro q
                dsimp only [remSelfs]
                rw [top_foldr_finRange_zipWith_append q rem₁s rem₂s (hlen_r1.trans hlen_r2.symm),
                  hsum₁ q, hsum₂ q, hrem_cnt' q]
          | _ => exact False.elim hcons
        | _ => exact False.elim hcons
      | _ => exact False.elim hm.2
  | m, _, _, _, .seq_disjoint (t₁ := t₁) (t₂ := t₂) (ext₁ := ext₁) (ext₂ := ext₂) (ext := ext)
      (wg₁ := wg₁) (wg₂ := wg₂) hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 => by
    have ih1 := hp1.to_top_aux
    have ih2 := hp2.to_top_aux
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
        (by unfold BackTree.unfiredLeaves; simp [hd]), ?_, ?_, ?_,
        (fun q => by simpa using top_foldr_finRange_replicate_nil childWireIns.length q)⟩
      · intro owns _ b hb; unfold BackTree.partitionForChild; simp only [hd, ↓reduceIte]; exact Or.inr (Or.inl hb)
      · intro i _ _ _
        simp only [List.getElem_replicate]
        unfold BackTree.partitionForChild BackKeyTree.partitionNeedForChild
        simp only [hd, ↓reduceIte, BackDoneMask.pruneZero_isDone]
        have hp_pr : (((t₁.seq t₂).stripFiredPosts dm).pruneDoneZeroLeaves dm).Partitionable m_st ext (wg₁ ++ wg₂) :=
          (((.seq_disjoint hi12 hro12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 hp1 hp2 :
            (t₁.seq t₂).Partitionable m ext (wg₁ ++ wg₂)).stripFiredPosts dm).pruneDoneZeroLeaves dm).extends hext
        exact ⟨top_treePlan_stripFiredPosts dm hplan, (fun q => by simp), (fun q => by simp),
          (fun q hq _ => by rw [hcons.2.1] at hq; cases hq), hp_pr⟩
      · intro i j _ _ _; dsimp only; intro k hki
        unfold BackTree.partitionForChild BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves at hki
        simp only [BackDoneMask.pruneZero_isDone, hd, ↓reduceIte, BackTree.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hki
        cases hki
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
                have hm_none : m p.1 = none := top_none_of_extends hext (top_unemOut_flatten_none hc1 hm.2.1 hcons.1 hwf1 p hp_o1)
                have hw_1 : p.1 ∈ t₁.writtenKeys := top_allOutKeys_sub_writtenKeys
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
              obtain ⟨owners₁, rem₁s, hlen_o1, hlen_r1, hsafe₁, hunf₁, hown₁, hper₁, hzf_disj₁, hsum₁⟩ :=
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
                      · have hm_none : m q.1 = none := top_none_of_extends hext (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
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
              obtain ⟨owners₂, rem₂s, hlen_o2, hlen_r2, hsafe₂, hunf₂, hown₂, hper₂, hzf_disj₂, hsum₂⟩ :=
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
                      · have hm_none : m q.1 = none := top_none_of_extends hext (by cases hm_q : m_st q.1 <;> simp [hm_q] at hms ⊢)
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
                  have hin : u.inKeys ≠ [] := top_leaves_fired_or_in hc1 u (BackTree.unfiredLeaves_mem_leaves hu1) hfs
                  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil u.inKeys hin
                  exact hzf12 p.1 (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu1 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys hu2 hfs p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
                | cons k _ =>
                  have hk : k ∈ u.firedSet := hfs ▸ .head _
                  have hm_none : m k = none := top_none_of_extends hext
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
              have hsafe1' := top_congr_owners (hlen_o1.trans hlen_o.symm) heq_o1 hsafe₁
              have hsafe2' := top_congr_owners (hlen_o2.trans hlen_o.symm) heq_o2 hsafe₂
              have hsafe : MultiPartitionSafe m_st owners (.seq false dl dr)
                  ((t₁.seq t₂).stripFiredPosts (.seq false dl dr)) (.seq n₁ n₂) (.seq o₁ o₂) := by
                unfold BackTree.stripFiredPosts MultiPartitionSafe
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hsafe1', hsafe2', ?_, ?_, ?_⟩
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hp1' := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  rcases top_comb_cross_bypass_clean hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi1)) b hb
                    with hd_b | ho_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp1']; exact Or.inr (Or.inl ho_b)
                  · rw [hp1']; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho b hb
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi2 : i < owners₂.length := by omega
                  have hp2' := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                  rcases top_comb_cross_bypass_clean hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi2)) b hb
                    with hd_b | ho_b | hw_b
                  · exact Or.inl hd_b
                  · rw [hp2']; exact Or.inr (Or.inl ho_b)
                  · rw [hp2']; exact Or.inr (Or.inr (Or.inr hw_b))
                · intro owns ho
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                  have hi1 : i < owners₁.length := by omega
                  have hi2 : i < owners₂.length := by omega
                  have hp1' := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  have hp2' := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                  have hn1' := top_partitionNeedForChild_congr n₁ dl t₁' (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                  have hw_o2 : ∀ q ∈ (t₂'.partitionForChild owners[i] dr).allOutKeys,
                      q ∈ t₂.allOutKeys ∨ q ∈ t₂.removedOutPairs := fun q hq => by
                    rw [← t₂.stripFiredPosts_removedOutPairs dr, ← (t₂.stripFiredPosts_keys dr).2.2.2.1]
                    exact t₂'.partitionForChild_allOutKeys_sub_or_removedOutPairs owners[i] hq
                  refine ⟨fun p hp q hq => ?_, fun k hk hq => ?_⟩
                  · rw [hn1'] at hp
                    have hp_n1 := BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi1) hm_st1 hcons_st1 hsafe₁ (.inl rfl) hp
                    rcases hw_o2 q hq with hq_ao | hq_ro
                    · exact hwf.2.2.2.2.1 p hp_n1 q hq_ao
                    · obtain ⟨b, hb, hkb⟩ := BackTree.need_mem_treeBypasses_idleInKeys hm.2.1 hcons.1 hwf1 hp1_p p hp_n1
                      exact fun heq => hro12 b hb q.1 (heq ▸ hkb) (List.mem_map.mpr ⟨q, hq_ro, rfl⟩)
                  · have hk1 := (t₁.stripFiredPosts_keys dl).2.1 ▸ (t₁'.partitionForChild_keys_sub owners[i] dl).2.1 k hk
                    rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
                    rcases hw_o2 q hq with hq_ao | hq_ro
                    · exact hwf.2.2.2.2.2.1 q.1 hk1 (List.mem_map.mpr ⟨q, hq_ao, rfl⟩)
                    · exact hi12 q.1 hk1 (BackTree.removedOutPairs_fst_sub_writtenKeys hq_ro)
              have hchild1_eq : ∀ i (hi1 : i < owners₁.length) (hi : i < owners.length),
                  (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners[i] (dl.pruneZero t₁') =
                  (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners₁[i] (dl.pruneZero t₁') := fun i hi1 hi =>
                top_partitionForChild_congr _ _ (fun u hu => by
                  rw [t₁'.pruneDoneZeroLeaves_unfiredLeaves dl] at hu; exact (heq_o1 i hi1 hi u hu).symm)
              have hchild2_eq : ∀ i (hi2 : i < owners₂.length) (hi : i < owners.length),
                  (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners[i] (dr.pruneZero t₂') =
                  (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners₂[i] (dr.pruneZero t₂') := fun i hi2 hi =>
                top_partitionForChild_congr _ _ (fun u hu => by
                  rw [t₂'.pruneDoneZeroLeaves_unfiredLeaves dr] at hu; exact (heq_o2 i hi2 hi u hu).symm)
              refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, ?_, ?_, ?_, ?_, ?_⟩
              · intro u hu
                unfold BackTree.stripFiredPosts BackTree.unfiredLeaves at hu
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hu
                exact hu.elim (hunf₁ u) (hunf₂ u)
              · intro owns ho b hb
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
                have hi1 : i < owners₁.length := by omega
                have hi2 : i < owners₂.length := by omega
                have hp1' := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi1 hi u hu).symm)
                have hp2' := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi2 hi u hu).symm)
                unfold BackTree.stripFiredPosts at hb ⊢
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb ⊢
                unfold BackTree.partitionForChild; simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
                rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
                · rcases top_comb_extra_ownedBypass (tB' := t₂') (dB := dr) (ownsB := owners[i]) hall (hown₁ _ (List.getElem_mem hi1) b h1) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inl ⟨hp1' ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp1']; exact hdisj k hk hm_k)
                · rcases top_comb_extra_ownedBypass (tB' := t₁') (dB := dl) (ownsB := owners[i]) hall (hown₂ _ (List.getElem_mem hi2) b h2) with
                    hdone | ⟨hmem, hallp⟩ | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inl (Or.inr ⟨hp2' ▸ hmem, hallp⟩))
                  · exact Or.inr (Or.inr fun k hk hm_k => by
                      simp only [BackTree.writtenKeys, List.mem_append, not_or]
                      rw [hp2']; exact (hdisj k hk hm_k).symm)
              · intro i hi1 hi2 hi3
                have hi_1 : i < owners₁.length := by omega
                have hi_r1 : i < rem₁s.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hi_r2 : i < rem₂s.length := by omega
                obtain ⟨hp1_i, hco1, hcn1, hcov1, hp_pr1⟩ := hper₁ i hi_1 hi_r1 hi3
                obtain ⟨hp2_i, hco2, hcn2, hcov2, hp_pr2⟩ := hper₂ i hi_2 hi_r2 hi3
                have ht1_eq := top_partitionForChild_congr t₁' dl (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ht2_eq := top_partitionForChild_congr t₂' dr (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have hn1_eq := top_partitionNeedForChild_congr n₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have hn2_eq := top_partitionNeedForChild_congr n₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                have ho1_eq := top_partitionNeedForChild_congr o₁ dl t₁' (fun u hu => (heq_o1 i hi_1 hi1 u hu).symm)
                have ho2_eq := top_partitionNeedForChild_congr o₂ dr t₂' (fun u hu => (heq_o2 i hi_2 hi1 u hu).symm)
                dsimp only; unfold BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                  BackTree.partitionForChild BackKeyTree.partitionNeedForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                have hri : remSelfs[i] = rem₁s[i] ++ rem₂s[i] := by dsimp only [remSelfs]; simp
                rw [hri, ht1_eq, ht2_eq, hn1_eq, hn2_eq, ho1_eq, ho2_eq,
                  hchild1_eq i hi_1 hi1, hchild2_eq i hi_2 hi1]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · refine .seq (edge₂ := []) hp1_i hp2_i
                    (fun q => by simp [List.count_append]) (fun q => by simpa using hco1 q)
                    (fun q => by simpa using hco2 q) (fun q => by simpa using hcn1 q)
                    (fun q => by simpa using hcn2 q) (fun p hp hp2n => ?_) (fun p hp hp1n => ?_)
                    (fun p hp1o hp2o => ?_)
                  · exact hni2 p (top_mem_of_foldr_finRange_count_eq hi_r1 hp (hsum₁ p))
                      (BackKeyTree.partitionNeedForChild_mem_of_safe (List.getElem_mem hi_2) hm_st2 hcons_st2 hsafe₂ (.inl rfl) hp2n)
                  · simp only [List.append_nil] at hp
                    exact hni1 p (List.mem_append_left _ (top_mem_of_foldr_finRange_count_eq hi_r2 hp (hsum₂ p)))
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
                · let c₁ := (t₁'.pruneDoneZeroLeaves dl).partitionForChild owners₁[i] (dl.pruneZero t₁')
                  let c₂ := (t₂'.pruneDoneZeroLeaves dr).partitionForChild owners₂[i] (dr.pruneZero t₂')
                  have hc1_st : t₁'.CleanWF := hc1.stripFiredPosts dl
                  have hc2_st : t₂'.CleanWF := hc2.stripFiredPosts dr
                  have hsubI₁ : ∀ k ∈ c₁.internalKeys, k ∈ t₁.internalKeys := fun k hk =>
                    (t₁.stripFiredPosts_keys dl).2.1 ▸ (t₁'.pruneDoneZeroLeaves_keys dl hc1_st).2.1 ▸
                      ((t₁'.pruneDoneZeroLeaves dl).partitionForChild_keys_sub owners₁[i] (dl.pruneZero t₁')).2.1 k hk
                  have hsubW₁ : ∀ k ∈ c₁.writtenKeys, k ∈ t₁.writtenKeys := fun k hk =>
                    (t₁.stripFiredPosts_keys dl).2.2.1 ▸ (t₁'.pruneDoneZeroLeaves_keys dl hc1_st).2.2.1 ▸
                      ((t₁'.pruneDoneZeroLeaves dl).partitionForChild_keys_sub owners₁[i] (dl.pruneZero t₁')).2.2 k hk
                  have hsubW₂ : ∀ k ∈ c₂.writtenKeys, k ∈ t₂.writtenKeys := fun k hk =>
                    (t₂.stripFiredPosts_keys dr).2.2.1 ▸ (t₂'.pruneDoneZeroLeaves_keys dr hc2_st).2.2.1 ▸
                      ((t₂'.pruneDoneZeroLeaves dr).partitionForChild_keys_sub owners₂[i] (dr.pruneZero t₂')).2.2 k hk
                  refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp_pr1 hp_pr2
                  · intro k hk hw; exact hi12 k (hsubI₁ k hk) (hsubW₂ k hw)
                  · intro b hb k hk hro
                    have hb' := (t₁'.pruneDoneZeroLeaves dl).partitionForChild_treeBypasses_sub owners₁[i] (dl.pruneZero t₁') hb
                    rcases t₁'.pruneDoneZeroLeaves_treeBypasses_sub dl hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₁.stripFiredPosts_treeBypasses dl] at hb''
                      rw [List.mem_map] at hro; rcases hro with ⟨q, hq, rfl⟩
                      have hq' := (t₂'.pruneDoneZeroLeaves dr).partitionForChild_removedOutPairs_sub owners₂[i] (dr.pruneZero t₂') hq
                      rw [(t₂'.pruneDoneZeroLeaves_keys dr hc2_st).2.2.2.2.2.2.2.1,
                        t₂.stripFiredPosts_removedOutPairs dr] at hq'
                      exact hro12 b hb'' q.1 hk (List.mem_map.mpr ⟨q, hq', rfl⟩)
                  · intro k hk hm_k hw; exact hw12 k (hsubW₁ k hk) (top_none_of_extends hext hm_k) (hsubW₂ k hw)
                  · rw [BackTree.pruneDoneZeroLeaves_partitionForChild owners₁[i] t₁' dl,
                        BackTree.pruneDoneZeroLeaves_partitionForChild owners₂[i] t₂' dr]
                    exact top_pruneDoneZeroLeaves_cross_bypass_clean (hcA := hc1_st.partitionForChild owners₁[i] dl)
                      (hcB := hc2_st.partitionForChild owners₂[i] dr)
                      (top_comb_cross_bypass_clean hext hw12 hb21 htb21 (hown₁ _ (List.getElem_mem hi_1)))
                  · rw [BackTree.pruneDoneZeroLeaves_partitionForChild owners₁[i] t₁' dl,
                        BackTree.pruneDoneZeroLeaves_partitionForChild owners₂[i] t₂' dr]
                    exact top_pruneDoneZeroLeaves_cross_bypass_clean (hcA := hc2_st.partitionForChild owners₂[i] dr)
                      (hcB := hc1_st.partitionForChild owners₁[i] dl)
                      (top_comb_cross_bypass_clean hext hw21 hb12 htb12 (hown₂ _ (List.getElem_mem hi_2)))
                  · intro b hb k hk hm_k hw
                    have hb' := (t₂'.pruneDoneZeroLeaves dr).partitionForChild_treeBypasses_sub owners₂[i] (dr.pruneZero t₂') hb
                    rcases t₂'.pruneDoneZeroLeaves_treeBypasses_sub dr hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₂.stripFiredPosts_treeBypasses dr] at hb''
                      exact htb21 b hb'' k hk (top_none_of_extends hext hm_k) (hsubW₁ k hw)
                  · intro b hb k hk hm_k hw
                    have hb' := (t₁'.pruneDoneZeroLeaves dl).partitionForChild_treeBypasses_sub owners₁[i] (dl.pruneZero t₁') hb
                    rcases t₁'.pruneDoneZeroLeaves_treeBypasses_sub dl hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₁.stripFiredPosts_treeBypasses dl] at hb''
                      exact htb12 b hb'' k hk (top_none_of_extends hext hm_k) (hsubW₂ k hw)
                  · intro k hk1 hk2
                    obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                      BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[i] hm_st1 hk1
                    obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                      BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[i] hm_st2 hk2
                    exact hzf12 k
                      (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                      (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
                  · intro q hq hm_q ⟨b, hb, hk⟩
                    have hb' := (t₁'.pruneDoneZeroLeaves dl).partitionForChild_treeBypasses_sub owners₁[i] (dl.pruneZero t₁') hb
                    rcases t₁'.pruneDoneZeroLeaves_treeBypasses_sub dl hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₁.stripFiredPosts_treeBypasses dl] at hb''
                      exact hext1 q hq (top_none_of_extends hext hm_q) ⟨b, hb'', hk⟩
                  · intro q hq hm_q ⟨b, hb, hk⟩
                    have hb' := (t₂'.pruneDoneZeroLeaves dr).partitionForChild_treeBypasses_sub owners₂[i] (dr.pruneZero t₂') hb
                    rcases t₂'.pruneDoneZeroLeaves_treeBypasses_sub dr hb' with hnil | hb''
                    · rw [hnil] at hk; cases hk
                    · rw [t₂.stripFiredPosts_treeBypasses dr] at hb''
                      exact hext2 q hq (top_none_of_extends hext hm_q) ⟨b, hb'', hk⟩
              · intro i j hi hj hij
                have hi_1 : i < owners₁.length := by omega
                have hj_1 : j < owners₁.length := by omega
                have hi_2 : i < owners₂.length := by omega
                have hj_2 : j < owners₂.length := by omega
                dsimp only; unfold BackTree.stripFiredPosts BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackTree.partitionForChild
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
                rw [hchild1_eq i hi_1 hi, hchild1_eq j hj_1 hj, hchild2_eq i hi_2 hi, hchild2_eq j hj_2 hj]
                simp only [BackTree.zeroFiredLeafInKeys, List.mem_append, not_or]
                intro k hk
                rcases hk with h1 | h2
                · refine ⟨hzf_disj₁ i j hi_1 hj_1 hij k h1, fun hk2 => ?_⟩
                  obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[i] hm_st1 h1
                  obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[j] hm_st2 hk2
                  exact hzf12 k
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
                · refine ⟨fun hk1 => ?_, hzf_disj₂ i j hi_2 hj_2 hij k h2⟩
                  obtain ⟨u₁, hu1, _, hfs1, hku1⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₁[j] hm_st1 hk1
                  obtain ⟨u₂, hu2, _, hfs2, hku2⟩ :=
                    BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owners₂[i] hm_st2 h2
                  exact hzf12 k
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₁.unfiredLeaves_stripFiredPosts dl] using hu1) hfs1 k hku1)
                    (BackTree.unfiredLeaves_mem_zeroFiredLeafInKeys (by simpa only [t₂.unfiredLeaves_stripFiredPosts dr] using hu2) hfs2 k hku2)
              · intro q
                dsimp only [remSelfs]
                rw [top_foldr_finRange_zipWith_append q rem₁s rem₂s (hlen_r1.trans hlen_r2.symm),
                  hsum₁ q, hsum₂ q, hrem_cnt' q]
          | _ => exact False.elim hcons
        | _ => exact False.elim hcons
      | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Enhanced `Partitionable.to_spec` additionally guaranteeing per-child post-pruning
    `Partitionable` and pairwise-disjoint `zeroFiredLeafInKeys`. -/
theorem BackTree.Partitionable.to_spec_children {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hp : t.Partitionable m extScope wireGroups)
    {m_st : SlotValMap ctx} {need_st unem_st : BackKeyTree} {done_st : Bool}
    {dm : BackDoneMask} {cancel_st : List (BackSlotKey × SymTy)}
    {childWireIns : List (List (BackSlotKey × SymTy))}
    (hext : SlotMapExtends m m_st)
    (hcw_ne : childWireIns ≠ [])
    (hzero : SlotMapAllFired m_st t.zeroInFiredKeys)
    (hne_pre : t.NoEmptyUnconvPre need_st)
    (hm : dm.Matches t done_st)
    (hcons : dm.ConsistentWith m_st t need_st unem_st)
    (hwf : dm.WellFormedRun m_st t need_st unem_st)
    (hplan : BackTreePlan t cancel_st need_st unem_st)
    (hcanc_disj : SlotMapDisjoint m_st (cancel_st.map Prod.fst))
    (hunf_idle : dm.UnfiredIdleAt m_st t need_st)
    (hunem_nd : (unem_st.flatten.map Prod.fst).Nodup)
    (hext_cov : ∀ q ∈ need_st.flatten, (m_st q.1).isSome = true ∨ q ∈ cancel_st ∨ q ∈ extScope)
    (hcov : ∀ q ∈ need_st.flatten, (m_st q.1).isSome = true ∨ q ∈ cancel_st ∨ ∃ wi ∈ childWireIns, q ∈ wi)
    (hgrp : ∀ g ∈ wireGroups, ∃ wi ∈ childWireIns,
      ∀ q ∈ g, q ∈ need_st.flatten → m_st q.1 = none → q ∉ cancel_st → q ∈ wi) :
    ∃ (owners : List (BackLeaf ctx GF → Bool)) (remSelfs : List (List (BackSlotKey × SymTy))),
      owners.length = childWireIns.length ∧
      remSelfs.length = childWireIns.length ∧
      MultiPartitionSafe m_st owners dm (t.stripFiredPosts dm) need_st unem_st ∧
      (∀ u ∈ (t.stripFiredPosts dm).unfiredLeaves dm, u.inKeys ≠ [] ∨ u.firedSet = []) ∧
      (∀ (i : Nat) (hi1 : i < owners.length) (hi2 : i < remSelfs.length) (hi3 : i < childWireIns.length),
        let t_i := (t.stripFiredPosts dm).partitionForChild owners[i] dm
        let n_i := need_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
        let o_i := unem_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
        let t_i_pr := ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm).partitionForChild owners[i]
          (dm.pruneZero (t.stripFiredPosts dm))
        BackTreePlan t_i remSelfs[i] n_i o_i ∧
        (∀ q, remSelfs[i].count q ≤ o_i.flatten.count q) ∧
        (∀ q, remSelfs[i].count q ≤ n_i.flatten.count q) ∧
        (∀ q ∈ n_i.flatten, m_st q.1 = none → q ∈ remSelfs[i] ∨ q ∈ childWireIns[i]) ∧
        t_i_pr.Partitionable m_st extScope wireGroups) ∧
      (∀ i j (hi : i < owners.length) (hj : j < owners.length), i ≠ j →
        let t_pr := (t.stripFiredPosts dm).pruneDoneZeroLeaves dm
        let dm_pr := dm.pruneZero (t.stripFiredPosts dm)
        ∀ k ∈ (t_pr.partitionForChild owners[i] dm_pr).zeroFiredLeafInKeys,
          k ∉ (t_pr.partitionForChild owners[j] dm_pr).zeroFiredLeafInKeys) ∧
      (∀ q, (List.finRange remSelfs.length).foldr (fun idx acc => remSelfs[idx.val].count q + acc) 0 =
        cancel_st.count q) := by
  obtain ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, _, hper, hzf, hsum⟩ :=
    hp.to_top_aux m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
      hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  exact ⟨owners, remSelfs, hlo, hlr, hsafe, hunf, hper, hzf, hsum⟩

/-- Top-level compositional + pruned Iris multi-child partition theorem built from
    `t.Partitionable m extScope wireGroups`, returning post-pruning children with preserved
    `fn`, `CleanWF`, pairwise-disjoint `zeroFiredLeafInKeys`, `Partitionable`, and `BackTreePlan`. -/
theorem BackTree_partition_of_partitionable
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (t : BackTree ctx GF)
    (extScope : List (BackSlotKey × SymTy)) (wireGroups : List (List (BackSlotKey × SymTy)))
    (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
    (cancel remPairs : List (BackSlotKey × SymTy)) (childWireIns : List (List (BackSlotKey × SymTy)))
    (hp : t.Partitionable m extScope wireGroups)
    (hcw_ne : childWireIns ≠ [])
    (hzero : SlotMapAllFired m t.zeroInFiredKeys)
    (hne_pre : t.NoEmptyUnconvPre need)
    (hplan : BackTreePlan t cancel need unemOut)
    (hcanc_disj : SlotMapDisjoint m (cancel.map Prod.fst))
    (hunf_rem : t.UnfiredHasRem m remPairs need unemOut)
    (hrem_disj : SlotMapDisjoint m (remPairs.map Prod.fst))
    (hunem_nd : (unemOut.flatten.map Prod.fst).Nodup)
    (hext_cov : ∀ q ∈ need.flatten, (m q.1).isSome = true ∨ q ∈ cancel ∨ q ∈ extScope)
    (hcov : ∀ q ∈ need.flatten, (m q.1).isSome = true ∨ q ∈ cancel ∨ ∃ wi ∈ childWireIns, q ∈ wi)
    (hgrp : ∀ g ∈ wireGroups, ∃ wi ∈ childWireIns,
      ∀ q ∈ g, q ∈ need.flatten → m q.1 = none → q ∉ cancel → q ∈ wi) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ∃ (dm : BackDoneMask) (owners : List (BackLeaf ctx GF → Bool))
        (remSelfs : List (List (BackSlotKey × SymTy))),
        let t_st := t.stripFiredPosts dm
        let t_pr := t_st.pruneDoneZeroLeaves dm
        let dm_pr := dm.pruneZero t_st
        let n_pr := need.pruneZero dm t_st
        let o_pr := unemOut.pruneZero dm t_st
        iprop(⌜owners.length = childWireIns.length ∧
          remSelfs.length = childWireIns.length ∧
          dm.Matches t done ∧
          dm.ConsistentWith m t need unemOut ∧
          dm.WellFormedRun m t need unemOut ∧
          dm_pr.Matches t_pr done ∧
          dm_pr.ConsistentWith m t_pr n_pr o_pr ∧
          MultiPartitionSafe m owners dm_pr t_pr n_pr o_pr ∧
          (∀ u ∈ t_pr.unfiredLeaves dm_pr, u.inKeys ≠ [] ∨ u.firedSet = []) ∧
          (∀ (i : Nat) (hi1 : i < owners.length) (hi2 : i < remSelfs.length) (hi3 : i < childWireIns.length),
            let t_i := t_pr.partitionForChild owners[i] dm_pr
            let n_i := n_pr.partitionNeedForChild owners[i] dm_pr t_pr
            let o_i := o_pr.partitionNeedForChild owners[i] dm_pr t_pr
            t_i.fn = t.fn ∧
            t_i.CleanWF ∧
            t_i.Partitionable m extScope wireGroups ∧
            BackTreePlan t_i remSelfs[i] n_i o_i ∧
            (∀ q, remSelfs[i].count q ≤ o_i.flatten.count q) ∧
            (∀ q, remSelfs[i].count q ≤ n_i.flatten.count q) ∧
            (∀ q ∈ n_i.flatten, m q.1 = none → q ∈ remSelfs[i] ∨ q ∈ childWireIns[i])) ∧
          (∀ i j (hi : i < owners.length) (hj : j < owners.length), i ≠ j →
            ∀ k ∈ (t_pr.partitionForChild owners[i] dm_pr).zeroFiredLeafInKeys,
              k ∉ (t_pr.partitionForChild owners[j] dm_pr).zeroFiredLeafInKeys) ∧
          (∀ q, (List.finRange remSelfs.length).foldr (fun idx acc => remSelfs[idx.val].count q + acc) 0 =
            cancel.count q)⌝ ∗
        t.stage1Post dm ∗
        [∗list] owns ∈ owners,
          BackTreeRun env ctx bridge L γt slotRes MSpecs m
            (t_pr.partitionForChild owns dm_pr)
            (n_pr.partitionNeedForChild owns dm_pr t_pr)
            (o_pr.partitionNeedForChild owns dm_pr t_pr) done) := by
  refine (BackTreeRun_stripFiredPosts_mask env ctx bridge L γt slotRes MSpecs t m need unemOut done).trans ?_
  iintro ⟨%dm, %hm, Hstage, Hmask⟩
  icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask with ⟨%hcons_st, Hmask1⟩
  icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask1 with ⟨%hwf_st, Hmask2⟩
  icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask2 with ⟨%hdshape_st, Hmask'⟩
  have hcons : dm.ConsistentWith m t need unemOut :=
    (BackDoneMask.ConsistentWith.stripFiredPosts m dm t need unemOut).mp hcons_st
  have hwf : dm.WellFormedRun m t need unemOut :=
    (BackDoneMask.WellFormedRun.stripFiredPosts m dm t need unemOut).mp hwf_st
  have hm_st : dm.Matches (t.stripFiredPosts dm) done := BackDoneMask.Matches.stripFiredPosts hm
  have hclean_st : (t.stripFiredPosts dm).CleanWF := hp.cleanWF.stripFiredPosts dm
  have hunf_idle : dm.UnfiredIdleAt m t need :=
    BackDoneMask.UnfiredIdleAt.of_unfiredHasRem hunf_rem hrem_disj hm hcons hwf
  obtain ⟨owners, remSelfs, hlen_o, hlen_r, hsafe_st, hunf_st, hper, hzf_disj, hsum⟩ :=
    hp.to_spec_children (SlotMapExtends.refl m)
      hcw_ne hzero hne_pre hm hcons hwf hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  have hm_pr : (dm.pruneZero (t.stripFiredPosts dm)).Matches ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm) done :=
    BackDoneMask.Matches.pruneDoneZeroLeaves hm_st
  have hcons_pr : (dm.pruneZero (t.stripFiredPosts dm)).ConsistentWith m
      ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm)
      (need.pruneZero dm (t.stripFiredPosts dm)) (unemOut.pruneZero dm (t.stripFiredPosts dm)) :=
    BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hclean_st hm_st hcons_st
  have hsafe_pr : MultiPartitionSafe m owners (dm.pruneZero (t.stripFiredPosts dm))
      ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm)
      (need.pruneZero dm (t.stripFiredPosts dm)) (unemOut.pruneZero dm (t.stripFiredPosts dm)) :=
    hsafe_st.pruneDoneZeroLeaves hclean_st hm_st hcons_st
  have hclean_pr : ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm).CleanWF :=
    hclean_st.pruneDoneZeroLeaves dm
  have hstrip_pr : (dm.pruneZero (t.stripFiredPosts dm)).HasStrippedDonePosts
      ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm) :=
    BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves (t.stripFiredPosts_hasStrippedDonePosts dm)
  iexists dm, owners, remSelfs
  isplitr
  · ipureintro
    refine ⟨hlen_o, hlen_r, hm, hcons, hwf, hm_pr, hcons_pr, hsafe_pr, ?_, ?_, hzf_disj, hsum⟩
    · simpa only [(t.stripFiredPosts dm).pruneDoneZeroLeaves_unfiredLeaves dm] using hunf_st
    · intro i hi1 hi2 hi3
      obtain ⟨hp_unpr, hco_unpr, hcn_unpr, hcov_unpr, hp_pr⟩ := hper i hi1 hi2 hi3
      let t_st := t.stripFiredPosts dm
      let t_pr := t_st.pruneDoneZeroLeaves dm
      let dm_pr := dm.pruneZero t_st
      let t_i_unpr := t_st.partitionForChild owners[i] dm
      let n_i_unpr := need.partitionNeedForChild owners[i] dm t_st
      let o_i_unpr := unemOut.partitionNeedForChild owners[i] dm t_st
      let t_i := t_pr.partitionForChild owners[i] dm_pr
      let n_i := (need.pruneZero dm t_st).partitionNeedForChild owners[i] dm_pr t_pr
      let o_i := (unemOut.pruneZero dm t_st).partitionNeedForChild owners[i] dm_pr t_pr
      have hfn_i : t_i.fn = t.fn := by
        rw [BackTree.partitionForChild_fn, BackTree.pruneDoneZeroLeaves_fn, BackTree.stripFiredPosts_fn]
      have hc_i : t_i.CleanWF := hclean_pr.partitionForChild owners[i] dm_pr
      have hm_i : (t_st.partitionMask owners[i] dm).Matches t_i_unpr (t_st.partitionMask owners[i] dm).isDone :=
        top_partitionMask_matches owners[i] hm_st
      have hcons_i : (t_st.partitionMask owners[i] dm).ConsistentWith m t_i_unpr n_i_unpr o_i_unpr :=
        top_partitionNeedForChild_consistentWith (List.getElem_mem hi1) hm_st hcons_st hsafe_st
      have heqv_n : BackKeyTree.ZeroLeafEqv false
          (n_i_unpr.pruneZero (t_st.partitionMask owners[i] dm) t_i_unpr) n_i :=
        BackKeyTree.pruneZero_partitionNeedForChild_need (List.getElem_mem hi1) hclean_st hm_st hcons_st hsafe_st
      have heqv_o : BackKeyTree.ZeroLeafEqv true
          (o_i_unpr.pruneZero (t_st.partitionMask owners[i] dm) t_i_unpr) o_i :=
        BackKeyTree.pruneZero_partitionNeedForChild_out (List.getElem_mem hi1) hclean_st hm_st hcons_st hsafe_st
      have hn_fl : n_i.flatten = n_i_unpr.flatten :=
        heqv_n.flatten_eq.symm.trans (BackKeyTree.pruneZero_partitionNeedForChild_flatten owners[i] hm_st hcons_st (.inl rfl))
      have ho_fl : o_i.flatten = o_i_unpr.flatten :=
        heqv_o.flatten_eq.symm.trans (BackKeyTree.pruneZero_partitionNeedForChild_flatten owners[i] hm_st hcons_st (.inr rfl))
      refine ⟨hfn_i, hc_i, hp_pr, ?_, (fun q => by rw [ho_fl]; exact hco_unpr q),
        (fun q => by rw [hn_fl]; exact hcn_unpr q), fun q hq hqm => by rw [hn_fl] at hq; exact hcov_unpr q hq hqm⟩
      · have hp_mid := BackTreePlan.pruneDoneZeroLeaves hm_i hcons_i (BackDoneMask.DoneNeedShape.partitionForChild owners[i] hm_st hcons_st hdshape_st) hp_unpr
        rw [← t_st.pruneDoneZeroLeaves_partitionForChild owners[i] dm] at hp_mid
        exact BackTreePlan.of_zeroLeafEqv n_i o_i heqv_n heqv_o hp_mid
  isplitl [Hstage]; · iexact Hstage
  icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hclean_st hm_st) $$ Hmask' with Hmask_pr
  iapply (BackTreeRun_partition_multiChild env ctx bridge L γt slotRes MSpecs
    ((t.stripFiredPosts dm).pruneDoneZeroLeaves dm) m
    (need.pruneZero dm (t.stripFiredPosts dm)) (unemOut.pruneZero dm (t.stripFiredPosts dm))
    done (dm.pruneZero (t.stripFiredPosts dm)) owners hm_pr hcons_pr hsafe_pr hstrip_pr)
  iexact Hmask_pr

end TopPartitionSection

end Aeneas.IrisWP
