/-
  Stage-3A Multi-Child `BackTree` Partition Specification & Structural Combinators
  (`Aeneas.IrisWP.OwnStateAbsPartitionSpec`, Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateAbsPartition`:
  - **Section 1 (`BackDoneMask.WellFormedRun`, Zero-Input Elimination, & `BackTree.CleanWF`)**:
      Pure structural invariant `BackDoneMask.WellFormedRun`, `WellFormedRun.scopedNeedPres`,
      `WellFormedRun.stripFiredPosts`, `BackTreeMaskRun.wellFormedRun`,
      `BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil`, `BackLeaf.sigKeys`,
      `BackTree.zeroFiredLeafInKeys`, `BackTree.CleanWF`, and `partitionForChild_false_writtenKeys_isSome`.
  - **Section 2 (`BackTreePartitionSpec` & `BackTree_partition_of_spec`)**:
      Pure multi-child partitionability contract `BackTreePartitionSpec` and top-level
      `BackTree_partition_of_spec` combining `BackTreeRun_stripFiredPosts_mask`,
      `WellFormedRun`, `ConsistentWith`, and `BackTreeRun_partition_multiChild`.
  - **Section 3 (`BackTreePartitionSpec` Base & Structural Combinators)**:
      `BackTreePartitionSpec.extends`, `BackTreePartitionSpec.mono_ext`,
      `BackTreePartitionSpec.mono_wireGroups`, `BackTreePartitionSpec_of_cleanSingle`,
      `BackTreePartitionSpec_bypass`, and `BackTreePartitionSpec_leaf`.
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartition

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section AbsPartitionSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 1: `BackDoneMask.WellFormedRun` & Zero-Input Fired-Leaf Elimination -/

section WellFormedAndZeroIn

variable {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Pure structural invariants extracted from `BackTreeMaskRun`, retaining only
    key/pair/count/`DoneAt` propositions so it transports cleanly along `BackSlotPerm`
    without carrier existential types. -/
def BackDoneMask.WellFormedRun {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) :
    BackDoneMask → BackTree ctx GF → BackKeyTree → BackKeyTree → Prop
  | dm, t, need, unemOut =>
    if dm.isDone then
      SlotMapAllFired m t.doneFiredKeys ∧ SlotMapOverwritten m t.postOldOutPairs
    else
      match dm, t, need, unemOut with
      | .leaf false, .leaf u, _, _ =>
        need = .leaf u.inKeys ∧ unemOut = .leaf u.outKeys
      | .bypass false, .bypass _ _ _, _, _ =>
        need = .leaf [] ∧ unemOut = .leaf []
      | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂, .compose o₁ o₂ =>
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        dl.WellFormedRun m t₁ n₁ o₁ ∧ dr.WellFormedRun m t₂ n₂ o₂
      | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂, .seq o₁ o₂ =>
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst) ∧
        dl.WellFormedRun m t₁ n₁ o₁ ∧ dr.WellFormedRun m t₂ n₂ o₂
      | .preWrap false di, .preWrap _ preNewIn preOldIn preFired preInternal t₀,
          .preWrap preConv n_ext n_t, .preWrap co o_ext o_t =>
        co = false ∧ o_ext = o_t ∧
        (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
        (preNewIn ≠ [] → preOldIn ≠ []) ∧
        (preOldIn.map Prod.fst).Nodup ∧
        (∀ k ∈ preOldIn.map Prod.fst, k ∉ t₀.internalKeys ++ t₀.guardKeys) ∧
        (∀ p ∈ preOldIn, ∀ q ∈ t₀.allOutKeys, p.1 ≠ q.1) ∧
        (∀ p ∈ preOldIn, p.1 ∉ t₀.writtenKeys) ∧
        (∀ p ∈ preNewIn, p.1 ∉ t₀.writtenKeys) ∧
        (∀ k ∈ preFired, k ∉ t₀.writtenKeys) ∧
        (preConv = false →
          (∀ q ∈ n_t.flatten, q.1 ∈ preFired ∨ q ∈ n_ext.flatten) ∧
          (∀ b ∈ t₀.bypassReqs, b.DoneAt m ∨
            ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
        di.WellFormedRun m t₀ n_t o_t
      | .postWrap false di, .postWrap t₀ _ postOldOut postNewOut postOverwrite postInternal,
          .postWrap cn n_ext n_t, .postWrap postConv o_ext o_t =>
        cn = false ∧ n_ext = n_t ∧
        postOldOut.length ≤ 1 ∧ (postNewOut ≠ [] → postOldOut ≠ []) ∧
        (postOldOut.map Prod.fst).Nodup ∧
        (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
        (∀ p ∈ postOldOut, p.1 ∉ t₀.internalKeys ++ t₀.guardInKeys) ∧
        (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postNewOut, p.1 ∉ t₀.internalKeys ∧
          (p.1 ∈ t₀.firedSet → p.1 ∈ t₀.allOutKeys.map Prod.fst) ∧
          (postOverwrite.isEmpty = true → p.1 ∉ t₀.writtenKeys)) ∧
        (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postOldOut, ∀ q ∈ t₀.allOutKeys, p.1 = q.1 → p = q) ∧
        (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t₀.allOutKeys.count p ≤ 1) ∧
        (∀ q, postOldOut.count q ≤ t₀.allOutKeys.count q) ∧
        (∀ q ∈ postNewOut, t₀.allOutKeys.count q ≤ postOldOut.count q) ∧
        (postConv = false →
          (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
          (∀ q, o_t.flatten.count q ≤ t₀.allOutKeys.count q) ∧
          (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
          (∀ b ∈ t₀.bypassReqs, b.DoneAt m ∨
            ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
        (postConv = true → o_ext = o_t ∧
          (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t₀.allOutKeys.count q)) ∧
        di.WellFormedRun m t₀ n_t o_t
      | .scopedPreWrap false di, .scopedPreWrap _ coercions t₀,
          .scopedPreWrap n_ext n_t, .scopedPreWrap o_ext o_t =>
        o_ext = o_t ∧
        (coercions.map Prod.fst).Nodup ∧
        (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
        (∀ c ∈ coercions, c.1 ∉ t₀.internalKeys ++ t₀.writtenKeys ++ t₀.guardKeys) ∧
        (∀ c ∈ coercions, ∀ q ∈ t₀.allOutKeys, c.1 ≠ q.1) ∧
        (∀ b ∈ t₀.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
        (∀ q ∈ n_t.flatten, ∃ r ∈ n_ext.flatten, r.1 = q.1) ∧
        (∀ r ∈ n_ext.flatten, ∃ q ∈ n_t.flatten, q.1 = r.1) ∧
        di.WellFormedRun m t₀ n_t o_t
      | _, _, _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.WellFormedRun.scopedNeedPres {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      dm.WellFormedRun m t need unemOut → dm.ScopedNeedPres t need
  | dm, t, need, unemOut, hwf => by
    unfold BackDoneMask.ScopedNeedPres
    unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hwf ⊢
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> first | exact False.elim hwf | exact trivial
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> first | exact False.elim hwf | exact trivial
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                exact ⟨hwf.2.2.2.2.1.scopedNeedPres, hwf.2.2.2.2.2.scopedNeedPres⟩
              | _ => exact False.elim hwf
            | _ => exact False.elim hwf
          | _ => exact False.elim hwf
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                exact ⟨hwf.2.2.2.2.2.2.1.scopedNeedPres, hwf.2.2.2.2.2.2.2.scopedNeedPres⟩
              | _ => exact False.elim hwf
            | _ => exact False.elim hwf
          | _ => exact False.elim hwf
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap co o_ext o_t =>
                rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, hfc, hdi⟩
                exact ⟨fun hc => (hfc hc).1, hdi.scopedNeedPres⟩
              | _ => exact False.elim hwf
            | _ => exact False.elim hwf
          | _ => exact False.elim hwf
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap co o_ext o_t =>
                rcases hwf with ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdi⟩
                exact ⟨⟨rfl, rfl⟩, hdi.scopedNeedPres⟩
              | _ => exact False.elim hwf
            | _ => exact False.elim hwf
          | _ => exact False.elim hwf
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rcases hwf with ⟨_, _, _, _, _, _, hpres, _, hdi⟩
                exact ⟨hpres, hdi.scopedNeedPres⟩
              | _ => exact False.elim hwf
            | _ => exact False.elim hwf
          | _ => exact False.elim hwf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      ∀ q, unemOut.flatten.count q ≤ t.allOutKeys.count q
  | dm, t, _, need, unemOut, hm, hcons, hwf, q => by
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; simp [hcons.2.2.1]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u => rw [hcons.2.2]; exact Nat.le_refl _
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ => simp [hcons.2, BackKeyTree.flatten, BackTree.allOutKeys]
          | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                have ih1 := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2.1 hcons.1 hwf.2.2.2.2.1 q
                have ih2 := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2.2 hcons.2 hwf.2.2.2.2.2 q
                simp only [BackKeyTree.flatten, BackTree.allOutKeys, List.count_append]; omega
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
                have ih1 := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1 q
                have ih2 := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2 q
                simp only [BackKeyTree.flatten, BackTree.allOutKeys, List.count_append]; omega
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases need with
            | preWrap _ _ n_t =>
              cases unemOut with
              | preWrap _ o_ext o_t =>
                rw [hcons.1.2]
                exact BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2 q
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew _ _ =>
            cases need with
            | postWrap _ _ n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_old_le, _, hf, ht, _⟩
                obtain ⟨rem, hrm⟩ := removeSlotKeys?_of_count_le pOld t₀.allOutKeys h_old_le
                have hrm_c := removeSlotKeys?_count hrm q
                simp only [BackKeyTree.flatten, BackTree.allOutKeys, hrm, Option.getD_some, List.count_append]
                cases postConv
                · obtain ⟨_, hc2, hc3, _⟩ := hf rfl
                  have hc2q := hc2 q; have hc3q := hc3 q; omega
                · obtain ⟨rfl, htc⟩ := ht rfl
                  have htcq := htc q; omega
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap _ n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rw [hcons.1]
                exact BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                  hm.2 hcons.2.2.2 hwf.2.2.2.2.2.2.2.2 q
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackDoneMask.UnfiredIdleAt.of_doneFired {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      SlotMapAllFired m t.doneFiredKeys →
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      dm.UnfiredIdleAt m t need
  | dm, t, _, need, unemOut, hall, hm, hcons => by
    unfold BackDoneMask.UnfiredIdleAt
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            left
            cases hfs : u.firedSet with
            | nil => rfl
            | cons k _ =>
              have hsome := hall k (by simp [BackTree.doneFiredKeys, hfs])
              have hnone := hcons.1 k (hfs ▸ .head _)
              simp [hnone] at hsome
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | bypass _ _ _ => trivial | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                have ha := SlotMapAllFired.append_iff.mp hall
                exact ⟨BackDoneMask.UnfiredIdleAt.of_doneFired ha.1 hm.2.1 hcons.1,
                  BackDoneMask.UnfiredIdleAt.of_doneFired ha.2 hm.2.2 hcons.2⟩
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
                have ha := SlotMapAllFired.append_iff.mp hall
                exact ⟨BackDoneMask.UnfiredIdleAt.of_doneFired ha.1 hm.2.1 hcons.1,
                  BackDoneMask.UnfiredIdleAt.of_doneFired ha.2 hm.2.2 hcons.2⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew _ pF _ t₀ =>
            cases need with
            | preWrap preConv _ n_t =>
              cases unemOut with
              | preWrap _ _ o_t =>
                have ha := SlotMapAllFired.append_iff.mp hall
                refine ⟨fun hcf => Or.inl ?_,
                  BackDoneMask.UnfiredIdleAt.of_doneFired ha.2 hm.2 hcons.2.2.2.2⟩
                cases hpf : pF with
                | nil => rfl
                | cons k _ =>
                  have hsome := ha.1 k (hpf ▸ .head _)
                  have hnone := (hcons.2.2.1 hcf).1 k (hpf ▸ .head _)
                  simp [hnone] at hsome
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap _ _ n_t =>
              cases unemOut with
              | postWrap _ _ o_t =>
                have ha := SlotMapAllFired.append_iff.mp hall
                exact BackDoneMask.UnfiredIdleAt.of_doneFired ha.1 hm.2 hcons.2.2.2.2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap _ n_t =>
              cases unemOut with
              | scopedPreWrap _ o_t =>
                exact BackDoneMask.UnfiredIdleAt.of_doneFired hall hm.2 hcons.2.2.2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem fwdCoerce_fst (cs : List (BackSlotKey × SymTy × SymTy)) (p : BackSlotKey × SymTy) :
    (fwdCoerce cs p).1 = p.1 := by
  unfold fwdCoerce
  cases h : cs.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) with
  | none => rfl
  | some c =>
    have hpred := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact hpred.1.symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.UnfiredIdleAt.of_unfiredHasRem {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
      {remPairs : List (BackSlotKey × SymTy)} {need unemOut : BackKeyTree},
      t.UnfiredHasRem m remPairs need unemOut →
      SlotMapDisjoint m (remPairs.map Prod.fst) →
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      dm.UnfiredIdleAt m t need
  | dm, t, _, remPairs, need, unemOut, hunf, hdisj, hm, hcons, hwf => by
    unfold BackTree.UnfiredHasRem at hunf
    rcases hunf with ⟨_, hall⟩ | hunf
    · exact BackDoneMask.UnfiredIdleAt.of_doneFired hall hm hcons
    · unfold BackDoneMask.UnfiredIdleAt
      unfold BackDoneMask.ConsistentWith at hcons
      unfold BackDoneMask.WellFormedRun at hwf
      by_cases hd : dm.isDone = true
      · simp [hd]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf ⊢
        cases dm with
        | leaf d =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            cases t with
            | leaf u =>
              rcases hunf with ⟨q, hq, hqr⟩
              exact Or.inr ⟨q, hq, hdisj q.1 (List.mem_map.mpr ⟨q, hqr, rfl⟩)⟩
            | _ => exact False.elim hm.2
        | bypass d =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            cases t with | bypass _ _ _ => trivial | _ => exact False.elim hm.2
        | compose d dl dr =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            cases t with
            | compose t₁ t₂ =>
              cases need with
              | compose n₁ n₂ =>
                cases unemOut with
                | compose o₁ o₂ =>
                  exact ⟨BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                      hunf.1 hdisj hm.2.1 hcons.1 hwf.2.2.2.2.1,
                    BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                      hunf.2 hdisj hm.2.2 hcons.2 hwf.2.2.2.2.2⟩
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
                  exact ⟨BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                      hunf.1 hdisj hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1,
                    BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                      hunf.2 hdisj hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2⟩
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
                  refine ⟨fun hcf => Or.inr ?_, ?_⟩
                  · rcases hunf.1 hcf with ⟨p, hp, hpr⟩
                    exact ⟨p, hp, hdisj p.1 (List.mem_map.mpr ⟨p, hpr, rfl⟩)⟩
                  · cases preConv
                    · have hdisj_app : SlotMapDisjoint m ((pOld ++ remPairs).map Prod.fst) := fun k hk => by
                        rw [List.map_append, List.mem_append] at hk
                        rcases hk with hk_old | hk_rem
                        · rw [List.mem_map] at hk_old; rcases hk_old with ⟨p, hp, rfl⟩
                          exact (hcons.2.2.1 rfl).1 p.1 (hwf.2.2.1 p hp)
                        · exact hdisj k hk_rem
                      exact BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                        hunf.2 hdisj_app hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2
                    · exact BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                        hunf.2 hdisj hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2
                | _ => exact False.elim hcons
              | _ => exact False.elim hcons
            | _ => exact False.elim hm.2
        | postWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            cases t with
            | postWrap t₀ _ _ _ _ _ =>
              cases need with
              | postWrap _ _ n_t =>
                cases unemOut with
                | postWrap _ _ o_t =>
                  exact BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                    hunf hdisj hm.2 hcons.2.2.2.2 hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                | _ => exact False.elim hcons
              | _ => exact False.elim hcons
            | _ => exact False.elim hm.2
        | scopedPreWrap d di =>
          cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
            cases t with
            | scopedPreWrap _ cs t₀ =>
              cases need with
              | scopedPreWrap n_ext n_t =>
                cases unemOut with
                | scopedPreWrap o_ext o_t =>
                  have hdisj_coe : SlotMapDisjoint m
                      (((remPairs.filter (n_ext.flatten.contains ·)).map (fwdCoerce cs)).map Prod.fst) :=
                    fun k hk => by
                      rw [List.mem_map] at hk; rcases hk with ⟨q, hq, rfl⟩
                      rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
                      rw [List.mem_filter] at hp
                      rw [fwdCoerce_fst]
                      exact hdisj p.1 (List.mem_map.mpr ⟨p, hp.1, rfl⟩)
                  exact BackDoneMask.UnfiredIdleAt.of_unfiredHasRem
                    hunf hdisj_coe hm.2 hcons.2.2.2 hwf.2.2.2.2.2.2.2.2
                | _ => exact False.elim hcons
              | _ => exact False.elim hcons
            | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.stripAllPosts_doneFiredKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.doneFiredKeys = t.doneFiredKeys
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.doneFiredKeys,
      t₁.stripAllPosts_doneFiredKeys, t₂.stripAllPosts_doneFiredKeys]
  | .preWrap _ _ _ _ _ t₀ | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.stripAllPosts, BackTree.doneFiredKeys, t₀.stripAllPosts_doneFiredKeys]
  | .postWrap t₀ _ _ _ _ _ => by
    simp [BackTree.stripAllPosts, BackTree.doneFiredKeys, t₀.stripAllPosts_doneFiredKeys]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.stripFiredPosts_doneFiredKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).doneFiredKeys = t.doneFiredKeys
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_doneFiredKeys
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.doneFiredKeys,
              BackTree.stripFiredPosts_doneFiredKeys t₁ dl,
              BackTree.stripFiredPosts_doneFiredKeys t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.doneFiredKeys,
              BackTree.stripFiredPosts_doneFiredKeys t₁ dl,
              BackTree.stripFiredPosts_doneFiredKeys t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [BackTree.doneFiredKeys, BackTree.stripFiredPosts_doneFiredKeys t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.doneFiredKeys, BackTree.stripFiredPosts_doneFiredKeys t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.stripFiredPosts_doneFiredKeys t₀ di
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.WellFormedRun.stripAllPosts {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    dm.WellFormedRun m t.stripAllPosts need unemOut ↔ dm.WellFormedRun m t need unemOut := by
  induction dm generalizing t need unemOut with
  | leaf d =>
    cases d
    · cases t <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts, BackLeaf.stripPost]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | bypass d =>
    cases d
    · cases t <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | compose d dl dr ihl ihr =>
    cases d
    · cases t with
      | compose t₁ t₂ =>
        cases need with
        | compose n₁ n₂ =>
          cases unemOut with
          | compose o₁ o₂ =>
            have k1 := t₁.stripAllPosts_keys; have k2 := t₂.stripAllPosts_keys
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripAllPosts, k1.2.2.1, k2.2.2.1, k1.2.2.2.2.2.1, k2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1, k1.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr (ihl _ _ _) (ihr _ _ _)))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | seq d dl dr ihl ihr =>
    cases d
    · cases t with
      | seq t₁ t₂ =>
        cases need with
        | seq n₁ n₂ =>
          cases unemOut with
          | seq o₁ o₂ =>
            have k1 := t₁.stripAllPosts_keys; have k2 := t₂.stripAllPosts_keys
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripAllPosts, k1.2.1, k1.2.2.1, k2.2.2.1, k2.2.2.2.1,
              k1.2.2.2.2.2.1, k2.2.2.2.2.2.1, k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.1, k1.2.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr (ihl _ _ _) (ihr _ _ _)))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | preWrap d di ih =>
    cases d
    · cases t with
      | preWrap _ _ _ _ _ t₀ =>
        cases need with
        | preWrap _ _ _ =>
          cases unemOut with
          | preWrap _ _ _ =>
            have kt := t₀.stripAllPosts_keys
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripAllPosts, kt.2.1, kt.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.2.2.1, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _)))))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | postWrap d di ih =>
    cases d
    · cases t with
      | postWrap t₀ _ _ _ _ _ =>
        cases need with
        | postWrap _ _ _ =>
          cases unemOut with
          | postWrap _ _ _ =>
            have kt := t₀.stripAllPosts_keys
            have hgi := t₀.stripAllPosts_guardInKeys
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripAllPosts, kt.1, kt.2.1, kt.2.2.1, kt.2.2.2.1, hgi, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                  (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                    (ih _ _ _))))))))))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | scopedPreWrap d di ih =>
    cases d
    · cases t with
      | scopedPreWrap _ _ t₀ =>
        cases need with
        | scopedPreWrap _ _ =>
          cases unemOut with
          | scopedPreWrap _ _ =>
            have kt := t₀.stripAllPosts_keys
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripAllPosts, kt.2.1, kt.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.2.2.1, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.WellFormedRun.stripFiredPosts {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    dm.WellFormedRun m (t.stripFiredPosts dm) need unemOut ↔ dm.WellFormedRun m t need unemOut := by
  induction dm generalizing t need unemOut with
  | leaf d =>
    cases d
    · cases t <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | bypass d =>
    cases d
    · cases t <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | compose d dl dr ihl ihr =>
    cases d
    · cases t with
      | compose t₁ t₂ =>
        cases need with
        | compose n₁ n₂ =>
          cases unemOut with
          | compose o₁ o₂ =>
            have k1 := t₁.stripFiredPosts_keys dl; have k2 := t₂.stripFiredPosts_keys dr
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripFiredPosts, k1.2.2.1, k2.2.2.1, k1.2.2.2.2.2.1, k2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1, k1.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr (ihl _ _ _) (ihr _ _ _)))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | seq d dl dr ihl ihr =>
    cases d
    · cases t with
      | seq t₁ t₂ =>
        cases need with
        | seq n₁ n₂ =>
          cases unemOut with
          | seq o₁ o₂ =>
            have k1 := t₁.stripFiredPosts_keys dl; have k2 := t₂.stripFiredPosts_keys dr
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripFiredPosts, k1.2.1, k1.2.2.1, k2.2.2.1, k2.2.2.2.1,
              k1.2.2.2.2.2.1, k2.2.2.2.2.2.1, k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1,
              k1.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.1, k1.2.2.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr (ihl _ _ _) (ihr _ _ _)))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | preWrap d di ih =>
    cases d
    · cases t with
      | preWrap _ _ _ _ _ t₀ =>
        cases need with
        | preWrap _ _ _ =>
          cases unemOut with
          | preWrap _ _ _ =>
            have kt := t₀.stripFiredPosts_keys di
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripFiredPosts, kt.2.1, kt.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.2.2.1, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _)))))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | postWrap d di ih =>
    cases d
    · cases t with
      | postWrap t₀ _ _ _ _ _ =>
        cases need with
        | postWrap _ _ _ =>
          cases unemOut with
          | postWrap _ _ _ =>
            have kt := t₀.stripFiredPosts_keys di
            have hgi := t₀.stripFiredPosts_guardInKeys di
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripFiredPosts, kt.1, kt.2.1, kt.2.2.1, kt.2.2.2.1, hgi, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                  (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
                    (ih _ _ _))))))))))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]
  | scopedPreWrap d di ih =>
    cases d
    · cases t with
      | scopedPreWrap _ _ t₀ =>
        cases need with
        | scopedPreWrap _ _ =>
          cases unemOut with
          | scopedPreWrap _ _ =>
            have kt := t₀.stripFiredPosts_keys di
            simp only [BackDoneMask.WellFormedRun, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
              BackTree.stripFiredPosts, kt.2.1, kt.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.2.2.1, kt.2.2.2.2.2.2.2.2.1]
            exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
              (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))))))
          | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
        | _ => simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
      | _ => cases need <;> cases unemOut <;> simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.WellFormedRun, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_doneFiredKeys, t.stripAllPosts_postOldOutPairs]

theorem BackTreeMaskRun.wellFormedRun
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (dm : BackDoneMask)
      (need unemOut : BackKeyTree) (done : Bool),
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        ⌜dm.WellFormedRun m t need unemOut⌝ ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done
  | t, m, dm, need, unemOut, true => by
    unfold BackTreeMaskRun
    iintro ⟨%⟨hd, hm⟩, Hrun⟩
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs t m need unemOut) $$ Hrun with
      ⟨%⟨hn, ho, hall, hov, _⟩, Hrun'⟩
    isplitr; · ipureintro; unfold BackDoneMask.WellFormedRun; simp only [hd, ↓reduceIte]; exact ⟨hall, hov⟩
    · isplitr; · ipureintro; exact ⟨hd, hm⟩
      · iexact Hrun'
  | .leaf u, m, .leaf false, need, unemOut, false => by
    unfold BackTreeMaskRun BackTreeRun BackDoneMask.WellFormedRun
    simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%⟨hn, ho, hdisj⟩, Hheld, Hspec⟩
    isplitr; · ipureintro; exact ⟨hn, ho⟩
    · isplitr; · ipureintro; exact ⟨hn, ho, hdisj⟩
      iframe Hheld Hspec
  | .bypass fn sig ik, m, .bypass false, need, unemOut, false => by
    unfold BackTreeMaskRun BackTreeRun BackDoneMask.WellFormedRun
    simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
    iintro %⟨hn, ho, hp⟩
    isplitr; · ipureintro; exact ⟨hn, ho⟩
    · ipureintro; exact ⟨hn, ho, hp⟩
  | .compose t₁ t₂, m, .compose false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12⟩, H1, H2⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₁ m dl n₁ o₁ dl.isDone) $$ H1 with
      ⟨%hw1, H1'⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₂ m dr n₂ o₂ dr.isDone) $$ H2 with
      ⟨%hw2, H2'⟩
    isplitr
    · ipureintro; exact ⟨hg21, hg12, hb21, hb12, hw1, hw2⟩
    · iexists n₁, n₂, o₁, o₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12⟩
      iframe H1' H2'
  | .seq t₁ t₂, m, .seq false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12, hn1o2, hi1o2⟩, H1, H2⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₁ m dl n₁ o₁ dl.isDone) $$ H1 with
      ⟨%hw1, H1'⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₂ m dr n₂ o₂ dr.isDone) $$ H2 with
      ⟨%hw2, H2'⟩
    isplitr
    · ipureintro; exact ⟨hg21, hg12, hb21, hb12, hn1o2, hi1o2, hw1, hw2⟩
    · iexists n₁, n₂, o₁, o₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12, hn1o2, hi1o2⟩
      iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, .preWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_ext, %n_t, %o_t,
      %⟨rfl, rfl, h1, hne, hid, h2, h3, h4, h5, h6, h7, hf, ht, hno, hok⟩, Hc, Ht⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hw0, Ht'⟩
    have hpre : conv = false →
        (∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten) ∧
        (∀ b ∈ t₀.bypassReqs, b.DoneAt m ∨
          ∀ k ∈ b.guardKeys, k ∉ pInt ++ pF ++ pOld.map Prod.fst) := fun hc => by
      obtain ⟨_, _, h2', h3', hbp⟩ := hf hc
      refine ⟨fun q hq => ?_, hbp⟩
      by_cases hpo : q ∈ pOld
      · exact Or.inl (h1 q hpo)
      · have h0 : pOld.count q = 0 := List.count_eq_zero.mpr hpo
        have hcnt := h3' q
        have hq0 := List.count_pos_iff.mpr hq
        exact Or.inr (List.count_pos_iff.mp (by omega))
    isplitr
    · ipureintro; exact ⟨rfl, rfl, h1, hne, h2, h3, h4, h5, h6, h7, hpre, hw0⟩
    · iexists conv, n_ext, n_t, o_t
      isplitr; · ipureintro; exact ⟨rfl, rfl, h1, hne, hid, h2, h3, h4, h5, h6, h7, hf, ht, hno, hok⟩
      iframe Hc Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, .postWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_t, %o_ext, %o_t,
      %⟨rfl, rfl, hlen, hne, hnd, hov, hgi, hn_old, hnew_sub, hn_new, h_eq, h_ov_cnt,
        h_old_le, h_new_le, hno_coll, hf, ht, hno, hno_done, hok⟩, Hc, Ht⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hw0, Ht'⟩
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, hlen, hne, hnd, hov, hgi, hn_old, hnew_sub, hn_new, h_eq, h_ov_cnt,
        h_old_le, h_new_le,
        (fun hc => let ⟨_, _, hc1, hc2, hc3, hbp⟩ := hf hc; ⟨hc1, hc2, hc3, hbp⟩),
        (fun hc => let ⟨ha, hb, _⟩ := ht hc; ⟨ha, hb⟩),
        hw0⟩
    · iexists conv, n_t, o_ext, o_t
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, hlen, hne, hnd, hov, hgi, hn_old, hnew_sub, hn_new, h_eq, h_ov_cnt,
          h_old_le, h_new_le, hno_coll, hf, ht, hno, hno_done, hok⟩
      iframe Hc Ht'
  | .scopedPreWrap wrapFn cs t₀, m, .scopedPreWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf,
      %⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all, hcsr_nd, hnt_c, hnt_cnt,
        hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩, #Hf, #Hb, Ht⟩
    icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hw0, Ht'⟩
    have hpres : ∀ q ∈ n_t.flatten, ∃ r ∈ n_ext.flatten, r.1 = q.1 := fun q hq => by
      by_cases hex : ∃ c ∈ cs_rem, (c.1, c.2.2) = q
      · rcases hex with ⟨c, hcr, heq⟩
        have hc := (hcsr_sub c hcr).1
        have hc1 : 0 < (cs_rem.map fun x => (x.1, x.2.1)).count (c.1, c.2.1) :=
          List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hcr, rfl⟩)
        have hc2 : n_t.flatten.count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hm =>
          hne c hc (congrArg Prod.snd (hnt_c c hc (c.1, c.2.1) hm rfl))
        have hc3 : (cs_rem.map fun x => (x.1, x.2.2)).count (c.1, c.2.1) = 0 :=
          List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c', hc', heq'⟩
            have hm' : (c.1, c.2.1) ∈ n_t.flatten := heq' ▸ (hcsr_sub c' hc').2
            exact hne c hc (congrArg Prod.snd (hnt_c c hc (c.1, c.2.1) hm' rfl))
        have hcnt := hn_ext_cnt (c.1, c.2.1)
        rw [hc2] at hcnt
        exact ⟨(c.1, c.2.1), List.count_pos_iff.mp (by omega), (congrArg Prod.fst heq : c.1 = q.1)⟩
      · have h0 : (cs_rem.map fun c => (c.1, c.2.2)).count q = 0 :=
          List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c, hcr, heq⟩
            exact hex ⟨c, hcr, heq⟩
        have hcnt := hn_ext_cnt q
        have hq0 := List.count_pos_iff.mpr hq
        rw [h0] at hcnt
        exact ⟨q, List.count_pos_iff.mp (by omega), rfl⟩
    have hpres_rev : ∀ r ∈ n_ext.flatten, ∃ q ∈ n_t.flatten, q.1 = r.1 := fun r hr => by
      by_cases hex : ∃ c ∈ cs_rem, (c.1, c.2.1) = r
      · rcases hex with ⟨c, hcr, heq⟩
        exact ⟨(c.1, c.2.2), (hcsr_sub c hcr).2, (congrArg Prod.fst heq : c.1 = r.1)⟩
      · have h0 : (cs_rem.map fun c => (c.1, c.2.1)).count r = 0 :=
          List.count_eq_zero.mpr fun hm => by
            rw [List.mem_map] at hm; rcases hm with ⟨c, hcr, heq⟩
            exact hex ⟨c, hcr, heq⟩
        have hcnt := hn_ext_cnt r
        have hr0 := List.count_pos_iff.mpr hr
        rw [h0] at hcnt
        exact ⟨r, List.count_pos_iff.mp (by omega), rfl⟩
    isplitr
    · ipureintro; exact ⟨rfl, hnd, hne, hc_ni, hc_ao, hbp_g, hpres, hpres_rev, hw0⟩
    · iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all,
          hcsr_nd, hnt_c, hnt_cnt, hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iexact Ht'
  | .leaf _, _, .leaf true, _, _, false | .leaf _, _, .bypass _, _, _, false
  | .leaf _, _, .compose _ _ _, _, _, false | .leaf _, _, .seq _ _ _, _, _, false
  | .leaf _, _, .preWrap _ _, _, _, false | .leaf _, _, .postWrap _ _, _, _, false
  | .leaf _, _, .scopedPreWrap _ _, _, _, false
  | .bypass _ _ _, _, .leaf _, _, _, false | .bypass _ _ _, _, .bypass true, _, _, false
  | .bypass _ _ _, _, .compose _ _ _, _, _, false | .bypass _ _ _, _, .seq _ _ _, _, _, false
  | .bypass _ _ _, _, .preWrap _ _, _, _, false | .bypass _ _ _, _, .postWrap _ _, _, _, false
  | .bypass _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .compose _ _, _, .leaf _, _, _, false | .compose _ _, _, .bypass _, _, _, false
  | .compose _ _, _, .compose true _ _, _, _, false | .compose _ _, _, .seq _ _ _, _, _, false
  | .compose _ _, _, .preWrap _ _, _, _, false | .compose _ _, _, .postWrap _ _, _, _, false
  | .compose _ _, _, .scopedPreWrap _ _, _, _, false
  | .seq _ _, _, .leaf _, _, _, false | .seq _ _, _, .bypass _, _, _, false
  | .seq _ _, _, .compose _ _ _, _, _, false | .seq _ _, _, .seq true _ _, _, _, false
  | .seq _ _, _, .preWrap _ _, _, _, false | .seq _ _, _, .postWrap _ _, _, _, false
  | .seq _ _, _, .scopedPreWrap _ _, _, _, false
  | .preWrap _ _ _ _ _ _, _, .leaf _, _, _, false | .preWrap _ _ _ _ _ _, _, .bypass _, _, _, false
  | .preWrap _ _ _ _ _ _, _, .compose _ _ _, _, _, false | .preWrap _ _ _ _ _ _, _, .seq _ _ _, _, _, false
  | .preWrap _ _ _ _ _ _, _, .preWrap true _, _, _, false | .preWrap _ _ _ _ _ _, _, .postWrap _ _, _, _, false
  | .preWrap _ _ _ _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .postWrap _ _ _ _ _ _, _, .leaf _, _, _, false | .postWrap _ _ _ _ _ _, _, .bypass _, _, _, false
  | .postWrap _ _ _ _ _ _, _, .compose _ _ _, _, _, false | .postWrap _ _ _ _ _ _, _, .seq _ _ _, _, _, false
  | .postWrap _ _ _ _ _ _, _, .preWrap _ _, _, _, false | .postWrap _ _ _ _ _ _, _, .postWrap true _, _, _, false
  | .postWrap _ _ _ _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .scopedPreWrap _ _ _, _, .leaf _, _, _, false | .scopedPreWrap _ _ _, _, .bypass _, _, _, false
  | .scopedPreWrap _ _ _, _, .compose _ _ _, _, _, false | .scopedPreWrap _ _ _, _, .seq _ _ _, _, _, false
  | .scopedPreWrap _ _ _, _, .preWrap _ _, _, _, false | .scopedPreWrap _ _ _, _, .postWrap _ _, _, _, false
  | .scopedPreWrap _ _ _, _, .scopedPreWrap true _, _, _, false => by
    unfold BackTreeMaskRun; iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any zero-input leaf in `t.unfiredLeaves dm` must have `u.firedSet = []` once
    `SlotMapAllFired m t.zeroInFiredKeys` holds alongside `dm.ConsistentWith`. -/
theorem BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      SlotMapAllFired m t.zeroInFiredKeys →
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      ∀ u ∈ t.unfiredLeaves dm, u.inKeys ≠ [] ∨ u.firedSet = []
  | dm, t, done, need, unemOut, hzero, hm, hcons, u, hu => by
    unfold BackTree.unfiredLeaves at hu
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp [hd] at hu
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu hcons
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf v =>
            simp only [List.mem_singleton] at hu; subst hu
            by_cases hin : u.inKeys = []
            · right
              have hzero' : SlotMapAllFired m u.firedSet := by
                simpa [BackTree.zeroInFiredKeys, hin] using hzero
              cases hfs : u.firedSet with
              | nil => rfl
              | cons k ks =>
                have hsome := hzero' k (hfs ▸ .head _)
                have hnone := hcons.1 k (hfs ▸ .head _)
                simp [hnone] at hsome
            · exact Or.inl hin
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false => cases t <;> simp at hu
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                have hz := SlotMapAllFired.append_iff.mp hzero
                rcases List.mem_append.mp hu with h1 | h2
                · exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hz.1 hm.2.1 hcons.1 u h1
                · exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hz.2 hm.2.2 hcons.2 u h2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                have hz := SlotMapAllFired.append_iff.mp hzero
                rcases List.mem_append.mp hu with h1 | h2
                · exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hz.1 hm.2.1 hcons.1 u h1
                · exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hz.2 hm.2.2 hcons.2 u h2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases need with
            | preWrap _ _ n_t =>
              cases unemOut with
              | preWrap _ _ o_t =>
                simp only [BackTree.zeroInFiredKeys] at hzero
                exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm.2 hcons.2.2.2.2 u hu
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap _ _ n_t =>
              cases unemOut with
              | postWrap _ _ o_t =>
                simp only [BackTree.zeroInFiredKeys] at hzero
                exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm.2 hcons.2.2.2.2 u hu
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap _ n_t =>
              cases unemOut with
              | scopedPreWrap _ o_t =>
                simp only [BackTree.zeroInFiredKeys] at hzero
                exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm.2 hcons.2.2.2 u hu
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_unfiredLeaves_inKeys_ne_or_firedSet_nil
    {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree}
    (hzero : SlotMapAllFired m t.zeroInFiredKeys)
    (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need unemOut) :
    ∀ u ∈ (t.stripFiredPosts dm).unfiredLeaves dm, u.inKeys ≠ [] ∨ u.firedSet = [] := by
  rw [t.unfiredLeaves_stripFiredPosts dm]
  exact BackTree.unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm hcons

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackLeaf.sigKeys {ctx : PolyTyCtx Eff krate fd} (u : BackLeaf ctx GF) :
    List BackSlotKey × List BackSlotKey × List (BackSlotKey × SymTy) × List (BackSlotKey × SymTy) :=
  (u.firedSet, u.internalKeys, u.inKeys, u.outKeys)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackTree.zeroFiredLeafInKeys {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → List BackSlotKey
  | .leaf u => if u.firedSet.isEmpty then u.inKeys.map Prod.fst else []
  | .bypass _ _ _ => []
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.zeroFiredLeafInKeys ++ t₂.zeroFiredLeafInKeys
  | .preWrap _ _ _ _ _ t₀ | .postWrap t₀ _ _ _ _ _ | .scopedPreWrap _ _ t₀ => t₀.zeroFiredLeafInKeys

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackTree.CleanWF {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → Prop
  | .leaf u =>
      u.internalKeys = [] ∧
      (∀ p ∈ u.outKeys, p.1 ∈ u.firedSet) ∧
      (u.firedSet = [] → u.inKeys ≠ [])
  | .bypass _ _ ik => ik = []
  | .compose t₁ t₂ => t₁.CleanWF ∧ t₂.CleanWF
  | .seq t₁ t₂ =>
      (∀ k ∈ t₁.internalKeys, k ∉ t₂.writtenKeys) ∧ t₁.CleanWF ∧ t₂.CleanWF
  | .preWrap _ _ pOld pF pInt t₀ =>
      pInt = [] ∧ (∀ p ∈ pOld, p.1 ∈ pF) ∧ t₀.CleanWF
  | .postWrap t₀ _ pOld pNew pOver pInt =>
      pInt = [] ∧ (∀ p ∈ pOld, p.1 ∈ t₀.writtenKeys) ∧
      (∀ k ∈ pOver, k ∈ pOld.map Prod.fst) ∧
      (pOver ≠ [] → ∀ p ∈ pNew, p.1 ∈ pOld.map Prod.fst) ∧
      t₀.CleanWF
  | .scopedPreWrap _ _ t₀ => t₀.CleanWF

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF ↔ t.stripAllPosts.CleanWF
  | .leaf u => by simp [BackTree.stripAllPosts, BackTree.CleanWF, BackLeaf.stripPost]
  | .bypass _ _ _ => Iff.rfl
  | .compose t₁ t₂ => by
    simp only [BackTree.stripAllPosts, BackTree.CleanWF]
    exact and_congr BackTree.CleanWF.stripAllPosts BackTree.CleanWF.stripAllPosts
  | .seq t₁ t₂ => by
    simp only [BackTree.stripAllPosts, BackTree.CleanWF, t₁.stripAllPosts_keys.2.1,
      t₂.stripAllPosts_keys.2.2.1]
    exact and_congr Iff.rfl (and_congr BackTree.CleanWF.stripAllPosts BackTree.CleanWF.stripAllPosts)
  | .preWrap _ _ _ _ _ t₀ => by
    simp only [BackTree.stripAllPosts, BackTree.CleanWF]
    exact and_congr Iff.rfl (and_congr Iff.rfl BackTree.CleanWF.stripAllPosts)
  | .postWrap t₀ _ _ _ _ _ => by
    simp only [BackTree.stripAllPosts, BackTree.CleanWF, t₀.stripAllPosts_keys.2.2.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl BackTree.CleanWF.stripAllPosts)))
  | .scopedPreWrap _ _ t₀ => by
    simp only [BackTree.stripAllPosts, BackTree.CleanWF]
    exact BackTree.CleanWF.stripAllPosts

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask), t.CleanWF → (t.stripFiredPosts dm).CleanWF
  | t, dm, hc => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact BackTree.CleanWF.stripAllPosts.mp hc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact hc
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ => exact ⟨hc.1.stripFiredPosts dl, hc.2.stripFiredPosts dr⟩
          | _ => exact hc
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            refine ⟨fun k hk => ?_, hc.2.1.stripFiredPosts dl, hc.2.2.stripFiredPosts dr⟩
            rw [(t₁.stripFiredPosts_keys dl).2.1] at hk
            rw [(t₂.stripFiredPosts_keys dr).2.2.1]
            exact hc.1 k hk
          | _ => exact hc
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact ⟨hc.1, hc.2.1, hc.2.2.stripFiredPosts di⟩
          | _ => exact hc
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            refine ⟨hc.1, fun p hp => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.stripFiredPosts di⟩
            rw [(t₀.stripFiredPosts_keys di).2.2.1]; exact hc.2.1 p hp
          | _ => exact hc
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.CleanWF.stripFiredPosts di hc
          | _ => exact hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_eq_self_of_all_unfired {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (owns : BackLeaf ctx GF → Bool) (dm : BackDoneMask),
      (t.unfiredLeaves dm).all owns = true → t.partitionForChild owns dm = t
  | t, owns, dm, hall => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackTree.unfiredLeaves at hall
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hall
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | leaf u => simp at hall; simp [hall] | _ => rfl
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [List.all_append, Bool.and_eq_true] at hall
            dsimp only
            rw [t₁.partitionForChild_eq_self_of_all_unfired owns dl hall.1,
              t₂.partitionForChild_eq_self_of_all_unfired owns dr hall.2]
          | _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [List.all_append, Bool.and_eq_true] at hall
            dsimp only
            rw [t₁.partitionForChild_eq_self_of_all_unfired owns dl hall.1,
              t₂.partitionForChild_eq_self_of_all_unfired owns dr hall.2]
          | _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [hall, ↓reduceIte]
            rw [t₀.partitionForChild_eq_self_of_all_unfired owns di hall]
          | _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [hall, ↓reduceIte]
            rw [t₀.partitionForChild_eq_self_of_all_unfired owns di hall]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            dsimp only
            rw [t₀.partitionForChild_eq_self_of_all_unfired owns di hall]
          | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.partitionForChild {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (owns : BackLeaf ctx GF → Bool) (dm : BackDoneMask),
      t.CleanWF → (t.partitionForChild owns dm).CleanWF
  | t, owns, dm, hc => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact hc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            dsimp only
            by_cases ho : owns u = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true]
            · exact hc
            · exact rfl
          | _ => exact hc
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> exact hc
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ => exact ⟨hc.1.partitionForChild owns dl, hc.2.partitionForChild owns dr⟩
          | _ => exact hc
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            refine ⟨fun k hk hw => ?_, hc.2.1.partitionForChild owns dl, hc.2.2.partitionForChild owns dr⟩
            exact hc.1 k ((t₁.partitionForChild_keys_sub owns dl).2.1 k hk)
              ((t₂.partitionForChild_keys_sub owns dr).2.2 k hw)
          | _ => exact hc
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            dsimp only
            by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hown, ↓reduceIte, Bool.false_eq_true]
            · exact ⟨hc.1, hc.2.1, hc.2.2.partitionForChild owns di⟩
            · exact ⟨(fun _ h => by cases h), rfl, hc.2.2.partitionForChild owns di⟩
          | _ => exact hc
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld _ _ _ =>
            dsimp only
            by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hown, ↓reduceIte, Bool.false_eq_true]
            · rw [t₀.partitionForChild_eq_self_of_all_unfired owns di hown]
              exact hc
            · refine ⟨fun _ _ hw => by simp [BackTree.writtenKeys] at hw,
                hc.2.2.2.2.partitionForChild owns di, rfl⟩
          | _ => exact hc
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.CleanWF.partitionForChild owns di hc
          | _ => exact hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.writtenKeys_sub_done_of_cleanWF {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF →
      ∀ k ∈ t.writtenKeys, k ∈ t.doneFiredKeys ∨ k ∈ t.postOldOutPairs.map Prod.fst
  | .leaf u, hc, k, hk => by
    simp only [BackTree.writtenKeys, BackLeaf.writtenKeys, hc.1, List.nil_append,
      List.mem_append, List.mem_map] at hk
    rcases hk with hk | ⟨p, hp, rfl⟩
    · exact Or.inl hk
    · exact Or.inl (hc.2.1 p hp)
  | .bypass _ _ ik, hc, k, hk => by
    have hik : ik = [] := hc
    simp only [BackTree.writtenKeys, hik] at hk; cases hk
  | .compose t₁ t₂, hc, k, hk | .seq t₁ t₂, hc, k, hk => by
    have hcl₁ : t₁.CleanWF := by first | exact hc.1 | exact hc.2.1
    have hcl₂ : t₂.CleanWF := by first | exact hc.2 | exact hc.2.2
    simp only [BackTree.writtenKeys, List.mem_append] at hk
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append, List.map_append]
    rcases hk with h1 | h2
    · exact (BackTree.writtenKeys_sub_done_of_cleanWF hcl₁ k h1).imp Or.inl Or.inl
    · exact (BackTree.writtenKeys_sub_done_of_cleanWF hcl₂ k h2).imp Or.inr Or.inr
  | .preWrap _ _ pOld pF pInt t₀, hc, k, hk => by
    simp only [BackTree.writtenKeys, hc.1, List.nil_append, List.mem_append, List.mem_map] at hk
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hk with (hkf | ⟨p, hp, rfl⟩) | h0
    · exact Or.inl (Or.inl hkf)
    · exact Or.inl (Or.inl (hc.2.1 p hp))
    · exact (BackTree.writtenKeys_sub_done_of_cleanWF hc.2.2 k h0).imp Or.inr id
  | .postWrap t₀ _ pOld pNew pOver pInt, hc, k, hk => by
    rcases hc with ⟨rfl, hpold_sub, hpover_sub, hpnew_sub, hc0⟩
    simp only [BackTree.writtenKeys, List.append_nil, List.mem_append, List.mem_map] at hk
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append, List.map_append]
    have from_old : ∀ k ∈ pOld.map Prod.fst,
        (k ∈ t₀.doneFiredKeys ∨ k ∈ (if pOver.isEmpty then pNew.map Prod.fst else [])) ∨
        (k ∈ t₀.postOldOutPairs.map Prod.fst ∨ k ∈ (if pOver.isEmpty then [] else pOld).map Prod.fst) := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨p, hp, rfl⟩
      exact (BackTree.writtenKeys_sub_done_of_cleanWF hc0 p.1 (hpold_sub p hp)).imp
        Or.inl (by rw [List.mem_map]; exact Or.inl)
    rcases hk with (((h0 | hov) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact (BackTree.writtenKeys_sub_done_of_cleanWF hc0 k h0).imp
        Or.inl (by rw [List.mem_map]; exact Or.inl)
    · have hne : pOver.isEmpty = false := by
        cases hpo : pOver with | nil => rw [hpo] at hov; cases hov | cons _ _ => rfl
      exact Or.inr (Or.inr (by simp [hne, hpover_sub k hov]))
    · exact from_old p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    · cases hpo : pOver with
      | nil => exact Or.inl (Or.inr (by simp only [List.isEmpty_nil, ↓reduceIte, List.mem_map]; exact ⟨p, hp, rfl⟩))
      | cons a tl => simpa only [hpo] using from_old p.1 (hpnew_sub (by simp [hpo]) p hp)
  | .scopedPreWrap _ _ t₀, hc, k, hk =>
    BackTree.writtenKeys_sub_done_of_cleanWF (t := t₀) hc k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {need unemOut : BackKeyTree},
      t.NoEmptyUnconvPre need →
      dm.ConsistentWith m t need unemOut →
      t.unfiredLeaves dm = [] →
      need.flatten = [] ∧ unemOut.flatten = []
  | t, dm, need, unemOut, hne, hcons, hnil => by
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackTree.unfiredLeaves at hnil
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; exact ⟨hcons.2.1, hcons.2.2.1⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hnil
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | leaf _ => cases hnil | _ => exact False.elim hcons
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ => simp [hcons.1, hcons.2, BackKeyTree.flatten]
          | _ => exact False.elim hcons
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                rw [List.append_eq_nil_iff] at hnil
                have ih1 := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.1 hcons.1 hnil.1
                have ih2 := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hcons.2 hnil.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                rw [List.append_eq_nil_iff] at hnil
                have ih1 := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.1 hcons.1 hnil.1
                have ih2 := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hcons.2 hnil.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew pOld _ _ t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap _ o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                have ih := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hnil
                have hnext : n_ext.flatten = [] := by
                  cases preConv
                  · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 rfl))
                    have := (hpf rfl).2.1 p₀
                    rw [ih.1, List.count_nil] at this
                    exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                  · rw [← (hpt rfl).1]; exact ih.1
                simp [BackKeyTree.flatten, ih.2, hnext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew _ _ =>
            cases need with
            | postWrap _ n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                dsimp only at hnil
                have ih := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hnil
                have hoext : o_ext.flatten = [] := by
                  cases postConv
                  · have hc := hpf rfl
                    have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have := hc.2.2.1 p; rw [ih.2, List.count_nil] at this
                      exact absurd (List.count_pos_iff.mpr hp) (by omega)
                    have hpnew : pNew = [] := by
                      cases hpn : pNew with
                      | nil => rfl
                      | cons a tl => exact absurd (hne_in (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                    exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have hcnt := hc.2.2.2 p
                      rw [hpold, hpnew, ih.2, List.count_nil] at hcnt
                      have hpos := List.count_pos_iff.mpr hp; omega
                  · rw [(hpt rfl).1]; exact ih.2
                simp [BackKeyTree.flatten, ih.1, hoext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rcases hcons with ⟨rfl, _, hnone, hci⟩
                dsimp only at hnil
                have ih := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil (t := t₀) (dm := di) hne hci hnil
                have hany : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false := by simp [ih.1]
                have hnext : n_ext.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                  have := hnone hany p
                  rw [ih.1, List.count_nil] at this
                  have hpos := List.count_pos_iff.mpr hp; omega
                simp [BackKeyTree.flatten, ih.2, hnext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_false_writtenKeys_isSome {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {need unemOut : BackKeyTree},
      t.CleanWF →
      t.NoEmptyUnconvPre need →
      dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      ∀ k ∈ (t.partitionForChild (fun _ => false) dm).writtenKeys, (m k).isSome = true
  | t, dm, need, unemOut, hc, hne, hcons, hwf, k, hk => by
    unfold BackTree.partitionForChild at hk
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hk hwf
      rcases t.writtenKeys_sub_done_of_cleanWF hc k hk with hdf | hpo
      · exact hwf.1 k hdf
      · rw [List.mem_map] at hpo; rcases hpo with ⟨p, hp, rfl⟩
        exact (hwf.2 p hp).1
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk hcons hwf
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u => simp [BackTree.writtenKeys] at hk
          | _ => exact False.elim hcons
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ ik =>
            have hik : ik = [] := hc
            simp only [BackTree.writtenKeys, hik] at hk; cases hk
          | _ => exact False.elim hcons
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                simp only [BackTree.writtenKeys, List.mem_append] at hk
                rcases hk with h1 | h2
                · exact BackTree.partitionForChild_false_writtenKeys_isSome
                    hc.1 hne.1 hcons.1 hwf.2.2.2.2.1 k h1
                · exact BackTree.partitionForChild_false_writtenKeys_isSome
                    hc.2 hne.2 hcons.2 hwf.2.2.2.2.2 k h2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                simp only [BackTree.writtenKeys, List.mem_append] at hk
                rcases hk with h1 | h2
                · exact BackTree.partitionForChild_false_writtenKeys_isSome
                    hc.2.1 hne.1 hcons.1 hwf.2.2.2.2.2.2.1 k h1
                · exact BackTree.partitionForChild_false_writtenKeys_isSome
                    hc.2.2 hne.2 hcons.2 hwf.2.2.2.2.2.2.2 k h2
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew pOld pF pInt t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap _ o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2
                by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
                · have hu_nil : t₀.unfiredLeaves di = [] := by
                    cases hu : t₀.unfiredLeaves di with
                    | nil => rfl
                    | cons u _ => simp [hu] at hall
                  have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu_nil
                  have hconv_t : preConv = true := by
                    cases preConv
                    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 rfl))
                      have := (hpf rfl).2.1 p₀
                      rw [hn0, List.count_nil] at this
                      exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                    · rfl
                  have hfired := (hpt hconv_t).2
                  simp only [hall, ↓reduceIte, BackTree.writtenKeys, hc.1, List.nil_append,
                    List.mem_append, List.mem_map] at hk
                  rcases hk with (hkf | ⟨p, hp, rfl⟩) | h0
                  · exact hfired k hkf
                  · exact hfired p.1 (hc.2.1 p hp)
                  · exact BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2 hne.2 hci hwf0 k h0
                · simp only [hall, Bool.false_eq_true, ↓reduceIte, BackTree.writtenKeys,
                    List.nil_append] at hk
                  exact BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2 hne.2 hci hwf0 k hk
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew pOver pInt =>
            cases need with
            | postWrap _ n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                by_cases hall : (t₀.unfiredLeaves di).all (fun _ => false) = true
                · have hih : ∀ k' ∈ (t₀.partitionForChild (fun _ => false) di).writtenKeys, (m k').isSome = true :=
                    fun k' hk' => BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2.2.2 hne hci hwf0 k' hk'
                  rw [t₀.partitionForChild_eq_self_of_all_unfired _ di hall] at hih
                  cases postConv
                  · have hpold_nil : pOld = [] := by
                      cases hp : pOld with
                      | nil => rfl
                      | cons p tl =>
                        have hs := hih p.1 (hc.2.1 p (hp ▸ .head _))
                        have hd_p := (hpf rfl).1 p.1 (List.mem_map.mpr ⟨p, hp ▸ .head _, rfl⟩)
                        simp [hd_p] at hs
                    have hpover_nil : pOver = [] := List.eq_nil_iff_forall_not_mem.mpr fun k' hk' => by
                      have := hc.2.2.1 k' hk'; simp [hpold_nil] at this
                    have hpnew_nil : pNew = [] := by
                      cases hpn : pNew with
                      | nil => rfl
                      | cons a tl => exact absurd (hne_in (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold_nil])
                    simp only [hall, ↓reduceIte, BackTree.writtenKeys, hc.1, hpold_nil, hpover_nil,
                      hpnew_nil, List.map_nil, List.append_nil] at hk
                    rw [t₀.partitionForChild_eq_self_of_all_unfired _ di hall] at hk
                    exact hih k hk
                  · simp only [hall, ↓reduceIte, BackTree.writtenKeys, hc.1, List.append_nil,
                      List.mem_append, List.mem_map] at hk
                    rw [t₀.partitionForChild_eq_self_of_all_unfired _ di hall] at hk
                    rcases hk with (((h0 | hov) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
                    · exact hih k h0
                    · obtain ⟨p, hp, hpk⟩ := List.mem_map.mp (hc.2.2.1 k hov)
                      exact hpk ▸ hih p.1 (hc.2.1 p hp)
                    · exact hih p.1 (hc.2.1 p hp)
                    · rcases (hpt rfl).2 with ⟨hemp, hfired⟩ | ⟨hne_ov, _, hov⟩
                      · exact hfired p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
                      · obtain ⟨q, hq, hqp⟩ := List.mem_map.mp (hc.2.2.2.1 hne_ov p hp)
                        exact hqp ▸ hih q.1 (hc.2.1 q hq)
                · simp only [hall, Bool.false_eq_true, ↓reduceIte, BackTree.writtenKeys,
                    List.append_nil] at hk
                  exact BackTree.partitionForChild_false_writtenKeys_isSome hc.2.2.2.2 hne hci hwf0 k hk
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                exact BackTree.partitionForChild_false_writtenKeys_isSome
                  (t := t₀) (dm := di) hc hne hcons.2.2.2 hwf.2.2.2.2.2.2.2.2 k hk
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons

end WellFormedAndZeroIn

/-! ## Section 2: `BackTreePartitionSpec` & `BackTree_partition_of_spec` -/

section PartitionSpecAndConsumer

variable {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Pure Stage-2 multi-child partitionability contract for `(m, t, extScope, wireGroups)`:
    for any extending runtime map `m_st`, runtime mask `dm`, and wire-group-respecting
    child partition `childWireIns`, yields `owners` + `remSelfs` satisfying `MultiPartitionSafe`,
    zero-input fired-leaf invariant, per-child `BackTreePlan`, and `remSelfs` count conservation. -/
def BackTreePartitionSpec {ctx : PolyTyCtx Eff krate fd}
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

/-- Top-level Stage-2 Iris partition consumer built from `BackTreePartitionSpec`. -/
theorem BackTree_partition_of_spec
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    (t : BackTree ctx GF)
    (extScope : List (BackSlotKey × SymTy)) (wireGroups : List (List (BackSlotKey × SymTy)))
    (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
    (cancel remPairs : List (BackSlotKey × SymTy)) (childWireIns : List (List (BackSlotKey × SymTy)))
    (hspec : BackTreePartitionSpec m t extScope wireGroups)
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
        ⌜owners.length = childWireIns.length ∧
          remSelfs.length = childWireIns.length ∧
          dm.Matches t done ∧
          dm.ConsistentWith m t need unemOut ∧
          dm.WellFormedRun m t need unemOut ∧
          dm.ScopedNeedPres (t.stripFiredPosts dm) need ∧
          dm.UnfiredIdleAt m (t.stripFiredPosts dm) need ∧
          MultiPartitionSafe m owners dm (t.stripFiredPosts dm) need unemOut ∧
          (∀ u ∈ (t.stripFiredPosts dm).unfiredLeaves dm, u.inKeys ≠ [] ∨ u.firedSet = []) ∧
          (∀ (i : Nat) (hi1 : i < owners.length) (hi2 : i < remSelfs.length) (hi3 : i < childWireIns.length),
            let t_i := (t.stripFiredPosts dm).partitionForChild owners[i] dm
            let n_i := need.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
            let o_i := unemOut.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)
            BackTreePlan t_i remSelfs[i] n_i o_i ∧
            (∀ q, remSelfs[i].count q ≤ o_i.flatten.count q) ∧
            (∀ q, remSelfs[i].count q ≤ n_i.flatten.count q) ∧
            (∀ q ∈ n_i.flatten, m q.1 = none → q ∈ remSelfs[i] ∨ q ∈ childWireIns[i])) ∧
          (∀ q, (List.finRange remSelfs.length).foldr (fun idx acc => remSelfs[idx.val].count q + acc) 0 =
            cancel.count q)⌝ ∗
        t.stage1Post dm ∗
        [∗list] owns ∈ owners,
          BackTreeRun env ctx bridge L γt slotRes MSpecs m
            ((t.stripFiredPosts dm).partitionForChild owns dm)
            (need.partitionNeedForChild owns dm (t.stripFiredPosts dm))
            (unemOut.partitionNeedForChild owns dm (t.stripFiredPosts dm)) done := by
  refine (BackTreeRun_stripFiredPosts_mask env ctx bridge L γt slotRes MSpecs t m need unemOut done).trans ?_
  iintro ⟨%dm, %hm, Hstage, Hmask⟩
  icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask with ⟨%hcons_st, Hmask1⟩
  icases (BackTreeMaskRun.wellFormedRun env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask1 with ⟨%hwf_st, Hmask'⟩
  have hcons : dm.ConsistentWith m t need unemOut :=
    (BackDoneMask.ConsistentWith.stripFiredPosts m dm t need unemOut).mp hcons_st
  have hwf : dm.WellFormedRun m t need unemOut :=
    (BackDoneMask.WellFormedRun.stripFiredPosts m dm t need unemOut).mp hwf_st
  have hpres_st : dm.ScopedNeedPres (t.stripFiredPosts dm) need := hwf_st.scopedNeedPres
  have hm_st : dm.Matches (t.stripFiredPosts dm) done := BackDoneMask.Matches.stripFiredPosts hm
  have hunf_idle : dm.UnfiredIdleAt m t need :=
    BackDoneMask.UnfiredIdleAt.of_unfiredHasRem hunf_rem hrem_disj hm hcons hwf
  have hunf_idle_st : dm.UnfiredIdleAt m (t.stripFiredPosts dm) need :=
    (BackDoneMask.UnfiredIdleAt.stripFiredPosts m dm t need).mpr hunf_idle
  obtain ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, hunf, hper, hsum⟩ :=
    hspec m need unemOut done dm cancel childWireIns (SlotMapExtends.refl m)
      hcw_ne hzero hne_pre hm hcons hwf hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  iexists dm, owners, remSelfs
  isplitr
  · ipureintro; exact ⟨hlen_o, hlen_r, hm, hcons, hwf, hpres_st, hunf_idle_st, hsafe, hunf, hper, hsum⟩
  isplitl [Hstage]; · iexact Hstage
  iapply (BackTreeRun_partition_multiChild env ctx bridge L γt slotRes MSpecs (t.stripFiredPosts dm)
    m need unemOut done dm owners hm_st hcons_st hsafe (t.stripFiredPosts_hasStrippedDonePosts dm))
  iexact Hmask'

end PartitionSpecAndConsumer

/-! ## Section 3: `BackTreePartitionSpec` Base & Structural Combinators -/

section PartitionCombinators

variable {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec.extends {ctx : PolyTyCtx Eff krate fd}
    {m₁ m₂ : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hext : SlotMapExtends m₁ m₂)
    (hspec : BackTreePartitionSpec m₁ t extScope wireGroups) :
    BackTreePartitionSpec m₂ t extScope wireGroups := by
  intro m_st need_st unem_st done_st dm cancel_st childWireIns h12
  exact hspec m_st need_st unem_st done_st dm cancel_st childWireIns (hext.trans h12)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec.mono_ext {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {ext₁ ext₂ : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hsub : ∀ q ∈ ext₂, q ∈ ext₁)
    (hspec : BackTreePartitionSpec m t ext₁ wireGroups) :
    BackTreePartitionSpec m t ext₂ wireGroups := by
  intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  exact hspec m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd
    (fun q hq => (hext_cov q hq).imp id (fun h => h.imp id (hsub q)))
    hcov hgrp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec.mono_wireGroups {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wg₁ wg₂ : List (List (BackSlotKey × SymTy))}
    (hsub : ∀ g ∈ wg₁, g.length ≤ 1 ∨ ∃ g' ∈ wg₂, ∀ q ∈ g, q ∈ g')
    (hspec : BackTreePartitionSpec m t extScope wg₁) :
    BackTreePartitionSpec m t extScope wg₂ := by
  intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  apply hspec m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov
  intro g hg
  rcases hsub g hg with hlen | ⟨g', hg', hgg'⟩
  · cases g with
    | nil =>
      obtain ⟨wi, hwi⟩ := List.exists_mem_of_ne_nil childWireIns hcw_ne
      exact ⟨wi, hwi, fun _ h => by cases h⟩
    | cons q₀ tl =>
      cases tl with
      | nil =>
        by_cases hq : q₀ ∈ need_st.flatten ∧ m_st q₀.1 = none ∧ q₀ ∉ cancel_st
        · rcases hcov q₀ hq.1 with hsome | hc | ⟨wi, hwi, hqw⟩
          · simp [hq.2.1] at hsome
          · exact absurd hc hq.2.2
          · refine ⟨wi, hwi, fun q hq_mem _ _ _ => ?_⟩
            simp only [List.mem_singleton] at hq_mem; subst hq_mem; exact hqw
        · obtain ⟨wi, hwi⟩ := List.exists_mem_of_ne_nil childWireIns hcw_ne
          refine ⟨wi, hwi, fun q hq_mem hn hm0 hc => ?_⟩
          simp only [List.mem_singleton] at hq_mem; subst hq_mem
          exact absurd ⟨hn, hm0, hc⟩ hq
      | cons _ _ => simp at hlen
  · obtain ⟨wi, hwi, hmem⟩ := hgrp g' hg'
    exact ⟨wi, hwi, fun q hq hn hm0 hc => hmem q (hgg' q hq) hn hm0 hc⟩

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
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ => exact ⟨h.1.stripFiredPosts dl, h.2.stripFiredPosts dr⟩
            | _ => exact h
          | _ => exact h
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ => exact ⟨h.1.stripFiredPosts dl, h.2.stripFiredPosts dr⟩
            | _ => exact h
          | _ => exact h
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases need with
            | preWrap _ _ n_t => exact ⟨h.1, h.2.stripFiredPosts di⟩
            | _ => exact h
          | _ => exact h
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap _ _ n_t => exact BackTree.NoEmptyUnconvPre.stripFiredPosts di h
            | _ => exact h
          | _ => exact h
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap _ n_t => exact BackTree.NoEmptyUnconvPre.stripFiredPosts di h
            | _ => exact h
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
  | compose_left hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | compose_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2
  | seq_left hrem hs1 hs2 hni2 hni1 ho12 _ ih =>
    exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 ih
  | seq_right hrem hs1 hs2 hni2 hni1 ho12 _ _ ih1 ih2 =>
    exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 ih1 ih2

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
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _
            exact .preWrapFalse hdisj hu_sub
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
            change BackTreeUnblockedOut (.preWrap _ _ _ _ _ _) _ _ _ _ _
            exact .preWrapTrue hu_sub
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
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse hdisj hs hu_sub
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
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _
            exact .postWrapFalse_conv hs hu_sub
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
            change BackTreeUnblockedOut (.postWrap _ _ _ _ _ _) _ _ _ _ _
            exact .postWrapTrue hu_sub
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
            change BackTreeUnblockedOut (.scopedPreWrap _ _ _) _ _ _ _ _
            exact .scopedPreWrap hu_sub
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
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _
            exact .compose_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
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
            change BackTreeUnblockedOut (.compose _ _) _ _ _ _ _
            exact .compose_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2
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
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _
            exact .seq_left hrem hs1 hs2 hni2 hni1 ho12 hu_sub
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
            change BackTreeUnblockedOut (.seq _ _) _ _ _ _ _
            exact .seq_right hrem hs1 hs2 hni2 hni1 ho12 hu1 hu2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → BackTreePlan t.stripAllPosts remSelf nt ot
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _
  | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 =>
    .preWrapFalse _ _ _ _ _ hp.stripAllPosts h1 h2 h3 h4
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp =>
    .preWrapTrue _ _ _ _ _ hp.stripAllPosts
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 =>
    .postWrapFalse _ _ _ _ _ hp.stripAllPosts h1 h2 h3
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp =>
    .postWrapTrue _ _ _ _ _ hp.stripAllPosts
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt =>
    .scopedPreWrap _ _ cs_rem hp.stripAllPosts hcs hcnt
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
            cases hp with
            | compose_rlr h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
              exact .compose_rlr (h1.stripFiredPosts dl) (h2.stripFiredPosts dr)
                hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 (hu.stripFiredPosts dl)
          | _ => exact hp
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq _ _ =>
            cases hp with
            | seq h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
              exact .seq (h1.stripFiredPosts dl) (h2.stripFiredPosts dr)
                hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12
          | _ => exact hp
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ _ =>
            cases hp with
            | preWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 h4 =>
              exact .preWrapFalse _ _ _ _ _ (hp₀.stripFiredPosts di) h1 h2 h3 h4
            | preWrapTrue _ _ _ _ _ hp₀ =>
              exact .preWrapTrue _ _ _ _ _ (hp₀.stripFiredPosts di)
          | _ => exact hp
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap _ _ _ _ _ _ =>
            cases hp with
            | postWrapFalse _ _ _ _ _ hp₀ h1 h2 h3 =>
              exact .postWrapFalse _ _ _ _ _ (hp₀.stripFiredPosts di) h1 h2 h3
            | postWrapTrue _ _ _ _ _ hp₀ =>
              exact .postWrapTrue _ _ _ _ _ (hp₀.stripFiredPosts di)
          | _ => exact hp
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ _ =>
            cases hp with
            | scopedPreWrap _ _ cs_rem hp₀ hcs hcnt =>
              exact .scopedPreWrap _ _ cs_rem (hp₀.stripFiredPosts di) hcs hcnt
          | _ => exact hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.count_le_need {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → ∀ q, remSelf.count q ≤ nt.flatten.count q
  | .leaf _, _, _, _, .leaf _ _ _, _ => by simp
  | .bypass _ _ _, _, _, _, .bypass _ _ _ _ _, _ => by simp
  | .preWrap _ _ preOldIn preNewIn _ _, remSelf, _, _,
      .preWrapFalse _ _ _ _ _ hp hno _ _ hcnt, q => by
    have ih := hp.count_le_need q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : preOldIn.count q = 0 :=
        List.count_eq_zero.mpr fun hm => hno q hm (List.count_pos_iff.mp hrem)
      have hcntq := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢
      omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .preWrap _ _ _ _ _ _, _, _, _, .preWrapTrue _ _ _ _ _ hp, q => by
    simpa [BackKeyTree.flatten] using hp.count_le_need q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapFalse _ _ _ _ _ hp _ _ _, q => by
    simpa [BackKeyTree.flatten] using hp.count_le_need q
  | .postWrap _ _ _ _ _ _, _, _, _, .postWrapTrue _ _ _ _ _ hp, q => by
    simpa [BackKeyTree.flatten] using hp.count_le_need q
  | .scopedPreWrap _ _ _, remSelf, _, _, .scopedPreWrap _ _ cs_rem₀ hp hcs hcnt, q => by
    have ih := hp.count_le_need q
    by_cases hrem : 0 < remSelf.count q
    · have hq0 : (cs_rem₀.map fun c => (c.1, c.2.1)).count q = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩
          exact (hcs c hc).2.1 (heq ▸ List.count_pos_iff.mp hrem)
      have hq1 : (cs_rem₀.map fun c => (c.1, c.2.2)).count q = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c, hc, heq⟩
          exact (hcs c hc).2.2 (heq ▸ List.count_pos_iff.mp hrem)
      have hcntq := hcnt q
      simp only [BackKeyTree.flatten] at ih ⊢
      rw [hq0, hq1, Nat.add_zero, Nat.add_zero] at hcntq
      omega
    · simp only [Nat.not_lt, Nat.le_zero] at hrem; simp [hrem]
  | .compose _ _, _, _, _, .compose_rlr _ _ hrem _ _ hn1 hn2 _ _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega
  | .seq _ _, _, _, _, .seq _ _ hrem _ _ hn1 hn2 _ _ _, q => by
    have := hrem q; have := hn1 q; have := hn2 q
    simp only [BackKeyTree.flatten, List.count_append]; omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.hasOwnedUnfired_false_const {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      t.hasOwnedUnfired (fun _ => false) dm = false := fun t dm => by
  cases ho : t.hasOwnedUnfired (fun _ => false) dm with
  | false => rfl
  | true =>
    obtain ⟨u, _, hfu⟩ := (BackTree.hasOwnedUnfired_eq_true_iff _ t dm).mp ho
    cases hfu

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.partitionForChild_false {ctx : PolyTyCtx Eff krate fd}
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
          cases t with
          | bypass _ _ _ => exact .bypass _ _ _ _ _
          | _ => exact False.elim hm.2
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
                  have ih1 := BackTreePlan.partitionForChild_false hm.2.1 hne.1 hcons.1 hp1
                  have ih2 := BackTreePlan.partitionForChild_false hm.2.2 hne.2 hcons.2 hp2
                  have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const dl)
                  have hnil2 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.2 hcons.2 (t₂.hasOwnedUnfired_false_const dr)
                  exact .compose_rlr (edge₁ := []) (edge₂ := []) ih1 ih2
                    (fun _ => rfl)
                    (fun _ => by simp) (fun _ => by simp)
                    (fun _ => by simp) (fun _ => by simp)
                    (fun _ h => by cases h) (fun _ h => by cases h)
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
                  have ih1 := BackTreePlan.partitionForChild_false hm.2.1 hne.1 hcons.1 hp1
                  have ih2 := BackTreePlan.partitionForChild_false hm.2.2 hne.2 hcons.2 hp2
                  have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                    (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const dl)
                  exact .seq (edge₂ := []) ih1 ih2
                    (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                    (fun _ => by simp) (fun _ => by simp)
                    (fun _ h => by cases h) (fun _ h => by cases h)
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
                    cases hu : t₀.unfiredLeaves di with
                    | nil => rfl
                    | cons u _ => simp [hu] at hall
                  have ⟨hn0, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu_nil
                  have hconv_t : preConv = true := by
                    cases preConv
                    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 rfl))
                      have := (hpf rfl).2.1 p₀
                      rw [hn0, List.count_nil] at this
                      exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                    · rfl
                  subst hconv_t
                  have hnt_ext : n_t = n_ext := (hpt rfl).1
                  subst hnt_ext
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0
                  subst hcnil
                  have hall_top : ((BackTree.preWrap pre pNew pOld pF pInt t₀).unfiredLeaves
                      (.preWrap false di)).all (fun _ => false) = true := by
                    simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using hall
                  have hpart_t := t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall
                  have hpart_n := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false)
                    hm.2 hci (.inl rfl) hall
                  have hpart_o := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false)
                    hm.2 hci (.inr rfl) hall
                  simp only [hall, ↓reduceIte, beq_self_eq_true, Bool.or_true,
                    hpart_t, hpart_n, hpart_o]
                  exact hp
                · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                  cases hp with
                  | preWrapFalse _ _ _ _ _ hp₀ _ _ _ _ =>
                    have ih := BackTreePlan.partitionForChild_false hm.2 hne.2 hci hp₀
                    exact .seq (edge₂ := []) (.bypass _ _ _ _ _) ih
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                  | preWrapTrue _ _ _ _ _ hp₀ =>
                    have ih := BackTreePlan.partitionForChild_false hm.2 hne.2 hci hp₀
                    exact .seq (edge₂ := []) (.bypass _ _ _ _ _) ih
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
                    cases hu : t₀.unfiredLeaves di with
                    | nil => rfl
                    | cons u _ => simp [hu] at hall
                  have ⟨hn0, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil
                    (t := t₀) (dm := di) hne hci hu_nil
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
                        have hcnt := (hpf rfl).2.2.2 p
                        rw [hpold, hpnew, ho0, List.count_nil] at hcnt
                        have := List.count_pos_iff.mpr hp₀; omega
                    · rw [(hpt rfl).1]; exact ho0
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil hoext0
                  subst hcnil
                  have hpart_t := t₀.partitionForChild_eq_self_of_all_unfired (fun _ => false) di hall
                  have hpart_n := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false)
                    hm.2 hci (.inl rfl) hall
                  have hpart_o := BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false)
                    hm.2 hci (.inr rfl) hall
                  by_cases hc_o : (postConv || (o_ext == o_t)) = true
                  · have hoeq : o_ext = o_t := by
                      rcases Bool.or_eq_true_iff.mp hc_o with rfl | heqb
                      · exact (hpt rfl).1
                      · exact beq_iff_eq.mp heqb
                    simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_o,
                      hpart_t, hpart_n, hpart_o]
                    simpa [hoeq] using hp
                  · have hc_of : (postConv || (o_ext == o_t)) = false := Bool.eq_false_iff.mpr hc_o
                    simp only [hall, ↓reduceIte, Bool.false_or, beq_self_eq_true, hc_of,
                      Bool.false_eq_true, hpart_t, hpart_n, hpart_o]
                    exact hp
                · simp only [hall, Bool.false_eq_true, ↓reduceIte]
                  cases hp with
                  | postWrapFalse _ _ _ _ _ hp₀ _ _ _ =>
                    have ih := BackTreePlan.partitionForChild_false hm.2 hne hci hp₀
                    have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      (fun _ => false) hm.2 hci (t₀.hasOwnedUnfired_false_const di)
                    exact .seq (edge₂ := []) ih (.bypass _ _ _ _ _)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h)
                      (fun _ h => by rw [hnil0.2] at h; cases h)
                  | postWrapTrue _ _ _ _ _ hp₀ =>
                    have ih := BackTreePlan.partitionForChild_false hm.2 hne hci hp₀
                    have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      (fun _ => false) hm.2 hci (t₀.hasOwnedUnfired_false_const di)
                    exact .seq (edge₂ := []) ih (.bypass _ _ _ _ _)
                      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
                      (fun _ => by simp) (fun _ => by simp)
                      (fun _ h => by cases h) (fun _ h => by cases h)
                      (fun _ h => by rw [hnil0.2] at h; cases h)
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
                    cases hu : t₀.unfiredLeaves di with
                    | nil => rfl
                    | cons u _ => simp [hu] at hall
                  have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil
                    (t := t₀) (dm := di) hne hci hu_nil
                  have hcnil : cancel = [] := hp.remSelf_nil_of_out_nil ho0
                  subst hcnil
                  simp only [hall, Bool.true_or, ↓reduceIte,
                    t₀.partitionForChild_eq_self_of_all_unfired _ di hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inl rfl) hall,
                    BackKeyTree.partitionNeedForChild_of_all_owned (fun _ => false) hm.2 hci (.inr rfl) hall]
                  exact hp
                · simp only [hall, t₀.hasOwnedUnfired_false_const di, Bool.and_false, Bool.or_self]
                  cases hp with
                  | scopedPreWrap _ _ _ hp₀ _ _ =>
                    have ih := BackTreePlan.partitionForChild_false hm.2 hne hci hp₀
                    have hnil0 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      (fun _ => false) hm.2 hci (t₀.hasOwnedUnfired_false_const di)
                    exact .scopedPreWrap wrapFn cs [] ih (fun _ h => by cases h)
                      (fun q => by simp [hnil0.1])
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.partitionForChild_bypassReqs_sub {ctx : PolyTyCtx Eff krate fd}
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
            · rcases BackTree.partitionForChild_bypassReqs_sub owns hb1 with hbr | htb
              · by_cases hm2 : b ∈ t₂.ownedBypasses
                · exact Or.inr (Or.inr (t₂.ownedBypasses_sub_treeBypasses hm2))
                · exact Or.inl (Or.inl ⟨hbr, Bool.eq_false_iff.mpr fun h => hm2 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inl htb)
            · rcases BackTree.partitionForChild_bypassReqs_sub owns hb2 with hbr | htb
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
            · rcases BackTree.partitionForChild_bypassReqs_sub owns hb1 with hbr | htb
              · by_cases hm2 : b ∈ t₂.ownedBypasses
                · exact Or.inr (Or.inr (t₂.ownedBypasses_sub_treeBypasses hm2))
                · exact Or.inl (Or.inl ⟨hbr, Bool.eq_false_iff.mpr fun h => hm2 (List.contains_iff_mem.mp h)⟩)
              · exact Or.inr (Or.inl htb)
            · rcases BackTree.partitionForChild_bypassReqs_sub owns hb2 with hbr | htb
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
            · exact (BackTree.partitionForChild_bypassReqs_sub owns hb).imp id (.tail _)
            · rcases hb with ⟨rfl, _⟩ | ⟨hb0, _⟩
              · exact Or.inr (.head _)
              · exact (BackTree.partitionForChild_bypassReqs_sub owns hb0).imp id (.tail _)
          | _ => exact Or.inl hb
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew pOver _ =>
            by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hall, ↓reduceIte, Bool.false_eq_true, BackTree.bypassReqs,
                List.mem_append, List.mem_filter, List.mem_singleton] at hb
            · exact (BackTree.partitionForChild_bypassReqs_sub owns hb).imp id (.tail _)
            · rcases hb with ⟨hb0, _⟩ | ⟨rfl, _⟩
              · exact (BackTree.partitionForChild_bypassReqs_sub owns hb0).imp id (.tail _)
              · exact Or.inr (.head _)
          | _ => exact Or.inl hb
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.partitionForChild_bypassReqs_sub owns (t := t₀) (dm := di) hb
          | _ => exact Or.inl hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem finRange_filter_eq_length (n : Nat) (i₀ : Fin n) :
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
private theorem filter_finRange_owner_le_one {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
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
      have ha0 : a = i₀ := Classical.byContradiction fun hne => by
        simp [hne, hfalse] at ha
      have hb0 : b = i₀ := Classical.byContradiction fun hne => by
        simp [hne, hfalse] at hb
      exact absurd (ha0.trans hb0.symm) (fun he => hnd.1 (he ▸ .head _))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_finRange_owner_eq_one {ctx : PolyTyCtx Eff krate fd} (n : Nat) (i₀ : Fin n)
    (P : (BackLeaf ctx GF → Bool) → Bool)
    (hfalse : P (fun _ => false) = false) (htrue : P (fun _ => true) = true) :
    (((List.finRange n).map fun idx _ => decide (idx = i₀)).filter P).length = 1 := by
  rw [List.filter_map, List.length_map]
  have hfc : ((List.finRange n).filter (P ∘ fun idx _ => decide (idx = i₀))) =
      (List.finRange n).filter fun idx => decide (idx = i₀) :=
    List.filter_congr fun idx _ => by
      dsimp only [Function.comp_def]
      by_cases heq : idx = i₀
      · simp [heq, htrue]
      · simp [heq, hfalse]
  rw [hfc]
  exact finRange_filter_eq_length n i₀

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe_of_singleOwner {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {n : Nat} (i₀ : Fin n) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF →
      t.NoEmptyUnconvPre need →
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      dm.WellFormedRun m t need unemOut →
      MultiPartitionSafe m ((List.finRange n).map fun idx _ => decide (idx = i₀)) dm t need unemOut
  | dm, t, done, need, unemOut, hc, hne, hm, hcons, hwf => by
    let owners : List (BackLeaf ctx GF → Bool) :=
      (List.finRange n).map fun idx _ => decide (idx = i₀)
    unfold MultiPartitionSafe
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackDoneMask.WellFormedRun at hwf
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hwf ⊢
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            dsimp only [owners]
            rw [List.filter_map, List.length_map]
            exact finRange_filter_eq_length n i₀
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | bypass _ _ _ => trivial | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                have ih1 := MultiPartitionSafe_of_singleOwner i₀ hc.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.1
                have ih2 := MultiPartitionSafe_of_singleOwner i₀ hc.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2
                refine ⟨ih1, ih2, ?_, ?_⟩
                · intro owns how b hb
                  rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot, t₁.partitionForChild_all_true hm.2.1]
                    rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb
                    exact hwf.2.2.1 b hb
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hsome := BackTree.partitionForChild_false_writtenKeys_isSome
                      hc.1 hne.1 hcons.1 hwf.2.2.2.2.1
                    exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by
                      have hs := hsome k hw; simp [hnone] at hs))
                · intro owns how b hb
                  rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot, t₂.partitionForChild_all_true hm.2.2]
                    rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb
                    exact hwf.2.2.2.1 b hb
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hsome := BackTree.partitionForChild_false_writtenKeys_isSome
                      hc.2 hne.2 hcons.2 hwf.2.2.2.2.2
                    exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by
                      have hs := hsome k hw; simp [hnone] at hs))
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
                have ih1 := MultiPartitionSafe_of_singleOwner i₀ hc.2.1 hne.1 hm.2.1 hcons.1 hwf.2.2.2.2.2.2.1
                have ih2 := MultiPartitionSafe_of_singleOwner i₀ hc.2.2 hne.2 hm.2.2 hcons.2 hwf.2.2.2.2.2.2.2
                refine ⟨ih1, ih2, ?_, ?_, ?_⟩
                · intro owns how b hb
                  rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot, t₁.partitionForChild_all_true hm.2.1]
                    rw [hot, t₂.partitionForChild_all_true hm.2.2] at hb
                    exact hwf.2.2.1 b hb
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hsome := BackTree.partitionForChild_false_writtenKeys_isSome
                      hc.2.1 hne.1 hcons.1 hwf.2.2.2.2.2.2.1
                    exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by
                      have hs := hsome k hw; simp [hnone] at hs))
                · intro owns how b hb
                  rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot, t₂.partitionForChild_all_true hm.2.2]
                    rw [hot, t₁.partitionForChild_all_true hm.2.1] at hb
                    exact hwf.2.2.2.1 b hb
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hsome := BackTree.partitionForChild_false_writtenKeys_isSome
                      hc.2.2 hne.2 hcons.2 hwf.2.2.2.2.2.2.2
                    exact Or.inr (Or.inr (Or.inr fun k _ hnone hw => by
                      have hs := hsome k hw; simp [hnone] at hs))
                · intro owns how
                  rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot, t₁.partitionForChild_all_true hm.2.1, t₂.partitionForChild_all_true hm.2.2,
                      BackKeyTree.partitionNeedForChild_of_all_owned _ hm.2.1 hcons.1 (.inl rfl)
                        (List.all_eq_true.mpr fun _ _ => rfl)]
                    exact ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hnil1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      (fun _ => false) hm.2.1 hcons.1 (t₁.hasOwnedUnfired_false_const dl)
                    refine ⟨(fun p hp => by rw [hnil1.1] at hp; cases hp), fun k hk hmem => ?_⟩
                    have hk1 : k ∈ t₁.internalKeys := (t₁.partitionForChild_keys_sub _ dl).2.1 k hk
                    rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, hqk⟩
                    rcases t₂.partitionForChild_allOutKeys_sub_or_written (fun _ => false) dr hq with hq2 | hw2
                    · exact hwf.2.2.2.2.2.1 k hk1 (List.mem_map.mpr ⟨q, hq2, hqk⟩)
                    · exact hc.1 k hk1 (hqk ▸ hw2)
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
                rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2
                have ih0 := MultiPartitionSafe_of_singleOwner i₀ hc.2.2 hne.2 hm.2 hci hwf0
                refine ⟨ih0, fun hc_f => ⟨filter_finRange_owner_le_one n i₀
                  (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const di),
                  fun _ => ⟨hne.1 hc_f, filter_finRange_owner_eq_one n i₀
                    (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const di) ?_⟩⟩⟩
                cases hu : t₀.unfiredLeaves di with
                | nil =>
                  have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil hne.2 hci hu
                  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld (hne_in (hne.1 hc_f))
                  have := (hpf hc_f).2.1 p₀
                  rw [hn0, List.count_nil] at this
                  exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                | cons u₀ _ =>
                  exact (BackTree.hasOwnedUnfired_eq_true_iff _ t₀ di).mpr ⟨u₀, hu ▸ .head _, rfl⟩
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ pOld pNew pOver _ =>
            cases need with
            | postWrap _ n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, _, hpf, _, hci⟩
                have hwf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                have ih0 := MultiPartitionSafe_of_singleOwner i₀ hc.2.2.2.2 hne hm.2 hci hwf0
                refine ⟨ih0, fun hc_f => ?_, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                refine ⟨filter_finRange_owner_le_one n i₀
                    (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const di),
                  (fun hpold_ne => filter_finRange_owner_eq_one n i₀
                    (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const di) ?_),
                  (fun hpold_nil => List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
                    have := hc.2.2.1 k hk; simp [hpold_nil] at this),
                  fun owns how hall_f => ?_⟩
                · cases hu : t₀.unfiredLeaves di with
                  | nil =>
                    have ⟨_, ho0⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil
                      (t := t₀) (dm := di) hne hci hu
                    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld hpold_ne
                    have := (hpf hc_f).2.2.1 p₀
                    rw [ho0, List.count_nil] at this
                    exact absurd (List.count_pos_iff.mpr hp₀) (by omega)
                  | cons u₀ _ =>
                    exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr
                      ⟨u₀, hu ▸ .head _, rfl⟩
                · rw [List.mem_map] at how; rcases how with ⟨idx, _, rfl⟩
                  by_cases heq : idx = i₀
                  · exfalso
                    have hot : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => true := by
                      funext _; simp [heq]
                    rw [hot] at hall_f
                    simp at hall_f
                  · have hof : (fun (_ : BackLeaf ctx GF) => decide (idx = i₀)) = fun _ => false := by
                      funext _; simp [heq]
                    rw [hof]
                    have hsome := BackTree.partitionForChild_false_writtenKeys_isSome
                      hc.2.2.2.2 hne hci hwf0
                    exact Or.inr fun k _ hnone hw => by
                      have hs := hsome k hw; simp [hnone] at hs
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rcases hcons with ⟨rfl, _, _, hci⟩
                rcases hwf with ⟨_, _, _, hc_ni, hc_ao, hbp_g, _, _, hwf0⟩
                have ih0 := MultiPartitionSafe_of_singleOwner i₀ (t := t₀) (dm := di) hc hne hm.2 hci hwf0
                refine ⟨ih0, (fun ⟨c, _, hcm⟩ => filter_finRange_owner_eq_one n i₀
                  (fun owns => t₀.hasOwnedUnfired owns di) (t₀.hasOwnedUnfired_false_const di) ?_),
                  (fun c hc_m hmem => ?_), (fun owns _ b hb k hk hmem => ?_)⟩
                · cases hu : t₀.unfiredLeaves di with
                  | nil =>
                    have ⟨hn0, _⟩ := BackTree.unfiredLeaves_eq_nil_imp_need_unem_nil
                      (t := t₀) (dm := di) hne hci hu
                    rw [hn0] at hcm; cases hcm
                  | cons u₀ _ =>
                    exact (BackTree.hasOwnedUnfired_eq_true_iff (fun _ => true) t₀ di).mpr
                      ⟨u₀, hu ▸ .head _, rfl⟩
                · have hcnt := BackDoneMask.WellFormedRun.unemOut_count_le_allOutKeys
                    hm.2 hci hwf0 (c.1, c.2.2)
                  have hm_ao := List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hmem) hcnt)
                  exact hc_ao c hc_m (c.1, c.2.2) hm_ao rfl
                · rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc_m, rfl⟩
                  rcases t₀.partitionForChild_bypassReqs_sub owns hb with hreq | htb
                  · exact hbp_g b hreq c.1 hk (List.mem_map.mpr ⟨c, hc_m, rfl⟩)
                  · have hkd : c.1 ∈ b.firedKeys ∨ c.1 ∈ b.overOldPairs.map Prod.fst := by
                      simpa [BypassSig.doneKeys] using hk
                    have hg : c.1 ∈ t₀.guardKeys := by
                      rcases hkd with hfk | hop
                      · exact t₀.doneFiredKeys_sub_guardKeys ((t₀.treeBypasses_done_sub htb).1 c.1 hfk)
                      · rw [List.mem_map] at hop; rcases hop with ⟨p, hp, hpf⟩
                        have hp_g := t₀.postOldOutPairs_fst_sub_guardKeys
                          ((t₀.treeBypasses_done_sub htb).2 p hp)
                        rwa [hpf] at hp_g
                    exact hc_ni c hc_m (List.mem_append_right _ hg)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_add_eq_zero {α : Type} (f : α → Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x = 0) → xs.foldr (fun x acc => f x + acc) 0 = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.foldr_cons, h x (.head _), foldr_add_eq_zero f xs fun y hy => h y (.tail _ hy)]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_add_eq_of_filter_one {α : Type} (p : α → Bool) (f : α → Nat) (c : Nat) :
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
      rw [ht x (.head _) hpx, foldr_add_eq_zero f xs hxs, Nat.add_zero]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte] at hl
      rw [hf x (.head _) hpf, Nat.zero_add]
      exact foldr_add_eq_of_filter_one p f c xs hl
        (fun y hy => hf y (.tail _ hy)) (fun y hy => ht y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Any `CleanWF` tree whose external boundary `extScope` has at most 1 slot pair or sits inside
    a single `wireGroups` element admits a single-owner multi-child partition (`owners[i₀] = true`,
    all siblings `false`). -/
theorem BackTreePartitionSpec_of_cleanSingle {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (t : BackTree ctx GF)
    (extScope : List (BackSlotKey × SymTy))
    (wireGroups : List (List (BackSlotKey × SymTy)))
    (hclean : t.CleanWF)
    (hsingle : extScope.length ≤ 1 ∨ ∃ g ∈ wireGroups, ∀ q ∈ extScope, q ∈ g) :
    BackTreePartitionSpec m t extScope wireGroups := by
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
          cases hext : extScope with
          | nil => rw [hext] at hq0_ext; cases hq0_ext
          | cons a tl =>
            cases tl with
            | nil =>
              rw [hext, List.mem_singleton] at hq0_ext hq_ext
              rw [hq_ext, ← hq0_ext]; exact hqw
            | cons _ _ => simp [hext] at hlen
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
  have hsafe := MultiPartitionSafe_of_singleOwner i₀ hclean_st hne_st hm_st hcons_st hwf_st
  refine ⟨owners, remSelfs, hlen_o, hlen_r, hsafe,
    BackTree.stripFiredPosts_unfiredLeaves_inKeys_ne_or_firedSet_nil hzero hm hcons, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    have ho_eq : owners[i] = fun _ => decide ((⟨i, hi3⟩ : Fin childWireIns.length) = i₀) := by
      dsimp only [owners]; simp
    have hr_eq : remSelfs[i] = if (⟨i, hi3⟩ : Fin childWireIns.length) = i₀ then cancel_st else [] := by
      dsimp only [remSelfs]; simp
    by_cases heq : (⟨i, hi3⟩ : Fin childWireIns.length) = i₀
    · have hot : owners[i] = fun _ => true := by rw [ho_eq]; funext _; simp [heq]
      have hrt : remSelfs[i] = cancel_st := by rw [hr_eq]; simp [heq]
      have hival : i = i₀.val := congrArg Fin.val heq
      have ht_i : (t.stripFiredPosts dm).partitionForChild owners[i] dm = t.stripFiredPosts dm := by
        rw [hot]; exact (t.stripFiredPosts dm).partitionForChild_all_true hm_st
      have hn_i : need_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm) = need_st := by
        rw [hot]; exact BackKeyTree.partitionNeedForChild_of_all_owned _ hm_st hcons_st (.inl rfl)
          (List.all_eq_true.mpr fun _ _ => rfl)
      have ho_i : unem_st.partitionNeedForChild owners[i] dm (t.stripFiredPosts dm) = unem_st := by
        rw [hot]; exact BackKeyTree.partitionNeedForChild_of_all_owned _ hm_st hcons_st (.inr rfl)
          (List.all_eq_true.mpr fun _ _ => rfl)
      dsimp only; rw [ht_i, hn_i, ho_i, hrt]
      have hp_st := hplan.stripFiredPosts dm
      refine ⟨hp_st, hp_st.count_le_out, hp_st.count_le_need, fun q hq hqm => ?_⟩
      by_cases hqc : q ∈ cancel_st
      · exact Or.inl hqc
      · exact Or.inr (hival ▸ hi₀_cov q hq hqm hqc)
    · have hof : owners[i] = fun _ => false := by rw [ho_eq]; funext _; simp [heq]
      have hrf : remSelfs[i] = [] := by rw [hr_eq]; simp [heq]
      have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
        (fun _ => false) hm_st hcons_st ((t.stripFiredPosts dm).hasOwnedUnfired_false_const dm)
      dsimp only; rw [hof, hrf]
      refine ⟨BackTreePlan.partitionForChild_false hm_st hne_st hcons_st (hplan.stripFiredPosts dm),
        (fun q => by simp), (fun q => by simp), fun q hq _ => by rw [hnil.1] at hq; cases hq⟩
  · intro q
    let i₀' : Fin remSelfs.length := ⟨i₀.val, by rw [hlen_r]; exact i₀.isLt⟩
    refine foldr_add_eq_of_filter_one (fun idx => decide (idx = i₀'))
      (fun idx => remSelfs[idx.val].count q) (cancel_st.count q) (List.finRange remSelfs.length)
      (finRange_filter_eq_length remSelfs.length i₀') ?_ ?_
    · intro idx _ hpf
      have hne : idx.val ≠ i₀.val := fun h => by
        have : idx = i₀' := Fin.ext h
        simp [this] at hpf
      have hr : remSelfs[idx.val] = [] := by
        dsimp only [remSelfs]; simp [Fin.ext_iff, hne]
      simp [hr]
    · intro idx _ hpt
      have heqv : idx.val = i₀.val := by
        have := congrArg Fin.val (decide_eq_true_iff.mp hpt)
        exact this
      have hr : remSelfs[idx.val] = cancel_st := by
        dsimp only [remSelfs]; simp [Fin.ext_iff, heqv]
      rw [hr]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec_bypass {GF : BundledGFunctors} {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx)
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (ik : List BackSlotKey) (hik : ik = []) :
    BackTreePartitionSpec m (.bypass fn sig ik : BackTree ctx GF) [] [] :=
  BackTreePartitionSpec_of_cleanSingle m (.bypass fn sig ik) [] [] hik (Or.inl (by simp))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec_leaf {GF : BundledGFunctors} {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (hi : u.internalKeys = []) (ho : ∀ p ∈ u.outKeys, p.1 ∈ u.firedSet) (hf : u.firedSet ≠ []) :
    BackTreePartitionSpec m (.leaf u) u.inKeys (if u.inKeys.length ≤ 1 then [] else [u.inKeys]) := by
  refine BackTreePartitionSpec_of_cleanSingle m (.leaf u) u.inKeys _ ⟨hi, ho, fun h => absurd h hf⟩ ?_
  by_cases hlen : u.inKeys.length ≤ 1
  · exact Or.inl hlen
  · exact Or.inr ⟨u.inKeys, by simp [hlen], fun _ h => h⟩

end PartitionCombinators

end AbsPartitionSpec

end Aeneas.IrisWP
