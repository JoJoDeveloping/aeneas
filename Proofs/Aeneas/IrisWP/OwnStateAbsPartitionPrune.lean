/-
  Post-Partition Fired Zero-Leaf Pruning & Top-Level Consumer
  (`Aeneas.IrisWP.OwnStateAbsPartitionPrune`, Milestone `M47b`, Stage 3A).
 -/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartitionComb

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section PruneSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
  {krate : Crate} {fd : FunDecl}

/-! ## Section 1: `BackTree.pruneDoneZeroLeaves`, `BackDoneMask.pruneZero`, & `BackKeyTree.pruneZero` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Replace every zero-fired leaf (`u.firedSet = []`) inside an already-done subtree with
    an inert `.bypass u.fn { firedKeys := [], overOldPairs := [], idleInKeys := [] } u.internalKeys`. -/
noncomputable def BackTree.pruneAllZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackTree ctx GF
  | .leaf u =>
    if u.firedSet.isEmpty then
      .bypass u.fn { firedKeys := [], overOldPairs := [], idleInKeys := [] } u.internalKeys
    else .leaf u
  | .compose t₁ t₂ => .compose t₁.pruneAllZeroLeaves t₂.pruneAllZeroLeaves
  | .seq t₁ t₂ => .seq t₁.pruneAllZeroLeaves t₂.pruneAllZeroLeaves
  | .preWrap pre pNew pOld pF pInt t₀ => .preWrap pre pNew pOld pF pInt t₀.pruneAllZeroLeaves
  | .postWrap t₀ post pOld pNew pOver pInt => .postWrap t₀.pruneAllZeroLeaves post pOld pNew pOver pInt
  | .scopedPreWrap wrapFn cs t₀ => .scopedPreWrap wrapFn cs t₀.pruneAllZeroLeaves
  | .bypass fn sig ik => .bypass fn sig ik

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Replace every already-fired (`done = true`) zero-fired leaf (`u.firedSet = []`)
    along `dm` with an inert `.bypass`. -/
noncomputable def BackTree.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackDoneMask → BackTree ctx GF
  | t, dm =>
    if dm.isDone then t.pruneAllZeroLeaves
    else
      match dm, t with
      | .compose false dl dr, .compose t₁ t₂ =>
        .compose (t₁.pruneDoneZeroLeaves dl) (t₂.pruneDoneZeroLeaves dr)
      | .seq false dl dr, .seq t₁ t₂ =>
        .seq (t₁.pruneDoneZeroLeaves dl) (t₂.pruneDoneZeroLeaves dr)
      | .preWrap false di, .preWrap pre pNew pOld pF pInt t₀ =>
        .preWrap pre pNew pOld pF pInt (t₀.pruneDoneZeroLeaves di)
      | .postWrap false di, .postWrap t₀ post pOld pNew pOver pInt =>
        .postWrap (t₀.pruneDoneZeroLeaves di) post pOld pNew pOver pInt
      | .scopedPreWrap false di, .scopedPreWrap wrapFn cs t₀ =>
        .scopedPreWrap wrapFn cs (t₀.pruneDoneZeroLeaves di)
      | _, t => t

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Matching mask normalizer aligning with `BackTree.pruneDoneZeroLeaves`. -/
noncomputable def BackDoneMask.pruneZero {ctx : PolyTyCtx Eff krate fd} :
    BackDoneMask → BackTree ctx GF → BackDoneMask
  | dm, t =>
    if dm.isDone then (t.pruneAllZeroLeaves).fullDoneMask
    else
      match dm, t with
      | .compose false dl dr, .compose t₁ t₂ => .compose false (dl.pruneZero t₁) (dr.pruneZero t₂)
      | .seq false dl dr, .seq t₁ t₂ => .seq false (dl.pruneZero t₁) (dr.pruneZero t₂)
      | .preWrap false di, .preWrap _ _ _ _ _ t₀ => .preWrap false (di.pruneZero t₀)
      | .postWrap false di, .postWrap t₀ _ _ _ _ _ => .postWrap false (di.pruneZero t₀)
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ => .scopedPreWrap false (di.pruneZero t₀)
      | dm, _ => dm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Canonical done-subtree `BackKeyTree` with empty flattens matching `t`'s structure. -/
def BackTree.emptyKeyTree {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → BackKeyTree
  | .leaf _ | .bypass _ _ _ => .leaf []
  | .compose t₁ t₂ => .compose t₁.emptyKeyTree t₂.emptyKeyTree
  | .seq t₁ t₂ => .seq t₁.emptyKeyTree t₂.emptyKeyTree
  | .preWrap _ _ _ _ _ t₀ => .preWrap true t₀.emptyKeyTree t₀.emptyKeyTree
  | .postWrap t₀ _ _ _ _ _ => .postWrap true t₀.emptyKeyTree t₀.emptyKeyTree
  | .scopedPreWrap _ _ t₀ => .scopedPreWrap t₀.emptyKeyTree t₀.emptyKeyTree

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.emptyKeyTree_flatten {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.emptyKeyTree.flatten = []
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.emptyKeyTree, BackKeyTree.flatten, t₁.emptyKeyTree_flatten, t₂.emptyKeyTree_flatten]
  | .preWrap _ _ _ _ _ t₀ | .postWrap t₀ _ _ _ _ _ | .scopedPreWrap _ _ t₀ =>
    t₀.emptyKeyTree_flatten

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.emptyKeyTree_pruneAllZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.pruneAllZeroLeaves.emptyKeyTree = t.emptyKeyTree
  | .leaf u => by unfold BackTree.pruneAllZeroLeaves; split <;> rfl
  | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree,
      t₁.emptyKeyTree_pruneAllZeroLeaves, t₂.emptyKeyTree_pruneAllZeroLeaves]
  | .preWrap _ _ _ _ _ t₀ | .postWrap t₀ _ _ _ _ _ | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, t₀.emptyKeyTree_pruneAllZeroLeaves]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Done-subtree `BackKeyTree` normalizer matching `BackTree.pruneAllZeroLeaves`. -/
def BackKeyTree.pruneAllZero {ctx : PolyTyCtx Eff krate fd} :
    BackKeyTree → BackTree ctx GF → BackKeyTree
  | k, .leaf u => if u.firedSet.isEmpty then .leaf [] else k
  | .compose k₁ k₂, .compose t₁ t₂ => .compose (k₁.pruneAllZero t₁) (k₂.pruneAllZero t₂)
  | .seq k₁ k₂, .seq t₁ t₂ => .seq (k₁.pruneAllZero t₁) (k₂.pruneAllZero t₂)
  | .preWrap c k_ext k_t, .preWrap _ _ _ _ _ t₀ =>
    if k_ext != k_t then .preWrap true t₀.emptyKeyTree t₀.emptyKeyTree
    else
      let k_t' := k_t.pruneAllZero t₀
      .preWrap c k_t' k_t'
  | .postWrap c k_ext k_t, .postWrap t₀ _ _ _ _ _ =>
    if k_ext != k_t then .postWrap true t₀.emptyKeyTree t₀.emptyKeyTree
    else
      let k_t' := k_t.pruneAllZero t₀
      .postWrap c k_t' k_t'
  | .scopedPreWrap k_ext k_t, .scopedPreWrap _ _ t₀ =>
    if k_ext != k_t then .scopedPreWrap t₀.emptyKeyTree t₀.emptyKeyTree
    else
      let k_t' := k_t.pruneAllZero t₀
      .scopedPreWrap k_t' k_t'
  | k, _ => k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Matching `BackKeyTree` normalizer collapsing done zero-fired leaves to `.leaf []`. -/
def BackKeyTree.pruneZero {ctx : PolyTyCtx Eff krate fd} :
    BackKeyTree → BackDoneMask → BackTree ctx GF → BackKeyTree
  | k, dm, t =>
    if dm.isDone then k.pruneAllZero t
    else
      match dm, t, k with
      | .compose false dl dr, .compose t₁ t₂, .compose k₁ k₂ =>
        .compose (k₁.pruneZero dl t₁) (k₂.pruneZero dr t₂)
      | .seq false dl dr, .seq t₁ t₂, .seq k₁ k₂ =>
        .seq (k₁.pruneZero dl t₁) (k₂.pruneZero dr t₂)
      | .preWrap false di, .preWrap _ _ _ _ _ t₀, .preWrap c k_ext k_t =>
        let k_t' := k_t.pruneZero di t₀
        .preWrap c (if k_ext == k_t then k_t' else k_ext) k_t'
      | .postWrap false di, .postWrap t₀ _ _ _ _ _, .postWrap c k_ext k_t =>
        let k_t' := k_t.pruneZero di t₀
        .postWrap c (if k_ext == k_t then k_t' else k_ext) k_t'
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀, .scopedPreWrap k_ext k_t =>
        let k_t' := k_t.pruneZero di t₀
        .scopedPreWrap (if k_ext == k_t then k_t' else k_ext) k_t'
      | _, _, k => k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Mask transformation mirroring `BackTree.partitionForChild`. -/
def BackTree.partitionMask {ctx : PolyTyCtx Eff krate fd}
    (t : BackTree ctx GF) (owns : BackLeaf ctx GF → Bool) (dm : BackDoneMask) : BackDoneMask :=
  if dm.isDone then dm
  else
    match dm, t with
    | .leaf false, .leaf u => if owns u then .leaf false else .bypass false
    | .compose false dl dr, .compose t₁ t₂ =>
      .compose false (t₁.partitionMask owns dl) (t₂.partitionMask owns dr)
    | .seq false dl dr, .seq t₁ t₂ =>
      .seq false (t₁.partitionMask owns dl) (t₂.partitionMask owns dr)
    | .preWrap false di, .preWrap _ _ _ _ _ t₀ =>
      if (t₀.unfiredLeaves di).all owns then .preWrap false (t₀.partitionMask owns di)
      else .seq false (.bypass false) (t₀.partitionMask owns di)
    | .postWrap false di, .postWrap t₀ _ _ _ _ _ =>
      if (t₀.unfiredLeaves di).all owns then .postWrap false (t₀.partitionMask owns di)
      else .seq false (t₀.partitionMask owns di) (.bypass false)
    | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ =>
      .scopedPreWrap false (t₀.partitionMask owns di)
    | dm, _ => dm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.fullDoneMask_isDone {ctx : PolyTyCtx Eff krate fd} (t : BackTree ctx GF) :
    t.fullDoneMask.isDone = true :=
  t.fullDoneMask_matches.isDone

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.pruneZero_isDone {ctx : PolyTyCtx Eff krate fd} :
    ∀ (dm : BackDoneMask) (t : BackTree ctx GF), (dm.pruneZero t).isDone = dm.isDone := by
  intro dm t
  unfold BackDoneMask.pruneZero
  by_cases hd : dm.isDone = true
  · simp [hd, BackTree.fullDoneMask_isDone]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases dm with
    | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | compose b _ _ => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | seq b _ _ => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | preWrap b _ => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | postWrap b _ => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | scopedPreWrap b _ => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneAllZeroLeaves_fn {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.pruneAllZeroLeaves.fn = t.fn
  | .leaf u => by unfold BackTree.pruneAllZeroLeaves; split <;> rfl
  | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by simp [BackTree.pruneAllZeroLeaves, BackTree.fn, t₁.pruneAllZeroLeaves_fn, t₂.pruneAllZeroLeaves_fn]
  | .seq t₁ t₂ => by simp [BackTree.pruneAllZeroLeaves, BackTree.fn, t₁.pruneAllZeroLeaves_fn, t₂.pruneAllZeroLeaves_fn]
  | .preWrap _ _ _ _ _ t₀ => by simp [BackTree.pruneAllZeroLeaves, BackTree.fn, t₀.pruneAllZeroLeaves_fn]
  | .postWrap t₀ _ _ _ _ _ => by simp [BackTree.pruneAllZeroLeaves, BackTree.fn, t₀.pruneAllZeroLeaves_fn]
  | .scopedPreWrap _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_fn {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.pruneDoneZeroLeaves dm).fn = t.fn := by
  intro t dm
  induction dm generalizing t with
  | leaf b => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t <;> rfl
  | bypass b => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t <;> rfl
  | compose b dl dr ihl ihr => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t with
      | compose t₁ t₂ =>
        simp only [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          BackTree.fn, ihl t₁, ihr t₂]
      | _ => rfl
  | seq b dl dr ihl ihr => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t with
      | seq t₁ t₂ =>
        simp only [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          BackTree.fn, ihl t₁, ihr t₂]
      | _ => rfl
  | preWrap b di ih => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t with
      | preWrap _ _ _ _ _ t₀ =>
        simp only [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          BackTree.fn, ih t₀]
      | _ => rfl
  | postWrap b di ih => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t with
      | postWrap t₀ _ _ _ _ _ =>
        simp only [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          BackTree.fn, ih t₀]
      | _ => rfl
  | scopedPreWrap b _ _ => cases b with
    | true => simp [BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone, t.pruneAllZeroLeaves_fn]
    | false => cases t <;> rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_unfiredLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.pruneDoneZeroLeaves dm).unfiredLeaves (dm.pruneZero t) = t.unfiredLeaves dm := by
  intro t dm
  unfold BackTree.unfiredLeaves
  rw [BackDoneMask.pruneZero_isDone]
  by_cases hd : dm.isDone = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases dm with
    | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
    | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose t₁ t₂ =>
        simp only [BackTree.pruneDoneZeroLeaves_unfiredLeaves t₁ dl,
          BackTree.pruneDoneZeroLeaves_unfiredLeaves t₂ dr]
      | _ => rfl
    | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq t₁ t₂ =>
        simp only [BackTree.pruneDoneZeroLeaves_unfiredLeaves t₁ dl,
          BackTree.pruneDoneZeroLeaves_unfiredLeaves t₂ dr]
      | _ => rfl
    | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ t₀ => exact BackTree.pruneDoneZeroLeaves_unfiredLeaves t₀ di
      | _ => rfl
    | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap t₀ _ _ _ _ _ => exact BackTree.pruneDoneZeroLeaves_unfiredLeaves t₀ di
      | _ => rfl
    | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ t₀ => exact BackTree.pruneDoneZeroLeaves_unfiredLeaves t₀ di
      | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneAllZeroLeaves_zeroFiredLeafInKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.pruneAllZeroLeaves.zeroFiredLeafInKeys = []
  | .leaf u => by
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.zeroFiredLeafInKeys]
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.zeroFiredLeafInKeys]
  | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by
    simp [BackTree.pruneAllZeroLeaves, BackTree.zeroFiredLeafInKeys,
      t₁.pruneAllZeroLeaves_zeroFiredLeafInKeys, t₂.pruneAllZeroLeaves_zeroFiredLeafInKeys]
  | .seq t₁ t₂ => by
    simp [BackTree.pruneAllZeroLeaves, BackTree.zeroFiredLeafInKeys,
      t₁.pruneAllZeroLeaves_zeroFiredLeafInKeys, t₂.pruneAllZeroLeaves_zeroFiredLeafInKeys]
  | .preWrap _ _ _ _ _ t₀ => t₀.pruneAllZeroLeaves_zeroFiredLeafInKeys
  | .postWrap t₀ _ _ _ _ _ => t₀.pruneAllZeroLeaves_zeroFiredLeafInKeys
  | .scopedPreWrap _ _ t₀ => t₀.pruneAllZeroLeaves_zeroFiredLeafInKeys

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private def BackTree.KeysEqv {ctx : PolyTyCtx Eff krate fd} (t' t : BackTree ctx GF) : Prop :=
  t'.firedSet = t.firedSet ∧
  t'.internalKeys = t.internalKeys ∧
  t'.writtenKeys = t.writtenKeys ∧
  t'.allOutKeys = t.allOutKeys ∧
  t'.allOutKeyTree = t.allOutKeyTree ∧
  t'.doneFiredKeys = t.doneFiredKeys ∧
  t'.postOldOutPairs = t.postOldOutPairs ∧
  t'.removedOutPairs = t.removedOutPairs ∧
  (∀ k ∈ t'.guardKeys, k ∈ t.guardKeys) ∧
  (∀ k ∈ t'.guardInKeys, k ∈ t.guardInKeys) ∧
  (∀ b ∈ t'.rawOwnedBypasses, b ∈ t.rawOwnedBypasses) ∧
  (∀ b ∈ t.rawOwnedBypasses, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t'.rawOwnedBypasses) ∧
  (∀ b ∈ t'.ownedBypasses, b ∈ t.ownedBypasses) ∧
  (∀ b ∈ t.ownedBypasses, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t'.ownedBypasses) ∧
  (∀ b ∈ t'.bypassReqs, (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t.bypassReqs)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_pair_step {ks : List BypassSig} {b : BypassSig}
    (hb : (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ ks)
    {own' own : List BypassSig}
    (hob' : ∀ x ∈ own, (x.firedKeys = [] ∧ x.overOldPairs = []) ∨ x ∈ own')
    (hnot : (!own'.contains b) = true) :
    (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ (b ∈ ks ∧ (!own.contains b) = true) := by
  rcases hb with hd | hk
  · exact Or.inl hd
  · by_cases hm : b ∈ own
    · rcases hob' b hm with hd2 | hm'
      · exact Or.inl hd2
      · rw [List.contains_iff_mem.mpr hm'] at hnot; cases hnot
    · exact Or.inr ⟨hk, by simp [hm]⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.KeysEqv.compose {ctx : PolyTyCtx Eff krate fd}
    {t₁' t₁ t₂' t₂ : BackTree ctx GF} (h1 : t₁'.KeysEqv t₁) (h2 : t₂'.KeysEqv t₂) :
    (BackTree.compose t₁' t₂').KeysEqv (.compose t₁ t₂) := by
  obtain ⟨f1, i1, w1, ao1, aot1, df1, po1, ro1, gk1, gi1, rb1, rb1', ob1, ob1', br1⟩ := h1
  obtain ⟨f2, i2, w2, ao2, aot2, df2, po2, ro2, gk2, gi2, rb2, rb2', ob2, ob2', br2⟩ := h2
  refine ⟨by simp [BackTree.firedSet, f1, f2], by simp [BackTree.internalKeys, i1, i2],
    by simp [BackTree.writtenKeys, w1, w2], by simp [BackTree.allOutKeys, ao1, ao2],
    by simp [BackTree.allOutKeyTree, aot1, aot2], by simp [BackTree.doneFiredKeys, df1, df2],
    by simp [BackTree.postOldOutPairs, po1, po2], by simp [BackTree.removedOutPairs, ro1, ro2],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [BackTree.guardKeys, List.mem_append] at hk ⊢; exact hk.imp (gk1 k) (gk2 k)
  · intro k hk; simp only [BackTree.guardInKeys, List.mem_append] at hk ⊢; exact hk.imp (gi1 k) (gi2 k)
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
    exact hb.imp (fun h => ⟨rb1 b h.1, h.2⟩) (fun h => ⟨rb2 b h.1, h.2⟩)
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
    rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
    · exact (rb1' b h1).imp id fun h => Or.inl ⟨h, hall⟩
    · exact (rb2' b h2).imp id fun h => Or.inr ⟨h, hall⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
    exact hb.imp (fun h => ⟨ob1 b h.1, h.2⟩) (fun h => ⟨ob2 b h.1, h.2⟩)
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
    rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
    · exact (ob1' b h1).imp id fun h => Or.inl ⟨h, hall⟩
    · exact (ob2' b h2).imp id fun h => Or.inr ⟨h, hall⟩
  · intro b hb; simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter] at hb ⊢
    rcases hb with ⟨h1, hnot2⟩ | ⟨h2, hnot1⟩
    · exact (bypassReqs_pair_step (br1 b h1) ob2' hnot2).imp id Or.inl
    · exact (bypassReqs_pair_step (br2 b h2) ob1' hnot1).imp id Or.inr

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.KeysEqv.seq {ctx : PolyTyCtx Eff krate fd}
    {t₁' t₁ t₂' t₂ : BackTree ctx GF} (h1 : t₁'.KeysEqv t₁) (h2 : t₂'.KeysEqv t₂) :
    (BackTree.seq t₁' t₂').KeysEqv (.seq t₁ t₂) := by
  obtain ⟨f1, i1, w1, ao1, aot1, df1, po1, ro1, gk1, gi1, rb1, rb1', ob1, ob1', br1⟩ := h1
  obtain ⟨f2, i2, w2, ao2, aot2, df2, po2, ro2, gk2, gi2, rb2, rb2', ob2, ob2', br2⟩ := h2
  refine ⟨by simp [BackTree.firedSet, f1, f2], by simp [BackTree.internalKeys, i1, i2],
    by simp [BackTree.writtenKeys, w1, w2], by simp [BackTree.allOutKeys, ao1, ao2],
    by simp [BackTree.allOutKeyTree, aot1, aot2], by simp [BackTree.doneFiredKeys, df1, df2],
    by simp [BackTree.postOldOutPairs, po1, po2], by simp [BackTree.removedOutPairs, ro1, ro2],
    (fun k hk => by simp only [BackTree.guardKeys, List.mem_append] at hk ⊢; exact hk.imp (gk1 k) (gk2 k)),
    (fun k hk => by simp only [BackTree.guardInKeys, List.mem_append] at hk ⊢; exact hk.imp (gi1 k) (gi2 k)),
    (fun b hb => by simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
                    exact hb.imp (fun h => ⟨rb1 b h.1, h.2⟩) (fun h => ⟨rb2 b h.1, h.2⟩)),
    (fun b hb => by simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
                    rcases hb with ⟨h, ha⟩ | ⟨h, ha⟩
                    · exact (rb1' b h).imp id fun x => Or.inl ⟨x, ha⟩
                    · exact (rb2' b h).imp id fun x => Or.inr ⟨x, ha⟩),
    (fun b hb => by simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
                    exact hb.imp (fun h => ⟨ob1 b h.1, h.2⟩) (fun h => ⟨ob2 b h.1, h.2⟩)),
    (fun b hb => by simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter, w1, w2] at hb ⊢
                    rcases hb with ⟨h, ha⟩ | ⟨h, ha⟩
                    · exact (ob1' b h).imp id fun x => Or.inl ⟨x, ha⟩
                    · exact (ob2' b h).imp id fun x => Or.inr ⟨x, ha⟩),
    (fun b hb => by simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter] at hb ⊢
                    rcases hb with ⟨h, hn⟩ | ⟨h, hn⟩
                    · exact (bypassReqs_pair_step (br1 b h) ob2' hn).imp id Or.inl
                    · exact (bypassReqs_pair_step (br2 b h) ob1' hn).imp id Or.inr)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.KeysEqv.preWrap {ctx : PolyTyCtx Eff krate fd}
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (pNew pOld : List (BackSlotKey × SymTy)) (pF pInt : List BackSlotKey)
    {t₀' t₀ : BackTree ctx GF} (h0 : t₀'.KeysEqv t₀) :
    (BackTree.preWrap pre pNew pOld pF pInt t₀').KeysEqv (.preWrap pre pNew pOld pF pInt t₀) := by
  obtain ⟨f, i, w, ao, aot, df, po, ro, gk, gi, rb, rb', ob, ob', br⟩ := h0
  refine ⟨by simp [BackTree.firedSet, f], by simp [BackTree.internalKeys, i],
    by simp [BackTree.writtenKeys, w], by simp [BackTree.allOutKeys, ao],
    by simp [BackTree.allOutKeyTree, aot], by simp [BackTree.doneFiredKeys, df],
    by simp [BackTree.postOldOutPairs, po], by simp [BackTree.removedOutPairs, ro],
    ?_, ?_, ?_, ?_, ?_, ?_, br⟩
  · intro k hk; simp only [BackTree.guardKeys, List.mem_append, List.mem_flatMap, List.mem_filter] at hk ⊢
    rcases hk with (h1 | h2) | ⟨b, ⟨hb, hall⟩, hkb⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (gk k h2))
    · exact Or.inr ⟨b, ⟨rb b hb, hall⟩, hkb⟩
  · intro k hk; simp only [BackTree.guardInKeys, List.mem_append, List.mem_flatMap, List.mem_filter] at hk ⊢
    rcases hk with h1 | ⟨b, ⟨hb, hall⟩, hkb⟩
    · exact Or.inl (gi k h1)
    · exact Or.inr ⟨b, ⟨rb b hb, hall⟩, hkb⟩
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb ⊢
    rcases hb with rfl | ⟨h1, hall⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rb b h1, hall⟩
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb ⊢
    rcases hb with rfl | ⟨h1, hall⟩
    · exact Or.inr (Or.inl rfl)
    · exact (rb' b h1).imp id fun h => Or.inr ⟨h, hall⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
    rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
    · exact Or.inl ⟨ob b h1, hall⟩
    · exact Or.inr ⟨rb b h2, hall⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb ⊢
    rcases hb with ⟨h1, hall⟩ | ⟨h2, hall⟩
    · exact (ob' b h1).imp id fun h => Or.inl ⟨h, hall⟩
    · exact (rb' b h2).imp id fun h => Or.inr ⟨h, hall⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.KeysEqv.postWrap {ctx : PolyTyCtx Eff krate fd}
    (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (pOld pNew : List (BackSlotKey × SymTy)) (pOver pInt : List BackSlotKey)
    {t₀' t₀ : BackTree ctx GF} (h0 : t₀'.KeysEqv t₀) :
    (BackTree.postWrap t₀' post pOld pNew pOver pInt).KeysEqv (.postWrap t₀ post pOld pNew pOver pInt) := by
  obtain ⟨f, i, w, ao, aot, df, po, ro, gk, gi, rb, rb', ob, ob', br⟩ := h0
  refine ⟨by simp [BackTree.firedSet, f], by simp [BackTree.internalKeys, i],
    by simp [BackTree.writtenKeys, w], by simp only [BackTree.allOutKeys, ao],
    by simp only [BackTree.allOutKeyTree, ao, aot], by simp [BackTree.doneFiredKeys, df],
    by simp [BackTree.postOldOutPairs, po], by simp [BackTree.removedOutPairs, ro],
    ?_, gi, ?_, ?_, ?_, ?_, br⟩
  · intro k hk; simp only [BackTree.guardKeys, List.mem_append] at hk ⊢
    rcases hk with (h1 | h2) | h3
    · exact Or.inl (Or.inl (gk k h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢; exact ⟨rb b hb.1, hb.2⟩
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢
    exact (rb' b hb.1).imp id fun h => ⟨h, hb.2⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb ⊢
    rcases hb with rfl | ⟨h1, hall⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ob b h1, hall⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb ⊢
    rcases hb with rfl | ⟨h1, hall⟩
    · exact Or.inr (Or.inl rfl)
    · exact (ob' b h1).imp id fun h => Or.inr ⟨h, hall⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.KeysEqv.scopedPreWrap {ctx : PolyTyCtx Eff krate fd}
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (cs : List (BackSlotKey × SymTy × SymTy))
    {t₀' t₀ : BackTree ctx GF} (h0 : t₀'.KeysEqv t₀) :
    (BackTree.scopedPreWrap wrapFn cs t₀').KeysEqv (.scopedPreWrap wrapFn cs t₀) := by
  obtain ⟨f, i, w, ao, aot, df, po, ro, gk, gi, rb, rb', ob, ob', br⟩ := h0
  refine ⟨f, i, w, ao, (by simp [BackTree.allOutKeyTree, aot]), df, po, ro, gk, gi, ?_, ?_, ?_, ?_, br⟩
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢
    exact ⟨rb b hb.1, hb.2⟩
  · intro b hb; simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb ⊢
    exact (rb' b hb.1).imp id fun h => ⟨h, hb.2⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_filter] at hb ⊢; exact ⟨ob b hb.1, hb.2⟩
  · intro b hb; simp only [BackTree.ownedBypasses, List.mem_filter] at hb ⊢
    exact (ob' b hb.1).imp id fun h => ⟨h, hb.2⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneAllZeroLeaves_keys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF →
      t.pruneAllZeroLeaves.firedSet = t.firedSet ∧
      t.pruneAllZeroLeaves.internalKeys = t.internalKeys ∧
      t.pruneAllZeroLeaves.writtenKeys = t.writtenKeys ∧
      t.pruneAllZeroLeaves.allOutKeys = t.allOutKeys ∧
      t.pruneAllZeroLeaves.allOutKeyTree = t.allOutKeyTree ∧
      t.pruneAllZeroLeaves.doneFiredKeys = t.doneFiredKeys ∧
      t.pruneAllZeroLeaves.postOldOutPairs = t.postOldOutPairs ∧
      t.pruneAllZeroLeaves.removedOutPairs = t.removedOutPairs ∧
      (∀ k ∈ t.pruneAllZeroLeaves.guardKeys, k ∈ t.guardKeys) ∧
      (∀ k ∈ t.pruneAllZeroLeaves.guardInKeys, k ∈ t.guardInKeys) ∧
      (∀ b ∈ t.pruneAllZeroLeaves.rawOwnedBypasses, b ∈ t.rawOwnedBypasses) ∧
      (∀ b ∈ t.rawOwnedBypasses,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t.pruneAllZeroLeaves.rawOwnedBypasses) ∧
      (∀ b ∈ t.pruneAllZeroLeaves.ownedBypasses, b ∈ t.ownedBypasses) ∧
      (∀ b ∈ t.ownedBypasses,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t.pruneAllZeroLeaves.ownedBypasses) ∧
      (∀ b ∈ t.pruneAllZeroLeaves.bypassReqs,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t.bypassReqs)
  | .leaf u, hc => by
    by_cases hfs : u.firedSet.isEmpty
    · have hfnil : u.firedSet = [] := List.isEmpty_iff.mp hfs
      have honil : u.outKeys = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
        have := hc.2.1 p hp; simp [hfnil] at this
      dsimp only [BackTree.pruneAllZeroLeaves]
      simp only [hfs, ↓reduceIte]
      simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackLeaf.writtenKeys, BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.doneFiredKeys,
        BackTree.postOldOutPairs, BackTree.removedOutPairs, BackTree.guardKeys, BackTree.guardInKeys,
        BackTree.rawOwnedBypasses, BackTree.ownedBypasses, BackTree.bypassReqs,
        hfnil, honil, List.map_nil, List.append_nil]
      refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        (fun _ h => h), (fun _ h => h), (fun _ h => by cases h), ?_,
        (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
      · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact Or.inl ⟨rfl, rfl⟩
      · intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact Or.inl ⟨rfl, rfl⟩
    · dsimp only [BackTree.pruneAllZeroLeaves]; simp only [hfs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        (fun _ h => h), (fun _ h => h), (fun _ h => h), (fun _ h => Or.inr h),
        (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => Or.inr h)⟩
  | .bypass _ _ _, _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => h), (fun _ h => h),
      (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => Or.inr h)⟩
  | .compose t₁ t₂, hc =>
    BackTree.KeysEqv.compose (t₁.pruneAllZeroLeaves_keys hc.1) (t₂.pruneAllZeroLeaves_keys hc.2)
  | .seq t₁ t₂, hc =>
    BackTree.KeysEqv.seq (t₁.pruneAllZeroLeaves_keys hc.2.1) (t₂.pruneAllZeroLeaves_keys hc.2.2)
  | .preWrap pre pNew pOld pF pInt t₀, hc =>
    BackTree.KeysEqv.preWrap pre pNew pOld pF pInt (t₀.pruneAllZeroLeaves_keys hc.2.2)
  | .postWrap t₀ post pOld pNew pOver pInt, hc =>
    BackTree.KeysEqv.postWrap post pOld pNew pOver pInt (t₀.pruneAllZeroLeaves_keys hc.2.2.2.2)
  | .scopedPreWrap wrapFn cs t₀, hc =>
    BackTree.KeysEqv.scopedPreWrap wrapFn cs (t₀.pruneAllZeroLeaves_keys hc)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_keys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask), t.CleanWF →
      (t.pruneDoneZeroLeaves dm).firedSet = t.firedSet ∧
      (t.pruneDoneZeroLeaves dm).internalKeys = t.internalKeys ∧
      (t.pruneDoneZeroLeaves dm).writtenKeys = t.writtenKeys ∧
      (t.pruneDoneZeroLeaves dm).allOutKeys = t.allOutKeys ∧
      (t.pruneDoneZeroLeaves dm).allOutKeyTree = t.allOutKeyTree ∧
      (t.pruneDoneZeroLeaves dm).doneFiredKeys = t.doneFiredKeys ∧
      (t.pruneDoneZeroLeaves dm).postOldOutPairs = t.postOldOutPairs ∧
      (t.pruneDoneZeroLeaves dm).removedOutPairs = t.removedOutPairs ∧
      (∀ k ∈ (t.pruneDoneZeroLeaves dm).guardKeys, k ∈ t.guardKeys) ∧
      (∀ k ∈ (t.pruneDoneZeroLeaves dm).guardInKeys, k ∈ t.guardInKeys) ∧
      (∀ b ∈ (t.pruneDoneZeroLeaves dm).rawOwnedBypasses, b ∈ t.rawOwnedBypasses) ∧
      (∀ b ∈ t.rawOwnedBypasses,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ (t.pruneDoneZeroLeaves dm).rawOwnedBypasses) ∧
      (∀ b ∈ (t.pruneDoneZeroLeaves dm).ownedBypasses, b ∈ t.ownedBypasses) ∧
      (∀ b ∈ t.ownedBypasses,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ (t.pruneDoneZeroLeaves dm).ownedBypasses) ∧
      (∀ b ∈ (t.pruneDoneZeroLeaves dm).bypassReqs,
        (b.firedKeys = [] ∧ b.overOldPairs = []) ∨ b ∈ t.bypassReqs)
  | t, dm, hc => by
    have htriv : ∀ {s : BackTree ctx GF}, s.KeysEqv s := fun {s} =>
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ h => h), (fun _ h => h),
        (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => h), (fun _ h => Or.inr h), (fun _ h => Or.inr h)⟩
    unfold BackTree.pruneDoneZeroLeaves
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.pruneAllZeroLeaves_keys hc
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> exact htriv
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> exact htriv
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ => exact BackTree.KeysEqv.compose (t₁.pruneDoneZeroLeaves_keys dl hc.1) (t₂.pruneDoneZeroLeaves_keys dr hc.2)
        | _ => exact htriv
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => exact BackTree.KeysEqv.seq (t₁.pruneDoneZeroLeaves_keys dl hc.2.1) (t₂.pruneDoneZeroLeaves_keys dr hc.2.2)
        | _ => exact htriv
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap pre pNew pOld pF pInt t₀ =>
          exact BackTree.KeysEqv.preWrap pre pNew pOld pF pInt (t₀.pruneDoneZeroLeaves_keys di hc.2.2)
        | _ => exact htriv
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ post pOld pNew pOver pInt =>
          exact BackTree.KeysEqv.postWrap post pOld pNew pOver pInt (t₀.pruneDoneZeroLeaves_keys di hc.2.2.2.2)
        | _ => exact htriv
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap wrapFn cs t₀ =>
          exact BackTree.KeysEqv.scopedPreWrap wrapFn cs (t₀.pruneDoneZeroLeaves_keys di hc)
        | _ => exact htriv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.pruneAllZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF}, t.CleanWF → t.pruneAllZeroLeaves.CleanWF
  | .leaf u, hc => by
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.CleanWF]; exact hc.1
    · simp [BackTree.pruneAllZeroLeaves, hfs, hc]
  | .bypass _ _ _, hc => hc
  | .compose _ _, hc => ⟨hc.1.pruneAllZeroLeaves, hc.2.pruneAllZeroLeaves⟩
  | .seq t₁ t₂, hc => by
    refine ⟨fun k hk hw => ?_, hc.2.1.pruneAllZeroLeaves, hc.2.2.pruneAllZeroLeaves⟩
    rw [(t₁.pruneAllZeroLeaves_keys hc.2.1).2.1] at hk
    rw [(t₂.pruneAllZeroLeaves_keys hc.2.2).2.2.1] at hw
    exact hc.1 k hk hw
  | .preWrap _ _ _ _ _ t₀, hc => ⟨hc.1, hc.2.1, hc.2.2.pruneAllZeroLeaves⟩
  | .postWrap t₀ _ _ _ _ _, hc => by
    refine ⟨hc.1, fun p hp => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.pruneAllZeroLeaves⟩
    rw [(t₀.pruneAllZeroLeaves_keys hc.2.2.2.2).2.2.1]; exact hc.2.1 p hp
  | .scopedPreWrap _ _ t₀, hc => BackTree.CleanWF.pruneAllZeroLeaves (t := t₀) hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} (dm : BackDoneMask),
      t.CleanWF → (t.pruneDoneZeroLeaves dm).CleanWF
  | t, dm, hc => by
    unfold BackTree.pruneDoneZeroLeaves
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact hc.pruneAllZeroLeaves
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => exact hc
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => exact hc
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | compose t₁ t₂ => exact ⟨hc.1.pruneDoneZeroLeaves dl, hc.2.pruneDoneZeroLeaves dr⟩ | _ => exact hc
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          refine ⟨fun k hk hw => ?_, hc.2.1.pruneDoneZeroLeaves dl, hc.2.2.pruneDoneZeroLeaves dr⟩
          rw [(t₁.pruneDoneZeroLeaves_keys dl hc.2.1).2.1] at hk
          rw [(t₂.pruneDoneZeroLeaves_keys dr hc.2.2).2.2.1] at hw
          exact hc.1 k hk hw
        | _ => exact hc
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | preWrap _ _ _ _ _ t₀ => exact ⟨hc.1, hc.2.1, hc.2.2.pruneDoneZeroLeaves di⟩ | _ => exact hc
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          refine ⟨hc.1, fun p hp => ?_, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.pruneDoneZeroLeaves di⟩
          rw [(t₀.pruneDoneZeroLeaves_keys di hc.2.2.2.2).2.2.1]; exact hc.2.1 p hp
        | _ => exact hc
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | scopedPreWrap _ _ _ => exact BackTree.CleanWF.pruneDoneZeroLeaves di hc | _ => exact hc

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.Matches.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done → (dm.pruneZero t).Matches (t.pruneDoneZeroLeaves dm) done := by
  intro dm t done hm
  unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
  by_cases hd : dm.isDone = true
  · have hdt : done = true := hm.isDone.symm.trans hd
    subst hdt; simp only [hd, ↓reduceIte]; exact t.pruneAllZeroLeaves.fullDoneMask_matches
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases dm with
    | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => exact hm
    | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => exact hm
    | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose t₁ t₂ =>
        refine ⟨hm.1, ?_, ?_⟩
        · rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2.1
        · rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2.2
      | _ => exact hm
    | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq t₁ t₂ =>
        refine ⟨hm.1, ?_, ?_⟩
        · rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2.1
        · rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2.2
      | _ => exact hm
    | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ t₀ =>
        refine ⟨hm.1, ?_⟩
        rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
      | _ => exact hm
    | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap t₀ _ _ _ _ _ =>
        refine ⟨hm.1, ?_⟩
        rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
      | _ => exact hm
    | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ t₀ =>
        refine ⟨hm.1, ?_⟩
        rw [BackDoneMask.pruneZero_isDone]; exact BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
      | _ => exact hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneAllZeroLeaves_stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF,
      t.pruneAllZeroLeaves.stripAllPosts = t.stripAllPosts.pruneAllZeroLeaves
  | .leaf u => by by_cases hfs : u.firedSet.isEmpty <;> simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, BackLeaf.stripPost, hfs]
  | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, t₁.pruneAllZeroLeaves_stripAllPosts, t₂.pruneAllZeroLeaves_stripAllPosts]
  | .seq t₁ t₂ => by simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, t₁.pruneAllZeroLeaves_stripAllPosts, t₂.pruneAllZeroLeaves_stripAllPosts]
  | .preWrap _ _ _ _ _ t₀ => by simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, t₀.pruneAllZeroLeaves_stripAllPosts]
  | .postWrap t₀ _ _ _ _ _ => by simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, t₀.pruneAllZeroLeaves_stripAllPosts]
  | .scopedPreWrap _ _ t₀ => by simp [BackTree.pruneAllZeroLeaves, BackTree.stripAllPosts, t₀.pruneAllZeroLeaves_stripAllPosts]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF},
      dm.HasStrippedDonePosts t → (dm.pruneZero t).HasStrippedDonePosts (t.pruneDoneZeroLeaves dm) := by
  intro dm t hs
  unfold BackDoneMask.HasStrippedDonePosts at hs ⊢
  rw [BackDoneMask.pruneZero_isDone]
  unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
  by_cases hd : dm.isDone = true
  · simp only [hd, ↓reduceIte] at hs ⊢
    rw [BackTree.pruneAllZeroLeaves_stripAllPosts, hs]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    cases dm with
    | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose _ _ => exact ⟨BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs.1,
          BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs.2⟩
      | _ => trivial
    | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq _ _ => exact ⟨BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs.1,
          BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs.2⟩
      | _ => trivial
    | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ _ => exact BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs
      | _ => trivial
    | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap _ _ _ _ _ _ => exact BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs
      | _ => trivial
    | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ _ => exact BackDoneMask.HasStrippedDonePosts.pruneDoneZeroLeaves hs
      | _ => trivial
    | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> trivial
    | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> trivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneAllZero_flatten_nil {ctx : PolyTyCtx Eff krate fd} :
    ∀ {k : BackKeyTree} {t : BackTree ctx GF},
      k.flatten = [] → (k.pruneAllZero t).flatten = [] := by
  intro k t hk
  induction t generalizing k with
  | leaf u =>
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackKeyTree.pruneAllZero, hfs, BackKeyTree.flatten]
    · simp [BackKeyTree.pruneAllZero, hfs, hk]
  | bypass _ _ _ => cases k <;> exact hk
  | compose t₁ t₂ ih1 ih2 => cases k with
    | compose k₁ k₂ =>
      simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at hk
      simp [BackKeyTree.pruneAllZero, BackKeyTree.flatten, ih1 hk.1, ih2 hk.2]
    | _ => exact hk
  | seq t₁ t₂ ih1 ih2 => cases k with
    | seq k₁ k₂ =>
      simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at hk
      simp [BackKeyTree.pruneAllZero, BackKeyTree.flatten, ih1 hk.1, ih2 hk.2]
    | _ => exact hk
  | preWrap _ _ _ _ _ t₀ ih => cases k with
    | preWrap c k_ext k_t =>
      simp only [BackKeyTree.flatten] at hk
      by_cases heq : k_ext = k_t
      · subst heq
        have hbn : (k_ext != k_ext) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]
        exact ih hk
      · have hne : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hne, ↓reduceIte, BackKeyTree.flatten]
        exact t₀.emptyKeyTree_flatten
    | _ => exact hk
  | postWrap t₀ _ _ _ _ _ ih => cases k with
    | postWrap c k_ext k_t =>
      simp only [BackKeyTree.flatten] at hk
      by_cases heq : k_ext = k_t
      · subst heq
        have hbn : (k_ext != k_ext) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]
        exact ih hk
      · have hne : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hne, ↓reduceIte, BackKeyTree.flatten]
        exact t₀.emptyKeyTree_flatten
    | _ => exact hk
  | scopedPreWrap _ _ t₀ ih => cases k with
    | scopedPreWrap k_ext k_t =>
      simp only [BackKeyTree.flatten] at hk
      by_cases heq : k_ext = k_t
      · subst heq
        have hbn : (k_ext != k_ext) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]
        exact ih hk
      · have hne : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hne, ↓reduceIte, BackKeyTree.flatten]
        exact t₀.emptyKeyTree_flatten
    | _ => exact hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneZero_flatten_nil {ctx : PolyTyCtx Eff krate fd} :
    ∀ {k : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF},
      k.flatten = [] → (k.pruneZero dm t).flatten = []
  | k, dm, t, hk => by
    unfold BackKeyTree.pruneZero
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact BackKeyTree.pruneAllZero_flatten_nil hk
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact hk
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases k with
          | compose k₁ k₂ =>
            simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at hk
            simp [BackKeyTree.flatten, BackKeyTree.pruneZero_flatten_nil hk.1, BackKeyTree.pruneZero_flatten_nil hk.2]
          | _ => exact hk
        | _ => exact hk
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases k with
          | seq k₁ k₂ =>
            simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at hk
            simp [BackKeyTree.flatten, BackKeyTree.pruneZero_flatten_nil hk.1, BackKeyTree.pruneZero_flatten_nil hk.2]
          | _ => exact hk
        | _ => exact hk
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases k with
          | preWrap _ k_ext k_t =>
            simp only [BackKeyTree.flatten] at hk
            by_cases heq : k_ext == k_t
            · simp only [heq, ↓reduceIte, BackKeyTree.flatten]
              exact BackKeyTree.pruneZero_flatten_nil ((beq_iff_eq.mp heq) ▸ hk)
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]; exact hk
          | _ => exact hk
        | _ => exact hk
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases k with
          | postWrap _ k_ext k_t =>
            simp only [BackKeyTree.flatten] at hk
            by_cases heq : k_ext == k_t
            · simp only [heq, ↓reduceIte, BackKeyTree.flatten]
              exact BackKeyTree.pruneZero_flatten_nil ((beq_iff_eq.mp heq) ▸ hk)
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]; exact hk
          | _ => exact hk
        | _ => exact hk
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases k with
          | scopedPreWrap k_ext k_t =>
            simp only [BackKeyTree.flatten] at hk
            by_cases heq : k_ext == k_t
            · simp only [heq, ↓reduceIte, BackKeyTree.flatten]
              exact BackKeyTree.pruneZero_flatten_nil ((beq_iff_eq.mp heq) ▸ hk)
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]; exact hk
          | _ => exact hk
        | _ => exact hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneZero_flatten {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done → dm.ConsistentWith m t need unemOut →
      (need.pruneZero dm t).flatten = need.flatten ∧
      (unemOut.pruneZero dm t).flatten = unemOut.flatten
  | dm, t, done, need, unemOut, hm, hcons => by
    unfold BackDoneMask.ConsistentWith at hcons
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons
      exact ⟨(BackKeyTree.pruneZero_flatten_nil hcons.2.1).trans hcons.2.1.symm,
        (BackKeyTree.pruneZero_flatten_nil hcons.2.2.1).trans hcons.2.2.1.symm⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackKeyTree.pruneZero
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases need <;> cases unemOut <;> cases t <;> exact ⟨rfl, rfl⟩
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases need <;> cases unemOut <;> cases t <;> exact ⟨rfl, rfl⟩
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              have ih1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
              have ih2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
              simp only [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]; exact ⟨trivial, trivial⟩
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
              have ih1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
              have ih2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
              simp only [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]; exact ⟨trivial, trivial⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap c n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, hpt, hci⟩
              have ih := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨?_, ?_⟩
              · cases c <;> simp only [BackKeyTree.flatten]
                · by_cases heq : n_ext == n_t
                  · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq, ih.1]
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                · by_cases heq : n_ext == n_t
                  · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq, ih.1]
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
              · simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih.2]
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, hpt, hci⟩
              have ih := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨?_, ?_⟩
              · simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih.1]
              · cases postConv <;> simp only [BackKeyTree.flatten]
                · by_cases heq : o_ext == o_t
                  · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq, ih.2]
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                · by_cases heq : o_ext == o_t
                  · simp only [heq, ↓reduceIte]; rw [beq_iff_eq.mp heq, ih.2]
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases need with
          | scopedPreWrap n_ext n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
              rcases hcons with ⟨rfl, _, _, hci⟩
              have ih := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨?_, ?_⟩
              · by_cases heq : n_ext == n_t
                · simp only [heq, ↓reduceIte, BackKeyTree.flatten]; rw [beq_iff_eq.mp heq, ih.1]
                · simp only [heq, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]
              · simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih.2]
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.ConsistentWith.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      t.CleanWF → dm.Matches t done → dm.ConsistentWith m t need unemOut →
      (dm.pruneZero t).ConsistentWith m (t.pruneDoneZeroLeaves dm) (need.pruneZero dm t) (unemOut.pruneZero dm t)
  | dm, t, done, need, unemOut, hc, hm, hcons => by
    have hfl := BackKeyTree.pruneZero_flatten hm hcons
    unfold BackDoneMask.ConsistentWith at hcons ⊢
    rw [BackDoneMask.pruneZero_isDone]
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons ⊢
      have hk := t.pruneDoneZeroLeaves_keys dm hc
      refine ⟨by simpa [hk.1] using hcons.1, hfl.1 ▸ hcons.2.1, hfl.2 ▸ hcons.2.2.1, fun b hb => ?_⟩
      simp only [List.mem_append] at hb
      rcases hb with hrb | hob
      · exact hcons.2.2.2 b (List.mem_append_left _ (hk.2.2.2.2.2.2.2.2.2.2.1 b hrb))
      · exact hcons.2.2.2 b (List.mem_append_right _ (hk.2.2.2.2.2.2.2.2.2.2.2.2.1 b hob))
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons ⊢
      unfold BackDoneMask.pruneZero BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact hcons
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact hcons
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              exact ⟨BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.1 hm.2.1 hcons.1,
                BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2 hm.2.2 hcons.2⟩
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
              exact ⟨BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.1 hm.2.1 hcons.1,
                BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.2 hm.2.2 hcons.2⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ pNew pOld pF _ t₀ =>
          cases need with
          | preWrap c n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨⟨rfl, by simp⟩, hne_in, (fun hc_f => ?_), (fun hc_t => ?_),
                BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.2 hm.2 hci⟩
              · rcases hpf hc_f with ⟨hd_p, h1, h2, h3, h4⟩
                refine ⟨hd_p, fun q => ?_, fun q => ?_, fun q => ?_, fun p hp => ?_⟩
                · simpa [hf0.1] using h1 q
                · by_cases heq : n_ext == n_t
                  · have heq' := beq_iff_eq.mp heq
                    simp only [heq, ↓reduceIte, hf0.1]; rw [← heq']; exact h2 q
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact h2 q
                · have := h3 q; by_cases heq : n_ext == n_t
                  · have heq' := beq_iff_eq.mp heq
                    simp only [heq, ↓reduceIte, hf0.1]; rw [heq'] at this; exact this
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte, hf0.1]; exact this
                · by_cases heq : n_ext == n_t
                  · have heq' := beq_iff_eq.mp heq
                    simp only [heq, ↓reduceIte, hf0.1]; rw [← heq']; exact h4 p hp
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact h4 p hp
              · rcases hpt hc_t with ⟨heq, hs⟩
                have hbeq : (n_ext == n_t) = true := beq_iff_eq.mpr heq.symm
                exact ⟨by simp only [hbeq, ↓reduceIte], hs⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ pOld pNew pOver _ =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, hne_in, hpf, hpt, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨⟨rfl, by simp⟩, hne_in, (fun hc_f => ?_), (fun hc_t => ?_),
                BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.2.2.2 hm.2 hci⟩
              · rcases hpf hc_f with ⟨hd1, hd2, h1, h2⟩
                refine ⟨hd1, hd2, fun q => ?_, fun q => ?_⟩
                · simpa [hf0.2] using h1 q
                · have := h2 q; by_cases heq : o_ext == o_t
                  · have heq' := beq_iff_eq.mp heq
                    simp only [heq, ↓reduceIte, hf0.2]; rw [heq'] at this; exact this
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte, hf0.2]; exact this
              · rcases hpt hc_t with ⟨heq, hs⟩
                have hbeq : (o_ext == o_t) = true := beq_iff_eq.mpr heq
                exact ⟨by simp only [hbeq, ↓reduceIte], hs⟩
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
              rcases hcons with ⟨rfl, hc1, hc2, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              refine ⟨by simp, (fun c hc hmem => ?_), (fun hany q => ?_),
                BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc hm.2 hci⟩
              · rw [hf0.1] at hmem
                have h := hc1 c hc hmem
                by_cases heq : n_ext == n_t
                · simp only [heq, ↓reduceIte, hf0.1]; rw [← beq_iff_eq.mp heq]; exact h
                · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact h
              · rw [hf0.1] at hany
                have h := hc2 hany q
                by_cases heq : n_ext == n_t
                · simp only [heq, ↓reduceIte, hf0.1]
                · simp only [heq, Bool.false_eq_true, ↓reduceIte, hf0.1]; exact h
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub
    {ctx : PolyTyCtx Eff krate fd} (owns : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool},
      dm.Matches t done →
      ∀ {k : BackSlotKey}, k ∈ ((t.pruneDoneZeroLeaves dm).partitionForChild owns (dm.pruneZero t)).zeroFiredLeafInKeys →
        ∃ u ∈ t.unfiredLeaves dm, owns u = true ∧ u.firedSet = [] ∧ k ∈ u.inKeys.map Prod.fst
  | t, dm, done, hm, k, hk => by
    by_cases hd : dm.isDone = true
    · have hpart : (t.pruneDoneZeroLeaves dm).partitionForChild owns (dm.pruneZero t) =
          t.pruneAllZeroLeaves := by
        unfold BackTree.partitionForChild BackTree.pruneDoneZeroLeaves
        simp [BackDoneMask.pruneZero_isDone, hd]
      rw [hpart, BackTree.pruneAllZeroLeaves_zeroFiredLeafInKeys] at hk
      cases hk
    · unfold BackTree.partitionForChild at hk
      rw [BackDoneMask.pruneZero_isDone] at hk
      unfold BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero at hk
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
      unfold BackTree.unfiredLeaves; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          dsimp only at hk
          by_cases ho : owns u = true
          · simp only [ho, ↓reduceIte, BackTree.zeroFiredLeafInKeys] at hk
            split at hk
            · exact ⟨u, .head _, ho, List.isEmpty_iff.mp ‹_›, hk⟩
            · cases hk
          · simp only [ho, Bool.false_eq_true, ↓reduceIte, BackTree.zeroFiredLeafInKeys] at hk
            cases hk
        | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => simp [BackTree.zeroFiredLeafInKeys] at hk | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          dsimp only [BackTree.zeroFiredLeafInKeys] at hk
          rcases List.mem_append.mp hk with h1 | h2
          · obtain ⟨u, hu, ho, hfs, hku⟩ :=
              BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2.1 h1
            exact ⟨u, List.mem_append_left _ hu, ho, hfs, hku⟩
          · obtain ⟨u, hu, ho, hfs, hku⟩ :=
              BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2.2 h2
            exact ⟨u, List.mem_append_right _ hu, ho, hfs, hku⟩
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          dsimp only [BackTree.zeroFiredLeafInKeys] at hk
          rcases List.mem_append.mp hk with h1 | h2
          · obtain ⟨u, hu, ho, hfs, hku⟩ :=
              BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2.1 h1
            exact ⟨u, List.mem_append_left _ hu, ho, hfs, hku⟩
          · obtain ⟨u, hu, ho, hfs, hku⟩ :=
              BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2.2 h2
            exact ⟨u, List.mem_append_right _ hu, ho, hfs, hku⟩
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          dsimp only at hk
          by_cases hown : ((t₀.pruneDoneZeroLeaves di).unfiredLeaves (di.pruneZero t₀)).all owns = true
          · simp only [hown, ↓reduceIte, BackTree.zeroFiredLeafInKeys] at hk
            exact BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2 hk
          · simp only [hown, Bool.false_eq_true, ↓reduceIte, BackTree.zeroFiredLeafInKeys, List.nil_append] at hk
            exact BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2 hk
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          dsimp only at hk
          by_cases hown : ((t₀.pruneDoneZeroLeaves di).unfiredLeaves (di.pruneZero t₀)).all owns = true
          · simp only [hown, ↓reduceIte, BackTree.zeroFiredLeafInKeys] at hk
            exact BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2 hk
          · simp only [hown, Bool.false_eq_true, ↓reduceIte, BackTree.zeroFiredLeafInKeys, List.append_nil] at hk
            exact BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2 hk
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          dsimp only [BackTree.zeroFiredLeafInKeys] at hk
          exact BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub owns hm.2 hk
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_partitionForChild_false_zeroFiredLeafInKeys
    {ctx : PolyTyCtx Eff krate fd} {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool}
    (hm : dm.Matches t done) :
    ((t.pruneDoneZeroLeaves dm).partitionForChild (fun _ => false) (dm.pruneZero t)).zeroFiredLeafInKeys = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
    obtain ⟨_, _, hf, _⟩ := BackTree.pruneDoneZeroLeaves_partitionForChild_zeroFiredLeafInKeys_sub (fun _ => false) hm hk
    cases hf

/-! ## Section 2: `BackTreePlan.pruneDoneZeroLeaves` & `BackTreeMaskRun_to_pruned_run` -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.pruneDoneZeroLeaves_partitionForChild {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.pruneDoneZeroLeaves dm).partitionForChild owns (dm.pruneZero t) =
      (t.partitionForChild owns dm).pruneDoneZeroLeaves (t.partitionMask owns dm) := by
  intro t dm
  unfold BackTree.partitionForChild BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackTree.partitionMask
  by_cases hd : dm.isDone = true
  · simp [hd, BackTree.fullDoneMask_isDone]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases dm with
    | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | leaf u =>
        by_cases ho : owns u = true <;>
          simp [ho, BackDoneMask.isDone]
      | _ => rfl
    | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => rfl
    | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose t₁ t₂ =>
        dsimp only
        simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          t₁.pruneDoneZeroLeaves_partitionForChild owns dl, t₂.pruneDoneZeroLeaves_partitionForChild owns dr]
      | _ => rfl
    | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq t₁ t₂ =>
        dsimp only
        simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          t₁.pruneDoneZeroLeaves_partitionForChild owns dl, t₂.pruneDoneZeroLeaves_partitionForChild owns dr]
      | _ => rfl
    | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ t₀ =>
        dsimp only
        rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di]
        by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
          simp [hown, BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone,
            t₀.pruneDoneZeroLeaves_partitionForChild owns di]
      | _ => rfl
    | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap t₀ _ _ _ _ _ =>
        dsimp only
        rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di]
        by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
          simp [hown, BackTree.pruneDoneZeroLeaves, BackDoneMask.isDone,
            t₀.pruneDoneZeroLeaves_partitionForChild owns di]
      | _ => rfl
    | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ t₀ =>
        dsimp only
        simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
          t₀.pruneDoneZeroLeaves_partitionForChild owns di]
      | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionMask_of_all_owned {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool},
      dm.Matches t done →
      (t.unfiredLeaves dm).all owns = true →
      t.partitionMask owns dm = dm
  | t, dm, _, hm, hall => by
    unfold BackTree.partitionMask
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackTree.unfiredLeaves at hall; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hall
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf u => simp at hall; simp [hall] | _ => exact False.elim hm.2
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => rfl | _ => exact False.elim hm.2
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [List.all_append, Bool.and_eq_true] at hall; dsimp only
          rw [BackTree.partitionMask_of_all_owned owns hm.2.1 hall.1,
            BackTree.partitionMask_of_all_owned owns hm.2.2 hall.2]
        | _ => exact False.elim hm.2
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [List.all_append, Bool.and_eq_true] at hall; dsimp only
          rw [BackTree.partitionMask_of_all_owned owns hm.2.1 hall.1,
            BackTree.partitionMask_of_all_owned owns hm.2.2 hall.2]
        | _ => exact False.elim hm.2
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          simp only [hall, ↓reduceIte]
          rw [BackTree.partitionMask_of_all_owned owns hm.2 hall]
        | _ => exact False.elim hm.2
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          simp only [hall, ↓reduceIte]
          rw [BackTree.partitionMask_of_all_owned owns hm.2 hall]
        | _ => exact False.elim hm.2
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          dsimp only; rw [BackTree.partitionMask_of_all_owned owns hm.2 hall]
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.preWrap_pruneZero_flatten {ctx : PolyTyCtx Eff krate fd}
    {c : Bool} {ke kt : BackKeyTree} {di : BackDoneMask}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pNew pOld : List (BackSlotKey × SymTy)} {pF pInt : List BackSlotKey} {t₀ : BackTree ctx GF}
    (ih : (kt.pruneZero di t₀).flatten = kt.flatten) :
    ((BackKeyTree.preWrap c ke kt).pruneZero (.preWrap false di) (.preWrap pre pNew pOld pF pInt t₀)).flatten =
      ke.flatten := by
  unfold BackKeyTree.pruneZero
  simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
  by_cases h : ke = kt
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.postWrap_pruneZero_flatten {ctx : PolyTyCtx Eff krate fd}
    {c : Bool} {ke kt : BackKeyTree} {di : BackDoneMask}
    {t₀ : BackTree ctx GF} {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pOld pNew : List (BackSlotKey × SymTy)} {pOver pInt : List BackSlotKey}
    (ih : (kt.pruneZero di t₀).flatten = kt.flatten) :
    ((BackKeyTree.postWrap c ke kt).pruneZero (.postWrap false di) (.postWrap t₀ post pOld pNew pOver pInt)).flatten =
      ke.flatten := by
  unfold BackKeyTree.pruneZero
  simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
  by_cases h : ke = kt
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.scopedPreWrap_pruneZero_flatten {ctx : PolyTyCtx Eff krate fd}
    {ke kt : BackKeyTree} {di : BackDoneMask}
    {wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {cs : List (BackSlotKey × SymTy × SymTy)} {t₀ : BackTree ctx GF}
    (ih : (kt.pruneZero di t₀).flatten = kt.flatten) :
    ((BackKeyTree.scopedPreWrap ke kt).pruneZero (.scopedPreWrap false di) (.scopedPreWrap wrapFn cs t₀)).flatten =
      ke.flatten := by
  unfold BackKeyTree.pruneZero
  simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
  by_cases h : ke = kt
  · subst h; simp only [beq_self_eq_true, ↓reduceIte, BackKeyTree.flatten, ih]
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneZero_partitionNeedForChild_flatten {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} (owns : BackLeaf ctx GF → Bool) :
    ∀ {k need unemOut : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done → dm.ConsistentWith m t need unemOut →
      (k = need ∨ k = unemOut) →
      ((k.partitionNeedForChild owns dm t).pruneZero (t.partitionMask owns dm) (t.partitionForChild owns dm)).flatten =
      (k.partitionNeedForChild owns dm t).flatten
  | k, need, unemOut, dm, t, _, hm, hcons, hk => by
    by_cases hd : dm.isDone = true
    · unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild
      simp only [hd, ↓reduceIte]
      have hfl := BackKeyTree.pruneZero_flatten hm hcons
      rcases hk with rfl | rfl
      · exact hfl.1
      · exact hfl.2
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild BackKeyTree.pruneZero
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          by_cases ho : owns u = true <;>
            simp only [ho, ↓reduceIte, Bool.false_eq_true, BackDoneMask.isDone]
        | _ => exact False.elim hm.2
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | bypass _ _ _ =>
          unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild BackKeyTree.pruneZero
          simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
        | _ => exact False.elim hm.2
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild BackKeyTree.pruneZero
              simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
              rcases hk with rfl | rfl
              · simp only [BackKeyTree.flatten,
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.1 hcons.1 (.inl rfl),
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.2 hcons.2 (.inl rfl)]
              · simp only [BackKeyTree.flatten,
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.1 hcons.1 (.inr rfl),
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.2 hcons.2 (.inr rfl)]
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
              unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild BackKeyTree.pruneZero
              simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
              rcases hk with rfl | rfl
              · simp only [BackKeyTree.flatten,
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.1 hcons.1 (.inl rfl),
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.2 hcons.2 (.inl rfl)]
              · simp only [BackKeyTree.flatten,
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.1 hcons.1 (.inr rfl),
                  BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2.2 hcons.2 (.inr rfl)]
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap c n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild
              rcases hk with rfl | rfl <;> by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
                simp only [hown, ↓reduceIte, Bool.false_eq_true]
              · exact BackKeyTree.preWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl))
              · unfold BackKeyTree.pruneZero
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten,
                  show ((BackKeyTree.leaf []).pruneZero (.bypass false) _).flatten = [] from rfl, List.nil_append]
                exact BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl)
              · exact BackKeyTree.preWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inr rfl))
              · unfold BackKeyTree.pruneZero
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten,
                  show ((BackKeyTree.leaf []).pruneZero (.bypass false) _).flatten = [] from rfl, List.nil_append]
                exact BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inr rfl)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild
              rcases hk with rfl | rfl <;> by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
                simp only [hown, ↓reduceIte, Bool.false_eq_true]
              · exact BackKeyTree.postWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl))
              · unfold BackKeyTree.pruneZero
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten,
                  show ((BackKeyTree.leaf []).pruneZero (.bypass false) _).flatten = [] from rfl, List.append_nil]
                exact BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl)
              · exact BackKeyTree.postWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inr rfl))
              · unfold BackKeyTree.pruneZero
                simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten,
                  show ((BackKeyTree.leaf []).pruneZero (.bypass false) _).flatten = [] from rfl, List.append_nil]
                exact BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inr rfl)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ cs t₀ =>
          cases need with
          | scopedPreWrap n_ext n_t =>
            cases unemOut with
            | scopedPreWrap o_ext o_t =>
              rcases hcons with ⟨rfl, _, _, hci⟩
              unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild
              rcases hk with rfl | rfl <;> dsimp only [BackKeyTree.flatten]
              · exact BackKeyTree.scopedPreWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl))
              · exact BackKeyTree.scopedPreWrap_pruneZero_flatten
                  (BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inr rfl))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
inductive BackKeyTree.ZeroLeafEqv (isOut : Bool) : BackKeyTree → BackKeyTree → Prop where
  | leaf (ks : List (BackSlotKey × SymTy)) : BackKeyTree.ZeroLeafEqv isOut (.leaf ks) (.leaf ks)
  | compose {a₁ a₂ b₁ b₂} : a₁.ZeroLeafEqv isOut b₁ → a₂.ZeroLeafEqv isOut b₂ →
    BackKeyTree.ZeroLeafEqv isOut (.compose a₁ a₂) (.compose b₁ b₂)
  | seq {a₁ a₂ b₁ b₂} : a₁.ZeroLeafEqv isOut b₁ → a₂.ZeroLeafEqv isOut b₂ →
    BackKeyTree.ZeroLeafEqv isOut (.seq a₁ a₂) (.seq b₁ b₂)
  | preWrap {c ae at_ be bt} :
    ae.flatten = be.flatten → (ae = at_ → be = bt) → at_.ZeroLeafEqv isOut bt →
    BackKeyTree.ZeroLeafEqv isOut (.preWrap c ae at_) (.preWrap c be bt)
  | postWrap {c ae at_ be bt} :
    ae.flatten = be.flatten → (ae = at_ → be = bt) → at_.ZeroLeafEqv isOut bt →
    BackKeyTree.ZeroLeafEqv isOut (.postWrap c ae at_) (.postWrap c be bt)
  | scopedPreWrap {ae at_ be bt} :
    ae.flatten = be.flatten → (isOut = true → ae = at_ → be = bt) → at_.ZeroLeafEqv isOut bt →
    BackKeyTree.ZeroLeafEqv isOut (.scopedPreWrap ae at_) (.scopedPreWrap be bt)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.ZeroLeafEqv.refl {isOut : Bool} :
    ∀ k : BackKeyTree, k.ZeroLeafEqv isOut k
  | .leaf ks => .leaf ks
  | .compose k₁ k₂ => .compose (ZeroLeafEqv.refl k₁) (ZeroLeafEqv.refl k₂)
  | .seq k₁ k₂ => .seq (ZeroLeafEqv.refl k₁) (ZeroLeafEqv.refl k₂)
  | .preWrap _ _ k_t => .preWrap rfl (fun h => h) (ZeroLeafEqv.refl k_t)
  | .postWrap _ _ k_t => .postWrap rfl (fun h => h) (ZeroLeafEqv.refl k_t)
  | .scopedPreWrap _ k_t => .scopedPreWrap rfl (fun _ h => h) (ZeroLeafEqv.refl k_t)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.ZeroLeafEqv.flatten_eq {isOut : Bool} :
    ∀ {a b : BackKeyTree}, a.ZeroLeafEqv isOut b → a.flatten = b.flatten
  | _, _, .leaf _ => rfl
  | _, _, .compose h1 h2 => by simp [BackKeyTree.flatten, h1.flatten_eq, h2.flatten_eq]
  | _, _, .seq h1 h2 => by simp [BackKeyTree.flatten, h1.flatten_eq, h2.flatten_eq]
  | _, _, .preWrap h _ _ => h
  | _, _, .postWrap h _ _ => h
  | _, _, .scopedPreWrap h _ _ => h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.ZeroLeafEqv.preWrap_allOwned {isOut : Bool} (c : Bool) (ke kt kt' : BackKeyTree) :
    BackKeyTree.ZeroLeafEqv isOut
      (.preWrap c (if (if c || ke == kt then kt else ke) == kt then kt' else if c || ke == kt then kt else ke) kt')
      (.preWrap c (if c || (if ke == kt then kt' else ke) == kt' then kt' else if ke == kt then kt' else ke) kt') := by
  by_cases hc : c = true <;> by_cases h1 : ke = kt <;> simp [hc, h1] <;>
    try exact ZeroLeafEqv.refl _
  by_cases h2 : ke = kt' <;> simp [h2] <;> exact ZeroLeafEqv.refl _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.ZeroLeafEqv.postWrap_allOwned {isOut : Bool} (c : Bool) (ke kt kt' : BackKeyTree) :
    BackKeyTree.ZeroLeafEqv isOut
      (.postWrap c (if (if c || ke == kt then kt else ke) == kt then kt' else if c || ke == kt then kt else ke) kt')
      (.postWrap c (if c || (if ke == kt then kt' else ke) == kt' then kt' else if ke == kt then kt' else ke) kt') := by
  by_cases hc : c = true <;> by_cases h1 : ke = kt <;> simp [hc, h1] <;>
    try exact ZeroLeafEqv.refl _
  by_cases h2 : ke = kt' <;> simp [h2] <;> exact ZeroLeafEqv.refl _

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.pruneZero_partitionNeedForChild {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} {owns : BackLeaf ctx GF → Bool}
    (how : owns ∈ owners) :
    ∀ {isOut : Bool} {k need unemOut : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      t.CleanWF → dm.Matches t done → dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm t need unemOut →
      (if isOut = true then k = unemOut else k = need) →
      BackKeyTree.ZeroLeafEqv isOut
        ((k.partitionNeedForChild owns dm t).pruneZero (t.partitionMask owns dm) (t.partitionForChild owns dm))
        ((k.pruneZero dm t).partitionNeedForChild owns (dm.pruneZero t) (t.pruneDoneZeroLeaves dm))
  | isOut, k, need, unemOut, dm, t, done, hc, hm, hcons, hsafe, hk => by
    have hk' : k = need ∨ k = unemOut := by
      cases isOut
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk; exact Or.inl hk
      · simp only [↓reduceIte] at hk; exact Or.inr hk
    by_cases hd : dm.isDone = true
    · unfold BackKeyTree.partitionNeedForChild BackTree.partitionMask BackTree.partitionForChild
      simp only [hd, ↓reduceIte, BackDoneMask.pruneZero_isDone]
      exact ZeroLeafEqv.refl _
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold MultiPartitionSafe at hsafe; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsafe
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u =>
          unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
            BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
          simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
          by_cases ho : owns u = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true]
          · cases k <;> exact ZeroLeafEqv.refl _
          · exact .leaf []
        | _ => exact False.elim hm.2
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | bypass _ _ _ =>
          unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
            BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
          simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
          cases k <;> exact ZeroLeafEqv.refl _
        | _ => exact False.elim hm.2
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              rcases hk' with rfl | rfl <;>
              · unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                  BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact .compose
                  (BackKeyTree.pruneZero_partitionNeedForChild how hc.1 hm.2.1 hcons.1 hsafe.1
                    (by cases isOut <;> first | rfl | exact (BackKeyTree.compose.inj hk).1))
                  (BackKeyTree.pruneZero_partitionNeedForChild how hc.2 hm.2.2 hcons.2 hsafe.2.1
                    (by cases isOut <;> first | rfl | exact (BackKeyTree.compose.inj hk).2))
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
              rcases hk' with rfl | rfl <;>
              · unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                  BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact .seq
                  (BackKeyTree.pruneZero_partitionNeedForChild how hc.2.1 hm.2.1 hcons.1 hsafe.1
                    (by cases isOut <;> first | rfl | exact (BackKeyTree.seq.inj hk).1))
                  (BackKeyTree.pruneZero_partitionNeedForChild how hc.2.2 hm.2.2 hcons.2 hsafe.2.1
                    (by cases isOut <;> first | rfl | exact (BackKeyTree.seq.inj hk).2))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap c n_ext n_t =>
            cases unemOut with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hci' := BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.2 hm.2 hci
              have hm' := BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
              rcases hk' with rfl | rfl <;>
              · unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                  BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di]
                by_cases hown : (t₀.unfiredLeaves di).all owns = true
                · have hown' : ((t₀.pruneDoneZeroLeaves di).unfiredLeaves (di.pruneZero t₀)).all owns = true := by
                    simpa [t₀.pruneDoneZeroLeaves_unfiredLeaves di] using hown
                  simp only [hown, ↓reduceIte,
                    t₀.partitionMask_of_all_owned owns hm.2 hown,
                    t₀.partitionForChild_of_all_owned owns hm.2 hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm' hci' (.inl rfl) hown',
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm' hci' (.inr rfl) hown']
                  exact ZeroLeafEqv.preWrap_allOwned _ _ _ _
                · simp only [hown, Bool.false_eq_true, ↓reduceIte]
                  exact .seq (.leaf [])
                    (BackKeyTree.pruneZero_partitionNeedForChild how hc.2.2 hm.2 hci hsafe.1
                      (by cases isOut <;> first | rfl | exact (BackKeyTree.preWrap.inj hk).2.2))
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with
          | postWrap cn n_ext n_t =>
            cases unemOut with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hci' := BackDoneMask.ConsistentWith.pruneDoneZeroLeaves hc.2.2.2.2 hm.2 hci
              have hm' := BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
              rcases hk' with rfl | rfl <;>
              · unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                  BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di]
                by_cases hown : (t₀.unfiredLeaves di).all owns = true
                · have hown' : ((t₀.pruneDoneZeroLeaves di).unfiredLeaves (di.pruneZero t₀)).all owns = true := by
                    simpa [t₀.pruneDoneZeroLeaves_unfiredLeaves di] using hown
                  simp only [hown, ↓reduceIte,
                    t₀.partitionMask_of_all_owned owns hm.2 hown,
                    t₀.partitionForChild_of_all_owned owns hm.2 hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm' hci' (.inl rfl) hown',
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm' hci' (.inr rfl) hown']
                  exact ZeroLeafEqv.postWrap_allOwned _ _ _ _
                · simp only [hown, Bool.false_eq_true, ↓reduceIte]
                  exact .seq
                    (BackKeyTree.pruneZero_partitionNeedForChild how hc.2.2.2.2 hm.2 hci hsafe.1
                      (by cases isOut <;> first | rfl | exact (BackKeyTree.postWrap.inj hk).2.2))
                    (.leaf [])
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
              have hci' := BackDoneMask.ConsistentWith.pruneDoneZeroLeaves (t := t₀) (dm := di) hc0 hm.2 hci
              have hm' := BackDoneMask.Matches.pruneDoneZeroLeaves hm.2
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              have hhas : (t₀.pruneDoneZeroLeaves di).hasOwnedUnfired owns (di.pruneZero t₀) =
                  t₀.hasOwnedUnfired owns di := by
                apply Bool.eq_iff_iff.mpr
                simp only [BackTree.hasOwnedUnfired_eq_true_iff, t₀.pruneDoneZeroLeaves_unfiredLeaves di]
              have hpr_t : (BackTree.scopedPreWrap wrapFn cs t₀).pruneDoneZeroLeaves (.scopedPreWrap false di) =
                  .scopedPreWrap wrapFn cs (t₀.pruneDoneZeroLeaves di) := rfl
              have hpr_dm : (BackDoneMask.scopedPreWrap false di).pruneZero (.scopedPreWrap wrapFn cs t₀) =
                  .scopedPreWrap false (di.pruneZero t₀) := rfl
              cases isOut
              · simp only [Bool.false_eq_true, ↓reduceIte] at hk
                subst hk
                rw [hpr_t, hpr_dm]
                unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di, hhas]
                have ih := BackKeyTree.pruneZero_partitionNeedForChild how hc0 hm.2 hci hsafe.1 (isOut := false) rfl
                have hfl_l := BackKeyTree.pruneZero_partitionNeedForChild_flatten owns hm.2 hci (.inl rfl)
                have hcs_eq : cs.any (fun c => (n_t.pruneZero di t₀).flatten.contains (c.1, c.2.2)) =
                    cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) := by
                  simp only [hf0.1]
                rw [hcs_eq]
                by_cases hb : ((t₀.unfiredLeaves di).all owns ||
                    (cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) && t₀.hasOwnedUnfired owns di)) = true
                · simp only [hb, ↓reduceIte]
                  refine .scopedPreWrap ?_ (fun h => by cases h) ih
                  have hfl1 : (if (n_ext == n_t.partitionNeedForChild owns di t₀) = true then
                      (n_t.partitionNeedForChild owns di t₀).pruneZero (t₀.partitionMask owns di) (t₀.partitionForChild owns di)
                      else n_ext).flatten = n_ext.flatten := by
                    by_cases heq : n_ext = n_t.partitionNeedForChild owns di t₀
                    · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hfl_l]
                    · have hbf : (n_ext == n_t.partitionNeedForChild owns di t₀) = false := beq_false_of_ne heq
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  have hfl2 : (if (n_ext == n_t) = true then n_t.pruneZero di t₀ else n_ext).flatten = n_ext.flatten := by
                    by_cases heq : n_ext = n_t
                    · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.1]
                    · have hbf : (n_ext == n_t) = false := beq_false_of_ne heq
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  exact hfl1.trans hfl2.symm
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  exact .scopedPreWrap ih.flatten_eq (fun _ _ => rfl) ih
              · simp only [↓reduceIte] at hk
                subst hk
                rw [hpr_t, hpr_dm]
                unfold BackKeyTree.partitionNeedForChild BackKeyTree.pruneZero BackTree.partitionMask BackTree.partitionForChild
                simp only [Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                rw [t₀.pruneDoneZeroLeaves_unfiredLeaves di, hhas]
                have ih := BackKeyTree.pruneZero_partitionNeedForChild how hc0 hm.2 hci hsafe.1 (isOut := true) rfl
                have hcs_f : cs.any (fun c => o_ext.flatten.contains (c.1, c.2.2)) = false := by
                  cases ha : cs.any (fun c => o_ext.flatten.contains (c.1, c.2.2)) with
                  | false => rfl
                  | true =>
                    rcases List.any_eq_true.mp ha with ⟨c, hcm, hct⟩
                    exact absurd (List.contains_iff_mem.mp hct) (hsafe.2.2.1 c hcm)
                have hcs_f' : cs.any (fun c => (o_ext.pruneZero di t₀).flatten.contains (c.1, c.2.2)) = false := by
                  simpa only [hf0.2] using hcs_f
                rw [hcs_f, hcs_f']
                simp only [Bool.false_and, Bool.or_false]
                by_cases hown : (t₀.unfiredLeaves di).all owns = true
                · have hown' : ((t₀.pruneDoneZeroLeaves di).unfiredLeaves (di.pruneZero t₀)).all owns = true := by
                    simpa [t₀.pruneDoneZeroLeaves_unfiredLeaves di] using hown
                  simp only [hown, ↓reduceIte,
                    t₀.partitionMask_of_all_owned owns hm.2 hown,
                    t₀.partitionForChild_of_all_owned owns hm.2 hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inr rfl) hown,
                    BackKeyTree.partitionNeedForChild_of_all_owned owns hm' hci' (.inr rfl) hown']
                  exact ZeroLeafEqv.refl _
                · simp only [hown, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  exact .scopedPreWrap ih.flatten_eq (fun _ _ => rfl) ih
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneZero_partitionNeedForChild_need {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} {owns : BackLeaf ctx GF → Bool}
    (how : owns ∈ owners) {need unemOut : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
    (hc : t.CleanWF) (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need unemOut)
    (hsafe : MultiPartitionSafe m owners dm t need unemOut) :
    BackKeyTree.ZeroLeafEqv false
      ((need.partitionNeedForChild owns dm t).pruneZero (t.partitionMask owns dm) (t.partitionForChild owns dm))
      ((need.pruneZero dm t).partitionNeedForChild owns (dm.pruneZero t) (t.pruneDoneZeroLeaves dm)) :=
  BackKeyTree.pruneZero_partitionNeedForChild how hc hm hcons hsafe (isOut := false) rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.pruneZero_partitionNeedForChild_out {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} {owns : BackLeaf ctx GF → Bool}
    (how : owns ∈ owners) {need unemOut : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
    (hc : t.CleanWF) (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need unemOut)
    (hsafe : MultiPartitionSafe m owners dm t need unemOut) :
    BackKeyTree.ZeroLeafEqv true
      ((unemOut.partitionNeedForChild owns dm t).pruneZero (t.partitionMask owns dm) (t.partitionForChild owns dm))
      ((unemOut.pruneZero dm t).partitionNeedForChild owns (dm.pruneZero t) (t.pruneDoneZeroLeaves dm)) :=
  BackKeyTree.pruneZero_partitionNeedForChild how hc hm hcons hsafe (isOut := true) rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Structural shape of `need` inside a `done = true` `BackTreeRun`. -/
def BackTree.DoneNeedShape {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackKeyTree → Prop
  | .leaf _, need => need.flatten = []
  | .bypass _ _ _, need => need.flatten = []
  | .compose t₁ t₂, .compose n₁ n₂ => t₁.DoneNeedShape n₁ ∧ t₂.DoneNeedShape n₂
  | .seq t₁ t₂, .seq n₁ n₂ => t₁.DoneNeedShape n₁ ∧ t₂.DoneNeedShape n₂
  | .preWrap _ _ _ _ _ t₀, .preWrap c n_ext n_t =>
    c = true ∧ n_ext.flatten = [] ∧ (n_ext = n_t → t₀.DoneNeedShape n_t)
  | .postWrap t₀ _ _ _ _ _, .postWrap _ n_ext n_t =>
    n_ext.flatten = [] ∧ (n_ext = n_t → t₀.DoneNeedShape n_t)
  | .scopedPreWrap _ _ t₀, .scopedPreWrap n_ext n_t =>
    n_ext.flatten = [] ∧ (n_ext = n_t → t₀.DoneNeedShape n_t)
  | _, need => need.flatten = []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.DoneNeedShape.emptyKeyTree {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.DoneNeedShape t.emptyKeyTree
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => ⟨BackTree.DoneNeedShape.emptyKeyTree t₁, BackTree.DoneNeedShape.emptyKeyTree t₂⟩
  | .seq t₁ t₂ => ⟨BackTree.DoneNeedShape.emptyKeyTree t₁, BackTree.DoneNeedShape.emptyKeyTree t₂⟩
  | .preWrap _ _ _ _ _ t₀ => ⟨rfl, t₀.emptyKeyTree_flatten, fun _ => BackTree.DoneNeedShape.emptyKeyTree t₀⟩
  | .postWrap t₀ _ _ _ _ _ => ⟨t₀.emptyKeyTree_flatten, fun _ => BackTree.DoneNeedShape.emptyKeyTree t₀⟩
  | .scopedPreWrap _ _ t₀ => ⟨t₀.emptyKeyTree_flatten, fun _ => BackTree.DoneNeedShape.emptyKeyTree t₀⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePlan_emptyKeyTree {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, BackTreePlan t [] t.emptyKeyTree t.emptyKeyTree
  | .leaf u => .leaf u _ _
  | .bypass fn sig ik => .bypass fn sig ik _ _
  | .compose t₁ t₂ =>
    .compose_rlr (BackTreePlan_emptyKeyTree t₁) (BackTreePlan_emptyKeyTree t₂) (edge₁ := []) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [t₁.emptyKeyTree_flatten] at hp; cases hp) .nil
  | .seq t₁ t₂ =>
    .seq (BackTreePlan_emptyKeyTree t₁) (BackTreePlan_emptyKeyTree t₂) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [t₁.emptyKeyTree_flatten] at hp; cases hp)
  | .preWrap pre pNew pOld pF pInt t₀ =>
    .preWrapTrue pre pNew pOld pF pInt (BackTreePlan_emptyKeyTree t₀)
  | .postWrap t₀ post pOld pNew pOver pInt =>
    .postWrapTrue post pOld pNew pOver pInt (BackTreePlan_emptyKeyTree t₀)
  | .scopedPreWrap wrapFn cs t₀ =>
    .scopedPreWrap wrapFn cs [] (BackTreePlan_emptyKeyTree t₀)
      (fun _ h => by cases h) (fun _ => by simp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.replace_emptyKeyTree {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → t.DoneNeedShape nt → remSelf = [] →
      BackTreePlan t.pruneAllZeroLeaves [] (nt.pruneAllZero t) t.emptyKeyTree := by
  intro t remSelf nt ot hp
  induction hp with
  | leaf u _ _ =>
    intro _ _
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.emptyKeyTree]; exact .bypass _ _ _ _ _
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.emptyKeyTree]; exact .leaf _ _ _
  | bypass fn sig ik _ _ => intro _ _; exact .bypass fn sig ik _ _
  | preWrapFalse => intro hd; exact absurd hd.1 Bool.false_ne_true
  | preWrapTrue pre pNew pOld pF pInt _ ih =>
    intro hd hnil; subst hnil; rcases hd with ⟨_, _, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .preWrapTrue pre pNew pOld pF pInt (ih (hd0 rfl) rfl)
  | postWrapFalse post pOld pNew pOver pInt _ _ _ _ ih =>
    intro hd hnil; subst hnil; rcases hd with ⟨_, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .postWrapTrue post pOld pNew pOver pInt (ih (hd0 rfl) rfl)
  | postWrapTrue post pOld pNew pOver pInt _ ih =>
    intro hd hnil; subst hnil; rcases hd with ⟨_, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .postWrapTrue post pOld pNew pOver pInt (ih (hd0 rfl) rfl)
  | @scopedPreWrap wrapFn cs cs_rem t₀ _ n_ext n_t _ _ hcs hcnt ih =>
    intro hd hnil; subst hnil; rcases hd with ⟨hn_e, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree]
    by_cases heq : n_ext = n_t
    · subst heq
      have hbn : (n_ext != n_ext) = false := by simp
      simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte]
      have hnt_p_nil : (n_ext.pruneAllZero t₀).flatten = [] := BackKeyTree.pruneAllZero_flatten_nil hn_e
      refine .scopedPreWrap wrapFn cs cs_rem (ih (hd0 rfl) rfl) hcs fun q => ?_
      have hq := hcnt q
      simp only [hnt_p_nil, hn_e, List.count_nil, Nat.zero_add] at hq ⊢
      exact hq
    · have hbn : (n_ext != n_t) = true := bne_iff_ne.mpr heq
      simp only [BackKeyTree.pruneAllZero, hbn, ↓reduceIte, ← t₀.emptyKeyTree_pruneAllZeroLeaves]
      exact BackTreePlan_emptyKeyTree (.scopedPreWrap wrapFn cs t₀.pruneAllZeroLeaves)
  | compose_rlr _ _ hrem _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hd hnil; subst hnil
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero]
    exact .compose_rlr
      (ih1 hd.1 (list_eq_nil_of_count_zero _ fun q => by have := hrem q; simp at this; omega))
      (ih2 hd.2 (list_eq_nil_of_count_zero _ fun q => by have := hrem q; simp at this; omega))
      (edge₁ := []) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackTree.emptyKeyTree_flatten] at hp; cases hp) .nil
  | seq _ _ hrem _ _ _ _ _ _ _ ih1 ih2 =>
    intro hd hnil; subst hnil
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero]
    exact .seq
      (ih1 hd.1 (list_eq_nil_of_count_zero _ fun q => by have := hrem q; simp at this; omega))
      (ih2 hd.2 (list_eq_nil_of_count_zero _ fun q => by have := hrem q; simp at this; omega))
      (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackTree.emptyKeyTree_flatten] at hp; cases hp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.replace_emptyKeyTree_need {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → ot.flatten = [] →
      BackTreePlan t.pruneAllZeroLeaves [] t.emptyKeyTree (ot.pruneAllZero t) := by
  intro t remSelf nt ot hp
  induction hp with
  | leaf u _ _ =>
    intro _
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.emptyKeyTree]; exact .bypass _ _ _ _ _
    · simp [BackTree.pruneAllZeroLeaves, hfs, BackTree.emptyKeyTree]; exact .leaf _ _ _
  | bypass fn sig ik _ _ => intro _; exact .bypass fn sig ik _ _
  | preWrapFalse pre pNew pOld pF pInt _ _ _ _ _ ih =>
    intro ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .preWrapTrue pre pNew pOld pF pInt (ih ho)
  | preWrapTrue pre pNew pOld pF pInt _ ih =>
    intro ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .preWrapTrue pre pNew pOld pF pInt (ih ho)
  | @postWrapFalse post pOld pNew pOver pInt t₀ _ _ o_ext o_t _ hp0 _ hs_old hcnt ih =>
    intro ho
    simp only [BackKeyTree.flatten] at ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree]
    by_cases heq : o_ext = o_t
    · subst heq
      have hbn : (o_ext != o_ext) = false := by simp
      simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte]
      have hpold_nil : pOld = [] := list_eq_nil_of_count_zero pOld fun q => by
        have := hs_old q; rw [ho, List.count_nil] at this; omega
      have hpnew_nil : pNew = [] := list_eq_nil_of_count_zero pNew fun q => by
        have := hcnt q; rw [ho, hpold_nil, List.count_nil] at this; omega
      subst hpold_nil; subst hpnew_nil
      have hot_p_nil : (o_ext.pruneAllZero t₀).flatten = [] := BackKeyTree.pruneAllZero_flatten_nil ho
      exact .postWrapFalse post [] [] pOver pInt (ih ho)
        (fun _ h => by cases h) (fun _ => by simp) (fun q => by simp [hot_p_nil])
    · have hbn : (o_ext != o_t) = true := bne_iff_ne.mpr heq
      simp only [BackKeyTree.pruneAllZero, hbn, ↓reduceIte, ← t₀.emptyKeyTree_pruneAllZeroLeaves]
      exact BackTreePlan_emptyKeyTree (.postWrap t₀.pruneAllZeroLeaves post pOld pNew pOver pInt)
  | postWrapTrue post pOld pNew pOver pInt _ ih =>
    intro ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .postWrapTrue post pOld pNew pOver pInt (ih ho)
  | @scopedPreWrap wrapFn cs cs_rem t₀ _ _ _ o_t _ _ _ ih =>
    intro ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .scopedPreWrap wrapFn cs [] (ih ho) (fun _ h => by cases h) (fun _ => by simp)
  | compose_rlr _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro ho
    simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero]
    exact .compose_rlr (ih1 ho.1) (ih2 ho.2) (edge₁ := []) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackKeyTree.pruneAllZero_flatten_nil ho.1] at hp; cases hp) .nil
  | seq _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro ho
    simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
    simp only [BackTree.pruneAllZeroLeaves, BackTree.emptyKeyTree, BackKeyTree.pruneAllZero]
    exact .seq (ih1 ho.1) (ih2 ho.2) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackKeyTree.pruneAllZero_flatten_nil ho.1] at hp; cases hp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTreePlan.pruneAllZeroLeaves {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      BackTreePlan t remSelf nt ot → t.DoneNeedShape nt → ot.flatten = [] →
      BackTreePlan t.pruneAllZeroLeaves [] (nt.pruneAllZero t) (ot.pruneAllZero t) := by
  intro t remSelf nt ot hp
  induction hp with
  | leaf u _ _ =>
    intro _ _
    by_cases hfs : u.firedSet.isEmpty
    · simp [BackTree.pruneAllZeroLeaves, hfs]; exact .bypass _ _ _ _ _
    · simp [BackTree.pruneAllZeroLeaves, hfs]; exact .leaf _ _ _
  | bypass fn sig ik _ _ => intro _ _; exact .bypass fn sig ik _ _
  | preWrapFalse => intro hd; exact absurd hd.1 Bool.false_ne_true
  | @preWrapTrue pre pNew pOld pF pInt t₀ _ n_t o_t c_o _ ih =>
    intro hd ho; rcases hd with ⟨_, _, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .preWrapTrue pre pNew pOld pF pInt (ih (hd0 rfl) ho)
  | @postWrapFalse post pOld pNew pOver pInt t₀ _ n_t o_ext o_t c_n hp0 hno hs_old hcnt ih =>
    intro hd ho; rcases hd with ⟨_, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves]
    by_cases heq : o_ext = o_t
    · subst heq
      simp only [BackKeyTree.pruneAllZero,
        show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
      simp only [BackKeyTree.flatten] at ho
      have hpold_nil : pOld = [] := list_eq_nil_of_count_zero pOld fun q => by
        have := hs_old q; rw [ho, List.count_nil] at this; omega
      have hpnew_nil : pNew = [] := list_eq_nil_of_count_zero pNew fun q => by
        have := hcnt q; rw [ho, hpold_nil, List.count_nil] at this; omega
      subst hpold_nil; subst hpnew_nil
      have hot_p_nil : (o_ext.pruneAllZero t₀).flatten = [] := BackKeyTree.pruneAllZero_flatten_nil ho
      exact .postWrapFalse post [] [] pOver pInt (ih (hd0 rfl) ho)
        (fun _ h => by cases h) (fun _ => by simp) (fun q => by simp [hot_p_nil])
    · have hbn : (o_ext != o_t) = true := bne_iff_ne.mpr heq
      have hnil := (BackTreePlan.postWrapFalse (c_n := c_n) post pOld pNew pOver pInt hp0 hno hs_old hcnt).remSelf_nil_of_out_nil ho
      simp only [BackKeyTree.pruneAllZero,
        show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, hbn, Bool.false_eq_true, ↓reduceIte]
      exact .postWrapTrue post pOld pNew pOver pInt
        (BackTreePlan.replace_emptyKeyTree hp0 (hd0 rfl) hnil)
  | @postWrapTrue post pOld pNew pOver pInt t₀ _ n_t o_t _ _ ih =>
    intro hd ho; rcases hd with ⟨_, hd0⟩
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero,
      show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
    exact .postWrapTrue post pOld pNew pOver pInt (ih (hd0 rfl) ho)
  | @scopedPreWrap wrapFn cs cs_rem t₀ _ n_ext n_t o_t hp0 hcs hcnt ih =>
    intro hd ho; rcases hd with ⟨hn_e, hd0⟩
    have hnil := (BackTreePlan.scopedPreWrap wrapFn cs cs_rem hp0 hcs hcnt).remSelf_nil_of_out_nil ho
    subst hnil
    simp only [BackTree.pruneAllZeroLeaves]
    by_cases heq : n_ext = n_t
    · subst heq
      simp only [BackKeyTree.pruneAllZero,
        show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, Bool.false_eq_true, ↓reduceIte]
      have hnt_p_nil : (n_ext.pruneAllZero t₀).flatten = [] := BackKeyTree.pruneAllZero_flatten_nil hn_e
      refine .scopedPreWrap wrapFn cs cs_rem (ih (hd0 rfl) ho) hcs fun q => ?_
      have hq := hcnt q
      simp only [hnt_p_nil, hn_e, List.count_nil, Nat.zero_add] at hq ⊢
      exact hq
    · have hbn : (n_ext != n_t) = true := bne_iff_ne.mpr heq
      simp only [BackKeyTree.pruneAllZero,
        show ∀ x : BackKeyTree, (x != x) = false from fun x => by simp, hbn, Bool.false_eq_true, ↓reduceIte]
      exact .scopedPreWrap wrapFn cs [] (BackTreePlan.replace_emptyKeyTree_need hp0 ho)
        (fun _ h => by cases h) (fun _ => by simp)
  | compose_rlr _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hd ho
    simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero]
    exact .compose_rlr (ih1 hd.1 ho.1) (ih2 hd.2 ho.2) (edge₁ := []) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackKeyTree.pruneAllZero_flatten_nil ho.1] at hp; cases hp) .nil
  | seq _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro hd ho
    simp only [BackKeyTree.flatten, List.append_eq_nil_iff] at ho
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero]
    exact .seq (ih1 hd.1 ho.1) (ih2 hd.2 ho.2) (edge₂ := [])
      (fun _ => rfl) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
      (fun _ h => by cases h) (fun _ h => by cases h)
      (fun p hp => by rw [BackKeyTree.pruneAllZero_flatten_nil ho.1] at hp; cases hp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackDoneMask.DoneNeedShape {ctx : PolyTyCtx Eff krate fd} :
    BackDoneMask → BackTree ctx GF → BackKeyTree → Prop
  | dm, t, need =>
    if dm.isDone then t.DoneNeedShape need
    else
      match dm, t, need with
      | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂ =>
        dl.DoneNeedShape t₁ n₁ ∧ dr.DoneNeedShape t₂ n₂
      | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂ =>
        dl.DoneNeedShape t₁ n₁ ∧ dr.DoneNeedShape t₂ n₂
      | .preWrap false di, .preWrap _ _ _ _ _ t₀, .preWrap _ _ n_t =>
        di.DoneNeedShape t₀ n_t
      | .postWrap false di, .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t =>
        di.DoneNeedShape t₀ n_t
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀, .scopedPreWrap _ n_t =>
        di.DoneNeedShape t₀ n_t
      | _, _, _ => True

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.DoneNeedShape.partitionForChild {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} (owns : BackLeaf ctx GF → Bool) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done → dm.ConsistentWith m t need unemOut →
      dm.DoneNeedShape t need →
      (t.partitionMask owns dm).DoneNeedShape (t.partitionForChild owns dm) (need.partitionNeedForChild owns dm t)
  | dm, t, _, need, unemOut, hm, hcons, hd_sh => by
    unfold BackDoneMask.DoneNeedShape at hd_sh ⊢
    by_cases hd : dm.isDone = true
    · unfold BackTree.partitionMask BackTree.partitionForChild BackKeyTree.partitionNeedForChild
      simp only [hd, ↓reduceIte] at hd_sh ⊢; exact hd_sh
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hd_sh
      unfold BackTree.partitionMask BackTree.partitionForChild BackKeyTree.partitionNeedForChild
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf u => by_cases ho : owns u = true <;> simp [ho, BackDoneMask.isDone] | _ => exact False.elim hm.2
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => simp [BackDoneMask.isDone] | _ => exact False.elim hm.2
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              exact ⟨DoneNeedShape.partitionForChild owns hm.2.1 hcons.1 hd_sh.1,
                DoneNeedShape.partitionForChild owns hm.2.2 hcons.2 hd_sh.2⟩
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
              exact ⟨DoneNeedShape.partitionForChild owns hm.2.1 hcons.1 hd_sh.1,
                DoneNeedShape.partitionForChild owns hm.2.2 hcons.2 hd_sh.2⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with
          | preWrap _ _ n_t =>
            cases unemOut with
            | preWrap _ _ o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              by_cases hown : (t₀.unfiredLeaves di).all owns = true
              · simp only [hown, ↓reduceIte, BackDoneMask.isDone, Bool.false_eq_true,
                  t₀.partitionMask_of_all_owned owns hm.2 hown,
                  t₀.partitionForChild_of_all_owned owns hm.2 hown,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) hown]
                exact hd_sh
              · simp only [hown, Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact ⟨trivial, DoneNeedShape.partitionForChild owns hm.2 hci hd_sh⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with
          | postWrap _ _ n_t =>
            cases unemOut with
            | postWrap _ _ o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              by_cases hown : (t₀.unfiredLeaves di).all owns = true
              · simp only [hown, ↓reduceIte, BackDoneMask.isDone, Bool.false_eq_true,
                  t₀.partitionMask_of_all_owned owns hm.2 hown,
                  t₀.partitionForChild_of_all_owned owns hm.2 hown,
                  BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hci (.inl rfl) hown]
                exact hd_sh
              · simp only [hown, Bool.false_eq_true, ↓reduceIte, BackDoneMask.isDone]
                exact ⟨DoneNeedShape.partitionForChild owns hm.2 hci hd_sh, trivial⟩
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ cs t₀ =>
          cases need with
          | scopedPreWrap _ n_t =>
            cases unemOut with
            | scopedPreWrap _ o_t =>
              exact DoneNeedShape.partitionForChild owns hm.2 hcons.2.2.2 hd_sh
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

theorem BackTreeRun_done_to_emptyKeyTree
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ {t : BackTree ctx GF} {m : SlotValMap ctx} {need unemOut : BackKeyTree},
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t t.emptyKeyTree t.emptyKeyTree true
  | .leaf u, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%_, H⟩
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    iexact H
  | .bypass fn sig ik, m, need, unemOut => by
    iintro H
    icases (BackTreeRun_bypass env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut true) $$ H with
      %⟨_, _, hp1, hp2⟩
    iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m fn sig ik _ _ true)
    ipureintro; exact ⟨rfl, rfl, hp1, hp2⟩
  | .compose t₁ t₂, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨_, _, hbool, h1, h2, h3, h4⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ H1 with H1'
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ H2 with H2'
    iexists t₁.emptyKeyTree, t₂.emptyKeyTree, t₁.emptyKeyTree, t₂.emptyKeyTree, true, true
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, h1, h2, h3, h4⟩
    iframe H1' H2'
  | .seq t₁ t₂, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨_, _, hbool, h1, h2, h3, h4, _, hi⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ H1 with H1'
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ H2 with H2'
    iexists t₁.emptyKeyTree, t₂.emptyKeyTree, t₁.emptyKeyTree, t₂.emptyKeyTree, true, true
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, h1, h2, h3, h4,
      (fun p hp => by rw [t₁.emptyKeyTree_flatten] at hp; cases hp), hi⟩
    iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨_, _, _, _, hall, hidem⟩, Ht⟩
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht with Ht'
    iexists t₀.emptyKeyTree, t₀.emptyKeyTree
    isplitr; · ipureintro; exact ⟨t₀.emptyKeyTree_flatten, (fun _ _ h => by cases h),
      (fun _ _ h => by cases h; rfl), t₀.emptyKeyTree_flatten, hall, hidem⟩
    iexact Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨_, _, _, hidem⟩, Ht⟩
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht with Ht'
    iexists t₀.emptyKeyTree, t₀.emptyKeyTree
    isplitr; · ipureintro; exact ⟨t₀.emptyKeyTree_flatten, (fun _ _ _ h => by cases h; rfl),
      t₀.emptyKeyTree_flatten, hidem⟩
    iexact Ht'
  | .scopedPreWrap wrapFn cs t₀, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨_, _, _, h1, h2, h3, h4, h5, h6⟩, Ht⟩
    icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht with Ht'
    iexists t₀.emptyKeyTree, t₀.emptyKeyTree, preOf, restoreOf
    isplitr; · ipureintro; exact ⟨t₀.emptyKeyTree_flatten, (fun _ _ h => by cases h; rfl),
      t₀.emptyKeyTree_flatten, h1, h2, h3, h4, h5, h6⟩
    iexact Ht'

theorem BackTreeRun_done_needShape
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (need unemOut : BackKeyTree),
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
        ⌜t.DoneNeedShape need⌝ ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true
  | .leaf u, m, need, unemOut => by
    iintro H
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs (.leaf u) m need unemOut) $$ H with
      ⟨%⟨hn, _⟩, H'⟩
    isplitr; · ipureintro; exact hn
    iexact H'
  | .bypass fn sig ik, m, need, unemOut => by
    iintro H
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs (.bypass fn sig ik) m need unemOut) $$ H with
      ⟨%⟨hn, _⟩, H'⟩
    isplitr; · ipureintro; exact hn
    iexact H'
  | .compose t₁ t₂, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₁ m n₁ o₁) $$ H1 with ⟨%hs1, H1'⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₂ m n₂ o₂) $$ H2 with ⟨%hs2, H2'⟩
    isplitr; · ipureintro; exact ⟨hs1, hs2⟩
    iexists n₁, n₂, o₁, o₂, true, true; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
    iframe H1' H2'
  | .seq t₁ t₂, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₁ m n₁ o₁) $$ H1 with ⟨%hs1, H1'⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₂ m n₂ o₂) $$ H2 with ⟨%hs2, H2'⟩
    isplitr; · ipureintro; exact ⟨hs1, hs2⟩
    iexists n₁, n₂, o₁, o₂, true, true; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
    iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hne_need, hni_eq, ho, hall, hidem⟩, Ht⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₀ m n_t o_t) $$ Ht with ⟨%hs0, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | preWrap c n_ext n_t' =>
        have hc : c = true := by cases c with | true => rfl | false => exact absurd rfl (hne_need n_ext n_t')
        refine ⟨hc, hn, fun _ => ?_⟩
        rw [hc] at hni_eq
        rw [hni_eq n_ext n_t' rfl]; exact hs0
      | _ => exact hn
    iexists n_t, o_t; isplitr; · ipureintro; exact ⟨hn, hne_need, hni_eq, ho, hall, hidem⟩
    iexact Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hidem⟩, Ht⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₀ m n_t o_t) $$ Ht with ⟨%hs0, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | postWrap c n_ext n_t' =>
        refine ⟨hn, fun _ => ?_⟩
        rw [hni_eq c n_ext n_t' rfl]; exact hs0
      | _ => exact hn
    iexists n_t, o_t; isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hidem⟩
    iexact Ht'
  | .scopedPreWrap wrapFn cs t₀, m, need, unemOut => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, hp⟩, Ht⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t₀ m n_t o_t) $$ Ht with ⟨%hs0, Ht'⟩
    isplitr
    · ipureintro
      cases need with
      | scopedPreWrap n_ext n_t' =>
        refine ⟨hn, fun _ => ?_⟩
        rw [hni_eq n_ext n_t' rfl]; exact hs0
      | _ => exact hn
    iexists n_t, o_t, preOf, restoreOf; isplitr; · ipureintro; exact ⟨hn, hni_eq, ho, hp⟩
    iexact Ht'

theorem BackTreeMaskRun.doneNeedShape
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (dm : BackDoneMask)
      (need unemOut : BackKeyTree) (done : Bool),
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        ⌜dm.DoneNeedShape t need⌝ ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done
  | t, m, dm, need, unemOut, true => by
    unfold BackTreeMaskRun
    iintro ⟨%⟨hd, hm⟩, H⟩
    icases (BackTreeRun_done_needShape env ctx bridge L γt slotRes MSpecs t m need unemOut) $$ H with ⟨%hsh, H'⟩
    isplitr; · ipureintro; unfold BackDoneMask.DoneNeedShape; simp only [hd, ↓reduceIte]; exact hsh
    isplitr; · ipureintro; exact ⟨hd, hm⟩
    iexact H'
  | .leaf _, _, .leaf false, _, _, false | .bypass _ _ _, _, .bypass false, _, _, false => by
    iintro H; isplitr; · ipureintro; trivial
    iexact H
  | .compose t₁ t₂, m, .compose false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₁ m dl n₁ o₁ dl.isDone) $$ H1 with
      ⟨%hs1, H1'⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₂ m dr n₂ o₂ dr.isDone) $$ H2 with
      ⟨%hs2, H2'⟩
    isplitr; · ipureintro; exact ⟨hs1, hs2⟩
    iexists n₁, n₂, o₁, o₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
    iframe H1' H2'
  | .seq t₁ t₂, m, .seq false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₁ m dl n₁ o₁ dl.isDone) $$ H1 with
      ⟨%hs1, H1'⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₂ m dr n₂ o₂ dr.isDone) $$ H2 with
      ⟨%hs2, H2'⟩
    isplitr; · ipureintro; exact ⟨hs1, hs2⟩
    iexists n₁, n₂, o₁, o₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
    iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, .preWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_ext, %n_t, %o_t, %⟨rfl, rfl, hp⟩, Hc, Ht⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hs0, Ht'⟩
    isplitr; · ipureintro; exact hs0
    iexists conv, n_ext, n_t, o_t; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
    iframe Hc Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, .postWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_t, %o_ext, %o_t, %⟨rfl, rfl, hp⟩, Hc, Ht⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hs0, Ht'⟩
    isplitr; · ipureintro; exact hs0
    iexists conv, n_t, o_ext, o_t; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
    iframe Hc Ht'
  | .scopedPreWrap wrapFn cs t₀, m, .scopedPreWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf, %⟨rfl, rfl, hp⟩, #Hf, #Hb, Ht⟩
    icases (BackTreeMaskRun.doneNeedShape env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
      ⟨%hs0, Ht'⟩
    isplitr; · ipureintro; exact hs0
    iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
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
private theorem BackTreeUnblockedOut.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} :
    ∀ (dm : BackDoneMask) (done : Bool) {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      dm.Matches t done → dm.ConsistentWith m t nt ot →
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.pruneDoneZeroLeaves dm) remSelf (nt.pruneZero dm t) (ot.pruneZero dm t)
        blocked readyOut := by
  intro dm done t remSelf nt ot blocked readyOut hm hcons hu
  by_cases hd : dm.isDone = true
  · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, ↓reduceIte] at hcons
    rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
      have := hu.sub_out q hq; rw [hcons.2.2.1] at this; cases this]
    exact .nil
  · induction hu generalizing dm done with
    | nil => exact .nil
    | empty_blocked =>
      rw [← (BackKeyTree.pruneZero_flatten hm hcons).2]
      exact .empty_blocked
    | mono_ready hs _ ih => exact .mono_ready hs (ih dm done hm hcons hd)
    | append _ _ ih1 ih2 => exact .append (ih1 dm done hm hcons hd) (ih2 dm done hm hcons hd)
    | @leaf u _ _ _ _ hdisj =>
      unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false => exact .leaf hdisj
      | _ => exact False.elim hm.2
    | @preWrapFalse pre pNew pOld pF pInt t₀ _ n_ext n_t o_t c_o _ readyOut hdisjNew hu_sub ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨⟨rfl, _⟩, _, _, _, hci⟩
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .preWrapFalse hdisjNew ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @preWrapTrue pre pNew pOld pF pInt t₀ _ n_t o_t c_o _ readyOut hu_sub ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨⟨rfl, _⟩, _, _, _, hci⟩
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .preWrapTrue ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @postWrapFalse t₀ post pOld pNew pOver pInt _ n_t o_ext o_t c_n _ readyOut hdisjOld hsub hu_sub ih =>
      have hm0 := hm; have hcons0 := hcons
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨⟨rfl, _⟩, _, _, _, hci⟩
        have hfl := BackKeyTree.pruneZero_flatten hm0 hcons0
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .postWrapFalse hdisjOld (fun q hq => by
          have := hfl.2; simp only [BackKeyTree.pruneZero, hd, Bool.false_eq_true, ↓reduceIte,
            BackKeyTree.flatten] at this
          rw [this]; exact hsub q hq) ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @postWrapFalse_conv t₀ post pOld pNew pOver pInt _ n_t o_ext o_t c_n _ hsub hu_sub ih =>
      have hm0 := hm; have hcons0 := hcons
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨⟨rfl, _⟩, _, _, _, hci⟩
        have hfl := BackKeyTree.pruneZero_flatten hm0 hcons0
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .postWrapFalse_conv (fun q hq => by
          have := hfl.2; simp only [BackKeyTree.pruneZero, hd, Bool.false_eq_true, ↓reduceIte,
            BackKeyTree.flatten] at this
          rw [this]; exact hsub q hq) ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show pOld = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @postWrapTrue t₀ post pOld pNew pOver pInt _ n_t o_t c_n _ readyOut hu_sub ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨⟨rfl, _⟩, _, _, _, hci⟩
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .postWrapTrue ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @scopedPreWrap wrapFn cs t₀ _ n_ext n_t o_t _ readyOut hu_sub ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        rcases hcons with ⟨_, _, _, hci⟩
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        refine .scopedPreWrap ?_
        by_cases hdi : di.isDone = true
        · unfold BackDoneMask.ConsistentWith at hci; simp only [hdi, ↓reduceIte] at hci
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu_sub.sub_out q hq; rw [hci.2.2.1] at this; cases this]
          exact .nil
        · exact ih di di.isDone hm.2 hci hdi
      | _ => exact False.elim hm.2
    | @compose_left t₁ t₂ _ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ readyOut hrem hs1o hs2o hni2 hni1 ho12 hu1 ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
        have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine .compose_left hrem
          (fun q => by rw [hf1.2]; exact hs1o q) (fun q => by rw [hf2.2]; exact hs2o q)
          (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
          (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp) ?_
        by_cases hdl : dl.isDone = true
        · have hc1 := hcons.1; unfold BackDoneMask.ConsistentWith at hc1; simp only [hdl, ↓reduceIte] at hc1
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu1.sub_out q hq; rw [hc1.2.2.1] at this; cases this]
          exact .nil
        · exact ih dl dl.isDone hm.2.1 hcons.1 hdl
      | _ => exact False.elim hm.2
    | @compose_right t₁ t₂ _ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ readyOut hrem hs1o hs2o hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
        have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine .compose_right hrem
          (fun q => by rw [hf1.2]; exact hs1o q) (fun q => by rw [hf2.2]; exact hs2o q)
          (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
          (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp) ?_ ?_
        · by_cases hdl : dl.isDone = true
          · have hc1 := hcons.1; unfold BackDoneMask.ConsistentWith at hc1; simp only [hdl, ↓reduceIte] at hc1
            rw [show edge₂ = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
              have := hu1.sub_out q hq; rw [hc1.2.2.1] at this; cases this]
            exact .nil
          · exact ih1 dl dl.isDone hm.2.1 hcons.1 hdl
        · by_cases hdr : dr.isDone = true
          · have hc2 := hcons.2; unfold BackDoneMask.ConsistentWith at hc2; simp only [hdr, ↓reduceIte] at hc2
            rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
              have := hu2.sub_out q hq; rw [hc2.2.2.1] at this; cases this]
            exact .nil
          · exact ih2 dr dr.isDone hm.2.2 hcons.2 hdr
      | _ => exact False.elim hm.2
    | @seq_left t₁ t₂ _ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ readyOut hrem hs1o hs2o hni2 hni1 ho12 hu1 ih =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
        have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine .seq_left hrem
          (fun q => by rw [hf1.2]; exact hs1o q) (fun q => by rw [hf2.2]; exact hs2o q)
          (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
          (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp) ?_
        by_cases hdl : dl.isDone = true
        · have hc1 := hcons.1; unfold BackDoneMask.ConsistentWith at hc1; simp only [hdl, ↓reduceIte] at hc1
          rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
            have := hu1.sub_out q hq; rw [hc1.2.2.1] at this; cases this]
          exact .nil
        · exact ih dl dl.isDone hm.2.1 hcons.1 hdl
      | _ => exact False.elim hm.2
    | @seq_right t₁ t₂ _ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ readyOut hrem hs1o hs2o hni2 hni1 ho12 hu1 hu2 ih1 ih2 =>
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      cases dm with
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
        have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
        unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine .seq_right hrem
          (fun q => by rw [hf1.2]; exact hs1o q) (fun q => by rw [hf2.2]; exact hs2o q)
          (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
          (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp) ?_ ?_
        · by_cases hdl : dl.isDone = true
          · have hc1 := hcons.1; unfold BackDoneMask.ConsistentWith at hc1; simp only [hdl, ↓reduceIte] at hc1
            rw [show edge₂ = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
              have := hu1.sub_out q hq; rw [hc1.2.2.1] at this; cases this]
            exact .nil
          · exact ih1 dl dl.isDone hm.2.1 hcons.1 hdl
        · by_cases hdr : dr.isDone = true
          · have hc2 := hcons.2; unfold BackDoneMask.ConsistentWith at hc2; simp only [hdr, ↓reduceIte] at hc2
            rw [show readyOut = [] from List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
              have := hu2.sub_out q hq; rw [hc2.2.2.1] at this; cases this]
            exact .nil
          · exact ih2 dr dr.isDone hm.2.2 hcons.2 hdr
      | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePlan.pruneDoneZeroLeaves {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree}
      {dm : BackDoneMask} {done : Bool},
      dm.Matches t done → dm.ConsistentWith m t nt ot → dm.DoneNeedShape t nt →
      BackTreePlan t remSelf nt ot →
      BackTreePlan (t.pruneDoneZeroLeaves dm) remSelf (nt.pruneZero dm t) (ot.pruneZero dm t)
  | t, remSelf, nt, ot, dm, done, hm, hcons, hsh, hp => by
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, ↓reduceIte] at hcons
      unfold BackDoneMask.DoneNeedShape at hsh; simp only [hd, ↓reduceIte] at hsh
      have hnil := hp.remSelf_nil_of_out_nil hcons.2.2.1
      rw [hnil]
      unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
      simp only [hd, ↓reduceIte]
      exact BackTreePlan.pruneAllZeroLeaves hp hsh hcons.2.2.1
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackDoneMask.DoneNeedShape at hsh; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsh
      unfold BackTree.pruneDoneZeroLeaves BackKeyTree.pruneZero
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf u => cases hp; exact .leaf _ _ _ | _ => exact False.elim hm.2
      | bypass b => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass fn sig ik => cases hp; exact .bypass _ _ _ _ _ | _ => exact False.elim hm.2
      | compose b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases nt with
          | compose n₁ n₂ =>
            cases ot with
            | compose o₁ o₂ =>
              cases hp with
              | compose_rlr hp1 hp2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
                have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
                have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
                exact .compose_rlr
                  (BackTreePlan.pruneDoneZeroLeaves hm.2.1 hcons.1 hsh.1 hp1)
                  (BackTreePlan.pruneDoneZeroLeaves hm.2.2 hcons.2 hsh.2 hp2)
                  hrem
                  (fun q => by rw [hf1.2]; exact hs1 q) (fun q => by rw [hf2.2]; exact hs2 q)
                  (fun q => by rw [hf1.1]; exact hn1 q) (fun q => by rw [hf2.1]; exact hn2 q)
                  (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
                  (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp)
                  (BackTreeUnblockedOut.pruneDoneZeroLeaves dl dl.isDone hm.2.1 hcons.1 hu)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | seq b dl dr => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases nt with
          | seq n₁ n₂ =>
            cases ot with
            | seq o₁ o₂ =>
              cases hp with
              | seq hp1 hp2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
                have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hcons.1
                have hf2 := BackKeyTree.pruneZero_flatten hm.2.2 hcons.2
                exact .seq
                  (BackTreePlan.pruneDoneZeroLeaves hm.2.1 hcons.1 hsh.1 hp1)
                  (BackTreePlan.pruneDoneZeroLeaves hm.2.2 hcons.2 hsh.2 hp2)
                  hrem
                  (fun q => by rw [hf1.2]; exact hs1 q) (fun q => by rw [hf2.2]; exact hs2 q)
                  (fun q => by rw [hf1.1]; exact hn1 q) (fun q => by rw [hf2.1]; exact hn2 q)
                  (fun p hp => by rw [hf2.1]; exact hni2 p hp) (fun p hp => by rw [hf1.1]; exact hni1 p hp)
                  (fun p hp => by rw [hf1.2] at hp; rw [hf2.2]; exact ho12 p hp)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | preWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap pre pNew pOld pF pInt t₀ =>
          cases nt with
          | preWrap c n_ext n_t =>
            cases ot with
            | preWrap co o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              simp only [beq_self_eq_true, ↓reduceIte]
              cases hp with
              | preWrapFalse _ _ _ _ _ hp0 hno hnn hle hcnt =>
                have hfl_ext : (if (n_ext == n_t) = true then n_t.pruneZero di t₀ else n_ext).flatten = n_ext.flatten := by
                  by_cases heq : n_ext = n_t
                  · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.1]
                  · have hbf : (n_ext == n_t) = false := beq_false_of_ne heq
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact .preWrapFalse pre pNew pOld pF pInt
                  (BackTreePlan.pruneDoneZeroLeaves hm.2 hci hsh hp0) hno hnn
                  (fun q => by rw [hf0.1]; exact hle q) (fun q => by rw [hfl_ext, hf0.1]; exact hcnt q)
              | preWrapTrue _ _ _ _ _ hp0 =>
                simp only [beq_self_eq_true, ↓reduceIte]
                exact .preWrapTrue pre pNew pOld pF pInt
                  (BackTreePlan.pruneDoneZeroLeaves hm.2 hci hsh hp0)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | postWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ post pOld pNew pOver pInt =>
          cases nt with
          | postWrap cn n_ext n_t =>
            cases ot with
            | postWrap postConv o_ext o_t =>
              rcases hcons with ⟨⟨rfl, rfl⟩, _, _, _, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              simp only [beq_self_eq_true, ↓reduceIte]
              cases hp with
              | postWrapFalse _ _ _ _ _ hp0 hno hle hcnt =>
                have hfl_ext : (if (o_ext == o_t) = true then o_t.pruneZero di t₀ else o_ext).flatten = o_ext.flatten := by
                  by_cases heq : o_ext = o_t
                  · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.2]
                  · have hbf : (o_ext == o_t) = false := beq_false_of_ne heq
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact .postWrapFalse post pOld pNew pOver pInt
                  (BackTreePlan.pruneDoneZeroLeaves hm.2 hci hsh hp0) hno
                  (fun q => by rw [hf0.2]; exact hle q) (fun q => by rw [hfl_ext, hf0.2]; exact hcnt q)
              | postWrapTrue _ _ _ _ _ hp0 =>
                simp only [beq_self_eq_true, ↓reduceIte]
                exact .postWrapTrue post pOld pNew pOver pInt
                  (BackTreePlan.pruneDoneZeroLeaves hm.2 hci hsh hp0)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2
      | scopedPreWrap b di => cases b with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap wrapFn cs t₀ =>
          cases nt with
          | scopedPreWrap n_ext n_t =>
            cases ot with
            | scopedPreWrap o_ext o_t =>
              rcases hcons with ⟨rfl, _, _, hci⟩
              have hf0 := BackKeyTree.pruneZero_flatten hm.2 hci
              simp only [beq_self_eq_true, ↓reduceIte]
              cases hp with
              | scopedPreWrap _ _ cs_rem hp0 hcs hcnt =>
                have hfl_ext : (if (n_ext == n_t) = true then n_t.pruneZero di t₀ else n_ext).flatten = n_ext.flatten := by
                  by_cases heq : n_ext = n_t
                  · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.1]
                  · have hbf : (n_ext == n_t) = false := beq_false_of_ne heq
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                exact .scopedPreWrap wrapFn cs cs_rem
                  (BackTreePlan.pruneDoneZeroLeaves hm.2 hci hsh hp0) hcs
                  (fun q => by rw [hfl_ext, hf0.1]; exact hcnt q)
            | _ => exact False.elim hcons
          | _ => exact False.elim hcons
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut.of_zeroLeafEqv {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt₁ ot₁ : BackKeyTree} (nt₂ ot₂ : BackKeyTree) {blocked readyOut : List (BackSlotKey × SymTy)},
      nt₁.ZeroLeafEqv false nt₂ → ot₁.ZeroLeafEqv true ot₂ →
      BackTreeUnblockedOut t remSelf nt₁ ot₁ blocked readyOut →
      BackTreeUnblockedOut t remSelf nt₂ ot₂ blocked readyOut
  | t, remSelf, nt₁, ot₁, nt₂, ot₂, blocked, readyOut, hnt, hot, hu => by
    induction hu generalizing nt₂ ot₂ with
    | nil => exact .nil
    | empty_blocked => rw [hot.flatten_eq]; exact .empty_blocked
    | mono_ready hs _ ih => exact .mono_ready hs (ih nt₂ ot₂ hnt hot)
    | append _ _ ih1 ih2 => exact .append (ih1 nt₂ ot₂ hnt hot) (ih2 nt₂ ot₂ hnt hot)
    | leaf hdisj =>
      rw [hot.flatten_eq]
      exact .leaf fun p hp => by rw [← hnt.flatten_eq]; exact hdisj p hp
    | preWrapFalse hdisj _ ih =>
      cases hnt with | preWrap _ _ hnt' =>
      cases hot with | preWrap _ ho_eq hot' =>
      rw [ho_eq rfl]
      exact .preWrapFalse hdisj (ih _ _ hnt' hot')
    | preWrapTrue _ ih =>
      cases hnt with | preWrap _ hn_eq hnt' =>
      cases hot with | preWrap _ ho_eq hot' =>
      rw [hn_eq rfl, ho_eq rfl]
      exact .preWrapTrue (ih _ _ hnt' hot')
    | postWrapFalse hdisjOld hsub _ ih =>
      cases hnt with | postWrap _ hn_eq hnt' =>
      cases hot with | postWrap ho_fl _ hot' =>
      rw [hn_eq rfl]
      exact .postWrapFalse hdisjOld (fun q hq => ho_fl ▸ hsub q hq) (ih _ _ hnt' hot')
    | postWrapFalse_conv hsub _ ih =>
      cases hnt with | postWrap _ hn_eq hnt' =>
      cases hot with | postWrap ho_fl _ hot' =>
      rw [hn_eq rfl]
      exact .postWrapFalse_conv (fun q hq => ho_fl ▸ hsub q hq) (ih _ _ hnt' hot')
    | postWrapTrue _ ih =>
      cases hnt with | postWrap _ hn_eq hnt' =>
      cases hot with | postWrap _ ho_eq hot' =>
      rw [hn_eq rfl, ho_eq rfl]
      exact .postWrapTrue (ih _ _ hnt' hot')
    | scopedPreWrap _ ih =>
      cases hnt with | scopedPreWrap _ _ hnt' =>
      cases hot with | scopedPreWrap _ ho_eq hot' =>
      rw [ho_eq rfl rfl]
      exact .scopedPreWrap (ih _ _ hnt' hot')
    | compose_left hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
      cases hnt with | compose hnt1 hnt2 => cases hot with | compose hot1 hot2 =>
      exact .compose_left hrem (fun q => by rw [← hot1.flatten_eq]; exact hs1o q)
        (fun q => by rw [← hot2.flatten_eq]; exact hs2o q) (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp) (ih _ _ hnt1 hot1)
    | compose_right hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
      cases hnt with | compose hnt1 hnt2 => cases hot with | compose hot1 hot2 =>
      exact .compose_right hrem (fun q => by rw [← hot1.flatten_eq]; exact hs1o q)
        (fun q => by rw [← hot2.flatten_eq]; exact hs2o q) (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp)
        (ih1 _ _ hnt1 hot1) (ih2 _ _ hnt2 hot2)
    | seq_left hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
      cases hnt with | seq hnt1 hnt2 => cases hot with | seq hot1 hot2 =>
      exact .seq_left hrem (fun q => by rw [← hot1.flatten_eq]; exact hs1o q)
        (fun q => by rw [← hot2.flatten_eq]; exact hs2o q) (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp) (ih _ _ hnt1 hot1)
    | seq_right hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
      cases hnt with | seq hnt1 hnt2 => cases hot with | seq hot1 hot2 =>
      exact .seq_right hrem (fun q => by rw [← hot1.flatten_eq]; exact hs1o q)
        (fun q => by rw [← hot2.flatten_eq]; exact hs2o q) (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp)
        (ih1 _ _ hnt1 hot1) (ih2 _ _ hnt2 hot2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePlan.of_zeroLeafEqv {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt₁ ot₁ : BackKeyTree} (nt₂ ot₂ : BackKeyTree),
      nt₁.ZeroLeafEqv false nt₂ → ot₁.ZeroLeafEqv true ot₂ →
      BackTreePlan t remSelf nt₁ ot₁ →
      BackTreePlan t remSelf nt₂ ot₂
  | t, remSelf, nt₁, ot₁, nt₂, ot₂, hnt, hot, hp => by
    induction hp generalizing nt₂ ot₂ with
    | leaf u _ _ => exact .leaf u nt₂ ot₂
    | bypass fn sig ik _ _ => exact .bypass fn sig ik nt₂ ot₂
    | preWrapFalse pre pNew pOld pF pInt _ hno hnn hle hcnt ih =>
      cases hnt with | preWrap hn_fl _ hnt' =>
      cases hot with | preWrap _ ho_eq hot' =>
      rw [ho_eq rfl]
      exact .preWrapFalse pre pNew pOld pF pInt (ih _ _ hnt' hot') hno hnn
        (fun q => by rw [← hnt'.flatten_eq]; exact hle q)
        (fun q => by rw [← hn_fl, ← hnt'.flatten_eq]; exact hcnt q)
    | preWrapTrue pre pNew pOld pF pInt _ ih =>
      cases hnt with | preWrap _ hn_eq hnt' =>
      cases hot with | preWrap _ ho_eq hot' =>
      rw [hn_eq rfl, ho_eq rfl]
      exact .preWrapTrue pre pNew pOld pF pInt (ih _ _ hnt' hot')
    | postWrapFalse post pOld pNew pOver pInt _ hno hle hcnt ih =>
      cases hnt with | postWrap _ hn_eq hnt' =>
      cases hot with | postWrap ho_fl _ hot' =>
      rw [hn_eq rfl]
      exact .postWrapFalse post pOld pNew pOver pInt (ih _ _ hnt' hot') hno
        (fun q => by rw [← hot'.flatten_eq]; exact hle q)
        (fun q => by rw [← ho_fl, ← hot'.flatten_eq]; exact hcnt q)
    | postWrapTrue post pOld pNew pOver pInt _ ih =>
      cases hnt with | postWrap _ hn_eq hnt' =>
      cases hot with | postWrap _ ho_eq hot' =>
      rw [hn_eq rfl, ho_eq rfl]
      exact .postWrapTrue post pOld pNew pOver pInt (ih _ _ hnt' hot')
    | scopedPreWrap wrapFn cs cs_rem _ hcs hcnt ih =>
      cases hnt with | scopedPreWrap hn_fl _ hnt' =>
      cases hot with | scopedPreWrap _ ho_eq hot' =>
      rw [ho_eq rfl rfl]
      exact .scopedPreWrap wrapFn cs cs_rem (ih _ _ hnt' hot') hcs
        (fun q => by rw [← hn_fl, ← hnt'.flatten_eq]; exact hcnt q)
    | compose_rlr _ _ hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu ih1 ih2 =>
      cases hnt with | compose hnt1 hnt2 => cases hot with | compose hot1 hot2 =>
      exact .compose_rlr (ih1 _ _ hnt1 hot1) (ih2 _ _ hnt2 hot2) hrem
        (fun q => by rw [← hot1.flatten_eq]; exact hs1 q) (fun q => by rw [← hot2.flatten_eq]; exact hs2 q)
        (fun q => by rw [← hnt1.flatten_eq]; exact hn1 q) (fun q => by rw [← hnt2.flatten_eq]; exact hn2 q)
        (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp)
        (BackTreeUnblockedOut.of_zeroLeafEqv _ _ hnt1 hot1 hu)
    | seq _ _ hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 ih1 ih2 =>
      cases hnt with | seq hnt1 hnt2 => cases hot with | seq hot1 hot2 =>
      exact .seq (ih1 _ _ hnt1 hot1) (ih2 _ _ hnt2 hot2) hrem
        (fun q => by rw [← hot1.flatten_eq]; exact hs1 q) (fun q => by rw [← hot2.flatten_eq]; exact hs2 q)
        (fun q => by rw [← hnt1.flatten_eq]; exact hn1 q) (fun q => by rw [← hnt2.flatten_eq]; exact hn2 q)
        (fun p hp => by rw [← hnt2.flatten_eq]; exact hni2 p hp)
        (fun p hp => by rw [← hnt1.flatten_eq]; exact hni1 p hp)
        (fun p hp => by rw [← hot1.flatten_eq] at hp; rw [← hot2.flatten_eq]; exact ho12 p hp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {ks : List BackSlotKey},
      (∀ k ∈ t.guardKeys, k ∉ ks) →
      (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ ks) →
      ∀ b ∈ t.pruneAllZeroLeaves.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ ks
  | .leaf u, ks, _, _, b, hb, k, hk => by
    unfold BackTree.pruneAllZeroLeaves at hb
    split at hb
    · simp only [BackTree.bypassReqs, List.mem_singleton] at hb; subst hb
      simp [BypassSig.doneKeys] at hk
    · simp [BackTree.bypassReqs] at hb
  | .bypass _ _ _, _, _, hbp, b, hb, k, hk => hbp b hb k hk
  | .compose t₁ t₂, ks, hg, hbp, b, hb, k, hk
  | .seq t₁ t₂, ks, hg, hbp, b, hb, k, hk => by
    simp only [BackTree.guardKeys, List.mem_append] at hg
    simp only [BackTree.pruneAllZeroLeaves, BackTree.bypassReqs, List.mem_append, List.mem_filter] at hb
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · refine BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys (t := t₁)
        (fun k' hk' => hg k' (Or.inl hk')) (fun b' hb' k' hk' => ?_) b h1 k hk
      by_cases hm2 : b' ∈ t₂.ownedBypasses
      · exact hg k' (Or.inr (t₂.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
          ⟨b', hm2, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk' ⊢; exact Or.inl hk'⟩)))
      · exact hbp b' (List.mem_append_left _ (List.mem_filter.mpr ⟨hb', by simp [hm2]⟩)) k' hk'
    · refine BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys (t := t₂)
        (fun k' hk' => hg k' (Or.inr hk')) (fun b' hb' k' hk' => ?_) b h2 k hk
      by_cases hm1 : b' ∈ t₁.ownedBypasses
      · exact hg k' (Or.inl (t₁.ownedBypassKeys_sub_guardKeys (List.mem_flatMap.mpr
          ⟨b', hm1, by simp only [BypassSig.guardKeys, BypassSig.doneKeys, List.mem_append] at hk' ⊢; exact Or.inl hk'⟩)))
      · exact hbp b' (List.mem_append_right _ (List.mem_filter.mpr ⟨hb', by simp [hm1]⟩)) k' hk'
  | .preWrap _ _ _ _ _ t₀, ks, hg, hbp, b, hb, k, hk =>
    BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys (t := t₀)
      (fun k' hk' => hg k' (List.mem_append_left _ (List.mem_append_right _ hk'))) hbp b hb k hk
  | .postWrap t₀ _ _ _ _ _, ks, hg, hbp, b, hb, k, hk =>
    BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys (t := t₀)
      (fun k' hk' => hg k' (List.mem_append_left _ (List.mem_append_left _ hk'))) hbp b hb k hk
  | .scopedPreWrap _ _ t₀, ks, hg, hbp, b, hb, k, hk =>
    BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys (t := t₀) hg hbp b hb k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem pruneZero_cross_bypass {ctx : PolyTyCtx Eff krate fd}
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

theorem BackTreeRun.pruneAllZeroLeaves_true
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ {t : BackTree ctx GF} {m : SlotValMap ctx} {need unemOut : BackKeyTree},
      t.CleanWF →
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t.pruneAllZeroLeaves
          (need.pruneAllZero t) (unemOut.pruneAllZero t) true
  | .leaf u, m, need, unemOut, _ => by
    by_cases hfs : u.firedSet.isEmpty
    · have hfnil : u.firedSet = [] := List.isEmpty_iff.mp hfs
      simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero, hfs, ↓reduceIte]
      conv => lhs; unfold BackTreeRun LeafFiredState
      iintro ⟨_, %⟨_, hidem⟩, _⟩
      iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m u.fn
        { firedKeys := [], overOldPairs := [], idleInKeys := [] } u.internalKeys (.leaf []) (.leaf []) true)
      ipureintro
      refine ⟨rfl, rfl, (fun m₀ _ => hidem m₀ fun _ hk => by rw [hfnil] at hk; cases hk),
        (fun m₀ _ => hidem m₀ fun _ hk => by rw [hfnil] at hk; cases hk)⟩
    · simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero, hfs, Bool.false_eq_true, ↓reduceIte]
      exact .rfl
  | .bypass _ _ _, _, need, unemOut, _ => by cases need <;> cases unemOut <;> exact .rfl
  | .compose t₁ t₂, m, need, unemOut, hc => by
    obtain ⟨_, _, w1, _, _, _, _, _, gk1, _, _, rb1', _, ob1', br1⟩ := t₁.pruneAllZeroLeaves_keys hc.1
    obtain ⟨_, _, w2, _, _, _, _, _, gk2, _, _, rb2', _, ob2', br2⟩ := t₂.pruneAllZeroLeaves_keys hc.2
    unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.1) $$ H1 with H1'
    icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2) $$ H2 with H2'
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero]
    iexists n₁.pruneAllZero t₁, n₂.pruneAllZero t₂, o₁.pruneAllZero t₁, o₂.pruneAllZero t₂, true, true
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl,
        (fun k hk hm => w1 ▸ hg21 k (gk2 k hk) hm),
        (fun k hk hm => w2 ▸ hg12 k (gk1 k hk) hm),
        pruneZero_cross_bypass w1 br2 ob1' rb1' hb21,
        pruneZero_cross_bypass w2 br1 ob2' rb2' hb12⟩
    iframe H1' H2'
  | .seq t₁ t₂, m, need, unemOut, hc => by
    obtain ⟨_, i1, w1, _, _, _, _, _, gk1, _, _, rb1', _, ob1', br1⟩ := t₁.pruneAllZeroLeaves_keys hc.2.1
    obtain ⟨_, _, w2, ao2, _, _, _, _, gk2, _, _, rb2', _, ob2', br2⟩ := t₂.pruneAllZeroLeaves_keys hc.2.2
    conv => lhs; unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12, _, hi1o2⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs t₁ m n₁ o₁) $$ H1 with ⟨%⟨hn1, _⟩, H1⟩
    have hn1_p := BackKeyTree.pruneAllZero_flatten_nil (t := t₁) hn1
    icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.1) $$ H1 with H1'
    icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2) $$ H2 with H2'
    simp only [BackTree.pruneAllZeroLeaves, BackKeyTree.pruneAllZero]
    iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m
      t₁.pruneAllZeroLeaves t₂.pruneAllZeroLeaves
      (.seq (n₁.pruneAllZero t₁) (n₂.pruneAllZero t₂))
      (.seq (o₁.pruneAllZero t₁) (o₂.pruneAllZero t₂)) true)
    iexists n₁.pruneAllZero t₁, n₂.pruneAllZero t₂, o₁.pruneAllZero t₁, o₂.pruneAllZero t₂, true, true
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl,
        (fun k hk hm => w1 ▸ hg21 k (gk2 k hk) hm),
        (fun k hk hm => w2 ▸ hg12 k (gk1 k hk) hm),
        pruneZero_cross_bypass w1 br2 ob1' rb1' hb21,
        pruneZero_cross_bypass w2 br1 ob2' rb2' hb12,
        (fun p hp => by rw [hn1_p] at hp; cases hp),
        (fun k hk => ao2 ▸ hi1o2 k (i1 ▸ hk))⟩
    iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, need, unemOut, hc => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hne_need, hni_eq, ho, hall, hidem⟩, Ht⟩
    have ho_p := BackKeyTree.pruneAllZero_flatten_nil (t := .preWrap pre pNew pOld pF pInt t₀) ho
    simp only [BackTree.pruneAllZeroLeaves]
    cases need with
    | preWrap c k_ext k_t =>
      have hc_t : c = true := by cases c with | true => rfl | false => exact absurd rfl (hne_need k_ext k_t)
      subst hc_t
      by_cases heq : k_ext = k_t
      · subst k_ext
        have hbn : (k_t != k_t) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte]
        have heq_nt : n_t = k_t := (hni_eq k_t k_t rfl).symm
        subst n_t
        have hk_p_nil : (k_t.pruneAllZero t₀).flatten = [] :=
          BackKeyTree.pruneAllZero_flatten_nil hn
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2) $$ Ht with Ht'
        iexists k_t.pruneAllZero t₀, o_t.pruneAllZero t₀
        isplitr
        · ipureintro; refine ⟨hk_p_nil, (fun _ _ h => by cases h), (fun _ _ h => by cases h; rfl),
            ho_p, hall, hidem⟩
        iexact Ht'
      · have hbn : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hbn, ↓reduceIte]
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2) $$ Ht with Ht'
        icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht' with Ht''
        rw [← t₀.emptyKeyTree_pruneAllZeroLeaves]
        iexists t₀.pruneAllZeroLeaves.emptyKeyTree, t₀.pruneAllZeroLeaves.emptyKeyTree
        isplitr
        · ipureintro; refine ⟨t₀.pruneAllZeroLeaves.emptyKeyTree_flatten, (fun _ _ h => by cases h),
            (fun _ _ h => by cases h; rfl), ho_p, hall, hidem⟩
        iexact Ht''
    | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
      icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2) $$ Ht with Ht'
      iexists n_t.pruneAllZero t₀, o_t.pruneAllZero t₀
      isplitr; · ipureintro; refine ⟨hn, (fun _ _ h => by cases h), (fun _ _ h => by cases h), ho_p, hall, hidem⟩
      iexact Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, need, unemOut, hc => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hidem⟩, Ht⟩
    have ho_p := BackKeyTree.pruneAllZero_flatten_nil (t := .postWrap t₀ post pOld pNew pOver pInt) ho
    simp only [BackTree.pruneAllZeroLeaves]
    cases need with
    | postWrap c k_ext k_t =>
      by_cases heq : k_ext = k_t
      · subst k_ext
        have hbn : (k_t != k_t) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte]
        have heq_nt : n_t = k_t := (hni_eq c k_t k_t rfl).symm
        subst n_t
        have hk_p_nil : (k_t.pruneAllZero t₀).flatten = [] :=
          BackKeyTree.pruneAllZero_flatten_nil hn
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2.2.2) $$ Ht with Ht'
        iexists k_t.pruneAllZero t₀, o_t.pruneAllZero t₀
        isplitr; · ipureintro; refine ⟨hk_p_nil, (fun _ _ _ h => by cases h; rfl), ho_p, hidem⟩
        iexact Ht'
      · have hbn : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hbn, ↓reduceIte]
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2.2.2) $$ Ht with Ht'
        icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht' with Ht''
        rw [← t₀.emptyKeyTree_pruneAllZeroLeaves]
        iexists t₀.pruneAllZeroLeaves.emptyKeyTree, t₀.pruneAllZeroLeaves.emptyKeyTree
        isplitr; · ipureintro; refine ⟨t₀.pruneAllZeroLeaves.emptyKeyTree_flatten, (fun _ _ _ h => by cases h; rfl), ho_p, hidem⟩
        iexact Ht''
    | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
      icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc.2.2.2.2) $$ Ht with Ht'
      iexists n_t.pruneAllZero t₀, o_t.pruneAllZero t₀
      isplitr; · ipureintro; refine ⟨hn, (fun _ _ _ h => by cases h), ho_p, hidem⟩
      iexact Ht'
  | .scopedPreWrap wrapFn cs t₀, m, need, unemOut, hc => by
    unfold BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, hc_ni, hbp_g, hwrap, hpre_out, hpre_none, hres⟩, Ht⟩
    have ho_p := BackKeyTree.pruneAllZero_flatten_nil (t := .scopedPreWrap wrapFn cs t₀) ho
    obtain ⟨_, i0, w0, _, _, _, _, _, gk0, _, _, _, _, _, _⟩ := t₀.pruneAllZeroLeaves_keys hc
    have hc_ni' : ∀ c ∈ cs, c.1 ∉ t₀.pruneAllZeroLeaves.internalKeys ++
        t₀.pruneAllZeroLeaves.writtenKeys ++ t₀.pruneAllZeroLeaves.guardKeys := fun c hc_m hmem => by
      simp only [List.mem_append, i0, w0] at hmem
      exact hc_ni c hc_m (by
        simp only [List.mem_append]
        rcases hmem with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (gk0 c.1 h3))
    have hbp_g' : ∀ b ∈ t₀.pruneAllZeroLeaves.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ cs.map Prod.fst :=
      BackTree.pruneAllZeroLeaves_bypassReqs_doneKeys
        (fun k hk hmem => by
          rw [List.mem_map] at hmem; rcases hmem with ⟨c, hc_m, rfl⟩
          exact hc_ni c hc_m (List.mem_append_right _ hk))
        hbp_g
    have hwrap' : ∀ m₀, wrapFn m₀ = (do let m₁ ← t₀.pruneAllZeroLeaves.fn (preOf m₀); pure (restoreOf m₀ m₁)) :=
      fun m₀ => by rw [t₀.pruneAllZeroLeaves_fn]; exact hwrap m₀
    have hc0 : t₀.CleanWF := hc
    simp only [BackTree.pruneAllZeroLeaves]
    cases need with
    | scopedPreWrap k_ext k_t =>
      by_cases heq : k_ext = k_t
      · subst k_ext
        have hbn : (k_t != k_t) = false := by simp
        simp only [BackKeyTree.pruneAllZero, hbn, Bool.false_eq_true, ↓reduceIte]
        have heq_nt : n_t = k_t := (hni_eq k_t k_t rfl).symm
        subst n_t
        have hk_p_nil : (k_t.pruneAllZero t₀).flatten = [] :=
          BackKeyTree.pruneAllZero_flatten_nil hn
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc0) $$ Ht with Ht'
        iexists k_t.pruneAllZero t₀, o_t.pruneAllZero t₀, preOf, restoreOf
        isplitr; · ipureintro; exact ⟨hk_p_nil, (fun _ _ h => by cases h; rfl), ho_p,
          hc_ni', hbp_g', hwrap', hpre_out, hpre_none, hres⟩
        iexact Ht'
      · have hbn : (k_ext != k_t) = true := bne_iff_ne.mpr heq
        simp only [BackKeyTree.pruneAllZero, hbn, ↓reduceIte]
        icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc0) $$ Ht with Ht'
        icases (BackTreeRun_done_to_emptyKeyTree env ctx bridge L γt slotRes MSpecs) $$ Ht' with Ht''
        rw [← t₀.emptyKeyTree_pruneAllZeroLeaves]
        iexists t₀.pruneAllZeroLeaves.emptyKeyTree, t₀.pruneAllZeroLeaves.emptyKeyTree, preOf, restoreOf
        isplitr; · ipureintro; exact ⟨t₀.pruneAllZeroLeaves.emptyKeyTree_flatten, (fun _ _ h => by cases h; rfl), ho_p,
          hc_ni', hbp_g', hwrap', hpre_out, hpre_none, hres⟩
        iexact Ht''
    | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
      icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc0) $$ Ht with Ht'
      iexists n_t.pruneAllZero t₀, o_t.pruneAllZero t₀, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨hn, (fun _ _ h => by cases h), ho_p,
        hc_ni', hbp_g', hwrap', hpre_out, hpre_none, hres⟩
      iexact Ht'

private theorem BackTreeMaskRun.congr_done
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    {m : SlotValMap ctx} {t : BackTree ctx GF} {dm : BackDoneMask}
    {need unemOut : BackKeyTree} {d₁ d₂ : Bool} (h : d₁ = d₂) :
    BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut d₁ ⊢@{IProp GF}
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut d₂ := by
  subst h; exact .rfl

theorem BackTreeMaskRun.pruneDoneZeroLeaves
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff) :
    ∀ {t : BackTree ctx GF} {m : SlotValMap ctx} {dm : BackDoneMask}
      {need unemOut : BackKeyTree} {done : Bool},
      t.CleanWF → dm.Matches t done →
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m
          (t.pruneDoneZeroLeaves dm) (dm.pruneZero t) (need.pruneZero dm t) (unemOut.pruneZero dm t) done
  | t, m, dm, need, unemOut, true, hc, _ => by
    unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
    iintro ⟨%⟨hd, _⟩, H⟩
    simp only [hd, ↓reduceIte]
    icases (BackTreeRun.pruneAllZeroLeaves_true env ctx bridge L γt slotRes MSpecs hc) $$ H with H'
    isplitr
    · ipureintro; exact ⟨t.pruneAllZeroLeaves.fullDoneMask_isDone, t.pruneAllZeroLeaves.fullDoneMask_matches⟩
    iexact H'
  | .leaf u, m, dm, need, unemOut, false, _, hm => by
    cases dm with
    | leaf b => cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false => cases need <;> cases unemOut <;> exact .rfl
    | _ => simp [BackDoneMask.Matches] at hm
  | .bypass fn sig ik, m, dm, need, unemOut, false, _, hm => by
    cases dm with
    | bypass b => cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false => cases need <;> cases unemOut <;> exact .rfl
    | _ => simp [BackDoneMask.Matches] at hm
  | .compose t₁ t₂, m, dm, need, unemOut, false, hc, hm => by
    cases dm with
    | compose b dl dr =>
      cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false =>
      obtain ⟨_, _, w1, _, _, _, _, _, gk1, _, _, rb1', _, ob1', br1⟩ := t₁.pruneDoneZeroLeaves_keys dl hc.1
      obtain ⟨_, _, w2, _, _, _, _, _, gk2, _, _, rb2', _, ob2', br2⟩ := t₂.pruneDoneZeroLeaves_keys dr hc.2
      unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
      iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12⟩, H1, H2⟩
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.1 hm.2.1) $$ H1 with H1'
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.2 hm.2.2) $$ H2 with H2'
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (dl.pruneZero_isDone t₁).symm) $$ H1' with H1''
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (dr.pruneZero_isDone t₂).symm) $$ H2' with H2''
      simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
      iexists n₁.pruneZero dl t₁, n₂.pruneZero dr t₂, o₁.pruneZero dl t₁, o₂.pruneZero dr t₂
      isplitr
      · ipureintro
        exact ⟨rfl, rfl,
          (by change false = ((dl.pruneZero t₁).isDone && (dr.pruneZero t₂).isDone)
              rw [BackDoneMask.pruneZero_isDone, BackDoneMask.pruneZero_isDone]; exact hbool),
          (fun k hk hm' => w1 ▸ hg21 k (gk2 k hk) hm'),
          (fun k hk hm' => w2 ▸ hg12 k (gk1 k hk) hm'),
          pruneZero_cross_bypass w1 br2 ob1' rb1' hb21,
          pruneZero_cross_bypass w2 br1 ob2' rb2' hb12⟩
      iframe H1'' H2''
    | _ => simp [BackDoneMask.Matches] at hm
  | .seq t₁ t₂, m, dm, need, unemOut, false, hc, hm => by
    cases dm with
    | seq b dl dr =>
      cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false =>
      obtain ⟨_, i1, w1, _, _, _, _, _, gk1, _, _, rb1', _, ob1', br1⟩ := t₁.pruneDoneZeroLeaves_keys dl hc.2.1
      obtain ⟨_, _, w2, ao2, _, _, _, _, gk2, _, _, rb2', _, ob2', br2⟩ := t₂.pruneDoneZeroLeaves_keys dr hc.2.2
      unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
      iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hg21, hg12, hb21, hb12, hn1o2, hi1o2⟩, H1, H2⟩
      icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs t₁ m dl n₁ o₁ dl.isDone) $$ H1 with
        ⟨%hc1, H1⟩
      have hf1 := BackKeyTree.pruneZero_flatten hm.2.1 hc1
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.2.1 hm.2.1) $$ H1 with H1'
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.2.2 hm.2.2) $$ H2 with H2'
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (dl.pruneZero_isDone t₁).symm) $$ H1' with H1''
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (dr.pruneZero_isDone t₂).symm) $$ H2' with H2''
      simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
      iexists n₁.pruneZero dl t₁, n₂.pruneZero dr t₂, o₁.pruneZero dl t₁, o₂.pruneZero dr t₂
      isplitr
      · ipureintro
        exact ⟨rfl, rfl,
          (by change false = ((dl.pruneZero t₁).isDone && (dr.pruneZero t₂).isDone)
              rw [BackDoneMask.pruneZero_isDone, BackDoneMask.pruneZero_isDone]; exact hbool),
          (fun k hk hm' => w1 ▸ hg21 k (gk2 k hk) hm'),
          (fun k hk hm' => w2 ▸ hg12 k (gk1 k hk) hm'),
          pruneZero_cross_bypass w1 br2 ob1' rb1' hb21,
          pruneZero_cross_bypass w2 br1 ob2' rb2' hb12,
          (fun p hp q hq => hn1o2 p (hf1.1 ▸ hp) q (ao2 ▸ hq)),
          (fun k hk => ao2 ▸ hi1o2 k (i1 ▸ hk))⟩
      iframe H1'' H2''
    | _ => simp [BackDoneMask.Matches] at hm
  | .preWrap pre pNew pOld pF pInt t₀, m, dm, need, unemOut, false, hc, hm => by
    cases dm with
    | preWrap b di =>
      cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false =>
      obtain ⟨_, i0, w0, ao0, _, _, _, _, gk0, _, rb0, _, ob0, _, br0⟩ := t₀.pruneDoneZeroLeaves_keys di hc.2.2
      unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
      iintro ⟨%conv, %n_ext, %n_t, %o_t,
        %⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, hf, ht, h10, h11⟩, Hc, Ht⟩
      icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
        ⟨%hc0, Ht⟩
      have hf0 := BackKeyTree.pruneZero_flatten hm.2 hc0
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.2.2 hm.2) $$ Ht with Ht'
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (di.pruneZero_isDone t₀).symm) $$ Ht' with Ht''
      simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      iexists conv, (if n_ext == n_t then n_t.pruneZero di t₀ else n_ext), n_t.pruneZero di t₀, o_t.pruneZero di t₀
      isplitr
      · ipureintro
        have hfl_ext : (if (n_ext == n_t) = true then n_t.pruneZero di t₀ else n_ext).flatten = n_ext.flatten := by
          by_cases heq : n_ext = n_t
          · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.1]
          · have hbf : (n_ext == n_t) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, h1, h2, h3, h4,
          (fun k hk hmem => h5 k hk (by
            simp only [List.mem_append] at hmem ⊢
            rcases hmem with hin | hg
            · exact Or.inl (i0 ▸ hin)
            · exact Or.inr (gk0 k hg))),
          (fun p hp q hq => h6 p hp q (ao0 ▸ hq)),
          (fun p hp hw => h7 p hp (w0 ▸ hw)),
          (fun p hp hw => h8 p hp (w0 ▸ hw)),
          (fun k hk hw => h9 k hk (w0 ▸ hw)),
          (fun hc_f => ?_), (fun hc_t => ?_), h10, ?_⟩
        · rcases hf hc_f with ⟨hd_p, ha, hb, hc_eq, hbp⟩
          refine ⟨hd_p, (fun p hp => by rw [hf0.1]; exact ha p hp),
            (fun q => by rw [hf0.1]; exact hb q), (fun q => by rw [hfl_ext, hf0.1]; exact hc_eq q),
            fun b hb_m => ?_⟩
          rcases br0 b hb_m with ⟨hfz, hoz⟩ | hb0
          · exact Or.inl (BypassSig.doneAt_of_empty hfz hoz)
          · exact (hbp b hb0).imp id fun hk' k hkb => hk' k hkb
        · rcases ht hc_t with ⟨heq, ha, hb, hown⟩
          have hbeq : (n_ext == n_t) = true := beq_iff_eq.mpr heq.symm
          refine ⟨by simp only [hbeq, ↓reduceIte], ha, hb, fun b hb_m => ?_⟩
          simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb_m
          rcases hb_m with ⟨hob, hall⟩ | ⟨hrb, hall⟩
          · exact hown b (List.mem_append_left _ (List.mem_filter.mpr ⟨ob0 b hob, hall⟩))
          · exact hown b (List.mem_append_right _ (List.mem_filter.mpr ⟨rb0 b hrb, hall⟩))
        · intro m₀ F hdm hdmF hF hhas
          obtain ⟨m', h1', h2', h3', h4', h5', h6'⟩ := h11 m₀ F hdm hdmF hF hhas
          exact ⟨m', h1', h2', h3', h4', (fun k hk => h5' k (gk0 k hk)), h6'⟩
      iframe Hc Ht''
    | _ => simp [BackDoneMask.Matches] at hm
  | .postWrap t₀ post pOld pNew pOver pInt, m, dm, need, unemOut, false, hc, hm => by
    cases dm with
    | postWrap b di =>
      cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false =>
      obtain ⟨f0, i0, w0, ao0, _, _, _, _, gk0, gi0, _, _, _, _, br0⟩ := t₀.pruneDoneZeroLeaves_keys di hc.2.2.2.2
      unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
      iintro ⟨%conv, %n_t, %o_ext, %o_t,
        %⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hf, ht, h14, h15, h16⟩, Hc, Ht⟩
      icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
        ⟨%hc0, Ht⟩
      have hf0 := BackKeyTree.pruneZero_flatten hm.2 hc0
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc.2.2.2.2 hm.2) $$ Ht with Ht'
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (di.pruneZero_isDone t₀).symm) $$ Ht' with Ht''
      simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      iexists conv, n_t.pruneZero di t₀, (if o_ext == o_t then o_t.pruneZero di t₀ else o_ext), o_t.pruneZero di t₀
      isplitr
      · ipureintro
        have hfl_ext : (if (o_ext == o_t) = true then o_t.pruneZero di t₀ else o_ext).flatten = o_ext.flatten := by
          by_cases heq : o_ext = o_t
          · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.2]
          · have hbf : (o_ext == o_t) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, h1, h2, h3, h4,
          (fun p hp hmem => h5 p hp (by
            simp only [List.mem_append] at hmem ⊢
            exact hmem.imp (fun hi => i0 ▸ hi) (fun hg => gi0 p.1 hg))),
          (fun p hp hmem => h6 p hp (by rw [← hf0.1]; exact hmem)),
          (fun p hp => ⟨i0 ▸ (h7 p hp).1, fun hf_m => ao0 ▸ (h7 p hp).2.1 (f0 ▸ hf_m),
            fun he => w0 ▸ (h7 p hp).2.2 he⟩),
          (fun p hp hmem => h8 p hp (by rw [← hf0.1]; exact hmem)),
          (fun p hp q hq => h9 p hp q (ao0 ▸ hq)),
          (fun k hk p hp heq => by rw [ao0]; exact h10 k hk p hp heq),
          (fun q => by rw [ao0]; exact h11 q),
          (fun q hq => by rw [ao0]; exact h12 q hq),
          (fun p hp => h13 p (by rw [← (t₀.pruneDoneZeroLeaves_keys di hc.2.2.2.2).2.2.2.2.2.2.1]; exact hp)),
          (fun hc_f => ?_), (fun hc_t => ?_), h14, h15, ?_⟩
        · rcases hf hc_f with ⟨hd1, hd2, ha, hb, hc_eq, hbp⟩
          refine ⟨hd1, hd2, (fun q => by rw [hf0.2]; exact ha q),
            (fun q => by rw [hf0.2, ao0]; exact hb q),
            (fun q => by rw [hfl_ext, hf0.2]; exact hc_eq q),
            fun b hb_m => ?_⟩
          rcases br0 b hb_m with ⟨hfz, hoz⟩ | hb0
          · exact Or.inl (BypassSig.doneAt_of_empty hfz hoz)
          · exact hbp b hb0
        · rcases ht hc_t with ⟨heq, ha, hb⟩
          have hbeq : (o_ext == o_t) = true := beq_iff_eq.mpr heq
          exact ⟨by simp only [hbeq, ↓reduceIte], fun q => by rw [hf0.2, ao0]; exact ha q, hb⟩
        · intro m₁ F hdm hdmF hF hhas
          obtain ⟨m₂, h1', h2', h3', h4', h5', h6'⟩ := h16 m₁ F hdm hdmF hF hhas
          exact ⟨m₂, h1', h2', h3', (fun k hk => h4' k (gk0 k hk)), h5', h6'⟩
      iframe Hc Ht''
    | _ => simp [BackDoneMask.Matches] at hm
  | .scopedPreWrap wrapFn cs t₀, m, dm, need, unemOut, false, hc, hm => by
    cases dm with
    | scopedPreWrap b di =>
      cases b with | true => exact False.elim (Bool.noConfusion hm.1) | false =>
      have hc0 : t₀.CleanWF := hc
      obtain ⟨_, i0, w0, ao0, _, _, _, _, gk0, _, _, _, _, _, br0⟩ := t₀.pruneDoneZeroLeaves_keys di hc0
      unfold BackTreeMaskRun BackTree.pruneDoneZeroLeaves BackDoneMask.pruneZero BackKeyTree.pruneZero
      iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf,
        %⟨rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, #Hf, #Hb, Ht⟩
      icases (BackTreeMaskRun.consistentWith env ctx bridge L γt slotRes MSpecs t₀ m di n_t o_t di.isDone) $$ Ht with
        ⟨%hc0_t, Ht⟩
      have hf0 := BackKeyTree.pruneZero_flatten hm.2 hc0_t
      icases (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc0 hm.2) $$ Ht with Ht'
      icases (BackTreeMaskRun.congr_done env ctx bridge L γt slotRes MSpecs (di.pruneZero_isDone t₀).symm) $$ Ht' with Ht''
      simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      iexists (if n_ext == n_t then n_t.pruneZero di t₀ else n_ext), n_t.pruneZero di t₀, o_t.pruneZero di t₀,
        cs_rem, preOf, restoreOf
      isplitr
      · ipureintro
        have hfl_ext : (if (n_ext == n_t) = true then n_t.pruneZero di t₀ else n_ext).flatten = n_ext.flatten := by
          by_cases heq : n_ext = n_t
          · rw [heq]; simp only [beq_self_eq_true, ↓reduceIte, hf0.1]
          · have hbf : (n_ext == n_t) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, rfl, h1, h2,
          (fun c hc_m hmem => h3 c hc_m (by
            simp only [List.mem_append] at hmem ⊢
            rcases hmem with (hi | hw) | hg
            · exact Or.inl (Or.inl (i0 ▸ hi))
            · exact Or.inl (Or.inr (w0 ▸ hw))
            · exact Or.inr (gk0 c.1 hg))),
          (fun c hc_m q hq => h4 c hc_m q (ao0 ▸ hq)),
          (fun b hb k hkb => ?_),
          (fun c hc_r => ⟨(h6 c hc_r).1, by rw [hf0.1]; exact (h6 c hc_r).2⟩),
          (fun c hc_m hmem => h7 c hc_m (by rw [← hf0.1]; exact hmem)),
          h8, (fun c hc_m p hp => h9 c hc_m p (by rw [← hf0.1]; exact hp)),
          (fun q => by rw [hf0.1]; exact h10 q),
          (fun q => by rw [hfl_ext, hf0.1]; exact h11 q),
          (fun m₀ => by rw [t₀.pruneDoneZeroLeaves_fn di]; exact h12 m₀),
          h13, h14, h15⟩
        · rcases br0 b hb with ⟨hfz, hoz⟩ | hb0
          · simp only [BypassSig.doneKeys, List.mem_append, List.mem_map] at hkb
            rcases hkb with hfz' | ⟨p, hp', _⟩
            · rw [hfz] at hfz'; cases hfz'
            · rw [hoz] at hp'; cases hp'
          · exact h5 b hb0 k hkb
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iexact Ht''
    | _ => simp [BackDoneMask.Matches] at hm

theorem BackTreeMaskRun_to_pruned_run
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (MSpecs : LLBCThreadId → MagicSpecs GF Eff)
    {t : BackTree ctx GF} {m : SlotValMap ctx} {dm : BackDoneMask}
    {need unemOut : BackKeyTree} {done : Bool}
    (hc : t.CleanWF) (hm : dm.Matches t done) :
    BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m
        (t.pruneDoneZeroLeaves dm) (need.pruneZero dm t) (unemOut.pruneZero dm t) done :=
  (BackTreeMaskRun.pruneDoneZeroLeaves env ctx bridge L γt slotRes MSpecs hc hm).trans
    ((BackTreeMaskRun.to_run env ctx bridge L γt slotRes MSpecs
      (t.pruneDoneZeroLeaves dm) m (dm.pruneZero t) (need.pruneZero dm t) (unemOut.pruneZero dm t) done).trans
      (by iintro ⟨_, H⟩; iexact H))

end PruneSection

end Aeneas.IrisWP
