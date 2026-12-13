/-
  Multi-Child `BackTree` Partition (`MultiPartitionSafe`, `BackTree_partition_multiChild`)
  (`Aeneas.IrisWP.OwnStateAbsPartition`, Milestone `M47b`, Stage 3A).
 -/
import Proofs.Aeneas.IrisWP.OwnStateAbsStrip

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section PartialPartitionSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section StripAndPartition

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

section MultiChildPartition

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_keys_sub {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (∀ k ∈ (t.partitionForChild ownsLeaf dm).firedSet, k ∈ t.firedSet) ∧
      (∀ k ∈ (t.partitionForChild ownsLeaf dm).internalKeys, k ∈ t.internalKeys) ∧
      (∀ k ∈ (t.partitionForChild ownsLeaf dm).writtenKeys, k ∈ t.writtenKeys) := by
  intro t dm
  unfold BackTree.partitionForChild
  by_cases hd : dm.isDone = true
  · simp only [hd, ↓reduceIte]; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    cases dm with
    | leaf d =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | leaf u =>
        dsimp only
        by_cases ho : ownsLeaf u = true
        · simp only [ho, ↓reduceIte]; exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
        · simp only [ho, Bool.false_eq_true, ↓reduceIte, BackTree.firedSet, BackTree.internalKeys,
            BackTree.writtenKeys]
          exact ⟨fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h),
            fun _ h => False.elim (List.not_mem_nil h)⟩
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | compose d dl dr =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose t₁ t₂ =>
        have ih1 := t₁.partitionForChild_keys_sub ownsLeaf dl
        have ih2 := t₂.partitionForChild_keys_sub ownsLeaf dr
        refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
          simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys, List.mem_append] at hk ⊢ <;>
          first | exact hk.imp (ih1.1 k) (ih2.1 k) | exact hk.imp (ih1.2.1 k) (ih2.2.1 k) | exact hk.imp (ih1.2.2 k) (ih2.2.2 k)
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | seq d dl dr =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq t₁ t₂ =>
        have ih1 := t₁.partitionForChild_keys_sub ownsLeaf dl
        have ih2 := t₂.partitionForChild_keys_sub ownsLeaf dr
        refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
          simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys, List.mem_append] at hk ⊢ <;>
          first | exact hk.imp (ih1.1 k) (ih2.1 k) | exact hk.imp (ih1.2.1 k) (ih2.2.1 k) | exact hk.imp (ih1.2.2 k) (ih2.2.2 k)
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | preWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ t₀ =>
        have ih := t₀.partitionForChild_keys_sub ownsLeaf di
        by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true
        · simp only [hown, ↓reduceIte]
          refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
            simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys, List.mem_append] at hk ⊢ <;>
            first | exact hk.imp id (ih.1 k) | exact hk.imp id (ih.2.1 k) | exact hk.imp id (ih.2.2 k)
        · simp only [hown, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
            simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys, List.mem_append, List.nil_append] at hk ⊢ <;>
            first | exact Or.inr (ih.1 k hk) | exact Or.inr (ih.2.1 k hk) | exact Or.inr (ih.2.2 k hk)
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | postWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap t₀ _ _ _ _ _ =>
        have ih := t₀.partitionForChild_keys_sub ownsLeaf di
        by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true
        · simp only [hown, ↓reduceIte]
          refine ⟨ih.1, fun k hk => ?_, fun k hk => ?_⟩
          · simp only [BackTree.internalKeys, List.mem_append] at hk ⊢
            rcases hk with (h1 | h2) | h3 <;>
              first | exact Or.inl (Or.inl (ih.2.1 k h1)) | exact Or.inl (Or.inr h2) | exact Or.inr h3
          · simp only [BackTree.writtenKeys, List.mem_append] at hk ⊢
            rcases hk with (((h1 | h2) | h3) | h4) | h5 <;>
              first | exact Or.inl (Or.inl (Or.inl (Or.inl (ih.2.2 k h1)))) |
                exact Or.inl (Or.inl (Or.inl (Or.inr h2))) | exact Or.inl (Or.inl (Or.inr h3)) |
                exact Or.inl (Or.inr h4) | exact Or.inr h5
        · simp only [hown, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
            simp only [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys, List.mem_append, List.append_nil] at hk ⊢ <;>
            first | exact ih.1 k hk | exact Or.inl (Or.inl (ih.2.1 k hk)) |
              exact Or.inl (Or.inl (Or.inl (Or.inl (ih.2.2 k hk))))
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | scopedPreWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_keys_sub ownsLeaf di
      | _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
    | bypass _ => exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_postOldOutPairs_sub {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask) {p : BackSlotKey × SymTy},
      p ∈ (t.partitionForChild ownsLeaf dm).postOldOutPairs → p ∈ t.postOldOutPairs := by
  intro t dm p hp
  unfold BackTree.partitionForChild at hp
  by_cases hd : dm.isDone = true
  · simp only [hd, ↓reduceIte] at hp; exact hp
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hp
    cases dm with
    | leaf d =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | leaf u => by_cases ho : ownsLeaf u = true <;> simp [ho, BackTree.postOldOutPairs] at hp
      | _ => exact hp
    | compose d dl dr =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | compose t₁ t₂ =>
        simp only [BackTree.postOldOutPairs, List.mem_append] at hp ⊢
        exact hp.imp (t₁.partitionForChild_postOldOutPairs_sub ownsLeaf dl)
          (t₂.partitionForChild_postOldOutPairs_sub ownsLeaf dr)
      | _ => exact hp
    | seq d dl dr =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | seq t₁ t₂ =>
        simp only [BackTree.postOldOutPairs, List.mem_append] at hp ⊢
        exact hp.imp (t₁.partitionForChild_postOldOutPairs_sub ownsLeaf dl)
          (t₂.partitionForChild_postOldOutPairs_sub ownsLeaf dr)
      | _ => exact hp
    | preWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | preWrap _ _ _ _ _ t₀ =>
        by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
          simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.postOldOutPairs, List.nil_append] at hp
        · exact t₀.partitionForChild_postOldOutPairs_sub ownsLeaf di hp
        · exact t₀.partitionForChild_postOldOutPairs_sub ownsLeaf di hp
      | _ => exact hp
    | postWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | postWrap t₀ _ _ _ _ _ =>
        by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
          simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.postOldOutPairs, List.mem_append, List.append_nil] at hp ⊢
        · exact hp.imp (t₀.partitionForChild_postOldOutPairs_sub ownsLeaf di) id
        · exact Or.inl (t₀.partitionForChild_postOldOutPairs_sub ownsLeaf di hp)
      | _ => exact hp
    | scopedPreWrap d di =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
      cases t with
      | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_postOldOutPairs_sub ownsLeaf di hp
      | _ => exact hp
    | bypass _ => exact hp

/-- Pure condition stating that `t` already has `post := emp` (`stripAllPosts`) on every `done = true`
    leaf/subtree identified by `dm`. -/
def BackDoneMask.HasStrippedDonePosts {ctx : PolyTyCtx Eff krate fd} :
    BackDoneMask → BackTree ctx GF → Prop
  | dm, t =>
    if dm.isDone then t.stripAllPosts = t
    else
      match dm, t with
      | .compose false dl dr, .compose t₁ t₂ => dl.HasStrippedDonePosts t₁ ∧ dr.HasStrippedDonePosts t₂
      | .seq false dl dr, .seq t₁ t₂ => dl.HasStrippedDonePosts t₁ ∧ dr.HasStrippedDonePosts t₂
      | .preWrap false di, .preWrap _ _ _ _ _ t₀ => di.HasStrippedDonePosts t₀
      | .postWrap false di, .postWrap t₀ _ _ _ _ _ => di.HasStrippedDonePosts t₀
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ => di.HasStrippedDonePosts t₀
      | _, _ => True

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_idemp {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.stripAllPosts = t.stripAllPosts
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by simp [BackTree.stripAllPosts, t₁.stripAllPosts_idemp, t₂.stripAllPosts_idemp]
  | .seq t₁ t₂ => by simp [BackTree.stripAllPosts, t₁.stripAllPosts_idemp, t₂.stripAllPosts_idemp]
  | .preWrap _ _ _ _ _ t₀ => by simp [BackTree.stripAllPosts, t₀.stripAllPosts_idemp]
  | .postWrap t₀ _ _ _ _ _ => by simp [BackTree.stripAllPosts, t₀.stripAllPosts_idemp]
  | .scopedPreWrap _ _ t₀ => by simp [BackTree.stripAllPosts, t₀.stripAllPosts_idemp]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_hasStrippedDonePosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      BackDoneMask.HasStrippedDonePosts dm (t.stripFiredPosts dm)
  | t, dm => by
    unfold BackTree.stripFiredPosts BackDoneMask.HasStrippedDonePosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_idemp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ => exact ⟨t₁.stripFiredPosts_hasStrippedDonePosts dl, t₂.stripFiredPosts_hasStrippedDonePosts dr⟩
        | _ => trivial
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ => exact ⟨t₁.stripFiredPosts_hasStrippedDonePosts dl, t₂.stripFiredPosts_hasStrippedDonePosts dr⟩
        | _ => trivial
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | preWrap _ _ _ _ _ t₀ => exact t₀.stripFiredPosts_hasStrippedDonePosts di | _ => trivial
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | postWrap t₀ _ _ _ _ _ => exact t₀.stripFiredPosts_hasStrippedDonePosts di | _ => trivial
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | scopedPreWrap _ _ t₀ => exact t₀.stripFiredPosts_hasStrippedDonePosts di | _ => trivial
      | leaf _ | bypass _ => trivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every unfired leaf / unconverted `.preWrap` under `dm` either has `firedSet = []` / `pF = []`
    or has some idle input key with `m p.1 = none`. -/
def BackDoneMask.UnfiredIdleAt {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need : BackKeyTree) : Prop :=
  if dm.isDone then True
  else
    match dm, t, need with
    | .leaf false, .leaf u, _ => u.firedSet = [] ∨ ∃ q ∈ u.inKeys, m q.1 = none
    | .bypass false, .bypass _ _ _, _ => True
    | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂ =>
      dl.UnfiredIdleAt m t₁ n₁ ∧ dr.UnfiredIdleAt m t₂ n₂
    | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂ =>
      dl.UnfiredIdleAt m t₁ n₁ ∧ dr.UnfiredIdleAt m t₂ n₂
    | .preWrap false di, .preWrap _ pNew _ pF _ t₀, .preWrap preConv _ n_t =>
      (preConv = false → pF = [] ∨ ∃ p ∈ pNew, m p.1 = none) ∧ di.UnfiredIdleAt m t₀ n_t
    | .postWrap false di, .postWrap t₀ _ _ _ _ _, .postWrap _ _ n_t =>
      di.UnfiredIdleAt m t₀ n_t
    | .scopedPreWrap false di, .scopedPreWrap _ _ t₀, .scopedPreWrap _ n_t =>
      di.UnfiredIdleAt m t₀ n_t
    | _, _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.UnfiredIdleAt.stripFiredPosts {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need : BackKeyTree) :
    dm.UnfiredIdleAt m (t.stripFiredPosts dm) need ↔ dm.UnfiredIdleAt m t need := by
  induction dm generalizing t need with
  | leaf d => cases d <;> cases t <;> simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone,
      BackTree.stripFiredPosts]
  | bypass d => cases d <;> cases t <;> simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone,
      BackTree.stripFiredPosts]
  | compose d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> first | rfl | exact and_congr (ihl _ _) (ihr _ _)
    · simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone]
  | seq d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> first | rfl | exact and_congr (ihl _ _) (ihr _ _)
    · simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone]
  | preWrap d di ih =>
    cases d
    · cases t <;> cases need <;> first | rfl | exact and_congr Iff.rfl (ih _ _)
    · simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone]
  | postWrap d di ih =>
    cases d
    · cases t <;> cases need <;> first | rfl | exact ih _ _
    · simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone]
  | scopedPreWrap d di ih =>
    cases d
    · cases t <;> cases need <;> first | rfl | exact ih _ _
    · simp [BackDoneMask.UnfiredIdleAt, BackDoneMask.isDone]

/-- Multi-child partition safety predicate for `(m, owners, dm, t, need, unemOut)`. -/
def MultiPartitionSafe {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (owners : List (BackLeaf ctx GF → Bool)) :
    BackDoneMask → BackTree ctx GF → BackKeyTree → BackKeyTree → Prop
  | dm, t, need, unemOut =>
    if dm.isDone then True
    else
      match dm, t, need, unemOut with
      | .leaf false, .leaf u, _, _ => (owners.filter fun p => p u).length = 1
      | .bypass false, .bypass _ _ _, _, _ => True
      | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂, .compose o₁ o₂ =>
        MultiPartitionSafe m owners dl t₁ n₁ o₁ ∧ MultiPartitionSafe m owners dr t₂ n₂ o₂ ∧
        (∀ owns ∈ owners, ∀ b ∈ (t₂.partitionForChild owns dr).bypassReqs,
          b.DoneAt m ∨
          b ∈ (t₁.partitionForChild owns dl).ownedBypasses ∨
          b ∈ (t₁.partitionForChild owns dl).rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ (t₁.partitionForChild owns dl).writtenKeys) ∧
        (∀ owns ∈ owners, ∀ b ∈ (t₁.partitionForChild owns dl).bypassReqs,
          b.DoneAt m ∨
          b ∈ (t₂.partitionForChild owns dr).ownedBypasses ∨
          b ∈ (t₂.partitionForChild owns dr).rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ (t₂.partitionForChild owns dr).writtenKeys)
      | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂, .seq o₁ o₂ =>
        MultiPartitionSafe m owners dl t₁ n₁ o₁ ∧ MultiPartitionSafe m owners dr t₂ n₂ o₂ ∧
        (∀ owns ∈ owners, ∀ b ∈ (t₂.partitionForChild owns dr).bypassReqs,
          b.DoneAt m ∨
          b ∈ (t₁.partitionForChild owns dl).ownedBypasses ∨
          b ∈ (t₁.partitionForChild owns dl).rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ (t₁.partitionForChild owns dl).writtenKeys) ∧
        (∀ owns ∈ owners, ∀ b ∈ (t₁.partitionForChild owns dl).bypassReqs,
          b.DoneAt m ∨
          b ∈ (t₂.partitionForChild owns dr).ownedBypasses ∨
          b ∈ (t₂.partitionForChild owns dr).rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ (t₂.partitionForChild owns dr).writtenKeys) ∧
        (∀ owns ∈ owners,
          (∀ p ∈ (n₁.partitionNeedForChild owns dl t₁).flatten,
            ∀ q ∈ (t₂.partitionForChild owns dr).allOutKeys, p.1 ≠ q.1) ∧
          (∀ k ∈ (t₁.partitionForChild owns dl).internalKeys,
            k ∉ (t₂.partitionForChild owns dr).allOutKeys.map Prod.fst))
      | .preWrap false di, .preWrap _ pNew _pOld pF _pInt t₀, .preWrap preConv _ n_t, .preWrap _ _ o_t =>
        MultiPartitionSafe m owners di t₀ n_t o_t ∧
        (preConv = false →
          (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length ≤ 1 ∧
          (pF ≠ [] → pNew ≠ [] ∧ (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1))
      | .postWrap false di, .postWrap t₀ _ postOldOut postNewOut postOverwrite _postInternal,
          .postWrap _ _ n_t, .postWrap postConv _ o_t =>
        MultiPartitionSafe m owners di t₀ n_t o_t ∧
        (postConv = false →
          (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length ≤ 1 ∧
          (postOldOut ≠ [] → (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1) ∧
          (postOldOut = [] → postOverwrite = []) ∧
          (∀ owns ∈ owners, (t₀.unfiredLeaves di).all owns = false →
            (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m ∨
            ∀ k ∈ (postWrapBypassSig postOldOut postNewOut postOverwrite).guardKeys,
              m k = none → k ∉ (t₀.partitionForChild owns di).writtenKeys)) ∧
        (∀ q, postOldOut.count q ≤ t₀.allOutKeys.count q)
      | .scopedPreWrap false di, .scopedPreWrap _ coercions t₀, .scopedPreWrap _ n_t, .scopedPreWrap _ o_t =>
        MultiPartitionSafe m owners di t₀ n_t o_t ∧
        ((∃ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten) →
          (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1) ∧
        (∀ c ∈ coercions, (c.1, c.2.2) ∉ o_t.flatten) ∧
        (∀ owns ∈ owners, ∀ b ∈ (t₀.partitionForChild owns di).bypassReqs,
          ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst)
      | _, _, _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.partitionForChild_guardKeys_sub {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done → ∀ k ∈ (t.partitionForChild owns dm).guardKeys, k ∈ t.guardKeys
  | dm, t, _, hmatch, k, hk => by
    unfold BackTree.partitionForChild at hk
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hk; exact hk
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => by_cases ho : owns u = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true] at hk; exact hk; cases hk
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => exact hk | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.guardKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.partitionForChild_guardKeys_sub owns hmatch.2.1 k)
            (t₂.partitionForChild_guardKeys_sub owns hmatch.2.2 k)
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.guardKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.partitionForChild_guardKeys_sub owns hmatch.2.1 k)
            (t₂.partitionForChild_guardKeys_sub owns hmatch.2.2 k)
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
          · have hpart := BackTree.partitionForChild_of_all_owned owns hmatch.2 hkeep
            simp only [hkeep, ↓reduceIte, hpart] at hk; exact hk
          · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, List.nil_append] at hk
            exact List.mem_append_left _ (List.mem_append_right _ (t₀.partitionForChild_guardKeys_sub owns hmatch.2 k hk))
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          by_cases ho : (t₀.unfiredLeaves di).all owns = true
          · simp only [ho, ↓reduceIte, BackTree.guardKeys, List.mem_append] at hk ⊢
            rcases hk with (h1 | h2) | h3
            · exact Or.inl (Or.inl (t₀.partitionForChild_guardKeys_sub owns hmatch.2 k h1))
            · exact Or.inl (Or.inr h2)
            · exact Or.inr h3
          · simp only [ho, Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, List.append_nil] at hk
            exact List.mem_append_left _ (List.mem_append_left _ (t₀.partitionForChild_guardKeys_sub owns hmatch.2 k hk))
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_guardKeys_sub owns hmatch.2 k hk
        | _ => exact absurd hmatch.2 (by cases hmatch.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem MultiPartitionSafe.guardKeys_sub {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree}
    (hmatch : dm.Matches t done) (_ : MultiPartitionSafe m owners dm t need unemOut) :
    ∀ owns ∈ owners, ∀ k ∈ (t.partitionForChild owns dm).guardKeys, k ∈ t.guardKeys :=
  fun owns _ k hk => t.partitionForChild_guardKeys_sub owns hmatch k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackTree.partitionForChild_guardInKeys_sub {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done → ∀ k ∈ (t.partitionForChild owns dm).guardInKeys, k ∈ t.guardInKeys
  | dm, t, _, hmatch, k, hk => by
    unfold BackTree.partitionForChild at hk
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hk; exact hk
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | leaf u => by_cases ho : owns u = true <;> simp [ho, BackTree.guardInKeys] at hk
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | bypass _ _ _ => cases hk | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | compose d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.guardInKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.partitionForChild_guardInKeys_sub owns hmatch.2.1 k)
            (t₂.partitionForChild_guardInKeys_sub owns hmatch.2.2 k)
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | seq d dl dr => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.guardInKeys, List.mem_append] at hk ⊢
          exact hk.imp (t₁.partitionForChild_guardInKeys_sub owns hmatch.2.1 k)
            (t₂.partitionForChild_guardInKeys_sub owns hmatch.2.2 k)
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | preWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
          · have hpart := BackTree.partitionForChild_of_all_owned owns hmatch.2 hkeep
            simp only [hkeep, ↓reduceIte, hpart] at hk; exact hk
          · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, BackTree.guardInKeys, List.nil_append] at hk
            exact List.mem_append_left _ (t₀.partitionForChild_guardInKeys_sub owns hmatch.2 k hk)
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | postWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          by_cases ho : (t₀.unfiredLeaves di).all owns = true <;>
            simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.guardInKeys, List.append_nil] at hk ⊢ <;>
            exact t₀.partitionForChild_guardInKeys_sub owns hmatch.2 k hk
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | scopedPreWrap d di => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_guardInKeys_sub owns hmatch.2 k hk
        | _ => exact absurd hmatch.2 (by cases hmatch.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem MultiPartitionSafe.guardInKeys_sub {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree}
    (hmatch : dm.Matches t done) (_ : MultiPartitionSafe m owners dm t need unemOut) :
    ∀ owns ∈ owners, ∀ k ∈ (t.partitionForChild owns dm).guardInKeys, k ∈ t.guardInKeys :=
  fun owns _ k hk => t.partitionForChild_guardInKeys_sub owns hmatch k hk

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_allOutKeys_sub_or_written {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask) {q : BackSlotKey × SymTy},
      q ∈ (t.partitionForChild ownsLeaf dm).allOutKeys →
      q ∈ t.allOutKeys ∨ q.1 ∈ t.writtenKeys := by
  intro t dm q hq
  unfold BackTree.partitionForChild at hq
  by_cases hd : dm.isDone = true
  · simp only [hd, ↓reduceIte] at hq; exact Or.inl hq
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hq
    cases dm with
    | leaf d =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | leaf u =>
          by_cases ho : ownsLeaf u = true <;>
            simp [ho, BackTree.allOutKeys] at hq
          exact Or.inl hq
        | _ => exact Or.inl hq
    | bypass d =>
      cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> exact Or.inl hq
    | compose d dl dr =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | compose t₁ t₂ =>
          simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
          rcases hq with h1 | h2
          · exact (t₁.partitionForChild_allOutKeys_sub_or_written ownsLeaf dl h1).imp Or.inl Or.inl
          · exact (t₂.partitionForChild_allOutKeys_sub_or_written ownsLeaf dr h2).imp Or.inr Or.inr
        | _ => exact Or.inl hq
    | seq d dl dr =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | seq t₁ t₂ =>
          simp only [BackTree.allOutKeys, BackTree.writtenKeys, List.mem_append] at hq ⊢
          rcases hq with h1 | h2
          · exact (t₁.partitionForChild_allOutKeys_sub_or_written ownsLeaf dl h1).imp Or.inl Or.inl
          · exact (t₂.partitionForChild_allOutKeys_sub_or_written ownsLeaf dr h2).imp Or.inr Or.inr
        | _ => exact Or.inl hq
    | preWrap d di =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          by_cases ho : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
            simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.allOutKeys, List.nil_append] at hq
          · exact (t₀.partitionForChild_allOutKeys_sub_or_written ownsLeaf di hq).imp
              id (fun hw => List.mem_append_right _ hw)
          · exact (t₀.partitionForChild_allOutKeys_sub_or_written ownsLeaf di hq).imp
              id (fun hw => List.mem_append_right _ hw)
        | _ => exact Or.inl hq
    | postWrap d di =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | postWrap t₀ post postOldOut postNewOut postOverwrite postInternal =>
          have lift0 : ∀ {r : BackSlotKey × SymTy}, r ∈ (t₀.partitionForChild ownsLeaf di).allOutKeys →
              r ∈ (BackTree.postWrap t₀ post postOldOut postNewOut postOverwrite postInternal).allOutKeys ∨
              r.1 ∈ (BackTree.postWrap t₀ post postOldOut postNewOut postOverwrite postInternal).writtenKeys := by
            intro r hr
            rcases t₀.partitionForChild_allOutKeys_sub_or_written ownsLeaf di hr with h0 | hw0
            · cases hrm : removeSlotKeys? postOldOut t₀.allOutKeys with
              | none =>
                exact Or.inl (List.mem_append_left _ (by simp [hrm, h0]))
              | some rem =>
                by_cases hr_old : r ∈ postOldOut
                · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr_old, rfl⟩)))
                · have hcnt := removeSlotKeys?_count hrm r
                  have h0c := List.count_pos_iff.mpr h0
                  have hrc : postOldOut.count r = 0 := List.count_eq_zero.mpr hr_old
                  exact Or.inl (List.mem_append_left _ (by
                    simp [hrm, List.count_pos_iff.mp (by omega : 0 < rem.count r)]))
            · exact Or.inr (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_append_left _ hw0))))
          by_cases ho : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
            simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.allOutKeys, List.append_nil] at hq
          · rcases List.mem_append.mp hq with h_rem | h_new
            · cases hrm' : removeSlotKeys? postOldOut (t₀.partitionForChild ownsLeaf di).allOutKeys with
              | none => rw [hrm'] at h_rem; exact lift0 h_rem
              | some rem' =>
                rw [hrm'] at h_rem
                simp only [Option.getD_some] at h_rem
                exact lift0 (List.count_pos_iff.mp (by
                  have := removeSlotKeys?_count hrm' q
                  have := List.count_pos_iff.mpr h_rem; omega))
            · exact Or.inl (List.mem_append_right _ h_new)
          · exact lift0 hq
        | _ => exact Or.inl hq
    | scopedPreWrap d di =>
      cases d with
      | true => simp [BackDoneMask.isDone] at hd
      | false =>
        cases t with
        | scopedPreWrap _ _ t₀ => exact t₀.partitionForChild_allOutKeys_sub_or_written ownsLeaf di hq
        | _ => exact Or.inl hq

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe.leaf_owned {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      MultiPartitionSafe m owners dm t need unemOut →
      ∀ u ∈ t.unfiredLeaves dm, (owners.filter fun p => p u).length = 1
  | dm, t, done, need, unemOut, hm, hs, u, hu => by
    unfold BackTree.unfiredLeaves at hu
    by_cases hd : dm.isDone = true
    · simp [hd] at hu
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hu
      unfold MultiPartitionSafe at hs
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with | leaf v => simp at hu; subst hu; exact hs | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> simp at hu
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact MultiPartitionSafe.leaf_owned hm.2.1 hs.1 u h1
              · exact MultiPartitionSafe.leaf_owned hm.2.2 hs.2.1 u h2
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | seq t₁ t₂ =>
          cases need with
          | seq n₁ n₂ =>
            cases unemOut with
            | seq o₁ o₂ =>
              rcases List.mem_append.mp hu with h1 | h2
              · exact MultiPartitionSafe.leaf_owned hm.2.1 hs.1 u h1
              · exact MultiPartitionSafe.leaf_owned hm.2.2 hs.2.1 u h2
            | _ => exact False.elim hs
          | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | preWrap _ _ _ _ _ t₀ =>
          cases need with | preWrap _ _ n_t => (cases unemOut with | preWrap _ _ o_t => exact MultiPartitionSafe.leaf_owned hm.2 hs.1 u hu | _ => exact False.elim hs) | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | postWrap t₀ _ _ _ _ _ =>
          cases need with | postWrap _ _ n_t => (cases unemOut with | postWrap _ _ o_t => exact MultiPartitionSafe.leaf_owned hm.2 hs.1 u hu | _ => exact False.elim hs) | _ => exact False.elim hs
        | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | scopedPreWrap _ _ t₀ =>
          cases need with | scopedPreWrap _ n_t => (cases unemOut with | scopedPreWrap _ o_t => exact MultiPartitionSafe.leaf_owned hm.2 hs.1 u hu | _ => exact False.elim hs) | _ => exact False.elim hs
        | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe.all_owned_of_filter_le_one {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree}
    (hm : dm.Matches t done) (hs : MultiPartitionSafe m owners dm t need unemOut)
    (hlen : (owners.filter fun o => t.hasOwnedUnfired o dm).length ≤ 1)
    {owns : BackLeaf ctx GF → Bool} (how : owns ∈ owners)
    (hown : t.hasOwnedUnfired owns dm = true) :
    ∀ u ∈ t.unfiredLeaves dm, owns u = true := by
  intro u hu
  by_cases hnu : owns u = true
  · exact hnu
  · have huf : owns u = false := Bool.eq_false_iff.mpr hnu
    have h1 := MultiPartitionSafe.leaf_owned hm hs u hu
    have hpos : 0 < (owners.filter fun p => p u).length := by omega
    obtain ⟨owns', hmem'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    obtain ⟨how', hou'⟩ := List.mem_filter.mp hmem'
    have hown' : t.hasOwnedUnfired owns' dm = true :=
      (BackTree.hasOwnedUnfired_eq_true_iff owns' t dm).mpr ⟨u, hu, hou'⟩
    have hm1 : owns ∈ owners.filter (fun o => t.hasOwnedUnfired o dm) := List.mem_filter.mpr ⟨how, hown⟩
    have hm2 : owns' ∈ owners.filter (fun o => t.hasOwnedUnfired o dm) := List.mem_filter.mpr ⟨how', hown'⟩
    cases hf_eq : owners.filter (fun o => t.hasOwnedUnfired o dm) with
    | nil => rw [hf_eq] at hm1; cases hm1
    | cons a tl =>
      cases tl with
      | nil =>
        rw [hf_eq, List.mem_singleton] at hm1 hm2
        subst hm1; subst hm2; simp [hou'] at huf
      | cons b tl' => rw [hf_eq] at hlen; simp at hlen

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem foldr_add_distrib {α : Type} (f g : α → Nat) :
    ∀ xs : List α,
      xs.foldr (fun x acc => (f x + g x) + acc) 0 =
        xs.foldr (fun x acc => f x + acc) 0 + xs.foldr (fun x acc => g x + acc) 0
  | [] => rfl
  | x :: xs => by simp only [List.foldr_cons, foldr_add_distrib f g xs]; omega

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
            have := List.ne_nil_of_mem hmem
            rw [List.length_eq_zero_iff.mp hl0] at hmem; cases hmem
        exact hf y (.tail _ hy) hpy
      rw [ht x (.head _) hpx, foldr_add_eq_zero f xs hxs, Nat.add_zero]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte] at hl
      rw [hf x (.head _) hpf, Nat.zero_add]
      exact foldr_add_eq_of_filter_one p f c xs hl
        (fun y hy => hf y (.tail _ hy)) (fun y hy => ht y (.tail _ hy))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_length_ge_two_of_ne {α : Type} (p : α → Bool) (a b : α) (xs : List α)
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ (xs.filter p).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ihx =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · simp only [hpa, ↓reduceIte, List.length_cons]
      have := List.length_pos_iff_exists_mem.mpr ⟨b, List.mem_filter.mpr ⟨hb', hpb⟩⟩
      omega
    · simp only [hpb, ↓reduceIte, List.length_cons]
      have := List.length_pos_iff_exists_mem.mpr ⟨a, List.mem_filter.mpr ⟨ha', hpa⟩⟩
      omega
    · by_cases hpx : p x = true <;> simp only [hpx, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
        have := ihx ha' hb' <;> omega

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem scopedPreWrap_foldr_eq {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {need₀ unem₀ k_ext k_t : BackKeyTree} {q : BackSlotKey × SymTy}
    {wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {cs : List (BackSlotKey × SymTy × SymTy)}
    (hm0 : di.Matches t₀ done0) (hs0 : MultiPartitionSafe m owners di t₀ need₀ unem₀)
    (hne : t₀.unfiredLeaves di ≠ [])
    (hcs_f : cs.any (fun c => k_t.flatten.contains (c.1, c.2.2)) = false)
    (hk_eq : k_ext.flatten.count q = k_t.flatten.count q)
    (hk_id : ∀ owns, (t₀.unfiredLeaves di).all owns = true →
      (k_t.partitionNeedForChild owns di t₀).flatten.count q = k_t.flatten.count q)
    (hk_z : ∀ owns, t₀.hasOwnedUnfired owns di = false →
      (k_t.partitionNeedForChild owns di t₀).flatten = []) :
    owners.foldr (fun owns acc =>
      ((BackKeyTree.scopedPreWrap k_ext k_t).partitionNeedForChild owns (.scopedPreWrap false di)
        (.scopedPreWrap wrapFn cs t₀)).flatten.count q + acc) 0 =
    owners.foldr (fun owns acc => (k_t.partitionNeedForChild owns di t₀).flatten.count q + acc) 0 := by
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hne
  by_cases hex_all : ∃ owns₀ ∈ owners, (t₀.unfiredLeaves di).all owns₀ = true
  · obtain ⟨owns₀, how₀, hall₀⟩ := hex_all
    have hall₀' := List.all_eq_true.mp hall₀
    have hlen1 := MultiPartitionSafe.leaf_owned hm0 hs0 u₀ hu₀
    have mk_ownf : ∀ owns ∈ owners, owns u₀ = false → t₀.hasOwnedUnfired owns di = false := by
      intro owns how hfu
      cases ho : t₀.hasOwnedUnfired owns di with
      | false => rfl
      | true =>
        obtain ⟨u, hu, hou⟩ := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mp ho
        have hne_o : owns ≠ owns₀ := fun heq => by rw [heq, hall₀' u₀ hu₀] at hfu; cases hfu
        have hge := filter_length_ge_two_of_ne (fun o => o u) owns owns₀ owners how how₀ hne_o hou (hall₀' u hu)
        have := MultiPartitionSafe.leaf_owned hm0 hs0 u hu; omega
    have mk_allt : ∀ owns ∈ owners, owns u₀ = true → (t₀.unfiredLeaves di).all owns = true := by
      intro owns how htu
      cases ha : (t₀.unfiredLeaves di).all owns with
      | true => rfl
      | false =>
        have ⟨u, hu, hfu⟩ : ∃ u ∈ t₀.unfiredLeaves di, owns u = false := by
          by_cases hu_all : ∀ v ∈ t₀.unfiredLeaves di, owns v = true
          · exact absurd (List.all_eq_true.mpr hu_all) (by simp [ha])
          · exact Classical.not_forall.mp hu_all |> fun ⟨u, h⟩ =>
              ⟨u, (Classical.not_imp.mp h).1, Bool.eq_false_iff.mpr (Classical.not_imp.mp h).2⟩
        have hne_o : owns ≠ owns₀ := fun heq => by rw [heq, hall₀' u hu] at hfu; cases hfu
        have hge := filter_length_ge_two_of_ne (fun o => o u₀) owns owns₀ owners how how₀ hne_o htu (hall₀' u₀ hu₀)
        omega
    have h_l := foldr_add_eq_of_filter_one (fun owns => owns u₀)
      (fun owns => ((BackKeyTree.scopedPreWrap k_ext k_t).partitionNeedForChild owns (.scopedPreWrap false di)
        (.scopedPreWrap wrapFn cs t₀)).flatten.count q) (k_t.flatten.count q) owners hlen1
      (fun owns how hfu => by
        have hownf := mk_ownf owns how hfu
        have hall_f : (t₀.unfiredLeaves di).all owns = false :=
          Bool.eq_false_iff.mpr fun h => by have := List.all_eq_true.mp h u₀ hu₀; simp [hfu] at this
        simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hall_f, hownf,
          BackKeyTree.flatten, hk_z owns hownf])
      (fun owns how htu => by
        simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, mk_allt owns how htu,
          BackKeyTree.flatten, hk_eq])
    have h_r := foldr_add_eq_of_filter_one (fun owns => owns u₀)
      (fun owns => (k_t.partitionNeedForChild owns di t₀).flatten.count q) (k_t.flatten.count q) owners hlen1
      (fun owns how hfu => by simp [hk_z owns (mk_ownf owns how hfu)])
      (fun owns how htu => hk_id owns (mk_allt owns how htu))
    rw [h_l, h_r]
  · have hall_f : ∀ owns ∈ owners, (t₀.unfiredLeaves di).all owns = false := fun owns how =>
      Bool.eq_false_iff.mpr fun h => hex_all ⟨owns, how, h⟩
    clear hs0 hex_all hk_eq hk_id hk_z
    induction owners with
    | nil => rfl
    | cons x xs ihxs =>
      simp only [List.foldr_cons]
      have hx_eq : ((BackKeyTree.scopedPreWrap k_ext k_t).partitionNeedForChild x (.scopedPreWrap false di)
          (.scopedPreWrap wrapFn cs t₀)).flatten.count q =
          (k_t.partitionNeedForChild x di t₀).flatten.count q := by
        rw [show (BackKeyTree.scopedPreWrap k_ext k_t).partitionNeedForChild x (.scopedPreWrap false di)
            (.scopedPreWrap wrapFn cs t₀) =
          BackKeyTree.scopedPreWrap
            (if (t₀.unfiredLeaves di).all x ||
                (cs.any (fun c => k_t.flatten.contains (c.1, c.2.2)) && t₀.hasOwnedUnfired x di)
             then k_ext else k_t.partitionNeedForChild x di t₀)
            (k_t.partitionNeedForChild x di t₀) from rfl]
        rw [BackKeyTree.flatten, hall_f x (.head _), hcs_f]
        rfl
      rw [hx_eq, ihxs (fun y hy => hall_f y (.tail _ hy))]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_count_le {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {owns : BackLeaf ctx GF → Bool} (how : owns ∈ owners) :
    ∀ {k need_t unem_t : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
      (q : BackSlotKey × SymTy),
      dm.Matches t done →
      dm.ConsistentWith m t need_t unem_t →
      MultiPartitionSafe m owners dm t need_t unem_t →
      (k = need_t ∨ k = unem_t) →
      (k.partitionNeedForChild owns dm t).flatten.count q ≤ k.flatten.count q
  | k, need_t, unem_t, dm, t, _, q, hm, hcons, hs, hk => by
    have hm0 : dm.Matches t _ := hm
    have hcons0 : dm.ConsistentWith m t need_t unem_t := hcons
    unfold BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold MultiPartitionSafe at hs; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u => by_cases ho : owns u = true <;> simp [ho, BackKeyTree.flatten]
          | _ => exact False.elim hm.2
      | bypass _ => exact Nat.le_refl _
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need_t with
            | compose n₁ n₂ =>
              cases unem_t with
              | compose o₁ o₂ =>
                rcases hk with rfl | rfl <;> simp only [BackKeyTree.flatten, List.count_append]
                · have h1 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.1 hcons.1 hs.1 (.inl rfl)
                  have h2 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.2 hcons.2 hs.2.1 (.inl rfl)
                  omega
                · have h1 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.1 hcons.1 hs.1 (.inr rfl)
                  have h2 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.2 hcons.2 hs.2.1 (.inr rfl)
                  omega
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need_t with
            | seq n₁ n₂ =>
              cases unem_t with
              | seq o₁ o₂ =>
                rcases hk with rfl | rfl <;> simp only [BackKeyTree.flatten, List.count_append]
                · have h1 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.1 hcons.1 hs.1 (.inl rfl)
                  have h2 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.2 hcons.2 hs.2.1 (.inl rfl)
                  omega
                · have h1 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.1 hcons.1 hs.1 (.inr rfl)
                  have h2 := BackKeyTree.partitionNeedForChild_count_le how q hm.2.2 hcons.2 hs.2.1 (.inr rfl)
                  omega
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap pre pNew pOld pF pInt t₀ =>
            cases need_t with
            | preWrap cn n_ext n_t =>
              cases unem_t with
              | preWrap co o_ext o_t =>
                by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
                · have hkeep_top : ((BackTree.preWrap pre pNew pOld pF pInt t₀).unfiredLeaves (.preWrap false di)).all owns = true :=
                    by simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using hkeep
                  have heq := BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 hk hkeep_top
                  unfold BackKeyTree.partitionNeedForChild at heq
                  simp only [hd, Bool.false_eq_true, ↓reduceIte] at heq
                  rcases hk with rfl | rfl <;> (dsimp only at heq ⊢; rw [heq])
                · rcases hk with rfl | rfl <;> dsimp only [BackKeyTree.flatten] <;>
                    simp only [hkeep, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten, List.nil_append]
                  · cases cn
                    · have hownf : t₀.hasOwnedUnfired owns di = false := by
                        cases ho : t₀.hasOwnedUnfired owns di with
                        | false => rfl
                        | true =>
                          have hall := MultiPartitionSafe.all_owned_of_filter_le_one hm.2 hs.1 (hs.2 rfl).1 how ho
                          exact absurd (List.all_eq_true.mpr hall) hkeep
                      have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                        owns hm.2 hcons.2.2.2.2 hownf
                      simp [hnil.1]
                    · rw [← (hcons.2.2.2.1 rfl).1]
                      exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2.2 hs.1 (.inl rfl)
                  · rw [hcons.1.2]
                    exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2.2 hs.1 (.inr rfl)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            cases need_t with
            | postWrap cn n_ext n_t =>
              cases unem_t with
              | postWrap co o_ext o_t =>
                by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
                · have hkeep_top : ((BackTree.postWrap t₀ post pOld pNew pOver pInt).unfiredLeaves (.postWrap false di)).all owns = true :=
                    by simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using hkeep
                  have heq := BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 hk hkeep_top
                  unfold BackKeyTree.partitionNeedForChild at heq
                  simp only [hd, Bool.false_eq_true, ↓reduceIte] at heq
                  rcases hk with rfl | rfl <;> (dsimp only at heq ⊢; rw [heq])
                · rcases hk with rfl | rfl <;> dsimp only [BackKeyTree.flatten] <;>
                    simp only [hkeep, Bool.false_eq_true, ↓reduceIte, BackKeyTree.flatten, List.append_nil]
                  · rw [hcons.1.2]
                    exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2.2 hs.1 (.inl rfl)
                  · cases co
                    · have hownf : t₀.hasOwnedUnfired owns di = false := by
                        cases ho : t₀.hasOwnedUnfired owns di with
                        | false => rfl
                        | true =>
                          have hall := MultiPartitionSafe.all_owned_of_filter_le_one hm.2 hs.1 (hs.2.1 rfl).1 how ho
                          exact absurd (List.all_eq_true.mpr hall) hkeep
                      have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                        owns hm.2 hcons.2.2.2.2 hownf
                      simp [hnil.2]
                    · rw [(hcons.2.2.2.1 rfl).1]
                      exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2.2 hs.1 (.inr rfl)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need_t with
            | scopedPreWrap n_ext n_t =>
              cases unem_t with
              | scopedPreWrap o_ext o_t =>
                rcases hk with rfl | rfl <;> dsimp only [BackKeyTree.flatten] <;> split
                · exact Nat.le_refl _
                · rename_i hcond
                  by_cases hown : t₀.hasOwnedUnfired owns di = true
                  · have hcf : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false := by
                      cases hcs : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) with
                      | false => rfl
                      | true =>
                        exfalso
                        simp only [hcs, hown, Bool.and_true, Bool.or_true, not_true_eq_false] at hcond
                    rw [hcons.2.2.1 hcf q]
                    exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2 hs.1 (.inl rfl)
                  · have hownf : t₀.hasOwnedUnfired owns di = false := Bool.eq_false_iff.mpr hown
                    have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                      owns hm.2 hcons.2.2.2 hownf
                    simp [hnil.1]
                · exact Nat.le_refl _
                · rw [hcons.1]
                  exact BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2 hs.1 (.inr rfl)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_mem_of_safe {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {owns : BackLeaf ctx GF → Bool} (how : owns ∈ owners)
    {k need_t unem_t : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
    (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need_t unem_t)
    (hs : MultiPartitionSafe m owners dm t need_t unem_t)
    (hk : k = need_t ∨ k = unem_t)
    {p : BackSlotKey × SymTy}
    (hp : p ∈ (k.partitionNeedForChild owns dm t).flatten) : p ∈ k.flatten :=
  List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp)
    (BackKeyTree.partitionNeedForChild_count_le how p hm hcons hs hk))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_count_sum {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      t.NoEmptyUnconvPre need →
      MultiPartitionSafe m owners dm t need unemOut →
      ∀ q,
        owners.foldr (fun owns acc => (need.partitionNeedForChild owns dm t).flatten.count q + acc) 0 =
          need.flatten.count q ∧
        owners.foldr (fun owns acc => (unemOut.partitionNeedForChild owns dm t).flatten.count q + acc) 0 =
          unemOut.flatten.count q
  | dm, t, _, need, unemOut, hm, hcons, hne_pre, hs, q => by
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, ↓reduceIte] at hcons
      refine ⟨?_, ?_⟩
      · rw [hcons.2.1, List.count_nil]
        exact foldr_add_eq_zero _ owners fun owns _ => by
          unfold BackKeyTree.partitionNeedForChild; simp [hd, hcons.2.1]
      · rw [hcons.2.2.1, List.count_nil]
        exact foldr_add_eq_zero _ owners fun owns _ => by
          unfold BackKeyTree.partitionNeedForChild; simp [hd, hcons.2.2.1]
    · have hm0 := hm
      have hcons0 := hcons
      unfold BackDoneMask.ConsistentWith at hcons; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold MultiPartitionSafe at hs; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hs
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            refine ⟨foldr_add_eq_of_filter_one (fun o => o u) _ _ owners hs ?_ ?_,
                    foldr_add_eq_of_filter_one (fun o => o u) _ _ owners hs ?_ ?_⟩
            · intro o _ ho; simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, ho, BackKeyTree.flatten]
            · intro o _ ho; simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, ho]
            · intro o _ ho; simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, ho, BackKeyTree.flatten]
            · intro o _ ho; simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, ho]
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ =>
            simp only [hcons.1, hcons.2, BackKeyTree.flatten, List.count_nil]
            exact ⟨foldr_add_eq_zero _ owners fun _ _ => by simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten],
                   foldr_add_eq_zero _ owners fun _ _ => by simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten]⟩
          | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
        cases t with
        | compose t₁ t₂ =>
          cases need with
          | compose n₁ n₂ =>
            cases unemOut with
            | compose o₁ o₂ =>
              have ih1 := BackKeyTree.partitionNeedForChild_count_sum hm.2.1 hcons.1 hne_pre.1 hs.1 q
              have ih2 := BackKeyTree.partitionNeedForChild_count_sum hm.2.2 hcons.2 hne_pre.2 hs.2.1 q
              simp only [BackKeyTree.flatten, List.count_append]
              refine ⟨?_, ?_⟩
              · rw [← ih1.1, ← ih2.1, ← foldr_add_distrib]; congr 1; funext owns acc
                simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten, List.count_append]
              · rw [← ih1.2, ← ih2.2, ← foldr_add_distrib]; congr 1; funext owns acc
                simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten, List.count_append]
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
              have ih1 := BackKeyTree.partitionNeedForChild_count_sum hm.2.1 hcons.1 hne_pre.1 hs.1 q
              have ih2 := BackKeyTree.partitionNeedForChild_count_sum hm.2.2 hcons.2 hne_pre.2 hs.2.1 q
              simp only [BackKeyTree.flatten, List.count_append]
              refine ⟨?_, ?_⟩
              · rw [← ih1.1, ← ih2.1, ← foldr_add_distrib]; congr 1; funext owns acc
                simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten, List.count_append]
              · rw [← ih1.2, ← ih2.2, ← foldr_add_distrib]; congr 1; funext owns acc
                simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, BackKeyTree.flatten, List.count_append]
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
              | preWrap co o_ext o_t =>
                have ih := BackKeyTree.partitionNeedForChild_count_sum hm.2 hcons.2.2.2.2 hne_pre.2 hs.1 q
                refine ⟨?_, ?_⟩
                · cases preConv
                  · have hpnew : pNew ≠ [] := hne_pre.1 rfl
                    have hpold : pOld ≠ [] := hcons.2.1 hpnew
                    obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil pOld hpold
                    have hcnt_p0 : 0 < n_t.flatten.count p₀ :=
                      Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp₀) ((hcons.2.2.1 rfl).2.1 p₀)
                    have ih_p0 := BackKeyTree.partitionNeedForChild_count_sum hm.2 hcons.2.2.2.2 hne_pre.2 hs.1 p₀
                    have hex_pos : ∃ owns₀ ∈ owners,
                        0 < (n_t.partitionNeedForChild owns₀ di t₀).flatten.count p₀ := by
                      by_cases hall0 : ∀ owns ∈ owners, (n_t.partitionNeedForChild owns di t₀).flatten.count p₀ = 0
                      · rw [foldr_add_eq_zero _ owners hall0] at ih_p0; omega
                      · exact Classical.not_forall.mp hall0 |> fun ⟨owns₀, h⟩ =>
                          ⟨owns₀, (Classical.not_imp.mp h).1, Nat.pos_of_ne_zero (Classical.not_imp.mp h).2⟩
                    obtain ⟨owns₀, how₀, hpos₀⟩ := hex_pos
                    have hown₀ : t₀.hasOwnedUnfired owns₀ di = true := by
                      cases ho : t₀.hasOwnedUnfired owns₀ di with
                      | true => rfl
                      | false =>
                        have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                          owns₀ hm.2 hcons.2.2.2.2 ho
                        rw [hnil.1, List.count_nil] at hpos₀; omega
                    have hlen1 : (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1 := by
                      have hle := (hs.2 rfl).1
                      have hm_f : owns₀ ∈ owners.filter (fun owns => t₀.hasOwnedUnfired owns di) :=
                        List.mem_filter.mpr ⟨how₀, hown₀⟩
                      have hpos := List.length_pos_iff_exists_mem.mpr ⟨owns₀, hm_f⟩
                      omega
                    refine foldr_add_eq_of_filter_one (fun owns => t₀.hasOwnedUnfired owns di) _ _ owners hlen1 ?_ ?_
                    · intro owns _ hownf
                      have hall_f : (t₀.unfiredLeaves di).all owns = false := by
                        cases hu : t₀.unfiredLeaves di with
                        | nil =>
                          have ⟨hn0, _⟩ := BackTree.unfiredLeaves_nil_need_flatten hm.2 hcons.2.2.2.2 hu
                          rw [hn0, List.count_nil] at hcnt_p0; omega
                        | cons u₀ _ =>
                          have hfu : owns u₀ = false := Bool.eq_false_iff.mpr fun h => by
                            have := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                            simp [hownf] at this
                          simp [hfu]
                      have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                        owns hm.2 hcons.2.2.2.2 hownf
                      simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hall_f, BackKeyTree.flatten, hnil.1]
                    · intro owns how hown
                      have hall := MultiPartitionSafe.all_owned_of_filter_le_one hm.2 hs.1 (hs.2 rfl).1 how hown
                      have hall_b : ((BackTree.preWrap pre pNew pOld pF pInt t₀).unfiredLeaves (.preWrap false di)).all owns = true :=
                        by simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using List.all_eq_true.mpr hall
                      rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 (.inl rfl) hall_b]
                  · dsimp only [BackKeyTree.flatten]; rw [← (hcons.2.2.2.1 rfl).1, ← ih.1]
                    congr 1; funext owns acc
                    have hflat : ((BackKeyTree.preWrap true n_t n_t).partitionNeedForChild owns (.preWrap false di)
                        (.preWrap pre pNew pOld pF pInt t₀)).flatten = (n_t.partitionNeedForChild owns di t₀).flatten := by
                      by_cases hk : (t₀.unfiredLeaves di).all owns = true <;>
                        simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hk, BackKeyTree.flatten]
                    rw [hflat]
                · dsimp only [BackKeyTree.flatten]; rw [hcons.1.1, hcons.1.2, ← ih.2]
                  congr 1; funext owns acc
                  have hflat : ((BackKeyTree.preWrap false o_t o_t).partitionNeedForChild owns (.preWrap false di)
                      (.preWrap pre pNew pOld pF pInt t₀)).flatten = (o_t.partitionNeedForChild owns di t₀).flatten := by
                    by_cases hk : (t₀.unfiredLeaves di).all owns = true <;>
                      simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hk, BackKeyTree.flatten]
                  rw [hflat]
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
                have ih := BackKeyTree.partitionNeedForChild_count_sum hm.2 hcons.2.2.2.2 hne_pre hs.1 q
                refine ⟨?_, ?_⟩
                · dsimp only [BackKeyTree.flatten]; rw [hcons.1.1, hcons.1.2, ← ih.1]
                  congr 1; funext owns acc
                  have hflat : ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owns (.postWrap false di)
                      (.postWrap t₀ post pOld pNew pOver pInt)).flatten = (n_t.partitionNeedForChild owns di t₀).flatten := by
                    by_cases hk : (t₀.unfiredLeaves di).all owns = true <;>
                      simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hk, BackKeyTree.flatten]
                  rw [hflat]
                · cases postConv
                  · by_cases hemp_o : o_t.flatten = []
                    · have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                        have := (hcons.2.2.1 rfl).2.2.1 p
                        rw [hemp_o, List.count_nil] at this
                        exact absurd (List.count_pos_iff.mpr hp) (by omega)
                      have hpnew : pNew = [] := by
                        cases hpn : pNew with
                        | nil => rfl
                        | cons a tl => exact absurd (hcons.2.1 (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                      have hoext : o_ext.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                        have := (hcons.2.2.1 rfl).2.2.2 p
                        rw [hpold, hpnew, hemp_o, List.count_nil] at this
                        exact absurd (List.count_pos_iff.mpr hp) (by omega)
                      simp only [BackKeyTree.flatten, hoext, List.count_nil]
                      refine foldr_add_eq_zero _ owners fun owns how => ?_
                      have hle := BackKeyTree.partitionNeedForChild_count_le how q hm.2 hcons.2.2.2.2 hs.1 (.inr rfl)
                      rw [hemp_o, List.count_nil] at hle
                      have h0 : (o_t.partitionNeedForChild owns di t₀).flatten.count q = 0 := Nat.eq_zero_of_le_zero hle
                      by_cases hk : (t₀.unfiredLeaves di).all owns = true
                      · simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true,
                          ↓reduceIte, hk, BackKeyTree.flatten]
                        split <;> simp [hoext, h0]
                      · simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hk, BackKeyTree.flatten, h0]
                    · obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil _ hemp_o
                      have hcnt_p0 : 0 < o_t.flatten.count p₀ := List.count_pos_iff.mpr hp₀
                      have ih_p0 := BackKeyTree.partitionNeedForChild_count_sum hm.2 hcons.2.2.2.2 hne_pre hs.1 p₀
                      have hex_pos : ∃ owns₀ ∈ owners,
                          0 < (o_t.partitionNeedForChild owns₀ di t₀).flatten.count p₀ := by
                        by_cases hall0 : ∀ owns ∈ owners, (o_t.partitionNeedForChild owns di t₀).flatten.count p₀ = 0
                        · rw [foldr_add_eq_zero _ owners hall0] at ih_p0; omega
                        · exact Classical.not_forall.mp hall0 |> fun ⟨owns₀, h⟩ =>
                            ⟨owns₀, (Classical.not_imp.mp h).1, Nat.pos_of_ne_zero (Classical.not_imp.mp h).2⟩
                      obtain ⟨owns₀, how₀, hpos₀⟩ := hex_pos
                      have hown₀ : t₀.hasOwnedUnfired owns₀ di = true := by
                        cases ho : t₀.hasOwnedUnfired owns₀ di with
                        | true => rfl
                        | false =>
                          have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                            owns₀ hm.2 hcons.2.2.2.2 ho
                          rw [hnil.2, List.count_nil] at hpos₀; omega
                      have hlen1 : (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1 := by
                        have hle := (hs.2.1 rfl).1
                        have hm_f : owns₀ ∈ owners.filter (fun owns => t₀.hasOwnedUnfired owns di) :=
                          List.mem_filter.mpr ⟨how₀, hown₀⟩
                        have hpos := List.length_pos_iff_exists_mem.mpr ⟨owns₀, hm_f⟩
                        omega
                      refine foldr_add_eq_of_filter_one (fun owns => t₀.hasOwnedUnfired owns di) _ _ owners hlen1 ?_ ?_
                      · intro owns _ hownf
                        have hall_f : (t₀.unfiredLeaves di).all owns = false := by
                          cases hu : t₀.unfiredLeaves di with
                          | nil =>
                            have ⟨_, ho0⟩ := BackTree.unfiredLeaves_nil_need_flatten hm.2 hcons.2.2.2.2 hu
                            exact absurd ho0 hemp_o
                          | cons u₀ _ =>
                            have hfu : owns u₀ = false := Bool.eq_false_iff.mpr fun h => by
                              have := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                              simp [hownf] at this
                            simp [hfu]
                        have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                          owns hm.2 hcons.2.2.2.2 hownf
                        simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hall_f, BackKeyTree.flatten, hnil.2]
                      · intro owns how hown
                        have hall := MultiPartitionSafe.all_owned_of_filter_le_one hm.2 hs.1 (hs.2.1 rfl).1 how hown
                        have hall_b : ((BackTree.postWrap t₀ post pOld pNew pOver pInt).unfiredLeaves (.postWrap false di)).all owns = true :=
                          by simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using List.all_eq_true.mpr hall
                        rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 (.inr rfl) hall_b]
                  · dsimp only [BackKeyTree.flatten]; rw [(hcons.2.2.2.1 rfl).1, ← ih.2]
                    congr 1; funext owns acc
                    have hflat : ((BackKeyTree.postWrap true o_t o_t).partitionNeedForChild owns (.postWrap false di)
                        (.postWrap t₀ post pOld pNew pOver pInt)).flatten = (o_t.partitionNeedForChild owns di t₀).flatten := by
                      by_cases hk : (t₀.unfiredLeaves di).all owns = true <;>
                        simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hk, BackKeyTree.flatten]
                    rw [hflat]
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
                have ih := BackKeyTree.partitionNeedForChild_count_sum hm.2 hcons.2.2.2 hne_pre hs.1 q
                refine ⟨?_, ?_⟩
                · by_cases hcs : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true
                  · rcases List.any_eq_true.mp hcs with ⟨c₀, hc₀, hm₀⟩
                    have hlen1 := hs.2.1 ⟨c₀, hc₀, List.contains_iff_mem.mp hm₀⟩
                    refine foldr_add_eq_of_filter_one (fun owns => t₀.hasOwnedUnfired owns di) _ _ owners hlen1 ?_ ?_
                    · intro owns _ hownf
                      have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                        owns hm.2 hcons.2.2.2 hownf
                      have hall_f : (t₀.unfiredLeaves di).all owns = false := by
                        cases hu : t₀.unfiredLeaves di with
                        | nil =>
                          have hpos : 0 < (owners.filter fun o => t₀.hasOwnedUnfired o di).length := by omega
                          obtain ⟨owns₁, hmem₁⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
                          have hown₁ := (List.mem_filter.mp hmem₁).2
                          obtain ⟨u₁, hu₁, _⟩ := (BackTree.hasOwnedUnfired_eq_true_iff owns₁ t₀ di).mp hown₁
                          rw [hu] at hu₁; cases hu₁
                        | cons u₀ _ =>
                          have hfu : owns u₀ = false := Bool.eq_false_iff.mpr fun h => by
                            have := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                            simp [hownf] at this
                          simp [hfu]
                      simp [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, hall_f, hownf,
                        BackKeyTree.flatten, hnil.1]
                    · intro owns how hown
                      have hall := MultiPartitionSafe.all_owned_of_filter_le_one hm.2 hs.1 (by omega) how hown
                      have hall_b : ((BackTree.scopedPreWrap wrapFn cs t₀).unfiredLeaves (.scopedPreWrap false di)).all owns = true :=
                        by simpa [BackTree.unfiredLeaves, BackDoneMask.isDone] using List.all_eq_true.mpr hall
                      rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 (.inl rfl) hall_b]
                  · have hcf : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false :=
                      Bool.eq_false_iff.mpr hcs
                    dsimp only [BackKeyTree.flatten]; rw [hcons.2.2.1 hcf q, ← ih.1]
                    by_cases hemp : t₀.unfiredLeaves di = []
                    · have ⟨hn0, _⟩ := BackTree.unfiredLeaves_nil_need_flatten hm.2 hcons.2.2.2 hemp
                      have hn_ext0 : n_ext.flatten = [] := by
                        apply List.eq_nil_iff_forall_not_mem.mpr; intro p hp
                        have := hcons.2.2.1 hcf p
                        rw [hn0, List.count_nil] at this
                        exact absurd (List.count_pos_iff.mpr hp) (by omega)
                      rw [foldr_add_eq_zero _ owners fun owns _ => by
                            have hall_b : ((BackTree.scopedPreWrap wrapFn cs t₀).unfiredLeaves (.scopedPreWrap false di)).all owns = true :=
                              by simp [BackTree.unfiredLeaves, BackDoneMask.isDone, hemp]
                            rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 (.inl rfl) hall_b]
                            simp [BackKeyTree.flatten, hn_ext0],
                          foldr_add_eq_zero _ owners fun owns _ => by
                            have hownf : t₀.hasOwnedUnfired owns di = false := Bool.eq_false_iff.mpr fun h => by
                              obtain ⟨u, hu, _⟩ := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mp h; rw [hemp] at hu; cases hu
                            have := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                              owns hm.2 hcons.2.2.2 hownf
                            simp [this.1]]
                    · exact scopedPreWrap_foldr_eq hm.2 hs.1 hemp hcf (hcons.2.2.1 hcf q)
                        (fun owns hall => by
                          rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hcons.2.2.2 (.inl rfl) hall])
                        (fun owns hownf =>
                          (BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                            owns hm.2 hcons.2.2.2 hownf).1)
                · dsimp only [BackKeyTree.flatten]; rw [hcons.1, ← ih.2]
                  have hcf_o : cs.any (fun c => o_t.flatten.contains (c.1, c.2.2)) = false :=
                    List.any_eq_false.mpr fun c hc hm_c => hs.2.2.1 c hc (List.contains_iff_mem.mp hm_c)
                  by_cases hemp : t₀.unfiredLeaves di = []
                  · have ⟨_, ho0⟩ := BackTree.unfiredLeaves_nil_need_flatten hm.2 hcons.2.2.2 hemp
                    rw [foldr_add_eq_zero _ owners fun owns _ => by
                          have hall_b : ((BackTree.scopedPreWrap wrapFn cs t₀).unfiredLeaves (.scopedPreWrap false di)).all owns = true :=
                            by simp [BackTree.unfiredLeaves, BackDoneMask.isDone, hemp]
                          have hne_ot : o_ext.scopedPreWrap o_t = o_t.scopedPreWrap o_t := by rw [hcons.1]
                          rw [← hne_ot, BackKeyTree.partitionNeedForChild_of_all_owned owns hm0 hcons0 (.inr rfl) hall_b]
                          simp [BackKeyTree.flatten, hcons.1, ho0],
                        foldr_add_eq_zero _ owners fun owns _ => by
                          have hownf : t₀.hasOwnedUnfired owns di = false := Bool.eq_false_iff.mpr fun h => by
                            obtain ⟨u, hu, _⟩ := (BackTree.hasOwnedUnfired_eq_true_iff owns t₀ di).mp h; rw [hemp] at hu; cases hu
                          have := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                            owns hm.2 hcons.2.2.2 hownf
                          simp [this.2]]
                  · exact scopedPreWrap_foldr_eq hm.2 hs.1 hemp hcf_o rfl
                      (fun owns hall => by
                        rw [BackKeyTree.partitionNeedForChild_of_all_owned owns hm.2 hcons.2.2.2 (.inr rfl) hall])
                      (fun owns hownf =>
                        (BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                          owns hm.2 hcons.2.2.2 hownf).2)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- First-projection preservation across `.scopedPreWrap` `n_t.flatten → n_ext.flatten`. -/
def BackDoneMask.ScopedNeedPres {ctx : PolyTyCtx Eff krate fd} :
    BackDoneMask → BackTree ctx GF → BackKeyTree → Prop
  | dm, t, need =>
    if dm.isDone then True
    else
      match dm, t, need with
      | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂ =>
        dl.ScopedNeedPres t₁ n₁ ∧ dr.ScopedNeedPres t₂ n₂
      | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂ =>
        dl.ScopedNeedPres t₁ n₁ ∧ dr.ScopedNeedPres t₂ n₂
      | .preWrap false di, .preWrap _ _ _pOld pF _ t₀, .preWrap preConv n_ext n_t =>
        (preConv = false → ∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten) ∧
        di.ScopedNeedPres t₀ n_t
      | .postWrap false di, .postWrap t₀ _ _ _ _ _, .postWrap cn n_ext n_t =>
        (cn = false ∧ n_ext = n_t) ∧ di.ScopedNeedPres t₀ n_t
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀, .scopedPreWrap n_ext n_t =>
        (∀ q ∈ n_t.flatten, ∃ r ∈ n_ext.flatten, r.1 = q.1) ∧ di.ScopedNeedPres t₀ n_t
      | _, _, _ => True

private theorem BackTreeMaskRun_scopedNeedPres :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (dm : BackDoneMask)
      (need unemOut : BackKeyTree) (done : Bool),
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        ⌜dm.ScopedNeedPres t need⌝ ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done
  | t, m, dm, need, unemOut, true => by
    unfold BackTreeMaskRun
    iintro ⟨%⟨hd, hm⟩, Hrun⟩
    isplitr
    · ipureintro; unfold BackDoneMask.ScopedNeedPres; simp [hd]
    · isplitr; · ipureintro; exact ⟨hd, hm⟩
      · iexact Hrun
  | .leaf u, m, .leaf false, need, unemOut, false => by
    iintro H; isplitr; · ipureintro; exact trivial
    · iexact H
  | .bypass fn sig ik, m, .bypass false, need, unemOut, false => by
    iintro H; isplitr; · ipureintro; exact trivial
    · iexact H
  | .compose t₁ t₂, m, .compose false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun_scopedNeedPres t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hp1, H1'⟩
    icases (BackTreeMaskRun_scopedNeedPres t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hp2, H2'⟩
    isplitr; · ipureintro; exact ⟨hp1, hp2⟩
    · iexists n₁, n₂, o₁, o₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
      iframe H1' H2'
  | .seq t₁ t₂, m, .seq false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun_scopedNeedPres t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hp1, H1'⟩
    icases (BackTreeMaskRun_scopedNeedPres t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hp2, H2'⟩
    isplitr; · ipureintro; exact ⟨hp1, hp2⟩
    · iexists n₁, n₂, o₁, o₂; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
      iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, .preWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_ext, %n_t, %o_t, %⟨rfl, rfl, h1, hne, h2, h3, h4, h5, h6, h7, h8, hf, ht, hno, hok⟩, Hc, Ht⟩
    icases (BackTreeMaskRun_scopedNeedPres t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hp0, Ht'⟩
    have hpre : conv = false → ∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten := fun hc q hq => by
      have hcnt := (hf hc).2.2.2.1 q
      by_cases hpo : q ∈ pOld
      · exact Or.inl (h1 q hpo)
      · have h0 : pOld.count q = 0 := List.count_eq_zero.mpr hpo
        have hq0 := List.count_pos_iff.mpr hq
        exact Or.inr (List.count_pos_iff.mp (by omega))
    isplitr; · ipureintro; exact ⟨hpre, hp0⟩
    · iexists conv, n_ext, n_t, o_t
      isplitr; · ipureintro; exact ⟨rfl, rfl, h1, hne, h2, h3, h4, h5, h6, h7, h8, hf, ht, hno, hok⟩
      iframe Hc Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, .postWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%conv, %n_t, %o_ext, %o_t, %⟨rfl, rfl, hp⟩, Hc, Ht⟩
    icases (BackTreeMaskRun_scopedNeedPres t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hp0, Ht'⟩
    isplitr; · ipureintro; exact ⟨⟨rfl, rfl⟩, hp0⟩
    · iexists conv, n_t, o_ext, o_t; isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
      iframe Hc Ht'
  | .scopedPreWrap wrapFn cs t₀, m, .scopedPreWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf,
      %⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all, hcsr_nd, hnt_c, hnt_cnt,
        hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩, #Hf, #Hb, Ht⟩
    icases (BackTreeMaskRun_scopedNeedPres t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hp0, Ht'⟩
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
    isplitr; · ipureintro; exact ⟨hpres, hp0⟩
    · iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all,
          hcsr_nd, hnt_c, hnt_cnt, hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩
      isplitl []; · imodintro; iexact Hf
      isplitl []; · imodintro; iexact Hb
      iexact Ht'
  | .leaf _, _, .leaf true, _, _, false | .leaf _, _, .bypass _, _, _, false | .leaf _, _, .compose _ _ _, _, _, false | .leaf _, _, .seq _ _ _, _, _, false | .leaf _, _, .preWrap _ _, _, _, false | .leaf _, _, .postWrap _ _, _, _, false | .leaf _, _, .scopedPreWrap _ _, _, _, false
  | .bypass _ _ _, _, .leaf _, _, _, false | .bypass _ _ _, _, .bypass true, _, _, false | .bypass _ _ _, _, .compose _ _ _, _, _, false | .bypass _ _ _, _, .seq _ _ _, _, _, false | .bypass _ _ _, _, .preWrap _ _, _, _, false | .bypass _ _ _, _, .postWrap _ _, _, _, false | .bypass _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .compose _ _, _, .leaf _, _, _, false | .compose _ _, _, .bypass _, _, _, false | .compose _ _, _, .compose true _ _, _, _, false | .compose _ _, _, .seq _ _ _, _, _, false | .compose _ _, _, .preWrap _ _, _, _, false | .compose _ _, _, .postWrap _ _, _, _, false | .compose _ _, _, .scopedPreWrap _ _, _, _, false
  | .seq _ _, _, .leaf _, _, _, false | .seq _ _, _, .bypass _, _, _, false | .seq _ _, _, .compose _ _ _, _, _, false | .seq _ _, _, .seq true _ _, _, _, false | .seq _ _, _, .preWrap _ _, _, _, false | .seq _ _, _, .postWrap _ _, _, _, false | .seq _ _, _, .scopedPreWrap _ _, _, _, false
  | .preWrap _ _ _ _ _ _, _, .leaf _, _, _, false | .preWrap _ _ _ _ _ _, _, .bypass _, _, _, false | .preWrap _ _ _ _ _ _, _, .compose _ _ _, _, _, false | .preWrap _ _ _ _ _ _, _, .seq _ _ _, _, _, false | .preWrap _ _ _ _ _ _, _, .preWrap true _, _, _, false | .preWrap _ _ _ _ _ _, _, .postWrap _ _, _, _, false | .preWrap _ _ _ _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .postWrap _ _ _ _ _ _, _, .leaf _, _, _, false | .postWrap _ _ _ _ _ _, _, .bypass _, _, _, false | .postWrap _ _ _ _ _ _, _, .compose _ _ _, _, _, false | .postWrap _ _ _ _ _ _, _, .seq _ _ _, _, _, false | .postWrap _ _ _ _ _ _, _, .preWrap _ _, _, _, false | .postWrap _ _ _ _ _ _, _, .postWrap true _, _, _, false | .postWrap _ _ _ _ _ _, _, .scopedPreWrap _ _, _, _, false
  | .scopedPreWrap _ _ _, _, .leaf _, _, _, false | .scopedPreWrap _ _ _, _, .bypass _, _, _, false | .scopedPreWrap _ _ _, _, .compose _ _ _, _, _, false | .scopedPreWrap _ _ _, _, .seq _ _ _, _, _, false | .scopedPreWrap _ _ _, _, .preWrap _ _, _, _, false | .scopedPreWrap _ _ _, _, .postWrap _ _, _, _, false | .scopedPreWrap _ _ _, _, .scopedPreWrap true _, _, _, false => by
    unfold BackTreeMaskRun; iintro %hf; cases hf

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem lift_preWrap_idle {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pNew pOld : List (BackSlotKey × SymTy)} {pF pInt : List BackSlotKey}
    {preConv : Bool} {n_ext n_t o_t : BackKeyTree}
    (owns : BackLeaf ctx GF → Bool)
    (hmatch0 : di.Matches t₀ done0)
    (hcons0 : di.ConsistentWith m t₀ n_t o_t)
    (hpres0 : preConv = false → ∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten)
    {k : BackSlotKey}
    (hk : k ∈ (t₀.partitionForChild owns di).guardKeys ++ (n_t.partitionNeedForChild owns di t₀).flatten.map Prod.fst) :
    k ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owns (.preWrap false di)).guardKeys ++
          ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owns (.preWrap false di)
            (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst := by
  have hd_pre : (BackDoneMask.preWrap false di).isDone = false := rfl
  simp only [List.mem_append] at hk ⊢
  rcases hk with hg | hn
  · refine Or.inl ?_
    by_cases hown : (t₀.unfiredLeaves di).all owns = true <;>
      simp only [BackTree.partitionForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
        hown, BackTree.guardKeys, List.mem_append, List.nil_append]
    · exact Or.inl (Or.inr hg)
    · exact hg
  · by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
    · by_cases hc : preConv = true
      · refine Or.inr ?_
        simp only [BackKeyTree.partitionNeedForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
          hkeep, hc, Bool.true_or, BackKeyTree.flatten]
        exact hn
      · have hc_f : preConv = false := Bool.eq_false_iff.mpr hc
        by_cases heq : n_ext = n_t
        · refine Or.inr ?_
          have hbeq : (n_ext == n_t) = true := beq_iff_eq.mpr heq
          simp only [BackKeyTree.partitionNeedForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
            hkeep, hbeq, Bool.or_true, BackKeyTree.flatten]
          exact hn
        · have hnt_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch0 hcons0 (.inl rfl) hkeep
          rw [hnt_eq, List.mem_map] at hn
          rcases hn with ⟨q, hq, hqk⟩
          rcases hpres0 hc_f q hq with hpf | hnext
          · refine Or.inl ?_
            simp only [BackTree.partitionForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
              hkeep, BackTree.guardKeys, List.mem_append]
            exact Or.inl (Or.inl (hqk ▸ hpf))
          · refine Or.inr ?_
            have hbeq_f : (n_ext == n_t) = false := Bool.eq_false_iff.mpr fun h => heq (beq_iff_eq.mp h)
            simp only [BackKeyTree.partitionNeedForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
              hkeep, hc_f, hbeq_f, Bool.or_self, BackKeyTree.flatten, List.mem_map]
            exact ⟨q, hnext, hqk⟩
    · refine Or.inr ?_
      simp only [BackKeyTree.partitionNeedForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
        hkeep, BackKeyTree.flatten, List.nil_append]
      exact hn

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem MultiPartitionSafe.ownedBypasses_or_raw_cover {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm t need unemOut →
      dm.ScopedNeedPres t need →
      dm.UnfiredIdleAt m t need →
      ∀ b ∈ t.ownedBypasses ++ t.rawOwnedBypasses,
        b.DoneAt m ∨
        ∃ owns ∈ owners,
          b ∈ (t.partitionForChild owns dm).treeBypasses ∧
          SlotMapDisjoint m b.doneKeys ∧
          (∀ k ∈ b.doneKeys, k ∈ (t.partitionForChild owns dm).guardKeys) ∧
          ∃ p ∈ b.idleInKeys, m p.1 = none ∧
            p.1 ∈ (t.partitionForChild owns dm).guardKeys ++
                  (need.partitionNeedForChild owns dm t).flatten.map Prod.fst
  | dm, t, done, need, unemOut, hmatch, hcons, hsafe, hpres, hunf, b, hb => by
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons
      simp only [hd, ↓reduceIte] at hcons
      rcases List.mem_append.mp hb with h_o | h_r
      · exact Or.inl (hcons.2.2.2 b (List.mem_append_right _ h_o))
      · exact Or.inl (hcons.2.2.2 b (List.mem_append_left _ h_r))
    · unfold MultiPartitionSafe at hsafe
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hsafe
      have hcons0 := hcons
      unfold BackDoneMask.ConsistentWith at hcons
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackDoneMask.ScopedNeedPres at hpres
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hpres
      unfold BackDoneMask.UnfiredIdleAt at hunf
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hunf
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses, List.nil_append,
              List.mem_singleton] at hb
            subst hb
            rcases hunf with hfs | ⟨q, hq, hqm⟩
            · exact Or.inl (BypassSig.doneAt_of_empty (by simp [hfs]) rfl)
            · have hpos : 0 < (owners.filter fun p => p u).length := by omega
              obtain ⟨owns, hp_mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
              obtain ⟨how, hpu⟩ := List.mem_filter.mp hp_mem
              refine Or.inr ⟨owns, how, ?_, (by simpa [BypassSig.doneKeys] using hcons.1), (fun k hk => ?_),
                q, hq, hqm, ?_⟩
              · simp [BackTree.partitionForChild, BackDoneMask.isDone, hpu, BackTree.treeBypasses]
              · simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                  hpu, BackTree.guardKeys]
                simpa [BypassSig.doneKeys] using hk
              · simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true,
                  ↓reduceIte, hpu, hcons.2.1, BackKeyTree.flatten, List.mem_append]
                exact Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ => simp [BackTree.ownedBypasses, BackTree.rawOwnedBypasses] at hb
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                obtain ⟨hml, hmr⟩ := hmatch.2
                simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses,
                  List.mem_append, List.mem_filter] at hb
                let R : Prop := b.DoneAt m ∨ ∃ owns ∈ owners,
                  b ∈ ((t₁.compose t₂).partitionForChild owns (.compose false dl dr)).treeBypasses ∧
                  SlotMapDisjoint m b.doneKeys ∧
                  (∀ k ∈ b.doneKeys, k ∈ ((t₁.compose t₂).partitionForChild owns (.compose false dl dr)).guardKeys) ∧
                  ∃ p ∈ b.idleInKeys, m p.1 = none ∧
                    p.1 ∈ ((t₁.compose t₂).partitionForChild owns (.compose false dl dr)).guardKeys ++
                          ((n₁.compose n₂).partitionNeedForChild owns (.compose false dl dr) (t₁.compose t₂)).flatten.map Prod.fst
                have lift_l : b ∈ t₁.ownedBypasses ++ t₁.rawOwnedBypasses → R := fun hb1 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hml hcons.1 hsafe.1 hpres.1 hunf.1 b hb1 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, (by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.treeBypasses, ht]),
                      hdisj, (fun k hk => by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.guardKeys]; exact Or.inl (hg k hk)),
                      p, hp, hpm, ?_⟩
                    simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild, BackDoneMask.isDone,
                      Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, BackKeyTree.flatten, List.mem_append, List.map_append] at hqp ⊢
                    exact hqp.imp Or.inl Or.inl
                have lift_r : b ∈ t₂.ownedBypasses ++ t₂.rawOwnedBypasses → R := fun hb2 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmr hcons.2 hsafe.2.1 hpres.2 hunf.2 b hb2 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, (by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.treeBypasses, ht]),
                      hdisj, (fun k hk => by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.guardKeys]; exact Or.inr (hg k hk)),
                      p, hp, hpm, ?_⟩
                    simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild, BackDoneMask.isDone,
                      Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, BackKeyTree.flatten, List.mem_append, List.map_append] at hqp ⊢
                    exact hqp.imp Or.inr Or.inr
                rcases hb with (⟨h1, _⟩ | ⟨h2, _⟩) | (⟨h1, _⟩ | ⟨h2, _⟩)
                · exact lift_l (List.mem_append_left _ h1)
                · exact lift_r (List.mem_append_left _ h2)
                · exact lift_l (List.mem_append_right _ h1)
                · exact lift_r (List.mem_append_right _ h2)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                obtain ⟨hml, hmr⟩ := hmatch.2
                simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses,
                  List.mem_append, List.mem_filter] at hb
                let R : Prop := b.DoneAt m ∨ ∃ owns ∈ owners,
                  b ∈ ((t₁.seq t₂).partitionForChild owns (.seq false dl dr)).treeBypasses ∧
                  SlotMapDisjoint m b.doneKeys ∧
                  (∀ k ∈ b.doneKeys, k ∈ ((t₁.seq t₂).partitionForChild owns (.seq false dl dr)).guardKeys) ∧
                  ∃ p ∈ b.idleInKeys, m p.1 = none ∧
                    p.1 ∈ ((t₁.seq t₂).partitionForChild owns (.seq false dl dr)).guardKeys ++
                          ((n₁.seq n₂).partitionNeedForChild owns (.seq false dl dr) (t₁.seq t₂)).flatten.map Prod.fst
                have lift_l : b ∈ t₁.ownedBypasses ++ t₁.rawOwnedBypasses → R := fun hb1 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hml hcons.1 hsafe.1 hpres.1 hunf.1 b hb1 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, (by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.treeBypasses, ht]),
                      hdisj, (fun k hk => by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.guardKeys]; exact Or.inl (hg k hk)),
                      p, hp, hpm, ?_⟩
                    simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild, BackDoneMask.isDone,
                      Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, BackKeyTree.flatten, List.mem_append, List.map_append] at hqp ⊢
                    exact hqp.imp Or.inl Or.inl
                have lift_r : b ∈ t₂.ownedBypasses ++ t₂.rawOwnedBypasses → R := fun hb2 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmr hcons.2 hsafe.2.1 hpres.2 hunf.2 b hb2 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, (by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.treeBypasses, ht]),
                      hdisj, (fun k hk => by simp [BackTree.partitionForChild, BackDoneMask.isDone, BackTree.guardKeys]; exact Or.inr (hg k hk)),
                      p, hp, hpm, ?_⟩
                    simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild, BackDoneMask.isDone,
                      Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys, BackKeyTree.flatten, List.mem_append, List.map_append] at hqp ⊢
                    exact hqp.imp Or.inr Or.inr
                rcases hb with (⟨h1, _⟩ | ⟨h2, _⟩) | (⟨h1, _⟩ | ⟨h2, _⟩)
                · exact lift_l (List.mem_append_left _ h1)
                · exact lift_r (List.mem_append_left _ h2)
                · exact lift_l (List.mem_append_right _ h1)
                · exact lift_r (List.mem_append_right _ h2)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap pre pNew pOld pF pInt t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap _ _ o_t =>
                rcases hsafe with ⟨hs0, hpf_safe⟩
                have lift0 : b ∈ t₀.ownedBypasses ++ t₀.rawOwnedBypasses →
                    b.DoneAt m ∨ ∃ owns ∈ owners,
                      b ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owns (.preWrap false di)).treeBypasses ∧
                      SlotMapDisjoint m b.doneKeys ∧
                      (∀ k ∈ b.doneKeys, k ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owns (.preWrap false di)).guardKeys) ∧
                      ∃ p ∈ b.idleInKeys, m p.1 = none ∧
                        p.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owns (.preWrap false di)).guardKeys ++
                              ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owns (.preWrap false di)
                                (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst := fun hb0 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmatch.2 hcons.2.2.2.2 hs0 hpres.2 hunf.2 b hb0 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, ?_, hdisj, (fun k hk => ?_), p, hp, hpm,
                        lift_preWrap_idle owns hmatch.2 hcons.2.2.2.2 hpres.1 hqp⟩ <;>
                      by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
                        simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall, BackTree.treeBypasses, BackTree.guardKeys, List.mem_cons, List.mem_append, List.nil_append]
                    · exact Or.inr ht
                    · exact ht
                    · exact Or.inl (Or.inr (hg k hk))
                    · exact hg k hk
                simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses,
                  List.mem_append, List.mem_cons, List.mem_filter] at hb
                rcases hb with (⟨h1, _⟩ | ⟨h2, _⟩) | (rfl | ⟨h1, _⟩)
                · exact lift0 (List.mem_append_left _ h1)
                · exact lift0 (List.mem_append_right _ h2)
                · cases preConv
                  · rcases hunf.1 rfl with hpf_em | ⟨p, hp, hpm⟩
                    · exact Or.inl (BypassSig.doneAt_of_empty (by simp [preWrapBypassSig, hpf_em]) rfl)
                    · by_cases hpf_ne : pF = []
                      · exact Or.inl (BypassSig.doneAt_of_empty (by simp [preWrapBypassSig, hpf_ne]) rfl)
                      · have hlen := ((hpf_safe rfl).2 hpf_ne).2
                        have hpos : 0 < (owners.filter fun o => t₀.hasOwnedUnfired o di).length := by omega
                        obtain ⟨owns, hmem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
                        obtain ⟨how, hown⟩ := List.mem_filter.mp hmem
                        have hall := List.all_eq_true.mpr (MultiPartitionSafe.all_owned_of_filter_le_one hmatch.2 hs0 (by omega) how hown)
                        have hnt_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch.2 hcons.2.2.2.2 (.inl rfl) hall
                        refine Or.inr ⟨owns, how, ?_, (by simpa [BypassSig.doneKeys, preWrapBypassSig] using (hcons.2.2.1 rfl).1),
                          (fun k hk => ?_), p, hp, hpm, ?_⟩
                        · simp [BackTree.partitionForChild, BackDoneMask.isDone, hall, BackTree.treeBypasses]
                        · simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                            hall, BackTree.guardKeys, List.mem_append]
                          exact Or.inl (Or.inl (by simpa [BypassSig.doneKeys, preWrapBypassSig] using hk))
                        · simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                            hall, hnt_eq, BackKeyTree.flatten, List.mem_append]
                          refine Or.inr (List.mem_map.mpr ⟨p, ?_, rfl⟩)
                          split
                          · rename_i heqb
                            have heq := beq_iff_eq.mp (by simpa only [Bool.false_or] using heqb)
                            exact heq ▸ (hcons.2.2.1 rfl).2.2.2.2 p hp
                          · exact (hcons.2.2.1 rfl).2.2.2.2 p hp
                  · exact Or.inl ⟨by simp [preWrapBypassSig]; exact (hcons.2.2.2.1 rfl).2, fun _ hp => by cases hp⟩
                · exact lift0 (List.mem_append_right _ h1)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap postConv _ o_t =>
                rcases hsafe with ⟨hs0, hpf_safe, _⟩
                have lift0 : b ∈ t₀.ownedBypasses ++ t₀.rawOwnedBypasses →
                    b.DoneAt m ∨ ∃ owns ∈ owners,
                      b ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owns (.postWrap false di)).treeBypasses ∧
                      SlotMapDisjoint m b.doneKeys ∧
                      (∀ k ∈ b.doneKeys, k ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owns (.postWrap false di)).guardKeys) ∧
                      ∃ p ∈ b.idleInKeys, m p.1 = none ∧
                        p.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owns (.postWrap false di)).guardKeys ++
                              ((BackKeyTree.postWrap cn n_ext n_t).partitionNeedForChild owns (.postWrap false di)
                                (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst := fun hb0 => by
                  rcases hcons.1 with ⟨rfl, rfl⟩
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmatch.2 hcons.2.2.2.2 hs0 hpres.2 hunf b hb0 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how, ?_, hdisj, (fun k hk => ?_), p, hp, hpm, ?_⟩
                    · by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
                        simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall, BackTree.treeBypasses, List.mem_cons, List.append_nil]
                      · exact Or.inr ht
                      · exact ht
                    · by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
                        simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall, BackTree.guardKeys, List.mem_append, List.append_nil]
                      · exact Or.inl (Or.inl (hg k hk))
                      · exact hg k hk
                    · simp only [List.mem_append] at hqp ⊢
                      rcases hqp with hgp | hnp
                      · refine Or.inl ?_
                        by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
                          simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                            hall, BackTree.guardKeys, List.mem_append, List.append_nil]
                        · exact Or.inl (Or.inl hgp)
                        · exact hgp
                      · refine Or.inr ?_
                        by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
                          simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                            hall, beq_self_eq_true, Bool.or_true, BackKeyTree.flatten, List.append_nil]
                        · exact hnp
                        · exact hnp
                simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses,
                  List.mem_append, List.mem_cons, List.mem_filter] at hb
                rcases hb with (rfl | ⟨h1, _⟩) | ⟨h2, _⟩
                · cases postConv
                  · by_cases hpold_ne : pOld = []
                    · have hpnew_nil : pNew = [] := by
                        cases hp_n : pNew with
                        | nil => rfl
                        | cons a tl => exact False.elim ((hcons.2.1 (hp_n ▸ List.cons_ne_nil a tl)) hpold_ne)
                      have hpover_nil : pOver = [] := (hpf_safe rfl).2.2.1 hpold_ne
                      exact Or.inl (BypassSig.doneAt_of_empty
                        (by simp [postWrapBypassSig, hpover_nil, hpnew_nil])
                        (by simp [postWrapBypassSig, hpover_nil]))
                    · have hlen := (hpf_safe rfl).2.1 hpold_ne
                      have hpos : 0 < (owners.filter fun o => t₀.hasOwnedUnfired o di).length := by omega
                      obtain ⟨owns, hmem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
                      obtain ⟨how, hown⟩ := List.mem_filter.mp hmem
                      have hall := List.all_eq_true.mpr (MultiPartitionSafe.all_owned_of_filter_le_one hmatch.2 hs0 (by omega) how hown)
                      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pOld hpold_ne
                      refine Or.inr ⟨owns, how, ?_, (fun k hk => ?_), (fun k hk => ?_), p, hp,
                        (hcons.2.2.1 rfl).1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩), ?_⟩
                      · simp [BackTree.partitionForChild, BackDoneMask.isDone, hall, BackTree.treeBypasses]
                      · simp only [BypassSig.doneKeys, postWrapBypassSig, List.mem_append] at hk
                        rcases hk with hnew | hold
                        · split at hnew
                          · exact (hcons.2.2.1 rfl).2.1 k (by simp only [‹pOver.isEmpty = true›, ↓reduceIte]; exact hnew)
                          · cases hnew
                        · split at hold
                          · cases hold
                          · exact (hcons.2.2.1 rfl).1 k hold
                      · simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall, BackTree.guardKeys, List.mem_append]
                        simp only [BypassSig.doneKeys, postWrapBypassSig, List.mem_append] at hk
                        rcases hk with hnew | hold
                        · split at hnew
                          · exact Or.inr (by simpa [‹pOver.isEmpty = true›] using hnew)
                          · cases hnew
                        · split at hold
                          · cases hold
                          · exact Or.inl (Or.inr hold)
                      · simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall, BackTree.guardKeys, List.mem_append]
                        exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)))
                  · refine Or.inl ?_
                    rcases (hcons.2.2.2.1 rfl).2 with ⟨hemp, hfired⟩ | ⟨hne_ov, _, hov⟩
                    · exact ⟨by simpa [postWrapBypassSig, hemp] using hfired,
                        fun _ hp => by simp [postWrapBypassSig, hemp] at hp⟩
                    · have hnef : pOver.isEmpty = false := by
                        cases pOver with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
                      exact ⟨fun _ hk => by simp [postWrapBypassSig, hnef] at hk,
                        fun p hp => by simp [postWrapBypassSig, hnef] at hp; exact hov p hp⟩
                · exact lift0 (List.mem_append_left _ h1)
                · exact lift0 (List.mem_append_right _ h2)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap wrapFn cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap _ o_t =>
                have lift_sc : b ∈ t₀.ownedBypasses ++ t₀.rawOwnedBypasses →
                    b.DoneAt m ∨ ∃ owns ∈ owners,
                      b ∈ ((BackTree.scopedPreWrap wrapFn cs t₀).partitionForChild owns (.scopedPreWrap false di)).treeBypasses ∧
                      SlotMapDisjoint m b.doneKeys ∧
                      (∀ k ∈ b.doneKeys, k ∈ ((BackTree.scopedPreWrap wrapFn cs t₀).partitionForChild owns (.scopedPreWrap false di)).guardKeys) ∧
                      ∃ p ∈ b.idleInKeys, m p.1 = none ∧
                        p.1 ∈ ((BackTree.scopedPreWrap wrapFn cs t₀).partitionForChild owns (.scopedPreWrap false di)).guardKeys ++
                              ((BackKeyTree.scopedPreWrap n_ext n_t).partitionNeedForChild owns (.scopedPreWrap false di)
                                (.scopedPreWrap wrapFn cs t₀)).flatten.map Prod.fst := fun hb0 => by
                  rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmatch.2 hcons.2.2.2 hsafe.1 hpres.2 hunf b hb0 with
                    hdone | ⟨owns, how, ht, hdisj, hg, p, hp, hpm, hqp⟩
                  · exact Or.inl hdone
                  · refine Or.inr ⟨owns, how,
                      (by simpa only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackTree.treeBypasses] using ht),
                      hdisj,
                      (fun k hk => by simpa only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, BackTree.guardKeys] using hg k hk),
                      p, hp, hpm, ?_⟩
                    simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                      BackTree.guardKeys, List.mem_append] at hqp ⊢
                    rcases hqp with hgp | hnp
                    · exact Or.inl hgp
                    · refine Or.inr ?_
                      by_cases hall_i : (t₀.unfiredLeaves di).all owns = true
                      · have hnt_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch.2 hcons.2.2.2 (.inl rfl) hall_i
                        rw [hnt_eq, List.mem_map] at hnp
                        rcases hnp with ⟨q, hq, hqk⟩
                        obtain ⟨r, hr, hrq⟩ := hpres.1 q hq
                        simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                          hall_i, Bool.true_or, BackKeyTree.flatten, List.mem_map]
                        exact ⟨r, hr, hrq.trans hqk⟩
                      · by_cases hcs : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true
                        · rcases List.any_eq_true.mp hcs with ⟨c, hc, hcm⟩
                          have hlen := hsafe.2.1 ⟨c, hc, List.contains_iff_mem.mp hcm⟩
                          have hownf : t₀.hasOwnedUnfired owns di = false := by
                            cases ho : t₀.hasOwnedUnfired owns di with
                            | false => rfl
                            | true =>
                              have hall := List.all_eq_true.mpr (MultiPartitionSafe.all_owned_of_filter_le_one
                                hmatch.2 hsafe.1 (by omega) how ho)
                              exact absurd hall hall_i
                          have hnil := (BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                            owns hmatch.2 hcons.2.2.2 hownf).1
                          rw [hnil, List.map_nil] at hnp; cases hnp
                        · have hcf : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false := Bool.eq_false_iff.mpr hcs
                          simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                            hall_i, hcf, Bool.false_and, Bool.or_self, BackKeyTree.flatten]
                          exact hnp
                simp only [BackTree.ownedBypasses, BackTree.rawOwnedBypasses,
                  List.mem_append, List.mem_filter] at hb
                rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact lift_sc (List.mem_append_left _ h1)
                · exact lift_sc (List.mem_append_right _ h2)
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem lift_postWrap_cover {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF}
    {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pOld pNew : List (BackSlotKey × SymTy)} {pOver pInt : List BackSlotKey}
    {n_t : BackKeyTree} {j : Fin owners.length} {b0 : BypassSig}
    (hih : b0 ∈ t₀.bypassReqs ∨ b0.DoneAt m ∨
      ∃ i : Fin owners.length,
        b0 ∈ (t₀.partitionForChild owners[i] di).treeBypasses ∧
        SlotMapDisjoint m b0.doneKeys ∧
        (∀ k ∈ b0.doneKeys, k ∈ (t₀.partitionForChild owners[i] di).guardKeys) ∧
        (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst) ∧
        ((∀ k ∈ b0.guardKeys, k ∈ t₀.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
            q.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                  (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst))) :
    b0 ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).bypassReqs ∨ b0.DoneAt m ∨
    ∃ i : Fin owners.length,
      b0 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).treeBypasses ∧
      SlotMapDisjoint m b0.doneKeys ∧
      (∀ k ∈ b0.doneKeys,
        k ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys) ∧
      (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
        p.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
              ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
                (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst) ∧
      ((∀ k ∈ b0.guardKeys, k ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
          q.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
                ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
                  (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst)) := by
  rcases hih with h_orig | hdone | ⟨i, htree, hdisj, hkd, ⟨p, hp, hpm, hqp⟩, hdisj_ij⟩
  · exact Or.inl h_orig
  · exact Or.inr (Or.inl hdone)
  · have hd_pw : (BackDoneMask.postWrap false di).isDone = false := rfl
    have hown_cases : ∀ (k : BackSlotKey), k ∈ (t₀.partitionForChild owners[i] di).guardKeys →
        k ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys := by
      intro k hk
      by_cases hown : (t₀.unfiredLeaves di).all owners[i] = true <;>
        simp only [BackTree.partitionForChild, hd_pw, Bool.false_eq_true, ↓reduceIte,
          hown, BackTree.guardKeys, List.mem_append, List.append_nil]
      · exact Or.inl (Or.inl hk)
      · exact hk
    have lift_qp : ∀ k, k ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
          (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst →
        k ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
          ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
            (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst := by
      intro k hk
      rw [List.mem_append] at hk ⊢
      rcases hk with hg | hn
      · exact Or.inl (hown_cases k hg)
      · refine Or.inr ?_
        by_cases hown : (t₀.unfiredLeaves di).all owners[i] = true <;>
          simp only [BackKeyTree.partitionNeedForChild, hd_pw, Bool.false_eq_true, ↓reduceIte,
            hown, beq_self_eq_true, Bool.or_true, BackKeyTree.flatten, List.append_nil]
        · exact hn
        · exact hn
    have htree' : b0 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).treeBypasses := by
      by_cases hown : (t₀.unfiredLeaves di).all owners[i] = true <;>
        simp only [BackTree.partitionForChild, hd_pw, Bool.false_eq_true, ↓reduceIte,
          hown, BackTree.treeBypasses, List.mem_cons, List.append_nil]
      · exact Or.inr htree
      · exact htree
    refine Or.inr (Or.inr ⟨i, htree', hdisj, (fun k hk => hown_cases k (hkd k hk)), ⟨p, hp, hpm, lift_qp p.1 hqp⟩, ?_⟩)
    rcases hdisj_ij with hgt | ⟨hij, hq_all⟩
    · exact Or.inl fun k hk => by simp only [BackTree.guardKeys, List.mem_append]; exact Or.inl (Or.inl (hgt k hk))
    · exact Or.inr ⟨hij, fun q hq hqm => lift_qp q.1 (hq_all q hq hqm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_cover_bin_left {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dl dr : BackDoneMask} {t₁ t₂ : BackTree ctx GF} {doneR : Bool} {n₁ n₂ o₂ : BackKeyTree}
    {j : Fin owners.length} {b : BypassSig}
    (hmr : dr.Matches t₂ doneR) (hconsR : dr.ConsistentWith m t₂ n₂ o₂)
    (hsafeR : MultiPartitionSafe m owners dr t₂ n₂ o₂) (hpresR : dr.ScopedNeedPres t₂ n₂)
    (hunfR : dr.UnfiredIdleAt m t₂ n₂)
    (hih : b ∈ t₁.bypassReqs ∨ b.DoneAt m ∨
      ∃ i : Fin owners.length,
        b ∈ (t₁.partitionForChild owners[i] dl).treeBypasses ∧
        SlotMapDisjoint m b.doneKeys ∧
        (∀ k ∈ b.doneKeys, k ∈ (t₁.partitionForChild owners[i] dl).guardKeys) ∧
        (∃ p ∈ b.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ++
                (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst) ∧
        ((∀ k ∈ b.guardKeys, k ∈ t₁.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
            q.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ++
                  (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst))) :
    ((b ∈ t₁.bypassReqs ∧ t₂.ownedBypasses.contains b = false) ∨
      (b ∈ t₂.bypassReqs ∧ t₁.ownedBypasses.contains b = false)) ∨ b.DoneAt m ∨
    ∃ i : Fin owners.length,
      (b ∈ (t₁.partitionForChild owners[i] dl).treeBypasses ∨
       b ∈ (t₂.partitionForChild owners[i] dr).treeBypasses) ∧
      SlotMapDisjoint m b.doneKeys ∧
      (∀ k ∈ b.doneKeys,
        k ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
        k ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∧
      (∃ p ∈ b.idleInKeys, m p.1 = none ∧
        ((p.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
          p.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
         p.1 ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
         p.1 ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst)) ∧
      ((∀ k ∈ b.guardKeys, k ∈ t₁.guardKeys ∨ k ∈ t₂.guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
          ((q.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
            q.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
           q.1 ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
           q.1 ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst))) := by
  rcases hih with hb_orig | hdone | ⟨i, htree, hdisj, hkd, ⟨q, hq, hqm, hqp⟩, hdisj_ij⟩
  · by_cases hm2 : b ∈ t₂.ownedBypasses
    · rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hmr hconsR hsafeR hpresR hunfR b
          (List.mem_append_left _ hm2) with hdone | ⟨owns, how, htree2, hdisj, hkd2, q, hq, hqm, hqp2⟩
      · exact Or.inr (Or.inl hdone)
      · obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp how
        simp only [List.mem_append] at hqp2
        refine Or.inr (Or.inr ⟨⟨i, hlt⟩, Or.inr htree2, hdisj, (fun k hk => Or.inr (hkd2 k hk)),
          ⟨q, hq, hqm, hqp2.imp Or.inr Or.inr⟩,
          Or.inl fun k hk => Or.inr (BackTree.ownedBypassKeys_sub_guardKeys t₂ (List.mem_flatMap.mpr ⟨b, hm2, hk⟩))⟩)
    · exact Or.inl (Or.inl ⟨hb_orig, Bool.eq_false_iff.mpr fun h => hm2 (List.contains_iff_mem.mp h)⟩)
  · exact Or.inr (Or.inl hdone)
  · have lift_qp : ∀ k, k ∈ (t₁.partitionForChild owners[i] dl).guardKeys ++
          (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst →
        (k ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
          k ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
        k ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
        k ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst := fun k hk => by
      simp only [List.mem_append] at hk
      rcases hk with hg | hn
      · exact Or.inl (Or.inl hg)
      · exact Or.inr (Or.inl hn)
    refine Or.inr (Or.inr ⟨i, Or.inl htree, hdisj, (fun k hk => Or.inl (hkd k hk)),
      ⟨q, hq, hqm, lift_qp q.1 hqp⟩, ?_⟩)
    rcases hdisj_ij with hgt | ⟨hij, hq_all⟩
    · exact Or.inl fun k hk => Or.inl (hgt k hk)
    · exact Or.inr ⟨hij, fun q hq hqm => lift_qp q.1 (hq_all q hq hqm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_cover_bin_right {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {dl dr : BackDoneMask} {t₁ t₂ : BackTree ctx GF} {doneL : Bool} {n₁ n₂ o₁ : BackKeyTree}
    {j : Fin owners.length} {b : BypassSig}
    (hml : dl.Matches t₁ doneL) (hconsL : dl.ConsistentWith m t₁ n₁ o₁)
    (hsafeL : MultiPartitionSafe m owners dl t₁ n₁ o₁) (hpresL : dl.ScopedNeedPres t₁ n₁)
    (hunfL : dl.UnfiredIdleAt m t₁ n₁)
    (hih : b ∈ t₂.bypassReqs ∨ b.DoneAt m ∨
      ∃ i : Fin owners.length,
        b ∈ (t₂.partitionForChild owners[i] dr).treeBypasses ∧
        SlotMapDisjoint m b.doneKeys ∧
        (∀ k ∈ b.doneKeys, k ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∧
        (∃ p ∈ b.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys ++
                (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst) ∧
        ((∀ k ∈ b.guardKeys, k ∈ t₂.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
            q.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys ++
                  (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst))) :
    ((b ∈ t₁.bypassReqs ∧ t₂.ownedBypasses.contains b = false) ∨
      (b ∈ t₂.bypassReqs ∧ t₁.ownedBypasses.contains b = false)) ∨ b.DoneAt m ∨
    ∃ i : Fin owners.length,
      (b ∈ (t₁.partitionForChild owners[i] dl).treeBypasses ∨
       b ∈ (t₂.partitionForChild owners[i] dr).treeBypasses) ∧
      SlotMapDisjoint m b.doneKeys ∧
      (∀ k ∈ b.doneKeys,
        k ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
        k ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∧
      (∃ p ∈ b.idleInKeys, m p.1 = none ∧
        ((p.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
          p.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
         p.1 ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
         p.1 ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst)) ∧
      ((∀ k ∈ b.guardKeys, k ∈ t₁.guardKeys ∨ k ∈ t₂.guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
          ((q.1 ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
            q.1 ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
           q.1 ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
           q.1 ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst))) := by
  rcases hih with hb_orig | hdone | ⟨i, htree, hdisj, hkd, ⟨q, hq, hqm, hqp⟩, hdisj_ij⟩
  · by_cases hm1 : b ∈ t₁.ownedBypasses
    · rcases MultiPartitionSafe.ownedBypasses_or_raw_cover hml hconsL hsafeL hpresL hunfL b
          (List.mem_append_left _ hm1) with hdone | ⟨owns, how, htree1, hdisj, hkd1, q, hq, hqm, hqp1⟩
      · exact Or.inr (Or.inl hdone)
      · obtain ⟨i, hlt, rfl⟩ := List.mem_iff_getElem.mp how
        simp only [List.mem_append] at hqp1
        refine Or.inr (Or.inr ⟨⟨i, hlt⟩, Or.inl htree1, hdisj, (fun k hk => Or.inl (hkd1 k hk)),
          ⟨q, hq, hqm, hqp1.imp Or.inl Or.inl⟩,
          Or.inl fun k hk => Or.inl (BackTree.ownedBypassKeys_sub_guardKeys t₁ (List.mem_flatMap.mpr ⟨b, hm1, hk⟩))⟩)
    · exact Or.inl (Or.inr ⟨hb_orig, Bool.eq_false_iff.mpr fun h => hm1 (List.contains_iff_mem.mp h)⟩)
  · exact Or.inr (Or.inl hdone)
  · have lift_qp : ∀ k, k ∈ (t₂.partitionForChild owners[i] dr).guardKeys ++
          (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst →
        (k ∈ (t₁.partitionForChild owners[i] dl).guardKeys ∨
          k ∈ (t₂.partitionForChild owners[i] dr).guardKeys) ∨
        k ∈ (n₁.partitionNeedForChild owners[i] dl t₁).flatten.map Prod.fst ∨
        k ∈ (n₂.partitionNeedForChild owners[i] dr t₂).flatten.map Prod.fst := fun k hk => by
      simp only [List.mem_append] at hk
      rcases hk with hg | hn
      · exact Or.inl (Or.inr hg)
      · exact Or.inr (Or.inr hn)
    refine Or.inr (Or.inr ⟨i, Or.inr htree, hdisj, (fun k hk => Or.inr (hkd k hk)),
      ⟨q, hq, hqm, lift_qp q.1 hqp⟩, ?_⟩)
    rcases hdisj_ij with hgt | ⟨hij, hq_all⟩
    · exact Or.inl fun k hk => Or.inr (hgt k hk)
    · exact Or.inr ⟨hij, fun q hq hqm => lift_qp q.1 (hq_all q hq hqm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem lift_preWrap_cover {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pNew pOld : List (BackSlotKey × SymTy)} {pF pInt : List BackSlotKey}
    {preConv : Bool} {n_ext n_t o_t : BackKeyTree}
    {j : Fin owners.length} {b0 : BypassSig}
    (hmatch0 : di.Matches t₀ done0)
    (hcons0 : di.ConsistentWith m t₀ n_t o_t)
    (hpres0 : preConv = false → ∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten)
    (hih : b0 ∈ t₀.bypassReqs ∨ b0.DoneAt m ∨
      ∃ i : Fin owners.length,
        b0 ∈ (t₀.partitionForChild owners[i] di).treeBypasses ∧
        SlotMapDisjoint m b0.doneKeys ∧
        (∀ k ∈ b0.doneKeys, k ∈ (t₀.partitionForChild owners[i] di).guardKeys) ∧
        (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst) ∧
        ((∀ k ∈ b0.guardKeys, k ∈ t₀.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
            q.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                  (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst))) :
    b0 ∈ (BackTree.preWrap pre pNew pOld pF pInt t₀).bypassReqs ∨ b0.DoneAt m ∨
    ∃ i : Fin owners.length,
      b0 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).treeBypasses ∧
      SlotMapDisjoint m b0.doneKeys ∧
      (∀ k ∈ b0.doneKeys,
        k ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys) ∧
      (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
        p.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys ++
              ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owners[i] (.preWrap false di)
                (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst) ∧
      ((∀ k ∈ b0.guardKeys, k ∈ (BackTree.preWrap pre pNew pOld pF pInt t₀).guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
          q.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys ++
                ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owners[i] (.preWrap false di)
                  (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst)) := by
  have hd_pre : (BackDoneMask.preWrap false di).isDone = false := rfl
  rcases hih with h_orig | hdone | ⟨i, htree, hdisj, hkd, ⟨p, hp, hpm, hqp⟩, hdisj_ij⟩
  · exact Or.inl h_orig
  · exact Or.inr (Or.inl hdone)
  · have lift_guard : ∀ k ∈ (t₀.partitionForChild owners[i] di).guardKeys,
        k ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys := by
      intro k hk
      by_cases hown : (t₀.unfiredLeaves di).all owners[i] = true <;>
        simp only [BackTree.partitionForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
          hown, BackTree.guardKeys, List.mem_append, List.nil_append]
      · exact Or.inl (Or.inr hk)
      · exact hk
    have htree' : b0 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).treeBypasses := by
      unfold BackTree.partitionForChild
      by_cases hown : (t₀.unfiredLeaves di).all owners[i] = true
      · simp only [hd_pre, Bool.false_eq_true, ↓reduceIte, hown, BackTree.treeBypasses, List.mem_cons]
        exact Or.inr htree
      · simp only [hd_pre, Bool.false_eq_true, ↓reduceIte, hown, BackTree.treeBypasses, List.mem_append]
        exact Or.inr htree
    refine Or.inr (Or.inr ⟨i, htree', hdisj, (fun k hk => lift_guard k (hkd k hk)),
      ⟨p, hp, hpm, lift_preWrap_idle owners[i] hmatch0 hcons0 hpres0 hqp⟩, ?_⟩)
    rcases hdisj_ij with hgt | ⟨hij, hq_all⟩
    · exact Or.inl fun k hk => by simp only [BackTree.guardKeys, List.mem_append]; exact Or.inl (Or.inr (hgt k hk))
    · exact Or.inr ⟨hij, fun q hq hqm => lift_preWrap_idle owners[i] hmatch0 hcons0 hpres0 (hq_all q hq hqm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_cover_preWrap {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pNew pOld : List (BackSlotKey × SymTy)} {pF pInt : List BackSlotKey}
    {preConv co_p : Bool} {n_ext n_t o_ext_p o_t : BackKeyTree}
    {j : Fin owners.length} {b : BypassSig}
    (hmatch0 : di.Matches t₀ done0)
    (hcons : (BackDoneMask.preWrap false di).ConsistentWith m (.preWrap pre pNew pOld pF pInt t₀)
      (.preWrap preConv n_ext n_t) (.preWrap co_p o_ext_p o_t))
    (hsafe : MultiPartitionSafe m owners (.preWrap false di) (.preWrap pre pNew pOld pF pInt t₀)
      (.preWrap preConv n_ext n_t) (.preWrap co_p o_ext_p o_t))
    (hpres : (BackDoneMask.preWrap false di).ScopedNeedPres (.preWrap pre pNew pOld pF pInt t₀)
      (.preWrap preConv n_ext n_t))
    (hunf : (BackDoneMask.preWrap false di).UnfiredIdleAt m (.preWrap pre pNew pOld pF pInt t₀)
      (.preWrap preConv n_ext n_t))
    (hb : b ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[j] (.preWrap false di)).bypassReqs)
    (hih : ∀ b0 ∈ (t₀.partitionForChild owners[j] di).bypassReqs,
      b0 ∈ t₀.bypassReqs ∨ b0.DoneAt m ∨
      ∃ i : Fin owners.length,
        b0 ∈ (t₀.partitionForChild owners[i] di).treeBypasses ∧
        SlotMapDisjoint m b0.doneKeys ∧
        (∀ k ∈ b0.doneKeys, k ∈ (t₀.partitionForChild owners[i] di).guardKeys) ∧
        (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst) ∧
        ((∀ k ∈ b0.guardKeys, k ∈ t₀.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
            q.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                  (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst))) :
    b ∈ (BackTree.preWrap pre pNew pOld pF pInt t₀).bypassReqs ∨ b.DoneAt m ∨
    ∃ i : Fin owners.length,
      b ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).treeBypasses ∧
      SlotMapDisjoint m b.doneKeys ∧
      (∀ k ∈ b.doneKeys,
        k ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys) ∧
      (∃ p ∈ b.idleInKeys, m p.1 = none ∧
        p.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys ++
              ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owners[i] (.preWrap false di)
                (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst) ∧
      ((∀ k ∈ b.guardKeys, k ∈ (BackTree.preWrap pre pNew pOld pF pInt t₀).guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
          q.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys ++
                ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owners[i] (.preWrap false di)
                  (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst)) := by
  have hd_pre : (BackDoneMask.preWrap false di).isDone = false := rfl
  unfold BackDoneMask.ConsistentWith at hcons
  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hcons
  unfold MultiPartitionSafe at hsafe
  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hsafe
  unfold BackDoneMask.ScopedNeedPres at hpres
  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hpres
  unfold BackDoneMask.UnfiredIdleAt at hunf
  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hunf
  rcases hsafe with ⟨hs0, hpf_safe⟩
  unfold BackTree.partitionForChild at hb
  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hb
  by_cases hoj : (t₀.unfiredLeaves di).all owners[j] = true
  · simp only [hoj, ↓reduceIte, BackTree.bypassReqs] at hb
    exact lift_preWrap_cover hmatch0 hcons.2.2.2.2 hpres.1 (hih b hb)
  · simp only [hoj, Bool.false_eq_true, ↓reduceIte, BackTree.bypassReqs, List.mem_append,
      List.mem_filter, List.mem_singleton] at hb
    rcases hb with ⟨rfl, _⟩ | ⟨hb0, _⟩
    · cases preConv
      · by_cases hpf_ne : pF = []
        · exact Or.inr (Or.inl (BypassSig.doneAt_of_empty (by simp [preWrapBypassSig, hpf_ne]) rfl))
        · obtain ⟨_, hlen1⟩ := (hpf_safe rfl).2 hpf_ne
          have hpos : 0 < (owners.filter fun o => t₀.hasOwnedUnfired o di).length := by omega
          obtain ⟨owns, hmem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
          obtain ⟨how, hown_i⟩ := List.mem_filter.mp hmem
          obtain ⟨i, hlt, hieq⟩ := List.mem_iff_getElem.mp how
          have hall_i : (t₀.unfiredLeaves di).all owners[i] = true := List.all_eq_true.mpr
            (MultiPartitionSafe.all_owned_of_filter_le_one hmatch0 hs0 (by omega)
              (List.getElem_mem _) (hieq ▸ hown_i))
          have hij : (⟨i, hlt⟩ : Fin owners.length) ≠ j := fun heq => by cases heq; exact hoj hall_i
          have hnt_eq := BackKeyTree.partitionNeedForChild_of_all_owned
            owners[i] hmatch0 hcons.2.2.2.2 (.inl rfl) hall_i
          have hq_in : ∀ q ∈ pNew,
              q.1 ∈ ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owners[i] (.preWrap false di)).guardKeys ++
                    ((BackKeyTree.preWrap false n_ext n_t).partitionNeedForChild owners[i] (.preWrap false di)
                      (.preWrap pre pNew pOld pF pInt t₀)).flatten.map Prod.fst := fun q hq => by
            simp only [BackKeyTree.partitionNeedForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
              hall_i, hnt_eq, BackKeyTree.flatten, List.mem_append]
            refine Or.inr (List.mem_map.mpr ⟨q, ?_, rfl⟩)
            split
            · rename_i heqb
              have heq := beq_iff_eq.mp (by simpa only [Bool.false_or] using heqb)
              exact heq ▸ (hcons.2.2.1 rfl).2.2.2.2 q hq
            · exact (hcons.2.2.1 rfl).2.2.2.2 q hq
          rcases hunf.1 rfl with hpf_em | ⟨p, hp, hpm⟩
          · exact absurd hpf_em hpf_ne
          · refine Or.inr (Or.inr ⟨⟨i, hlt⟩, ?_, (by simpa [BypassSig.doneKeys, preWrapBypassSig] using (hcons.2.2.1 rfl).1),
              (fun k hk => ?_), ⟨p, hp, hpm, hq_in p hp⟩, Or.inr ⟨hij, fun q hq _ => hq_in q hq⟩⟩)
            · simp [BackTree.partitionForChild, hd_pre, Fin.getElem_fin, hall_i, BackTree.treeBypasses]
            · simp only [BackTree.partitionForChild, hd_pre, Bool.false_eq_true, ↓reduceIte,
                Fin.getElem_fin, hall_i, BackTree.guardKeys, List.mem_append]
              exact Or.inl (Or.inl (by simpa [BypassSig.doneKeys, preWrapBypassSig] using hk))
      · exact Or.inr (Or.inl ⟨by simpa [preWrapBypassSig] using (hcons.2.2.2.1 rfl).2, fun _ hp => by cases hp⟩)
    · exact lift_preWrap_cover hmatch0 hcons.2.2.2.2 hpres.1 (hih b hb0)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_cover_postWrap {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {pOld pNew : List (BackSlotKey × SymTy)} {pOver pInt : List BackSlotKey}
    {postConv : Bool} {o_next n_t o_t : BackKeyTree}
    {j : Fin owners.length} {b : BypassSig}
    (hmatch0 : di.Matches t₀ done0)
    (hcons : (BackDoneMask.postWrap false di).ConsistentWith m (.postWrap t₀ post pOld pNew pOver pInt)
      (.postWrap false n_t n_t) (.postWrap postConv o_next o_t))
    (hsafe : MultiPartitionSafe m owners (.postWrap false di) (.postWrap t₀ post pOld pNew pOver pInt)
      (.postWrap false n_t n_t) (.postWrap postConv o_next o_t))
    (hb : b ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[j] (.postWrap false di)).bypassReqs)
    (hih : ∀ b0 ∈ (t₀.partitionForChild owners[j] di).bypassReqs,
      b0 ∈ t₀.bypassReqs ∨ b0.DoneAt m ∨
      ∃ i : Fin owners.length,
        b0 ∈ (t₀.partitionForChild owners[i] di).treeBypasses ∧
        SlotMapDisjoint m b0.doneKeys ∧
        (∀ k ∈ b0.doneKeys, k ∈ (t₀.partitionForChild owners[i] di).guardKeys) ∧
        (∃ p ∈ b0.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst) ∧
        ((∀ k ∈ b0.guardKeys, k ∈ t₀.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b0.idleInKeys, m q.1 = none →
            q.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                  (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst))) :
    b ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).bypassReqs ∨ b.DoneAt m ∨
    ∃ i : Fin owners.length,
      b ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).treeBypasses ∧
      SlotMapDisjoint m b.doneKeys ∧
      (∀ k ∈ b.doneKeys,
        k ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys) ∧
      (∃ p ∈ b.idleInKeys, m p.1 = none ∧
        p.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
              ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
                (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst) ∧
      ((∀ k ∈ b.guardKeys, k ∈ (BackTree.postWrap t₀ post pOld pNew pOver pInt).guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
          q.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
                ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
                  (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst)) := by
  have hd_pw : (BackDoneMask.postWrap false di).isDone = false := rfl
  unfold BackDoneMask.ConsistentWith at hcons
  simp only [hd_pw, Bool.false_eq_true, ↓reduceIte] at hcons
  unfold MultiPartitionSafe at hsafe
  simp only [hd_pw, Bool.false_eq_true, ↓reduceIte] at hsafe
  rcases hsafe with ⟨hs0, hpf_safe, _⟩
  unfold BackTree.partitionForChild at hb
  simp only [hd_pw, Bool.false_eq_true, ↓reduceIte] at hb
  by_cases hoj : (t₀.unfiredLeaves di).all owners[j] = true
  · simp only [hoj, ↓reduceIte, BackTree.bypassReqs] at hb
    exact lift_postWrap_cover (post := post) (pOld := pOld) (pNew := pNew) (pOver := pOver) (pInt := pInt)
      (hih b hb)
  · simp only [hoj, Bool.false_eq_true, ↓reduceIte, BackTree.bypassReqs, List.mem_append,
      List.mem_filter, List.mem_singleton] at hb
    rcases hb with ⟨hb0, _⟩ | ⟨rfl, _⟩
    · exact lift_postWrap_cover (post := post) (pOld := pOld) (pNew := pNew) (pOver := pOver) (pInt := pInt)
        (hih b hb0)
    · cases postConv
      · by_cases hpold_ne : pOld = []
        · have hpnew_nil : pNew = [] := by
            cases hp_n : pNew with
            | nil => rfl
            | cons a tl => exact False.elim ((hcons.2.1 (hp_n ▸ List.cons_ne_nil a tl)) hpold_ne)
          have hpover_nil : pOver = [] := (hpf_safe rfl).2.2.1 hpold_ne
          exact Or.inr (Or.inl (BypassSig.doneAt_of_empty
            (by simp [postWrapBypassSig, hpover_nil, hpnew_nil])
            (by simp [postWrapBypassSig, hpover_nil])))
        · have hlen := (hpf_safe rfl).2.1 hpold_ne
          have hpos : 0 < (owners.filter fun o => t₀.hasOwnedUnfired o di).length := by omega
          obtain ⟨owns, hmem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
          obtain ⟨how, hown_i⟩ := List.mem_filter.mp hmem
          obtain ⟨i, hlt, hieq⟩ := List.mem_iff_getElem.mp how
          have hall_i : (t₀.unfiredLeaves di).all owners[i] = true := List.all_eq_true.mpr
            (MultiPartitionSafe.all_owned_of_filter_le_one hmatch0 hs0 (by omega)
              (List.getElem_mem _) (hieq ▸ hown_i))
          have hij : (⟨i, hlt⟩ : Fin owners.length) ≠ j := fun heq => by cases heq; exact hoj hall_i
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil pOld hpold_ne
          have hpm : m p.1 = none := (hcons.2.2.1 rfl).1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hq_in : ∀ q ∈ pOld,
              q.1 ∈ ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owners[i] (.postWrap false di)).guardKeys ++
                    ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owners[i] (.postWrap false di)
                      (.postWrap t₀ post pOld pNew pOver pInt)).flatten.map Prod.fst := fun q hq => by
            simp only [BackTree.partitionForChild, hd_pw, Bool.false_eq_true, ↓reduceIte,
              hall_i, BackTree.guardKeys, List.mem_append]
            exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
          refine Or.inr (Or.inr ⟨⟨i, hlt⟩, ?_, (fun k hk => ?_), (fun k hk => ?_), ⟨p, hp, hpm, hq_in p hp⟩,
            Or.inr ⟨hij, fun q hq _ => hq_in q hq⟩⟩)
          · simp [BackTree.partitionForChild, hd_pw, Fin.getElem_fin, hall_i, BackTree.treeBypasses]
          · simp only [BypassSig.doneKeys, postWrapBypassSig, List.mem_append] at hk
            rcases hk with hnew | hold
            · split at hnew
              · exact (hcons.2.2.1 rfl).2.1 k (by simp only [‹pOver.isEmpty = true›, ↓reduceIte]; exact hnew)
              · cases hnew
            · split at hold
              · cases hold
              · exact (hcons.2.2.1 rfl).1 k hold
          · simp only [BackTree.partitionForChild, hd_pw, Bool.false_eq_true, ↓reduceIte,
              Fin.getElem_fin, hall_i, BackTree.guardKeys, List.mem_append]
            simp only [BypassSig.doneKeys, postWrapBypassSig, List.mem_append] at hk
            rcases hk with hnew | hold
            · split at hnew
              · rename_i heq
                exact Or.inr (by simp only [heq, ↓reduceIte]; exact hnew)
              · cases hnew
            · split at hold
              · cases hold
              · exact Or.inl (Or.inr hold)
      · refine Or.inr (Or.inl ?_)
        rcases (hcons.2.2.2.1 rfl).2 with ⟨hemp, hfired⟩ | ⟨hne_ov, _, hov⟩
        · exact ⟨by simpa [postWrapBypassSig, hemp] using hfired,
            fun _ hp => by simp [postWrapBypassSig, hemp] at hp⟩
        · have hnef : pOver.isEmpty = false := by
            cases pOver with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
          exact ⟨fun _ hk => by simp [postWrapBypassSig, hnef] at hk,
            fun p hp => by simp [postWrapBypassSig, hnef] at hp; exact hov p hp⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bypassReqs_cover_scopedPreWrap {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)}
    {di : BackDoneMask} {t₀ : BackTree ctx GF} {done0 : Bool}
    {pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    {cs : List (BackSlotKey × SymTy × SymTy)}
    {n_ext n_t o_t : BackKeyTree}
    {j : Fin owners.length} {b : BypassSig}
    (hmatch0 : di.Matches t₀ done0)
    (hcons₀ : di.ConsistentWith m t₀ n_t o_t)
    (hsafe : MultiPartitionSafe m owners (.scopedPreWrap false di) (.scopedPreWrap pre cs t₀)
      (.scopedPreWrap n_ext n_t) (.scopedPreWrap n_ext o_t))
    (hpres : (BackDoneMask.scopedPreWrap false di).ScopedNeedPres (.scopedPreWrap pre cs t₀)
      (.scopedPreWrap n_ext n_t))
    (hih : b ∈ t₀.bypassReqs ∨ b.DoneAt m ∨
      ∃ i : Fin owners.length,
        b ∈ (t₀.partitionForChild owners[i] di).treeBypasses ∧
        SlotMapDisjoint m b.doneKeys ∧
        (∀ k ∈ b.doneKeys, k ∈ (t₀.partitionForChild owners[i] di).guardKeys) ∧
        (∃ p ∈ b.idleInKeys, m p.1 = none ∧
          p.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst) ∧
        ((∀ k ∈ b.guardKeys, k ∈ t₀.guardKeys) ∨
          (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
            q.1 ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
                  (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst))) :
    b ∈ (BackTree.scopedPreWrap pre cs t₀).bypassReqs ∨ b.DoneAt m ∨
    ∃ i : Fin owners.length,
      b ∈ ((BackTree.scopedPreWrap pre cs t₀).partitionForChild owners[i] (.scopedPreWrap false di)).treeBypasses ∧
      SlotMapDisjoint m b.doneKeys ∧
      (∀ k ∈ b.doneKeys,
        k ∈ ((BackTree.scopedPreWrap pre cs t₀).partitionForChild owners[i] (.scopedPreWrap false di)).guardKeys) ∧
      (∃ p ∈ b.idleInKeys, m p.1 = none ∧
        p.1 ∈ ((BackTree.scopedPreWrap pre cs t₀).partitionForChild owners[i] (.scopedPreWrap false di)).guardKeys ++
              ((BackKeyTree.scopedPreWrap n_ext n_t).partitionNeedForChild owners[i] (.scopedPreWrap false di)
                (.scopedPreWrap pre cs t₀)).flatten.map Prod.fst) ∧
      ((∀ k ∈ b.guardKeys, k ∈ (BackTree.scopedPreWrap pre cs t₀).guardKeys) ∨
        (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
          q.1 ∈ ((BackTree.scopedPreWrap pre cs t₀).partitionForChild owners[i] (.scopedPreWrap false di)).guardKeys ++
                ((BackKeyTree.scopedPreWrap n_ext n_t).partitionNeedForChild owners[i] (.scopedPreWrap false di)
                  (.scopedPreWrap pre cs t₀)).flatten.map Prod.fst)) := by
  have hd_sc : (BackDoneMask.scopedPreWrap false di).isDone = false := rfl
  unfold MultiPartitionSafe at hsafe
  simp only [hd_sc, Bool.false_eq_true, ↓reduceIte] at hsafe
  unfold BackDoneMask.ScopedNeedPres at hpres
  simp only [hd_sc, Bool.false_eq_true, ↓reduceIte] at hpres
  rcases hsafe with ⟨hs0, hcs_safe, _⟩
  simp only [BackTree.bypassReqs]
  rcases hih with h_orig | hdone | ⟨i, htree, hdisj, hkd, ⟨p, hp, hpm, hqp⟩, hdisj_ij⟩
  · exact Or.inl h_orig
  · exact Or.inr (Or.inl hdone)
  · have lift_qp : ∀ k, k ∈ (t₀.partitionForChild owners[i] di).guardKeys ++
          (n_t.partitionNeedForChild owners[i] di t₀).flatten.map Prod.fst →
        k ∈ ((BackTree.scopedPreWrap pre cs t₀).partitionForChild owners[i] (.scopedPreWrap false di)).guardKeys ++
              ((BackKeyTree.scopedPreWrap n_ext n_t).partitionNeedForChild owners[i] (.scopedPreWrap false di)
                (.scopedPreWrap pre cs t₀)).flatten.map Prod.fst := by
      intro k hk
      simp only [BackTree.partitionForChild, hd_sc, Bool.false_eq_true, ↓reduceIte,
        BackTree.guardKeys, List.mem_append] at hk ⊢
      rcases hk with hg | hn
      · exact Or.inl hg
      · refine Or.inr ?_
        by_cases hall_i : (t₀.unfiredLeaves di).all owners[i] = true
        · have hnt_eq := BackKeyTree.partitionNeedForChild_of_all_owned
            owners[i] hmatch0 hcons₀ (.inl rfl) hall_i
          rw [hnt_eq, List.mem_map] at hn
          rcases hn with ⟨q, hq, hqk⟩
          obtain ⟨r, hr, hrq⟩ := hpres.1 q hq
          simp only [BackKeyTree.partitionNeedForChild, hd_sc, Bool.false_eq_true, ↓reduceIte,
            hall_i, Bool.true_or, BackKeyTree.flatten, List.mem_map]
          exact ⟨r, hr, hrq.trans hqk⟩
        · by_cases hcs : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true
          · rcases List.any_eq_true.mp hcs with ⟨c, hc, hcm⟩
            have hlen := hcs_safe ⟨c, hc, List.contains_iff_mem.mp hcm⟩
            have hownf : t₀.hasOwnedUnfired owners[i] di = false := by
              cases ho : t₀.hasOwnedUnfired owners[i] di with
              | false => rfl
              | true =>
                have hall := List.all_eq_true.mpr (MultiPartitionSafe.all_owned_of_filter_le_one
                  hmatch0 hs0 (by omega) (List.getElem_mem _) ho)
                exact absurd hall hall_i
            have hnil := (BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
              owners[i] hmatch0 hcons₀ hownf).1
            rw [hnil, List.map_nil] at hn; cases hn
          · have hcf : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false :=
              Bool.eq_false_iff.mpr hcs
            simp only [BackKeyTree.partitionNeedForChild, hd_sc, Bool.false_eq_true, ↓reduceIte,
              hall_i, hcf, Bool.false_and, Bool.or_self, BackKeyTree.flatten]
            exact hn
    refine Or.inr (Or.inr ⟨i, ?_, hdisj, (fun k hk => ?_), ⟨p, hp, hpm, lift_qp p.1 hqp⟩, ?_⟩)
    · simpa only [BackTree.partitionForChild, hd_sc, Bool.false_eq_true, ↓reduceIte,
        BackTree.treeBypasses] using htree
    · simpa only [BackTree.partitionForChild, hd_sc, Bool.false_eq_true, ↓reduceIte,
        BackTree.guardKeys] using hkd k hk
    · rcases hdisj_ij with hgt | ⟨hij, hq_all⟩
      · exact Or.inl fun k hk => by simpa only [BackTree.guardKeys] using hgt k hk
      · exact Or.inr ⟨hij, fun q hq hqm => lift_qp q.1 (hq_all q hq hqm)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Every `b` in child `j`'s partitioned `bypassReqs` is already in `t.bypassReqs`,
    already `b.DoneAt m`, or owned by some child `i` whose `treeBypasses` contain `b`,
    whose `guardKeys` cover `b.doneKeys` (with `SlotMapDisjoint m b.doneKeys`), and whose
    `guardKeys ++ need_i.flatten.map Prod.fst` cover an idle trigger `p ∈ b.idleInKeys` (`m p.1 = none`). -/
theorem MultiPartitionSafe.bypassReqs_cover_reserved {ctx : PolyTyCtx Eff krate fd}
    {m : SlotValMap ctx} {owners : List (BackLeaf ctx GF → Bool)} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm t need unemOut →
      dm.ScopedNeedPres t need →
      dm.UnfiredIdleAt m t need →
      ∀ (j : Fin owners.length) (b : BypassSig),
        b ∈ (t.partitionForChild owners[j] dm).bypassReqs →
        b ∈ t.bypassReqs ∨ b.DoneAt m ∨
        ∃ i : Fin owners.length,
          b ∈ (t.partitionForChild owners[i] dm).treeBypasses ∧
          SlotMapDisjoint m b.doneKeys ∧
          (∀ k ∈ b.doneKeys, k ∈ (t.partitionForChild owners[i] dm).guardKeys) ∧
          (∃ p ∈ b.idleInKeys, m p.1 = none ∧
            p.1 ∈ (t.partitionForChild owners[i] dm).guardKeys ++
                  (need.partitionNeedForChild owners[i] dm t).flatten.map Prod.fst) ∧
          ((∀ k ∈ b.guardKeys, k ∈ t.guardKeys) ∨
            (i ≠ j ∧ ∀ q ∈ b.idleInKeys, m q.1 = none →
              q.1 ∈ (t.partitionForChild owners[i] dm).guardKeys ++
                    (need.partitionNeedForChild owners[i] dm t).flatten.map Prod.fst))
  | dm, t, done, need, unemOut, hmatch, hcons, hsafe, hpres, hunf, j, b, hb => by
    by_cases hd : dm.isDone = true
    · unfold BackTree.partitionForChild at hb
      simp only [hd, ↓reduceIte] at hb; exact Or.inl hb
    · cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf u =>
            unfold BackTree.partitionForChild at hb
            unfold MultiPartitionSafe at hsafe
            unfold BackDoneMask.ConsistentWith at hcons
            unfold BackDoneMask.UnfiredIdleAt at hunf
            simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb hsafe hcons hunf
            by_cases hoj : owners[j] u = true
            · simp [hoj, BackTree.bypassReqs] at hb
            · simp only [hoj, Bool.false_eq_true, ↓reduceIte, BackTree.bypassReqs,
                List.mem_singleton] at hb
              subst hb
              have hpos : 0 < (owners.filter fun p => p u).length := by omega
              obtain ⟨p, hp_filt⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
              obtain ⟨hp_mem, hpu⟩ := List.mem_filter.mp hp_filt
              obtain ⟨i, hlt, hieq⟩ := List.mem_iff_getElem.mp hp_mem
              have hij : (⟨i, hlt⟩ : Fin owners.length) ≠ j := fun heq => by
                cases heq; rw [← hieq] at hpu; exact hoj hpu
              have hq_in : ∀ q' ∈ u.inKeys,
                  q'.1 ∈ ((BackTree.leaf u).partitionForChild owners[i] (.leaf false)).guardKeys ++
                        (need.partitionNeedForChild owners[i] (.leaf false) (.leaf u)).flatten.map Prod.fst :=
                fun q' hq' => by
                  simp only [BackKeyTree.partitionNeedForChild, BackDoneMask.isDone, Bool.false_eq_true,
                    ↓reduceIte, hieq, hpu, hcons.2.1, BackKeyTree.flatten, List.mem_append]
                  exact Or.inr (List.mem_map.mpr ⟨q', hq', rfl⟩)
              rcases hunf with hfs | ⟨q, hq, hqm⟩
              · exact Or.inr (Or.inl (BypassSig.doneAt_of_empty (by simp [hfs]) rfl))
              · refine Or.inr (Or.inr ⟨⟨i, hlt⟩, ?_, (by simpa [BypassSig.doneKeys] using hcons.1), (fun k hk => ?_),
                  ⟨q, hq, hqm, hq_in q hq⟩, Or.inr ⟨hij, fun q' hq' _ => hq_in q' hq'⟩⟩)
                · simp [BackTree.partitionForChild, BackDoneMask.isDone, hieq, hpu, BackTree.treeBypasses]
                · simp only [BackTree.partitionForChild, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte,
                    Fin.getElem_fin, hieq, hpu, BackTree.guardKeys]
                  simpa [BypassSig.doneKeys] using hk
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | bypass d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | bypass _ _ _ =>
            unfold BackTree.partitionForChild at hb
            simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hb
            exact Or.inl hb
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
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
                have hd_c : (BackDoneMask.compose false dl dr).isDone = false := rfl
                unfold BackTree.partitionForChild at hb
                unfold MultiPartitionSafe at hsafe
                unfold BackDoneMask.ConsistentWith at hcons
                unfold BackDoneMask.ScopedNeedPres at hpres
                unfold BackDoneMask.UnfiredIdleAt at hunf
                simp only [hd_c, Bool.false_eq_true, ↓reduceIte] at hb hsafe hcons hpres hunf
                obtain ⟨hml, hmr⟩ := hmatch.2
                simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb
                simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
                  hd_c, Bool.false_eq_true, ↓reduceIte, BackTree.treeBypasses, BackTree.guardKeys,
                  BackTree.bypassReqs, BackKeyTree.flatten, List.mem_append, List.mem_filter,
                  Bool.not_eq_true', List.map_append]
                rcases hb with ⟨hb1, _hnot2⟩ | ⟨hb2, _hnot1⟩
                · exact bypassReqs_cover_bin_left hmr hcons.2 hsafe.2.1 hpres.2 hunf.2
                    (MultiPartitionSafe.bypassReqs_cover_reserved hml hcons.1 hsafe.1 hpres.1 hunf.1 j b hb1)
                · exact bypassReqs_cover_bin_right hml hcons.1 hsafe.1 hpres.1 hunf.1
                    (MultiPartitionSafe.bypassReqs_cover_reserved hmr hcons.2 hsafe.2.1 hpres.2 hunf.2 j b hb2)
              | _ =>
                unfold BackDoneMask.ConsistentWith at hcons
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
            | _ =>
              unfold BackDoneMask.ConsistentWith at hcons
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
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
                have hd_s : (BackDoneMask.seq false dl dr).isDone = false := rfl
                unfold BackTree.partitionForChild at hb
                unfold MultiPartitionSafe at hsafe
                unfold BackDoneMask.ConsistentWith at hcons
                unfold BackDoneMask.ScopedNeedPres at hpres
                unfold BackDoneMask.UnfiredIdleAt at hunf
                simp only [hd_s, Bool.false_eq_true, ↓reduceIte] at hb hsafe hcons hpres hunf
                obtain ⟨hml, hmr⟩ := hmatch.2
                simp only [BackTree.bypassReqs, List.mem_append, List.mem_filter, Bool.not_eq_true'] at hb
                simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
                  hd_s, Bool.false_eq_true, ↓reduceIte, BackTree.treeBypasses, BackTree.guardKeys,
                  BackTree.bypassReqs, BackKeyTree.flatten, List.mem_append, List.mem_filter,
                  Bool.not_eq_true', List.map_append]
                rcases hb with ⟨hb1, _hnot2⟩ | ⟨hb2, _hnot1⟩
                · exact bypassReqs_cover_bin_left hmr hcons.2 hsafe.2.1 hpres.2 hunf.2
                    (MultiPartitionSafe.bypassReqs_cover_reserved hml hcons.1 hsafe.1 hpres.1 hunf.1 j b hb1)
                · exact bypassReqs_cover_bin_right hml hcons.1 hsafe.1 hpres.1 hunf.1
                    (MultiPartitionSafe.bypassReqs_cover_reserved hmr hcons.2 hsafe.2.1 hpres.2 hunf.2 j b hb2)
              | _ =>
                unfold BackDoneMask.ConsistentWith at hcons
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
            | _ =>
              unfold BackDoneMask.ConsistentWith at hcons
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap pre pNew pOld pF pInt t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap co_p o_ext_p o_t =>
                have hd_pre : (BackDoneMask.preWrap false di).isDone = false := rfl
                unfold BackDoneMask.ScopedNeedPres at hpres
                simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hpres
                exact bypassReqs_cover_preWrap hmatch.2 hcons hsafe hpres hunf hb fun b0 hb0 => by
                  unfold BackDoneMask.ConsistentWith at hcons
                  unfold MultiPartitionSafe at hsafe
                  unfold BackDoneMask.UnfiredIdleAt at hunf
                  simp only [hd_pre, Bool.false_eq_true, ↓reduceIte] at hcons hsafe hunf
                  exact MultiPartitionSafe.bypassReqs_cover_reserved hmatch.2 hcons.2.2.2.2 hsafe.1 hpres.2 hunf.2 j b0 hb0
              | _ =>
                unfold BackDoneMask.ConsistentWith at hcons
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
            | _ =>
              unfold BackDoneMask.ConsistentWith at hcons
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            cases need with
            | postWrap cn_p n_ext_p n_t =>
              cases unemOut with
              | postWrap postConv o_next o_t =>
                have hd_pw : (BackDoneMask.postWrap false di).isDone = false := rfl
                unfold BackDoneMask.ScopedNeedPres at hpres
                simp only [hd_pw, Bool.false_eq_true, ↓reduceIte] at hpres
                rcases hpres with ⟨⟨rfl, rfl⟩, hpres0⟩
                exact bypassReqs_cover_postWrap (o_next := o_next) hmatch.2 hcons hsafe hb fun b0 hb0 => by
                  unfold BackDoneMask.ConsistentWith at hcons
                  unfold MultiPartitionSafe at hsafe
                  unfold BackDoneMask.UnfiredIdleAt at hunf
                  simp only [hd_pw, Bool.false_eq_true, ↓reduceIte] at hcons hsafe hunf
                  exact MultiPartitionSafe.bypassReqs_cover_reserved hmatch.2 hcons.2.2.2.2 hsafe.1 hpres0 hunf j b0 hb0
              | _ =>
                unfold BackDoneMask.ConsistentWith at hcons
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
            | _ =>
              unfold BackDoneMask.ConsistentWith at hcons
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap pre cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap _ o_t =>
                have hd_sc : (BackDoneMask.scopedPreWrap false di).isDone = false := rfl
                unfold BackDoneMask.ConsistentWith at hcons
                unfold MultiPartitionSafe at hsafe
                unfold BackDoneMask.ScopedNeedPres at hpres
                unfold BackDoneMask.UnfiredIdleAt at hunf
                simp only [hd_sc, Bool.false_eq_true, ↓reduceIte] at hcons hsafe hpres hunf
                exact bypassReqs_cover_scopedPreWrap hmatch.2 hcons.2.2.2 hsafe hpres
                  (MultiPartitionSafe.bypassReqs_cover_reserved hmatch.2 hcons.2.2.2 hsafe.1 hpres.2 hunf j b hb)
              | _ =>
                unfold BackDoneMask.ConsistentWith at hcons
                simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
            | _ =>
              unfold BackDoneMask.ConsistentWith at hcons
              simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
          | _ => exact absurd hmatch.2 (by cases hmatch.2)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem bigSepL_mono_mem_part {α : Type} (Φ Ψ : α → IProp GF) :
    ∀ xs : List α, (∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) →
      ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x)
  | [], _ => .rfl
  | x :: xs, h =>
    (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Φ)).1.trans
      ((BI.sep_mono (h x (.head _)) (bigSepL_mono_mem_part Φ Ψ xs fun y hy => h y (.tail _ hy))).trans
        (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ => Ψ)).2)

omit [LLBCBaseGS GF] in
private theorem bigSepL_of_dup {α : Type} (P : IProp GF)
    (hdup : P ⊢@{IProp GF} P ∗ P) :
    ∀ (xs : List α), P ⊢@{IProp GF} ([∗list] _x ∈ xs, P)
  | [] => by
    iintro _Hp
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | _ :: xs => by
    iintro Hp
    icases hdup $$ Hp with ⟨Hp1, Hp2⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hp1]; · iexact Hp1
    iapply (bigSepL_of_dup P hdup xs); iexact Hp2

omit [LLBCBaseGS GF] in
private theorem bigSepL_zip_sep {α : Type} (Φ Ψ : α → IProp GF) :
    ∀ xs : List α,
      (([∗list] x ∈ xs, Φ x) ∗ ([∗list] x ∈ xs, Ψ x)) ⊢@{IProp GF}
        ([∗list] x ∈ xs, Φ x ∗ Ψ x)
  | [] => by
    iintro ⟨_, _⟩
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | x :: xs => by
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨H1a, H1b⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨H2a, H2b⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [H1a H2a]; · iframe H1a H2a
    iapply (bigSepL_zip_sep Φ Ψ xs); iframe H1b H2b

private theorem filter_eq_nil_of_length_zero {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter p).length = 0 → ∀ x ∈ xs, p x = false
  | [], _, _, hx => by cases hx
  | x :: xs, hl, y, hy => by
    simp only [List.filter_cons] at hl
    by_cases hpx : p x = true
    · simp [hpx] at hl
    · have hpf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hl
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hpf
      · exact filter_eq_nil_of_length_zero p xs hl y hys

private theorem bigSepL_partition_leaf (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (need unemOut : BackKeyTree) (hn : need = .leaf u.inKeys) (ho : unemOut = .leaf u.outKeys)
    (hdisj : SlotMapDisjoint m u.firedSet) :
    ∀ (owners : List (BackLeaf ctx GF → Bool)),
      (owners.filter fun p => p u).length = 1 →
      u.held ∗ LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
        [∗list] owns ∈ owners,
          BackTreeRun env ctx bridge L γt slotRes MSpecs m
            ((BackTree.leaf u).partitionForChild owns (.leaf false))
            (need.partitionNeedForChild owns (.leaf false) (.leaf u))
            (unemOut.partitionNeedForChild owns (.leaf false) (.leaf u)) false
  | [], hl => by simp at hl
  | owns :: rest, hl => by
    iintro ⟨Hheld, Hspec⟩
    icases (LeafReadySpec_unfold env ctx bridge L γt slotRes MSpecs u) $$ Hspec with
      ⟨#%hpure, Hwand⟩
    have Hmk : ⊢@{IProp GF}
        (∀ (m_in : SlotValMap ctx) (TermPost' : TerminationInfo → IProp GF)
           (F : List BackSlotKey) (Ψ_leaf : SlotValMap ctx → IProp GF),
          ⌜SlotMapDisjoint m_in u.firedSet ∧ SlotMapDisjoint m_in F ∧
            (∀ k ∈ F, k ∉ u.writtenKeys) ∧ SlotMapHasKeys m_in u.inKeys⌝ -∗
          u.held -∗ NaPool γt (↑unsyncN) -∗
          WireSlotBag env ctx bridge L γt slotRes u.inKeys m_in -∗
          _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u.fn m_in) Ψ_leaf -∗
          |={⊤}=> ∃ m_out : SlotValMap ctx,
            ⌜SlotMapExtends m_in m_out ∧ SlotMapAllFired m_out u.firedSet ∧ SlotMapDisjoint m_out F⌝ ∗
            NaPool γt (↑unsyncN) ∗ u.post ∗
            WireSlotBag env ctx bridge L γt slotRes u.outKeys m_out ∗ Ψ_leaf m_out) -∗
        LeafReadySpec env ctx bridge L γt slotRes MSpecs u := by
      iintro Hw
      unfold LeafReadySpec
      isplitr; · ipureintro; exact hpure
      iexact Hw
    by_cases hown : owns u = true
    · simp only [List.filter_cons, hown, ↓reduceIte, List.length_cons] at hl
      have hl0 : (rest.filter fun p => p u).length = 0 := by omega
      have hrest := filter_eq_nil_of_length_zero (fun p => p u) rest hl0
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hheld Hwand]
      · simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
          BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte, hown]
        iapply (BackTreeRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m u need unemOut)
        isplitr; · ipureintro; exact ⟨hn, ho, hdisj⟩
        isplitl [Hheld]; · iexact Hheld
        iapply Hmk; iexact Hwand
      · have hby : ⊢@{IProp GF}
            BackTreeRun env ctx bridge L γt slotRes MSpecs m
              (.bypass u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } [])
              (.leaf []) (.leaf []) false := by
          iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m
            u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } [] (.leaf []) (.leaf []) false)
          ipureintro
          exact ⟨rfl, rfl,
            (fun m₀ h => hpure.1 m₀ (SlotMapDisjoint.mono (fun _ => List.mem_append_left _) h.1) h.not_hasKeys),
            (fun m₀ h => hpure.2 m₀ h.1)⟩
        have hby_all : ⊢@{IProp GF} [∗list] _x ∈ rest,
            BackTreeRun env ctx bridge L γt slotRes MSpecs m
              (.bypass u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } [])
              (.leaf []) (.leaf []) false := by
          iapply (bigSepL_of_dup
            (BackTreeRun env ctx bridge L γt slotRes MSpecs m
              (.bypass u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } [])
              (.leaf []) (.leaf []) false)
            (by iintro H; isplitl [H]; · iexact H
                iapply hby)
            rest)
          iapply hby
        iapply (bigSepL_mono_mem_part _ _ rest fun p hp => by
          have hpf := hrest p hp
          simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
            BackDoneMask.isDone, hpf, Bool.false_eq_true, ↓reduceIte]
          exact .rfl)
        iapply hby_all
    · have hpf : owns u = false := Bool.eq_false_iff.mpr hown
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte] at hl
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl []
      · simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
          BackDoneMask.isDone, hpf, Bool.false_eq_true, ↓reduceIte]
        iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m
          u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } [] (.leaf []) (.leaf []) false)
        ipureintro
        exact ⟨rfl, rfl,
          (fun m₀ h => hpure.1 m₀ (SlotMapDisjoint.mono (fun _ => List.mem_append_left _) h.1) h.not_hasKeys),
          (fun m₀ h => hpure.2 m₀ h.1)⟩
      · iapply (bigSepL_partition_leaf m u need unemOut hn ho hdisj rest hl)
        isplitl [Hheld]; · iexact Hheld
        iapply Hmk; iexact Hwand

/-- Partition a mask-synchronized post-stripped `BackTreeMaskRun` (`dm.HasStrippedDonePosts t`) across
    `owners : List (BackLeaf ctx GF → Bool)` satisfying `MultiPartitionSafe m owners dm t need unemOut`,
    distributing `BackTreeRun` across every child while preserving `.fn`. -/
theorem BackTreeRun_partition_multiChild :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool)
      (dm : BackDoneMask) (owners : List (BackLeaf ctx GF → Bool)),
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm t need unemOut →
      dm.HasStrippedDonePosts t →
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        [∗list] owns ∈ owners,
          BackTreeRun env ctx bridge L γt slotRes MSpecs m
            (t.partitionForChild owns dm)
            (need.partitionNeedForChild owns dm t)
            (unemOut.partitionNeedForChild owns dm t) done
  | t, m, need, unemOut, done, dm, owners, hmatch, hcons, hsafe, hstrip => by
    cases hd_eq : done
    · have hdm_false : dm.isDone = false := hd_eq ▸ hmatch.isDone
      subst hd_eq
      cases t with
      | leaf u =>
        cases dm with
        | leaf d =>
          have hd_f : d = false := hdm_false; subst hd_f
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackTreeMaskRun
          refine (BackTreeRun_leaf_false env ctx bridge L γt slotRes MSpecs m u need unemOut).trans ?_
          iintro ⟨%⟨hn, ho, hdisj⟩, Hheld, Hspec⟩
          iapply (bigSepL_partition_leaf env ctx bridge L γt slotRes MSpecs m u need unemOut hn ho hdisj owners hsafe)
          iframe Hheld Hspec
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | bypass fn sig ik =>
        cases dm with
        | bypass d =>
          have hd_f : d = false := hdm_false; subst hd_f
          unfold BackTreeMaskRun
          refine (BackTreeRun_bypass env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut false).trans ?_
          iintro %⟨hn, ho, hp1, hp2⟩
          have hby : ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig ik) need unemOut false := by
            iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut false)
            ipureintro; exact ⟨hn, ho, hp1, hp2⟩
          have hdup : BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig ik) need unemOut false ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig ik) need unemOut false ∗
              BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig ik) need unemOut false := by
            iintro H; isplitl [H]; · iexact H
            iapply hby
          iapply (bigSepL_mono_mem_part _ _ owners fun owns _ => by
            simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
              BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
            exact .rfl)
          iapply (bigSepL_of_dup _ hdup owners)
          iapply hby
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | compose t₁ t₂ =>
        cases dm with
        | compose d dl dr =>
          have hd_f : d = false := hdm_false; subst hd_f
          obtain ⟨hml, hmr⟩ := hmatch.2
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackDoneMask.HasStrippedDonePosts at hstrip
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hstrip
          unfold BackTreeMaskRun
          iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hd12, hd21, _hb12, _hb21⟩, H1, H2⟩
          unfold BackDoneMask.ConsistentWith at hcons
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hcons
          rcases hsafe with ⟨hs1, hs2, hbp21, hbp12⟩
          icases (BackTreeRun_partition_multiChild t₁ m n₁ o₁ dl.isDone dl owners
            hml hcons.1 hs1 hstrip.1) $$ H1 with Hlist1
          icases (BackTreeRun_partition_multiChild t₂ m n₂ o₂ dr.isDone dr owners
            hmr hcons.2 hs2 hstrip.2) $$ H2 with Hlist2
          ihave Hcomb := bigSepL_zip_sep _ _ owners $$ [Hlist1 Hlist2]
          · iframe Hlist1 Hlist2
          have hmono : ∀ owns ∈ owners,
              (BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₁.partitionForChild owns dl) (n₁.partitionNeedForChild owns dl t₁) (o₁.partitionNeedForChild owns dl t₁) dl.isDone ∗
               BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₂.partitionForChild owns dr) (n₂.partitionNeedForChild owns dr t₂) (o₂.partitionNeedForChild owns dr t₂) dr.isDone) ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m
                ((t₁.partitionForChild owns dl).compose (t₂.partitionForChild owns dr))
                ((n₁.partitionNeedForChild owns dl t₁).compose (n₂.partitionNeedForChild owns dr t₂))
                ((o₁.partitionNeedForChild owns dl t₁).compose (o₂.partitionNeedForChild owns dr t₂)) false := by
            intro owns how
            iintro ⟨Ha, Hb⟩
            iapply (BackTreeRun_compose_mpr env ctx bridge L γt slotRes MSpecs m _ _ _ _ false)
            iexists (n₁.partitionNeedForChild owns dl t₁), (n₂.partitionNeedForChild owns dr t₂),
              (o₁.partitionNeedForChild owns dl t₁), (o₂.partitionNeedForChild owns dr t₂), dl.isDone, dr.isDone
            have ks1 := t₁.partitionForChild_keys_sub owns dl
            have ks2 := t₂.partitionForChild_keys_sub owns dr
            have kg1 := MultiPartitionSafe.guardKeys_sub hml hs1 owns how
            have kg2 := MultiPartitionSafe.guardKeys_sub hmr hs2 owns how
            isplitr
            · ipureintro
              refine ⟨rfl, rfl, hbool,
                (fun k hk hm hw => hd12 k (kg2 k hk) hm (ks1.2.2 k hw)),
                (fun k hk hm hw => hd21 k (kg1 k hk) hm (ks2.2.2 k hw)),
                (fun b hb => hbp21 owns how b hb),
                (fun b hb => hbp12 owns how b hb)⟩
            iframe Ha Hb
          iapply (bigSepL_mono_mem_part _ _ owners fun owns how => by
            simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
              BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
            exact hmono owns how)
          iexact Hcomb
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | seq t₁ t₂ =>
        cases dm with
        | seq d dl dr =>
          have hd_f : d = false := hdm_false; subst hd_f
          obtain ⟨hml, hmr⟩ := hmatch.2
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackDoneMask.HasStrippedDonePosts at hstrip
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hstrip
          unfold BackTreeMaskRun
          iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hbool, hd12, hd21, _hb12, _hb21, _hn1o2, _hi1o2⟩, H1, H2⟩
          unfold BackDoneMask.ConsistentWith at hcons
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hcons
          rcases hsafe with ⟨hs1, hs2, hbp21, hbp12, hno_seq⟩
          icases (BackTreeRun_partition_multiChild t₁ m n₁ o₁ dl.isDone dl owners
            hml hcons.1 hs1 hstrip.1) $$ H1 with Hlist1
          icases (BackTreeRun_partition_multiChild t₂ m n₂ o₂ dr.isDone dr owners
            hmr hcons.2 hs2 hstrip.2) $$ H2 with Hlist2
          ihave Hcomb := bigSepL_zip_sep _ _ owners $$ [Hlist1 Hlist2]
          · iframe Hlist1 Hlist2
          have hmono : ∀ owns ∈ owners,
              (BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₁.partitionForChild owns dl) (n₁.partitionNeedForChild owns dl t₁) (o₁.partitionNeedForChild owns dl t₁) dl.isDone ∗
               BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₂.partitionForChild owns dr) (n₂.partitionNeedForChild owns dr t₂) (o₂.partitionNeedForChild owns dr t₂) dr.isDone) ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m
                ((t₁.partitionForChild owns dl).seq (t₂.partitionForChild owns dr))
                ((n₁.partitionNeedForChild owns dl t₁).seq (n₂.partitionNeedForChild owns dr t₂))
                ((o₁.partitionNeedForChild owns dl t₁).seq (o₂.partitionNeedForChild owns dr t₂)) false := by
            intro owns how
            iintro ⟨Ha, Hb⟩
            iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m _ _ _ _ false)
            iexists (n₁.partitionNeedForChild owns dl t₁), (n₂.partitionNeedForChild owns dr t₂),
              (o₁.partitionNeedForChild owns dl t₁), (o₂.partitionNeedForChild owns dr t₂), dl.isDone, dr.isDone
            have ks1 := t₁.partitionForChild_keys_sub owns dl
            have kg1 := MultiPartitionSafe.guardKeys_sub hml hs1 owns how
            have kg2 := MultiPartitionSafe.guardKeys_sub hmr hs2 owns how
            have ks2 := t₂.partitionForChild_keys_sub owns dr
            isplitr
            · ipureintro
              refine ⟨rfl, rfl, hbool,
                (fun k hk hm hw => hd12 k (kg2 k hk) hm (ks1.2.2 k hw)),
                (fun k hk hm hw => hd21 k (kg1 k hk) hm (ks2.2.2 k hw)),
                (fun b hb => hbp21 owns how b hb),
                (fun b hb => hbp12 owns how b hb),
                (hno_seq owns how).1, (hno_seq owns how).2⟩
            iframe Ha Hb
          iapply (bigSepL_mono_mem_part _ _ owners fun owns how => by
            simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
              BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
            exact hmono owns how)
          iexact Hcomb
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | preWrap pre pNew pOld pF pInt t₀ =>
        cases dm with
        | preWrap d di =>
          have hd_f : d = false := hdm_false; subst hd_f
          have hmi := hmatch.2
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackDoneMask.HasStrippedDonePosts at hstrip
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hstrip
          unfold BackTreeMaskRun
          iintro ⟨%preConv, %n_ext, %n_t, %o_t,
            %⟨hn, ho, h_oF, hne_in, hidem_top, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf, hf, ht, hno, hok⟩, Hconv, Ht⟩
          subst hn; subst ho
          have hcons0 := hcons
          unfold BackDoneMask.ConsistentWith at hcons
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hcons
          rcases hsafe with ⟨hs0, hpf_safe⟩
          let Ppre : IProp GF := if preConv then iprop(emp) else
            iprop(□ (∀ (m₀ m' : SlotValMap ctx),
              ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
                SlotMapDisjoint m₀ pF ∧ SlotMapHasKeys m₀ pNew⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes pNew m₀ -∗
              WireSlotBag env ctx bridge L γt slotRes pOld m'))
          have hdup_conv : Ppre ⊢@{IProp GF} Ppre ∗ Ppre := by
            dsimp only [Ppre]; cases preConv
            · simp only [Bool.false_eq_true, ↓reduceIte]; iintro #Hc; isplitl [] <;> imodintro <;> iexact Hc
            · simp only [↓reduceIte]; iintro _; isplitl [] <;> itrivial
          ihave Hconvs := bigSepL_of_dup Ppre hdup_conv owners $$ Hconv
          icases (BackTreeRun_partition_multiChild t₀ m n_t o_t di.isDone di owners hmi hcons.2.2.2.2 hs0 hstrip) $$
            Ht with Hlist
          ihave Hcomb := bigSepL_zip_sep _ _ owners $$ [Hconvs Hlist]
          · iframe Hconvs Hlist
          have hmono : ∀ owns ∈ owners,
              (Ppre ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone) ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m
                ((BackTree.preWrap pre pNew pOld pF pInt t₀).partitionForChild owns (.preWrap false di))
                ((BackKeyTree.preWrap preConv n_ext n_t).partitionNeedForChild owns (.preWrap false di)
                  (.preWrap pre pNew pOld pF pInt t₀))
                ((BackKeyTree.preWrap false o_t o_t).partitionNeedForChild owns (.preWrap false di)
                  (.preWrap pre pNew pOld pF pInt t₀)) false := by
            intro owns _how
            have hd_pre : (BackDoneMask.preWrap false di).isDone = false := rfl
            by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
            · have hkeep_top : ((BackTree.preWrap pre pNew pOld pF pInt t₀).unfiredLeaves (.preWrap false di)).all owns = true :=
                by simpa [BackTree.unfiredLeaves, hd_pre] using hkeep
              have ht_eq := BackTree.partitionForChild_of_all_owned owns hmatch hkeep_top
              have hn_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inl rfl) hkeep_top
              have ho_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inr rfl) hkeep_top
              have ht0_eq := BackTree.partitionForChild_of_all_owned owns hmi hkeep
              have hn0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2.2 (.inl rfl) hkeep
              have ho0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2.2 (.inr rfl) hkeep
              rw [ht_eq, hn_eq, ho_eq, ht0_eq, hn0_eq, ho0_eq]
              iintro ⟨Hc, Ht'⟩
              iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
                pre pNew pOld pF pInt t₀ (.preWrap preConv n_ext n_t) (.preWrap false o_t o_t))
              iexists preConv, n_ext, n_t, o_t, di.isDone
              isplitr; · ipureintro; exact ⟨rfl, rfl, h_oF, hne_in, hidem_top, h_o_nd, h_o_ni, h_o_no, h_w1, h_w2, h_wf, hf, ht, hno, hok⟩
              isplitl [Hc]; · iexact Hc
              · iexact Ht'
            · simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
                hd_pre, Bool.false_eq_true, ↓reduceIte, hkeep]
              have drop_conv : Ppre ∗
                  BackTreeRun env ctx bridge L γt slotRes MSpecs m
                    (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone ⊢@{IProp GF}
                  BackTreeRun env ctx bridge L γt slotRes MSpecs m
                    (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone := by
                dsimp only [Ppre]; cases preConv
                · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨#_, Ht'⟩; iexact Ht'
                · simp only [↓reduceIte]; iintro ⟨_, Ht'⟩; iexact Ht'
              refine drop_conv.trans ?_
              iintro Ht'
              iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m _ _ _ _ false)
              iexists (.leaf []), (n_t.partitionNeedForChild owns di t₀),
                (.leaf []), (o_t.partitionNeedForChild owns di t₀), false, di.isDone
              have ks0 := t₀.partitionForChild_keys_sub owns di
              isplitr
              · ipureintro
                refine ⟨rfl, rfl, rfl, (fun _ _ _ hc => by cases hc), (fun _ hc => by cases hc),
                  (fun b hb => Or.inr (Or.inr (Or.inr fun _ _ _ hc => by cases hc))),
                  (fun b hb => ?_), (fun _ h => by cases h), (fun _ h => by cases h)⟩
                simp only [BackTree.bypassReqs, List.mem_singleton] at hb; subst hb
                cases preConv
                · refine Or.inr (Or.inr (Or.inr fun k hk _ hw => by
                    simp only [BypassSig.guardKeys, preWrapBypassSig, List.mem_append, List.mem_map] at hk
                    rcases hk with (hkf | hko) | ⟨p, hp, rfl⟩
                    · exact h_wf k hkf (ks0.2.2 k hw)
                    · simp at hko
                    · exact h_w2 p hp (ks0.2.2 p.1 hw)))
                · exact Or.inl ⟨by simpa [preWrapBypassSig] using (ht rfl).2.1, fun _ hp => by cases hp⟩
              isplitl []
              · iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m
                  pre (preWrapBypassSig pF pNew) [] (.leaf []) (.leaf []) false)
                ipureintro
                exact ⟨rfl, rfl, (fun m₀ hm => hno m₀ hm.not_hasKeys),
                  (fun m₀ hm => hidem_top m₀ hm.1)⟩
              · iexact Ht'
          iapply (bigSepL_mono_mem_part _ _ owners hmono)
          iexact Hcomb
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | postWrap t₀ post pOld pNew pOver pInt =>
        cases dm with
        | postWrap d di =>
          have hd_f : d = false := hdm_false; subst hd_f
          have hmi := hmatch.2
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackDoneMask.HasStrippedDonePosts at hstrip
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hstrip
          unfold BackTreeMaskRun
          iintro ⟨%postConv, %n_t, %o_ext, %o_t,
            %⟨hn, ho, hlen, hne, hnd, hov, h_o_ni, h_o_nn, h_n_ni, h_n_nn, h_o_ao, h_ov_cnt,
              h_o_le, h_n_le, hno_coll, hf, ht, hno, hno_done, hok⟩, Hconv, Ht⟩
          subst hn; subst ho
          have hcons0 := hcons
          unfold BackDoneMask.ConsistentWith at hcons
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hcons
          rcases hsafe with ⟨hs0, hpf_safe, _h_o_le0⟩
          let Ppost : IProp GF := if postConv then iprop(emp) else
            iprop(□ (∀ (m₁ m₂ : SlotValMap ctx),
              ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept pOver m₁ m₂ ∧
                SlotMapDisjoint m₁ (if pOver.isEmpty then pNew.map Prod.fst else []) ∧
                SlotMapHasKeys m₁ pOld⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes pOld m₁ -∗
              WireSlotBag env ctx bridge L γt slotRes pNew m₂))
          have hdup_conv : Ppost ⊢@{IProp GF} Ppost ∗ Ppost := by
            dsimp only [Ppost]; cases postConv
            · simp only [Bool.false_eq_true, ↓reduceIte]; iintro #Hc; isplitl [] <;> imodintro <;> iexact Hc
            · simp only [↓reduceIte]; iintro _; isplitl [] <;> itrivial
          ihave Hconvs := bigSepL_of_dup Ppost hdup_conv owners $$ Hconv
          icases (BackTreeRun_partition_multiChild t₀ m n_t o_t di.isDone di owners
            hmi hcons.2.2.2.2 hs0 hstrip) $$ Ht with Hlist
          ihave Hcomb := bigSepL_zip_sep _ _ owners $$ [Hconvs Hlist]
          · iframe Hconvs Hlist
          have hmono : ∀ owns ∈ owners,
              (Ppost ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone) ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m
                ((BackTree.postWrap t₀ post pOld pNew pOver pInt).partitionForChild owns (.postWrap false di))
                ((BackKeyTree.postWrap false n_t n_t).partitionNeedForChild owns (.postWrap false di)
                  (.postWrap t₀ post pOld pNew pOver pInt))
                ((BackKeyTree.postWrap postConv o_ext o_t).partitionNeedForChild owns (.postWrap false di)
                  (.postWrap t₀ post pOld pNew pOver pInt)) false := by
            intro owns how
            have hd_pw : (BackDoneMask.postWrap false di).isDone = false := rfl
            by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
            · have hkeep_top : ((BackTree.postWrap t₀ post pOld pNew pOver pInt).unfiredLeaves (.postWrap false di)).all owns = true :=
                by simpa [BackTree.unfiredLeaves, hd_pw] using hkeep
              have ht_eq := BackTree.partitionForChild_of_all_owned owns hmatch hkeep_top
              have hn_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inl rfl) hkeep_top
              have ho_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inr rfl) hkeep_top
              have ht0_eq := BackTree.partitionForChild_of_all_owned owns hmi hkeep
              have hn0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2.2 (.inl rfl) hkeep
              have ho0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2.2 (.inr rfl) hkeep
              rw [ht_eq, hn_eq, ho_eq, ht0_eq, hn0_eq, ho0_eq]
              iintro ⟨Hc, Ht'⟩
              iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
                t₀ post pOld pNew pOver pInt (.postWrap false n_t n_t) (.postWrap postConv o_ext o_t))
              iexists postConv, n_t, o_ext, o_t, di.isDone
              isplitr; · ipureintro; exact ⟨rfl, rfl, hlen, hne, hnd, hov, h_o_ni, h_o_nn, h_n_ni, h_n_nn,
                  h_o_ao, h_ov_cnt, h_o_le, h_n_le, hno_coll, hf, ht, hno, hno_done, hok⟩
              isplitl [Hc]; · iexact Hc
              · iexact Ht'
            · simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
                hd_pw, Bool.false_eq_true, ↓reduceIte, hkeep]
              have drop_conv : Ppost ∗
                  BackTreeRun env ctx bridge L γt slotRes MSpecs m
                    (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone ⊢@{IProp GF}
                  BackTreeRun env ctx bridge L γt slotRes MSpecs m
                    (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone := by
                dsimp only [Ppost]; cases postConv
                · simp only [Bool.false_eq_true, ↓reduceIte]; iintro ⟨#_, Ht'⟩; iexact Ht'
                · simp only [↓reduceIte]; iintro ⟨_, Ht'⟩; iexact Ht'
              refine drop_conv.trans ?_
              iintro Ht'
              iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m _ _ _ _ false)
              iexists (n_t.partitionNeedForChild owns di t₀), (.leaf []),
                (o_t.partitionNeedForChild owns di t₀), (.leaf []), di.isDone, false
              isplitr
              · ipureintro
                refine ⟨rfl, rfl, (by simp), (fun _ hc => by cases hc), (fun _ _ _ hc => by cases hc),
                  (fun b hb => ?_), (fun b hb => Or.inr (Or.inr (Or.inr fun _ _ _ hc => by cases hc))),
                  (fun _ _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
                simp only [BackTree.bypassReqs, List.mem_singleton] at hb; subst hb
                cases postConv
                · have hkeepf : (t₀.unfiredLeaves di).all owns = false := Bool.eq_false_iff.mpr hkeep
                  rcases (hpf_safe rfl).2.2.2 owns how hkeepf with hdone | hdisj
                  · exact Or.inl hdone
                  · exact Or.inr (Or.inr (Or.inr hdisj))
                · refine Or.inl ?_
                  rcases (ht rfl).2.2 with ⟨hemp, hfired, _⟩ | ⟨hne_ov, _, hov_m, _⟩
                  · exact ⟨by simpa [postWrapBypassSig, hemp] using hfired,
                      fun _ hp => by simp [postWrapBypassSig, hemp] at hp⟩
                  · have hnef : pOver.isEmpty = false := by
                      cases pOver with | nil => exact absurd rfl hne_ov | cons _ _ => rfl
                    exact ⟨fun _ hk => by simp [postWrapBypassSig, hnef] at hk,
                      fun p hp => by simp [postWrapBypassSig, hnef] at hp; exact hov_m p hp⟩
              isplitl [Ht']; · iexact Ht'
              · iapply (BackTreeRun_bypass_mpr env ctx bridge L γt slotRes MSpecs m
                  post (postWrapBypassSig pOld pNew pOver) [] (.leaf []) (.leaf []) false)
                ipureintro
                exact ⟨rfl, rfl, (fun m₁ hm => hno m₁ hm.not_hasKeys), hno_done⟩
          iapply (bigSepL_mono_mem_part _ _ owners hmono)
          iexact Hcomb
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
      | scopedPreWrap wrapFn cs t₀ =>
        cases dm with
        | scopedPreWrap d di =>
          have hd_f : d = false := hdm_false; subst hd_f
          have hmi := hmatch.2
          unfold MultiPartitionSafe at hsafe
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hsafe
          unfold BackDoneMask.HasStrippedDonePosts at hstrip
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hstrip
          unfold BackTreeMaskRun
          iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf,
            %⟨hn, ho, hnd, hne_c, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all, hcsr_nd,
              hnt_c, hnt_cnt, hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩, #Hf, #Hb, Ht⟩
          subst hn; subst ho
          have hcons0 := hcons
          unfold BackDoneMask.ConsistentWith at hcons
          simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte] at hcons
          rcases hsafe with ⟨hs0, hcs_safe, hc_ot, hbp_cs⟩
          have hcs_ot_false : cs.any (fun c => o_t.flatten.contains (c.1, c.2.2)) = false :=
            List.any_eq_false.mpr fun c hc hm_c => hc_ot c hc (List.contains_iff_mem.mp hm_c)
          icases (BackTreeRun_partition_multiChild t₀ m n_t o_t di.isDone di owners
            hmi hcons.2.2.2 hs0 hstrip) $$ Ht with Hlist
          let Pfb : IProp GF := iprop(
            □ (∀ (m₀ : SlotValMap ctx) (cs₁ : List (BackSlotKey × SymTy × SymTy)),
                ⌜∀ c ∈ cs₁, c ∈ cs⌝ -∗
                WireSlotBag env ctx bridge L γt slotRes (cs₁.map fun c => (c.1, c.2.1)) m₀ -∗
                WireSlotBag env ctx bridge L γt slotRes (cs₁.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
              □ (∀ (m₀ m' : SlotValMap ctx) (cs₁ : List (BackSlotKey × SymTy × SymTy)),
                ⌜(∀ c ∈ cs₁, c ∈ cs) ∧ SlotMapExtends (preOf m₀) m' ∧
                  (∀ c ∈ cs, m' c.1 = preOf m₀ c.1)⌝ -∗
                WireSlotBag env ctx bridge L γt slotRes (cs₁.map fun c => (c.1, c.2.2)) m' -∗
                WireSlotBag env ctx bridge L γt slotRes (cs₁.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')))
          have hdup_fb : Pfb ⊢@{IProp GF} Pfb ∗ Pfb := by
            iintro ⟨#Ha, #Hb'⟩
            isplitl []
            · isplitl []
              · imodintro; iexact Ha
              · imodintro; iexact Hb'
            · isplitl []
              · imodintro; iexact Ha
              · imodintro; iexact Hb'
          ihave Hfbs := bigSepL_of_dup Pfb hdup_fb owners $$ [Hf Hb]
          · isplitl []
            · imodintro; iexact Hf
            · imodintro; iexact Hb
          ihave Hcomb := bigSepL_zip_sep _ _ owners $$ [Hfbs Hlist]
          · iframe Hfbs Hlist
          have hmono : ∀ owns ∈ owners,
              (Pfb ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m
                (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone) ⊢@{IProp GF}
              BackTreeRun env ctx bridge L γt slotRes MSpecs m
                ((BackTree.scopedPreWrap wrapFn cs t₀).partitionForChild owns (.scopedPreWrap false di))
                ((BackKeyTree.scopedPreWrap n_ext n_t).partitionNeedForChild owns (.scopedPreWrap false di)
                  (.scopedPreWrap wrapFn cs t₀))
                ((BackKeyTree.scopedPreWrap o_t o_t).partitionNeedForChild owns (.scopedPreWrap false di)
                  (.scopedPreWrap wrapFn cs t₀)) false := by
            intro owns how
            have hd_sc : (BackDoneMask.scopedPreWrap false di).isDone = false := rfl
            have build_nil : ∀ (hno_cs : ∀ c ∈ cs, (c.1, c.2.2) ∉ (n_t.partitionNeedForChild owns di t₀).flatten)
                (n_ext' : BackKeyTree) (hn_eq : n_ext' = n_t.partitionNeedForChild owns di t₀)
                (o_ext' : BackKeyTree) (ho_eq : o_ext' = o_t.partitionNeedForChild owns di t₀),
                (Pfb ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m
                  (t₀.partitionForChild owns di) (n_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀) di.isDone) ⊢@{IProp GF}
                BackTreeRun env ctx bridge L γt slotRes MSpecs m
                  (.scopedPreWrap wrapFn cs (t₀.partitionForChild owns di))
                  (.scopedPreWrap n_ext' (n_t.partitionNeedForChild owns di t₀))
                  (.scopedPreWrap o_ext' (o_t.partitionNeedForChild owns di t₀)) false := by
              intro hno_cs n_ext' hn_eq o_ext' ho_eq
              subst hn_eq; subst ho_eq
              iintro ⟨⟨#Hf', #Hb'⟩, Ht'⟩
              iapply (BackTreeRun_scopedPreWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
                wrapFn cs (t₀.partitionForChild owns di)
                (.scopedPreWrap (n_t.partitionNeedForChild owns di t₀) (n_t.partitionNeedForChild owns di t₀))
                (.scopedPreWrap (o_t.partitionNeedForChild owns di t₀) (o_t.partitionNeedForChild owns di t₀)))
              iexists (n_t.partitionNeedForChild owns di t₀), (n_t.partitionNeedForChild owns di t₀),
                (o_t.partitionNeedForChild owns di t₀), di.isDone, [], preOf, restoreOf
              have ks0 := t₀.partitionForChild_keys_sub owns di
              have kg0 := MultiPartitionSafe.guardKeys_sub hmi hs0 owns how
              isplitr
              · ipureintro
                refine ⟨rfl, rfl, hnd, hne_c,
                  (fun c hc hc' => hc_ni c hc (by
                    simp only [List.mem_append] at hc' ⊢
                    rcases hc' with (h1 | h2) | h3
                    · exact Or.inl (Or.inl (ks0.2.1 c.1 h1))
                    · exact Or.inl (Or.inr (ks0.2.2 c.1 h2))
                    · exact Or.inr (kg0 c.1 h3))),
                  (fun c hc q hq => by
                    rcases t₀.partitionForChild_allOutKeys_sub_or_written owns di hq with hq0 | hw0
                    · exact hc_ao c hc q hq0
                    · intro heq; exact hc_ni c hc (List.mem_append_left _ (List.mem_append_right _ (heq ▸ hw0)))),
                  hbp_cs owns how,
                  (fun _ h => by cases h),
                  (fun c hc hmem => False.elim (hno_cs c hc hmem)),
                  .nil,
                  (fun c hc p hp heq => hnt_c c hc p (BackKeyTree.partitionNeedForChild_mem_of_safe how hmi hcons.2.2.2 hs0 (.inl rfl) hp) heq),
                  (fun c hc => by
                    have hnt' := hno_cs c hc
                    rw [List.count_eq_zero.mpr hnt']; exact Nat.zero_le _),
                  (fun _ => rfl),
                  (fun m₀ => by rw [t₀.partitionForChild_fn owns di]; exact hwrap_eq m₀),
                  hpre_out, hpre_none, hres_spec⟩
              isplitl []; · imodintro; iexact Hf'
              isplitl []; · imodintro; iexact Hb'
              iexact Ht'
            by_cases hkeep : (t₀.unfiredLeaves di).all owns = true
            · have hkeep_top : ((BackTree.scopedPreWrap wrapFn cs t₀).unfiredLeaves (.scopedPreWrap false di)).all owns = true :=
                by simpa [BackTree.unfiredLeaves, hd_sc] using hkeep
              have ht_eq := BackTree.partitionForChild_of_all_owned owns hmatch hkeep_top
              have hn_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inl rfl) hkeep_top
              have ho_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmatch hcons0 (.inr rfl) hkeep_top
              have ht0_eq := BackTree.partitionForChild_of_all_owned owns hmi hkeep
              have hn0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2 (.inl rfl) hkeep
              have ho0_eq := BackKeyTree.partitionNeedForChild_of_all_owned owns hmi hcons.2.2.2 (.inr rfl) hkeep
              rw [ht_eq, hn_eq, ho_eq, ht0_eq, hn0_eq, ho0_eq]
              iintro ⟨⟨#Hf', #Hb'⟩, Ht'⟩
              iapply (BackTreeRun_scopedPreWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
                wrapFn cs t₀ (.scopedPreWrap n_ext n_t) (.scopedPreWrap o_t o_t))
              iexists n_ext, n_t, o_t, di.isDone, cs_rem, preOf, restoreOf
              isplitr; · ipureintro; exact ⟨rfl, rfl, hnd, hne_c, hc_ni, hc_ao, hbp_g, hcsr_sub, hcsr_all,
                  hcsr_nd, hnt_c, hnt_cnt, hn_ext_cnt, hwrap_eq, hpre_out, hpre_none, hres_spec⟩
              isplitl []; · imodintro; iexact Hf'
              isplitl []; · imodintro; iexact Hb'
              iexact Ht'
            · simp only [BackTree.partitionForChild, BackKeyTree.partitionNeedForChild,
                hd_sc, Bool.false_eq_true, ↓reduceIte, hkeep, Bool.false_or]
              by_cases hcs_n : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = true
              · rcases List.any_eq_true.mp hcs_n with ⟨c₀, hc₀, hm₀⟩
                have hlen1 := hcs_safe ⟨c₀, hc₀, List.contains_iff_mem.mp hm₀⟩
                have hownf : t₀.hasOwnedUnfired owns di = false := by
                  cases ho : t₀.hasOwnedUnfired owns di with
                  | false => rfl
                  | true =>
                    have hall := List.all_eq_true.mpr (MultiPartitionSafe.all_owned_of_filter_le_one
                      hmi hs0 (by omega) how ho)
                    exact absurd hall hkeep
                have hnil := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  owns hmi hcons.2.2.2 hownf
                simp only [hownf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                exact build_nil (fun c _ hc => by rw [hnil.1] at hc; cases hc) _ rfl _ rfl
              · have hcf : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false :=
                  Bool.eq_false_iff.mpr hcs_n
                have hno_nt : ∀ c ∈ cs, (c.1, c.2.2) ∉ (n_t.partitionNeedForChild owns di t₀).flatten := by
                  intro c hc hm
                  have hm' := BackKeyTree.partitionNeedForChild_mem_of_safe how hmi hcons.2.2.2 hs0 (.inl rfl) hm
                  exact absurd (List.any_eq_true.mpr ⟨c, hc, List.contains_iff_mem.mpr hm'⟩ :
                    (cs.any fun c => n_t.flatten.contains (c.1, c.2.2)) = true) hcs_n
                simp only [hcf, hcs_ot_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact build_nil hno_nt _ rfl _ rfl
          iapply (bigSepL_mono_mem_part _ _ owners hmono)
          iexact Hcomb
        | _ => exact absurd hmatch.2 (by cases hmatch.2)
    · have hdm_t : dm.isDone = true := hd_eq ▸ hmatch.isDone
      subst hd_eq
      unfold BackDoneMask.HasStrippedDonePosts at hstrip
      simp only [hdm_t, ↓reduceIte] at hstrip
      unfold BackTreeMaskRun
      iintro ⟨%_, H⟩
      have hdup : BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
          BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ∗
          BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true := by
        rw [← hstrip]
        exact BackTreeRun_stripAllPosts_true_dup env ctx bridge L γt slotRes MSpecs t m need unemOut
      iapply (bigSepL_mono_mem_part _ _ owners fun owns _ => by
        unfold BackTree.partitionForChild BackKeyTree.partitionNeedForChild
        simp only [hdm_t, ↓reduceIte]
        exact .rfl)
      iapply (bigSepL_of_dup _ hdup owners)
      iexact H

/-- Top-level multi-child partition: strips `stage1Post` once and splits `BackTreeRun`
    into per-child `BackTreeRun`s preserving `.fn` and cross-child `bypassReqs` / `ownedBypasses`. -/
theorem BackTree_partition_multiChild (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) (owners : List (BackLeaf ctx GF → Bool))
    (hsafe_all : ∀ dm : BackDoneMask, dm.Matches t done → dm.ConsistentWith m t need unemOut →
      MultiPartitionSafe m owners dm (t.stripFiredPosts dm) need unemOut) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ∃ dm : BackDoneMask,
        ⌜dm.Matches t done ∧ dm.ConsistentWith m t need unemOut ∧
          MultiPartitionSafe m owners dm (t.stripFiredPosts dm) need unemOut ∧
          dm.ScopedNeedPres (t.stripFiredPosts dm) need⌝ ∗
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
  icases (BackTreeMaskRun_scopedNeedPres env ctx bridge L γt slotRes MSpecs
    (t.stripFiredPosts dm) m dm need unemOut done) $$ Hmask1 with ⟨%hpres_st, Hmask'⟩
  have hcons : dm.ConsistentWith m t need unemOut :=
    (BackDoneMask.ConsistentWith.stripFiredPosts m dm t need unemOut).mp hcons_st
  have hm_st : dm.Matches (t.stripFiredPosts dm) done := BackDoneMask.Matches.stripFiredPosts hm
  have hs := hsafe_all dm hm hcons
  iexists dm
  isplitr; · ipureintro; exact ⟨hm, hcons, hs, hpres_st⟩
  isplitl [Hstage]; · iexact Hstage
  iapply (BackTreeRun_partition_multiChild env ctx bridge L γt slotRes MSpecs (t.stripFiredPosts dm)
    m need unemOut done dm owners hm_st hcons_st hs (t.stripFiredPosts_hasStrippedDonePosts dm))
  iexact Hmask'

end MultiChildPartition

end StripAndPartition

end PartialPartitionSection

end Aeneas.IrisWP
