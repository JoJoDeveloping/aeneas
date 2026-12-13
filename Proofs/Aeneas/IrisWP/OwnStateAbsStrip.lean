/-
  Partial `BackTree` Post-Stripping, `BackDoneMask`, & Single-Child Partition
  (`Aeneas.IrisWP.OwnStateAbsStrip`, Milestone `M47b`).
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

/-! ## Section 2: Partial `BackTree` Post-Stripping, Multi-Child Partition, & Stage-2 Routing -/

section PartialPartitionSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section StripAndPartition

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Strip `post := emp` on a single already-fired `BackLeaf`. -/
noncomputable def BackLeaf.stripPost {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (u : BackLeaf ctx GF) : BackLeaf ctx GF :=
  { u with post := iprop(emp) }

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Strip `post := emp` on every leaf inside `t : BackTree ctx GF` while keeping all execution
    functions and key metadata (`fn`, `firedSet`, `internalKeys`, `writtenKeys`, `allOutKeys`,
    `ownedBypasses`, `bypassReqs`, `guardKeys`) definitionally identical. -/
noncomputable def BackTree.stripAllPosts {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackTree ctx GF
  | .leaf u => .leaf u.stripPost
  | .compose t₁ t₂ => .compose t₁.stripAllPosts t₂.stripAllPosts
  | .seq t₁ t₂ => .seq t₁.stripAllPosts t₂.stripAllPosts
  | .preWrap pre preNewIn preOldIn preFired preInternal t =>
    .preWrap pre preNewIn preOldIn preFired preInternal t.stripAllPosts
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal =>
    .postWrap t.stripAllPosts post postOldOut postNewOut postOverwrite postInternal
  | .scopedPreWrap wrapFn coercions t =>
    .scopedPreWrap wrapFn coercions t.stripAllPosts
  | .bypass fn sig internalKeys =>
    .bypass fn sig internalKeys

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_fn {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.fn = t.fn
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by simp [BackTree.stripAllPosts, BackTree.fn, t₁.stripAllPosts_fn, t₂.stripAllPosts_fn]
  | .seq t₁ t₂ => by simp [BackTree.stripAllPosts, BackTree.fn, t₁.stripAllPosts_fn, t₂.stripAllPosts_fn]
  | .preWrap _ _ _ _ _ t => by simp [BackTree.stripAllPosts, BackTree.fn, t.stripAllPosts_fn]
  | .postWrap t _ _ _ _ _ => by simp [BackTree.stripAllPosts, BackTree.fn, t.stripAllPosts_fn]
  | .scopedPreWrap _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_keys {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF,
      t.stripAllPosts.firedSet = t.firedSet ∧
      t.stripAllPosts.internalKeys = t.internalKeys ∧
      t.stripAllPosts.writtenKeys = t.writtenKeys ∧
      t.stripAllPosts.allOutKeys = t.allOutKeys ∧
      t.stripAllPosts.allOutKeyTree = t.allOutKeyTree ∧
      t.stripAllPosts.rawOwnedBypasses = t.rawOwnedBypasses ∧
      t.stripAllPosts.ownedBypasses = t.ownedBypasses ∧
      t.stripAllPosts.guardKeys = t.guardKeys ∧
      t.stripAllPosts.bypassReqs = t.bypassReqs ∧
      t.stripAllPosts.bypassGuardKeys = t.bypassGuardKeys
  | .leaf _ | .bypass _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | .compose t₁ t₂ => by
    obtain ⟨f1, i1, w1, o1, ot1, r1, ob1, g1, br1, _⟩ := t₁.stripAllPosts_keys
    obtain ⟨f2, i2, w2, o2, ot2, r2, ob2, g2, br2, _⟩ := t₂.stripAllPosts_keys
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [BackTree.stripAllPosts, BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
        BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
        f1, f2, i1, i2, w1, w2, o1, o2, ot1, ot2, r1, r2, ob1, ob2, g1, g2, br1, br2]
  | .seq t₁ t₂ => by
    obtain ⟨f1, i1, w1, o1, ot1, r1, ob1, g1, br1, _⟩ := t₁.stripAllPosts_keys
    obtain ⟨f2, i2, w2, o2, ot2, r2, ob2, g2, br2, _⟩ := t₂.stripAllPosts_keys
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [BackTree.stripAllPosts, BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
        BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
        f1, f2, i1, i2, w1, w2, o1, o2, ot1, ot2, r1, r2, ob1, ob2, g1, g2, br1, br2]
  | .preWrap _ _ _ _ _ t => by
    obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t.stripAllPosts_keys
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [BackTree.stripAllPosts, BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
        BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
        f, i, w, o, ot, r, ob, g, br]
  | .postWrap t _ _ _ _ _ => by
    obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t.stripAllPosts_keys
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [BackTree.stripAllPosts, BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
        BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
        f, i, w, o, ot, r, ob, g, br]
  | .scopedPreWrap _ _ t => by
    obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t.stripAllPosts_keys
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [BackTree.stripAllPosts, BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
        BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
        BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
        f, i, w, o, ot, r, ob, g, br]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_allPost_emp {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.allPost ⊣⊢@{IProp GF} emp
  | .leaf _ | .bypass _ _ _ => .rfl
  | .compose t₁ t₂ =>
    (BI.sep_congr t₁.stripAllPosts_allPost_emp t₂.stripAllPosts_allPost_emp).trans BI.emp_sep
  | .seq t₁ t₂ =>
    (BI.sep_congr t₁.stripAllPosts_allPost_emp t₂.stripAllPosts_allPost_emp).trans BI.emp_sep
  | .preWrap _ _ _ _ _ t => t.stripAllPosts_allPost_emp
  | .postWrap t _ _ _ _ _ => t.stripAllPosts_allPost_emp
  | .scopedPreWrap _ _ t => t.stripAllPosts_allPost_emp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_postOldOutPairs {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.postOldOutPairs = t.postOldOutPairs
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.postOldOutPairs,
      t₁.stripAllPosts_postOldOutPairs, t₂.stripAllPosts_postOldOutPairs]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp [BackTree.stripAllPosts, BackTree.postOldOutPairs, t.stripAllPosts_postOldOutPairs]
  | .postWrap t _ _ _ _ _ => by
    simp [BackTree.stripAllPosts, BackTree.postOldOutPairs, t.stripAllPosts_postOldOutPairs]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_zeroInFiredKeys {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.zeroInFiredKeys = t.zeroInFiredKeys
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.zeroInFiredKeys,
      t₁.stripAllPosts_zeroInFiredKeys, t₂.stripAllPosts_zeroInFiredKeys]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp [BackTree.stripAllPosts, BackTree.zeroInFiredKeys, t.stripAllPosts_zeroInFiredKeys]
  | .postWrap t _ _ _ _ _ => by
    simp [BackTree.stripAllPosts, BackTree.zeroInFiredKeys, t.stripAllPosts_zeroInFiredKeys]

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
  (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
  (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Any completely-fired `BackTreeRun ... m t need unemOut true` yields linear `t.allPost`
    plus a `Persistent` (duplicable) post-stripped `BackTreeRun ... m t.stripAllPosts need unemOut true`. -/
theorem BackTreeRun_stripAllPosts_true (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
      t.allPost ∗ BackTreeRun env ctx bridge L γt slotRes MSpecs m t.stripAllPosts need unemOut true := by
  induction t generalizing need unemOut with
  | leaf u =>
    unfold BackTreeRun LeafFiredState BackTree.stripAllPosts BackLeaf.stripPost BackTree.allPost
    iintro ⟨%⟨hn, ho⟩, %⟨hall, hidem⟩, Hpost⟩
    isplitl [Hpost]; · iexact Hpost
    isplitr; · ipureintro; exact ⟨hn, ho⟩
    isplitr; · ipureintro; exact ⟨hall, hidem⟩
    itrivial
  | compose t₁ t₂ ih₁ ih₂ =>
    obtain ⟨_, _, w1, _, _, r1, ob1, g1, br1, _⟩ := t₁.stripAllPosts_keys
    obtain ⟨_, _, w2, _, _, r2, ob2, g2, br2, _⟩ := t₂.stripAllPosts_keys
    conv => lhs; unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21, hb12, hb21⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨Hp1, H1'⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨Hp2, H2'⟩
    isplitl [Hp1 Hp2]; · iframe Hp1 Hp2
    simp only [BackTree.stripAllPosts]
    iapply (BackTreeRun_compose_mpr env ctx bridge L γt slotRes MSpecs m _ _ (.compose n₁ n₂) (.compose o₁ o₂) true)
    iexists n₁, n₂, o₁, o₂, true, true
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simpa only [g2, w1] using hd12
      · simpa only [g1, w2] using hd21
      · simpa only [br2, ob1, r1, w1] using hb12
      · simpa only [br1, ob2, r2, w2] using hb21
    iframe H1' H2'
  | seq t₁ t₂ ih₁ ih₂ =>
    obtain ⟨_, i1, w1, o1, _, r1, ob1, g1, br1, _⟩ := t₁.stripAllPosts_keys
    obtain ⟨_, i2, w2, o2, _, r2, ob2, g2, br2, _⟩ := t₂.stripAllPosts_keys
    conv => lhs; unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21, hb12, hb21, hn1o2, hi1o2⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨Hp1, H1'⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨Hp2, H2'⟩
    isplitl [Hp1 Hp2]; · iframe Hp1 Hp2
    simp only [BackTree.stripAllPosts]
    iapply (BackTreeRun_seq_mpr env ctx bridge L γt slotRes MSpecs m _ _ (.seq n₁ n₂) (.seq o₁ o₂) true)
    iexists n₁, n₂, o₁, o₂, true, true
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [g2, w1] using hd12
      · simpa only [g1, w2] using hd21
      · simpa only [br2, ob1, r1, w1] using hb12
      · simpa only [br1, ob2, r2, w2] using hb21
      · simpa only [o2] using hn1o2
      · simpa only [i1, o2] using hi1o2
    iframe H1' H2'
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    conv => lhs; unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %⟨hn, hn_ne, hn_eq, ho, hall, hidem⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨Hp, Ht'⟩
    isplitl [Hp]; · iexact Hp
    simp only [BackTree.stripAllPosts]
    iapply (BackTreeRun_preWrap_true_mpr env ctx bridge L γt slotRes MSpecs m pre preNewIn preOldIn preFired preInternal t.stripAllPosts need unemOut)
    iexists n_t, o_t
    isplitr; · ipureintro; exact ⟨hn, hn_ne, hn_eq, ho, hall, hidem⟩
    iexact Ht'
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    conv => lhs; unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %⟨hn, hn_eq, ho, hidem⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨Hp, Ht'⟩
    isplitl [Hp]; · iexact Hp
    simp only [BackTree.stripAllPosts]
    iapply (BackTreeRun_postWrap_true_mpr env ctx bridge L γt slotRes MSpecs m t.stripAllPosts post postOldOut postNewOut postOverwrite postInternal need unemOut)
    iexists n_t, o_t
    isplitr; · ipureintro; exact ⟨hn, hn_eq, ho, hidem⟩
    iexact Ht'
  | scopedPreWrap wrapFn coercions t ih =>
    obtain ⟨_, i, w, _, _, _, _, g, br, _⟩ := t.stripAllPosts_keys
    conv => lhs; unfold BackTreeRun
    simp only [BackTree.allPost]
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hn_eq, ho, hc_ni, hbp_g, hwrap, hpre_out, hpre_none, hres⟩, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨Hp, Ht'⟩
    isplitl [Hp]; · iexact Hp
    simp only [BackTree.stripAllPosts]
    iapply (BackTreeRun_scopedPreWrap_true_mpr env ctx bridge L γt slotRes MSpecs m wrapFn coercions t.stripAllPosts need unemOut)
    iexists n_t, o_t, preOf, restoreOf
    isplitr
    · ipureintro
      refine ⟨hn, hn_eq, ho, (by simpa only [i, w, g] using hc_ni), (by simpa only [br] using hbp_g),
        (fun m₀ => by rw [t.stripAllPosts_fn]; exact hwrap m₀), hpre_out, hpre_none, hres⟩
    · iexact Ht'
  | bypass fn sig internalKeys =>
    unfold BackTreeRun; simp only [BackTree.allPost, BackTree.stripAllPosts]
    iintro %hp; isplitl []; · itrivial
    ipureintro; exact hp

/-- Duplicate a post-stripped already-fired `BackTreeRun ... m t.stripAllPosts need unemOut true`. -/
theorem BackTreeRun_stripAllPosts_true_dup (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t.stripAllPosts need unemOut true ⊢@{IProp GF}
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t.stripAllPosts need unemOut true ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t.stripAllPosts need unemOut true := by
  induction t generalizing need unemOut with
  | leaf u =>
    unfold BackTree.stripAllPosts BackLeaf.stripPost BackTreeRun LeafFiredState
    iintro ⟨%hn, %hp, Hpost⟩
    isplitl [Hpost]
    · isplitr; · ipureintro; exact hn
      isplitr; · ipureintro; exact hp
      iexact Hpost
    · isplitr; · ipureintro; exact hn
      isplitr; · ipureintro; exact hp
      itrivial
  | compose t₁ t₂ ih₁ ih₂ =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨H1a, H1b⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨H2a, H2b⟩
    isplitl [H1a H2a]
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      iframe H1a H2a
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      iframe H1b H2b
  | seq t₁ t₂ ih₁ ih₂ =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    have hdt : d₁ = true ∧ d₂ = true := by simpa [Bool.and_eq_true] using hbool.symm
    rcases hdt with ⟨rfl, rfl⟩
    icases (ih₁ n₁ o₁) $$ H1 with ⟨H1a, H1b⟩
    icases (ih₂ n₂ o₂) $$ H2 with ⟨H2a, H2b⟩
    isplitl [H1a H2a]
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      iframe H1a H2a
    · iexists n₁, n₂, o₁, o₂, true, true
      isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, hp⟩
      iframe H1b H2b
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro ⟨%n_t, %o_t, %hp, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨H1a, H1b⟩
    isplitl [H1a]
    · iexists n_t, o_t; isplitr; · ipureintro; exact hp
      iexact H1a
    · iexists n_t, o_t; isplitr; · ipureintro; exact hp
      iexact H1b
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro ⟨%n_t, %o_t, %hp, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨H1a, H1b⟩
    isplitl [H1a]
    · iexists n_t, o_t; isplitr; · ipureintro; exact hp
      iexact H1a
    · iexists n_t, o_t; isplitr; · ipureintro; exact hp
      iexact H1b
  | scopedPreWrap wrapFn coercions t ih =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %hp, Ht⟩
    icases (ih n_t o_t) $$ Ht with ⟨H1a, H1b⟩
    isplitl [H1a]
    · iexists n_t, o_t, preOf, restoreOf; isplitr; · ipureintro; exact hp
      iexact H1a
    · iexists n_t, o_t, preOf, restoreOf; isplitr; · ipureintro; exact hp
      iexact H1b
  | bypass fn sig internalKeys =>
    unfold BackTree.stripAllPosts BackTreeRun
    iintro %hp; isplitl [] <;> ipureintro <;> exact hp

/-- Structural boolean completion mask extracted from a partially-fired `BackTreeRun`. -/
inductive BackDoneMask where
  | leaf (done : Bool)
  | compose (done : Bool) (l r : BackDoneMask)
  | seq (done : Bool) (l r : BackDoneMask)
  | preWrap (done : Bool) (inner : BackDoneMask)
  | postWrap (done : Bool) (inner : BackDoneMask)
  | scopedPreWrap (done : Bool) (inner : BackDoneMask)
  | bypass (done : Bool)
  deriving DecidableEq, Repr

def BackDoneMask.isDone : BackDoneMask → Bool
  | .leaf d | .compose d _ _ | .seq d _ _ | .preWrap d _
  | .postWrap d _ | .scopedPreWrap d _ | .bypass d => d

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Strip `post := emp` on every already-fired (`done = true`) leaf/subtree of `t` guided by `dm`. -/
noncomputable def BackTree.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackDoneMask → BackTree ctx GF
  | t, dm =>
    if dm.isDone then t.stripAllPosts
    else
      match dm, t with
      | .compose false dl dr, .compose t₁ t₂ => .compose (t₁.stripFiredPosts dl) (t₂.stripFiredPosts dr)
      | .seq false dl dr, .seq t₁ t₂ => .seq (t₁.stripFiredPosts dl) (t₂.stripFiredPosts dr)
      | .preWrap false di, .preWrap pre pNew pOld pF pInt t₀ =>
        .preWrap pre pNew pOld pF pInt (t₀.stripFiredPosts di)
      | .postWrap false di, .postWrap t₀ post pOld pNew pOver pInt =>
        .postWrap (t₀.stripFiredPosts di) post pOld pNew pOver pInt
      | .scopedPreWrap false di, .scopedPreWrap wrapFn cs t₀ =>
        .scopedPreWrap wrapFn cs (t₀.stripFiredPosts di)
      | _, t => t

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Stage-1 Iris post-resources extracted from `t` along `dm`. -/
noncomputable def BackTree.stage1Post {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackDoneMask → IProp GF
  | t, dm =>
    if dm.isDone then t.allPost
    else
      match dm, t with
      | .compose false dl dr, .compose t₁ t₂ => iprop(t₁.stage1Post dl ∗ t₂.stage1Post dr)
      | .seq false dl dr, .seq t₁ t₂ => iprop(t₁.stage1Post dl ∗ t₂.stage1Post dr)
      | .preWrap false di, .preWrap _ _ _ _ _ t₀ => t₀.stage1Post di
      | .postWrap false di, .postWrap t₀ _ _ _ _ _ => t₀.stage1Post di
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ => t₀.stage1Post di
      | _, _ => iprop(emp)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- All unfired `BackLeaf`s in `t` under `dm` (ignoring `.bypass` and `done = true` subtrees). -/
def BackTree.unfiredLeaves {ctx : PolyTyCtx Eff krate fd} :
    BackTree ctx GF → BackDoneMask → List (BackLeaf ctx GF)
  | t, dm =>
    if dm.isDone then []
    else
      match dm, t with
      | .leaf false, .leaf u => [u]
      | .compose false dl dr, .compose t₁ t₂ => t₁.unfiredLeaves dl ++ t₂.unfiredLeaves dr
      | .seq false dl dr, .seq t₁ t₂ => t₁.unfiredLeaves dl ++ t₂.unfiredLeaves dr
      | .preWrap false di, .preWrap _ _ _ _ _ t₀ => t₀.unfiredLeaves di
      | .postWrap false di, .postWrap t₀ _ _ _ _ _ => t₀.unfiredLeaves di
      | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ => t₀.unfiredLeaves di
      | _, _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- True iff `t` contains at least one unfired leaf (under `dm`) owned by `ownsLeaf`. -/
def BackTree.hasOwnedUnfired {ctx : PolyTyCtx Eff krate fd}
    (t : BackTree ctx GF) (ownsLeaf : BackLeaf ctx GF → Bool) (dm : BackDoneMask) : Bool :=
  if dm.isDone then false
  else
    match dm, t with
    | .leaf false, .leaf u => ownsLeaf u
    | .compose false dl dr, .compose t₁ t₂ =>
      t₁.hasOwnedUnfired ownsLeaf dl || t₂.hasOwnedUnfired ownsLeaf dr
    | .seq false dl dr, .seq t₁ t₂ =>
      t₁.hasOwnedUnfired ownsLeaf dl || t₂.hasOwnedUnfired ownsLeaf dr
    | .preWrap false di, .preWrap _ _ _ _ _ t₀ => t₀.hasOwnedUnfired ownsLeaf di
    | .postWrap false di, .postWrap t₀ _ _ _ _ _ => t₀.hasOwnedUnfired ownsLeaf di
    | .scopedPreWrap false di, .scopedPreWrap _ _ t₀ => t₀.hasOwnedUnfired ownsLeaf di
    | _, _ => false

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Partition a (post-stripped) partially-fired `BackTree` for a single surviving child owning
    `ownsLeaf : BackLeaf ctx GF → Bool`, turning unfired sibling leaves and non-owning
    `.preWrap`/`.postWrap` wrappers into `.bypass` / `.seq (.bypass ...) ...`. -/
noncomputable def BackTree.partitionForChild {ctx : PolyTyCtx Eff krate fd}
    (t : BackTree ctx GF) (ownsLeaf : BackLeaf ctx GF → Bool) (dm : BackDoneMask) : BackTree ctx GF :=
  if dm.isDone then t
  else
    match dm, t with
    | .leaf false, .leaf u =>
      if ownsLeaf u then .leaf u
      else .bypass u.fn { firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys } []
    | .compose false dl dr, .compose t₁ t₂ =>
      .compose (t₁.partitionForChild ownsLeaf dl) (t₂.partitionForChild ownsLeaf dr)
    | .seq false dl dr, .seq t₁ t₂ =>
      .seq (t₁.partitionForChild ownsLeaf dl) (t₂.partitionForChild ownsLeaf dr)
    | .preWrap false di, .preWrap pre pNew pOld pF pInt t₀ =>
      if (t₀.unfiredLeaves di).all ownsLeaf then
        .preWrap pre pNew pOld pF pInt (t₀.partitionForChild ownsLeaf di)
      else
        .seq (.bypass pre (preWrapBypassSig pF pNew) []) (t₀.partitionForChild ownsLeaf di)
    | .postWrap false di, .postWrap t₀ post pOld pNew pOver pInt =>
      if (t₀.unfiredLeaves di).all ownsLeaf then
        .postWrap (t₀.partitionForChild ownsLeaf di) post pOld pNew pOver pInt
      else
        .seq (t₀.partitionForChild ownsLeaf di) (.bypass post (postWrapBypassSig pOld pNew pOver) [])
    | .scopedPreWrap false di, .scopedPreWrap wrapFn cs t₀ =>
      .scopedPreWrap wrapFn cs (t₀.partitionForChild ownsLeaf di)
    | _, t => t

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Matching partition of `need` / `unemOut` `BackKeyTree`s for `partitionForChild`. -/
def BackKeyTree.partitionNeedForChild {ctx : PolyTyCtx Eff krate fd}
    (k : BackKeyTree) (ownsLeaf : BackLeaf ctx GF → Bool) (dm : BackDoneMask) (t : BackTree ctx GF) :
    BackKeyTree :=
  if dm.isDone then k
  else
    match dm, t, k with
    | .leaf false, .leaf u, _ => if ownsLeaf u then k else .leaf []
    | .compose false dl dr, .compose t₁ t₂, .compose k₁ k₂ =>
      .compose (k₁.partitionNeedForChild ownsLeaf dl t₁) (k₂.partitionNeedForChild ownsLeaf dr t₂)
    | .seq false dl dr, .seq t₁ t₂, .seq k₁ k₂ =>
      .seq (k₁.partitionNeedForChild ownsLeaf dl t₁) (k₂.partitionNeedForChild ownsLeaf dr t₂)
    | .preWrap false di, .preWrap _ _ _ _ _ t₀, .preWrap conv k_ext k_t =>
      let k_t' := k_t.partitionNeedForChild ownsLeaf di t₀
      if (t₀.unfiredLeaves di).all ownsLeaf then
        .preWrap conv (if conv || k_ext == k_t then k_t' else k_ext) k_t'
      else .seq (.leaf []) k_t'
    | .postWrap false di, .postWrap t₀ _ _ _ _ _, .postWrap conv k₁ k₂ =>
      let k₂' := k₂.partitionNeedForChild ownsLeaf di t₀
      if (t₀.unfiredLeaves di).all ownsLeaf then
        .postWrap conv (if conv || k₁ == k₂ then k₂' else k₁) k₂'
      else .seq k₂' (.leaf [])
    | .scopedPreWrap false di, .scopedPreWrap _ cs t₀, .scopedPreWrap k_ext k_t =>
      let k_t' := k_t.partitionNeedForChild ownsLeaf di t₀
      .scopedPreWrap
        (if (t₀.unfiredLeaves di).all ownsLeaf ||
            (cs.any (fun c => k_t.flatten.contains (c.1, c.2.2)) && t₀.hasOwnedUnfired ownsLeaf di)
         then k_ext else k_t')
        k_t'
    | _, _, k => k

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_fn {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask), (t.stripFiredPosts dm).fn = t.fn
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_fn
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.fn, BackTree.stripFiredPosts_fn t₁ dl, BackTree.stripFiredPosts_fn t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.fn, BackTree.stripFiredPosts_fn t₁ dl, BackTree.stripFiredPosts_fn t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [BackTree.fn, BackTree.stripFiredPosts_fn t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.fn, BackTree.stripFiredPosts_fn t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ _ => simp [BackTree.fn]
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_fn {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask), (t.partitionForChild ownsLeaf dm).fn = t.fn
  | t, dm => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf u => by_cases ho : ownsLeaf u = true <;> simp [ho, BackTree.fn]
          | _ => rfl
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.fn, BackTree.partitionForChild_fn ownsLeaf t₁ dl,
              BackTree.partitionForChild_fn ownsLeaf t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.fn, BackTree.partitionForChild_fn ownsLeaf t₁ dl,
              BackTree.partitionForChild_fn ownsLeaf t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
              simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.fn,
                BackTree.partitionForChild_fn ownsLeaf t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            by_cases hown : (t₀.unfiredLeaves di).all ownsLeaf = true <;>
              simp only [hown, ↓reduceIte, Bool.false_eq_true, BackTree.fn,
                BackTree.partitionForChild_fn ownsLeaf t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ _ => rfl
          | _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.hasOwnedUnfired_eq_true_iff {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      t.hasOwnedUnfired ownsLeaf dm = true ↔ ∃ u ∈ t.unfiredLeaves dm, ownsLeaf u = true
  | t, dm => by
    unfold BackTree.hasOwnedUnfired BackTree.unfiredLeaves
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf u => simp
          | _ => simp
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [Bool.or_eq_true, List.mem_append,
              BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₁ dl,
              BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₂ dr]
            constructor
            · rintro (⟨u, h1, hu⟩ | ⟨u, h2, hu⟩)
              · exact ⟨u, Or.inl h1, hu⟩
              · exact ⟨u, Or.inr h2, hu⟩
            · rintro ⟨u, h1 | h2, hu⟩
              · exact Or.inl ⟨u, h1, hu⟩
              · exact Or.inr ⟨u, h2, hu⟩
          | _ => simp
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [Bool.or_eq_true, List.mem_append,
              BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₁ dl,
              BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₂ dr]
            constructor
            · rintro (⟨u, h1, hu⟩ | ⟨u, h2, hu⟩)
              · exact ⟨u, Or.inl h1, hu⟩
              · exact ⟨u, Or.inr h2, hu⟩
            · rintro ⟨u, h1 | h2, hu⟩
              · exact Or.inl ⟨u, h1, hu⟩
              · exact Or.inr ⟨u, h2, hu⟩
          | _ => simp
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di
          | _ => simp
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di
          | _ => simp
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di
          | _ => simp
      | bypass _ => simp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).unfiredLeaves dm = t.unfiredLeaves dm
  | t, dm => by
    unfold BackTree.unfiredLeaves BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false => cases t <;> rfl
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.unfiredLeaves_stripFiredPosts t₁ dl,
              BackTree.unfiredLeaves_stripFiredPosts t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.unfiredLeaves_stripFiredPosts t₁ dl,
              BackTree.unfiredLeaves_stripFiredPosts t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact BackTree.unfiredLeaves_stripFiredPosts t₀ di
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact BackTree.unfiredLeaves_stripFiredPosts t₀ di
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.unfiredLeaves_stripFiredPosts t₀ di
          | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.hasOwnedUnfired_stripFiredPosts {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) (t : BackTree ctx GF) (dm : BackDoneMask) :
    (t.stripFiredPosts dm).hasOwnedUnfired ownsLeaf dm = t.hasOwnedUnfired ownsLeaf dm := by
  apply Bool.eq_iff_iff.mpr
  simp only [BackTree.hasOwnedUnfired_eq_true_iff, BackTree.unfiredLeaves_stripFiredPosts]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_keys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).firedSet = t.firedSet ∧
      (t.stripFiredPosts dm).internalKeys = t.internalKeys ∧
      (t.stripFiredPosts dm).writtenKeys = t.writtenKeys ∧
      (t.stripFiredPosts dm).allOutKeys = t.allOutKeys ∧
      (t.stripFiredPosts dm).allOutKeyTree = t.allOutKeyTree ∧
      (t.stripFiredPosts dm).rawOwnedBypasses = t.rawOwnedBypasses ∧
      (t.stripFiredPosts dm).ownedBypasses = t.ownedBypasses ∧
      (t.stripFiredPosts dm).guardKeys = t.guardKeys ∧
      (t.stripFiredPosts dm).bypassReqs = t.bypassReqs ∧
      (t.stripFiredPosts dm).bypassGuardKeys = t.bypassGuardKeys
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_keys
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            obtain ⟨f1, i1, w1, o1, ot1, r1, ob1, g1, br1, _⟩ := t₁.stripFiredPosts_keys dl
            obtain ⟨f2, i2, w2, o2, ot2, r2, ob2, g2, br2, _⟩ := t₂.stripFiredPosts_keys dr
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
                BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
                BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
                f1, f2, i1, i2, w1, w2, o1, o2, ot1, ot2, r1, r2, ob1, ob2, g1, g2, br1, br2]
          | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            obtain ⟨f1, i1, w1, o1, ot1, r1, ob1, g1, br1, _⟩ := t₁.stripFiredPosts_keys dl
            obtain ⟨f2, i2, w2, o2, ot2, r2, ob2, g2, br2, _⟩ := t₂.stripFiredPosts_keys dr
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
                BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
                BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
                f1, f2, i1, i2, w1, w2, o1, o2, ot1, ot2, r1, r2, ob1, ob2, g1, g2, br1, br2]
          | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t₀.stripFiredPosts_keys di
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
                BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
                BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
                f, i, w, o, ot, r, ob, g, br]
          | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t₀.stripFiredPosts_keys di
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
                BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
                BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
                f, i, w, o, ot, r, ob, g, br]
          | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            obtain ⟨f, i, w, o, ot, r, ob, g, br, _⟩ := t₀.stripFiredPosts_keys di
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [BackTree.firedSet, BackTree.internalKeys, BackTree.writtenKeys,
                BackTree.allOutKeys, BackTree.allOutKeyTree, BackTree.rawOwnedBypasses,
                BackTree.ownedBypasses, BackTree.guardKeys, BackTree.bypassReqs, BackTree.bypassGuardKeys,
                f, i, w, o, ot, r, ob, g, br]
          | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | leaf _ | bypass _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_guardInKeys {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.guardInKeys = t.guardInKeys
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.guardInKeys,
      t₁.stripAllPosts_guardInKeys, t₂.stripAllPosts_guardInKeys]
  | .preWrap _ _ _ _ _ t => by
    have hr := t.stripAllPosts_keys.2.2.2.2.2.1
    simp [BackTree.stripAllPosts, BackTree.guardInKeys, hr, t.stripAllPosts_guardInKeys]
  | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => by
    simp [BackTree.stripAllPosts, BackTree.guardInKeys, t.stripAllPosts_guardInKeys]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_postOldOutPairs {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask), (t.stripFiredPosts dm).postOldOutPairs = t.postOldOutPairs
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_postOldOutPairs
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.postOldOutPairs,
              BackTree.stripFiredPosts_postOldOutPairs t₁ dl,
              BackTree.stripFiredPosts_postOldOutPairs t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.postOldOutPairs,
              BackTree.stripFiredPosts_postOldOutPairs t₁ dl,
              BackTree.stripFiredPosts_postOldOutPairs t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [BackTree.postOldOutPairs, BackTree.stripFiredPosts_postOldOutPairs t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.postOldOutPairs, BackTree.stripFiredPosts_postOldOutPairs t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            simp only [BackTree.postOldOutPairs, BackTree.stripFiredPosts_postOldOutPairs t₀ di]
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_guardInKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask), (t.stripFiredPosts dm).guardInKeys = t.guardInKeys
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_guardInKeys
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.guardInKeys,
              BackTree.stripFiredPosts_guardInKeys t₁ dl,
              BackTree.stripFiredPosts_guardInKeys t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.guardInKeys,
              BackTree.stripFiredPosts_guardInKeys t₁ dl,
              BackTree.stripFiredPosts_guardInKeys t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            have hr := (t₀.stripFiredPosts_keys di).2.2.2.2.2.1
            simp only [BackTree.guardInKeys, hr, BackTree.stripFiredPosts_guardInKeys t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.guardInKeys, BackTree.stripFiredPosts_guardInKeys t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            simp only [BackTree.guardInKeys, BackTree.stripFiredPosts_guardInKeys t₀ di]
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_zeroInFiredKeys {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).zeroInFiredKeys = t.zeroInFiredKeys
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_zeroInFiredKeys
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.zeroInFiredKeys,
              BackTree.stripFiredPosts_zeroInFiredKeys t₁ dl,
              BackTree.stripFiredPosts_zeroInFiredKeys t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.zeroInFiredKeys,
              BackTree.stripFiredPosts_zeroInFiredKeys t₁ dl,
              BackTree.stripFiredPosts_zeroInFiredKeys t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact BackTree.stripFiredPosts_zeroInFiredKeys t₀ di
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact BackTree.stripFiredPosts_zeroInFiredKeys t₀ di
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.stripFiredPosts_zeroInFiredKeys t₀ di
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Pure-mask structural match predicate tying `dm : BackDoneMask` to `t : BackTree`. -/
def BackDoneMask.Matches {ctx : PolyTyCtx Eff krate fd}
    (dm : BackDoneMask) (t : BackTree ctx GF) (done : Bool) : Prop :=
  dm.isDone = done ∧
  match dm, t with
  | .leaf _, .leaf _ => True
  | .compose _ dl dr, .compose t₁ t₂ => dl.Matches t₁ dl.isDone ∧ dr.Matches t₂ dr.isDone
  | .seq _ dl dr, .seq t₁ t₂ => dl.Matches t₁ dl.isDone ∧ dr.Matches t₂ dr.isDone
  | .preWrap _ di, .preWrap _ _ _ _ _ t₀ => di.Matches t₀ di.isDone
  | .postWrap _ di, .postWrap t₀ _ _ _ _ _ => di.Matches t₀ di.isDone
  | .scopedPreWrap _ di, .scopedPreWrap _ _ t₀ => di.Matches t₀ di.isDone
  | .bypass _, .bypass _ _ _ => True
  | _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.Matches.isDone {ctx : PolyTyCtx Eff krate fd}
    {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
    (h : dm.Matches t done) : dm.isDone = done := by
  unfold BackDoneMask.Matches at h; exact h.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.Matches.stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {dm : BackDoneMask} {s : BackTree ctx GF} {d : Bool},
      dm.Matches s d → dm.Matches s.stripAllPosts d
  | dm, s, d, hm => by
    induction dm generalizing s d with
    | leaf _ => cases s <;> exact hm
    | bypass _ => cases s <;> exact hm
    | compose _ _ _ ihl ihr =>
      cases s with | compose t₁ t₂ => exact ⟨hm.1, ihl t₁ _ hm.2.1, ihr t₂ _ hm.2.2⟩ | _ => exact False.elim hm.2
    | seq _ _ _ ihl ihr =>
      cases s with | seq t₁ t₂ => exact ⟨hm.1, ihl t₁ _ hm.2.1, ihr t₂ _ hm.2.2⟩ | _ => exact False.elim hm.2
    | preWrap _ _ ih =>
      cases s with | preWrap _ _ _ _ _ t₀ => exact ⟨hm.1, ih t₀ _ hm.2⟩ | _ => exact False.elim hm.2
    | postWrap _ _ ih =>
      cases s with | postWrap t₀ _ _ _ _ _ => exact ⟨hm.1, ih t₀ _ hm.2⟩ | _ => exact False.elim hm.2
    | scopedPreWrap _ _ ih =>
      cases s with | scopedPreWrap _ _ t₀ => exact ⟨hm.1, ih t₀ _ hm.2⟩ | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.Matches.stripFiredPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {d : Bool},
      dm.Matches t d → dm.Matches (t.stripFiredPosts dm) d
  | dm, t, d, hm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact BackDoneMask.Matches.stripAllPosts hm
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf _ | bypass _ => exact hm
      | compose d0 dl dr =>
        cases d0 with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            exact ⟨hm.1, BackDoneMask.Matches.stripFiredPosts hm.2.1, BackDoneMask.Matches.stripFiredPosts hm.2.2⟩
          | _ => exact False.elim hm.2
      | seq d0 dl dr =>
        cases d0 with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            exact ⟨hm.1, BackDoneMask.Matches.stripFiredPosts hm.2.1, BackDoneMask.Matches.stripFiredPosts hm.2.2⟩
          | _ => exact False.elim hm.2
      | preWrap d0 di =>
        cases d0 with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact ⟨hm.1, BackDoneMask.Matches.stripFiredPosts hm.2⟩
          | _ => exact False.elim hm.2
      | postWrap d0 di =>
        cases d0 with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact ⟨hm.1, BackDoneMask.Matches.stripFiredPosts hm.2⟩
          | _ => exact False.elim hm.2
      | scopedPreWrap d0 di =>
        cases d0 with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact ⟨hm.1, BackDoneMask.Matches.stripFiredPosts hm.2⟩
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_of_all_owned {ctx : PolyTyCtx Eff krate fd}
    (ownsLeaf : BackLeaf ctx GF → Bool) :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool},
      dm.Matches t done →
      (t.unfiredLeaves dm).all ownsLeaf = true →
      t.partitionForChild ownsLeaf dm = t
  | t, dm, _, hm, hall => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackTree.unfiredLeaves at hall; simp only [hd, Bool.false_eq_true, ↓reduceIte] at hall
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | leaf u => simp at hall; simp [hall] | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | bypass _ _ _ => rfl | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [List.all_append, Bool.and_eq_true] at hall; dsimp only
            rw [BackTree.partitionForChild_of_all_owned ownsLeaf hm.2.1 hall.1,
                BackTree.partitionForChild_of_all_owned ownsLeaf hm.2.2 hall.2]
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [List.all_append, Bool.and_eq_true] at hall; dsimp only
            rw [BackTree.partitionForChild_of_all_owned ownsLeaf hm.2.1 hall.1,
                BackTree.partitionForChild_of_all_owned ownsLeaf hm.2.2 hall.2]
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [hall, ↓reduceIte]
            rw [BackTree.partitionForChild_of_all_owned ownsLeaf hm.2 hall]
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [hall, ↓reduceIte]
            rw [BackTree.partitionForChild_of_all_owned ownsLeaf hm.2 hall]
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            dsimp only
            rw [BackTree.partitionForChild_of_all_owned ownsLeaf hm.2 hall]
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_all_true {ctx : PolyTyCtx Eff krate fd}
    {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool}
    (hm : dm.Matches t done) :
    t.partitionForChild (fun _ => true) dm = t :=
  BackTree.partitionForChild_of_all_owned (fun _ => true) hm (List.all_eq_true.mpr fun _ _ => rfl)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- All per-leaf and wrapper `BypassSig`s structurally embedded inside `t : BackTree`. -/
def BackTree.treeBypasses {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → List BypassSig
  | .leaf u => [{ firedKeys := u.firedSet, overOldPairs := [], idleInKeys := u.inKeys }]
  | .compose t₁ t₂ | .seq t₁ t₂ => t₁.treeBypasses ++ t₂.treeBypasses
  | .preWrap _ pNew _ pF _ t => preWrapBypassSig pF pNew :: t.treeBypasses
  | .postWrap t _ pOld pNew pOver _ => postWrapBypassSig pOld pNew pOver :: t.treeBypasses
  | .scopedPreWrap _ _ t => t.treeBypasses
  | .bypass _ _ _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.rawOwnedBypasses_sub_treeBypasses {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) {b : BypassSig}, b ∈ t.rawOwnedBypasses → b ∈ t.treeBypasses
  | .leaf _, _, hb => by
    simp only [BackTree.rawOwnedBypasses, List.mem_singleton] at hb; subst hb; exact .head _
  | .compose t₁ t₂, _, hb | .seq t₁ t₂, _, hb => by
    simp only [BackTree.rawOwnedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.treeBypasses, List.mem_append]
    exact hb.imp (fun h => rawOwnedBypasses_sub_treeBypasses t₁ h.1)
      (fun h => rawOwnedBypasses_sub_treeBypasses t₂ h.1)
  | .preWrap _ _ _ _ _ t₀, _, hb => by
    simp only [BackTree.rawOwnedBypasses, List.mem_cons, List.mem_filter] at hb
    rcases hb with rfl | ⟨h1, _⟩
    · exact .head _
    · exact .tail _ (rawOwnedBypasses_sub_treeBypasses t₀ h1)
  | .postWrap t₀ _ _ _ _ _, _, hb => by
    simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
    exact .tail _ (rawOwnedBypasses_sub_treeBypasses t₀ hb.1)
  | .scopedPreWrap _ _ t₀, _, hb => by
    simp only [BackTree.rawOwnedBypasses, List.mem_filter] at hb
    exact rawOwnedBypasses_sub_treeBypasses t₀ hb.1
  | .bypass _ _ _, _, hb => by cases hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.ownedBypasses_sub_treeBypasses {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) {b : BypassSig}, b ∈ t.ownedBypasses → b ∈ t.treeBypasses
  | .leaf _, _, hb | .bypass _ _ _, _, hb => by cases hb
  | .compose t₁ t₂, _, hb | .seq t₁ t₂, _, hb => by
    simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
    simp only [BackTree.treeBypasses, List.mem_append]
    exact hb.imp (fun h => ownedBypasses_sub_treeBypasses t₁ h.1)
      (fun h => ownedBypasses_sub_treeBypasses t₂ h.1)
  | .preWrap _ _ _ _ _ t₀, _, hb => by
    simp only [BackTree.ownedBypasses, List.mem_append, List.mem_filter] at hb
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact .tail _ (ownedBypasses_sub_treeBypasses t₀ h1)
    · exact .tail _ (rawOwnedBypasses_sub_treeBypasses t₀ h2)
  | .postWrap t₀ _ _ _ _ _, _, hb => by
    simp only [BackTree.ownedBypasses, List.mem_cons, List.mem_filter] at hb
    rcases hb with rfl | ⟨h1, _⟩
    · exact .head _
    · exact .tail _ (ownedBypasses_sub_treeBypasses t₀ h1)
  | .scopedPreWrap _ _ t₀, _, hb => by
    simp only [BackTree.ownedBypasses, List.mem_filter] at hb
    exact ownedBypasses_sub_treeBypasses t₀ hb.1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.treeBypasses_done_sub {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) {b : BypassSig},
      b ∈ t.treeBypasses →
      (∀ k ∈ b.firedKeys, k ∈ t.doneFiredKeys) ∧
      (∀ p ∈ b.overOldPairs, p ∈ t.postOldOutPairs)
  | .leaf _, _, hb => by
    simp only [BackTree.treeBypasses, List.mem_singleton] at hb; subst hb
    exact ⟨fun _ h => h, fun _ h => by cases h⟩
  | .bypass _ _ _, _, hb => by cases hb
  | .compose t₁ t₂, _, hb | .seq t₁ t₂, _, hb => by
    simp only [BackTree.treeBypasses, List.mem_append] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with h1 | h2
    · have ih := treeBypasses_done_sub t₁ h1
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
    · have ih := treeBypasses_done_sub t₂ h2
      exact ⟨fun k hk => Or.inr (ih.1 k hk), fun p hp => Or.inr (ih.2 p hp)⟩
  | .preWrap _ _ _ _ _ t₀, _, hb => by
    simp only [BackTree.treeBypasses, List.mem_cons] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with rfl | h0
    · exact ⟨fun k hk => Or.inl hk, fun _ hp => by cases hp⟩
    · have ih := treeBypasses_done_sub t₀ h0
      exact ⟨fun k hk => Or.inr (ih.1 k hk), ih.2⟩
  | .postWrap t₀ _ pOld pNew pOver _, _, hb => by
    simp only [BackTree.treeBypasses, List.mem_cons] at hb
    simp only [BackTree.doneFiredKeys, BackTree.postOldOutPairs, List.mem_append]
    rcases hb with rfl | h0
    · refine ⟨fun k hk => Or.inr hk, fun p hp => ?_⟩
      cases hp_ov : pOver.isEmpty <;>
        simp [postWrapBypassSig, hp_ov] at hp ⊢
      exact Or.inr hp
    · have ih := treeBypasses_done_sub t₀ h0
      exact ⟨fun k hk => Or.inl (ih.1 k hk), fun p hp => Or.inl (ih.2 p hp)⟩
  | .scopedPreWrap _ _ t₀, _, hb => treeBypasses_done_sub t₀ hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_treeBypasses {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.treeBypasses = t.treeBypasses
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp [BackTree.stripAllPosts, BackTree.treeBypasses,
      t₁.stripAllPosts_treeBypasses, t₂.stripAllPosts_treeBypasses]
  | .preWrap _ _ _ _ _ t₀ | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.stripAllPosts, BackTree.treeBypasses, t₀.stripAllPosts_treeBypasses]
  | .postWrap t₀ _ _ _ _ _ => by
    simp [BackTree.stripAllPosts, BackTree.treeBypasses, t₀.stripAllPosts_treeBypasses]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_treeBypasses {ctx : PolyTyCtx Eff krate fd} :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.stripFiredPosts dm).treeBypasses = t.treeBypasses
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_treeBypasses
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.treeBypasses,
              BackTree.stripFiredPosts_treeBypasses t₁ dl,
              BackTree.stripFiredPosts_treeBypasses t₂ dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.treeBypasses,
              BackTree.stripFiredPosts_treeBypasses t₁ dl,
              BackTree.stripFiredPosts_treeBypasses t₂ dr]
          | _ => rfl
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [BackTree.treeBypasses, BackTree.stripFiredPosts_treeBypasses t₀ di]
          | _ => rfl
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.treeBypasses, BackTree.stripFiredPosts_treeBypasses t₀ di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.stripFiredPosts_treeBypasses t₀ di
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_treeBypasses_sub {ctx : PolyTyCtx Eff krate fd}
    (owns : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask) {b : BypassSig},
      b ∈ (t.partitionForChild owns dm).treeBypasses → b ∈ t.treeBypasses
  | t, dm, b, hb => by
    unfold BackTree.partitionForChild at hb
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hb; exact hb
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hb
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            by_cases ho : owns u = true <;> simp only [ho, ↓reduceIte, Bool.false_eq_true, BackTree.treeBypasses] at hb ⊢
            · exact hb
            · cases hb
          | _ => exact hb
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false => exact hb
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.treeBypasses, List.mem_append] at hb ⊢
            exact hb.imp (partitionForChild_treeBypasses_sub owns t₁ dl)
              (partitionForChild_treeBypasses_sub owns t₂ dr)
          | _ => exact hb
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.treeBypasses, List.mem_append] at hb ⊢
            exact hb.imp (partitionForChild_treeBypasses_sub owns t₁ dl)
              (partitionForChild_treeBypasses_sub owns t₂ dr)
          | _ => exact hb
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hall, ↓reduceIte, Bool.false_eq_true, BackTree.treeBypasses,
                List.mem_cons, List.nil_append] at hb ⊢
            · exact hb.imp id (partitionForChild_treeBypasses_sub owns t₀ di)
            · exact Or.inr (partitionForChild_treeBypasses_sub owns t₀ di hb)
          | _ => exact hb
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            by_cases hall : (t₀.unfiredLeaves di).all owns = true <;>
              simp only [hall, ↓reduceIte, Bool.false_eq_true, BackTree.treeBypasses,
                List.mem_cons, List.append_nil] at hb ⊢
            · exact hb.imp id (partitionForChild_treeBypasses_sub owns t₀ di)
            · exact Or.inr (partitionForChild_treeBypasses_sub owns t₀ di hb)
          | _ => exact hb
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact partitionForChild_treeBypasses_sub owns t₀ di hb
          | _ => exact hb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stage1Post_sep_stripFiredPosts_allPost {ctx : PolyTyCtx Eff krate fd} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool},
      dm.Matches t done →
      iprop(t.stage1Post dm ∗ (t.stripFiredPosts dm).allPost) ⊣⊢@{IProp GF} t.allPost
  | t, dm, done, hm => by
    unfold BackTree.stage1Post BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]
      exact (BI.sep_congr .rfl t.stripAllPosts_allPost_emp).trans BI.sep_emp
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf _ => exact BI.emp_sep
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | bypass _ _ _ => exact BI.emp_sep
          | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | compose t₁ t₂ =>
            dsimp only [BackTree.allPost]
            have h1 := BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2.1
            have h2 := BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2.2
            exact BI.sep_sep_sep_comm.trans (BI.sep_congr h1 h2)
          | _ => exact False.elim hm.2
      | seq d dl dr =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | seq t₁ t₂ =>
            dsimp only [BackTree.allPost]
            have h1 := BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2.1
            have h2 := BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2.2
            exact BI.sep_sep_sep_comm.trans (BI.sep_congr h1 h2)
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact BackTree.stage1Post_sep_stripFiredPosts_allPost hm.2
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Canonical all-`true` mask matching `t` (`done = true`). -/
def BackTree.fullDoneMask {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → BackDoneMask
  | .leaf _ => .leaf true
  | .compose t₁ t₂ => .compose true t₁.fullDoneMask t₂.fullDoneMask
  | .seq t₁ t₂ => .seq true t₁.fullDoneMask t₂.fullDoneMask
  | .preWrap _ _ _ _ _ t₀ => .preWrap true t₀.fullDoneMask
  | .postWrap t₀ _ _ _ _ _ => .postWrap true t₀.fullDoneMask
  | .scopedPreWrap _ _ t₀ => .scopedPreWrap true t₀.fullDoneMask
  | .bypass _ _ _ => .bypass true

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.fullDoneMask_matches {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.fullDoneMask.Matches t true
  | .leaf _ | .bypass _ _ _ => ⟨rfl, trivial⟩
  | .compose t₁ t₂ => by
    have h1 := t₁.fullDoneMask_matches
    have h2 := t₂.fullDoneMask_matches
    exact ⟨rfl, h1.isDone ▸ h1, h2.isDone ▸ h2⟩
  | .seq t₁ t₂ => by
    have h1 := t₁.fullDoneMask_matches
    have h2 := t₂.fullDoneMask_matches
    exact ⟨rfl, h1.isDone ▸ h1, h2.isDone ▸ h2⟩
  | .preWrap _ _ _ _ _ t₀ => by
    have h := t₀.fullDoneMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩
  | .postWrap t₀ _ _ _ _ _ => by
    have h := t₀.fullDoneMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩
  | .scopedPreWrap _ _ t₀ => by
    have h := t₀.fullDoneMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.fullDoneMask_stripAllPosts {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.stripAllPosts.fullDoneMask = t.fullDoneMask
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ => by simp [BackTree.stripAllPosts, BackTree.fullDoneMask, t₁.fullDoneMask_stripAllPosts, t₂.fullDoneMask_stripAllPosts]
  | .seq t₁ t₂ => by simp [BackTree.stripAllPosts, BackTree.fullDoneMask, t₁.fullDoneMask_stripAllPosts, t₂.fullDoneMask_stripAllPosts]
  | .preWrap _ _ _ _ _ t₀ => by simp [BackTree.stripAllPosts, BackTree.fullDoneMask, t₀.fullDoneMask_stripAllPosts]
  | .postWrap t₀ _ _ _ _ _ => by simp [BackTree.stripAllPosts, BackTree.fullDoneMask, t₀.fullDoneMask_stripAllPosts]
  | .scopedPreWrap _ _ t₀ => by simp [BackTree.stripAllPosts, BackTree.fullDoneMask, t₀.fullDoneMask_stripAllPosts]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Structural all-`false` mask matching the constructor shape of `t` (no Iris proof needed). -/
def BackTree.falseMask {ctx : PolyTyCtx Eff krate fd} : BackTree ctx GF → BackDoneMask
  | .leaf _ => .leaf false
  | .compose t₁ t₂ => .compose false t₁.falseMask t₂.falseMask
  | .seq t₁ t₂ => .seq false t₁.falseMask t₂.falseMask
  | .preWrap _ _ _ _ _ t₀ => .preWrap false t₀.falseMask
  | .postWrap t₀ _ _ _ _ _ => .postWrap false t₀.falseMask
  | .scopedPreWrap _ _ t₀ => .scopedPreWrap false t₀.falseMask
  | .bypass _ _ _ => .bypass false

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.falseMask_matches {ctx : PolyTyCtx Eff krate fd} :
    ∀ t : BackTree ctx GF, t.falseMask.Matches t false
  | .leaf _ | .bypass _ _ _ => ⟨rfl, trivial⟩
  | .compose t₁ t₂ => by
    have h1 := t₁.falseMask_matches
    have h2 := t₂.falseMask_matches
    exact ⟨rfl, h1.isDone ▸ h1, h2.isDone ▸ h2⟩
  | .seq t₁ t₂ => by
    have h1 := t₁.falseMask_matches
    have h2 := t₂.falseMask_matches
    exact ⟨rfl, h1.isDone ▸ h1, h2.isDone ▸ h2⟩
  | .preWrap _ _ _ _ _ t₀ => by
    have h := t₀.falseMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩
  | .postWrap t₀ _ _ _ _ _ => by
    have h := t₀.falseMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩
  | .scopedPreWrap _ _ t₀ => by
    have h := t₀.falseMask_matches
    exact ⟨rfl, h.isDone ▸ h⟩

/-- Mask-synchronized `BackTreeRun` pinning every internal subtree boolean `d₁ = dl.isDone`,
    `d₂ = dr.isDone`, `d_t = di.isDone` to the completion mask `dm`. -/
noncomputable def BackTreeMaskRun (m : SlotValMap ctx) :
    BackTree ctx GF → BackDoneMask → BackKeyTree → BackKeyTree → Bool → IProp GF
  | t, dm, need, unemOut, true =>
    iprop(⌜dm.isDone = true ∧ dm.Matches t true⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true)
  | .leaf u, .leaf false, need, unemOut, false =>
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.leaf u) need unemOut false
  | .bypass fn sig internalKeys, .bypass false, need, unemOut, false =>
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig internalKeys) need unemOut false
  | .compose t₁ t₂, .compose false dl dr, need, unemOut, false =>
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree),
      ⌜need = .compose n₁ n₂ ∧ unemOut = .compose o₁ o₂ ∧ false = (dl.isDone && dr.isDone) ∧
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys)⌝ ∗
      BackTreeMaskRun m t₁ dl n₁ o₁ dl.isDone ∗ BackTreeMaskRun m t₂ dr n₂ o₂ dr.isDone)
  | .seq t₁ t₂, .seq false dl dr, need, unemOut, false =>
    iprop(∃ (n₁ n₂ o₁ o₂ : BackKeyTree),
      ⌜need = .seq n₁ n₂ ∧ unemOut = .seq o₁ o₂ ∧ false = (dl.isDone && dr.isDone) ∧
        (∀ k ∈ t₂.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ k ∈ t₁.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ b ∈ t₂.bypassReqs, b.DoneAt m ∨ b ∈ t₁.ownedBypasses ∨ b ∈ t₁.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₁.writtenKeys) ∧
        (∀ b ∈ t₁.bypassReqs, b.DoneAt m ∨ b ∈ t₂.ownedBypasses ∨ b ∈ t₂.rawOwnedBypasses ∨
          ∀ k ∈ b.guardKeys, m k = none → k ∉ t₂.writtenKeys) ∧
        (∀ p ∈ n₁.flatten, ∀ q ∈ t₂.allOutKeys, p.1 ≠ q.1) ∧
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst)⌝ ∗
      BackTreeMaskRun m t₁ dl n₁ o₁ dl.isDone ∗ BackTreeMaskRun m t₂ dr n₂ o₂ dr.isDone)
  | .preWrap pre preNewIn preOldIn preFired preInternal t₀, .preWrap false di, need, unemOut, false =>
    iprop(∃ (preConv : Bool) (n_ext n_t o_t : BackKeyTree),
      ⌜need = .preWrap preConv n_ext n_t ∧ unemOut = .preWrap false o_t o_t ∧
        (∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
        (preNewIn ≠ [] → preOldIn ≠ []) ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
        (preOldIn.map Prod.fst).Nodup ∧
        (∀ k ∈ preOldIn.map Prod.fst, k ∉ t₀.internalKeys ++ t₀.guardKeys) ∧
        (∀ p ∈ preOldIn, ∀ q ∈ t₀.allOutKeys, p.1 ≠ q.1) ∧
        (∀ p ∈ preOldIn, p.1 ∉ t₀.writtenKeys) ∧ (∀ p ∈ preNewIn, p.1 ∉ t₀.writtenKeys) ∧
        (∀ k ∈ preFired, k ∉ t₀.writtenKeys) ∧
        (preConv = false → SlotMapDisjoint m preFired ∧ (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
          (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
          (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
          (∀ b ∈ t₀.bypassReqs, b.DoneAt m ∨ ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
        (preConv = true → n_t = n_ext ∧ SlotMapAllFired m preFired ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
          (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t₀).ownedBypasses, BypassReady m b)) ∧
        (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
        (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
          (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
          SlotMapHasKeys m₀ preNewIn →
          ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧ SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
            (∀ k ∈ t₀.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
            (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))⌝ ∗
      (if preConv then iprop(emp) else
        □ iprop(∀ (m₀ m' : SlotValMap ctx),
          ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
            SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
          WireSlotBag env ctx bridge L γt slotRes preOldIn m')) ∗
      BackTreeMaskRun m t₀ di n_t o_t di.isDone)
  | .postWrap t₀ post postOldOut postNewOut postOverwrite postInternal, .postWrap false di, need, unemOut, false =>
    iprop(∃ (postConv : Bool) (n_t o_ext o_t : BackKeyTree),
      ⌜need = .postWrap false n_t n_t ∧ unemOut = .postWrap postConv o_ext o_t ∧
        postOldOut.length ≤ 1 ∧ (postNewOut ≠ [] → postOldOut ≠ []) ∧
        (postOldOut.map Prod.fst).Nodup ∧
        (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
        (∀ p ∈ postOldOut, p.1 ∉ t₀.internalKeys ++ t₀.guardInKeys) ∧
        (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postNewOut, p.1 ∉ t₀.internalKeys ∧ (p.1 ∈ t₀.firedSet → p.1 ∈ t₀.allOutKeys.map Prod.fst) ∧
          (postOverwrite.isEmpty = true → p.1 ∉ t₀.writtenKeys)) ∧
        (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
        (∀ p ∈ postOldOut, ∀ q ∈ t₀.allOutKeys, p.1 = q.1 → p = q) ∧
        (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t₀.allOutKeys.count p ≤ 1) ∧
        (∀ q, postOldOut.count q ≤ t₀.allOutKeys.count q) ∧
        (∀ q ∈ postNewOut, t₀.allOutKeys.count q ≤ postOldOut.count q) ∧
        (∀ p ∈ t₀.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
          ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
        (postConv = false → SlotMapDisjoint m (postOldOut.map Prod.fst) ∧
          SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
          (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
          (∀ q, o_t.flatten.count q ≤ t₀.allOutKeys.count q) ∧
          (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
          (∀ b ∈ t₀.bypassReqs, b.DoneAt m ∨ ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
        (postConv = true → o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t₀.allOutKeys.count q) ∧
          PostDoneIdem m post postOldOut postNewOut postOverwrite) ∧
        (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
        (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
        (∀ m₁ F, SlotMapDisjoint m₁ F →
          SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
          (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
          SlotMapHasKeys m₁ postOldOut →
          ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧ SlotMapDisjoint m₂ F ∧
            (∀ k ∈ t₀.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
            PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
            (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
              ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))⌝ ∗
      (if postConv then iprop(emp) else
        □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
          ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
            SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
            SlotMapHasKeys m₁ postOldOut⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
          WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) ∗
      BackTreeMaskRun m t₀ di n_t o_t di.isDone)
  | .scopedPreWrap wrapFn coercions t₀, .scopedPreWrap false di, need, unemOut, false =>
    iprop(∃ (n_ext n_t o_t : BackKeyTree) (cs_rem : List (BackSlotKey × SymTy × SymTy))
        (preOf : SlotValMap ctx → SlotValMap ctx) (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx),
      ⌜need = .scopedPreWrap n_ext n_t ∧ unemOut = .scopedPreWrap o_t o_t ∧
        (coercions.map Prod.fst).Nodup ∧ (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
        (∀ c ∈ coercions, c.1 ∉ t₀.internalKeys ++ t₀.writtenKeys ++ t₀.guardKeys) ∧
        (∀ c ∈ coercions, ∀ q ∈ t₀.allOutKeys, c.1 ≠ q.1) ∧
        (∀ b ∈ t₀.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
        (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
        (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
        (cs_rem.map Prod.fst).Nodup ∧ (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
        (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
        (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
              n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
        (∀ m₀, wrapFn m₀ = (do let m' ← t₀.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
        (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
        (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
        (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
          (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
          (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))⌝ ∗
      □ (∀ (m₀ : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
          ⌜∀ c ∈ cs, c ∈ coercions⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) m₀ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) (preOf m₀)) ∗
      □ (∀ (m₀ m' : SlotValMap ctx) (cs : List (BackSlotKey × SymTy × SymTy)),
          ⌜(∀ c ∈ cs, c ∈ coercions) ∧ SlotMapExtends (preOf m₀) m' ∧
            (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1)⌝ -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.2)) m' -∗
          WireSlotBag env ctx bridge L γt slotRes (cs.map fun c => (c.1, c.2.1)) (restoreOf m₀ m')) ∗
      BackTreeMaskRun m t₀ di n_t o_t di.isDone)
  | _, _, _, _, false => iprop(⌜False⌝)

private theorem BackTreeMaskRun_true_mpr (m : SlotValMap ctx) (t : BackTree ctx GF)
    (dm : BackDoneMask) (need unemOut : BackKeyTree) :
    iprop(⌜dm.isDone = true ∧ dm.Matches t true⌝ ∗
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true) ⊢@{IProp GF}
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut true := by
  conv => rhs; unfold BackTreeMaskRun

private theorem BackTreeMaskRun_leaf_false_mpr (m : SlotValMap ctx) (u : BackLeaf ctx GF)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.leaf u) need unemOut false ⊢@{IProp GF}
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m (.leaf u) (.leaf false) need unemOut false := by
  conv => rhs; unfold BackTreeMaskRun

private theorem BackTreeMaskRun_bypass_false_mpr (m : SlotValMap ctx)
    (fn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (sig : BypassSig) (ik : List BackSlotKey)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m (.bypass fn sig ik) need unemOut false ⊢@{IProp GF}
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m
        (.bypass fn sig ik) (.bypass false) need unemOut false := by
  conv => rhs; unfold BackTreeMaskRun

theorem BackTreeMaskRun.to_run :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (dm : BackDoneMask)
      (need unemOut : BackKeyTree) (done : Bool),
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        ⌜dm.Matches t done⌝ ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done
  | t, m, dm, need, unemOut, done => by
    cases done
    · cases t with
      | leaf u =>
        cases dm with
        | leaf d =>
          cases d
          · unfold BackTreeMaskRun; iintro H; isplitr
            · ipureintro; exact ⟨rfl, trivial⟩
            · iexact H
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | bypass fn sig ik =>
        cases dm with
        | bypass d =>
          cases d
          · unfold BackTreeMaskRun; iintro H; isplitr
            · ipureintro; exact ⟨rfl, trivial⟩
            · iexact H
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | compose t₁ t₂ =>
        cases dm with
        | compose d dl dr =>
          cases d
          · unfold BackTreeMaskRun
            iintro ⟨%n₁, %n₂, %o₁, %o₂, %hp, H1, H2⟩
            icases (BackTreeMaskRun.to_run t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hm1, H1'⟩
            icases (BackTreeMaskRun.to_run t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hm2, H2'⟩
            isplitr; · ipureintro; exact ⟨rfl, hm1, hm2⟩
            conv => rhs; unfold BackTreeRun
            iexists n₁, n₂, o₁, o₂, dl.isDone, dr.isDone
            isplitr; · ipureintro; exact hp
            iframe H1' H2'
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | seq t₁ t₂ =>
        cases dm with
        | seq d dl dr =>
          cases d
          · unfold BackTreeMaskRun
            iintro ⟨%n₁, %n₂, %o₁, %o₂, %hp, H1, H2⟩
            icases (BackTreeMaskRun.to_run t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hm1, H1'⟩
            icases (BackTreeMaskRun.to_run t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hm2, H2'⟩
            isplitr; · ipureintro; exact ⟨rfl, hm1, hm2⟩
            conv => rhs; unfold BackTreeRun
            iexists n₁, n₂, o₁, o₂, dl.isDone, dr.isDone
            isplitr; · ipureintro; exact hp
            iframe H1' H2'
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | preWrap pre pNew pOld pF pInt t₀ =>
        cases dm with
        | preWrap d di =>
          cases d
          · unfold BackTreeMaskRun
            iintro ⟨%conv, %n_ext, %n_t, %o_t, %hp, Hc, Ht⟩
            icases (BackTreeMaskRun.to_run t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hmi, Ht'⟩
            isplitr; · ipureintro; exact ⟨rfl, hmi⟩
            iapply (BackTreeRun_preWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
              pre pNew pOld pF pInt t₀ need unemOut)
            iexists conv, n_ext, n_t, o_t, di.isDone
            isplitr; · ipureintro; exact hp
            iframe Hc Ht'
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | postWrap t₀ post pOld pNew pOver pInt =>
        cases dm with
        | postWrap d di =>
          cases d
          · unfold BackTreeMaskRun
            iintro ⟨%conv, %n_t, %o_ext, %o_t, %hp, Hc, Ht⟩
            icases (BackTreeMaskRun.to_run t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hmi, Ht'⟩
            isplitr; · ipureintro; exact ⟨rfl, hmi⟩
            iapply (BackTreeRun_postWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
              t₀ post pOld pNew pOver pInt need unemOut)
            iexists conv, n_t, o_ext, o_t, di.isDone
            isplitr; · ipureintro; exact hp
            iframe Hc Ht'
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
      | scopedPreWrap wrapFn cs t₀ =>
        cases dm with
        | scopedPreWrap d di =>
          cases d
          · unfold BackTreeMaskRun
            iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
            icases (BackTreeMaskRun.to_run t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hmi, Ht'⟩
            isplitr; · ipureintro; exact ⟨rfl, hmi⟩
            iapply (BackTreeRun_scopedPreWrap_false_mpr env ctx bridge L γt slotRes MSpecs m
              wrapFn cs t₀ need unemOut)
            iexists n_ext, n_t, o_t, di.isDone, cs_rem, preOf, restoreOf
            isplitr; · ipureintro; exact hp
            isplitl []; · imodintro; iexact Hf
            isplitl []; · imodintro; iexact Hb
            iexact Ht'
          · unfold BackTreeMaskRun; iintro %hf; cases hf
        | _ => unfold BackTreeMaskRun; iintro %hf; cases hf
    · unfold BackTreeMaskRun; iintro ⟨%⟨_, hmt⟩, H⟩; isplitr
      · ipureintro; exact hmt
      · iexact H

theorem BackTreeMaskRun.of_run :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool),
      BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
        ∃ dm : BackDoneMask, ⌜dm.Matches t done⌝ ∗
          BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done
  | .leaf u, m, need, unemOut, false => by
    iintro H; iexists (.leaf false); isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    iapply (BackTreeMaskRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m u need unemOut); iexact H
  | .bypass fn sig ik, m, need, unemOut, false => by
    iintro H; iexists (.bypass false); isplitr; · ipureintro; exact ⟨rfl, trivial⟩
    iapply (BackTreeMaskRun_bypass_false_mpr env ctx bridge L γt slotRes MSpecs m fn sig ik need unemOut); iexact H
  | .compose t₁ t₂, m, need, unemOut, false => by
    conv => lhs; unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.of_run t₁ m n₁ o₁ d₁) $$ H1 with ⟨%dl, %hml, H1'⟩
    icases (BackTreeMaskRun.of_run t₂ m n₂ o₂ d₂) $$ H2 with ⟨%dr, %hmr, H2'⟩
    have hdl : dl.isDone = d₁ := hml.isDone
    have hdr : dr.isDone = d₂ := hmr.isDone
    iexists (.compose false dl dr)
    isplitr; · ipureintro; exact ⟨rfl, hdl ▸ hml, hdr ▸ hmr⟩
    conv => rhs; unfold BackTreeMaskRun
    iexists n₁, n₂, o₁, o₂
    isplitr; · ipureintro; exact ⟨rfl, rfl, (hdl ▸ hdr ▸ hbool), hp⟩
    isplitl [H1']; · rw [hdl]; iexact H1'
    rw [hdr]; iexact H2'
  | .seq t₁ t₂, m, need, unemOut, false => by
    conv => lhs; unfold BackTreeRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.of_run t₁ m n₁ o₁ d₁) $$ H1 with ⟨%dl, %hml, H1'⟩
    icases (BackTreeMaskRun.of_run t₂ m n₂ o₂ d₂) $$ H2 with ⟨%dr, %hmr, H2'⟩
    have hdl : dl.isDone = d₁ := hml.isDone
    have hdr : dr.isDone = d₂ := hmr.isDone
    iexists (.seq false dl dr)
    isplitr; · ipureintro; exact ⟨rfl, hdl ▸ hml, hdr ▸ hmr⟩
    conv => rhs; unfold BackTreeMaskRun
    iexists n₁, n₂, o₁, o₂
    isplitr; · ipureintro; exact ⟨rfl, rfl, (hdl ▸ hdr ▸ hbool), hp⟩
    isplitl [H1']; · rw [hdl]; iexact H1'
    rw [hdr]; iexact H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, need, unemOut, false => by
    refine (BackTreeRun_preWrap_false env ctx bridge L γt slotRes MSpecs m pre pNew pOld pF pInt t₀ need unemOut).trans ?_
    iintro ⟨%conv, %n_ext, %n_t, %o_t, %d_t, %hp, Hc, Ht⟩
    icases (BackTreeMaskRun.of_run t₀ m n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Ht'⟩
    have hdi : di.isDone = d_t := hmi.isDone
    iexists (.preWrap false di)
    isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
    conv => rhs; unfold BackTreeMaskRun
    iexists conv, n_ext, n_t, o_t
    isplitr; · ipureintro; exact hp
    isplitl [Hc]; · iexact Hc
    rw [hdi]; iexact Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, need, unemOut, false => by
    refine (BackTreeRun_postWrap_false env ctx bridge L γt slotRes MSpecs m t₀ post pOld pNew pOver pInt need unemOut).trans ?_
    iintro ⟨%conv, %n_t, %o_ext, %o_t, %d_t, %hp, Hc, Ht⟩
    icases (BackTreeMaskRun.of_run t₀ m n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Ht'⟩
    have hdi : di.isDone = d_t := hmi.isDone
    iexists (.postWrap false di)
    isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
    conv => rhs; unfold BackTreeMaskRun
    iexists conv, n_t, o_ext, o_t
    isplitr; · ipureintro; exact hp
    isplitl [Hc]; · iexact Hc
    rw [hdi]; iexact Ht'
  | .scopedPreWrap wrapFn cs t₀, m, need, unemOut, false => by
    refine (BackTreeRun_scopedPreWrap_false env ctx bridge L γt slotRes MSpecs m wrapFn cs t₀ need unemOut).trans ?_
    iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf, %hp, #Hf, #Hb, Ht⟩
    icases (BackTreeMaskRun.of_run t₀ m n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Ht'⟩
    have hdi : di.isDone = d_t := hmi.isDone
    iexists (.scopedPreWrap false di)
    isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
    conv => rhs; unfold BackTreeMaskRun
    iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf
    isplitr; · ipureintro; exact hp
    isplitl []; · imodintro; iexact Hf
    isplitl []; · imodintro; iexact Hb
    rw [hdi]; iexact Ht'
  | t, m, need, unemOut, true => by
    iintro H
    iexists t.fullDoneMask
    isplitr; · ipureintro; exact t.fullDoneMask_matches
    iapply (BackTreeMaskRun_true_mpr env ctx bridge L γt slotRes MSpecs m t t.fullDoneMask need unemOut)
    isplitr; · ipureintro; exact ⟨t.fullDoneMask_matches.isDone, t.fullDoneMask_matches⟩
    iexact H

private theorem BackTreeRun_stripFiredPosts_mask_true (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut true ⊢@{IProp GF}
      ∃ dm : BackDoneMask, ⌜dm.Matches t true⌝ ∗ t.stage1Post dm ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m (t.stripFiredPosts dm) dm need unemOut true := by
  iintro Hrun
  icases (BackTreeRun_stripAllPosts_true env ctx bridge L γt slotRes MSpecs t m need unemOut) $$ Hrun with ⟨Hp, Hst⟩
  iexists t.fullDoneMask
  isplitr; · ipureintro; exact t.fullDoneMask_matches
  have hfd := t.fullDoneMask_matches.isDone
  isplitl [Hp]; · unfold BackTree.stage1Post; simp only [hfd, ↓reduceIte]; iexact Hp
  unfold BackTree.stripFiredPosts; simp only [hfd, ↓reduceIte]
  iapply (BackTreeMaskRun_true_mpr env ctx bridge L γt slotRes MSpecs m t.stripAllPosts t.fullDoneMask need unemOut)
  isplitr
  · ipureintro; refine ⟨hfd, ?_⟩
    have hm := t.stripAllPosts.fullDoneMask_matches
    rw [t.fullDoneMask_stripAllPosts] at hm; exact hm
  · iexact Hst

/-- Extract `dm : BackDoneMask`, `t.stage1Post dm`, and mask-synchronized `BackTreeMaskRun`
    from any `BackTreeRun`, leaving a post-stripped `BackTreeRun`. -/
theorem BackTreeRun_stripFiredPosts_mask (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ∃ dm : BackDoneMask,
        ⌜dm.Matches t done⌝ ∗
        t.stage1Post dm ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m (t.stripFiredPosts dm) dm need unemOut done := by
  induction t generalizing need unemOut done with
  | leaf u =>
    cases done
    · iintro Hrun
      iexists (.leaf false)
      isplitr; · ipureintro; exact ⟨rfl, trivial⟩
      isplitl []; · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]; itrivial
      simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
      iapply (BackTreeMaskRun_leaf_false_mpr env ctx bridge L γt slotRes MSpecs m u need unemOut); iexact Hrun
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs (.leaf u) m need unemOut
  | compose t₁ t₂ ih₁ ih₂ =>
    cases done
    · conv => lhs; unfold BackTreeRun
      iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21, hb12, hb21⟩, H1, H2⟩
      icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%dl, %hml, Hp1, H1'⟩
      icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%dr, %hmr, Hp2, H2'⟩
      have hdl : dl.isDone = d₁ := hml.isDone
      have hdr : dr.isDone = d₂ := hmr.isDone
      obtain ⟨_, _, w1, _, _, r1, ob1, g1, br1, _⟩ := t₁.stripFiredPosts_keys dl
      obtain ⟨_, _, w2, _, _, r2, ob2, g2, br2, _⟩ := t₂.stripFiredPosts_keys dr
      iexists (.compose false dl dr)
      isplitr; · ipureintro; exact ⟨rfl, ⟨hdl ▸ hml, hdr ▸ hmr⟩⟩
      isplitl [Hp1 Hp2]
      · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        iframe Hp1 Hp2
      · simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; unfold BackTreeMaskRun
        iexists n₁, n₂, o₁, o₂
        isplitr
        · ipureintro
          refine ⟨rfl, rfl, (hdl ▸ hdr ▸ hbool), ?_, ?_, ?_, ?_⟩
          · simpa only [g2, w1] using hd12
          · simpa only [g1, w2] using hd21
          · intro b hb
            rcases hb12 b (by simpa only [br2] using hb) with hdone | hown | hraw | hdisj
            · exact Or.inl hdone
            · exact Or.inr (Or.inl (by simpa only [ob1] using hown))
            · exact Or.inr (Or.inr (Or.inl (by simpa only [r1] using hraw)))
            · exact Or.inr (Or.inr (Or.inr (fun k hk hm => by simpa only [w1] using hdisj k hk hm)))
          · intro b hb
            rcases hb21 b (by simpa only [br1] using hb) with hdone | hown | hraw | hdisj
            · exact Or.inl hdone
            · exact Or.inr (Or.inl (by simpa only [ob2] using hown))
            · exact Or.inr (Or.inr (Or.inl (by simpa only [r2] using hraw)))
            · exact Or.inr (Or.inr (Or.inr (fun k hk hm => by simpa only [w2] using hdisj k hk hm)))
        isplitl [H1']; · rw [hdl]; iexact H1'
        rw [hdr]; iexact H2'
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs (.compose t₁ t₂) m need unemOut
  | seq t₁ t₂ ih₁ ih₂ =>
    cases done
    · conv => lhs; unfold BackTreeRun
      iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hbool, hd12, hd21, hb12, hb21, hn1o2, hi1o2⟩, H1, H2⟩
      icases (ih₁ n₁ o₁ d₁) $$ H1 with ⟨%dl, %hml, Hp1, H1'⟩
      icases (ih₂ n₂ o₂ d₂) $$ H2 with ⟨%dr, %hmr, Hp2, H2'⟩
      obtain ⟨_, i1, w1, o1, _, r1, ob1, g1, br1, _⟩ := t₁.stripFiredPosts_keys dl
      obtain ⟨_, i2, w2, o2, _, r2, ob2, g2, br2, _⟩ := t₂.stripFiredPosts_keys dr
      have hdl : dl.isDone = d₁ := hml.isDone
      have hdr : dr.isDone = d₂ := hmr.isDone
      iexists (.seq false dl dr)
      isplitr; · ipureintro; exact ⟨rfl, hdl ▸ hml, hdr ▸ hmr⟩
      isplitl [Hp1 Hp2]
      · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        iframe Hp1 Hp2
      · simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; unfold BackTreeMaskRun
        iexists n₁, n₂, o₁, o₂
        isplitr
        · ipureintro
          refine ⟨rfl, rfl, (hdl ▸ hdr ▸ hbool), ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa only [g2, w1] using hd12
          · simpa only [g1, w2] using hd21
          · intro b hb
            rcases hb12 b (by simpa only [br2] using hb) with hdone | hown | hraw | hdisj
            · exact Or.inl hdone
            · exact Or.inr (Or.inl (by simpa only [ob1] using hown))
            · exact Or.inr (Or.inr (Or.inl (by simpa only [r1] using hraw)))
            · exact Or.inr (Or.inr (Or.inr (fun k hk hm => by simpa only [w1] using hdisj k hk hm)))
          · intro b hb
            rcases hb21 b (by simpa only [br1] using hb) with hdone | hown | hraw | hdisj
            · exact Or.inl hdone
            · exact Or.inr (Or.inl (by simpa only [ob2] using hown))
            · exact Or.inr (Or.inr (Or.inl (by simpa only [r2] using hraw)))
            · exact Or.inr (Or.inr (Or.inr (fun k hk hm => by simpa only [w2] using hdisj k hk hm)))
          · simpa only [o2] using hn1o2
          · simpa only [i1, o2] using hi1o2
        isplitl [H1']; · rw [hdl]; iexact H1'
        rw [hdr]; iexact H2'
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs (.seq t₁ t₂) m need unemOut
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    cases done
    · iintro Hrun
      icases (BackTreeRun_preWrap_false env ctx bridge L γt slotRes MSpecs m pre preNewIn preOldIn preFired preInternal t need unemOut) $$
        Hrun with ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, h1, hne_in, h2, h3, h4, h5, h6, h7, hf, ht, hno, hok⟩, Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Hpi, Ht'⟩
      have hdi : di.isDone = d_t := hmi.isDone
      obtain ⟨f, i, w, o, _, r, ob, g, br, _⟩ := t.stripFiredPosts_keys di
      iexists (.preWrap false di)
      isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
      isplitl [Hpi]
      · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]; iexact Hpi
      · simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; unfold BackTreeMaskRun
        iexists preConv, n_ext, n_t, o_t
        isplitr
        · ipureintro
          refine ⟨hn, ho, h1, hne_in, h2, h3, (by simpa only [i, g] using h4), (by simpa only [o] using h5),
            (by simpa only [w] using h6), (by simpa only [w] using h7),
            (by simpa only [w] using hf),
            (fun hc => let hfc := ht hc; ⟨hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2.1,
              fun b hb => hfc.2.2.2.2 b (by simpa only [br] using hb)⟩), ?_, hok.1, ?_⟩
          · intro hc
            obtain ⟨ha, hb, hid, hown⟩ := hno hc
            refine ⟨ha, hb, hid, ?_⟩
            simpa only [BackTree.ownedBypasses, r, ob] using hown
          · intro m₀ F hF1 hF2 hF3 hhas
            obtain ⟨m', ha, hb, hc, hd, he, hxt⟩ := hok.2 m₀ F hF1 hF2 hF3 hhas
            exact ⟨m', ha, hb, hc, hd, (by simpa only [g] using he), hxt⟩
        isplitl [Hconv]; · iexact Hconv
        rw [hdi]; iexact Ht'
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs
        (.preWrap pre preNewIn preOldIn preFired preInternal t) m need unemOut
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    cases done
    · iintro Hrun
      icases (BackTreeRun_postWrap_false env ctx bridge L γt slotRes MSpecs m t post postOldOut postNewOut postOverwrite postInternal need unemOut) $$
        Hrun with ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨hn, ho, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, h2ao, h2no, hno_coll, hf, ht, hno, hno_done, hok⟩, Hconv, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Hpi, Ht'⟩
      have hdi : di.isDone = d_t := hmi.isDone
      obtain ⟨f, i, w, o, _, _, _, g, br, _⟩ := t.stripFiredPosts_keys di
      have hgi := t.stripFiredPosts_guardInKeys di
      have hpo := t.stripFiredPosts_postOldOutPairs di
      iexists (.postWrap false di)
      isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
      isplitl [Hpi]
      · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]; iexact Hpi
      · simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; unfold BackTreeMaskRun
        iexists postConv, n_t, o_ext, o_t
        isplitr
        · ipureintro
          refine ⟨hn, ho, hlen, hne, hnd, h1, (by simpa only [i, hgi] using h2), h2n,
            (by simpa only [i, f, o, w] using h2ni), h2n2, (by simpa only [o] using h2o),
            (by simpa only [o] using h2ov),
            (by simpa only [o] using h2ao), (by simpa only [o] using h2no),
            (by simpa only [hpo] using hno_coll),
            (fun hc => let h := hf hc; ⟨h.1, h.2.1, h.2.2.1, (by simpa only [o] using h.2.2.2.1),
              h.2.2.2.2.1, fun b hb => h.2.2.2.2.2 b (by simpa only [br] using hb)⟩), ?_, hno, hno_done, ?_⟩
          · intro hc; obtain ⟨ha, hb, hid⟩ := ht hc
            exact ⟨ha, (by simpa only [o] using hb), hid⟩
          · intro m₁ F hF1 hF2 hF3 hhas
            obtain ⟨m₂, ha, hb, hc, hd, he, hov2⟩ := hok m₁ F hF1 hF2 hF3 hhas
            exact ⟨m₂, ha, hb, hc, (by simpa only [g] using hd), he, hov2⟩
        isplitl [Hconv]; · iexact Hconv
        rw [hdi]; iexact Ht'
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs
        (.postWrap t post postOldOut postNewOut postOverwrite postInternal) m need unemOut
  | scopedPreWrap wrapFn coercions t ih =>
    cases done
    · iintro Hrun
      icases (BackTreeRun_scopedPreWrap_false env ctx bridge L γt slotRes MSpecs m wrapFn coercions t need unemOut) $$
        Hrun with ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
          %⟨hn, ho, h1, h1ne, h2, h3, hbp, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, #Hf, #Hb, Ht⟩
      icases (ih n_t o_t d_t) $$ Ht with ⟨%di, %hmi, Hpi, Ht'⟩
      have hdi : di.isDone = d_t := hmi.isDone
      obtain ⟨_, i, w, o, _, _, _, g, br, _⟩ := t.stripFiredPosts_keys di
      iexists (.scopedPreWrap false di)
      isplitr; · ipureintro; exact ⟨rfl, hdi ▸ hmi⟩
      isplitl [Hpi]
      · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]; iexact Hpi
      · simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
        conv => rhs; unfold BackTreeMaskRun
        iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf
        isplitr
        · ipureintro
          refine ⟨hn, ho, h1, h1ne, (by simpa only [i, w, g] using h2), (by simpa only [o] using h3),
            (by simpa only [br] using hbp), h4, h5, h6, h7, h8, h9, ?_, h11, h12, h13⟩
          intro m₀; rw [t.stripFiredPosts_fn di]; exact h10 m₀
        isplitl []; · imodintro; iexact Hf
        isplitl []; · imodintro; iexact Hb
        rw [hdi]; iexact Ht'
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs
        (.scopedPreWrap wrapFn coercions t) m need unemOut
  | bypass fn sig internalKeys =>
    cases done
    · iintro Hrun
      iexists (.bypass false)
      isplitr; · ipureintro; exact ⟨rfl, trivial⟩
      isplitl []; · simp only [BackTree.stage1Post, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]; itrivial
      simp only [BackTree.stripFiredPosts, BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
      iapply (BackTreeMaskRun_bypass_false_mpr env ctx bridge L γt slotRes MSpecs m fn sig internalKeys need unemOut); iexact Hrun
    · exact BackTreeRun_stripFiredPosts_mask_true env ctx bridge L γt slotRes MSpecs (.bypass fn sig internalKeys) m need unemOut

/-- Extract `dm : BackDoneMask` and `t.stage1Post dm` from any `BackTreeRun`, leaving a
    post-stripped `BackTreeRun` (`post := emp` on every `done = true` leaf/subtree). -/
theorem BackTreeRun_stripFiredPosts (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ∃ dm : BackDoneMask,
        ⌜dm.Matches t done⌝ ∗
        t.stage1Post dm ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m (t.stripFiredPosts dm) need unemOut done := by
  refine (BackTreeRun_stripFiredPosts_mask env ctx bridge L γt slotRes MSpecs t m need unemOut done).trans ?_
  iintro ⟨%dm, %hm, Hp, Hm⟩
  icases (BackTreeMaskRun.to_run env ctx bridge L γt slotRes MSpecs (t.stripFiredPosts dm) m dm need unemOut done) $$ Hm with ⟨_, Hr⟩
  iexists dm; isplitr; · ipureintro; exact hm
  iframe Hp Hr

/-- Single-child (`|childIds| = 1`) Stage-1 post extraction & partition: no `.bypass`,
    no duplication, and zero extra structural assumptions on `t`. -/
theorem BackTree_partition_single (t : BackTree ctx GF) (m : SlotValMap ctx)
    (need unemOut : BackKeyTree) (done : Bool) :
    BackTreeRun env ctx bridge L γt slotRes MSpecs m t need unemOut done ⊢@{IProp GF}
      ∃ dm : BackDoneMask,
        ⌜dm.Matches t done ∧
          (t.stripFiredPosts dm).fn = t.fn ∧
          (t.stripFiredPosts dm).partitionForChild (fun _ => true) dm = t.stripFiredPosts dm⌝ ∗
        t.stage1Post dm ∗
        BackTreeRun env ctx bridge L γt slotRes MSpecs m (t.stripFiredPosts dm) need unemOut done := by
  refine (BackTreeRun_stripFiredPosts env ctx bridge L γt slotRes MSpecs t m need unemOut done).trans ?_
  iintro ⟨%dm, %hmatch, Hstage1, Hrun⟩
  iexists dm
  isplitr
  · ipureintro
    exact ⟨hmatch, t.stripFiredPosts_fn dm,
      (t.stripFiredPosts dm).partitionForChild_all_true (BackDoneMask.Matches.stripFiredPosts hmatch)⟩
  iframe Hstage1 Hrun

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Runtime map-and-key consistency tying `dm : BackDoneMask` to `(m, t, need, unemOut)`:
    rules out stale syntactic masks like `t.falseMask` on leaves that already fired in Stage 1. -/
def BackDoneMask.ConsistentWith {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) :
    BackDoneMask → BackTree ctx GF → BackKeyTree → BackKeyTree → Prop
  | dm, t, need, unemOut =>
    if dm.isDone then
      SlotMapAllFired m t.firedSet ∧ need.flatten = [] ∧ unemOut.flatten = [] ∧
      (∀ b ∈ t.rawOwnedBypasses ++ t.ownedBypasses, b.DoneAt m)
    else
      match dm, t, need, unemOut with
      | .leaf false, .leaf u, _, _ =>
        SlotMapDisjoint m u.firedSet ∧ need = .leaf u.inKeys ∧ unemOut = .leaf u.outKeys
      | .bypass false, .bypass _ _ _, _, _ =>
        need = .leaf [] ∧ unemOut = .leaf []
      | .compose false dl dr, .compose t₁ t₂, .compose n₁ n₂, .compose o₁ o₂ =>
        dl.ConsistentWith m t₁ n₁ o₁ ∧ dr.ConsistentWith m t₂ n₂ o₂
      | .seq false dl dr, .seq t₁ t₂, .seq n₁ n₂, .seq o₁ o₂ =>
        dl.ConsistentWith m t₁ n₁ o₁ ∧ dr.ConsistentWith m t₂ n₂ o₂
      | .preWrap false di, .preWrap _ preNewIn preOldIn preFired _ t₀,
          .preWrap preConv n_ext n_t, .preWrap co o_ext o_t =>
        (co = false ∧ o_ext = o_t) ∧
        (preNewIn ≠ [] → preOldIn ≠ []) ∧
        (preConv = false → SlotMapDisjoint m preFired ∧
          (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
          (∀ q, preNewIn.count q ≤ n_ext.flatten.count q) ∧
          (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
          (∀ p ∈ preNewIn, p ∈ n_ext.flatten)) ∧
        (preConv = true → n_t = n_ext ∧ SlotMapAllFired m preFired) ∧
        di.ConsistentWith m t₀ n_t o_t
      | .postWrap false di, .postWrap t₀ _ postOldOut postNewOut postOverwrite _,
          .postWrap cn n_ext n_t, .postWrap postConv o_ext o_t =>
        (cn = false ∧ n_ext = n_t) ∧
        (postNewOut ≠ [] → postOldOut ≠ []) ∧
        (postConv = false → SlotMapDisjoint m (postOldOut.map Prod.fst) ∧
          SlotMapDisjoint m (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
          (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
          (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q)) ∧
        (postConv = true → o_ext = o_t ∧
          ((postOverwrite = [] ∧ SlotMapAllFired m (postNewOut.map Prod.fst)) ∨
           (postOverwrite ≠ [] ∧ postOldOut ≠ [] ∧ SlotMapOverwritten m postOldOut))) ∧
        di.ConsistentWith m t₀ n_t o_t
      | .scopedPreWrap false di, .scopedPreWrap _ coercions t₀,
          .scopedPreWrap n_ext n_t, .scopedPreWrap o_ext o_t =>
        o_ext = o_t ∧
        (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → (c.1, c.2.1) ∈ n_ext.flatten) ∧
        (coercions.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false →
          ∀ q, n_ext.flatten.count q = n_t.flatten.count q) ∧
        di.ConsistentWith m t₀ n_t o_t
      | _, _, _, _ => False

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.ConsistentWith.stripAllPosts {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    dm.ConsistentWith m t.stripAllPosts need unemOut ↔ dm.ConsistentWith m t need unemOut := by
  induction dm generalizing t need unemOut with
  | leaf d =>
    cases d
    · cases t <;> simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripAllPosts,
        BackLeaf.stripPost]
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | bypass d =>
    cases d
    · cases t <;> simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripAllPosts]
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | compose d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr (ihl _ _ _) (ihr _ _ _)
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | seq d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr (ihl _ _ _) (ihr _ _ _)
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | preWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | postWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | scopedPreWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _)))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, t.stripAllPosts_keys.1,
        t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.ConsistentWith.stripFiredPosts {ctx : PolyTyCtx Eff krate fd}
    (m : SlotValMap ctx) (dm : BackDoneMask) (t : BackTree ctx GF) (need unemOut : BackKeyTree) :
    dm.ConsistentWith m (t.stripFiredPosts dm) need unemOut ↔ dm.ConsistentWith m t need unemOut := by
  induction dm generalizing t need unemOut with
  | leaf d =>
    cases d
    · cases t <;> simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | bypass d =>
    cases d
    · cases t <;> simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts]
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | compose d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr (ihl _ _ _) (ihr _ _ _)
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | seq d dl dr ihl ihr =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr (ihl _ _ _) (ihr _ _ _)
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | preWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | postWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _))))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]
  | scopedPreWrap d di ih =>
    cases d
    · cases t <;> cases need <;> cases unemOut <;>
        first | rfl | exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _ _)))
    · simp [BackDoneMask.ConsistentWith, BackDoneMask.isDone, BackTree.stripFiredPosts,
        t.stripAllPosts_keys.1, t.stripAllPosts_keys.2.2.2.2.2.1, t.stripAllPosts_keys.2.2.2.2.2.2.1]

theorem BackTreeMaskRun.consistentWith :
    ∀ (t : BackTree ctx GF) (m : SlotValMap ctx) (dm : BackDoneMask)
      (need unemOut : BackKeyTree) (done : Bool),
      BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done ⊢@{IProp GF}
        ⌜dm.ConsistentWith m t need unemOut⌝ ∗
        BackTreeMaskRun env ctx bridge L γt slotRes MSpecs m t dm need unemOut done
  | t, m, dm, need, unemOut, true => by
    unfold BackTreeMaskRun
    iintro ⟨%⟨hd, hm⟩, Hrun⟩
    icases (BackTreeRun_done_idem_self env ctx bridge L γt slotRes MSpecs t m need unemOut) $$ Hrun with
      ⟨%⟨hn, ho, hall, hov, _⟩, Hrun'⟩
    have hall_f : SlotMapAllFired m t.firedSet :=
      fun k hk => hall k (t.firedSet_sub_doneFiredKeys hk)
    have hdone_bp : ∀ b ∈ t.rawOwnedBypasses ++ t.ownedBypasses, b.DoneAt m := fun b hb =>
      ⟨fun k hk => hall k ((t.rawOwnedBypasses_done_sub hb).1 k hk),
       fun p hp => hov p ((t.rawOwnedBypasses_done_sub hb).2 p hp)⟩
    isplitr
    · ipureintro; unfold BackDoneMask.ConsistentWith; simp only [hd, ↓reduceIte]; exact ⟨hall_f, hn, ho, hdone_bp⟩
    · isplitr; · ipureintro; exact ⟨hd, hm⟩
      · iexact Hrun'
  | .leaf u, m, .leaf false, need, unemOut, false => by
    unfold BackTreeMaskRun BackTreeRun BackDoneMask.ConsistentWith
    simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨%⟨hn, ho, hdisj⟩, Hheld, Hspec⟩
    isplitr; · ipureintro; exact ⟨hdisj, hn, ho⟩
    isplitr; · ipureintro; exact ⟨hn, ho, hdisj⟩
    iframe Hheld Hspec
  | .bypass fn sig ik, m, .bypass false, need, unemOut, false => by
    unfold BackTreeMaskRun BackTreeRun BackDoneMask.ConsistentWith
    simp only [BackDoneMask.isDone, Bool.false_eq_true, ↓reduceIte]
    iintro %⟨hn, ho, hp⟩
    isplitr; · ipureintro; exact ⟨hn, ho⟩
    ipureintro; exact ⟨hn, ho, hp⟩
  | .compose t₁ t₂, m, .compose false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.consistentWith t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hc1, H1'⟩
    icases (BackTreeMaskRun.consistentWith t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hc2, H2'⟩
    isplitr
    · ipureintro; exact ⟨hc1, hc2⟩
    · iexists n₁, n₂, o₁, o₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
      iframe H1' H2'
  | .seq t₁ t₂, m, .seq false dl dr, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n₁, %n₂, %o₁, %o₂, %⟨rfl, rfl, hp⟩, H1, H2⟩
    icases (BackTreeMaskRun.consistentWith t₁ m dl n₁ o₁ dl.isDone) $$ H1 with ⟨%hc1, H1'⟩
    icases (BackTreeMaskRun.consistentWith t₂ m dr n₂ o₂ dr.isDone) $$ H2 with ⟨%hc2, H2'⟩
    isplitr
    · ipureintro; exact ⟨hc1, hc2⟩
    · iexists n₁, n₂, o₁, o₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hp⟩
      iframe H1' H2'
  | .preWrap pre pNew pOld pF pInt t₀, m, .preWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%preConv, %n_ext, %n_t, %o_t, %⟨rfl, rfl, h1, hne, h2, h3, h4, h5, h6, h7, h8, hf, ht, hno, hok⟩,
      Hconv, Ht⟩
    icases (BackTreeMaskRun.consistentWith t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hci, Ht'⟩
    isplitr
    · ipureintro
      refine ⟨⟨rfl, rfl⟩, hne, (fun hc => let ⟨hd, _, h2', h3', _⟩ := hf hc; ?_),
        (fun hc => ⟨(ht hc).1, (ht hc).2.1⟩), hci⟩
      have hcnt : ∀ q, pNew.count q ≤ n_ext.flatten.count q := fun q => by
        have := h2' q; have := h3' q; omega
      exact ⟨hd, h2', hcnt, h3', fun p hp => List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) (hcnt p))⟩
    · iexists preConv, n_ext, n_t, o_t
      isplitr; · ipureintro; exact ⟨rfl, rfl, h1, hne, h2, h3, h4, h5, h6, h7, h8, hf, ht, hno, hok⟩
      iframe Hconv Ht'
  | .postWrap t₀ post pOld pNew pOver pInt, m, .postWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%postConv, %n_t, %o_ext, %o_t,
      %⟨rfl, rfl, hlen, hne, hnd, hov, h1, h2, h3, h4, h5, h6, h7, h8, h9, hf, ht, hno, hno_done, hok⟩, Hconv, Ht⟩
    icases (BackTreeMaskRun.consistentWith t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hci, Ht'⟩
    isplitr
    · ipureintro
      refine ⟨⟨rfl, rfl⟩, hne, (fun hc => let hfc := hf hc; ⟨hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2.2.1⟩), (fun hc => ?_), hci⟩
      rcases (ht hc).2.2 with ⟨he, hfi, _⟩ | ⟨hne2, hne3, hov2, _⟩
      · exact ⟨(ht hc).1, Or.inl ⟨he, hfi⟩⟩
      · exact ⟨(ht hc).1, Or.inr ⟨hne2, hne3, hov2⟩⟩
    · iexists postConv, n_t, o_ext, o_t
      isplitr; · ipureintro; exact ⟨rfl, rfl, hlen, hne, hnd, hov, h1, h2, h3, h4, h5, h6, h7, h8, h9, hf, ht, hno, hno_done, hok⟩
      iframe Hconv Ht'
  | .scopedPreWrap wrapFn cs t₀, m, .scopedPreWrap false di, need, unemOut, false => by
    unfold BackTreeMaskRun
    iintro ⟨%n_ext, %n_t, %o_t, %cs_rem, %preOf, %restoreOf,
      %⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp, hcsr_sub, hcsr_all, hcsr_nd, hnt_c, hnt_cnt,
        hn_ext_cnt, hwrap, hpre_out, hpre_none, hres⟩, #Hf, #Hb, Ht⟩
    icases (BackTreeMaskRun.consistentWith t₀ m di n_t o_t di.isDone) $$ Ht with ⟨%hci, Ht'⟩
    have hcs_in : ∀ c ∈ cs, (c.1, c.2.2) ∈ n_t.flatten → (c.1, c.2.1) ∈ n_ext.flatten := fun c hc hmem => by
      have hcr : c ∈ cs_rem := hcsr_all c hc hmem
      have hc1 : 0 < (cs_rem.map fun x => (x.1, x.2.1)).count (c.1, c.2.1) :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨c, hcr, rfl⟩)
      have hc2 : n_t.flatten.count (c.1, c.2.1) = 0 := List.count_eq_zero.mpr fun hm => by
        have := hnt_c c hc (c.1, c.2.1) hm rfl
        exact hne c hc (congrArg Prod.snd this)
      have hc3 : (cs_rem.map fun x => (x.1, x.2.2)).count (c.1, c.2.1) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          rw [List.mem_map] at hm; rcases hm with ⟨c', hc', heq⟩
          have hm' : (c.1, c.2.1) ∈ n_t.flatten := heq ▸ (hcsr_sub c' hc').2
          have := hnt_c c hc (c.1, c.2.1) hm' rfl
          exact hne c hc (congrArg Prod.snd this)
      have hcnt := hn_ext_cnt (c.1, c.2.1)
      rw [hc2] at hcnt
      exact List.count_pos_iff.mp (by omega)
    have hcs_none : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false →
        ∀ q, n_ext.flatten.count q = n_t.flatten.count q := fun hany q => by
      have hnil : cs_rem = [] := by
        cases hrem : cs_rem with
        | nil => rfl
        | cons c tl =>
          have ⟨hc, hmem⟩ := hcsr_sub c (hrem ▸ .head _)
          have hfa := (List.any_eq_false.mp hany) c hc
          exact absurd (List.contains_iff_mem.mpr hmem) hfa
      simpa [hnil] using hn_ext_cnt q
    isplitr; · ipureintro; exact ⟨rfl, hcs_in, hcs_none, hci⟩
    · iexists n_ext, n_t, o_t, cs_rem, preOf, restoreOf
      isplitr; · ipureintro; exact ⟨rfl, rfl, hnd, hne, hc_ni, hc_ao, hbp, hcsr_sub, hcsr_all, hcsr_nd,
          hnt_c, hnt_cnt, hn_ext_cnt, hwrap, hpre_out, hpre_none, hres⟩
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
theorem BackTree.unfiredLeaves_nil_need_flatten {ctx : PolyTyCtx Eff krate fd} {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      t.unfiredLeaves dm = [] →
      need.flatten = [] ∧ unemOut.flatten = []
  | t, dm, _, need, unemOut, hm, hcons, hnil => by
    unfold BackDoneMask.ConsistentWith at hcons
    unfold BackTree.unfiredLeaves at hnil
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte] at hcons; exact ⟨hcons.2.1, hcons.2.2.1⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons hnil
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false => cases t with | leaf _ => cases hnil | _ => exact False.elim hm.2
      | bypass d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | bypass _ _ _ => simp [hcons.1, hcons.2, BackKeyTree.flatten]
          | _ => exact False.elim hm.2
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
                rw [List.append_eq_nil_iff] at hnil
                have ih1 := BackTree.unfiredLeaves_nil_need_flatten hm.2.1 hcons.1 hnil.1
                have ih2 := BackTree.unfiredLeaves_nil_need_flatten hm.2.2 hcons.2 hnil.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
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
                rw [List.append_eq_nil_iff] at hnil
                have ih1 := BackTree.unfiredLeaves_nil_need_flatten hm.2.1 hcons.1 hnil.1
                have ih2 := BackTree.unfiredLeaves_nil_need_flatten hm.2.2 hcons.2 hnil.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | preWrap _ pNew pOld _ _ t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap co o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne, hpf, hpt, hci⟩
                have ih := BackTree.unfiredLeaves_nil_need_flatten hm.2 hci hnil
                have hnext : n_ext.flatten = [] := by
                  cases preConv
                  · have hc := hpf rfl
                    have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have := hc.2.1 p; rw [ih.1, List.count_nil] at this
                      exact absurd (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) this) (by omega)
                    have hpnew : pNew = [] := by
                      cases hpn : pNew with
                      | nil => rfl
                      | cons a tl => exact absurd (hne (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                    exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have hcnt := hc.2.2.2.1 p
                      rw [hpold, hpnew, ih.1, List.count_nil] at hcnt
                      have hpos := List.count_pos_iff.mpr hp
                      omega
                  · rw [← (hpt rfl).1]; exact ih.1
                simp [BackKeyTree.flatten, ih.2, hnext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | postWrap t₀ _ pOld pNew _ _ =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                rcases hcons with ⟨⟨rfl, rfl⟩, hne, hpf, hpt, hci⟩
                have ih := BackTree.unfiredLeaves_nil_need_flatten hm.2 hci hnil
                have hoext : o_ext.flatten = [] := by
                  cases postConv
                  · have hc := hpf rfl
                    have hpold : pOld = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have := hc.2.2.1 p; rw [ih.2, List.count_nil] at this
                      exact absurd (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hp) this) (by omega)
                    have hpnew : pNew = [] := by
                      cases hpn : pNew with
                      | nil => rfl
                      | cons a tl => exact absurd (hne (hpn ▸ List.cons_ne_nil a tl)) (by simp [hpold])
                    exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                      have hcnt := hc.2.2.2 p
                      rw [hpold, hpnew, ih.2, List.count_nil] at hcnt
                      have hpos := List.count_pos_iff.mpr hp
                      omega
                  · rw [(hpt rfl).1]; exact ih.2
                simp [BackKeyTree.flatten, ih.1, hoext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | scopedPreWrap d di =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                rcases hcons with ⟨rfl, _, hnone, hci⟩
                have ih := BackTree.unfiredLeaves_nil_need_flatten hm.2 hci hnil
                have hany : cs.any (fun c => n_t.flatten.contains (c.1, c.2.2)) = false := by
                  simp [ih.1]
                have hnext : n_ext.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
                  have := hnone hany p
                  rw [ih.1, List.count_nil] at this
                  have hpos := List.count_pos_iff.mpr hp
                  omega
                simp [BackKeyTree.flatten, ih.2, hnext]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
    {ctx : PolyTyCtx Eff krate fd} (ownsLeaf : BackLeaf ctx GF → Bool) {m : SlotValMap ctx} :
    ∀ {t : BackTree ctx GF} {dm : BackDoneMask} {done : Bool} {need unemOut : BackKeyTree},
      dm.Matches t done →
      dm.ConsistentWith m t need unemOut →
      t.hasOwnedUnfired ownsLeaf dm = false →
      (need.partitionNeedForChild ownsLeaf dm t).flatten = [] ∧
      (unemOut.partitionNeedForChild ownsLeaf dm t).flatten = []
  | t, dm, _, need, unemOut, hm, hcons, hf => by
    have hcons0 : dm.ConsistentWith m t need unemOut := hcons
    unfold BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · unfold BackDoneMask.ConsistentWith at hcons
      simp only [hd, ↓reduceIte] at hcons ⊢
      exact ⟨hcons.2.1, hcons.2.2.1⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackDoneMask.ConsistentWith at hcons
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackTree.hasOwnedUnfired at hf
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hf
      cases dm with
      | leaf d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | leaf u => simp [hf, BackKeyTree.flatten]
          | _ => exact False.elim hm.2
      | bypass d =>
        cases d with
        | true => simp [BackDoneMask.isDone] at hd
        | false =>
          cases t with
          | bypass _ _ _ => simp [hcons.1, hcons.2, BackKeyTree.flatten]
          | _ => exact False.elim hm.2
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
                simp only [Bool.or_eq_false_iff] at hf
                have ih1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2.1 hcons.1 hf.1
                have ih2 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2.2 hcons.2 hf.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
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
                simp only [Bool.or_eq_false_iff] at hf
                have ih1 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2.1 hcons.1 hf.1
                have ih2 := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2.2 hcons.2 hf.2
                simp [BackKeyTree.flatten, ih1.1, ih1.2, ih2.1, ih2.2]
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
            | preWrap conv n_ext n_t =>
              cases unemOut with
              | preWrap c_o o_ext o_t =>
                have ih := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2 hcons.2.2.2.2 hf
                by_cases hemp : (t₀.unfiredLeaves di).isEmpty = true
                · have ⟨hn_all, ho_all⟩ := BackTree.unfiredLeaves_nil_need_flatten hm hcons0
                    (by simp [BackTree.unfiredLeaves, BackDoneMask.isDone, List.isEmpty_iff.mp hemp])
                  simp only [BackKeyTree.flatten] at hn_all ho_all
                  simp only [List.isEmpty_iff.mp hemp, List.all_nil, ↓reduceIte, BackKeyTree.flatten]
                  constructor <;> split <;> simp [hn_all, ho_all, ih.1, ih.2]
                · have hall_f : (t₀.unfiredLeaves di).all ownsLeaf = false := by
                    cases hu : t₀.unfiredLeaves di with
                    | nil => simp [hu] at hemp
                    | cons u₀ _ =>
                      have hfalse : ownsLeaf u₀ = false := Bool.eq_false_iff.mpr fun h => by
                        have := (BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                        simp [hf] at this
                      simp [hfalse]
                  simp [hall_f, BackKeyTree.flatten, ih.1, ih.2]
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
            | postWrap c_n n_1 n_t =>
              cases unemOut with
              | postWrap c_o o_ext o_t =>
                have ih := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2 hcons.2.2.2.2 hf
                by_cases hemp : (t₀.unfiredLeaves di).isEmpty = true
                · have ⟨hn_all, ho_all⟩ := BackTree.unfiredLeaves_nil_need_flatten hm hcons0
                    (by simp [BackTree.unfiredLeaves, BackDoneMask.isDone, List.isEmpty_iff.mp hemp])
                  simp only [BackKeyTree.flatten] at hn_all ho_all
                  simp only [List.isEmpty_iff.mp hemp, List.all_nil, ↓reduceIte, BackKeyTree.flatten]
                  constructor <;> split <;> simp [hn_all, ho_all, ih.1, ih.2]
                · have hall_f : (t₀.unfiredLeaves di).all ownsLeaf = false := by
                    cases hu : t₀.unfiredLeaves di with
                    | nil => simp [hu] at hemp
                    | cons u₀ _ =>
                      have hfalse : ownsLeaf u₀ = false := Bool.eq_false_iff.mpr fun h => by
                        have := (BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                        simp [hf] at this
                      simp [hfalse]
                  simp [hall_f, BackKeyTree.flatten, ih.1, ih.2]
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
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                have ih := BackKeyTree.partitionNeedForChild_flatten_eq_nil_of_hasOwnedUnfired_false
                  ownsLeaf hm.2 hcons.2.2.2 hf
                by_cases hemp : (t₀.unfiredLeaves di).isEmpty = true
                · have ⟨hn_all, ho_all⟩ := BackTree.unfiredLeaves_nil_need_flatten hm hcons0
                    (by simp [BackTree.unfiredLeaves, BackDoneMask.isDone, List.isEmpty_iff.mp hemp])
                  simp only [BackKeyTree.flatten] at hn_all ho_all
                  simp only [hf, Bool.and_false, List.isEmpty_iff.mp hemp, List.all_nil, Bool.true_or,
                    ↓reduceIte, BackKeyTree.flatten]
                  exact ⟨hn_all, ho_all⟩
                · have hall_f : (t₀.unfiredLeaves di).all ownsLeaf = false := by
                    cases hu : t₀.unfiredLeaves di with
                    | nil => simp [hu] at hemp
                    | cons u₀ _ =>
                      have hfalse : ownsLeaf u₀ = false := Bool.eq_false_iff.mpr fun h => by
                        have := (BackTree.hasOwnedUnfired_eq_true_iff ownsLeaf t₀ di).mpr ⟨u₀, hu ▸ .head _, h⟩
                        simp [hf] at this
                      simp [hfalse]
                  simp [hf, hall_f, BackKeyTree.flatten, ih.1, ih.2]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_of_all_owned
    {ctx : PolyTyCtx Eff krate fd} (ownsLeaf : BackLeaf ctx GF → Bool) {m : SlotValMap ctx} :
    ∀ {k need_t unem_t : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches t done →
      dm.ConsistentWith m t need_t unem_t →
      (k = need_t ∨ k = unem_t) →
      (t.unfiredLeaves dm).all ownsLeaf = true →
      k.partitionNeedForChild ownsLeaf dm t = k
  | k, need_t, unem_t, dm, t, _, hm, hcons, hk, hall => by
    unfold BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      unfold BackDoneMask.ConsistentWith at hcons
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcons
      unfold BackTree.unfiredLeaves at hall
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hall
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | leaf u => simp at hall; simp [hall] | _ => exact False.elim hm.2
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with | bypass _ _ _ => rfl | _ => exact False.elim hm.2
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need_t with
            | compose n₁ n₂ =>
              cases unem_t with
              | compose o₁ o₂ =>
                simp only [List.all_append, Bool.and_eq_true] at hall
                rcases hk with rfl | rfl <;>
                  (dsimp only; rw [BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2.1 hcons.1
                      (by first | exact .inl rfl | exact .inr rfl) hall.1,
                    BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2.2 hcons.2
                      (by first | exact .inl rfl | exact .inr rfl) hall.2])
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
                simp only [List.all_append, Bool.and_eq_true] at hall
                rcases hk with rfl | rfl <;>
                  (dsimp only; rw [BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2.1 hcons.1
                      (by first | exact .inl rfl | exact .inr rfl) hall.1,
                    BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2.2 hcons.2
                      (by first | exact .inl rfl | exact .inr rfl) hall.2])
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases need_t with
            | preWrap preConv n_ext n_t =>
              cases unem_t with
              | preWrap co o_ext o_t =>
                dsimp only at hall
                rcases hcons with ⟨⟨rfl, rfl⟩, _, _, hpt, hci⟩
                rcases hk with rfl | rfl
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inl rfl) hall
                  simp only [hall, ↓reduceIte, ih]
                  cases preConv with
                  | false => by_cases heq : n_ext = n_t <;> simp [heq]
                  | true => simp [(hpt rfl).1]
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inr rfl) hall
                  simp [hall, ih]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need_t with
            | postWrap cn n_ext n_t =>
              cases unem_t with
              | postWrap postConv o_ext o_t =>
                dsimp only at hall
                rcases hcons with ⟨⟨rfl, rfl⟩, _, _, hpt, hci⟩
                rcases hk with rfl | rfl
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inl rfl) hall
                  simp [hall, ih]
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inr rfl) hall
                  simp only [hall, ↓reduceIte, ih]
                  cases postConv with
                  | false => by_cases heq : o_ext = o_t <;> simp [heq]
                  | true => simp [(hpt rfl).1]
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
                dsimp only at hall
                rcases hcons with ⟨rfl, _, _, hci⟩
                rcases hk with rfl | rfl
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inl rfl) hall
                  simp [hall, ih]
                · have ih := BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm.2 hci (.inr rfl) hall
                  simp [hall, ih]
              | _ => exact False.elim hcons
            | _ => exact False.elim hcons
          | _ => exact False.elim hm.2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_flatten_count_of_all_owned
    {ctx : PolyTyCtx Eff krate fd} (ownsLeaf : BackLeaf ctx GF → Bool) {m : SlotValMap ctx}
    {k need_t unem_t : BackKeyTree} {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool}
    (hm : dm.Matches t done) (hcons : dm.ConsistentWith m t need_t unem_t)
    (hk : k = need_t ∨ k = unem_t) (hall : ∀ u ∈ t.unfiredLeaves dm, ownsLeaf u = true) (q : BackSlotKey × SymTy) :
    (k.partitionNeedForChild ownsLeaf dm t).flatten.count q = k.flatten.count q := by
  rw [BackKeyTree.partitionNeedForChild_of_all_owned ownsLeaf hm hcons hk (List.all_eq_true.mpr hall)]


end StripAndPartition

end PartialPartitionSection

end Aeneas.IrisWP
