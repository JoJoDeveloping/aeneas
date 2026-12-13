/-
  Stage-3A Unified Pure Involutive Slot-Bijection Transport for `BackTreePartitionSpec`
  (`Aeneas.IrisWP.OwnStateAbsPartitionPerm`, Milestone `M47b`).

  Builds on `Proofs.Aeneas.IrisWP.OwnStateAbsPartitionSpec` and `Proofs.Aeneas.IrisWP.OwnStateBackTreeSubstCore`:
  - `BackSlotPerm`, `BackLeaf.mapSlotPerm`, `BackTree.mapSlotPerm`, `BackTree.mapSlotPerm_props`
  - `BackTree.stripFiredPosts_mapSlotPerm`, `BackTree.partitionForChild_mapSlotPerm`,
    `BackKeyTree.partitionNeedForChild_mapSlotPerm`
  - `BackDoneMask.consistentWith_mapSlotPerm_iff`, `BackDoneMask.wellFormedRun_mapSlotPerm_iff`,
    `MultiPartitionSafe.mapSlotPerm_iff`
  - `BackTreePartitionSpec_mapSlotPerm`, `BackSlotPerm.ofSwapLoan`, `BackTreePartitionSpec_swapLoan`
-/
import Proofs.Aeneas.IrisWP.OwnStateAbsPartitionComb
import Proofs.Aeneas.IrisWP.OwnStateBackTreeSubstCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section AbsPartitionPerm

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}


/-! ## Section 4: `BackSlotPerm` & Unified Pure Slot-Bijection Transport -/

section SlotPermTransport

variable {krate : Crate} {fd : FunDecl}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Involutive pure slot-key / slot-pair / coercion / `SlotValMap` bijection on `ctx`.
    Subsumes `swapLoan`, `callId`/`tag` reindexing, and `symB` variable swapping. -/
structure BackSlotPerm (ctx : PolyTyCtx Eff krate fd) : Type where
  fk : BackSlotKey → BackSlotKey
  fk_inv : ∀ k, fk (fk k) = k
  fp : BackSlotKey × SymTy → BackSlotKey × SymTy
  fp_fst : ∀ p, (fp p).1 = fk p.1
  fp_inv : ∀ p, fp (fp p) = p
  fc : BackSlotKey × SymTy × SymTy → BackSlotKey × SymTy × SymTy
  fc_fst : ∀ c, (fc c).1 = fk c.1
  fc_snd1 : ∀ c, (fc c).2.1 = (fp (c.1, c.2.1)).2
  fc_snd2 : ∀ c, (fc c).2.2 = (fp (c.1, c.2.2)).2
  fc_inv : ∀ c, fc (fc c) = c
  fm : SlotValMap ctx → SlotValMap ctx
  fm_inv : ∀ m, fm (fm m) = m
  fm_none : ∀ m k, (fm m) k = none ↔ m (fk k) = none
  hasKey_iff : ∀ m p, SlotMapHasKey (fm m) p ↔ SlotMapHasKey m (fp p)
  extends_fm : ∀ {m₁ m₂ : SlotValMap ctx}, SlotMapExtends m₁ m₂ → SlotMapExtends (fm m₁) (fm m₂)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def BackSlotPerm.fb {ctx : PolyTyCtx Eff krate fd} (P : BackSlotPerm ctx) (b : BypassSig) :
    BypassSig :=
  b.map P.fk P.fp

section PermHelpers

variable {ctx : PolyTyCtx Eff krate fd} (P : BackSlotPerm ctx)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fk_inj : Function.Injective P.fk := fun a b h => by
  have := congrArg P.fk h; simpa only [P.fk_inv] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fp_inj : Function.Injective P.fp := fun a b h => by
  have := congrArg P.fp h; simpa only [P.fp_inv] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fc_inj : Function.Injective P.fc := fun a b h => by
  have := congrArg P.fc h; simpa only [P.fc_inv] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fc_pair1 (c : BackSlotKey × SymTy × SymTy) :
    ((P.fc c).1, (P.fc c).2.1) = P.fp (c.1, c.2.1) :=
  Prod.ext ((P.fc_fst c).trans (P.fp_fst (c.1, c.2.1)).symm) (P.fc_snd1 c)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fc_pair2 (c : BackSlotKey × SymTy × SymTy) :
    ((P.fc c).1, (P.fc c).2.2) = P.fp (c.1, c.2.2) :=
  Prod.ext ((P.fc_fst c).trans (P.fp_fst (c.1, c.2.2)).symm) (P.fc_snd2 c)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fb_inv (b : BypassSig) : P.fb (P.fb b) = b := by
  cases b
  simp only [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def,
    P.fk_inv, P.fp_inv, List.map_id']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fb_inj : Function.Injective P.fb := fun a b h => by
  have := congrArg P.fb h; simpa only [P.fb_inv] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fb_doneKeys (b : BypassSig) :
    (P.fb b).doneKeys = b.doneKeys.map P.fk := by
  simp [BackSlotPerm.fb, BypassSig.map, BypassSig.doneKeys, List.map_append, List.map_map,
    Function.comp_def, P.fp_fst]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fb_guardKeys (b : BypassSig) :
    (P.fb b).guardKeys = b.guardKeys.map P.fk := by
  simp [BackSlotPerm.fb, BypassSig.map, BypassSig.guardKeys, List.map_append, List.map_map,
    Function.comp_def, P.fp_fst]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.fm_isSome_iff (m : SlotValMap ctx) (k : BackSlotKey) :
    ((P.fm m) k).isSome = (m (P.fk k)).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isSome_iff_ne_none, ne_eq, P.fm_none]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.disjoint_fm_iff (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapDisjoint (P.fm m) ks ↔ SlotMapDisjoint m (ks.map P.fk) := by
  simp only [SlotMapDisjoint, List.mem_map, P.fm_none]
  exact ⟨fun h _ ⟨a, ha, hfa⟩ => hfa ▸ h a ha, fun h a ha => h (P.fk a) ⟨a, ha, rfl⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.allFired_fm_iff (m : SlotValMap ctx) (ks : List BackSlotKey) :
    SlotMapAllFired (P.fm m) ks ↔ SlotMapAllFired m (ks.map P.fk) := by
  simp only [SlotMapAllFired, List.mem_map, P.fm_isSome_iff]
  exact ⟨fun h _ ⟨a, ha, hfa⟩ => hfa ▸ h a ha, fun h a ha => h (P.fk a) ⟨a, ha, rfl⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.overwritten_fm_iff (m : SlotValMap ctx) (ps : List (BackSlotKey × SymTy)) :
    SlotMapOverwritten (P.fm m) ps ↔ SlotMapOverwritten m (ps.map P.fp) := by
  simp only [SlotMapOverwritten, List.mem_map, P.fm_isSome_iff, P.hasKey_iff]
  constructor
  · intro h q ⟨a, ha, hfa⟩; subst hfa
    simpa only [P.fp_fst] using h a ha
  · intro h a ha
    simpa only [P.fp_fst] using h (P.fp a) ⟨a, ha, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.doneAt_fb_iff (m : SlotValMap ctx) (b : BypassSig) :
    (P.fb b).DoneAt (P.fm m) ↔ b.DoneAt m := by
  simp only [BypassSig.DoneAt, BackSlotPerm.fb, BypassSig.map]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun p hp => ?_⟩
    · have h := h1 (P.fk k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
      rwa [P.fm_isSome_iff, P.fk_inv] at h
    · have h := h2 (P.fp p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rwa [P.fm_isSome_iff, P.fp_fst, P.fk_inv, P.hasKey_iff, P.fp_inv] at h
  · intro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, fun p hp => ?_⟩
    · rw [List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      rw [P.fm_isSome_iff, P.fk_inv]; exact h1 a ha
    · rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
      rw [P.fm_isSome_iff, P.fp_fst, P.fk_inv, P.hasKey_iff, P.fp_inv]; exact h2 a ha

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackSlotPerm.doneAt_fb_iff_symm (m : SlotValMap ctx) (b : BypassSig) :
    (P.fb b).DoneAt m ↔ b.DoneAt (P.fm m) := by
  have h := P.doneAt_fb_iff (P.fm m) b
  rwa [P.fm_inv] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.map_involutive_perm (k : BackKeyTree) :
    (k.map P.fp).map P.fp = k := by
  rw [BackKeyTree.map_comp]
  induction k with
  | leaf ks => simp [BackKeyTree.map, P.fp_inv]
  | compose _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | seq _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | preWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | postWrap _ _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]
  | scopedPreWrap _ _ ih1 ih2 => simp [BackKeyTree.map, ih1, ih2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem BackKeyTree.map_inj_perm : Function.Injective (BackKeyTree.map P.fp) := fun a b h => by
  have := congrArg (BackKeyTree.map P.fp) h
  simpa only [BackKeyTree.map_involutive_perm P] using this

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_contains_map_perm
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).contains (f x) = xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨y, hy, hfy⟩ => (hinj hfy) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_all_map_not_contains_perm
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs ws : List α) :
    ((xs.map f).all (!(ws.map f).contains ·)) = (xs.all (!ws.contains ·)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, Bool.not_eq_true', List.mem_map]
  constructor
  · intro h x hx
    have hfx := h (f x) ⟨x, hx, rfl⟩
    rwa [list_contains_map_perm hinj] at hfx
  · intro h y ⟨x, hx, hy⟩; subst hy
    rw [list_contains_map_perm hinj]
    exact h x hx

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem list_any_map_contains_perm
    {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hinj : Function.Injective f) (xs ws : List α) :
    ((xs.map f).any ((ws.map f).contains ·)) = (xs.any (ws.contains ·)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_map, List.contains_iff_mem]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, w, hw, hfw⟩ => ⟨x, hx, (hinj hfw) ▸ hw⟩,
    fun ⟨x, hx, hxw⟩ => ⟨f x, ⟨x, hx, rfl⟩, x, hxw, rfl⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_doneKeys_map_fb (xs : List BypassSig) (ws : List BackSlotKey) :
    ((xs.map P.fb).filter fun b => b.doneKeys.all (!(ws.map P.fk).contains ·)) =
    (xs.filter fun b => b.doneKeys.all (!ws.contains ·)).map P.fb := by
  rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
  simp only [Function.comp_def, P.fb_doneKeys]; exact list_all_map_not_contains_perm P.fk_inj _ ws

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_guardKeys_map_fb (xs : List BypassSig) (ws : List BackSlotKey) :
    ((xs.map P.fb).filter fun b => b.guardKeys.all (!(ws.map P.fk).contains ·)) =
    (xs.filter fun b => b.guardKeys.all (!ws.contains ·)).map P.fb := by
  rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
  simp only [Function.comp_def, P.fb_guardKeys]; exact list_all_map_not_contains_perm P.fk_inj _ ws

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem filter_not_mem_map_fb (xs obs : List BypassSig) :
    ((xs.map P.fb).filter fun b => !(obs.map P.fb).contains b) =
    (xs.filter fun b => !obs.contains b).map P.fb := by
  rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
  simp only [Function.comp_def, list_contains_map_perm P.fb_inj]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem flatMap_guardKeys_map_fb (xs : List BypassSig) :
    (xs.map P.fb).flatMap BypassSig.guardKeys = (xs.flatMap BypassSig.guardKeys).map P.fk := by
  induction xs with | nil => rfl | cons b bs ih => simp [List.flatMap_cons, P.fb_guardKeys, ih]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem preWrap_promote_map_fb (xs : List BypassSig)
    (preInternal preFired : List BackSlotKey) (preOldIn : List (BackSlotKey × SymTy)) :
    ((xs.map P.fb).filter fun b =>
      b.doneKeys.all (fun k => !((preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst)).contains k) &&
      (b.idleInKeys.map Prod.fst).all (fun k => !(preInternal.map P.fk).contains k) &&
      b.idleInKeys.any (fun p => ((preOldIn.map P.fp).map Prod.fst).contains p.1)) =
    (xs.filter fun b =>
      b.doneKeys.all (fun k => !(preInternal ++ preFired ++ preOldIn.map Prod.fst).contains k) &&
      (b.idleInKeys.map Prod.fst).all (fun k => !preInternal.contains k) &&
      b.idleInKeys.any (fun p => (preOldIn.map Prod.fst).contains p.1)).map P.fb := by
  have hpreOld_fst : (preOldIn.map P.fp).map Prod.fst = (preOldIn.map Prod.fst).map P.fk := by
    simp [List.map_map, Function.comp_def, P.fp_fst]
  have hpre3 : (preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst) =
      (preInternal ++ preFired ++ preOldIn.map Prod.fst).map P.fk := by
    rw [hpreOld_fst, ← List.map_append, ← List.map_append]
  rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
  have hb2 : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
    simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
  have hany : ((P.fb b).idleInKeys.any fun p => ((preOldIn.map P.fp).map Prod.fst).contains p.1) =
      (b.idleInKeys.any fun p => (preOldIn.map Prod.fst).contains p.1) := by
    simp only [BackSlotPerm.fb, BypassSig.map, hpreOld_fst, List.any_map]
    simpa only [List.any_map, Function.comp_def, P.fp_fst] using
      list_any_map_contains_perm P.fk_inj (b.idleInKeys.map Prod.fst) (preOldIn.map Prod.fst)
  simp only [Function.comp_def, P.fb_doneKeys]; rw [hpre3]
  have hall1 := list_all_map_not_contains_perm P.fk_inj b.doneKeys (preInternal ++ preFired ++ preOldIn.map Prod.fst)
  have hall2 : ((P.fb b).idleInKeys.map Prod.fst).all (!(preInternal.map P.fk).contains ·) =
      (b.idleInKeys.map Prod.fst).all (!preInternal.contains ·) := by
    rw [hb2]; exact list_all_map_not_contains_perm P.fk_inj (b.idleInKeys.map Prod.fst) preInternal
  exact (congrArg (fun x => (x && _) && _) hall1).trans
    ((congrArg (fun y => (_ && y) && _) hall2).trans (congrArg (fun z => (_ && _) && z) hany))

end PermHelpers

section TreeMap

variable {ctx : PolyTyCtx Eff krate fd}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
noncomputable def BackLeaf.mapSlotPerm (P : BackSlotPerm ctx) (u : BackLeaf ctx GF) :
    BackLeaf ctx GF :=
  { fn := fun m => do let m' ← u.fn (P.fm m); pure (P.fm m')
    firedSet := u.firedSet.map P.fk
    internalKeys := u.internalKeys.map P.fk
    inKeys := u.inKeys.map P.fp
    outKeys := u.outKeys.map P.fp
    held := u.held
    post := u.post }

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
noncomputable def BackTree.mapSlotPerm (P : BackSlotPerm ctx) : BackTree ctx GF → BackTree ctx GF
  | .leaf u => .leaf (u.mapSlotPerm P)
  | .compose t₁ t₂ => .compose (t₁.mapSlotPerm P) (t₂.mapSlotPerm P)
  | .seq t₁ t₂ => .seq (t₁.mapSlotPerm P) (t₂.mapSlotPerm P)
  | .preWrap pre preNewIn preOldIn preFired preInternal t =>
    .preWrap
      (fun m => do let m' ← pre (P.fm m); pure (P.fm m'))
      (preNewIn.map P.fp) (preOldIn.map P.fp) (preFired.map P.fk) (preInternal.map P.fk)
      (t.mapSlotPerm P)
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal =>
    .postWrap
      (t.mapSlotPerm P)
      (fun m => do let m' ← post (P.fm m); pure (P.fm m'))
      (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) (postInternal.map P.fk)
  | .scopedPreWrap wrapFn coercions t =>
    .scopedPreWrap
      (fun m => do let m' ← wrapFn (P.fm m); pure (P.fm m'))
      (coercions.map P.fc)
      (t.mapSlotPerm P)
  | .bypass fn sig internalKeys =>
    .bypass
      (fun m => do let m' ← fn (P.fm m); pure (P.fm m'))
      (P.fb sig)
      (internalKeys.map P.fk)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackLeaf.mapSlotPerm_involutive (P : BackSlotPerm ctx) (u : BackLeaf ctx GF) :
    (u.mapSlotPerm P).mapSlotPerm P = u := by
  cases u
  simp only [BackLeaf.mapSlotPerm, bind_assoc, pure_bind, P.fm_inv, bind_pure,
    List.map_map, Function.comp_def, P.fk_inv, P.fp_inv, List.map_id']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_involutive (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).mapSlotPerm P = t
  | .leaf u => by simp [BackTree.mapSlotPerm, u.mapSlotPerm_involutive P]
  | .compose t₁ t₂ => by
    simp [BackTree.mapSlotPerm, t₁.mapSlotPerm_involutive P, t₂.mapSlotPerm_involutive P]
  | .seq t₁ t₂ => by
    simp [BackTree.mapSlotPerm, t₁.mapSlotPerm_involutive P, t₂.mapSlotPerm_involutive P]
  | .preWrap _ _ _ _ _ t => by
    simp [BackTree.mapSlotPerm, P.fm_inv,
      List.map_map, Function.comp_def, P.fp_inv, P.fk_inv, List.map_id', t.mapSlotPerm_involutive P]
  | .postWrap t _ _ _ _ _ => by
    simp [BackTree.mapSlotPerm, P.fm_inv,
      List.map_map, Function.comp_def, P.fp_inv, P.fk_inv, List.map_id', t.mapSlotPerm_involutive P]
  | .scopedPreWrap _ _ t => by
    simp [BackTree.mapSlotPerm, P.fm_inv,
      List.map_map, Function.comp_def, P.fc_inv, List.map_id', t.mapSlotPerm_involutive P]
  | .bypass _ _ _ => by
    simp [BackTree.mapSlotPerm, P.fm_inv,
      P.fb_inv, List.map_map, Function.comp_def, P.fk_inv, List.map_id']

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_props (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF,
      (t.mapSlotPerm P).firedSet = t.firedSet.map P.fk ∧
      (t.mapSlotPerm P).guardKeys = t.guardKeys.map P.fk ∧
      (t.mapSlotPerm P).internalKeys = t.internalKeys.map P.fk ∧
      (t.mapSlotPerm P).writtenKeys = t.writtenKeys.map P.fk ∧
      (t.mapSlotPerm P).rawOwnedBypasses = t.rawOwnedBypasses.map P.fb ∧
      (t.mapSlotPerm P).ownedBypasses = t.ownedBypasses.map P.fb ∧
      (t.mapSlotPerm P).bypassReqs = t.bypassReqs.map P.fb ∧
      (t.mapSlotPerm P).bypassGuardKeys = t.bypassGuardKeys.map P.fk ∧
      (t.mapSlotPerm P).allOutKeys = t.allOutKeys.map P.fp ∧
      (t.mapSlotPerm P).allOutKeyTree = t.allOutKeyTree.map P.fp ∧
      (t.mapSlotPerm P).allPost = t.allPost
  | .leaf u => by
    refine ⟨rfl, rfl, rfl,
      by simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.writtenKeys, BackLeaf.writtenKeys,
        List.map_map, Function.comp_def, P.fp_fst],
      by simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.rawOwnedBypasses, BackSlotPerm.fb, BypassSig.map],
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | .compose t₁ t₂ => by
    obtain ⟨f1, g1, i1, w1, r1, ob1, br1, bg1, o1, ot1, p1⟩ := BackTree.mapSlotPerm_props P t₁
    obtain ⟨f2, g2, i2, w2, r2, ob2, br2, bg2, o2, ot2, p2⟩ := BackTree.mapSlotPerm_props P t₂
    refine ⟨by simp [BackTree.mapSlotPerm, BackTree.firedSet, f1, f2],
      by simp [BackTree.mapSlotPerm, BackTree.guardKeys, g1, g2],
      by simp [BackTree.mapSlotPerm, BackTree.internalKeys, i1, i2],
      by simp [BackTree.mapSlotPerm, BackTree.writtenKeys, w1, w2],
      by simp only [BackTree.mapSlotPerm, BackTree.rawOwnedBypasses, r1, r2, w1, w2, List.map_append]
         congr 1; · exact filter_doneKeys_map_fb P _ _
         · exact filter_guardKeys_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.ownedBypasses, ob1, ob2, w1, w2, List.map_append]
         congr 1 <;> exact filter_guardKeys_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.bypassReqs, br1, br2, ob1, ob2, List.map_append]
         congr 1 <;> exact filter_not_mem_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.bypassGuardKeys, BackTree.bypassReqs, br1, br2, ob1, ob2]
         rw [filter_not_mem_map_fb, filter_not_mem_map_fb, List.flatMap_append, List.flatMap_append,
           flatMap_guardKeys_map_fb, flatMap_guardKeys_map_fb, ← List.map_append],
      by simp [BackTree.mapSlotPerm, BackTree.allOutKeys, o1, o2],
      by simp [BackTree.mapSlotPerm, BackTree.allOutKeyTree, BackKeyTree.map, ot1, ot2],
      by simp [BackTree.mapSlotPerm, BackTree.allPost, p1, p2]⟩
  | .seq t₁ t₂ => by
    obtain ⟨f1, g1, i1, w1, r1, ob1, br1, bg1, o1, ot1, p1⟩ := BackTree.mapSlotPerm_props P t₁
    obtain ⟨f2, g2, i2, w2, r2, ob2, br2, bg2, o2, ot2, p2⟩ := BackTree.mapSlotPerm_props P t₂
    refine ⟨by simp [BackTree.mapSlotPerm, BackTree.firedSet, f1, f2],
      by simp [BackTree.mapSlotPerm, BackTree.guardKeys, g1, g2],
      by simp [BackTree.mapSlotPerm, BackTree.internalKeys, i1, i2],
      by simp [BackTree.mapSlotPerm, BackTree.writtenKeys, w1, w2],
      by simp only [BackTree.mapSlotPerm, BackTree.rawOwnedBypasses, r1, r2, w1, w2, List.map_append]
         congr 1; · exact filter_guardKeys_map_fb P _ _
         · exact filter_doneKeys_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.ownedBypasses, ob1, ob2, w1, w2, List.map_append]
         congr 1 <;> exact filter_guardKeys_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.bypassReqs, br1, br2, ob1, ob2, List.map_append]
         congr 1 <;> exact filter_not_mem_map_fb P _ _,
      by simp only [BackTree.mapSlotPerm, BackTree.bypassGuardKeys, BackTree.bypassReqs, br1, br2, ob1, ob2]
         rw [filter_not_mem_map_fb, filter_not_mem_map_fb, List.flatMap_append, List.flatMap_append,
           flatMap_guardKeys_map_fb, flatMap_guardKeys_map_fb, ← List.map_append],
      by simp [BackTree.mapSlotPerm, BackTree.allOutKeys, o1, o2],
      by simp [BackTree.mapSlotPerm, BackTree.allOutKeyTree, BackKeyTree.map, ot1, ot2],
      by simp [BackTree.mapSlotPerm, BackTree.allPost, p1, p2]⟩
  | .preWrap pre preNewIn preOldIn preFired preInternal t => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.mapSlotPerm_props P t
    have hpreOld_fst : (preOldIn.map P.fp).map Prod.fst = (preOldIn.map Prod.fst).map P.fk := by
      simp [List.map_map, Function.comp_def, P.fp_fst]
    have hpre3 : (preInternal.map P.fk ++ preFired.map P.fk ++ (preOldIn.map P.fp).map Prod.fst) =
        (preInternal ++ preFired ++ preOldIn.map Prod.fst).map P.fk := by
      rw [hpreOld_fst, ← List.map_append, ← List.map_append]
    have hraw : (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t |>.mapSlotPerm P).rawOwnedBypasses =
        (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).rawOwnedBypasses.map P.fb := by
      simp only [BackTree.mapSlotPerm, BackTree.rawOwnedBypasses, r, List.map_cons]
      congr 1; rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hb2 : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      simp only [Function.comp_def, P.fb_doneKeys]
      rw [hpre3, hb2,
        list_all_map_not_contains_perm P.fk_inj b.doneKeys (preInternal ++ preFired ++ preOldIn.map Prod.fst),
        list_all_map_not_contains_perm P.fk_inj (b.idleInKeys.map Prod.fst) preInternal]
    have hprom := preWrap_promote_map_fb P t.rawOwnedBypasses preInternal preFired preOldIn
    have hown : (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t |>.mapSlotPerm P).ownedBypasses =
        (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses.map P.fb := by
      simp only [BackTree.mapSlotPerm, BackTree.ownedBypasses, ob, r, List.map_append]
      refine (congrArg (· ++ _) ?_).trans (congrArg (_ ++ ·) hprom)
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, P.fb_guardKeys]; rw [hpre3]
      exact list_all_map_not_contains_perm P.fk_inj b.guardKeys
        (preInternal ++ preFired ++ preOldIn.map Prod.fst)
    refine ⟨by simp [BackTree.mapSlotPerm, BackTree.firedSet, f],
      by simp only [BackTree.mapSlotPerm, BackTree.guardKeys, g, r]
         rw [hprom, flatMap_guardKeys_map_fb, ← List.map_append, ← List.map_append],
      by simp [BackTree.mapSlotPerm, BackTree.internalKeys, i, List.map_map, Function.comp_def, P.fp_fst],
      by simp [BackTree.mapSlotPerm, BackTree.writtenKeys, w, List.map_map, Function.comp_def, P.fp_fst],
      hraw, hown, br, bg, o,
      by simp [BackTree.mapSlotPerm, BackTree.allOutKeyTree, BackKeyTree.map, ot], p⟩
  | .postWrap t post postOldOut postNewOut postOverwrite postInternal => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.mapSlotPerm_props P t
    have h_int : ((postOldOut.map P.fp).map Prod.fst).filter (fun k => !((postNewOut.map P.fp).map Prod.fst).contains k) =
        ((postOldOut.map Prod.fst).filter (fun k => !(postNewOut.map Prod.fst).contains k)).map P.fk := by
      have h1 : (postOldOut.map P.fp).map Prod.fst = (postOldOut.map Prod.fst).map P.fk := by
        simp [List.map_map, Function.comp_def, P.fp_fst]
      have h2 : (postNewOut.map P.fp).map Prod.fst = (postNewOut.map Prod.fst).map P.fk := by
        simp [List.map_map, Function.comp_def, P.fp_fst]
      rw [h1, h2, List.filter_map]; congr 1; refine List.filter_congr fun k _ => ?_
      simp only [Function.comp_def]; rw [list_contains_map_perm P.fk_inj]
    have h_fil : ∀ (xs : List BypassSig),
        let wPost := postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst
        let wPost' := postInternal.map P.fk ++ postOverwrite.map P.fk ++
          (postOldOut.map P.fp).map Prod.fst ++ (postNewOut.map P.fp).map Prod.fst
        ((xs.map P.fb).filter fun b => b.guardKeys.all (!wPost'.contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!wPost.contains ·)).map P.fb := by
      intro xs; dsimp only
      have hw : postInternal.map P.fk ++ postOverwrite.map P.fk ++
          (postOldOut.map P.fp).map Prod.fst ++ (postNewOut.map P.fp).map Prod.fst =
          (postInternal ++ postOverwrite ++ postOldOut.map Prod.fst ++ postNewOut.map Prod.fst).map P.fk := by
        simp [List.map_append, List.map_map, Function.comp_def, P.fp_fst]
      rw [hw, List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      simp only [Function.comp_def, P.fb_guardKeys]
      exact list_all_map_not_contains_perm P.fk_inj b.guardKeys _
    have h_sig : postWrapBypassSig (postOldOut.map P.fp) (postNewOut.map P.fp) (postOverwrite.map P.fk) =
        P.fb (postWrapBypassSig postOldOut postNewOut postOverwrite) := by
      cases postOverwrite <;>
        simp [postWrapBypassSig, BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
    have hao : (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal |>.mapSlotPerm P).allOutKeys =
        (BackTree.postWrap t post postOldOut postNewOut postOverwrite postInternal).allOutKeys.map P.fp := by
      simp only [BackTree.mapSlotPerm, BackTree.allOutKeys, o, List.map_append]
      rw [removeSlotKeys?_getD_map P.fp_inj]
    refine ⟨f,
      by cases postOverwrite <;>
           simp [BackTree.mapSlotPerm, BackTree.guardKeys, g, List.map_map, Function.comp_def, P.fp_fst],
      by simp only [BackTree.mapSlotPerm, BackTree.internalKeys, i]; rw [h_int, List.map_append, List.map_append],
      by simp [BackTree.mapSlotPerm, BackTree.writtenKeys, w, List.map_map, Function.comp_def, P.fp_fst],
      by simp only [BackTree.mapSlotPerm, BackTree.rawOwnedBypasses, r]; exact h_fil _,
      by simp only [BackTree.mapSlotPerm, BackTree.ownedBypasses, ob, List.map_cons]
         exact congr (congrArg List.cons h_sig) (h_fil _),
      br, bg, hao,
      by simp only [BackTree.mapSlotPerm, BackTree.allOutKeyTree, BackKeyTree.map, ot]
         congr 1; simp only [o, removeSlotKeys?_getD_map P.fp_inj, List.map_append],
      p⟩
  | .scopedPreWrap wrapFn coercions t => by
    obtain ⟨f, g, i, w, r, ob, br, bg, o, ot, p⟩ := BackTree.mapSlotPerm_props P t
    have h_fil : ∀ (xs : List BypassSig),
        ((xs.map P.fb).filter fun b =>
          b.guardKeys.all (!((coercions.map P.fc).map Prod.fst).contains ·)) =
        (xs.filter fun b => b.guardKeys.all (!(coercions.map Prod.fst).contains ·)).map P.fb := fun xs => by
      rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
      have hc_fst' : (coercions.map P.fc).map Prod.fst = (coercions.map Prod.fst).map P.fk := by
        simp [List.map_map, Function.comp_def, P.fc_fst]
      simp only [Function.comp_def, P.fb_guardKeys]
      rw [hc_fst']
      exact list_all_map_not_contains_perm P.fk_inj _ (coercions.map Prod.fst)
    refine ⟨f, g, i, w,
      by simp only [BackTree.mapSlotPerm, BackTree.rawOwnedBypasses, r]; exact h_fil _,
      by simp only [BackTree.mapSlotPerm, BackTree.ownedBypasses, ob]; exact h_fil _,
      br, bg, o, by simp [BackTree.mapSlotPerm, BackTree.allOutKeyTree, BackKeyTree.map, ot], p⟩
  | .bypass _ sig _ => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [BackTree.mapSlotPerm, BackTree.bypassGuardKeys, BackTree.bypassReqs, P.fb_guardKeys],
      rfl, rfl, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_guardInKeys (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).guardInKeys = t.guardInKeys.map P.fk
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.guardInKeys, List.map_append,
      BackTree.mapSlotPerm_guardInKeys P t₁, BackTree.mapSlotPerm_guardInKeys P t₂]
  | .preWrap _ _ preOldIn preFired preInternal t => by
    have ih := BackTree.mapSlotPerm_guardInKeys P t
    have hr := (BackTree.mapSlotPerm_props P t).2.2.2.2.1
    have hprom := preWrap_promote_map_fb P t.rawOwnedBypasses preInternal preFired preOldIn
    have hfm : ∀ xs : List BypassSig,
        (xs.map P.fb).flatMap (fun b => b.idleInKeys.map Prod.fst) =
        (xs.flatMap (fun b => b.idleInKeys.map Prod.fst)).map P.fk := by
      intro xs; induction xs with | nil => rfl | cons x xs ihxs =>
        simp [List.flatMap_cons, BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst, ihxs]
    simp only [BackTree.mapSlotPerm, BackTree.guardInKeys, ih, hr]
    rw [hprom, hfm, ← List.map_append]
  | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => by
    simp only [BackTree.mapSlotPerm, BackTree.guardInKeys, BackTree.mapSlotPerm_guardInKeys P t]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_postOldOutPairs (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).postOldOutPairs = t.postOldOutPairs.map P.fp
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.postOldOutPairs, List.map_append,
      BackTree.mapSlotPerm_postOldOutPairs P t₁, BackTree.mapSlotPerm_postOldOutPairs P t₂]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp only [BackTree.mapSlotPerm, BackTree.postOldOutPairs, BackTree.mapSlotPerm_postOldOutPairs P t]
  | .postWrap t _ _ _ postOverwrite _ => by
    cases postOverwrite <;>
      simp [BackTree.mapSlotPerm, BackTree.postOldOutPairs, BackTree.mapSlotPerm_postOldOutPairs P t]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_zeroInFiredKeys (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).zeroInFiredKeys = t.zeroInFiredKeys.map P.fk
  | .leaf u => by
    cases hu : u.inKeys <;>
      simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.zeroInFiredKeys, hu]
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.zeroInFiredKeys, List.map_append,
      BackTree.mapSlotPerm_zeroInFiredKeys P t₁, BackTree.mapSlotPerm_zeroInFiredKeys P t₂]
  | .preWrap _ _ _ _ _ t | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => by
    simp only [BackTree.mapSlotPerm, BackTree.zeroInFiredKeys, BackTree.mapSlotPerm_zeroInFiredKeys P t]
  | .bypass _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_doneFiredKeys (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).doneFiredKeys = t.doneFiredKeys.map P.fk
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.doneFiredKeys, List.map_append,
      BackTree.mapSlotPerm_doneFiredKeys P t₁, BackTree.mapSlotPerm_doneFiredKeys P t₂]
  | .preWrap _ _ _ _ _ t | .scopedPreWrap _ _ t => by
    simp only [BackTree.mapSlotPerm, BackTree.doneFiredKeys, List.map_append,
      BackTree.mapSlotPerm_doneFiredKeys P t]
  | .postWrap t _ _ postNewOut postOverwrite _ => by
    cases postOverwrite <;>
      simp [BackTree.mapSlotPerm, BackTree.doneFiredKeys, BackTree.mapSlotPerm_doneFiredKeys P t,
        List.map_map, Function.comp_def, P.fp_fst]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.zeroFiredLeafInKeys_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).zeroFiredLeafInKeys = t.zeroFiredLeafInKeys.map P.fk
  | .leaf u => by
    cases hu : u.firedSet <;>
      simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.zeroFiredLeafInKeys, hu,
        List.map_map, Function.comp_def, P.fp_fst]
  | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.zeroFiredLeafInKeys, List.map_append,
      BackTree.zeroFiredLeafInKeys_mapSlotPerm P t₁, BackTree.zeroFiredLeafInKeys_mapSlotPerm P t₂]
  | .preWrap _ _ _ _ _ t | .postWrap t _ _ _ _ _ | .scopedPreWrap _ _ t => by
    simp only [BackTree.mapSlotPerm, BackTree.zeroFiredLeafInKeys,
      BackTree.zeroFiredLeafInKeys_mapSlotPerm P t]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).CleanWF ↔ t.CleanWF
  | .leaf u => by
    simp only [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.CleanWF, ne_eq,
      List.map_eq_nil_iff]
    have h2 : (∀ p ∈ u.outKeys.map P.fp, p.1 ∈ u.firedSet.map P.fk) ↔
        (∀ p ∈ u.outKeys, p.1 ∈ u.firedSet) := by
      simp only [List.mem_map]
      constructor
      · intro h a ha
        rcases h (P.fp a) ⟨a, ha, rfl⟩ with ⟨k, hk, hka⟩
        rw [P.fp_fst] at hka
        exact (P.fk_inj hka) ▸ hk
      · rintro h _ ⟨a, ha, rfl⟩
        exact ⟨a.1, h a ha, (P.fp_fst a).symm⟩
    exact and_congr Iff.rfl (and_congr h2 Iff.rfl)
  | .bypass _ _ ik => by
    simp [BackTree.mapSlotPerm, BackTree.CleanWF]
  | .compose t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.CleanWF]
    exact and_congr (BackTree.CleanWF.mapSlotPerm P t₁) (BackTree.CleanWF.mapSlotPerm P t₂)
  | .seq t₁ t₂ => by
    have k1 := t₁.mapSlotPerm_props P
    have k2 := t₂.mapSlotPerm_props P
    simp only [BackTree.mapSlotPerm, BackTree.CleanWF, k1.2.2.1, k2.2.2.2.1]
    have hdisj : (∀ k ∈ t₁.internalKeys.map P.fk, k ∉ t₂.writtenKeys.map P.fk) ↔
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.writtenKeys) := by
      simp only [List.mem_map]
      constructor
      · intro h a ha hw
        exact h (P.fk a) ⟨a, ha, rfl⟩ ⟨a, hw, rfl⟩
      · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact h a ha ((P.fk_inj hba) ▸ hb)
    exact and_congr hdisj
      (and_congr (BackTree.CleanWF.mapSlotPerm P t₁) (BackTree.CleanWF.mapSlotPerm P t₂))
  | .preWrap _ _ pOld pF pInt t₀ => by
    simp only [BackTree.mapSlotPerm, BackTree.CleanWF, List.map_eq_nil_iff]
    have h2 : (∀ p ∈ pOld.map P.fp, p.1 ∈ pF.map P.fk) ↔ (∀ p ∈ pOld, p.1 ∈ pF) := by
      simp only [List.mem_map]
      constructor
      · intro h a ha
        rcases h (P.fp a) ⟨a, ha, rfl⟩ with ⟨k, hk, hka⟩
        rw [P.fp_fst] at hka
        exact (P.fk_inj hka) ▸ hk
      · rintro h _ ⟨a, ha, rfl⟩
        exact ⟨a.1, h a ha, (P.fp_fst a).symm⟩
    exact and_congr Iff.rfl (and_congr h2 (BackTree.CleanWF.mapSlotPerm P t₀))
  | .postWrap t₀ _ pOld pNew pOver pInt => by
    have k0 := t₀.mapSlotPerm_props P
    simp only [BackTree.mapSlotPerm, BackTree.CleanWF, ne_eq, List.map_eq_nil_iff, k0.2.2.2.1]
    have h_old_fst : (pOld.map P.fp).map Prod.fst = (pOld.map Prod.fst).map P.fk := by
      simp [List.map_map, Function.comp_def, P.fp_fst]
    have h_old_w : (∀ p ∈ pOld.map P.fp, p.1 ∈ t₀.writtenKeys.map P.fk) ↔
        (∀ p ∈ pOld, p.1 ∈ t₀.writtenKeys) := by
      simp only [List.mem_map]
      constructor
      · intro h a ha
        rcases h (P.fp a) ⟨a, ha, rfl⟩ with ⟨k, hk, hka⟩
        rw [P.fp_fst] at hka
        exact (P.fk_inj hka) ▸ hk
      · rintro h _ ⟨a, ha, rfl⟩
        exact ⟨a.1, h a ha, (P.fp_fst a).symm⟩
    have h_ov : (∀ k ∈ pOver.map P.fk, k ∈ (pOld.map P.fp).map Prod.fst) ↔
        (∀ k ∈ pOver, k ∈ pOld.map Prod.fst) := by
      rw [h_old_fst]; simp only [List.mem_map]
      exact ⟨fun h a ha => let ⟨b, hb, hba⟩ := h (P.fk a) ⟨a, ha, rfl⟩; (P.fk_inj hba) ▸ hb,
        by rintro h _ ⟨a, ha, rfl⟩; exact ⟨a, h a ha, rfl⟩⟩
    have h_new : (∀ p ∈ pNew.map P.fp, p.1 ∈ (pOld.map P.fp).map Prod.fst) ↔
        (∀ p ∈ pNew, p.1 ∈ pOld.map Prod.fst) := by
      rw [h_old_fst]; simp only [List.mem_map]
      constructor
      · intro h a ha
        rcases h (P.fp a) ⟨a, ha, rfl⟩ with ⟨k, hk, hka⟩
        rw [P.fp_fst] at hka
        exact (P.fk_inj hka) ▸ hk
      · rintro h _ ⟨a, ha, rfl⟩
        exact ⟨a.1, h a ha, (P.fp_fst a).symm⟩
    exact and_congr Iff.rfl (and_congr h_old_w (and_congr h_ov
      (and_congr (imp_congr_right fun _ => h_new) (BackTree.CleanWF.mapSlotPerm P t₀))))
  | .scopedPreWrap _ _ t₀ => by
    simp only [BackTree.mapSlotPerm, BackTree.CleanWF]
    exact BackTree.CleanWF.mapSlotPerm P t₀

end TreeMap

section TransportLemmas

variable {ctx : PolyTyCtx Eff krate fd}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripAllPosts_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).stripAllPosts = t.stripAllPosts.mapSlotPerm P
  | .leaf _ => rfl
  | .compose t₁ t₂ => by
    simp [BackTree.mapSlotPerm, BackTree.stripAllPosts,
      t₁.stripAllPosts_mapSlotPerm P, t₂.stripAllPosts_mapSlotPerm P]
  | .seq t₁ t₂ => by
    simp [BackTree.mapSlotPerm, BackTree.stripAllPosts,
      t₁.stripAllPosts_mapSlotPerm P, t₂.stripAllPosts_mapSlotPerm P]
  | .preWrap _ _ _ _ _ t₀ => by
    simp [BackTree.mapSlotPerm, BackTree.stripAllPosts, t₀.stripAllPosts_mapSlotPerm P]
  | .postWrap t₀ _ _ _ _ _ => by
    simp [BackTree.mapSlotPerm, BackTree.stripAllPosts, t₀.stripAllPosts_mapSlotPerm P]
  | .scopedPreWrap _ _ t₀ => by
    simp [BackTree.mapSlotPerm, BackTree.stripAllPosts, t₀.stripAllPosts_mapSlotPerm P]
  | .bypass _ _ _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.stripFiredPosts_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.mapSlotPerm P).stripFiredPosts dm = (t.stripFiredPosts dm).mapSlotPerm P
  | t, dm => by
    unfold BackTree.stripFiredPosts
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte]; exact t.stripAllPosts_mapSlotPerm P
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.stripFiredPosts_mapSlotPerm P dl, t₂.stripFiredPosts_mapSlotPerm P dr]
          | _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.stripFiredPosts_mapSlotPerm P dl, t₂.stripFiredPosts_mapSlotPerm P dr]
          | _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            simp only [BackTree.mapSlotPerm, t₀.stripFiredPosts_mapSlotPerm P di]
          | _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            simp only [BackTree.mapSlotPerm, t₀.stripFiredPosts_mapSlotPerm P di]
          | _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            simp only [BackTree.mapSlotPerm, t₀.stripFiredPosts_mapSlotPerm P di]
          | _ => rfl
      | leaf _ | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.unfiredLeaves_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.mapSlotPerm P).unfiredLeaves dm = (t.unfiredLeaves dm).map (BackLeaf.mapSlotPerm P)
  | t, dm => by
    unfold BackTree.unfiredLeaves
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> simp [BackTree.mapSlotPerm]
      | bypass d => cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> simp
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.unfiredLeaves_mapSlotPerm P dl, t₂.unfiredLeaves_mapSlotPerm P dr, List.map_append]
          | _ => simp [BackTree.mapSlotPerm]
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.unfiredLeaves_mapSlotPerm P dl, t₂.unfiredLeaves_mapSlotPerm P dr, List.map_append]
          | _ => simp [BackTree.mapSlotPerm]
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ => exact t₀.unfiredLeaves_mapSlotPerm P di
          | _ => simp [BackTree.mapSlotPerm]
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ => exact t₀.unfiredLeaves_mapSlotPerm P di
          | _ => simp [BackTree.mapSlotPerm]
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ => exact t₀.unfiredLeaves_mapSlotPerm P di
          | _ => simp [BackTree.mapSlotPerm]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.hasOwnedUnfired_mapSlotPerm (P : BackSlotPerm ctx)
    (owns : BackLeaf ctx GF → Bool) (t : BackTree ctx GF) (dm : BackDoneMask) :
    (t.mapSlotPerm P).hasOwnedUnfired owns dm =
      t.hasOwnedUnfired (fun v => owns (v.mapSlotPerm P)) dm := by
  apply Bool.eq_iff_iff.mpr
  simp only [BackTree.hasOwnedUnfired_eq_true_iff, BackTree.unfiredLeaves_mapSlotPerm, List.mem_map]
  exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, ho⟩ => ⟨v, hv, ho⟩, fun ⟨v, hv, ho⟩ => ⟨v.mapSlotPerm P, ⟨v, hv, rfl⟩, ho⟩⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.partitionForChild_mapSlotPerm (P : BackSlotPerm ctx)
    (owns : BackLeaf ctx GF → Bool) :
    ∀ (t : BackTree ctx GF) (dm : BackDoneMask),
      (t.mapSlotPerm P).partitionForChild owns dm =
        (t.partitionForChild (fun v => owns (v.mapSlotPerm P)) dm).mapSlotPerm P
  | t, dm => by
    unfold BackTree.partitionForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            by_cases ho : owns (u.mapSlotPerm P) = true
            · dsimp only [BackTree.mapSlotPerm]; rw [ho]; simp [BackTree.mapSlotPerm]
            · have hof : owns (u.mapSlotPerm P) = false := Bool.eq_false_iff.mpr ho
              dsimp only [BackTree.mapSlotPerm]; rw [hof]
              simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackSlotPerm.fb, BypassSig.map]
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.partitionForChild_mapSlotPerm P owns dl,
              t₂.partitionForChild_mapSlotPerm P owns dr]
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            simp only [BackTree.mapSlotPerm,
              t₁.partitionForChild_mapSlotPerm P owns dl,
              t₂.partitionForChild_mapSlotPerm P owns dr]
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap pre pNew pOld pF pInt t₀ =>
            dsimp only [BackTree.mapSlotPerm]
            rw [t₀.unfiredLeaves_mapSlotPerm P di, List.all_map]
            by_cases hkeep : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = true
            · simp only [Function.comp_def] at hkeep ⊢
              simp only [hkeep, ↓reduceIte, BackTree.mapSlotPerm,
                t₀.partitionForChild_mapSlotPerm P owns di]
            · simp only [Function.comp_def] at hkeep ⊢
              have hkf : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = false :=
                Bool.eq_false_iff.mpr hkeep
              simp only [hkf, Bool.false_eq_true, ↓reduceIte, BackTree.mapSlotPerm,
                t₀.partitionForChild_mapSlotPerm P owns di, preWrapBypassSig,
                BackSlotPerm.fb, BypassSig.map, List.map_nil]
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ post pOld pNew pOver pInt =>
            dsimp only [BackTree.mapSlotPerm]
            rw [t₀.unfiredLeaves_mapSlotPerm P di, List.all_map]
            by_cases hkeep : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = true
            · simp only [Function.comp_def] at hkeep ⊢
              simp only [hkeep, ↓reduceIte, BackTree.mapSlotPerm,
                t₀.partitionForChild_mapSlotPerm P owns di]
            · simp only [Function.comp_def] at hkeep ⊢
              have hkf : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = false :=
                Bool.eq_false_iff.mpr hkeep
              have hsig : postWrapBypassSig (pOld.map P.fp) (pNew.map P.fp) (pOver.map P.fk) =
                  P.fb (postWrapBypassSig pOld pNew pOver) := by
                cases pOver <;>
                  simp [postWrapBypassSig, BackSlotPerm.fb, BypassSig.map, List.map_map,
                    Function.comp_def, P.fp_fst]
              simp only [hkf, Bool.false_eq_true, ↓reduceIte, BackTree.mapSlotPerm,
                t₀.partitionForChild_mapSlotPerm P owns di, hsig, List.map_nil]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            simp only [BackTree.mapSlotPerm, t₀.partitionForChild_mapSlotPerm P owns di]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | postWrap _ _ _ _ _ _ | bypass _ _ _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackKeyTree.partitionNeedForChild_mapSlotPerm (P : BackSlotPerm ctx)
    (owns : BackLeaf ctx GF → Bool) :
    ∀ (k : BackKeyTree) (dm : BackDoneMask) (t : BackTree ctx GF),
      (k.map P.fp).partitionNeedForChild owns dm (t.mapSlotPerm P) =
        (k.partitionNeedForChild (fun v => owns (v.mapSlotPerm P)) dm t).map P.fp
  | k, dm, t => by
    unfold BackKeyTree.partitionNeedForChild
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            dsimp only [BackTree.mapSlotPerm]
            by_cases ho : owns (u.mapSlotPerm P) = true <;> simp [ho, BackKeyTree.map]
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases k with
            | compose k₁ k₂ =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map,
                k₁.partitionNeedForChild_mapSlotPerm P owns dl t₁,
                k₂.partitionNeedForChild_mapSlotPerm P owns dr t₂]
            | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ => rfl
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases k with
            | seq k₁ k₂ =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map,
                k₁.partitionNeedForChild_mapSlotPerm P owns dl t₁,
                k₂.partitionNeedForChild_mapSlotPerm P owns dr t₂]
            | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ => rfl
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ _ _ _ _ t₀ =>
            cases k with
            | preWrap conv k_ext k_t =>
              dsimp only [BackTree.mapSlotPerm, BackKeyTree.map]
              rw [t₀.unfiredLeaves_mapSlotPerm P di, List.all_map]
              have heq : (k_ext.map P.fp == k_t.map P.fp) = (k_ext == k_t) := by
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                exact ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
              rw [heq]
              by_cases hkeep : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = true
              · simp only [Function.comp_def] at hkeep ⊢
                simp only [hkeep, ↓reduceIte, BackKeyTree.map,
                  k_t.partitionNeedForChild_mapSlotPerm P owns di t₀]
                cases (conv || k_ext == k_t) <;> rfl
              · simp only [Function.comp_def] at hkeep ⊢
                have hkf : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = false :=
                  Bool.eq_false_iff.mpr hkeep
                simp only [hkf, Bool.false_eq_true, ↓reduceIte, BackKeyTree.map, List.map_nil,
                  k_t.partitionNeedForChild_mapSlotPerm P owns di t₀]
            | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ => rfl
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases k with
            | postWrap conv k₁ k₂ =>
              dsimp only [BackTree.mapSlotPerm, BackKeyTree.map]
              rw [t₀.unfiredLeaves_mapSlotPerm P di, List.all_map]
              have heq : (k₁.map P.fp == k₂.map P.fp) = (k₁ == k₂) := by
                apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
                exact ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
              rw [heq]
              by_cases hkeep : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = true
              · simp only [Function.comp_def] at hkeep ⊢
                simp only [hkeep, ↓reduceIte, BackKeyTree.map,
                  k₂.partitionNeedForChild_mapSlotPerm P owns di t₀]
                cases (conv || k₁ == k₂) <;> rfl
              · simp only [Function.comp_def] at hkeep ⊢
                have hkf : (t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) = false :=
                  Bool.eq_false_iff.mpr hkeep
                simp only [hkf, Bool.false_eq_true, ↓reduceIte, BackKeyTree.map, List.map_nil,
                  k₂.partitionNeedForChild_mapSlotPerm P owns di t₀]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ => rfl
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => rfl
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases k with
            | scopedPreWrap k_ext k_t =>
              dsimp only [BackTree.mapSlotPerm, BackKeyTree.map]
              rw [t₀.hasOwnedUnfired_mapSlotPerm P owns di, t₀.unfiredLeaves_mapSlotPerm P di, List.all_map]
              have hany : ((cs.map P.fc).any fun c => (k_t.map P.fp).flatten.contains (c.1, c.2.2)) =
                  (cs.any fun c => k_t.flatten.contains (c.1, c.2.2)) := by
                induction cs with
                | nil => rfl
                | cons c cs' ih =>
                  simp only [List.map_cons, List.any_cons, BackKeyTree.flatten_map,
                    P.fc_pair2, list_contains_map_perm P.fp_inj]
                  rw [← BackKeyTree.flatten_map, ih]
              rw [hany]
              simp only [Function.comp_def]
              rw [k_t.partitionNeedForChild_mapSlotPerm P owns di t₀]
              by_cases hkeep : ((t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) ||
                  (cs.any fun c => k_t.flatten.contains (c.1, c.2.2)) &&
                    t₀.hasOwnedUnfired (fun v => owns (v.mapSlotPerm P)) di) = true
              · simp only [hkeep, ↓reduceIte]
              · have hkf : ((t₀.unfiredLeaves di).all (fun v => owns (v.mapSlotPerm P)) ||
                    (cs.any fun c => k_t.flatten.contains (c.1, c.2.2)) &&
                      t₀.hasOwnedUnfired (fun v => owns (v.mapSlotPerm P)) di) = false :=
                  Bool.eq_false_iff.mpr hkeep
                simp only [hkf, Bool.false_eq_true, ↓reduceIte]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ => rfl
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | postWrap _ _ _ _ _ _ | bypass _ _ _ => rfl
      | bypass _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.matches_mapSlotPerm_iff (P : BackSlotPerm ctx) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {done : Bool},
      dm.Matches (t.mapSlotPerm P) done ↔ dm.Matches t done
  | dm, t, done => by
    cases dm with
    | leaf _ => cases t <;> simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | bypass _ => cases t <;> simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | compose _ dl dr =>
      cases t with
      | compose t₁ t₂ =>
        simp only [BackDoneMask.Matches, BackTree.mapSlotPerm,
          BackDoneMask.matches_mapSlotPerm_iff P (dm := dl) (t := t₁),
          BackDoneMask.matches_mapSlotPerm_iff P (dm := dr) (t := t₂)]
      | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
      | scopedPreWrap _ _ _ | bypass _ _ _ =>
        simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | seq _ dl dr =>
      cases t with
      | seq t₁ t₂ =>
        simp only [BackDoneMask.Matches, BackTree.mapSlotPerm,
          BackDoneMask.matches_mapSlotPerm_iff P (dm := dl) (t := t₁),
          BackDoneMask.matches_mapSlotPerm_iff P (dm := dr) (t := t₂)]
      | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
      | scopedPreWrap _ _ _ | bypass _ _ _ =>
        simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | preWrap _ di =>
      cases t with
      | preWrap _ _ _ _ _ t₀ =>
        simp only [BackDoneMask.Matches, BackTree.mapSlotPerm,
          BackDoneMask.matches_mapSlotPerm_iff P (dm := di) (t := t₀)]
      | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
      | scopedPreWrap _ _ _ | bypass _ _ _ =>
        simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | postWrap _ di =>
      cases t with
      | postWrap t₀ _ _ _ _ _ =>
        simp only [BackDoneMask.Matches, BackTree.mapSlotPerm,
          BackDoneMask.matches_mapSlotPerm_iff P (dm := di) (t := t₀)]
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
      | scopedPreWrap _ _ _ | bypass _ _ _ =>
        simp [BackDoneMask.Matches, BackTree.mapSlotPerm]
    | scopedPreWrap _ di =>
      cases t with
      | scopedPreWrap _ _ t₀ =>
        simp only [BackDoneMask.Matches, BackTree.mapSlotPerm,
          BackDoneMask.matches_mapSlotPerm_iff P (dm := di) (t := t₀)]
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
      | postWrap _ _ _ _ _ _ | bypass _ _ _ =>
        simp [BackDoneMask.Matches, BackTree.mapSlotPerm]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.noEmptyUnconvPre_mapSlotPerm_iff (P : BackSlotPerm ctx) :
    ∀ {t : BackTree ctx GF} {need : BackKeyTree},
      (t.mapSlotPerm P).NoEmptyUnconvPre (need.map P.fp) ↔ t.NoEmptyUnconvPre need
  | t, need => by
    cases t with
    | leaf _ => cases need <;> simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | bypass _ _ _ => cases need <;> simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | compose t₁ t₂ =>
      cases need with
      | compose n₁ n₂ =>
        simp only [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map,
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₁) (need := n₁),
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₂) (need := n₂)]
      | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
        simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | seq t₁ t₂ =>
      cases need with
      | seq n₁ n₂ =>
        simp only [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map,
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₁) (need := n₁),
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₂) (need := n₂)]
      | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
        simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | preWrap _ pNew _ pF _ t₀ =>
      cases need with
      | preWrap preConv _ n_t =>
        simp only [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map,
          ne_eq, List.map_eq_nil_iff,
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₀) (need := n_t)]
      | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
        simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | postWrap t₀ _ _ _ _ _ =>
      cases need with
      | postWrap _ _ n_t =>
        simp only [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map,
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₀) (need := n_t)]
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
        simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]
    | scopedPreWrap _ _ t₀ =>
      cases need with
      | scopedPreWrap _ n_t =>
        simp only [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map,
          BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t₀) (need := n_t)]
      | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
        simp [BackTree.NoEmptyUnconvPre, BackTree.mapSlotPerm, BackKeyTree.map]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.unfiredIdleAt_mapSlotPerm_iff (P : BackSlotPerm ctx) (m : SlotValMap ctx) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need : BackKeyTree},
      dm.UnfiredIdleAt m (t.mapSlotPerm P) (need.map P.fp) ↔
      dm.UnfiredIdleAt (P.fm m) t need
  | dm, t, need => by
    unfold BackDoneMask.UnfiredIdleAt
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            simp only [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, List.map_eq_nil_iff]
            have hex : (∃ q ∈ u.inKeys.map P.fp, m q.1 = none) ↔
                (∃ q ∈ u.inKeys, (P.fm m) q.1 = none) := by
              constructor
              · rintro ⟨_, hq, hqm⟩
                rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
                rw [P.fp_fst, ← P.fm_none] at hqm
                exact ⟨q, hq, hqm⟩
              · rintro ⟨q, hq, hqm⟩
                exact ⟨P.fp q, List.mem_map.mpr ⟨q, hq, rfl⟩, by rwa [P.fp_fst, ← P.fm_none]⟩
            exact or_congr Iff.rfl hex
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> simp [BackTree.mapSlotPerm]
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map]
              exact and_congr (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m)
                (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m)
            | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map]
              exact and_congr (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m)
                (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m)
            | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew _ pF _ t₀ =>
            cases need with
            | preWrap preConv _ n_t =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map, List.map_eq_nil_iff]
              have hex : (∃ p ∈ pNew.map P.fp, m p.1 = none) ↔
                  (∃ p ∈ pNew, (P.fm m) p.1 = none) := by
                constructor
                · rintro ⟨_, hp, hpm⟩
                  rw [List.mem_map] at hp; rcases hp with ⟨p, hp, rfl⟩
                  rw [P.fp_fst, ← P.fm_none] at hpm
                  exact ⟨p, hp, hpm⟩
                · rintro ⟨p, hp, hpm⟩
                  exact ⟨P.fp p, List.mem_map.mpr ⟨p, hp, rfl⟩, by rwa [P.fp_fst, ← P.fm_none]⟩
              exact and_congr (imp_congr_right fun _ => or_congr Iff.rfl hex)
                (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m)
            | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ _ _ _ _ =>
            cases need with
            | postWrap _ _ n_t =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map]
              exact BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ _ t₀ =>
            cases need with
            | scopedPreWrap _ n_t =>
              simp only [BackTree.mapSlotPerm, BackKeyTree.map]
              exact BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | bypass _ _ _ => simp [BackTree.mapSlotPerm]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem fwdCoerce_mapSlotPerm (P : BackSlotPerm ctx)
    (cs : List (BackSlotKey × SymTy × SymTy)) (p : BackSlotKey × SymTy) :
    fwdCoerce (cs.map P.fc) (P.fp p) = P.fp (fwdCoerce cs p) := by
  simp only [fwdCoerce, List.find?_map]
  have hpred : (fun c : BackSlotKey × SymTy × SymTy =>
        ((P.fp p).1 == (P.fc c).1) && ((P.fp p).2 == (P.fc c).2.1)) =
      (fun c => (p.1 == c.1) && (p.2 == c.2.1)) := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hp : P.fp p = P.fp (c.1, c.2.1) := by
        rw [← P.fc_pair1 c]; exact Prod.ext h1 h2
      have := Prod.mk.injEq .. |>.mp (P.fp_inj hp)
      exact ⟨this.1, this.2⟩
    · rintro ⟨h1, h2⟩
      have hp : P.fp p = P.fp (c.1, c.2.1) := congrArg P.fp (Prod.ext h1 h2)
      rw [← P.fc_pair1 c] at hp
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  have hfind : List.find? ((fun c : BackSlotKey × SymTy × SymTy =>
        ((P.fp p).1 == c.1) && ((P.fp p).2 == c.2.1)) ∘ P.fc) cs =
      List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) cs :=
    congrArg (fun f => List.find? f cs) hpred
  rw [hfind]
  cases List.find? (fun c => (p.1 == c.1) && (p.2 == c.2.1)) cs with
  | none => rfl
  | some c => simp [Option.map, P.fc_pair2]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreeUnblockedOut_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)}
      {nt ot : BackKeyTree} {blocked readyOut : List (BackSlotKey × SymTy)},
      BackTreeUnblockedOut t remSelf nt ot blocked readyOut →
      BackTreeUnblockedOut (t.mapSlotPerm P) (remSelf.map P.fp)
        (nt.map P.fp) (ot.map P.fp) (blocked.map P.fp) (readyOut.map P.fp) := by
  intro t remSelf nt ot blocked readyOut hu
  induction hu with
  | nil => exact .nil
  | @empty_blocked t₀ remSelf₀ nt₀ ot₀ =>
    have hb := BackTreeUnblockedOut.empty_blocked (t := t₀.mapSlotPerm P)
      (remSelf := remSelf₀.map P.fp) (nt := nt₀.map P.fp) (ot := ot₀.map P.fp)
    simpa only [List.map_nil, BackKeyTree.flatten_map] using hb
  | mono_ready hs _ ih =>
    refine .mono_ready (fun _ hq => ?_) ih
    rw [List.mem_map] at hq ⊢; rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hs a ha, rfl⟩
  | append _ _ ih1 ih2 =>
    simpa only [List.map_append] using BackTreeUnblockedOut.append ih1 ih2
  | @leaf u remSelf₀ nt₀ ot₀ blocked₀ hdisj =>
    have hlf := BackTreeUnblockedOut.leaf (u := u.mapSlotPerm P)
      (remSelf := remSelf₀.map P.fp) (nt := nt₀.map P.fp) (ot := ot₀.map P.fp)
      (blocked := blocked₀.map P.fp)
      (fun _ hp hm => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hm
        rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisj a ha ((P.fp_inj hba).symm ▸ hb))
    simpa only [BackTree.mapSlotPerm, BackKeyTree.flatten_map] using hlf
  | preWrapFalse hdisjNew _ ih =>
    exact .preWrapFalse (fun _ hp hm => by
      rw [List.mem_map] at hp hm
      rcases hp with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
      exact hdisjNew a ha ((P.fp_inj hba) ▸ hb)) ih
  | preWrapTrue _ ih => exact .preWrapTrue ih
  | postWrapFalse hdisjOld hsub _ ih =>
    exact .postWrapFalse
      (fun _ hq hm => by
        rw [List.mem_map] at hq hm
        rcases hq with ⟨a, ha, rfl⟩; rcases hm with ⟨b, hb, hba⟩
        exact hdisjOld a ha ((P.fp_inj hba) ▸ hb))
      (fun _ hq => by
        rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
        rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩)
      ih
  | postWrapFalse_conv hsub _ ih =>
    exact .postWrapFalse_conv (fun _ hq => by
      rw [List.mem_map] at hq; rw [BackKeyTree.flatten_map, List.mem_map]
      rcases hq with ⟨a, ha, rfl⟩; exact ⟨a, hsub a ha, rfl⟩) ih
  | postWrapTrue _ ih => exact .postWrapTrue ih
  | @scopedPreWrap _ cs _ _ _ _ _ blocked_s _ _ ih =>
    have hcoe : (blocked_s.map P.fp).map (fwdCoerce (cs.map P.fc)) =
        (blocked_s.map (fwdCoerce cs)).map P.fp := by
      simp only [List.map_map, Function.comp_def]
      congr 1; funext p; exact fwdCoerce_mapSlotPerm P cs p
    dsimp only [BackTree.mapSlotPerm, BackKeyTree.map]
    refine .scopedPreWrap ?_
    rw [hcoe]; exact ih
  | @compose_left t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    refine .compose_left (s₁ := s₁.map P.fp) (edge₁ := edge₁.map P.fp)
      (s₂ := s₂.map P.fp) (edge₂ := edge₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen P.fp P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs2o (P.fp q))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (by simpa only [List.map_append] using ih)
  | @compose_right t₁ t₂ remSelf₀ s₁ edge₁ s₂ edge₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    refine .compose_right (s₁ := s₁.map P.fp) (edge₁ := edge₁.map P.fp)
      (s₂ := s₂.map P.fp) (edge₂ := edge₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen P.fp P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs2o (P.fp q))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (by simpa only [List.map_append] using ih1) ih2
  | @seq_left t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ ih =>
    refine .seq_left (s₁ := s₁.map P.fp) (edge₂ := edge₂.map P.fp) (s₂ := s₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen P.fp P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs2o (P.fp q))
      (fun _ hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact hni2 a ha ((P.fp_inj hba) ▸ hb))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      ih
  | @seq_right t₁ t₂ remSelf₀ s₁ edge₂ s₂ nt₁ nt₂ ot₁ ot₂ _ _ hrem hs1o hs2o hni2 hni1 ho12 _ _ ih1 ih2 =>
    refine .seq_right (s₁ := s₁.map P.fp) (edge₂ := edge₂.map P.fp) (s₂ := s₂.map P.fp)
      (fun q => by simp only [list_count_map_swap_gen P.fp P.fp_inv]; exact hrem (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs1o (P.fp q))
      (fun q => by simp only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]; exact hs2o (P.fp q))
      (fun _ hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact hni2 a ha ((P.fp_inj hba) ▸ hb))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      ih1 ih2

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePlan_mapSlotPerm (P : BackSlotPerm ctx) :
    ∀ {t : BackTree ctx GF} {remSelf : List (BackSlotKey × SymTy)} {nt ot : BackKeyTree},
      (hp : BackTreePlan t remSelf nt ot) →
      BackTreePlan (t.mapSlotPerm P) (remSelf.map P.fp) (nt.map P.fp) (ot.map P.fp)
  | _, _, _, _, .leaf _ _ _ => .leaf _ _ _
  | _, _, _, _, .bypass _ _ _ _ _ => .bypass _ _ _ _ _
  | _, _, _, _, .preWrapFalse _ _ _ _ _ hp h1 h2 h3 h4 =>
    .preWrapFalse _ _ _ _ _ (BackTreePlan_mapSlotPerm P hp)
      (fun _ hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h1 a ha ((P.fp_inj hba) ▸ hb))
      (fun _ hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h2 a ha ((P.fp_inj hba) ▸ hb))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using h3 (P.fp q))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using h4 (P.fp q))
  | _, _, _, _, .preWrapTrue _ _ _ _ _ hp => .preWrapTrue _ _ _ _ _ (BackTreePlan_mapSlotPerm P hp)
  | _, _, _, _, .postWrapFalse _ _ _ _ _ hp h1 h2 h3 =>
    .postWrapFalse _ _ _ _ _ (BackTreePlan_mapSlotPerm P hp)
      (fun _ hp_m hr => by
        rw [List.mem_map] at hp_m hr; rcases hp_m with ⟨a, ha, rfl⟩; rcases hr with ⟨b, hb, hba⟩
        exact h1 a ha ((P.fp_inj hba) ▸ hb))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using h2 (P.fp q))
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using h3 (P.fp q))
  | _, _, _, _, .postWrapTrue _ _ _ _ _ hp => .postWrapTrue _ _ _ _ _ (BackTreePlan_mapSlotPerm P hp)
  | _, _, _, _, .scopedPreWrap _ _ cs_rem hp hcs hcnt =>
    .scopedPreWrap _ _ (cs_rem.map P.fc) (BackTreePlan_mapSlotPerm P hp)
      (fun _ hc => by
        rw [List.mem_map] at hc; rcases hc with ⟨c₀, hc₀, rfl⟩
        obtain ⟨hm, hn1, hn2⟩ := hcs c₀ hc₀
        refine ⟨List.mem_map.mpr ⟨c₀, hm, rfl⟩, fun hr => ?_, fun hr => ?_⟩
        · rw [P.fc_pair1 c₀, List.mem_map] at hr; rcases hr with ⟨q, hq, hqe⟩
          exact hn1 ((P.fp_inj hqe) ▸ hq)
        · rw [P.fc_pair2 c₀, List.mem_map] at hr; rcases hr with ⟨q, hq, hqe⟩
          exact hn2 ((P.fp_inj hqe) ▸ hq))
      (fun q => by
        have hm1 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.2)) =
            (cs_rem.map fun c => (c.1, c.2.2)).map P.fp := by
          simp [List.map_map, Function.comp_def, P.fc_pair2]
        have hm2 : ((cs_rem.map P.fc).map fun c => (c.1, c.2.1)) =
            (cs_rem.map fun c => (c.1, c.2.1)).map P.fp := by
          simp [List.map_map, Function.comp_def, P.fc_pair1]
        rw [hm1, hm2]
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using hcnt (P.fp q))
  | _, _, _, _, .compose_rlr (edge₁ := edge₁) (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 hu =>
    .compose_rlr (edge₁ := edge₁.map P.fp) (edge₂ := edge₂.map P.fp)
      (BackTreePlan_mapSlotPerm P h1) (BackTreePlan_mapSlotPerm P h2)
      (fun q => by simpa only [list_count_map_swap_gen P.fp P.fp_inv] using hrem (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hs1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hs2 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hn1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hn2 (P.fp q))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni2 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni2 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
      (BackTreeUnblockedOut_mapSlotPerm P hu)
  | _, _, _, _, .seq (edge₂ := edge₂) h1 h2 hrem hs1 hs2 hn1 hn2 hni2 hni1 ho12 =>
    .seq (edge₂ := edge₂.map P.fp)
      (BackTreePlan_mapSlotPerm P h1) (BackTreePlan_mapSlotPerm P h2)
      (fun q => by simpa only [list_count_map_swap_gen P.fp P.fp_inv] using hrem (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hs1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hs2 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hn1 (P.fp q))
      (fun q => by simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv] using hn2 (P.fp q))
      (fun _ hp hf => by
        rw [List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact hni2 a ha ((P.fp_inj hba) ▸ hb))
      (fun _ hp hf => by
        simp only [List.mem_append, List.mem_map] at hp; rw [BackKeyTree.flatten_map, List.mem_map] at hf
        rcases hf with ⟨q, hq, hqp⟩; rcases hp with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
        · exact hni1 a (List.mem_append_left _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq)
        · exact hni1 a (List.mem_append_right _ ha) ((P.fp_inj (he.trans hqp.symm)) ▸ hq))
      (fun _ hp hf => by
        rw [BackKeyTree.flatten_map, List.mem_map] at hp hf
        rcases hp with ⟨a, ha, rfl⟩; rcases hf with ⟨b, hb, hba⟩
        exact ho12 a ha ((P.fp_inj hba) ▸ hb))
end TransportLemmas

section PropTransportHelpers

variable {ctx : PolyTyCtx Eff krate fd} (P : BackSlotPerm ctx)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem count_le_map_fp_iff (xs ys : List (BackSlotKey × SymTy)) :
    (∀ q, (xs.map P.fp).count q ≤ (ys.map P.fp).count q) ↔ (∀ q, xs.count q ≤ ys.count q) := by
  constructor
  · intro h q
    have hq := h (P.fp q)
    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using hq
  · intro h q
    simpa only [list_count_map_swap_gen P.fp P.fp_inv] using h (P.fp q)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem count_add_eq_map_fp_iff (x1 y1 x2 y2 : List (BackSlotKey × SymTy)) :
    (∀ q, (x1.map P.fp).count q + (y1.map P.fp).count q =
          (x2.map P.fp).count q + (y2.map P.fp).count q) ↔
    (∀ q, x1.count q + y1.count q = x2.count q + y2.count q) := by
  constructor
  · intro h q
    have hq := h (P.fp q)
    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using hq
  · intro h q
    simpa only [list_count_map_swap_gen P.fp P.fp_inv] using h (P.fp q)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forall_not_mem_map_fk_iff (ks ws : List BackSlotKey) :
    (∀ k ∈ ks.map P.fk, k ∉ ws.map P.fk) ↔ (∀ k ∈ ks, k ∉ ws) := by
  simp only [List.mem_map]
  constructor
  · intro h a ha hb; exact h (P.fk a) ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩; exact h a ha ((P.fk_inj hba) ▸ hb)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forall_none_not_mem_map_fk_iff (m : SlotValMap ctx) (ks ws : List BackSlotKey) :
    (∀ k ∈ ks.map P.fk, m k = none → k ∉ ws.map P.fk) ↔
    (∀ k ∈ ks, (P.fm m) k = none → k ∉ ws) := by
  simp only [List.mem_map, P.fm_none]
  constructor
  · intro h a ha hm hw; exact h (P.fk a) ⟨a, ha, rfl⟩ hm ⟨a, hw, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ hm ⟨b, hb, hba⟩; exact h a ha hm ((P.fk_inj hba) ▸ hb)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forall_fst_ne_map_fp_iff (ps qs : List (BackSlotKey × SymTy)) :
    (∀ p ∈ ps.map P.fp, ∀ q ∈ qs.map P.fp, p.1 ≠ q.1) ↔
    (∀ p ∈ ps, ∀ q ∈ qs, p.1 ≠ q.1) := by
  simp only [List.mem_map]
  constructor
  · intro h a ha b hb heq
    exact h (P.fp a) ⟨a, ha, rfl⟩ (P.fp b) ⟨b, hb, rfl⟩ (by simp [P.fp_fst, heq])
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
    simp only [P.fp_fst] at heq
    exact h a ha b hb (P.fk_inj heq)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forall_bypass_cross_map_iff (m : SlotValMap ctx)
    (brs obs rbs : List BypassSig) (ws : List BackSlotKey) :
    (∀ b ∈ brs.map P.fb, b.DoneAt m ∨ b ∈ obs.map P.fb ∨ b ∈ rbs.map P.fb ∨
      ∀ k ∈ b.guardKeys, m k = none → k ∉ ws.map P.fk) ↔
    (∀ b ∈ brs, b.DoneAt (P.fm m) ∨ b ∈ obs ∨ b ∈ rbs ∨
      ∀ k ∈ b.guardKeys, (P.fm m) k = none → k ∉ ws) := by
  constructor
  · intro h b hb
    rcases h (P.fb b) (List.mem_map.mpr ⟨b, hb, rfl⟩) with hd | ho | hr | hg
    · exact Or.inl ((P.doneAt_fb_iff_symm m b).mp hd)
    · rw [List.mem_map] at ho; rcases ho with ⟨o, ho, heo⟩; exact Or.inr (Or.inl ((P.fb_inj heo) ▸ ho))
    · rw [List.mem_map] at hr; rcases hr with ⟨r, hr, her⟩; exact Or.inr (Or.inr (Or.inl ((P.fb_inj her) ▸ hr)))
    · rw [P.fb_guardKeys] at hg
      exact Or.inr (Or.inr (Or.inr ((forall_none_not_mem_map_fk_iff P m b.guardKeys ws).mp hg)))
  · rintro h _ hb_mem
    rw [List.mem_map] at hb_mem; rcases hb_mem with ⟨b, hb, rfl⟩
    rcases h b hb with hd | ho | hr | hg
    · exact Or.inl ((P.doneAt_fb_iff_symm m b).mpr hd)
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨b, ho, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl (List.mem_map.mpr ⟨b, hr, rfl⟩)))
    · rw [P.fb_guardKeys]
      exact Or.inr (Or.inr (Or.inr ((forall_none_not_mem_map_fk_iff P m b.guardKeys ws).mpr hg)))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem forall_bypass_guard_map_iff (m : SlotValMap ctx)
    (brs : List BypassSig) (ks : List BackSlotKey) :
    (∀ b ∈ brs.map P.fb, b.DoneAt m ∨ ∀ k ∈ b.guardKeys, k ∉ ks.map P.fk) ↔
    (∀ b ∈ brs, b.DoneAt (P.fm m) ∨ ∀ k ∈ b.guardKeys, k ∉ ks) := by
  constructor
  · intro h b hb
    rcases h (P.fb b) (List.mem_map.mpr ⟨b, hb, rfl⟩) with hd | hg
    · exact Or.inl ((P.doneAt_fb_iff_symm m b).mp hd)
    · rw [P.fb_guardKeys] at hg
      exact Or.inr ((forall_not_mem_map_fk_iff P b.guardKeys ks).mp hg)
  · rintro h _ hb_mem
    rw [List.mem_map] at hb_mem; rcases hb_mem with ⟨b, hb, rfl⟩
    rcases h b hb with hd | hg
    · exact Or.inl ((P.doneAt_fb_iff_symm m b).mpr hd)
    · rw [P.fb_guardKeys]
      exact Or.inr ((forall_not_mem_map_fk_iff P b.guardKeys ks).mpr hg)

end PropTransportHelpers

section MaskAndSafeTransport

variable {ctx : PolyTyCtx Eff krate fd}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.consistentWith_mapSlotPerm_iff (P : BackSlotPerm ctx) (m : SlotValMap ctx) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      dm.ConsistentWith m (t.mapSlotPerm P) (need.map P.fp) (unemOut.map P.fp) ↔
      dm.ConsistentWith (P.fm m) t need unemOut
  | dm, t, need, unemOut => by
    unfold BackDoneMask.ConsistentWith
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte, BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have kt := t.mapSlotPerm_props P
      simp only [kt.1, kt.2.2.2.2.1, kt.2.2.2.2.2.1, ← List.map_append]
      rw [P.allFired_fm_iff]
      have hbp : (∀ b ∈ (t.rawOwnedBypasses ++ t.ownedBypasses).map P.fb, b.DoneAt m) ↔
          (∀ b ∈ t.rawOwnedBypasses ++ t.ownedBypasses, b.DoneAt (P.fm m)) := by
        simp only [List.mem_map]
        exact ⟨fun h b hb => (P.doneAt_fb_iff_symm m b).mp (h (P.fb b) ⟨b, hb, rfl⟩),
          by rintro h _ ⟨b, hb, rfl⟩; exact (P.doneAt_fb_iff_symm m b).mpr (h b hb)⟩
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl hbp))
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            simp only [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm]
            rw [P.disjoint_fm_iff]
            exact and_congr Iff.rfl (and_congr
              ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
              ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩)
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ =>
            simp only [BackTree.mapSlotPerm]
            exact and_congr
              ⟨fun h => BackKeyTree.map_inj_perm P (by simpa [BackKeyTree.map] using h),
               fun h => by simpa [BackKeyTree.map] using congrArg (BackKeyTree.map P.fp) h⟩
              ⟨fun h => BackKeyTree.map_inj_perm P (by simpa [BackKeyTree.map] using h),
               fun h => by simpa [BackKeyTree.map] using congrArg (BackKeyTree.map P.fp) h⟩
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ => simp [BackTree.mapSlotPerm]
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map]
                exact and_congr (BackDoneMask.consistentWith_mapSlotPerm_iff P m)
                  (BackDoneMask.consistentWith_mapSlotPerm_iff P m)
              | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map]
                exact and_congr (BackDoneMask.consistentWith_mapSlotPerm_iff P m)
                  (BackDoneMask.consistentWith_mapSlotPerm_iff P m)
              | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew pOld pF _ t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap co o_ext o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  ne_eq, List.map_eq_nil_iff]
                have h_eq : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_nt : (n_t.map P.fp = n_ext.map P.fp) ↔ (n_t = n_ext) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_mem : (∀ p ∈ pNew.map P.fp, p ∈ n_ext.flatten.map P.fp) ↔
                    (∀ p ∈ pNew, p ∈ n_ext.flatten) := by
                  simp only [List.mem_map]
                  exact ⟨fun h a ha => let ⟨b, hb, hba⟩ := h (P.fp a) ⟨a, ha, rfl⟩; (P.fp_inj hba) ▸ hb,
                    by rintro h _ ⟨a, ha, rfl⟩; exact ⟨a, h a ha, rfl⟩⟩
                rw [P.disjoint_fm_iff, P.allFired_fm_iff]
                exact and_congr (and_congr Iff.rfl h_eq) (and_congr Iff.rfl
                  (and_congr (imp_congr_right fun _ =>
                    and_congr Iff.rfl (and_congr (count_le_map_fp_iff P _ _)
                      (and_congr (count_le_map_fp_iff P _ _)
                        (and_congr (count_add_eq_map_fp_iff P _ _ _ _) h_mem))))
                    (and_congr (imp_congr_right fun _ => and_congr h_nt Iff.rfl)
                      (BackDoneMask.consistentWith_mapSlotPerm_iff P m))))
              | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ postOld postNew postOver _ =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  ne_eq, List.map_eq_nil_iff, List.isEmpty_map]
                have h_nt : (n_ext.map P.fp = n_t.map P.fp) ↔ (n_ext = n_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_ot : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_old_fst : (postOld.map P.fp).map Prod.fst = (postOld.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_new_fst : (postNew.map P.fp).map Prod.fst = (postNew.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_if : (if postOver.isEmpty then (postNew.map P.fp).map Prod.fst else []) =
                    (if postOver.isEmpty then postNew.map Prod.fst else []).map P.fk := by
                  cases postOver.isEmpty <;> simp [h_new_fst]
                rw [h_if, h_old_fst, h_new_fst, P.disjoint_fm_iff, P.disjoint_fm_iff,
                  P.allFired_fm_iff, P.overwritten_fm_iff]
                exact and_congr (and_congr Iff.rfl h_nt) (and_congr Iff.rfl
                  (and_congr (imp_congr_right fun _ =>
                    and_congr Iff.rfl (and_congr Iff.rfl
                      (and_congr (count_le_map_fp_iff P _ _) (count_add_eq_map_fp_iff P _ _ _ _))))
                    (and_congr (imp_congr_right fun _ => and_congr h_ot Iff.rfl)
                      (BackDoneMask.consistentWith_mapSlotPerm_iff P m))))
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map]
                have h_ot : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have hany : ((cs.map P.fc).any fun c => (n_t.flatten.map P.fp).contains (c.1, c.2.2)) =
                    (cs.any fun c => n_t.flatten.contains (c.1, c.2.2)) := by
                  induction cs with
                  | nil => rfl
                  | cons c cs' ih =>
                    simp only [List.map_cons, List.any_cons, P.fc_pair2, list_contains_map_perm P.fp_inj, ih]
                have h_coe : (∀ c ∈ cs.map P.fc, (c.1, c.2.2) ∈ n_t.flatten.map P.fp →
                      (c.1, c.2.1) ∈ n_ext.flatten.map P.fp) ↔
                    (∀ c ∈ cs, (c.1, c.2.2) ∈ n_t.flatten → (c.1, c.2.1) ∈ n_ext.flatten) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h c hc hn
                    have hres := h (P.fc c) ⟨c, hc, rfl⟩
                      (by rw [P.fc_pair2]; exact ⟨_, hn, rfl⟩)
                    rw [P.fc_pair1] at hres
                    rcases hres with ⟨q, hq, hqe⟩
                    exact (P.fp_inj hqe) ▸ hq
                  · rintro h _ ⟨c, hc, rfl⟩ hn
                    rw [P.fc_pair2] at hn
                    rcases hn with ⟨q, hq, hqe⟩
                    rw [P.fc_pair1]
                    exact ⟨_, h c hc ((P.fp_inj hqe) ▸ hq), rfl⟩
                rw [hany]
                have hcnt : (∀ q, (n_ext.flatten.map P.fp).count q = (n_t.flatten.map P.fp).count q) ↔
                    (∀ q, n_ext.flatten.count q = n_t.flatten.count q) := by
                  constructor
                  · intro h q
                    have hq := h (P.fp q)
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using hq
                  · intro h q
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv] using h (P.fp q)
                exact and_congr h_ot (and_congr h_coe (and_congr (imp_congr_right fun _ => hcnt)
                  (BackDoneMask.consistentWith_mapSlotPerm_iff P m)))
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | bypass _ _ _ => simp [BackTree.mapSlotPerm]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackDoneMask.wellFormedRun_mapSlotPerm_iff (P : BackSlotPerm ctx) (m : SlotValMap ctx) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      dm.WellFormedRun m (t.mapSlotPerm P) (need.map P.fp) (unemOut.map P.fp) ↔
      dm.WellFormedRun (P.fm m) t need unemOut
  | dm, t, need, unemOut => by
    unfold BackDoneMask.WellFormedRun
    by_cases hd : dm.isDone = true
    · simp only [hd, ↓reduceIte, t.mapSlotPerm_doneFiredKeys P, t.mapSlotPerm_postOldOutPairs P]
      rw [← P.allFired_fm_iff, ← P.overwritten_fm_iff]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            simp only [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm]
            exact and_congr
              ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
              ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | bypass _ _ _ =>
            simp only [BackTree.mapSlotPerm]
            exact and_congr
              ⟨fun h => BackKeyTree.map_inj_perm P (by simpa [BackKeyTree.map] using h),
               fun h => by simpa [BackKeyTree.map] using congrArg (BackKeyTree.map P.fp) h⟩
              ⟨fun h => BackKeyTree.map_inj_perm P (by simpa [BackKeyTree.map] using h),
               fun h => by simpa [BackKeyTree.map] using congrArg (BackKeyTree.map P.fp) h⟩
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ => simp [BackTree.mapSlotPerm]
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                have k1 := t₁.mapSlotPerm_props P; have k2 := t₂.mapSlotPerm_props P
                simp only [BackTree.mapSlotPerm, BackKeyTree.map,
                  k1.2.1, k2.2.1, k1.2.2.2.1, k2.2.2.2.1, k1.2.2.2.2.1, k2.2.2.2.2.1,
                  k1.2.2.2.2.2.1, k2.2.2.2.2.2.1, k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1]
                exact and_congr (forall_none_not_mem_map_fk_iff P m _ _)
                  (and_congr (forall_none_not_mem_map_fk_iff P m _ _)
                    (and_congr (forall_bypass_cross_map_iff P m _ _ _ _)
                      (and_congr (forall_bypass_cross_map_iff P m _ _ _ _)
                        (and_congr (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m)
                          (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m)))))
              | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                have k1 := t₁.mapSlotPerm_props P; have k2 := t₂.mapSlotPerm_props P
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  k1.2.1, k2.2.1, k1.2.2.1, k1.2.2.2.1, k2.2.2.2.1, k1.2.2.2.2.1, k2.2.2.2.2.1,
                  k1.2.2.2.2.2.1, k2.2.2.2.2.2.1, k1.2.2.2.2.2.2.1, k2.2.2.2.2.2.2.1,
                  k2.2.2.2.2.2.2.2.2.1]
                have h_out_fst : (t₂.allOutKeys.map P.fp).map Prod.fst =
                    (t₂.allOutKeys.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                rw [h_out_fst]
                exact and_congr (forall_none_not_mem_map_fk_iff P m _ _)
                  (and_congr (forall_none_not_mem_map_fk_iff P m _ _)
                    (and_congr (forall_bypass_cross_map_iff P m _ _ _ _)
                      (and_congr (forall_bypass_cross_map_iff P m _ _ _ _)
                        (and_congr (forall_fst_ne_map_fp_iff P _ _)
                          (and_congr (forall_not_mem_map_fk_iff P _ _)
                            (and_congr (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m)
                              (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m)))))))
              | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew pOld pF pInt t₀ =>
            cases need with
            | preWrap preConv n_ext n_t =>
              cases unemOut with
              | preWrap co o_ext o_t =>
                have k0 := t₀.mapSlotPerm_props P
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  ne_eq, List.map_eq_nil_iff, k0.2.1, k0.2.2.1, k0.2.2.2.1,
                  k0.2.2.2.2.2.2.1, k0.2.2.2.2.2.2.2.2.1]
                have h_ot : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_old_fst : (pOld.map P.fp).map Prod.fst = (pOld.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_inF : (∀ p ∈ pOld.map P.fp, p.1 ∈ pF.map P.fk) ↔ (∀ p ∈ pOld, p.1 ∈ pF) := by
                  constructor
                  · intro h a ha
                    have hk := h (P.fp a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
                    rw [P.fp_fst, List.mem_map] at hk
                    rcases hk with ⟨b, hb, hba⟩
                    exact (P.fk_inj hba) ▸ hb
                  · rintro h _ hp
                    rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
                    rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, h a ha, rfl⟩
                have h_fst_not : ∀ (ps : List (BackSlotKey × SymTy)) (ws : List BackSlotKey),
                    (∀ p ∈ ps.map P.fp, p.1 ∉ ws.map P.fk) ↔ (∀ p ∈ ps, p.1 ∉ ws) := fun ps ws => by
                  constructor
                  · intro h a ha hw
                    exact h (P.fp a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
                      (by rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, hw, rfl⟩)
                  · rintro h _ hp hw
                    rw [List.mem_map] at hp hw
                    rcases hp with ⟨a, ha, rfl⟩; rcases hw with ⟨k, hk, hka⟩
                    rw [P.fp_fst] at hka; exact h a ha ((P.fk_inj hka) ▸ hk)
                have h_nt_cov : (∀ q ∈ n_t.flatten.map P.fp, q.1 ∈ pF.map P.fk ∨ q ∈ n_ext.flatten.map P.fp) ↔
                    (∀ q ∈ n_t.flatten, q.1 ∈ pF ∨ q ∈ n_ext.flatten) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h a ha
                    rcases h (P.fp a) ⟨a, ha, rfl⟩ with ⟨k, hk, hka⟩ | ⟨b, hb, hba⟩
                    · exact Or.inl ((P.fk_inj (hka.trans (P.fp_fst a))) ▸ hk)
                    · exact Or.inr ((P.fp_inj hba) ▸ hb)
                  · rintro h _ ⟨a, ha, rfl⟩
                    rcases h a ha with haF | haE
                    · exact Or.inl ⟨a.1, haF, (P.fp_fst a).symm⟩
                    · exact Or.inr ⟨a, haE, rfl⟩
                rw [h_old_fst, ← List.map_append, nodup_map_inj_iff P.fk_inj]
                have h_pre3 : pInt.map P.fk ++ pF.map P.fk ++ (pOld.map Prod.fst).map P.fk =
                    (pInt ++ pF ++ pOld.map Prod.fst).map P.fk := by simp [List.map_append]
                rw [h_pre3]
                exact and_congr Iff.rfl (and_congr h_ot (and_congr h_inF (and_congr Iff.rfl
                  (and_congr Iff.rfl (and_congr (forall_not_mem_map_fk_iff P _ _)
                    (and_congr (forall_fst_ne_map_fp_iff P _ _)
                      (and_congr (h_fst_not pOld _)
                        (and_congr (h_fst_not pNew _)
                          (and_congr (forall_not_mem_map_fk_iff P _ _)
                            (and_congr (imp_congr_right fun _ =>
                              and_congr h_nt_cov (forall_bypass_guard_map_iff P m _ _))
                              (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m)))))))))))
              | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ postOld postNew postOver postInt =>
            cases need with
            | postWrap cn n_ext n_t =>
              cases unemOut with
              | postWrap postConv o_ext o_t =>
                have k0 := t₀.mapSlotPerm_props P
                have hgi := t₀.mapSlotPerm_guardInKeys P
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  List.length_map, ne_eq, List.map_eq_nil_iff, List.isEmpty_map,
                  k0.1, k0.2.2.1, k0.2.2.2.1, k0.2.2.2.2.2.2.1, k0.2.2.2.2.2.2.2.2.1, hgi]
                have h_nt : (n_ext.map P.fp = n_t.map P.fp) ↔ (n_ext = n_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_ot : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have h_old_fst : (postOld.map P.fp).map Prod.fst = (postOld.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_new_fst : (postNew.map P.fp).map Prod.fst = (postNew.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_nt_fst : (n_t.flatten.map P.fp).map Prod.fst = (n_t.flatten.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_out_fst : (t₀.allOutKeys.map P.fp).map Prod.fst = (t₀.allOutKeys.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fp_fst]
                have h_ov_old : (∀ k ∈ postOver.map P.fk, k ∈ (postOld.map Prod.fst).map P.fk) ↔
                    (∀ k ∈ postOver, k ∈ postOld.map Prod.fst) := by
                  simp only [List.mem_map]
                  exact ⟨fun h a ha => let ⟨b, hb, hba⟩ := h (P.fk a) ⟨a, ha, rfl⟩; (P.fk_inj hba) ▸ hb,
                    by rintro h _ ⟨a, ha, rfl⟩; exact ⟨a, h a ha, rfl⟩⟩
                have h_fst_not : ∀ (ps : List (BackSlotKey × SymTy)) (ws : List BackSlotKey),
                    (∀ p ∈ ps.map P.fp, p.1 ∉ ws.map P.fk) ↔ (∀ p ∈ ps, p.1 ∉ ws) := fun ps ws => by
                  constructor
                  · intro h a ha hw
                    exact h (P.fp a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
                      (by rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, hw, rfl⟩)
                  · rintro h _ hp hw
                    rw [List.mem_map] at hp hw
                    rcases hp with ⟨a, ha, rfl⟩; rcases hw with ⟨k, hk, hka⟩
                    rw [P.fp_fst] at hka; exact h a ha ((P.fk_inj hka) ▸ hk)
                have h_new_prop : (∀ p ∈ postNew.map P.fp, p.1 ∉ t₀.internalKeys.map P.fk ∧
                      (p.1 ∈ t₀.firedSet.map P.fk → p.1 ∈ (t₀.allOutKeys.map P.fp).map Prod.fst) ∧
                      (postOver.isEmpty = true → p.1 ∉ t₀.writtenKeys.map P.fk)) ↔
                    (∀ p ∈ postNew, p.1 ∉ t₀.internalKeys ∧
                      (p.1 ∈ t₀.firedSet → p.1 ∈ t₀.allOutKeys.map Prod.fst) ∧
                      (postOver.isEmpty = true → p.1 ∉ t₀.writtenKeys)) := by
                  rw [h_out_fst]
                  constructor
                  · intro h a ha
                    obtain ⟨h1, h2, h3⟩ := h (P.fp a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
                    refine ⟨fun hk => h1 (by rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, hk, rfl⟩),
                      fun hf => ?_, fun he hw => h3 he (by rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, hw, rfl⟩)⟩
                    have h2' := h2 (by rw [P.fp_fst]; exact List.mem_map.mpr ⟨a.1, hf, rfl⟩)
                    rw [P.fp_fst, List.mem_map] at h2'
                    rcases h2' with ⟨k, hk, hka⟩; exact (P.fk_inj hka) ▸ hk
                  · rintro h _ hp
                    rw [List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
                    obtain ⟨h1, h2, h3⟩ := h a ha
                    rw [P.fp_fst]
                    refine ⟨fun hk => by rw [List.mem_map] at hk; rcases hk with ⟨k, hk, hka⟩; exact h1 ((P.fk_inj hka) ▸ hk),
                      fun hf => by rw [List.mem_map] at hf; rcases hf with ⟨k, hk, hka⟩; exact List.mem_map.mpr ⟨a.1, h2 ((P.fk_inj hka) ▸ hk), rfl⟩,
                      fun he hw => by rw [List.mem_map] at hw; rcases hw with ⟨k, hk, hka⟩; exact h3 he ((P.fk_inj hka) ▸ hk)⟩
                have h_eq_eq : (∀ p ∈ postOld.map P.fp, ∀ q ∈ t₀.allOutKeys.map P.fp, p.1 = q.1 → p = q) ↔
                    (∀ p ∈ postOld, ∀ q ∈ t₀.allOutKeys, p.1 = q.1 → p = q) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h a ha b hb heq
                    exact P.fp_inj (h (P.fp a) ⟨a, ha, rfl⟩ (P.fp b) ⟨b, hb, rfl⟩ (by simp [P.fp_fst, heq]))
                  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
                    simp only [P.fp_fst] at heq
                    exact congrArg P.fp (h a ha b hb (P.fk_inj heq))
                have h_ov_cnt : (∀ k ∈ postOver.map P.fk, ∀ p ∈ postOld.map P.fp,
                      k = p.1 → (t₀.allOutKeys.map P.fp).count p ≤ 1) ↔
                    (∀ k ∈ postOver, ∀ p ∈ postOld, k = p.1 → t₀.allOutKeys.count p ≤ 1) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h k hk p hp hkp
                    have hc := h (P.fk k) ⟨k, hk, rfl⟩ (P.fp p) ⟨p, hp, rfl⟩ (by simp [P.fp_fst, hkp])
                    rwa [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] at hc
                  · rintro h _ ⟨k, hk, rfl⟩ _ ⟨p, hp, rfl⟩ hkp
                    rw [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv]
                    simp only [P.fp_fst] at hkp
                    exact h k hk p hp (P.fk_inj hkp)
                have h_new_le : (∀ q ∈ postNew.map P.fp,
                      (t₀.allOutKeys.map P.fp).count q ≤ (postOld.map P.fp).count q) ↔
                    (∀ q ∈ postNew, t₀.allOutKeys.count q ≤ postOld.count q) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h a ha
                    have hc := h (P.fp a) ⟨a, ha, rfl⟩
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using hc
                  · rintro h _ ⟨a, ha, rfl⟩
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using h a ha
                have h_post3 : postInt.map P.fk ++ postOver.map P.fk ++ (postNew.map P.fp).map Prod.fst =
                    (postInt ++ postOver ++ postNew.map Prod.fst).map P.fk := by
                  simp [h_new_fst, List.map_append]
                have h_true_cnt : (∀ q, (o_t.flatten.map P.fp).count q + (postOld.map P.fp).count q ≤
                      (t₀.allOutKeys.map P.fp).count q) ↔
                    (∀ q, o_t.flatten.count q + postOld.count q ≤ t₀.allOutKeys.count q) := by
                  constructor
                  · intro h q
                    have hc := h (P.fp q)
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv] using hc
                  · intro h q
                    simpa only [list_count_map_swap_gen P.fp P.fp_inv] using h (P.fp q)
                rw [h_old_fst, nodup_map_inj_iff P.fk_inj, h_nt_fst, h_post3]
                refine and_congr Iff.rfl (and_congr h_nt (and_congr Iff.rfl (and_congr Iff.rfl
                  (and_congr Iff.rfl (and_congr h_ov_old (and_congr ?_ (and_congr (h_fst_not _ _)
                    (and_congr h_new_prop (and_congr (h_fst_not _ _) (and_congr h_eq_eq
                      (and_congr h_ov_cnt (and_congr (count_le_map_fp_iff P _ _)
                        (and_congr h_new_le (and_congr ?_ (and_congr ?_
                          (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m))))))))))))))))
                · rw [← List.map_append]; exact h_fst_not _ _
                · exact imp_congr_right fun _ =>
                    and_congr (count_le_map_fp_iff P _ _) (and_congr (count_le_map_fp_iff P _ _)
                      (and_congr (count_add_eq_map_fp_iff P _ _ _ _)
                        (forall_bypass_guard_map_iff P m _ _)))
                · exact imp_congr_right fun _ => and_congr h_ot h_true_cnt
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap n_ext n_t =>
              cases unemOut with
              | scopedPreWrap o_ext o_t =>
                have k0 := t₀.mapSlotPerm_props P
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  k0.2.1, k0.2.2.1, k0.2.2.2.1, k0.2.2.2.2.2.2.1, k0.2.2.2.2.2.2.2.2.1]
                have h_ot : (o_ext.map P.fp = o_t.map P.fp) ↔ (o_ext = o_t) :=
                  ⟨fun h => BackKeyTree.map_inj_perm P h, fun h => congrArg (BackKeyTree.map P.fp) h⟩
                have hc_fst : (cs.map P.fc).map Prod.fst = (cs.map Prod.fst).map P.fk := by
                  simp [List.map_map, Function.comp_def, P.fc_fst]
                have hc_ne : (∀ c ∈ cs.map P.fc, c.2.1 ≠ c.2.2) ↔ (∀ c ∈ cs, c.2.1 ≠ c.2.2) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h c hc heq
                    apply h (P.fc c) ⟨c, hc, rfl⟩
                    have h1 := P.fc_pair1 c; have h2 := P.fc_pair2 c
                    have h12 : P.fp (c.1, c.2.1) = P.fp (c.1, c.2.2) := by rw [heq]
                    rw [← h1, ← h2] at h12
                    exact ((Prod.mk.injEq ..).mp h12).2
                  · rintro h _ ⟨c, hc, rfl⟩ heq
                    apply h c hc
                    have h1 := P.fc_pair1 c; have h2 := P.fc_pair2 c
                    have h12 : ((P.fc c).1, (P.fc c).2.1) = ((P.fc c).1, (P.fc c).2.2) := by rw [heq]
                    rw [h1, h2] at h12
                    exact ((Prod.mk.injEq ..).mp (P.fp_inj h12)).2
                have hc_ni : (∀ c ∈ cs.map P.fc, c.1 ∉ (t₀.internalKeys.map P.fk ++ t₀.writtenKeys.map P.fk ++ t₀.guardKeys.map P.fk)) ↔
                    (∀ c ∈ cs, c.1 ∉ t₀.internalKeys ++ t₀.writtenKeys ++ t₀.guardKeys) := by
                  have h3 : t₀.internalKeys.map P.fk ++ t₀.writtenKeys.map P.fk ++ t₀.guardKeys.map P.fk =
                      (t₀.internalKeys ++ t₀.writtenKeys ++ t₀.guardKeys).map P.fk := by simp [List.map_append]
                  rw [h3]
                  constructor
                  · intro h c hc hk
                    exact h (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
                      (by rw [P.fc_fst]; exact List.mem_map.mpr ⟨c.1, hk, rfl⟩)
                  · rintro h _ hc hk
                    rw [List.mem_map] at hc hk; rcases hc with ⟨c, hc, rfl⟩; rcases hk with ⟨k, hk, hkc⟩
                    rw [P.fc_fst] at hkc; exact h c hc ((P.fk_inj hkc) ▸ hk)
                have hc_out : (∀ c ∈ cs.map P.fc, ∀ q ∈ t₀.allOutKeys.map P.fp, c.1 ≠ q.1) ↔
                    (∀ c ∈ cs, ∀ q ∈ t₀.allOutKeys, c.1 ≠ q.1) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h c hc q hq heq
                    exact h (P.fc c) ⟨c, hc, rfl⟩ (P.fp q) ⟨q, hq, rfl⟩ (by simp [P.fc_fst, P.fp_fst, heq])
                  · rintro h _ ⟨c, hc, rfl⟩ _ ⟨q, hq, rfl⟩ heq
                    simp only [P.fc_fst, P.fp_fst] at heq
                    exact h c hc q hq (P.fk_inj heq)
                have hbp : (∀ b ∈ t₀.bypassReqs.map P.fb, ∀ k ∈ b.doneKeys, k ∉ (cs.map Prod.fst).map P.fk) ↔
                    (∀ b ∈ t₀.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ cs.map Prod.fst) := by
                  constructor
                  · intro h b hb k hk hmem
                    exact h (P.fb b) (List.mem_map.mpr ⟨b, hb, rfl⟩) (P.fk k)
                      (by rw [P.fb_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
                      (List.mem_map.mpr ⟨k, hmem, rfl⟩)
                  · rintro h _ hb k hk ha
                    rw [List.mem_map] at hb ha; rcases hb with ⟨b, hb, rfl⟩; rcases ha with ⟨a, ha, hka⟩
                    rw [P.fb_doneKeys, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, hkk⟩
                    exact h b hb k₀ hk₀ ((P.fk_inj (hkk.trans hka.symm)) ▸ ha)
                have hpres : (∀ q ∈ n_t.flatten.map P.fp, ∃ r ∈ n_ext.flatten.map P.fp, r.1 = q.1) ↔
                    (∀ q ∈ n_t.flatten, ∃ r ∈ n_ext.flatten, r.1 = q.1) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h q hq
                    rcases h (P.fp q) ⟨q, hq, rfl⟩ with ⟨_, ⟨r, hr, rfl⟩, hrq⟩
                    simp only [P.fp_fst] at hrq
                    exact ⟨r, hr, P.fk_inj hrq⟩
                  · rintro h _ ⟨q, hq, rfl⟩
                    rcases h q hq with ⟨r, hr, hrq⟩
                    exact ⟨P.fp r, ⟨r, hr, rfl⟩, by simp [P.fp_fst, hrq]⟩
                have hpres_rev : (∀ r ∈ n_ext.flatten.map P.fp, ∃ q ∈ n_t.flatten.map P.fp, q.1 = r.1) ↔
                    (∀ r ∈ n_ext.flatten, ∃ q ∈ n_t.flatten, q.1 = r.1) := by
                  simp only [List.mem_map]
                  constructor
                  · intro h r hr
                    rcases h (P.fp r) ⟨r, hr, rfl⟩ with ⟨_, ⟨q, hq, rfl⟩, hqr⟩
                    simp only [P.fp_fst] at hqr
                    exact ⟨q, hq, P.fk_inj hqr⟩
                  · rintro h _ ⟨r, hr, rfl⟩
                    rcases h r hr with ⟨q, hq, hqr⟩
                    exact ⟨P.fp q, ⟨q, hq, rfl⟩, by simp [P.fp_fst, hqr]⟩
                rw [hc_fst, nodup_map_inj_iff P.fk_inj]
                exact and_congr h_ot (and_congr Iff.rfl (and_congr hc_ne (and_congr hc_ni
                  (and_congr hc_out (and_congr hbp (and_congr hpres (and_congr hpres_rev
                    (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m))))))))
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | bypass _ _ _ => simp [BackTree.mapSlotPerm]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem MultiPartitionSafe.mapSlotPerm_iff (P : BackSlotPerm ctx) (m : SlotValMap ctx)
    (owners : List (BackLeaf ctx GF → Bool)) :
    ∀ {dm : BackDoneMask} {t : BackTree ctx GF} {need unemOut : BackKeyTree},
      MultiPartitionSafe m (owners.map fun owns v => owns (v.mapSlotPerm P))
          dm (t.mapSlotPerm P) (need.map P.fp) (unemOut.map P.fp) ↔
        MultiPartitionSafe (P.fm m) owners dm t need unemOut
  | dm, t, need, unemOut => by
    let owners' : List (BackLeaf ctx GF → Bool) :=
      owners.map fun owns (v : BackLeaf ctx GF) => owns (v.mapSlotPerm P)
    have h_part : ∀ (s : BackTree ctx GF) (ds : BackDoneMask) (owns : BackLeaf ctx GF → Bool),
        (s.mapSlotPerm P).partitionForChild (fun v => owns (v.mapSlotPerm P)) ds =
          (s.partitionForChild owns ds).mapSlotPerm P := fun s ds owns => by
      rw [s.partitionForChild_mapSlotPerm P]
      exact congrArg (fun f => (s.partitionForChild f ds).mapSlotPerm P)
        (funext fun v => by simp [v.mapSlotPerm_involutive P])
    have h_need : ∀ (k : BackKeyTree) (ds : BackDoneMask) (s : BackTree ctx GF) (owns : BackLeaf ctx GF → Bool),
        (k.map P.fp).partitionNeedForChild (fun v => owns (v.mapSlotPerm P)) ds (s.mapSlotPerm P) =
          (k.partitionNeedForChild owns ds s).map P.fp := fun k ds s owns => by
      rw [k.partitionNeedForChild_mapSlotPerm P]
      exact congrArg (fun f => (k.partitionNeedForChild f ds s).map P.fp)
        (funext fun v => by simp [v.mapSlotPerm_involutive P])
    have h_has : ∀ (s : BackTree ctx GF) (ds : BackDoneMask) (owns : BackLeaf ctx GF → Bool),
        (s.mapSlotPerm P).hasOwnedUnfired (fun v => owns (v.mapSlotPerm P)) ds =
          s.hasOwnedUnfired owns ds := fun s ds owns => by
      rw [s.hasOwnedUnfired_mapSlotPerm P]
      exact congrArg (fun f => s.hasOwnedUnfired f ds)
        (funext fun v => by simp [v.mapSlotPerm_involutive P])
    have h_mem_owners : ∀ (Q : (BackLeaf ctx GF → Bool) → Prop),
        (∀ owns ∈ owners', Q owns) ↔ (∀ owns ∈ owners, Q fun v => owns (v.mapSlotPerm P)) := by
      intro Q; simp only [owners', List.mem_map]
      exact ⟨fun h owns how => h _ ⟨owns, how, rfl⟩,
        by rintro h _ ⟨owns, how, rfl⟩; exact h owns how⟩
    have h_filt_has : ∀ (s : BackTree ctx GF) (ds : BackDoneMask),
        ((owners.map fun owns (v : BackLeaf ctx GF) => owns (v.mapSlotPerm P)).filter
            fun owns => (s.mapSlotPerm P).hasOwnedUnfired owns ds).length =
          (owners.filter fun owns => s.hasOwnedUnfired owns ds).length := fun s ds => by
      rw [List.filter_map, List.length_map]
      congr 1; refine List.filter_congr fun owns _ => ?_
      simp only [Function.comp_def, h_has s ds owns]
    unfold MultiPartitionSafe
    by_cases hd : dm.isDone = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      cases dm with
      | leaf d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | leaf u =>
            simp only [BackTree.mapSlotPerm]
            rw [List.filter_map, List.length_map]
            have hfc : (owners.filter ((fun p => p (u.mapSlotPerm P)) ∘ fun owns v => owns (v.mapSlotPerm P))) =
                owners.filter fun p => p u :=
              List.filter_congr fun owns _ => by
                simp only [Function.comp_def, u.mapSlotPerm_involutive P]
            rw [hfc]
          | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | bypass d =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t <;> simp [BackTree.mapSlotPerm]
      | compose d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | compose t₁ t₂ =>
            cases need with
            | compose n₁ n₂ =>
              cases unemOut with
              | compose o₁ o₂ =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map]
                have hcross : ∀ (a b : BackTree ctx GF) (da db : BackDoneMask),
                    (∀ owns ∈ owners', ∀ sig ∈ ((a.mapSlotPerm P).partitionForChild owns da).bypassReqs,
                      sig.DoneAt m ∨ sig ∈ ((b.mapSlotPerm P).partitionForChild owns db).ownedBypasses ∨
                      sig ∈ ((b.mapSlotPerm P).partitionForChild owns db).rawOwnedBypasses ∨
                      ∀ k ∈ sig.guardKeys, m k = none → k ∉ ((b.mapSlotPerm P).partitionForChild owns db).writtenKeys) ↔
                    (∀ owns ∈ owners, ∀ sig ∈ (a.partitionForChild owns da).bypassReqs,
                      sig.DoneAt (P.fm m) ∨ sig ∈ (b.partitionForChild owns db).ownedBypasses ∨
                      sig ∈ (b.partitionForChild owns db).rawOwnedBypasses ∨
                      ∀ k ∈ sig.guardKeys, (P.fm m) k = none → k ∉ (b.partitionForChild owns db).writtenKeys) := by
                  intro a b da db; rw [h_mem_owners]
                  refine forall₂_congr fun owns _ => ?_
                  rw [h_part a da owns, h_part b db owns]
                  have ka := (a.partitionForChild owns da).mapSlotPerm_props P
                  have kb := (b.partitionForChild owns db).mapSlotPerm_props P
                  rw [ka.2.2.2.2.2.2.1, kb.2.2.2.1, kb.2.2.2.2.1, kb.2.2.2.2.2.1]
                  exact forall_bypass_cross_map_iff P m _ _ _ _
                exact and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners)
                  (and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners)
                    (and_congr (hcross t₂ t₁ dr dl) (hcross t₁ t₂ dl dr)))
              | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | seq d dl dr =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | seq t₁ t₂ =>
            cases need with
            | seq n₁ n₂ =>
              cases unemOut with
              | seq o₁ o₂ =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map]
                have hcross : ∀ (a b : BackTree ctx GF) (da db : BackDoneMask),
                    (∀ owns ∈ owners', ∀ sig ∈ ((a.mapSlotPerm P).partitionForChild owns da).bypassReqs,
                      sig.DoneAt m ∨ sig ∈ ((b.mapSlotPerm P).partitionForChild owns db).ownedBypasses ∨
                      sig ∈ ((b.mapSlotPerm P).partitionForChild owns db).rawOwnedBypasses ∨
                      ∀ k ∈ sig.guardKeys, m k = none → k ∉ ((b.mapSlotPerm P).partitionForChild owns db).writtenKeys) ↔
                    (∀ owns ∈ owners, ∀ sig ∈ (a.partitionForChild owns da).bypassReqs,
                      sig.DoneAt (P.fm m) ∨ sig ∈ (b.partitionForChild owns db).ownedBypasses ∨
                      sig ∈ (b.partitionForChild owns db).rawOwnedBypasses ∨
                      ∀ k ∈ sig.guardKeys, (P.fm m) k = none → k ∉ (b.partitionForChild owns db).writtenKeys) := by
                  intro a b da db; rw [h_mem_owners]
                  refine forall₂_congr fun owns _ => ?_
                  rw [h_part a da owns, h_part b db owns]
                  have ka := (a.partitionForChild owns da).mapSlotPerm_props P
                  have kb := (b.partitionForChild owns db).mapSlotPerm_props P
                  rw [ka.2.2.2.2.2.2.1, kb.2.2.2.1, kb.2.2.2.2.1, kb.2.2.2.2.2.1]
                  exact forall_bypass_cross_map_iff P m _ _ _ _
                have hseq_disj : (∀ owns ∈ owners',
                      (∀ p ∈ ((n₁.map P.fp).partitionNeedForChild owns dl (t₁.mapSlotPerm P)).flatten,
                        ∀ q ∈ ((t₂.mapSlotPerm P).partitionForChild owns dr).allOutKeys, p.1 ≠ q.1) ∧
                      (∀ k ∈ ((t₁.mapSlotPerm P).partitionForChild owns dl).internalKeys,
                        k ∉ ((t₂.mapSlotPerm P).partitionForChild owns dr).allOutKeys.map Prod.fst)) ↔
                    (∀ owns ∈ owners,
                      (∀ p ∈ (n₁.partitionNeedForChild owns dl t₁).flatten,
                        ∀ q ∈ (t₂.partitionForChild owns dr).allOutKeys, p.1 ≠ q.1) ∧
                      (∀ k ∈ (t₁.partitionForChild owns dl).internalKeys,
                        k ∉ (t₂.partitionForChild owns dr).allOutKeys.map Prod.fst)) := by
                  rw [h_mem_owners]; refine forall₂_congr fun owns _ => ?_
                  rw [h_need n₁ dl t₁ owns, h_part t₁ dl owns, h_part t₂ dr owns, BackKeyTree.flatten_map]
                  have k1 := (t₁.partitionForChild owns dl).mapSlotPerm_props P
                  have k2 := (t₂.partitionForChild owns dr).mapSlotPerm_props P
                  rw [k1.2.2.1, k2.2.2.2.2.2.2.2.2.1]
                  have h_out_fst : ((t₂.partitionForChild owns dr).allOutKeys.map P.fp).map Prod.fst =
                      ((t₂.partitionForChild owns dr).allOutKeys.map Prod.fst).map P.fk := by
                    simp [List.map_map, Function.comp_def, P.fp_fst]
                  rw [h_out_fst]
                  exact and_congr (forall_fst_ne_map_fp_iff P _ _) (forall_not_mem_map_fk_iff P _ _)
                exact and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners)
                  (and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners)
                    (and_congr (hcross t₂ t₁ dr dl) (and_congr (hcross t₁ t₂ dl dr) hseq_disj)))
              | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | preWrap _ _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | preWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | preWrap _ pNew _ pF _ t₀ =>
            cases need with
            | preWrap preConv _ n_t =>
              cases unemOut with
              | preWrap _ _ o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, ne_eq, List.map_eq_nil_iff,
                  h_filt_has t₀ di]
                exact and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners) Iff.rfl
              | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | postWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | postWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | postWrap t₀ _ postOld postNew postOver _ =>
            cases need with
            | postWrap _ _ n_t =>
              cases unemOut with
              | postWrap postConv _ o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, ne_eq, List.map_eq_nil_iff,
                  h_filt_has t₀ di]
                have kt := t₀.mapSlotPerm_props P
                have h_fc : (postConv = false →
                      (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length ≤ 1 ∧
                      (postOld ≠ [] → (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1) ∧
                      (postOld = [] → postOver = []) ∧
                      (∀ owns ∈ owners', ((t₀.mapSlotPerm P).unfiredLeaves di).all owns = false →
                        (postWrapBypassSig (postOld.map P.fp) (postNew.map P.fp) (postOver.map P.fk)).DoneAt m ∨
                        ∀ k ∈ (postWrapBypassSig (postOld.map P.fp) (postNew.map P.fp) (postOver.map P.fk)).guardKeys,
                          m k = none → k ∉ ((t₀.mapSlotPerm P).partitionForChild owns di).writtenKeys)) ↔
                    (postConv = false →
                      (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length ≤ 1 ∧
                      (postOld ≠ [] → (owners.filter fun owns => t₀.hasOwnedUnfired owns di).length = 1) ∧
                      (postOld = [] → postOver = []) ∧
                      (∀ owns ∈ owners, (t₀.unfiredLeaves di).all owns = false →
                        (postWrapBypassSig postOld postNew postOver).DoneAt (P.fm m) ∨
                        ∀ k ∈ (postWrapBypassSig postOld postNew postOver).guardKeys,
                          (P.fm m) k = none → k ∉ (t₀.partitionForChild owns di).writtenKeys)) := by
                  refine imp_congr_right fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
                  rw [h_mem_owners]; refine forall₂_congr fun owns _ => ?_
                  rw [t₀.unfiredLeaves_mapSlotPerm P di, List.all_map, h_part t₀ di owns]
                  have hall_inv : ((t₀.unfiredLeaves di).all ((fun v => owns (v.mapSlotPerm P)) ∘ BackLeaf.mapSlotPerm P)) =
                      (t₀.unfiredLeaves di).all owns := by
                    congr 1; funext v; simp only [Function.comp_def, v.mapSlotPerm_involutive P]
                  rw [hall_inv]
                  have kp := (t₀.partitionForChild owns di).mapSlotPerm_props P
                  have hsig : postWrapBypassSig (postOld.map P.fp) (postNew.map P.fp) (postOver.map P.fk) =
                      P.fb (postWrapBypassSig postOld postNew postOver) := by
                    cases postOver <;> simp [postWrapBypassSig, BackSlotPerm.fb, BypassSig.map,
                      List.map_map, Function.comp_def, P.fp_fst]
                  rw [hsig, P.fb_guardKeys, kp.2.2.2.1]
                  exact imp_congr_right fun _ => or_congr (P.doneAt_fb_iff_symm m _)
                    (forall_none_not_mem_map_fk_iff P m _ _)
                have h_cnt : (∀ q, (postOld.map P.fp).count q ≤ (t₀.mapSlotPerm P).allOutKeys.count q) ↔
                    (∀ q, postOld.count q ≤ t₀.allOutKeys.count q) := by
                  rw [kt.2.2.2.2.2.2.2.2.1]; exact count_le_map_fp_iff P _ _
                exact and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners) (and_congr h_fc h_cnt)
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | scopedPreWrap _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _
          | scopedPreWrap _ _ _ | bypass _ _ _ => simp [BackTree.mapSlotPerm]
      | scopedPreWrap d di =>
        cases d with | true => simp [BackDoneMask.isDone] at hd | false =>
          cases t with
          | scopedPreWrap _ cs t₀ =>
            cases need with
            | scopedPreWrap _ n_t =>
              cases unemOut with
              | scopedPreWrap _ o_t =>
                simp only [BackTree.mapSlotPerm, BackKeyTree.map, BackKeyTree.flatten_map,
                  h_filt_has t₀ di]
                have hex : (∃ c ∈ cs.map P.fc, (c.1, c.2.2) ∈ n_t.flatten.map P.fp) ↔
                    (∃ c ∈ cs, (c.1, c.2.2) ∈ n_t.flatten) := by
                  constructor
                  · rintro ⟨_, hc, hmem⟩
                    rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
                    rw [P.fc_pair2, List.mem_map] at hmem; rcases hmem with ⟨q, hq, hqe⟩
                    exact ⟨c, hc, (P.fp_inj hqe) ▸ hq⟩
                  · rintro ⟨c, hc, hmem⟩
                    exact ⟨P.fc c, List.mem_map.mpr ⟨c, hc, rfl⟩,
                      by rw [P.fc_pair2]; exact List.mem_map.mpr ⟨_, hmem, rfl⟩⟩
                have hc_ot : (∀ c ∈ cs.map P.fc, (c.1, c.2.2) ∉ o_t.flatten.map P.fp) ↔
                    (∀ c ∈ cs, (c.1, c.2.2) ∉ o_t.flatten) := by
                  constructor
                  · intro h c hc hmem
                    exact h (P.fc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
                      (by rw [P.fc_pair2 c]; exact List.mem_map.mpr ⟨_, hmem, rfl⟩)
                  · rintro h _ hc hmem
                    rw [List.mem_map] at hc; rcases hc with ⟨c, hc, rfl⟩
                    rw [P.fc_pair2 c, List.mem_map] at hmem; rcases hmem with ⟨q, hq, hqe⟩
                    exact h c hc ((P.fp_inj hqe) ▸ hq)
                have hbp : (∀ owns ∈ owners', ∀ b ∈ ((t₀.mapSlotPerm P).partitionForChild owns di).bypassReqs,
                      ∀ k ∈ b.doneKeys, k ∉ (cs.map P.fc).map Prod.fst) ↔
                    (∀ owns ∈ owners, ∀ b ∈ (t₀.partitionForChild owns di).bypassReqs,
                      ∀ k ∈ b.doneKeys, k ∉ cs.map Prod.fst) := by
                  rw [h_mem_owners]; refine forall₂_congr fun owns _ => ?_
                  rw [h_part t₀ di owns]
                  have kp := (t₀.partitionForChild owns di).mapSlotPerm_props P
                  have hc_fst : (cs.map P.fc).map Prod.fst = (cs.map Prod.fst).map P.fk := by
                    simp [List.map_map, Function.comp_def, P.fc_fst]
                  rw [kp.2.2.2.2.2.2.1, hc_fst]
                  constructor
                  · intro h b hb k hk hmem
                    exact h (P.fb b) (List.mem_map.mpr ⟨b, hb, rfl⟩) (P.fk k)
                      (by rw [P.fb_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
                      (List.mem_map.mpr ⟨k, hmem, rfl⟩)
                  · rintro h _ hb k hk ha
                    rw [List.mem_map] at hb ha; rcases hb with ⟨b, hb, rfl⟩; rcases ha with ⟨a, ha, hka⟩
                    rw [P.fb_doneKeys, List.mem_map] at hk; rcases hk with ⟨k₀, hk₀, hkk⟩
                    exact h b hb k₀ hk₀ ((P.fk_inj (hkk.trans hka.symm)) ▸ ha)
                exact and_congr (MultiPartitionSafe.mapSlotPerm_iff P m owners)
                  (and_congr (imp_congr hex Iff.rfl) (and_congr hc_ot hbp))
              | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
                simp [BackTree.mapSlotPerm, BackKeyTree.map]
            | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ | postWrap _ _ _ =>
              simp [BackTree.mapSlotPerm, BackKeyTree.map]
          | leaf _ | compose _ _ | seq _ _ | preWrap _ _ _ _ _ _ | postWrap _ _ _ _ _ _
          | bypass _ _ _ => simp [BackTree.mapSlotPerm]

end MaskAndSafeTransport

section MainTransportAndSwapLoan

variable {ctx : PolyTyCtx Eff krate fd}

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Unified involutive slot-bijection transport for `BackTreePartitionSpec`
    (subsuming `swapLoan`, `callId`/`tag` permutation, and `symB` swapping). -/
theorem BackTreePartitionSpec_mapSlotPerm (P : BackSlotPerm ctx)
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hspec : BackTreePartitionSpec m t extScope wireGroups) :
    BackTreePartitionSpec (P.fm m) (t.mapSlotPerm P) (extScope.map P.fp)
      (wireGroups.map (List.map P.fp)) := by
  intro m_st need_st unem_st done_st dm cancel_st childWireIns hext hcw_ne hzero hne_pre hm hcons hwf
    hplan hcanc_disj hunf_idle hunem_nd hext_cov hcov hgrp
  have hext' : SlotMapExtends m (P.fm m_st) := by
    have h1 := P.extends_fm hext
    rwa [P.fm_inv] at h1
  have hcw_ne' : childWireIns.map (List.map P.fp) ≠ [] := by simp [hcw_ne]
  have hzero' : SlotMapAllFired (P.fm m_st) t.zeroInFiredKeys := by
    rw [P.allFired_fm_iff, ← t.mapSlotPerm_zeroInFiredKeys P]; exact hzero
  have hne_pre' : t.NoEmptyUnconvPre (need_st.map P.fp) := by
    have h1 := (BackTree.noEmptyUnconvPre_mapSlotPerm_iff P (t := t.mapSlotPerm P) (need := need_st)).mpr hne_pre
    rwa [t.mapSlotPerm_involutive P] at h1
  have hm' : dm.Matches t done_st := (BackDoneMask.matches_mapSlotPerm_iff P).mp hm
  have hcons' : dm.ConsistentWith (P.fm m_st) t (need_st.map P.fp) (unem_st.map P.fp) := by
    have h1 : dm.ConsistentWith m_st (t.mapSlotPerm P) ((need_st.map P.fp).map P.fp)
        ((unem_st.map P.fp).map P.fp) := by
      simpa only [BackKeyTree.map_involutive_perm P] using hcons
    exact (BackDoneMask.consistentWith_mapSlotPerm_iff P m_st).mp h1
  have hwf' : dm.WellFormedRun (P.fm m_st) t (need_st.map P.fp) (unem_st.map P.fp) := by
    have h1 : dm.WellFormedRun m_st (t.mapSlotPerm P) ((need_st.map P.fp).map P.fp)
        ((unem_st.map P.fp).map P.fp) := by
      simpa only [BackKeyTree.map_involutive_perm P] using hwf
    exact (BackDoneMask.wellFormedRun_mapSlotPerm_iff P m_st).mp h1
  have hplan' : BackTreePlan t (cancel_st.map P.fp) (need_st.map P.fp) (unem_st.map P.fp) := by
    have h1 := BackTreePlan_mapSlotPerm P hplan
    rwa [t.mapSlotPerm_involutive P] at h1
  have hcanc_disj' : SlotMapDisjoint (P.fm m_st) ((cancel_st.map P.fp).map Prod.fst) := by
    have hfst : (cancel_st.map P.fp).map Prod.fst = (cancel_st.map Prod.fst).map P.fk := by
      simp [List.map_map, Function.comp_def, P.fp_fst]
    rw [hfst, ← P.disjoint_fm_iff, P.fm_inv]
    exact hcanc_disj
  have hunf_idle' : dm.UnfiredIdleAt (P.fm m_st) t (need_st.map P.fp) := by
    have h1 : dm.UnfiredIdleAt m_st (t.mapSlotPerm P) ((need_st.map P.fp).map P.fp) := by
      simpa only [BackKeyTree.map_involutive_perm P] using hunf_idle
    exact (BackDoneMask.unfiredIdleAt_mapSlotPerm_iff P m_st).mp h1
  have hunem_nd' : ((unem_st.map P.fp).flatten.map Prod.fst).Nodup := by
    have hfst : ((unem_st.map P.fp).flatten.map Prod.fst) = (unem_st.flatten.map Prod.fst).map P.fk := by
      simp [BackKeyTree.flatten_map, List.map_map, Function.comp_def, P.fp_fst]
    rw [hfst, nodup_map_inj_iff P.fk_inj]
    exact hunem_nd
  have hext_cov' : ∀ q ∈ (need_st.map P.fp).flatten,
      ((P.fm m_st) q.1).isSome = true ∨ q ∈ cancel_st.map P.fp ∨ q ∈ extScope := fun q hq => by
    rw [BackKeyTree.flatten_map, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rw [P.fm_isSome_iff, P.fp_fst, P.fk_inv]
    rcases hext_cov q₀ hq₀ with hsome | hc | hex
    · exact Or.inl hsome
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨q₀, hc, rfl⟩))
    · rw [List.mem_map] at hex; rcases hex with ⟨r, hr, hre⟩
      exact Or.inr (Or.inr (by rw [← hre, P.fp_inv]; exact hr))
  have hcov' : ∀ q ∈ (need_st.map P.fp).flatten,
      ((P.fm m_st) q.1).isSome = true ∨ q ∈ cancel_st.map P.fp ∨
        ∃ wi ∈ childWireIns.map (List.map P.fp), q ∈ wi := fun q hq => by
    rw [BackKeyTree.flatten_map, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rw [P.fm_isSome_iff, P.fp_fst, P.fk_inv]
    rcases hcov q₀ hq₀ with hsome | hc | ⟨wi, hwi, hqw⟩
    · exact Or.inl hsome
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨q₀, hc, rfl⟩))
    · exact Or.inr (Or.inr ⟨wi.map P.fp, List.mem_map.mpr ⟨wi, hwi, rfl⟩, List.mem_map.mpr ⟨q₀, hqw, rfl⟩⟩)
  have hgrp' : ∀ g ∈ wireGroups, ∃ wi ∈ childWireIns.map (List.map P.fp),
      ∀ q ∈ g, q ∈ (need_st.map P.fp).flatten → (P.fm m_st) q.1 = none → q ∉ cancel_st.map P.fp → q ∈ wi :=
    fun g hg => by
      obtain ⟨wi, hwi, hmem⟩ := hgrp (g.map P.fp) (List.mem_map.mpr ⟨g, hg, rfl⟩)
      refine ⟨wi.map P.fp, List.mem_map.mpr ⟨wi, hwi, rfl⟩, fun q hqg hqn hm0 hqc => ?_⟩
      have hqn' : P.fp q ∈ need_st.flatten := by
        rw [BackKeyTree.flatten_map, List.mem_map] at hqn
        rcases hqn with ⟨a, ha, hae⟩
        simpa only [← hae, P.fp_inv] using ha
      have h1 := hmem (P.fp q) (List.mem_map.mpr ⟨q, hqg, rfl⟩) hqn'
        (by rwa [P.fp_fst, ← P.fm_none])
        (fun hc => hqc (List.mem_map.mpr ⟨P.fp q, hc, P.fp_inv q⟩))
      exact List.mem_map.mpr ⟨P.fp q, h1, P.fp_inv q⟩
  obtain ⟨owners, remSelfs, hlen_o, hlen_r, hsafe, hunf, hper, hsum⟩ :=
    hspec (P.fm m_st) (need_st.map P.fp) (unem_st.map P.fp) done_st dm
      (cancel_st.map P.fp) (childWireIns.map (List.map P.fp)) hext'
      hcw_ne' hzero' hne_pre' hm' hcons' hwf' hplan' hcanc_disj' hunf_idle' hunem_nd' hext_cov' hcov' hgrp'
  let owners' : List (BackLeaf ctx GF → Bool) := owners.map fun owns v => owns (v.mapSlotPerm P)
  let remSelfs' : List (List (BackSlotKey × SymTy)) := remSelfs.map (List.map P.fp)
  refine ⟨owners', remSelfs', by simp [owners', hlen_o], by simp [remSelfs', hlen_r], ?_, ?_, ?_, ?_⟩
  · have hs1 : MultiPartitionSafe m_st (owners.map fun owns v => owns (v.mapSlotPerm P)) dm
        ((t.stripFiredPosts dm).mapSlotPerm P) ((need_st.map P.fp).map P.fp)
        ((unem_st.map P.fp).map P.fp) :=
      (MultiPartitionSafe.mapSlotPerm_iff P m_st owners).mpr hsafe
    simpa only [← t.stripFiredPosts_mapSlotPerm P dm, BackKeyTree.map_involutive_perm P] using hs1
  · intro u hu
    rw [BackTree.stripFiredPosts_mapSlotPerm, BackTree.unfiredLeaves_mapSlotPerm, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    rcases hunf v hv with hin | hf
    · exact Or.inl (by simp [BackLeaf.mapSlotPerm, hin])
    · exact Or.inr (by simp [BackLeaf.mapSlotPerm, hf])
  · intro i hi1 hi2 hi3
    have hi1' : i < owners.length := by simpa [owners'] using hi1
    have hi2' : i < remSelfs.length := by simpa [remSelfs'] using hi2
    have hi3' : i < (childWireIns.map (List.map P.fp)).length := by simpa using hi3
    have hpi := hper i hi1' hi2' hi3'
    have hteq : ((t.mapSlotPerm P).stripFiredPosts dm).partitionForChild owners'[i] dm =
        ((t.stripFiredPosts dm).partitionForChild owners[i] dm).mapSlotPerm P := by
      dsimp only [owners']; rw [List.getElem_map, t.stripFiredPosts_mapSlotPerm P dm,
        (t.stripFiredPosts dm).partitionForChild_mapSlotPerm P]
      exact congrArg (fun s => BackTree.mapSlotPerm P s)
        (congrArg (fun f => (t.stripFiredPosts dm).partitionForChild f dm)
          (funext fun v => by simp [v.mapSlotPerm_involutive P]))
    have hneq : need_st.partitionNeedForChild owners'[i] dm ((t.mapSlotPerm P).stripFiredPosts dm) =
        ((need_st.map P.fp).partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)).map P.fp := by
      dsimp only [owners']; rw [List.getElem_map, t.stripFiredPosts_mapSlotPerm P dm]
      have h1 := (need_st.map P.fp).partitionNeedForChild_mapSlotPerm P
        (fun v => owners[i] (v.mapSlotPerm P)) dm (t.stripFiredPosts dm)
      simp only [BackKeyTree.map_involutive_perm P] at h1
      have hfun : (fun v : BackLeaf ctx GF => owners[i] ((v.mapSlotPerm P).mapSlotPerm P)) = owners[i] :=
        funext fun v => by rw [v.mapSlotPerm_involutive P]
      rw [hfun] at h1
      exact h1
    have hoeq : unem_st.partitionNeedForChild owners'[i] dm ((t.mapSlotPerm P).stripFiredPosts dm) =
        ((unem_st.map P.fp).partitionNeedForChild owners[i] dm (t.stripFiredPosts dm)).map P.fp := by
      dsimp only [owners']; rw [List.getElem_map, t.stripFiredPosts_mapSlotPerm P dm]
      have h1 := (unem_st.map P.fp).partitionNeedForChild_mapSlotPerm P
        (fun v => owners[i] (v.mapSlotPerm P)) dm (t.stripFiredPosts dm)
      simp only [BackKeyTree.map_involutive_perm P] at h1
      have hfun : (fun v : BackLeaf ctx GF => owners[i] ((v.mapSlotPerm P).mapSlotPerm P)) = owners[i] :=
        funext fun v => by rw [v.mapSlotPerm_involutive P]
      rw [hfun] at h1
      exact h1
    have hreq : remSelfs'[i] = remSelfs[i].map P.fp := by dsimp only [remSelfs']; rw [List.getElem_map]
    dsimp only; rw [hteq, hneq, hoeq, hreq]
    refine ⟨BackTreePlan_mapSlotPerm P hpi.1,
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using hpi.2.1 (P.fp q)),
      (fun q => by
        simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen P.fp P.fp_inv]
          using hpi.2.2.1 (P.fp q)),
      fun q hq hqm => ?_⟩
    rw [BackKeyTree.flatten_map, List.mem_map] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rcases hpi.2.2.2 q₀ hq₀ (by rwa [P.fm_none, ← P.fp_fst]) with hr | hw
    · exact Or.inl (List.mem_map.mpr ⟨q₀, hr, rfl⟩)
    · rw [List.getElem_map, List.mem_map] at hw; rcases hw with ⟨w, hw, hwe⟩
      exact Or.inr (by rw [← hwe, P.fp_inv]; exact hw)
  · intro q
    have hlen_rr : remSelfs.length = remSelfs'.length := by simp [remSelfs']
    have hmap_len : (List.finRange remSelfs'.length) =
        (List.finRange remSelfs.length).map (Fin.cast hlen_rr) := by
      have : ∀ {n m : Nat} (h : n = m), List.finRange m = (List.finRange n).map (Fin.cast h) := by
        intro n m h; subst h; apply List.ext_getElem <;> simp
      exact this hlen_rr
    let rec hfold : ∀ (xs : List (Fin remSelfs.length)),
        (xs.map (Fin.cast hlen_rr)).foldr
          (fun idx acc => remSelfs'[idx.val].count q + acc) 0 =
        xs.foldr (fun idx acc => remSelfs[idx.val].count (P.fp q) + acc) 0
      | [] => rfl
      | idx :: xs => by
        simp only [List.map_cons, List.foldr_cons]
        have hi : remSelfs'[(Fin.cast hlen_rr idx).val] = remSelfs[idx.val].map P.fp := by
          simp only [remSelfs', Fin.val_cast, List.getElem_map]
        rw [hi, list_count_map_swap_gen P.fp P.fp_inv, hfold xs]
    rw [hmap_len, hfold]
    rw [hsum (P.fp q), list_count_map_swap_gen P.fp P.fp_inv, P.fp_inv]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Loan-key swap specialization of `BackSlotPerm`. -/
def BackSlotPerm.ofSwapLoan (ctx : PolyTyCtx Eff krate fd) (ℓ_new ℓ_old : LLBC.Loan) :
    BackSlotPerm ctx where
  fk := swapSlotKey ℓ_new ℓ_old
  fk_inv := swapSlotKey_involutive ℓ_new ℓ_old
  fp := swapSlotPair ℓ_new ℓ_old
  fp_fst := fun _ => rfl
  fp_inv := swapSlotPair_involutive ℓ_new ℓ_old
  fc := swapCoercion ℓ_new ℓ_old
  fc_fst := fun _ => rfl
  fc_snd1 := fun _ => rfl
  fc_snd2 := fun _ => rfl
  fc_inv := swapCoercion_involutive ℓ_new ℓ_old
  fm := fun m => m.swapLoan ℓ_new ℓ_old
  fm_inv := slotValMap_swapLoan_involutive ℓ_new ℓ_old
  fm_none := fun m k => by rw [slotValMap_swapLoan_apply]
  hasKey_iff := fun m p => by unfold SlotMapHasKey SlotValMap.getTyped?; rw [slotValMap_swapLoan_apply]; rfl
  extends_fm := fun h k v hm => by
    rw [slotValMap_swapLoan_apply] at hm ⊢
    exact h _ v hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_ofSwapLoan (ℓ_new ℓ_old : LLBC.Loan) :
    ∀ t : BackTree ctx GF,
      t.mapSlotPerm (BackSlotPerm.ofSwapLoan ctx ℓ_new ℓ_old) = t.swapLoan ctx ℓ_new ℓ_old
  | .leaf u => by
    cases u; simp [BackTree.mapSlotPerm, BackLeaf.mapSlotPerm, BackTree.swapLoan, BackSlotPerm.ofSwapLoan]
  | .compose t₁ t₂ => by
    simp [BackTree.mapSlotPerm, BackTree.swapLoan,
      t₁.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old, t₂.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  | .seq t₁ t₂ => by
    simp [BackTree.mapSlotPerm, BackTree.swapLoan,
      t₁.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old, t₂.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  | .preWrap _ _ _ _ _ t₀ => by
    dsimp only [BackTree.mapSlotPerm, BackTree.swapLoan]
    rw [t₀.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]; rfl
  | .postWrap t₀ _ _ _ _ _ => by
    dsimp only [BackTree.mapSlotPerm, BackTree.swapLoan]
    rw [t₀.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]; rfl
  | .scopedPreWrap _ _ t₀ => by
    dsimp only [BackTree.mapSlotPerm, BackTree.swapLoan]
    rw [t₀.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]; rfl
  | .bypass _ _ _ => by
    simp [BackTree.mapSlotPerm, BackTree.swapLoan, BackSlotPerm.ofSwapLoan, BackSlotPerm.fb, swapBypassSig]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.zeroFiredLeafInKeys_swapLoan (ℓ_new ℓ_old : LLBC.Loan) (t : BackTree ctx GF) :
    (t.swapLoan ctx ℓ_new ℓ_old).zeroFiredLeafInKeys =
      t.zeroFiredLeafInKeys.map (swapSlotKey ℓ_new ℓ_old) := by
  rw [← t.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  exact t.zeroFiredLeafInKeys_mapSlotPerm (BackSlotPerm.ofSwapLoan ctx ℓ_new ℓ_old)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.CleanWF.swapLoan (ℓ_new ℓ_old : LLBC.Loan) (t : BackTree ctx GF) :
    (t.swapLoan ctx ℓ_new ℓ_old).CleanWF ↔ t.CleanWF := by
  rw [← t.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  exact BackTree.CleanWF.mapSlotPerm (BackSlotPerm.ofSwapLoan ctx ℓ_new ℓ_old) t

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTreePartitionSpec_swapLoan (ℓ_new ℓ_old : LLBC.Loan)
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hspec : BackTreePartitionSpec m t extScope wireGroups) :
    BackTreePartitionSpec (m.swapLoan ℓ_new ℓ_old) (t.swapLoan ctx ℓ_new ℓ_old)
      (extScope.map (swapSlotPair ℓ_new ℓ_old))
      (wireGroups.map (List.map (swapSlotPair ℓ_new ℓ_old))) := by
  rw [← t.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  exact BackTreePartitionSpec_mapSlotPerm (BackSlotPerm.ofSwapLoan ctx ℓ_new ℓ_old) hspec

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_removedOutPairs (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).removedOutPairs = t.removedOutPairs.map P.fp
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.removedOutPairs, List.map_append,
      BackTree.mapSlotPerm_removedOutPairs P t₁, BackTree.mapSlotPerm_removedOutPairs P t₂]
  | .preWrap _ _ _ _ _ t₀ | .scopedPreWrap _ _ t₀ => by
    simp only [BackTree.mapSlotPerm, BackTree.removedOutPairs,
      BackTree.mapSlotPerm_removedOutPairs P t₀]
  | .postWrap t₀ _ _ _ _ _ => by
    simp only [BackTree.mapSlotPerm, BackTree.removedOutPairs, List.map_append,
      BackTree.mapSlotPerm_removedOutPairs P t₀]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.mapSlotPerm_treeBypasses (P : BackSlotPerm ctx) :
    ∀ t : BackTree ctx GF, (t.mapSlotPerm P).treeBypasses = t.treeBypasses.map P.fb
  | .leaf _ | .bypass _ _ _ => rfl
  | .compose t₁ t₂ | .seq t₁ t₂ => by
    simp only [BackTree.mapSlotPerm, BackTree.treeBypasses, List.map_append,
      BackTree.mapSlotPerm_treeBypasses P t₁, BackTree.mapSlotPerm_treeBypasses P t₂]
  | .preWrap _ _ _ _ _ t₀ => by
    simp only [BackTree.mapSlotPerm, BackTree.treeBypasses, List.map_cons,
      BackTree.mapSlotPerm_treeBypasses P t₀]
    rfl
  | .postWrap t₀ _ postOld postNew postOver _ => by
    simp only [BackTree.mapSlotPerm, BackTree.treeBypasses, List.map_cons,
      BackTree.mapSlotPerm_treeBypasses P t₀]
    congr 1
    cases postOver <;>
      simp [postWrapBypassSig, BackSlotPerm.fb, BypassSig.map, List.map_map,
        Function.comp_def, P.fp_fst]
  | .scopedPreWrap _ _ t₀ => by
    simp only [BackTree.mapSlotPerm, BackTree.treeBypasses,
      BackTree.mapSlotPerm_treeBypasses P t₀]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.mapSlotPerm (P : BackSlotPerm ctx)
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hp : t.Partitionable m extScope wireGroups) :
    (t.mapSlotPerm P).Partitionable (P.fm m) (extScope.map P.fp)
      (wireGroups.map (List.map P.fp)) := by
  induction hp with
  | of_cleanSingle m t extScope wireGroups hc hsingle =>
    refine .of_cleanSingle (P.fm m) (t.mapSlotPerm P) (extScope.map P.fp)
      (wireGroups.map (List.map P.fp)) ((BackTree.CleanWF.mapSlotPerm P t).mpr hc) ?_
    rcases hsingle with hlen | ⟨g, hg, hgg⟩
    · exact Or.inl (by simp [hlen])
    · refine Or.inr ⟨g.map P.fp, List.mem_map.mpr ⟨g, hg, rfl⟩, fun _ hmem => ?_⟩
      rw [List.mem_map] at hmem; rcases hmem with ⟨q, hq, rfl⟩
      exact List.mem_map.mpr ⟨q, hgg q hq, rfl⟩
  | «extends» hext _ ih =>
    exact .extends (P.extends_fm hext) ih
  | mono_ext hsub _ ih =>
    refine .mono_ext (fun _ hmem => ?_) ih
    rw [List.mem_map] at hmem ⊢; rcases hmem with ⟨q, hq, rfl⟩
    exact ⟨q, hsub q hq, rfl⟩
  | mono_wireGroups hsub _ ih =>
    refine .mono_wireGroups (fun _ hmem => ?_) ih
    rw [List.mem_map] at hmem; rcases hmem with ⟨g, hg, rfl⟩
    rcases hsub g hg with hlen | ⟨g', hg', hgg'⟩
    · exact Or.inl (by simp [hlen])
    · refine Or.inr ⟨g'.map P.fp, List.mem_map.mpr ⟨g', hg', rfl⟩, fun _ hq => ?_⟩
      rw [List.mem_map] at hq ⊢; rcases hq with ⟨q, hq, rfl⟩
      exact ⟨q, hgg' q hq, rfl⟩
  | @compose_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 _ _ ih1 ih2 =>
    have k1 := t₁.mapSlotPerm_props P; have k2 := t₂.mapSlotPerm_props P
    simp only [BackTree.mapSlotPerm, List.map_append]
    refine .compose_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1 ih2
    · intro k hk1 hm_k hk2
      rw [k1.2.2.2.1, List.mem_map] at hk1; rcases hk1 with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k2.2.2.2.1, List.mem_map] at hk2; rcases hk2 with ⟨b, hb, hba⟩
      exact hw12 a ha hm_k ((P.fk_inj hba) ▸ hb)
    · intro _ hb
      rw [k2.2.2.2.2.2.2.1, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      rcases hb21 b hb with hd | ho | hg
      · exact Or.inl ((P.doneAt_fb_iff m b).mpr hd)
      · exact Or.inr (Or.inl (by rw [k1.2.2.2.2.2.1]; exact List.mem_map.mpr ⟨b, ho, rfl⟩))
      · refine Or.inr (Or.inr fun k hk hm_k hw => ?_)
        rw [P.fb_guardKeys, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [P.fm_none, P.fk_inv] at hm_k
        rw [k1.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
        exact hg a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb
      rw [k1.2.2.2.2.2.2.1, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      rcases hb12 b hb with hd | ho | hg
      · exact Or.inl ((P.doneAt_fb_iff m b).mpr hd)
      · exact Or.inr (Or.inl (by rw [k2.2.2.2.2.2.1]; exact List.mem_map.mpr ⟨b, ho, rfl⟩))
      · refine Or.inr (Or.inr fun k hk hm_k hw => ?_)
        rw [P.fb_guardKeys, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [P.fm_none, P.fk_inv] at hm_k
        rw [k2.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
        exact hg a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb k hk hm_k hw
      rw [t₂.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hfst, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k1.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
      exact htb21 b hb a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb k hk hm_k hw
      rw [t₁.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hfst, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k2.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
      exact htb12 b hb a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro k hk1 hk2
      rw [t₁.zeroFiredLeafInKeys_mapSlotPerm P, List.mem_map] at hk1; rcases hk1 with ⟨a, ha, rfl⟩
      rw [t₂.zeroFiredLeafInKeys_mapSlotPerm P, List.mem_map] at hk2; rcases hk2 with ⟨b, hb, hba⟩
      exact hzf12 a ha ((P.fk_inj hba) ▸ hb)
    · intro _ hq hm0 ⟨_, hb, hmem⟩
      rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
      rw [P.fp_fst, P.fm_none, P.fk_inv] at hm0
      rw [t₁.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [P.fp_fst, hfst, List.mem_map] at hmem; rcases hmem with ⟨a, ha, haq⟩
      exact List.mem_map.mpr ⟨q, hext1 q hq hm0 ⟨b, hb, (P.fk_inj haq) ▸ ha⟩, rfl⟩
    · intro _ hq hm0 ⟨_, hb, hmem⟩
      rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
      rw [P.fp_fst, P.fm_none, P.fk_inv] at hm0
      rw [t₂.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [P.fp_fst, hfst, List.mem_map] at hmem; rcases hmem with ⟨a, ha, haq⟩
      exact List.mem_map.mpr ⟨q, hext2 q hq hm0 ⟨b, hb, (P.fk_inj haq) ▸ ha⟩, rfl⟩
  | @seq_disjoint m t₁ t₂ ext₁ ext₂ ext wg₁ wg₂ hi12 hno_out12 hw12 hb21 hb12 htb21 htb12 hzf12 hext1 hext2 _ _ ih1 ih2 =>
    have k1 := t₁.mapSlotPerm_props P; have k2 := t₂.mapSlotPerm_props P
    simp only [BackTree.mapSlotPerm, List.map_append]
    refine .seq_disjoint ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ih1 ih2
    · rw [k1.2.2.1, k2.2.2.2.1]
      exact (forall_not_mem_map_fk_iff P _ _).mpr hi12
    · intro _ hb k hk hrm
      rw [t₁.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hfst, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      have hrm_fst : ((t₂.mapSlotPerm P).removedOutPairs.map Prod.fst) =
          (t₂.removedOutPairs.map Prod.fst).map P.fk := by
        rw [t₂.mapSlotPerm_removedOutPairs P]
        simp [List.map_map, Function.comp_def, P.fp_fst]
      rw [hrm_fst, List.mem_map] at hrm; rcases hrm with ⟨w, hw, hwa⟩
      exact hno_out12 b hb a ha ((P.fk_inj hwa) ▸ hw)
    · intro k hk1 hm_k hk2
      rw [k1.2.2.2.1, List.mem_map] at hk1; rcases hk1 with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k2.2.2.2.1, List.mem_map] at hk2; rcases hk2 with ⟨b, hb, hba⟩
      exact hw12 a ha hm_k ((P.fk_inj hba) ▸ hb)
    · intro _ hb
      rw [k2.2.2.2.2.2.2.1, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      rcases hb21 b hb with hd | ho | hg
      · exact Or.inl ((P.doneAt_fb_iff m b).mpr hd)
      · exact Or.inr (Or.inl (by rw [k1.2.2.2.2.2.1]; exact List.mem_map.mpr ⟨b, ho, rfl⟩))
      · refine Or.inr (Or.inr fun k hk hm_k hw => ?_)
        rw [P.fb_guardKeys, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [P.fm_none, P.fk_inv] at hm_k
        rw [k1.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
        exact hg a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb
      rw [k1.2.2.2.2.2.2.1, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      rcases hb12 b hb with hd | ho | hg
      · exact Or.inl ((P.doneAt_fb_iff m b).mpr hd)
      · exact Or.inr (Or.inl (by rw [k2.2.2.2.2.2.1]; exact List.mem_map.mpr ⟨b, ho, rfl⟩))
      · refine Or.inr (Or.inr fun k hk hm_k hw => ?_)
        rw [P.fb_guardKeys, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [P.fm_none, P.fk_inv] at hm_k
        rw [k2.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
        exact hg a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb k hk hm_k hw
      rw [t₂.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hfst, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k1.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
      exact htb21 b hb a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro _ hb k hk hm_k hw
      rw [t₁.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [hfst, List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
      rw [P.fm_none, P.fk_inv] at hm_k
      rw [k2.2.2.2.1, List.mem_map] at hw; rcases hw with ⟨w, hw, hwa⟩
      exact htb12 b hb a ha hm_k ((P.fk_inj hwa) ▸ hw)
    · intro k hk1 hk2
      rw [t₁.zeroFiredLeafInKeys_mapSlotPerm P, List.mem_map] at hk1; rcases hk1 with ⟨a, ha, rfl⟩
      rw [t₂.zeroFiredLeafInKeys_mapSlotPerm P, List.mem_map] at hk2; rcases hk2 with ⟨b, hb, hba⟩
      exact hzf12 a ha ((P.fk_inj hba) ▸ hb)
    · intro _ hq hm0 ⟨_, hb, hmem⟩
      rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
      rw [P.fp_fst, P.fm_none, P.fk_inv] at hm0
      rw [t₁.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [P.fp_fst, hfst, List.mem_map] at hmem; rcases hmem with ⟨a, ha, haq⟩
      exact List.mem_map.mpr ⟨q, hext1 q hq hm0 ⟨b, hb, (P.fk_inj haq) ▸ ha⟩, rfl⟩
    · intro _ hq hm0 ⟨_, hb, hmem⟩
      rw [List.mem_map] at hq; rcases hq with ⟨q, hq, rfl⟩
      rw [P.fp_fst, P.fm_none, P.fk_inv] at hm0
      rw [t₂.mapSlotPerm_treeBypasses P, List.mem_map] at hb; rcases hb with ⟨b, hb, rfl⟩
      have hfst : ((P.fb b).idleInKeys.map Prod.fst) = (b.idleInKeys.map Prod.fst).map P.fk := by
        simp [BackSlotPerm.fb, BypassSig.map, List.map_map, Function.comp_def, P.fp_fst]
      rw [P.fp_fst, hfst, List.mem_map] at hmem; rcases hmem with ⟨a, ha, haq⟩
      exact List.mem_map.mpr ⟨q, hext2 q hq hm0 ⟨b, hb, (P.fk_inj haq) ▸ ha⟩, rfl⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem BackTree.Partitionable.swapLoan (ℓ_new ℓ_old : LLBC.Loan)
    {m : SlotValMap ctx} {t : BackTree ctx GF}
    {extScope : List (BackSlotKey × SymTy)}
    {wireGroups : List (List (BackSlotKey × SymTy))}
    (hp : t.Partitionable m extScope wireGroups) :
    (t.swapLoan ctx ℓ_new ℓ_old).Partitionable (m.swapLoan ℓ_new ℓ_old)
      (extScope.map (swapSlotPair ℓ_new ℓ_old))
      (wireGroups.map (List.map (swapSlotPair ℓ_new ℓ_old))) := by
  rw [← t.mapSlotPerm_ofSwapLoan ℓ_new ℓ_old]
  exact BackTree.Partitionable.mapSlotPerm (BackSlotPerm.ofSwapLoan ctx ℓ_new ℓ_old) hp

end MainTransportAndSwapLoan

end SlotPermTransport

end AbsPartitionPerm

end Aeneas.IrisWP
