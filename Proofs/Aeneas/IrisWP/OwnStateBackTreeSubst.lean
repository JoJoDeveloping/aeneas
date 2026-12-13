/-
  Wave-3A 7-Constructor `BackTree` Loan Substitution Transport (`OwnStateBackTreeSubst`):
  `LeafReadySpec_swapLoan_{fwd,bwd}`, `BackTreeRun_swapLoan_iff`, and `InterpBackTreeInit_swapLoan`.
-/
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

section BackTreeLoanSubst

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

section LeafAndPureTransport

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

private theorem LeafReadySpec_swapLoan_fwd
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (u : BackLeaf ctx GF)
    (hfr_in : ∀ p ∈ u.inKeys, p.1 ≠ .loan ℓ_new)
    (hfr_out : ∀ p ∈ u.outKeys, p.1 ≠ .loan ℓ_new) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    let u' : BackLeaf ctx GF :=
      { fn := fun m => do let m' ← u.fn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
        firedSet := u.firedSet.map (swapSlotKey ℓ_new ℓ_old)
        internalKeys := u.internalKeys.map (swapSlotKey ℓ_new ℓ_old)
        inKeys := u.inKeys.map (swapSlotPair ℓ_new ℓ_old)
        outKeys := u.outKeys.map (swapSlotPair ℓ_new ℓ_old)
        held := u.held, post := u.post }
    LeafReadySpec env ctx bridge L γt slotRes MSpecs u ⊢@{IProp GF}
      LeafReadySpec env ctx bridge L' γt slotRes' MSpecs u' := by
  intro slotRes' u'
  let swK := swapSlotKey ℓ_new ℓ_old
  let sw := swapSlotPair ℓ_new ℓ_old
  unfold LeafReadySpec
  iintro ⟨%⟨hpure, hidem⟩, Hwand⟩
  isplitr
  · ipureintro; refine ⟨fun m hd hnh => ?_, fun m hall => ?_⟩
    · have hd1 : SlotMapDisjoint (m.swapLoan ℓ_new ℓ_old) u.firedSet := fun k hk => by
        rw [slotValMap_swapLoan_apply]; exact hd _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
      have hnh1 : ¬ SlotMapHasKeys (m.swapLoan ℓ_new ℓ_old) u.inKeys := fun h => hnh fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
        simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair, swapSlotKey_involutive]
          using h q hq
      show (do let x ← u.fn (m.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = pure m
      rw [hpure (m.swapLoan ℓ_new ℓ_old) hd1 hnh1, LawfulMonad.pure_bind, slotValMap_swapLoan_involutive]
    · have hall1 : SlotMapAllFired (m.swapLoan ℓ_new ℓ_old) u.firedSet := fun k hk => by
        rw [slotValMap_swapLoan_apply]; exact hall _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
      show (do let x ← u.fn (m.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = pure m
      rw [hidem _ hall1, LawfulMonad.pure_bind, slotValMap_swapLoan_involutive]
  · iintro %m_in %TermPost' %F %Ψ_leaf %⟨hd, hF, hnw, hhas⟩ Hheld Hpool Hin Hwp
    ihave Hin1 := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m_in u.inKeys hfr_in).2 $$ Hin
    have hd1 : SlotMapDisjoint (m_in.swapLoan ℓ_new ℓ_old) u.firedSet := fun k hk => by
      rw [slotValMap_swapLoan_apply]; exact hd _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    have hF1 : SlotMapDisjoint (m_in.swapLoan ℓ_new ℓ_old) (F.map swK) := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hF k' hk'
    have hnw1 : ∀ k ∈ F.map swK, k ∉ u.writtenKeys := fun k hk hc => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      apply hnw k' hk'
      simp only [BackLeaf.writtenKeys, List.mem_append, List.mem_map] at hc
      simp only [u', BackLeaf.writtenKeys, List.mem_append]
      rcases hc with (hc1 | hc2) | ⟨p, hp, hpk⟩
      · exact Or.inl (Or.inl (List.mem_map.mpr ⟨swK k', hc1, swapSlotKey_involutive _ _ _⟩))
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨swK k', hc2, swapSlotKey_involutive _ _ _⟩))
      · exact Or.inr (List.mem_map.mpr ⟨sw p, List.mem_map.mpr ⟨p, hp, rfl⟩,
          by simpa only [sw, swK, swapSlotPair, swapSlotKey_involutive] using congrArg swK hpk⟩)
    have hhas1 : SlotMapHasKeys (m_in.swapLoan ℓ_new ℓ_old) u.inKeys := fun p hp => by
      simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, sw, swapSlotPair] using
        hhas (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    irevert Hwp; dsimp only [u']; rw [_root_.Aeneas.ITree.wpWith_bind_eq]; iintro Hwp
    ihave Hw1 := Hwand $$ %(m_in.swapLoan ℓ_new ℓ_old) %TermPost' %(F.map swK)
      %(fun m_out => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
        (pure (m_out.swapLoan ℓ_new ℓ_old)) Ψ_leaf)
      [] Hheld Hpool Hin1 Hwp
    · ipureintro; exact ⟨hd1, hF1, hnw1, hhas1⟩
    imod Hw1 with ⟨%m_out, %⟨hext', hall', hF'⟩, Hpool', Hpost, Hout1, Hψ⟩
    irevert Hψ; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hψ
    imod Hψ with Hψ'
    imodintro
    iexists m_out.swapLoan ℓ_new ℓ_old
    isplitr
    · ipureintro; refine ⟨(fun k v hv => ?_), (fun k hk => ?_), (fun k hk => ?_)⟩
      · rw [slotValMap_swapLoan_apply]
        exact hext' _ v (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hv)
      · simp only [List.mem_map] at hk; rcases hk with ⟨a, ha, rfl⟩
        rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hall' a ha
      · rw [slotValMap_swapLoan_apply]; exact hF' _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hpost]; · iexact Hpost
    isplitr [Hψ']
    · iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
        (m_out.swapLoan ℓ_new ℓ_old) u.outKeys hfr_out).1
      irevert Hout1; rw [slotValMap_swapLoan_involutive]; iintro Hout1; iexact Hout1
    · iexact Hψ'

private theorem LeafReadySpec_swapLoan_bwd
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (u : BackLeaf ctx GF)
    (hfr_in : ∀ p ∈ u.inKeys, p.1 ≠ .loan ℓ_new)
    (hfr_out : ∀ p ∈ u.outKeys, p.1 ≠ .loan ℓ_new) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    let u' : BackLeaf ctx GF :=
      { fn := fun m => do let m' ← u.fn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
        firedSet := u.firedSet.map (swapSlotKey ℓ_new ℓ_old)
        internalKeys := u.internalKeys.map (swapSlotKey ℓ_new ℓ_old)
        inKeys := u.inKeys.map (swapSlotPair ℓ_new ℓ_old)
        outKeys := u.outKeys.map (swapSlotPair ℓ_new ℓ_old)
        held := u.held, post := u.post }
    LeafReadySpec env ctx bridge L' γt slotRes' MSpecs u' ⊢@{IProp GF}
      LeafReadySpec env ctx bridge L γt slotRes MSpecs u := by
  intro slotRes' u'
  let swK := swapSlotKey ℓ_new ℓ_old
  let sw := swapSlotPair ℓ_new ℓ_old
  unfold LeafReadySpec
  iintro ⟨%⟨hpure', hidem'⟩, Hwand'⟩
  isplitr
  · ipureintro; refine ⟨fun m hd hnh => ?_, fun m hall => ?_⟩
    · have hd1 : SlotMapDisjoint (m.swapLoan ℓ_new ℓ_old) u'.firedSet := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
        rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hd k' hk'
      have hnh1 : ¬ SlotMapHasKeys (m.swapLoan ℓ_new ℓ_old) u'.inKeys := fun h => hnh fun p hp => by
        simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, sw, swapSlotPair,
          swapSlotKey_involutive] using h (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have h1 : PureRelayEq (do let x ← u.fn m; Pure.pure (x.swapLoan ℓ_new ℓ_old)) (m.swapLoan ℓ_new ℓ_old) := by
        simpa [u', slotValMap_swapLoan_involutive] using hpure' (m.swapLoan ℓ_new ℓ_old) hd1 hnh1
      have h2 := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (y.swapLoan ℓ_new ℓ_old)) h1
      simpa [PureRelayEq, bind_assoc, pure_bind, slotValMap_swapLoan_involutive] using h2
    · have hall1 : SlotMapAllFired (m.swapLoan ℓ_new ℓ_old) u'.firedSet := fun k hk => by
        rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
        rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hall k' hk'
      have h1 : PureRelayEq (do let x ← u.fn m; Pure.pure (x.swapLoan ℓ_new ℓ_old)) (m.swapLoan ℓ_new ℓ_old) := by
        simpa [u', slotValMap_swapLoan_involutive] using hidem' (m.swapLoan ℓ_new ℓ_old) hall1
      have h2 := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (y.swapLoan ℓ_new ℓ_old)) h1
      simpa [PureRelayEq, bind_assoc, pure_bind, slotValMap_swapLoan_involutive] using h2
  · iintro %m_in %TermPost' %F %Ψ_leaf %⟨hd, hF, hnw, hhas⟩ Hheld Hpool Hin Hwp
    irevert Hin; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old m_in]; iintro Hin
    ihave Hin1 := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
      (m_in.swapLoan ℓ_new ℓ_old) u.inKeys hfr_in).1 $$ Hin
    irevert Hin1; rw [slotValMap_swapLoan_involutive]; iintro Hin1
    have hd1 : SlotMapDisjoint (m_in.swapLoan ℓ_new ℓ_old) u'.firedSet := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hd k' hk'
    have hF1 : SlotMapDisjoint (m_in.swapLoan ℓ_new ℓ_old) (F.map swK) := fun k hk => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hF k' hk'
    have hnw1 : ∀ k ∈ F.map swK, k ∉ u'.writtenKeys := fun k hk hc => by
      rw [List.mem_map] at hk; rcases hk with ⟨k', hk', rfl⟩
      apply hnw k' hk'
      simp only [u', BackLeaf.writtenKeys, List.mem_append, List.mem_map] at hc ⊢
      rcases hc with (⟨a, ha, hka⟩ | ⟨a, ha, hka⟩) | ⟨p, hp, hpa⟩
      · exact Or.inl (Or.inl ((swapSlotKey_inj ℓ_new ℓ_old hka) ▸ ha))
      · exact Or.inl (Or.inr ((swapSlotKey_inj ℓ_new ℓ_old hka) ▸ ha))
      · rcases hp with ⟨q, hq, rfl⟩
        exact Or.inr ⟨q, hq, swapSlotKey_inj ℓ_new ℓ_old (by simpa [swapSlotPair] using hpa)⟩
    have hhas1 : SlotMapHasKeys (m_in.swapLoan ℓ_new ℓ_old) u'.inKeys := fun p hp => by
      rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
      simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, swapSlotPair, swapSlotKey_involutive]
        using hhas q hq
    have h_wp_trans :
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u.fn m_in) Ψ_leaf ⊢@{IProp GF}
          _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u'.fn (m_in.swapLoan ℓ_new ℓ_old))
            (fun m_sw => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
              (pure (m_sw.swapLoan ℓ_new ℓ_old)) Ψ_leaf) := by
      show _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost' (u.fn m_in) Ψ_leaf ⊢@{IProp GF}
        _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
          (do let m' ← u.fn ((m_in.swapLoan ℓ_new ℓ_old).swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)) _
      rw [slotValMap_swapLoan_involutive, _root_.Aeneas.ITree.wpWith_bind_eq]
      iintro Hwp0
      iapply (_root_.Aeneas.ITree.wpWith_wand (MSpecs := MSpecs γt) (M := ⊤)) $$ [] Hwp0
      iintro %m_out Hψ
      rw [_root_.Aeneas.ITree.wpWith_pure, _root_.Aeneas.ITree.wpWith_pure, slotValMap_swapLoan_involutive]
      imodintro; imodintro; iexact Hψ
    ihave Hwp' := h_wp_trans $$ Hwp
    ihave Hw1 := Hwand' $$ %(m_in.swapLoan ℓ_new ℓ_old) %TermPost' %(F.map swK)
      %(fun m_sw => _root_.Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost'
        (pure (m_sw.swapLoan ℓ_new ℓ_old)) Ψ_leaf)
      [] Hheld Hpool Hin1 Hwp'
    · ipureintro; exact ⟨hd1, hF1, hnw1, hhas1⟩
    imod Hw1 with ⟨%m_out_sw, %⟨hext', hall', hF'⟩, Hpool', Hpost, Hout', Hψ⟩
    irevert Hψ; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hψ
    imod Hψ with Hψ'
    imodintro
    iexists m_out_sw.swapLoan ℓ_new ℓ_old
    isplitr
    · ipureintro; refine ⟨(fun k v hv => ?_), (fun k hk => ?_), (fun k hk => ?_)⟩
      · rw [slotValMap_swapLoan_apply]
        exact hext' (swK k) v (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hv)
      · rw [slotValMap_swapLoan_apply]; exact hall' (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
      · rw [slotValMap_swapLoan_apply]; exact hF' (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    isplitl [Hpool']; · iexact Hpool'
    isplitl [Hpost]; · iexact Hpost
    isplitr [Hψ']
    · iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m_out_sw u.outKeys hfr_out).2
      iexact Hout'
    · iexact Hψ'

omit [LLBCBaseGS GF] in
private theorem swapLoan_guard_written_iff (ℓ₁ ℓ₂ : LLBC.Loan) (a b : BackTree ctx GF) :
    (∀ k ∈ (a.swapLoan ctx ℓ₁ ℓ₂).guardKeys, k ∉ (b.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ↔
      (∀ k ∈ a.guardKeys, k ∉ b.writtenKeys) := by
  obtain ⟨_, ga, _, _, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ a
  obtain ⟨_, _, _, wb, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ b
  rw [ga, wb]; constructor
  · intro h k hk hc; exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩) (List.mem_map.mpr ⟨k, hc, rfl⟩)
  · intro h k hk hc; rw [mem_map_swapK_iff] at hk hc; exact h _ hk hc

omit [LLBCBaseGS GF] in
private theorem swapLoan_guard_none_written_iff (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx)
    (a b : BackTree ctx GF) :
    (∀ k ∈ (a.swapLoan ctx ℓ₁ ℓ₂).guardKeys, m k = none → k ∉ (b.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ↔
      (∀ k ∈ a.guardKeys, (m.swapLoan ℓ₁ ℓ₂) k = none → k ∉ b.writtenKeys) := by
  obtain ⟨_, ga, _, _, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ a
  obtain ⟨_, _, _, wb, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ b
  rw [ga, wb]; constructor
  · intro h k hk hm hc
    rw [slotValMap_swapLoan_apply] at hm
    exact h _ (List.mem_map.mpr ⟨k, hk, rfl⟩) hm (List.mem_map.mpr ⟨k, hc, rfl⟩)
  · intro h k hk hm hc
    rw [mem_map_swapK_iff] at hk hc
    exact h _ hk (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hm) hc

omit [LLBCBaseGS GF] in
private theorem swapLoan_bypass_written_iff (ℓ₁ ℓ₂ : LLBC.Loan) (a b : BackTree ctx GF) :
    (∀ br ∈ (a.swapLoan ctx ℓ₁ ℓ₂).bypassReqs,
      br ∈ (b.swapLoan ctx ℓ₁ ℓ₂).ownedBypasses ∨
      br ∈ (b.swapLoan ctx ℓ₁ ℓ₂).rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, k ∉ (b.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ↔
    (∀ br ∈ a.bypassReqs, br ∈ b.ownedBypasses ∨ br ∈ b.rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, k ∉ b.writtenKeys) := by
  obtain ⟨_, _, _, _, _, _, bra, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ a
  obtain ⟨_, _, _, wb, rb, obb, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ b
  rw [bra, rb, obb, wb]; constructor
  · intro h br hbr
    rcases h (swapBypassSig ℓ₁ ℓ₂ br) (List.mem_map.mpr ⟨br, hbr, rfl⟩) with hm | hrm | hd
    · exact Or.inl (by rw [mem_map_swapB_iff] at hm; simpa [swapBypassSig_involutive] using hm)
    · exact Or.inr (Or.inl (by rw [mem_map_swapB_iff] at hrm; simpa [swapBypassSig_involutive] using hrm))
    · refine Or.inr (Or.inr fun k hk hc => hd (swapSlotKey ℓ₁ ℓ₂ k) ?_ (List.mem_map.mpr ⟨k, hc, rfl⟩))
      rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩
  · intro h br hbr; rw [mem_map_swapB_iff] at hbr
    rcases h (swapBypassSig ℓ₁ ℓ₂ br) hbr with hm | hrm | hd
    · exact Or.inl ((mem_map_swapB_iff ℓ₁ ℓ₂).mpr hm)
    · exact Or.inr (Or.inl ((mem_map_swapB_iff ℓ₁ ℓ₂).mpr hrm))
    · refine Or.inr (Or.inr fun k hk hc => ?_); rw [mem_map_swapK_iff] at hc
      exact hd (swapSlotKey ℓ₁ ℓ₂ k) (by rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩) hc

omit [LLBCBaseGS GF] in
private theorem swapLoan_bypass_ready_or_written_iff (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx)
    (a b : BackTree ctx GF) :
    (∀ br ∈ (a.swapLoan ctx ℓ₁ ℓ₂).bypassReqs,
      br.DoneAt m ∨ br ∈ (b.swapLoan ctx ℓ₁ ℓ₂).ownedBypasses ∨
      br ∈ (b.swapLoan ctx ℓ₁ ℓ₂).rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, m k = none → k ∉ (b.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ↔
    (∀ br ∈ a.bypassReqs,
      br.DoneAt (m.swapLoan ℓ₁ ℓ₂) ∨ br ∈ b.ownedBypasses ∨
      br ∈ b.rawOwnedBypasses ∨
      ∀ k ∈ br.guardKeys, (m.swapLoan ℓ₁ ℓ₂) k = none → k ∉ b.writtenKeys) := by
  obtain ⟨_, _, _, _, _, _, bra, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ a
  obtain ⟨_, _, _, wb, rb, obb, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ b
  rw [bra, rb, obb, wb]; constructor
  · intro h br hbr
    rcases h (swapBypassSig ℓ₁ ℓ₂ br) (List.mem_map.mpr ⟨br, hbr, rfl⟩) with hf | hm | hrm | hd
    · exact Or.inl ((doneAt_swapLoan_iff ℓ₁ ℓ₂ m br).mp hf)
    · exact Or.inr (Or.inl (by rw [mem_map_swapB_iff] at hm; simpa [swapBypassSig_involutive] using hm))
    · exact Or.inr (Or.inr (Or.inl (by rw [mem_map_swapB_iff] at hrm; simpa [swapBypassSig_involutive] using hrm)))
    · refine Or.inr (Or.inr (Or.inr fun k hk hm0 hc => ?_))
      rw [slotValMap_swapLoan_apply] at hm0
      exact hd (swapSlotKey ℓ₁ ℓ₂ k) (by rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
        hm0 (List.mem_map.mpr ⟨k, hc, rfl⟩)
  · intro h br hbr; rw [mem_map_swapB_iff] at hbr
    rcases h (swapBypassSig ℓ₁ ℓ₂ br) hbr with hf | hm | hrm | hd
    · exact Or.inl (by simpa only [swapBypassSig_involutive] using
        (doneAt_swapLoan_iff ℓ₁ ℓ₂ m (swapBypassSig ℓ₁ ℓ₂ br)).mpr hf)
    · exact Or.inr (Or.inl ((mem_map_swapB_iff ℓ₁ ℓ₂).mpr hm))
    · exact Or.inr (Or.inr (Or.inl ((mem_map_swapB_iff ℓ₁ ℓ₂).mpr hrm)))
    · refine Or.inr (Or.inr (Or.inr fun k hk hm0 hc => ?_)); rw [mem_map_swapK_iff] at hc
      exact hd (swapSlotKey ℓ₁ ℓ₂ k) (by rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
        (by rw [slotValMap_swapLoan_apply, swapSlotKey_involutive]; exact hm0) hc

omit [LLBCBaseGS GF] in
private theorem swapLoan_preWrap_pure_imp (ℓ₁ ℓ₂ : LLBC.Loan)
    (pre : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (preNewIn preOldIn : List (BackSlotKey × SymTy)) (preFired preInternal : List BackSlotKey)
    (t : BackTree ctx GF) (m : SlotValMap ctx) (preConv : Bool) (n_ext n_t : BackKeyTree) :
    let sw := swapSlotPair ℓ₁ ℓ₂; let swK := swapSlotKey ℓ₁ ℓ₂
    let pre' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← pre (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)
    ((∀ p ∈ preOldIn.map sw, p.1 ∈ preFired.map swK) ∧
      (preNewIn.map sw ≠ [] → preOldIn.map sw ≠ []) ∧
      (∀ m_ext, SlotMapAllFired m_ext (preFired.map swK) → PureRelayEq (pre' m_ext) m_ext) ∧
      ((preOldIn.map sw).map Prod.fst).Nodup ∧
      (∀ k ∈ (preOldIn.map sw).map Prod.fst,
        k ∉ (t.swapLoan ctx ℓ₁ ℓ₂).internalKeys ++ (t.swapLoan ctx ℓ₁ ℓ₂).guardKeys) ∧
      (∀ p ∈ preOldIn.map sw, ∀ q ∈ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys, p.1 ≠ q.1) ∧
      (∀ p ∈ preOldIn.map sw, p.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ∧
      (∀ p ∈ preNewIn.map sw, p.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ∧
      (∀ k ∈ preFired.map swK, k ∉ (t.swapLoan ctx ℓ₁ ℓ₂).writtenKeys) ∧
      (preConv = false →
        SlotMapDisjoint m (preFired.map swK) ∧
        (∀ p ∈ preNewIn.map sw, (n_t.map sw).flatten.count p ≤ (preOldIn.map sw).count p) ∧
        (∀ q, (preOldIn.map sw).count q ≤ (n_t.map sw).flatten.count q) ∧
        (∀ q, (n_ext.map sw).flatten.count q + (preOldIn.map sw).count q =
          (n_t.map sw).flatten.count q + (preNewIn.map sw).count q) ∧
        (∀ b ∈ (t.swapLoan ctx ℓ₁ ℓ₂).bypassReqs, b.DoneAt m ∨
          ∀ k ∈ b.guardKeys, k ∉ preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst)) ∧
      (preConv = true →
        n_t.map sw = n_ext.map sw ∧
        SlotMapAllFired m (preFired.map swK) ∧
        (∀ m_ext, SlotMapAllFired m_ext (preFired.map swK) → PureRelayEq (pre' m_ext) m_ext) ∧
        (∀ b ∈ (BackTree.preWrap pre' (preNewIn.map sw) (preOldIn.map sw)
            (preFired.map swK) (preInternal.map swK) (t.swapLoan ctx ℓ₁ ℓ₂)).ownedBypasses,
          BypassReady m b)) ∧
      (∀ m₀, ¬ SlotMapHasKeys m₀ (preNewIn.map sw) → PureRelayEq (pre' m₀) m₀) ∧
      (∀ m₀ F, SlotMapDisjoint m₀ (preFired.map swK) → SlotMapDisjoint m₀ F →
        (∀ k ∈ F, k ∉ preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst) →
        SlotMapHasKeys m₀ (preNewIn.map sw) →
        ∃ m', PureRelayEq (pre' m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapAllFired m' (preFired.map swK) ∧ SlotMapDisjoint m' F ∧
          (∀ k ∈ (t.swapLoan ctx ℓ₁ ℓ₂).guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
          (∀ m_ext, SlotMapAllFired m_ext (preFired.map swK) → PureRelayEq (pre' m_ext) m_ext))) →
    ((∀ p ∈ preOldIn, p.1 ∈ preFired) ∧
      (preNewIn ≠ [] → preOldIn ≠ []) ∧
      (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
      (preOldIn.map Prod.fst).Nodup ∧
      (∀ k ∈ preOldIn.map Prod.fst, k ∉ t.internalKeys ++ t.guardKeys) ∧
      (∀ p ∈ preOldIn, ∀ q ∈ t.allOutKeys, p.1 ≠ q.1) ∧
      (∀ p ∈ preOldIn, p.1 ∉ t.writtenKeys) ∧
      (∀ p ∈ preNewIn, p.1 ∉ t.writtenKeys) ∧
      (∀ k ∈ preFired, k ∉ t.writtenKeys) ∧
      (preConv = false →
        SlotMapDisjoint (m.swapLoan ℓ₁ ℓ₂) preFired ∧
        (∀ p ∈ preNewIn, n_t.flatten.count p ≤ preOldIn.count p) ∧
        (∀ q, preOldIn.count q ≤ n_t.flatten.count q) ∧
        (∀ q, n_ext.flatten.count q + preOldIn.count q = n_t.flatten.count q + preNewIn.count q) ∧
        (∀ b ∈ t.bypassReqs, b.DoneAt (m.swapLoan ℓ₁ ℓ₂) ∨
          ∀ k ∈ b.guardKeys, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst)) ∧
      (preConv = true →
        n_t = n_ext ∧ SlotMapAllFired (m.swapLoan ℓ₁ ℓ₂) preFired ∧
        (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) ∧
        (∀ b ∈ (BackTree.preWrap pre preNewIn preOldIn preFired preInternal t).ownedBypasses,
          BypassReady (m.swapLoan ℓ₁ ℓ₂) b)) ∧
      (∀ m₀, ¬ SlotMapHasKeys m₀ preNewIn → PureRelayEq (pre m₀) m₀) ∧
      (∀ m₀ F, SlotMapDisjoint m₀ preFired → SlotMapDisjoint m₀ F →
        (∀ k ∈ F, k ∉ preInternal ++ preFired ++ preOldIn.map Prod.fst) →
        SlotMapHasKeys m₀ preNewIn →
        ∃ m', PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
          SlotMapAllFired m' preFired ∧ SlotMapDisjoint m' F ∧
          (∀ k ∈ t.guardKeys, (m' k).isSome = (m₀ k).isSome) ∧
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext))) := by
  intro sw swK pre' ⟨h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, hf, ht, hno, hok⟩
  obtain ⟨_, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ t
  obtain ⟨_, _, _, _, _, ob_wrap, _, _, _, _, _⟩ :=
    BackTree.swapLoan_props ctx ℓ₁ ℓ₂ (.preWrap pre preNewIn preOldIn preFired preInternal t)
  have h_old_fst : (preOldIn.map sw).map Prod.fst = (preOldIn.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have h_w : preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst =
      (preInternal ++ preFired ++ preOldIn.map Prod.fst).map swK := by
    rw [h_old_fst, List.map_append, List.map_append]
  refine ⟨(fun p hp => by
      have hm := h1 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [mem_map_swapK_iff] at hm; simpa [sw, swK, swapSlotPair, swapSlotKey_involutive] using hm),
    (fun hni => by
      have hm := hne (by simpa only [ne_eq, List.map_eq_nil_iff] using hni)
      simpa only [ne_eq, List.map_eq_nil_iff] using hm),
    (fun m_ext hm => by
      have hm' := (allFired_map_swapK_iff ℓ₁ ℓ₂ (m_ext.swapLoan ℓ₁ ℓ₂) preFired).mpr
        (by simpa [slotValMap_swapLoan_involutive] using hm)
      simpa only [slotValMap_swapLoan_involutive] using
        (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ pre (m_ext.swapLoan ℓ₁ ℓ₂) (m_ext.swapLoan ℓ₁ ℓ₂)).mp
          (hid_pre (m_ext.swapLoan ℓ₁ ℓ₂) hm')),
    (nodup_map_inj_iff (swapSlotKey_inj ℓ₁ ℓ₂) _).mp (h_old_fst ▸ h2),
    (fun k hk hc => h3 (swK k) (h_old_fst ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
      (by rw [it, gt, ← List.map_append]; exact List.mem_map.mpr ⟨k, hc, rfl⟩)),
    (fun p hp q hq heq => h4 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (sw q)
      (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) (congrArg swK heq)),
    (fun p hp hc => h4w1 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (wt ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp hc => h4w2 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (wt ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun k hk hc => h4wf (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩) (wt ▸ List.mem_map.mpr ⟨k, hc, rfl⟩)),
    (fun hc => let ⟨ha, hb, hcd, hd, hbp⟩ := hf hc
      ⟨(disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mp ha,
       fun p hp => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hb (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hcd (sw q),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hd (sw q),
       fun b hb_mem =>
         (hbp (swapBypassSig ℓ₁ ℓ₂ b) (brt ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)).elim
           (fun hdn => Or.inl ((doneAt_swapLoan_iff ℓ₁ ℓ₂ m b).mp hdn))
           (fun hni => Or.inr fun k hk hc => hni (swK k)
             (by rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
             (h_w ▸ List.mem_map.mpr ⟨k, hc, rfl⟩))⟩),
    (fun hc => let ⟨ha, hb, hcd, he⟩ := ht hc
      ⟨by rw [← BackKeyTree.map_involutive ℓ₁ ℓ₂ n_t, ha, BackKeyTree.map_involutive],
       (allFired_map_swapK_iff ℓ₁ ℓ₂ _ _).mp hb,
       (fun m_ext hm => by
         have hm' := (allFired_map_swapK_iff ℓ₁ ℓ₂ (m_ext.swapLoan ℓ₁ ℓ₂) preFired).mpr
           (by simpa [slotValMap_swapLoan_involutive] using hm)
         simpa only [slotValMap_swapLoan_involutive] using
           (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ pre (m_ext.swapLoan ℓ₁ ℓ₂) (m_ext.swapLoan ℓ₁ ℓ₂)).mp
             (hcd (m_ext.swapLoan ℓ₁ ℓ₂) hm')),
       (fun b hb_mem => (bypassReady_swapLoan_iff ℓ₁ ℓ₂ m b).mp
         (he (swapBypassSig ℓ₁ ℓ₂ b) (by simpa [BackTree.swapLoan, pre'] using ob_wrap ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)))⟩),
    (fun m₀ hnh => by
      have hnh' : ¬ SlotMapHasKeys (m₀.swapLoan ℓ₁ ℓ₂) (preNewIn.map sw) := fun h => hnh (by
        have h' := (hasKeys_map_swapP_iff ℓ₁ ℓ₂ (m₀.swapLoan ℓ₁ ℓ₂) preNewIn).mp h
        simpa only [slotValMap_swapLoan_involutive] using h')
      have h0 := (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ pre (m₀.swapLoan ℓ₁ ℓ₂) (m₀.swapLoan ℓ₁ ℓ₂)).mp (hno _ hnh')
      simpa only [slotValMap_swapLoan_involutive] using h0),
    (fun m₀ F hFd hF2 hni hhas => by
      have hFd1 : SlotMapDisjoint (m₀.swapLoan ℓ₁ ℓ₂) (preFired.map swK) :=
        (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hFd)
      have hF21 : SlotMapDisjoint (m₀.swapLoan ℓ₁ ℓ₂) (F.map swK) :=
        (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hF2)
      have hni1 : ∀ k ∈ F.map swK, k ∉ preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst :=
        fun k hk hc => by rw [mem_map_swapK_iff] at hk; rw [h_w, mem_map_swapK_iff] at hc; exact hni _ hk hc
      have hhas1 : SlotMapHasKeys (m₀.swapLoan ℓ₁ ℓ₂) (preNewIn.map sw) :=
        (hasKeys_map_swapP_iff ℓ₁ ℓ₂ _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hhas)
      obtain ⟨m', hp', he', haf', hF', hgk', hid'⟩ := hok _ _ hFd1 hF21 hni1 hhas1
      have hp'' : PureRelayEq (do let x ← pre ((m₀.swapLoan ℓ₁ ℓ₂).swapLoan ℓ₁ ℓ₂); Pure.pure (x.swapLoan ℓ₁ ℓ₂)) m' := hp'
      have hp''' := (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ pre (m₀.swapLoan ℓ₁ ℓ₂) m').mp hp''
      simp only [slotValMap_swapLoan_involutive] at hp'''
      have he'' := (extends_swapLoan_iff ℓ₁ ℓ₂ (m₀.swapLoan ℓ₁ ℓ₂) m').mp he'
      simp only [slotValMap_swapLoan_involutive] at he''
      refine ⟨m'.swapLoan ℓ₁ ℓ₂, hp''', he'',
        (allFired_map_swapK_iff ℓ₁ ℓ₂ _ _).mp haf',
        (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mp hF',
        (fun k hk => by
          have h0 := hgk' (swK k) (gt ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
          dsimp only [swK] at h0
          rw [slotValMap_swapLoan_apply]; rwa [slotValMap_swapLoan_apply, swapSlotKey_involutive] at h0),
        (fun m_ext hm => by
          have hm' := (allFired_map_swapK_iff ℓ₁ ℓ₂ (m_ext.swapLoan ℓ₁ ℓ₂) preFired).mpr
            (by simpa [slotValMap_swapLoan_involutive] using hm)
          simpa only [slotValMap_swapLoan_involutive] using
            (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ pre (m_ext.swapLoan ℓ₁ ℓ₂) (m_ext.swapLoan ℓ₁ ℓ₂)).mp
              (hid' (m_ext.swapLoan ℓ₁ ℓ₂) hm'))⟩)⟩

omit [LLBCBaseGS GF] in
private theorem swapLoan_postWrap_pure_imp (ℓ₁ ℓ₂ : LLBC.Loan)
    (t : BackTree ctx GF) (post : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (postOldOut postNewOut : List (BackSlotKey × SymTy)) (postOverwrite postInternal : List BackSlotKey)
    (m : SlotValMap ctx) (postConv : Bool) (n_t o_ext o_t : BackKeyTree) :
    let sw := swapSlotPair ℓ₁ ℓ₂; let swK := swapSlotKey ℓ₁ ℓ₂
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← post (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)
    ((postOldOut.map sw).length ≤ 1 ∧
      ((postNewOut.map sw) ≠ [] → (postOldOut.map sw) ≠ []) ∧
      ((postOldOut.map sw).map Prod.fst).Nodup ∧
      (∀ k ∈ postOverwrite.map swK, k ∈ (postOldOut.map sw).map Prod.fst) ∧
      (∀ p ∈ postOldOut.map sw, p.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).internalKeys ++ (t.swapLoan ctx ℓ₁ ℓ₂).guardInKeys) ∧
      (∀ p ∈ postOldOut.map sw, p.1 ∉ (n_t.map sw).flatten.map Prod.fst) ∧
      (∀ p ∈ postNewOut.map sw, p.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).internalKeys ∧
        (p.1 ∈ (t.swapLoan ctx ℓ₁ ℓ₂).firedSet → p.1 ∈ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.map Prod.fst) ∧
        ((postOverwrite.map swK).isEmpty = true → p.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).writtenKeys)) ∧
      (∀ p ∈ postNewOut.map sw, p.1 ∉ (n_t.map sw).flatten.map Prod.fst) ∧
      (∀ p ∈ postOldOut.map sw, ∀ q ∈ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ k ∈ postOverwrite.map swK, ∀ p ∈ postOldOut.map sw, k = p.1 → (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.count p ≤ 1) ∧
      (∀ q, (postOldOut.map sw).count q ≤ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.count q) ∧
      (∀ q ∈ postNewOut.map sw, (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.count q ≤ (postOldOut.map sw).count q) ∧
      (∀ p ∈ (t.swapLoan ctx ℓ₁ ℓ₂).postOldOutPairs, ∀ q ∈ postNewOut.map sw,
        p.1 ∈ postOverwrite.map swK → p.1 = q.1 →
        ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
      (postConv = false →
        SlotMapDisjoint m ((postOldOut.map sw).map Prod.fst) ∧
        SlotMapDisjoint m (if (postOverwrite.map swK).isEmpty then (postNewOut.map sw).map Prod.fst else []) ∧
        (∀ q, (postOldOut.map sw).count q ≤ (o_t.map sw).flatten.count q) ∧
        (∀ q, (o_t.map sw).flatten.count q ≤ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.count q) ∧
        (∀ q, (o_ext.map sw).flatten.count q + (postOldOut.map sw).count q =
          (o_t.map sw).flatten.count q + (postNewOut.map sw).count q) ∧
        (∀ b ∈ (t.swapLoan ctx ℓ₁ ℓ₂).bypassReqs, b.DoneAt m ∨
          ∀ k ∈ b.guardKeys, k ∉ postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst)) ∧
      (postConv = true →
        o_ext.map sw = o_t.map sw ∧
        (∀ q, (o_t.map sw).flatten.count q + (postOldOut.map sw).count q ≤ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys.count q) ∧
        PostDoneIdem m post' (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK)) ∧
      (∀ m₁, ¬ SlotMapHasKeys m₁ (postOldOut.map sw) → PureRelayEq (post' m₁) m₁) ∧
      (∀ m₁, (postWrapBypassSig (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK)).DoneAt m₁ →
        PureRelayEq (post' m₁) m₁) ∧
      (∀ m₁ F, SlotMapDisjoint m₁ F →
        SlotMapDisjoint m₁ (if (postOverwrite.map swK).isEmpty then (postNewOut.map sw).map Prod.fst else []) →
        (∀ k ∈ F, k ∉ postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst) →
        SlotMapHasKeys m₁ (postOldOut.map sw) →
        ∃ m₂, PureRelayEq (post' m₁) m₂ ∧ SlotMapExtendsExcept (postOverwrite.map swK) m₁ m₂ ∧
          SlotMapDisjoint m₂ F ∧
          (∀ k ∈ (t.swapLoan ctx ℓ₁ ℓ₂).guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
          PostDoneIdem m₂ post' (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK) ∧
          (∀ k ∈ postOverwrite.map swK, ∃ q ∈ postNewOut.map sw, q.1 = k ∧
            ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))) →
    (postOldOut.length ≤ 1 ∧
      (postNewOut ≠ [] → postOldOut ≠ []) ∧
      (postOldOut.map Prod.fst).Nodup ∧
      (∀ k ∈ postOverwrite, k ∈ postOldOut.map Prod.fst) ∧
      (∀ p ∈ postOldOut, p.1 ∉ t.internalKeys ++ t.guardInKeys) ∧
      (∀ p ∈ postOldOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
      (∀ p ∈ postNewOut, p.1 ∉ t.internalKeys ∧ (p.1 ∈ t.firedSet → p.1 ∈ t.allOutKeys.map Prod.fst) ∧
        (postOverwrite.isEmpty = true → p.1 ∉ t.writtenKeys)) ∧
      (∀ p ∈ postNewOut, p.1 ∉ n_t.flatten.map Prod.fst) ∧
      (∀ p ∈ postOldOut, ∀ q ∈ t.allOutKeys, p.1 = q.1 → p = q) ∧
      (∀ k ∈ postOverwrite, ∀ p ∈ postOldOut, k = p.1 → t.allOutKeys.count p ≤ 1) ∧
      (∀ q, postOldOut.count q ≤ t.allOutKeys.count q) ∧
      (∀ q ∈ postNewOut, t.allOutKeys.count q ≤ postOldOut.count q) ∧
      (∀ p ∈ t.postOldOutPairs, ∀ q ∈ postNewOut, p.1 ∈ postOverwrite → p.1 = q.1 →
        ∀ m' : SlotValMap ctx, (∃ a : ctx.carrier q.2, m' q.1 = some ⟨q.2, a⟩) → ¬ SlotMapHasKey m' p) ∧
      (postConv = false →
        SlotMapDisjoint (m.swapLoan ℓ₁ ℓ₂) (postOldOut.map Prod.fst) ∧
        SlotMapDisjoint (m.swapLoan ℓ₁ ℓ₂) (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
        (∀ q, postOldOut.count q ≤ o_t.flatten.count q) ∧
        (∀ q, o_t.flatten.count q ≤ t.allOutKeys.count q) ∧
        (∀ q, o_ext.flatten.count q + postOldOut.count q = o_t.flatten.count q + postNewOut.count q) ∧
        (∀ b ∈ t.bypassReqs, b.DoneAt (m.swapLoan ℓ₁ ℓ₂) ∨
          ∀ k ∈ b.guardKeys, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst)) ∧
      (postConv = true →
        o_ext = o_t ∧ (∀ q, o_t.flatten.count q + postOldOut.count q ≤ t.allOutKeys.count q) ∧
        PostDoneIdem (m.swapLoan ℓ₁ ℓ₂) post postOldOut postNewOut postOverwrite) ∧
      (∀ m₁, ¬ SlotMapHasKeys m₁ postOldOut → PureRelayEq (post m₁) m₁) ∧
      (∀ m₁, (postWrapBypassSig postOldOut postNewOut postOverwrite).DoneAt m₁ → PureRelayEq (post m₁) m₁) ∧
      (∀ m₁ F, SlotMapDisjoint m₁ F →
        SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) →
        (∀ k ∈ F, k ∉ postInternal ++ postOverwrite ++ postNewOut.map Prod.fst) →
        SlotMapHasKeys m₁ postOldOut →
        ∃ m₂, PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
          SlotMapDisjoint m₂ F ∧
          (∀ k ∈ t.guardKeys, (m₂ k).isSome = (m₁ k).isSome) ∧
          PostDoneIdem m₂ post postOldOut postNewOut postOverwrite ∧
          (∀ k ∈ postOverwrite, ∃ q ∈ postNewOut, q.1 = k ∧
            ∃ a : ctx.carrier q.2, m₂ k = some ⟨q.2, a⟩))) := by
  intro sw swK post' ⟨h1, hne, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, hno_coll, h13, h14, h15, hno_done, h16⟩
  obtain ⟨ft, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ t
  have gin_t := BackTree.swapLoan_guardInKeys ctx ℓ₁ ℓ₂ t
  have pop_t := BackTree.swapLoan_postOldOutPairs ctx ℓ₁ ℓ₂ t
  have h_sig : postWrapBypassSig (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK) =
      swapBypassSig ℓ₁ ℓ₂ (postWrapBypassSig postOldOut postNewOut postOverwrite) := by
    cases postOverwrite <;>
      simp [postWrapBypassSig, swapBypassSig, BypassSig.map, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have h_old_fst : (postOldOut.map sw).map Prod.fst = (postOldOut.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have h_new_fst : (postNewOut.map sw).map Prod.fst = (postNewOut.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have h_nt_fst : ((n_t.map sw).flatten.map Prod.fst) = (n_t.flatten.map Prod.fst).map swK := by
    simp [BackKeyTree.flatten_map, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
  have h_w : postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst =
      (postInternal ++ postOverwrite ++ postNewOut.map Prod.fst).map swK := by
    rw [h_new_fst, List.map_append, List.map_append]
  refine ⟨by simpa using h1,
    (fun hno => by
      have hm := hne (by simpa only [ne_eq, List.map_eq_nil_iff] using hno)
      simpa only [ne_eq, List.map_eq_nil_iff] using hm),
    (nodup_map_inj_iff (swapSlotKey_inj ℓ₁ ℓ₂) _).mp (h_old_fst ▸ h2),
    (fun k hk => by
      have hm := h3 (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
      rw [h_old_fst, mem_map_swapK_iff] at hm; simpa [swK, swapSlotKey_involutive] using hm),
    (fun p hp hc => h4 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (by rw [it, gin_t, ← List.map_append]; exact List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp hc => h5 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (h_nt_fst ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp => let ⟨ha, hb, hcw⟩ := h6 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      ⟨fun hc => ha (it ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩),
       fun hfp => by
         have hb' := hb (ft ▸ List.mem_map.mpr ⟨p.1, hfp, rfl⟩)
         rw [aot] at hb'; simp only [List.map_map, Function.comp_def, sw, swapSlotPair, List.mem_map] at hb'
         obtain ⟨q, hq, hqe⟩ := hb'
         exact List.mem_map.mpr ⟨q, hq, swapSlotKey_inj ℓ₁ ℓ₂ hqe⟩,
       fun hempty hc => by
         have hempty' : (postOverwrite.map swK).isEmpty = true := by cases postOverwrite <;> simp at hempty ⊢
         exact hcw hempty' (wt ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩)⟩),
    (fun p hp hc => h7 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      (h_nt_fst ▸ List.mem_map.mpr ⟨p.1, hc, rfl⟩)),
    (fun p hp q hq heq => swapSlotPair_inj ℓ₁ ℓ₂
      (h8 (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (sw q) (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) (congrArg swK heq))),
    (fun k hk p hp heq => by
      have hc := h9 (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩) (sw p) (List.mem_map.mpr ⟨p, hp, rfl⟩) (congrArg swK heq)
      simpa only [aot, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂), sw, swapSlotPair_involutive] using hc),
    (fun q => by
      simpa only [aot, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂), sw, swapSlotPair_involutive] using h11 (sw q)),
    (fun q hq => by
      simpa only [aot, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂), sw, swapSlotPair_involutive]
        using h12 (sw q) (List.mem_map.mpr ⟨q, hq, rfl⟩)),
    (fun p hp q hq hk heq m' ⟨a, hm'⟩ hhas => by
      have h0 := hno_coll (sw p) (pop_t ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        (sw q) (List.mem_map.mpr ⟨q, hq, rfl⟩) (List.mem_map.mpr ⟨p.1, hk, rfl⟩) (congrArg swK heq)
        (m'.swapLoan ℓ₁ ℓ₂) ⟨a, by simpa [sw, swapSlotPair, slotValMap_swapLoan_apply, swapSlotKey_involutive] using hm'⟩
      apply h0
      simpa [SlotMapHasKey, SlotValMap.getTyped?, slotValMap_swapLoan_apply, sw, swapSlotPair, swapSlotKey_involutive] using hhas),
    (fun hc => let ⟨ha, ha2, hb, hcd, hd, hbp⟩ := h13 hc
      ⟨(disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mp (h_old_fst ▸ ha),
       (by cases postOverwrite <;>
         simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
           Bool.false_eq_true, ↓reduceIte] at ha2 ⊢
           · exact (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mp (h_new_fst ▸ ha2)
           · exact fun k hk => by cases hk),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hb (sw q),
       fun q => by
         simpa only [aot, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hcd (sw q),
       fun q => by
         simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hd (sw q),
       fun b hb_mem =>
         (hbp (swapBypassSig ℓ₁ ℓ₂ b) (brt ▸ List.mem_map.mpr ⟨b, hb_mem, rfl⟩)).elim
           (fun hdn => Or.inl ((doneAt_swapLoan_iff ℓ₁ ℓ₂ m b).mp hdn))
           (fun hni => Or.inr fun k hk hc => hni (swK k)
             (by rw [swapBypassSig_guardKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
             (h_w ▸ List.mem_map.mpr ⟨k, hc, rfl⟩))⟩),
    (fun hc => let ⟨ha, hb, hcd⟩ := h14 hc
      ⟨by rw [← BackKeyTree.map_involutive ℓ₁ ℓ₂ o_ext, ha, BackKeyTree.map_involutive],
       fun q => by
         simpa only [aot, BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
           sw, swapSlotPair_involutive] using hb (sw q),
       (postDoneIdem_swapLoan_iff ℓ₁ ℓ₂ m post postOldOut postNewOut postOverwrite).mp hcd⟩),
    (fun m₁ hnh => by
      have hnh' : ¬ SlotMapHasKeys (m₁.swapLoan ℓ₁ ℓ₂) (postOldOut.map sw) := fun h => hnh (by
        have h' := (hasKeys_map_swapP_iff ℓ₁ ℓ₂ (m₁.swapLoan ℓ₁ ℓ₂) postOldOut).mp h
        simpa only [slotValMap_swapLoan_involutive] using h')
      have h0 := (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post (m₁.swapLoan ℓ₁ ℓ₂) (m₁.swapLoan ℓ₁ ℓ₂)).mp (h15 _ hnh')
      simpa only [slotValMap_swapLoan_involutive] using h0),
    (fun m₁ hdn => by
      have hdn' : (postWrapBypassSig (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK)).DoneAt
          (m₁.swapLoan ℓ₁ ℓ₂) := by
        rw [h_sig]
        exact (doneAt_swapLoan_iff ℓ₁ ℓ₂ (m₁.swapLoan ℓ₁ ℓ₂) _).mpr
          (by simpa [slotValMap_swapLoan_involutive] using hdn)
      simpa only [slotValMap_swapLoan_involutive] using
        (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post (m₁.swapLoan ℓ₁ ℓ₂) (m₁.swapLoan ℓ₁ ℓ₂)).mp (hno_done _ hdn')),
    (fun m₁ F hFd hFd2 hni hhas => by
      have hFd1 : SlotMapDisjoint (m₁.swapLoan ℓ₁ ℓ₂) (F.map swK) :=
        (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hFd)
      have hFd21 : SlotMapDisjoint (m₁.swapLoan ℓ₁ ℓ₂)
          (if (postOverwrite.map swK).isEmpty then (postNewOut.map sw).map Prod.fst else []) := by
        cases postOverwrite <;>
          simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hFd2 ⊢
        · rw [h_new_fst]
          exact (disjoint_map_swapK_iff ℓ₁ ℓ₂ (m₁.swapLoan ℓ₁ ℓ₂) (postNewOut.map Prod.fst)).mpr
            (by simpa only [slotValMap_swapLoan_involutive] using hFd2)
        · exact fun k hk => by cases hk
      have hni1 : ∀ k ∈ F.map swK, k ∉ postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst :=
        fun k hk hc => by rw [mem_map_swapK_iff] at hk; rw [h_w, mem_map_swapK_iff] at hc; exact hni _ hk hc
      have hhas1 : SlotMapHasKeys (m₁.swapLoan ℓ₁ ℓ₂) (postOldOut.map sw) :=
        (hasKeys_map_swapP_iff ℓ₁ ℓ₂ _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hhas)
      obtain ⟨m₂, hp', he', hF', hgk', hid', hov'⟩ := h16 _ _ hFd1 hFd21 hni1 hhas1
      have hp'' : PureRelayEq (do let x ← post ((m₁.swapLoan ℓ₁ ℓ₂).swapLoan ℓ₁ ℓ₂); Pure.pure (x.swapLoan ℓ₁ ℓ₂)) m₂ := hp'
      have hp''' := (pureRelayEq_swapLoan_iff ℓ₁ ℓ₂ post (m₁.swapLoan ℓ₁ ℓ₂) m₂).mp hp''
      simp only [slotValMap_swapLoan_involutive] at hp'''
      have he'' := (extendsExcept_swapLoan_iff ℓ₁ ℓ₂ postOverwrite (m₁.swapLoan ℓ₁ ℓ₂) m₂).mp he'
      simp only [slotValMap_swapLoan_involutive] at he''
      refine ⟨m₂.swapLoan ℓ₁ ℓ₂, hp''', he'',
        (disjoint_map_swapK_iff ℓ₁ ℓ₂ _ _).mp hF',
        (fun k hk => by
          have h0 := hgk' (swK k) (gt ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)
          dsimp only [swK] at h0
          rw [slotValMap_swapLoan_apply]; rwa [slotValMap_swapLoan_apply, swapSlotKey_involutive] at h0),
        (postDoneIdem_swapLoan_iff ℓ₁ ℓ₂ m₂ post postOldOut postNewOut postOverwrite).mp hid',
        (fun k hk => by
          obtain ⟨q', hq', hq'k, a, ha⟩ := hov' (swK k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
          rw [List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
          refine ⟨q, hq, swapSlotKey_inj ℓ₁ ℓ₂ hq'k, a, ?_⟩
          rw [slotValMap_swapLoan_apply]; exact ha)⟩)⟩

omit [LLBCBaseGS GF] in
private theorem swapLoan_scopedPreWrap_pure_imp (ℓ₁ ℓ₂ : LLBC.Loan)
    (wrapFn : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx))
    (coercions cs_rem : List (BackSlotKey × SymTy × SymTy)) (t : BackTree ctx GF)
    (n_ext n_t : BackKeyTree)
    (preOf : SlotValMap ctx → SlotValMap ctx) (restoreOf : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx) :
    let sw := swapSlotPair ℓ₁ ℓ₂; let swc := swapCoercion ℓ₁ ℓ₂
    let wrapFn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let x ← wrapFn (m₀.swapLoan ℓ₁ ℓ₂); pure (x.swapLoan ℓ₁ ℓ₂)
    let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ₁ ℓ₂)).swapLoan ℓ₁ ℓ₂
    let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
      fun m₀ m' => (restoreOf (m₀.swapLoan ℓ₁ ℓ₂) (m'.swapLoan ℓ₁ ℓ₂)).swapLoan ℓ₁ ℓ₂
    (((coercions.map swc).map Prod.fst).Nodup ∧
      (∀ c ∈ coercions.map swc, c.2.1 ≠ c.2.2) ∧
      (∀ c ∈ coercions.map swc, c.1 ∉ (t.swapLoan ctx ℓ₁ ℓ₂).internalKeys ++ (t.swapLoan ctx ℓ₁ ℓ₂).writtenKeys ++ (t.swapLoan ctx ℓ₁ ℓ₂).guardKeys) ∧
      (∀ c ∈ coercions.map swc, ∀ q ∈ (t.swapLoan ctx ℓ₁ ℓ₂).allOutKeys, c.1 ≠ q.1) ∧
      (∀ b ∈ (t.swapLoan ctx ℓ₁ ℓ₂).bypassReqs, ∀ k ∈ b.doneKeys, k ∉ (coercions.map swc).map Prod.fst) ∧
      (∀ c ∈ cs_rem.map swc, c ∈ coercions.map swc ∧ (c.1, c.2.2) ∈ (n_t.map sw).flatten) ∧
      (∀ c ∈ coercions.map swc, (c.1, c.2.2) ∈ (n_t.map sw).flatten → c ∈ cs_rem.map swc) ∧
      ((cs_rem.map swc).map Prod.fst).Nodup ∧
      (∀ c ∈ coercions.map swc, ∀ p ∈ (n_t.map sw).flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
      (∀ c ∈ coercions.map swc, (n_t.map sw).flatten.count (c.1, c.2.2) ≤ 1) ∧
      (∀ q, (n_ext.map sw).flatten.count q + ((cs_rem.map swc).map fun c => (c.1, c.2.2)).count q =
            (n_t.map sw).flatten.count q + ((cs_rem.map swc).map fun c => (c.1, c.2.1)).count q) ∧
      (∀ m₀, wrapFn' m₀ = (do let m' ← (t.swapLoan ctx ℓ₁ ℓ₂).fn (preOf' m₀); pure (restoreOf' m₀ m'))) ∧
      (∀ m₀ k, k ∉ (coercions.map swc).map Prod.fst → preOf' m₀ k = m₀ k) ∧
      (∀ m₀, ∀ c ∈ coercions.map swc, preOf' m₀ c.1 = none ↔ m₀ c.1 = none) ∧
      (∀ m₀ m', SlotMapExtends (preOf' m₀) m' → (∀ c ∈ coercions.map swc, m' c.1 = preOf' m₀ c.1) →
        (∀ k, k ∉ (coercions.map swc).map Prod.fst → restoreOf' m₀ m' k = m' k) ∧
        (∀ c ∈ coercions.map swc, restoreOf' m₀ m' c.1 = m₀ c.1))) →
    ((coercions.map Prod.fst).Nodup ∧
      (∀ c ∈ coercions, c.2.1 ≠ c.2.2) ∧
      (∀ c ∈ coercions, c.1 ∉ t.internalKeys ++ t.writtenKeys ++ t.guardKeys) ∧
      (∀ c ∈ coercions, ∀ q ∈ t.allOutKeys, c.1 ≠ q.1) ∧
      (∀ b ∈ t.bypassReqs, ∀ k ∈ b.doneKeys, k ∉ coercions.map Prod.fst) ∧
      (∀ c ∈ cs_rem, c ∈ coercions ∧ (c.1, c.2.2) ∈ n_t.flatten) ∧
      (∀ c ∈ coercions, (c.1, c.2.2) ∈ n_t.flatten → c ∈ cs_rem) ∧
      (cs_rem.map Prod.fst).Nodup ∧
      (∀ c ∈ coercions, ∀ p ∈ n_t.flatten, p.1 = c.1 → p = (c.1, c.2.2)) ∧
      (∀ c ∈ coercions, n_t.flatten.count (c.1, c.2.2) ≤ 1) ∧
      (∀ q, n_ext.flatten.count q + (cs_rem.map fun c => (c.1, c.2.2)).count q =
            n_t.flatten.count q + (cs_rem.map fun c => (c.1, c.2.1)).count q) ∧
      (∀ m₀, wrapFn m₀ = (do let m' ← t.fn (preOf m₀); pure (restoreOf m₀ m'))) ∧
      (∀ m₀ k, k ∉ coercions.map Prod.fst → preOf m₀ k = m₀ k) ∧
      (∀ m₀, ∀ c ∈ coercions, preOf m₀ c.1 = none ↔ m₀ c.1 = none) ∧
      (∀ m₀ m', SlotMapExtends (preOf m₀) m' → (∀ c ∈ coercions, m' c.1 = preOf m₀ c.1) →
        (∀ k, k ∉ coercions.map Prod.fst → restoreOf m₀ m' k = m' k) ∧
        (∀ c ∈ coercions, restoreOf m₀ m' c.1 = m₀ c.1))) := by
  intro sw swc wrapFn' preOf' restoreOf' ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩
  let swK := swapSlotKey ℓ₁ ℓ₂
  obtain ⟨_, gt, it, wt, _, _, brt, _, aot, _, _⟩ := BackTree.swapLoan_props ctx ℓ₁ ℓ₂ t
  have hc_fst : (coercions.map swc).map Prod.fst = (coercions.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, swc, swK, swapCoercion]
  have hcr_fst : (cs_rem.map swc).map Prod.fst = (cs_rem.map Prod.fst).map swK := by
    simp [List.map_map, Function.comp_def, swc, swK, swapCoercion]
  have hm1 : ((cs_rem.map swc).map fun c => (c.1, c.2.2)) = (cs_rem.map fun c => (c.1, c.2.2)).map sw := by
    simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
  have hm2 : ((cs_rem.map swc).map fun c => (c.1, c.2.1)) = (cs_rem.map fun c => (c.1, c.2.1)).map sw := by
    simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
  refine ⟨(nodup_map_inj_iff (swapSlotKey_inj ℓ₁ ℓ₂) _).mp (hc_fst ▸ h1),
    fun c hc => h1ne (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩),
    fun c hc hc_mem => h2 (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      (by rw [it, wt, gt, ← List.map_append, ← List.map_append]; exact List.mem_map.mpr ⟨c.1, hc_mem, rfl⟩),
    fun c hc q hq heq => h3 (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩) (sw q)
      (aot ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) (congrArg swK heq),
    fun b hb k hk hc => hbp (swapBypassSig ℓ₁ ℓ₂ b) (brt ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
      (swK k) (by rw [swapBypassSig_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
      (hc_fst ▸ List.mem_map.mpr ⟨k, hc, rfl⟩),
    fun c hc => by
      obtain ⟨ha, hb⟩ := h3a (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rw [mem_map_swapC_iff] at ha; rw [BackKeyTree.flatten_map, mem_map_swapP_iff] at hb
      simp only [swc, swapCoercion, swapSlotPair, swapSlotKey_involutive] at ha hb
      exact ⟨ha, hb⟩,
    fun c hc hm => by
      have hm' := h3b (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        (by rw [BackKeyTree.flatten_map]; exact List.mem_map.mpr ⟨(c.1, c.2.2), hm, rfl⟩)
      rw [mem_map_swapC_iff] at hm'; simpa [swc, swapCoercion_involutive] using hm',
    (nodup_map_inj_iff (swapSlotKey_inj ℓ₁ ℓ₂) _).mp (hcr_fst ▸ h3c),
    fun c hc p hp heq => swapSlotPair_inj ℓ₁ ℓ₂
      (h3d (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩) (sw p) (BackKeyTree.flatten_map sw n_t ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        (congrArg swK heq)),
    fun c hc => by
      simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
        swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive, swapSlotPair_involutive] using
        h3e (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩),
    fun q => by
      have h4q := h4 (sw q); rw [hm1, hm2] at h4q
      simpa only [BackKeyTree.flatten_map, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ₁ ℓ₂),
        sw, swapSlotPair_involutive] using h4q,
    fun m₀ => by
      have hfn := h5 (m₀.swapLoan ℓ₁ ℓ₂); rw [BackTree.swapLoan_fn] at hfn
      have hfn' : (do let x ← wrapFn m₀; Pure.pure (x.swapLoan ℓ₁ ℓ₂)) =
          (do let x ← t.fn (preOf m₀); Pure.pure ((restoreOf m₀ x).swapLoan ℓ₁ ℓ₂)) := by
        simpa only [wrapFn', preOf', restoreOf', slotValMap_swapLoan_involutive, bind_assoc, pure_bind] using hfn
      have hfn'' := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (y.swapLoan ℓ₁ ℓ₂)) hfn'
      simp only [bind_assoc, pure_bind, slotValMap_swapLoan_involutive, bind_pure] at hfn''
      exact hfn'',
    fun m₀ k hk => by
      have hnot_m : swK k ∉ (coercions.map swc).map Prod.fst := fun hc => by
        rw [hc_fst, mem_map_swapK_iff] at hc; apply hk; simpa only [swK, swapSlotKey_involutive] using hc
      have h1' := h6 (m₀.swapLoan ℓ₁ ℓ₂) (swK k) hnot_m
      simpa only [preOf', slotValMap_swapLoan_apply, swK, swapSlotKey_involutive, slotValMap_swapLoan_involutive] using h1',
    fun m₀ c hc => by
      have h1' := h7 (m₀.swapLoan ℓ₁ ℓ₂) (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      simpa [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive,
        slotValMap_swapLoan_involutive] using h1',
    fun m₀ m' hext hm' => by
      have hext1 : SlotMapExtends (preOf' (m₀.swapLoan ℓ₁ ℓ₂)) (m'.swapLoan ℓ₁ ℓ₂) :=
        (extends_swapLoan_iff ℓ₁ ℓ₂ _ _).mp (by simpa [preOf', slotValMap_swapLoan_involutive] using hext)
      have hm'1 : ∀ c ∈ coercions.map swc, (m'.swapLoan ℓ₁ ℓ₂) c.1 = preOf' (m₀.swapLoan ℓ₁ ℓ₂) c.1 := fun c hc => by
        rw [mem_map_swapC_iff] at hc
        simpa [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
          using hm' (swc c) hc
      obtain ⟨ha, hb⟩ := h8 (m₀.swapLoan ℓ₁ ℓ₂) (m'.swapLoan ℓ₁ ℓ₂) hext1 hm'1
      refine ⟨fun k hk => ?_, fun c hc => ?_⟩
      · have hnot_m : swK k ∉ (coercions.map swc).map Prod.fst := fun hmem => by
          rw [hc_fst, mem_map_swapK_iff] at hmem; apply hk; simpa only [swK, swapSlotKey_involutive] using hmem
        have ha' := ha (swK k) hnot_m
        simpa only [restoreOf', slotValMap_swapLoan_apply, swK, swapSlotKey_involutive, slotValMap_swapLoan_involutive] using ha'
      · have hb' := hb (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
        simpa [restoreOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive] using hb'⟩

end LeafAndPureTransport

variable {krate : Crate} {fd : FunDecl}
  (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
  (bridge : HiCarrierBridge env ctx) (MSpecs : LLBCThreadId → MagicSpecs GF Eff)

/-- Bidirectional loan-swap transport on `BackTreeRun` across all 7 `BackTree` constructors. -/
theorem BackTreeRun_swapLoan_iff
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (t : BackTree ctx GF) (hfresh : ℓ_new ∉ t.usedLoans) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    ∀ (m : SlotValMap ctx) (need unemOut : BackKeyTree) (done : Bool),
      BackTreeRun env ctx bridge L' γt slotRes' MSpecs m (t.swapLoan ctx ℓ_new ℓ_old) need unemOut done ⊣⊢@{IProp GF}
        BackTreeRun env ctx bridge L γt slotRes MSpecs (m.swapLoan ℓ_new ℓ_old) t
          (need.map (swapSlotPair ℓ_new ℓ_old)) (unemOut.map (swapSlotPair ℓ_new ℓ_old)) done := by
  intro slotRes'
  let swK := swapSlotKey ℓ_new ℓ_old
  let sw := swapSlotPair ℓ_new ℓ_old
  let swc := swapCoercion ℓ_new ℓ_old
  induction t with
  | leaf u =>
    have hfr_in : ∀ p ∈ u.inKeys, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_filterMap]
                 exact ⟨.loan ℓ_new, List.mem_append_left _ (List.mem_append_left _
                   (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, hc⟩))), rfl⟩)
    have hfr_out : ∀ p ∈ u.outKeys, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_filterMap]
                 exact ⟨.loan ℓ_new, List.mem_append_left _ (List.mem_append_left _
                   (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, hc⟩))), rfl⟩)
    intro m need unemOut done
    have hneed_iff : need = .leaf (u.inKeys.map sw) ↔ need.map sw = .leaf u.inKeys :=
      ⟨by rintro rfl; simp [BackKeyTree.map, List.map_map, Function.comp_def, sw, swapSlotPair_involutive],
       fun hm => by rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hm]; rfl⟩
    have huo_iff : unemOut = .leaf (u.outKeys.map sw) ↔ unemOut.map sw = .leaf u.outKeys :=
      ⟨by rintro rfl; simp [BackKeyTree.map, List.map_map, Function.comp_def, sw, swapSlotPair_involutive],
       fun hm => by rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, hm]; rfl⟩
    have hidem_iff :
        (∀ m₀, SlotMapAllFired m₀ (u.firedSet.map swK) →
          PureRelayEq (do let x ← u.fn (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) m₀) ↔
        (∀ m₀, SlotMapAllFired m₀ u.firedSet → PureRelayEq (u.fn m₀) m₀) :=
      ⟨fun h m₀ hm₀ => by
         have hm1 : SlotMapAllFired (m₀.swapLoan ℓ_new ℓ_old) (u.firedSet.map swK) :=
           (allFired_map_swapK_iff ℓ_new ℓ_old _ _).mpr (by simpa [slotValMap_swapLoan_involutive] using hm₀)
         have h1 := (pureRelayEq_swapLoan_iff ℓ_new ℓ_old u.fn (m₀.swapLoan ℓ_new ℓ_old)
           (m₀.swapLoan ℓ_new ℓ_old)).mp (h _ hm1)
         simpa only [slotValMap_swapLoan_involutive] using h1,
       fun h m₀ hm₀ => (pureRelayEq_swapLoan_iff ℓ_new ℓ_old u.fn m₀ m₀).mpr
         (h _ ((allFired_map_swapK_iff ℓ_new ℓ_old _ _).mp hm₀))⟩
    cases done
    · unfold BackTreeRun BackTree.swapLoan
      refine BI.sep_congr (BI.pure_congr (and_congr hneed_iff (and_congr huo_iff (disjoint_map_swapK_iff _ _ _ _))))
        (BI.sep_congr .rfl ?_)
      exact ⟨LeafReadySpec_swapLoan_bwd env ctx bridge MSpecs γt hL_new hL_ne u hfr_in hfr_out,
             LeafReadySpec_swapLoan_fwd env ctx bridge MSpecs γt hL_new hL_ne u hfr_in hfr_out⟩
    · unfold BackTreeRun LeafFiredState BackTree.swapLoan
      have hn_nil : need.flatten = [] ↔ (need.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      exact BI.sep_congr (BI.pure_congr (by simp only [hn_nil, ho_nil, sw]))
        (BI.sep_congr (BI.pure_congr (and_congr (allFired_map_swapK_iff _ _ _ _) hidem_iff)) .rfl)
  | compose t₁ t₂ ih₁ ih₂ =>
    have hf1 : ℓ_new ∉ t₁.usedLoans := fun h => hfresh (List.mem_append_left _ h)
    have hf2 : ℓ_new ∉ t₂.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    intro m need unemOut done
    have hg21 := swapLoan_guard_none_written_iff ctx ℓ_new ℓ_old m t₂ t₁
    have hg12 := swapLoan_guard_none_written_iff ctx ℓ_new ℓ_old m t₁ t₂
    have hb21 := swapLoan_bypass_ready_or_written_iff ctx ℓ_new ℓ_old m t₂ t₁
    have hb12 := swapLoan_bypass_ready_or_written_iff ctx ℓ_new ℓ_old m t₁ t₂
    unfold BackTreeRun BackTree.swapLoan; constructor
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hd, h1, h2, h3, h4⟩, H1, H2⟩
      iexists (n₁.map sw), (n₂.map sw), (o₁.map sw), (o₂.map sw), d₁, d₂
      isplitr; · ipureintro; exact ⟨rfl, rfl, hd, hg21.mp h1, hg12.mp h2, hb21.mp h3, hb12.mp h4⟩
      isplitl [H1]; · iapply (ih₁ hf1 m n₁ o₁ d₁).1; iexact H1
      · iapply (ih₂ hf2 m n₂ o₂ d₂).1; iexact H2
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h1, h2, h3, h4⟩, H1, H2⟩
      iexists (n₁.map sw), (n₂.map sw), (o₁.map sw), (o₂.map sw), d₁, d₂
      isplitr
      · ipureintro
        refine ⟨?_, ?_, hd, hg21.mpr h1, hg12.mpr h2, hb21.mpr h3, hb12.mpr h4⟩
        · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hn]; rfl
        · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, ho]; rfl
      isplitl [H1]; · iapply (ih₁ hf1 m (n₁.map sw) (o₁.map sw) d₁).2; irevert H1; simp only [sw, BackKeyTree.map_involutive]; iintro H1; iexact H1
      · iapply (ih₂ hf2 m (n₂.map sw) (o₂.map sw) d₂).2; irevert H2; simp only [sw, BackKeyTree.map_involutive]; iintro H2; iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    have hf1 : ℓ_new ∉ t₁.usedLoans := fun h => hfresh (List.mem_append_left _ h)
    have hf2 : ℓ_new ∉ t₂.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    obtain ⟨_, _, i1, _, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t₁
    obtain ⟨_, _, _, _, _, _, _, _, o2, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t₂
    intro m need unemOut done
    have hg21 := swapLoan_guard_none_written_iff ctx ℓ_new ℓ_old m t₂ t₁
    have hg12 := swapLoan_guard_none_written_iff ctx ℓ_new ℓ_old m t₁ t₂
    have hb21 := swapLoan_bypass_ready_or_written_iff ctx ℓ_new ℓ_old m t₂ t₁
    have hb12 := swapLoan_bypass_ready_or_written_iff ctx ℓ_new ℓ_old m t₁ t₂
    have hio : (∀ k ∈ (t₁.swapLoan ctx ℓ_new ℓ_old).internalKeys,
          k ∉ (t₂.swapLoan ctx ℓ_new ℓ_old).allOutKeys.map Prod.fst) ↔
        (∀ k ∈ t₁.internalKeys, k ∉ t₂.allOutKeys.map Prod.fst) := by
      rw [i1, o2]; constructor
      · intro h k hk hc; rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩
        exact h _ (List.mem_map.mpr ⟨q.1, hk, rfl⟩) (List.mem_map.mpr ⟨sw q, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
      · intro h k hk hc; rw [mem_map_swapK_iff] at hk; rw [List.mem_map] at hc; rcases hc with ⟨q, hq, rfl⟩
        rw [mem_map_swapP_iff] at hq; exact h _ hk (List.mem_map.mpr ⟨sw q, hq, rfl⟩)
    unfold BackTreeRun BackTree.swapLoan; constructor
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨rfl, rfl, hd, h1, h2, h3, h4, h5, h6⟩, H1, H2⟩
      iexists (n₁.map sw), (n₂.map sw), (o₁.map sw), (o₂.map sw), d₁, d₂
      isplitr
      · ipureintro
        refine ⟨rfl, rfl, hd, hg21.mp h1, hg12.mp h2, hb21.mp h3, hb12.mp h4, (fun p hp q hq heq => ?_), hio.mp h6⟩
        rw [BackKeyTree.flatten_map, List.mem_map] at hp; rcases hp with ⟨a, ha, rfl⟩
        have heq' : a.1 = (sw q).1 := by simpa only [sw, swK, swapSlotPair, swapSlotKey_involutive] using congrArg swK heq
        exact h5 a ha (sw q) (o2 ▸ List.mem_map.mpr ⟨q, hq, rfl⟩) heq'
      isplitl [H1]; · iapply (ih₁ hf1 m n₁ o₁ d₁).1; iexact H1
      · iapply (ih₂ hf2 m n₂ o₂ d₂).1; iexact H2
    · iintro ⟨%n₁, %n₂, %o₁, %o₂, %d₁, %d₂, %⟨hn, ho, hd, h1, h2, h3, h4, h5, h6⟩, H1, H2⟩
      iexists (n₁.map sw), (n₂.map sw), (o₁.map sw), (o₂.map sw), d₁, d₂
      isplitr
      · ipureintro
        refine ⟨?_, ?_, hd, hg21.mpr h1, hg12.mpr h2, hb21.mpr h3, hb12.mpr h4, (fun p hp q hq heq => ?_), hio.mpr h6⟩
        · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hn]; rfl
        · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, ho]; rfl
        · rw [BackKeyTree.flatten_map, List.mem_map] at hp; rw [o2, List.mem_map] at hq
          rcases hp with ⟨a, ha, rfl⟩; rcases hq with ⟨b, hb, rfl⟩
          exact h5 a ha b hb (swapSlotKey_inj ℓ_new ℓ_old (by simpa [sw, swapSlotPair] using heq))
      isplitl [H1]; · iapply (ih₁ hf1 m (n₁.map sw) (o₁.map sw) d₁).2; irevert H1; simp only [sw, BackKeyTree.map_involutive]; iintro H1; iexact H1
      · iapply (ih₂ hf2 m (n₂.map sw) (o₂.map sw) d₂).2; irevert H2; simp only [sw, BackKeyTree.map_involutive]; iintro H2; iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_new : ∀ p ∈ preNewIn, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩), rfl⟩)
    have hfr_old : ∀ p ∈ preOldIn, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩)), rfl⟩)
    let pre' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← pre (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    intro m need unemOut done
    cases done
    · have hconv_iff : ∀ preConv : Bool,
          (if preConv then iprop(emp) else
            □ iprop(∀ (m₀ m' : SlotValMap ctx),
              ⌜PureRelayEq (pre' m₀) m' ∧ SlotMapExtends m₀ m' ∧
                SlotMapDisjoint m₀ (preFired.map swK) ∧ SlotMapHasKeys m₀ (preNewIn.map sw)⌝ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (preNewIn.map sw) m₀ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (preOldIn.map sw) m')) ⊣⊢@{IProp GF}
          (if preConv then iprop(emp) else
            □ iprop(∀ (m₀ m' : SlotValMap ctx),
              ⌜PureRelayEq (pre m₀) m' ∧ SlotMapExtends m₀ m' ∧
                SlotMapDisjoint m₀ preFired ∧ SlotMapHasKeys m₀ preNewIn⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes preNewIn m₀ -∗
              WireSlotBag env ctx bridge L γt slotRes preOldIn m')) := by
        intro preConv; cases preConv
        · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
          · iintro #Hc; imodintro; iintro %m₀ %m' %⟨hp, he, hdisj, hh⟩ Hin
            irevert Hin; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old m₀]; iintro Hin
            ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
              (m₀.swapLoan ℓ_new ℓ_old) preNewIn hfr_new).1 $$ Hin
            ihave Hout' := Hc $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) [] Hin'
            · ipureintro
              have hp''' : PureRelayEq (pre' (m₀.swapLoan ℓ_new ℓ_old)) (m'.swapLoan ℓ_new ℓ_old) := by
                dsimp only [pre']; rw [slotValMap_swapLoan_involutive, hp, LawfulMonad.pure_bind]; rfl
              have hdisj' : SlotMapDisjoint (m₀.swapLoan ℓ_new ℓ_old) (preFired.map swK) :=
                (disjoint_map_swapK_iff ℓ_new ℓ_old (m₀.swapLoan ℓ_new ℓ_old) preFired).mpr
                  (by simpa only [slotValMap_swapLoan_involutive] using hdisj)
              have hh' : SlotMapHasKeys (m₀.swapLoan ℓ_new ℓ_old) (preNewIn.map sw) :=
                (hasKeys_map_swapP_iff ℓ_new ℓ_old (m₀.swapLoan ℓ_new ℓ_old) preNewIn).mpr
                  (by simpa only [slotValMap_swapLoan_involutive] using hh)
              exact ⟨hp''', (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp he, hdisj', hh'⟩
            ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
              (m'.swapLoan ℓ_new ℓ_old) preOldIn hfr_old).2 $$ Hout'
            irevert Hout''; rw [slotValMap_swapLoan_involutive]; iintro Hout''; iexact Hout''
          · iintro #Hc; imodintro; iintro %m₀ %m' %⟨hp, he, hdisj, hh⟩ Hin
            ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₀ preNewIn hfr_new).2 $$ Hin
            ihave Hout' := Hc $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) [] Hin'
            · ipureintro; exact ⟨(pureRelayEq_swapLoan_iff ℓ_new ℓ_old pre _ _).mp hp,
                (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp he,
                (disjoint_map_swapK_iff ℓ_new ℓ_old _ _).mp hdisj,
                (hasKeys_map_swapP_iff ℓ_new ℓ_old _ _).mp hh⟩
            iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m' preOldIn hfr_old).1; iexact Hout'
        · simp only [↓reduceIte]; exact .rfl
      unfold BackTreeRun BackTree.swapLoan; constructor
      · iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨rfl, rfl, hp_rest⟩, Hconv, Ht⟩
        iexists preConv, (n_ext.map sw), (n_t.map sw), (o_t.map sw), d_t
        isplitr
        · ipureintro; exact ⟨rfl, rfl, swapLoan_preWrap_pure_imp ctx ℓ_new ℓ_old pre preNewIn preOldIn
            preFired preInternal t m preConv (n_ext.map sw) (n_t.map sw)
            (by simpa only [sw, BackKeyTree.map_involutive] using hp_rest)⟩
        isplitl [Hconv]; · iapply (hconv_iff preConv).1; iexact Hconv
        · iapply (ih hf_t m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%preConv, %n_ext, %n_t, %o_t, %d_t, %⟨hn, ho, hp_rest⟩, Hconv, Ht⟩
        iexists preConv, (n_ext.map sw), (n_t.map sw), (o_t.map sw), d_t
        have hback := swapLoan_preWrap_pure_imp ctx ℓ_new ℓ_old
          pre' (preNewIn.map sw) (preOldIn.map sw) (preFired.map swK) (preInternal.map swK)
          (t.swapLoan ctx ℓ_new ℓ_old) (m.swapLoan ℓ_new ℓ_old) preConv (n_ext.map sw) (n_t.map sw)
        have hclean : ∀ m₀ : SlotValMap ctx,
            (do let x ← pre' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = pre m₀ := fun m₀ => by
          simp [pre', slotValMap_swapLoan_involutive]
        have hrest := hback (by
          simpa only [List.map_map, Function.comp_def, sw, swK, swapSlotPair_involutive, swapSlotKey_involutive,
            List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive,
            slotValMap_swapLoan_involutive, hclean] using hp_rest)
        simp only [slotValMap_swapLoan_involutive] at hrest
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest⟩
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hn]; rfl
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, ho]; rfl
        isplitl [Hconv]; · iapply (hconv_iff preConv).2; iexact Hconv
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) d_t).2; irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
    · unfold BackTreeRun BackTree.swapLoan
      have hn_nil : need.flatten = [] ↔ (need.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have hidem_iff :
          (∀ m_ext, SlotMapAllFired m_ext (preFired.map swK) → PureRelayEq (pre' m_ext) m_ext) ↔
          (∀ m_ext, SlotMapAllFired m_ext preFired → PureRelayEq (pre m_ext) m_ext) := by
        constructor
        · intro h m_ext hm
          have hm' := (allFired_map_swapK_iff ℓ_new ℓ_old (m_ext.swapLoan ℓ_new ℓ_old) preFired).mpr
            (by simpa [slotValMap_swapLoan_involutive] using hm)
          simpa only [slotValMap_swapLoan_involutive] using
            (pureRelayEq_swapLoan_iff ℓ_new ℓ_old pre (m_ext.swapLoan ℓ_new ℓ_old) (m_ext.swapLoan ℓ_new ℓ_old)).mp (h _ hm')
        · intro h m_ext hm
          exact (pureRelayEq_swapLoan_iff ℓ_new ℓ_old pre m_ext m_ext).mpr
            (h _ ((allFired_map_swapK_iff ℓ_new ℓ_old m_ext preFired).mp hm))
      constructor
      · iintro ⟨%n_t, %o_t, %⟨hn, hne_n, hni_eq, ho, hall, hid⟩, Ht⟩
        iexists (n_t.map sw), (o_t.map sw)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun n_e n_i he => by
              cases need with
              | preWrap c a b => cases c <;> simp [BackKeyTree.map] at he; exact hne_n a b rfl
              | _ => simp [BackKeyTree.map] at he),
            (fun n_e n_i he => by
              cases need with
              | preWrap c a b => simp [BackKeyTree.map] at he; rcases he with ⟨rfl, _, rfl⟩; rw [hni_eq a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho, (allFired_map_swapK_iff ℓ_new ℓ_old m preFired).mp hall, hidem_iff.mp hid⟩
        · iapply (ih hf_t m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %⟨hn, hne_n, hni_eq, ho, hall, hid⟩, Ht⟩
        iexists (n_t.map sw), (o_t.map sw)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using hn),
            (fun n_e n_i he => hne_n (n_e.map sw) (n_i.map sw) (by rw [he]; rfl)),
            (fun n_e n_i he => by
              have hni := hni_eq (n_e.map sw) (n_i.map sw) (by rw [he]; rfl)
              rw [← BackKeyTree.map_involutive ℓ_new ℓ_old n_i, hni]),
            ho_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using ho),
            (allFired_map_swapK_iff ℓ_new ℓ_old m preFired).mpr hall, hidem_iff.mpr hid⟩
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) true).2; irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_old : ∀ p ∈ postOldOut, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩)), rfl⟩)
    have hfr_new : ∀ p ∈ postNewOut, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩), rfl⟩)
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← post (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    intro m need unemOut done
    cases done
    · have hconv_iff : ∀ postConv : Bool,
          (if postConv then iprop(emp) else
            □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
              ⌜PureRelayEq (post' m₁) m₂ ∧ SlotMapExtendsExcept (postOverwrite.map swK) m₁ m₂ ∧
                SlotMapDisjoint m₁ (if (postOverwrite.map swK).isEmpty then (postNewOut.map sw).map Prod.fst else []) ∧
                SlotMapHasKeys m₁ (postOldOut.map sw)⌝ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (postOldOut.map sw) m₁ -∗
              WireSlotBag env ctx bridge L' γt slotRes' (postNewOut.map sw) m₂)) ⊣⊢@{IProp GF}
          (if postConv then iprop(emp) else
            □ iprop(∀ (m₁ m₂ : SlotValMap ctx),
              ⌜PureRelayEq (post m₁) m₂ ∧ SlotMapExtendsExcept postOverwrite m₁ m₂ ∧
                SlotMapDisjoint m₁ (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) ∧
                SlotMapHasKeys m₁ postOldOut⌝ -∗
              WireSlotBag env ctx bridge L γt slotRes postOldOut m₁ -∗
              WireSlotBag env ctx bridge L γt slotRes postNewOut m₂)) := by
        intro postConv; cases postConv
        · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
          · iintro #Hc; imodintro; iintro %m₁ %m₂ %⟨hp, he, hdisj, hh⟩ Hin
            irevert Hin; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old m₁]; iintro Hin
            ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
              (m₁.swapLoan ℓ_new ℓ_old) postOldOut hfr_old).1 $$ Hin
            ihave Hout' := Hc $$ %(m₁.swapLoan ℓ_new ℓ_old) %(m₂.swapLoan ℓ_new ℓ_old) [] Hin'
            · ipureintro
              have hp''' : PureRelayEq (post' (m₁.swapLoan ℓ_new ℓ_old)) (m₂.swapLoan ℓ_new ℓ_old) := by
                dsimp only [post']; rw [slotValMap_swapLoan_involutive, hp, LawfulMonad.pure_bind]; rfl
              have he' : SlotMapExtendsExcept (postOverwrite.map swK)
                  (m₁.swapLoan ℓ_new ℓ_old) (m₂.swapLoan ℓ_new ℓ_old) :=
                (extendsExcept_swapLoan_iff ℓ_new ℓ_old postOverwrite
                  (m₁.swapLoan ℓ_new ℓ_old) (m₂.swapLoan ℓ_new ℓ_old)).mpr
                  (by simpa only [slotValMap_swapLoan_involutive] using he)
              have hdisj' : SlotMapDisjoint (m₁.swapLoan ℓ_new ℓ_old)
                  (if (postOverwrite.map swK).isEmpty then (postNewOut.map sw).map Prod.fst else []) := by
                have h_new_fst : (postNewOut.map sw).map Prod.fst = (postNewOut.map Prod.fst).map swK := by
                  simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
                cases postOverwrite <;>
                  simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
                · rw [h_new_fst]
                  exact (disjoint_map_swapK_iff ℓ_new ℓ_old (m₁.swapLoan ℓ_new ℓ_old) (postNewOut.map Prod.fst)).mpr
                    (by simpa only [slotValMap_swapLoan_involutive] using hdisj)
                · exact fun k hk => by cases hk
              have hh' : SlotMapHasKeys (m₁.swapLoan ℓ_new ℓ_old) (postOldOut.map sw) :=
                (hasKeys_map_swapP_iff ℓ_new ℓ_old (m₁.swapLoan ℓ_new ℓ_old) postOldOut).mpr
                  (by simpa only [slotValMap_swapLoan_involutive] using hh)
              exact ⟨hp''', he', hdisj', hh'⟩
            ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
              (m₂.swapLoan ℓ_new ℓ_old) postNewOut hfr_new).2 $$ Hout'
            irevert Hout''; rw [slotValMap_swapLoan_involutive]; iintro Hout''; iexact Hout''
          · iintro #Hc; imodintro; iintro %m₁ %m₂ %⟨hp, he, hdisj, hh⟩ Hin
            ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₁ postOldOut hfr_old).2 $$ Hin
            ihave Hout' := Hc $$ %(m₁.swapLoan ℓ_new ℓ_old) %(m₂.swapLoan ℓ_new ℓ_old) [] Hin'
            · ipureintro
              have hdisj' : SlotMapDisjoint (m₁.swapLoan ℓ_new ℓ_old)
                  (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) := by
                have h_new_fst : (postNewOut.map sw).map Prod.fst = (postNewOut.map Prod.fst).map swK := by
                  simp [List.map_map, Function.comp_def, sw, swK, swapSlotPair]
                cases postOverwrite <;>
                  simp only [List.map_nil, List.isEmpty_nil, List.map_cons, List.isEmpty_cons,
                    Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
                · exact (disjoint_map_swapK_iff ℓ_new ℓ_old _ _).mp (h_new_fst ▸ hdisj)
                · exact fun k hk => by cases hk
              exact ⟨(pureRelayEq_swapLoan_iff ℓ_new ℓ_old post _ _).mp hp,
                (extendsExcept_swapLoan_iff ℓ_new ℓ_old _ _ _).mp he,
                hdisj',
                (hasKeys_map_swapP_iff ℓ_new ℓ_old _ _).mp hh⟩
            iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₂ postNewOut hfr_new).1; iexact Hout'
        · simp only [↓reduceIte]; exact .rfl
      unfold BackTreeRun BackTree.swapLoan; constructor
      · iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨rfl, rfl, hp_rest⟩, Hconv, Ht⟩
        iexists postConv, (n_t.map sw), (o_ext.map sw), (o_t.map sw), d_t
        isplitr
        · ipureintro; exact ⟨rfl, rfl, swapLoan_postWrap_pure_imp ctx ℓ_new ℓ_old t post postOldOut postNewOut
            postOverwrite postInternal m postConv (n_t.map sw) (o_ext.map sw) (o_t.map sw)
            (by simpa only [sw, BackKeyTree.map_involutive] using hp_rest)⟩
        isplitl [Hconv]; · iapply (hconv_iff postConv).1; iexact Hconv
        · iapply (ih hf_t m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%postConv, %n_t, %o_ext, %o_t, %d_t, %⟨hn, ho, hp_rest⟩, Hconv, Ht⟩
        iexists postConv, (n_t.map sw), (o_ext.map sw), (o_t.map sw), d_t
        have hback := swapLoan_postWrap_pure_imp ctx ℓ_new ℓ_old
          (t.swapLoan ctx ℓ_new ℓ_old) post' (postOldOut.map sw) (postNewOut.map sw)
          (postOverwrite.map swK) (postInternal.map swK) (m.swapLoan ℓ_new ℓ_old)
          postConv (n_t.map sw) (o_ext.map sw) (o_t.map sw)
        have hclean : ∀ m₀ : SlotValMap ctx,
            (do let x ← post' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = post m₀ := fun m₀ => by
          simp [post', slotValMap_swapLoan_involutive]
        have hrest := hback (by
          simpa only [List.map_map, Function.comp_def, sw, swK, swapSlotPair_involutive, swapSlotKey_involutive,
            List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive,
            slotValMap_swapLoan_involutive, hclean] using hp_rest)
        simp only [slotValMap_swapLoan_involutive] at hrest
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest⟩
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hn]; rfl
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, ho]; rfl
        isplitl [Hconv]; · iapply (hconv_iff postConv).2; iexact Hconv
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) d_t).2; irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
    · unfold BackTreeRun BackTree.swapLoan
      have hn_nil : need.flatten = [] ↔ (need.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have hidem_iff := postDoneIdem_swapLoan_iff ℓ_new ℓ_old m post postOldOut postNewOut postOverwrite
      constructor
      · iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hid⟩, Ht⟩
        iexists (n_t.map sw), (o_t.map sw)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun c n_e n_i he => by
              cases need with
              | postWrap c' a b => simp [BackKeyTree.map] at he; rcases he with ⟨_, _, rfl⟩; rw [hni_eq c' a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho, hidem_iff.mp hid⟩
        · iapply (ih hf_t m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %⟨hn, hni_eq, ho, hid⟩, Ht⟩
        iexists (n_t.map sw), (o_t.map sw)
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using hn),
            (fun c n_e n_i he => by
              have hni := hni_eq c (n_e.map sw) (n_i.map sw) (by rw [he]; rfl)
              rw [← BackKeyTree.map_involutive ℓ_new ℓ_old n_i, hni]),
            ho_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using ho), hidem_iff.mpr hid⟩
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) true).2; irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_cs : ∀ c ∈ coercions, c.1 ≠ .loan ℓ_new := fun c hc hck =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, List.mem_map.mpr ⟨c, hc, hck⟩, rfl⟩)
    let wrapFn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← wrapFn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    intro m need unemOut done
    cases done
    · unfold BackTreeRun BackTree.swapLoan; constructor
      · iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
          %⟨rfl, rfl, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
        let preOf0 : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        let restoreOf0 : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        have hrest := swapLoan_scopedPreWrap_pure_imp ctx ℓ_new ℓ_old wrapFn coercions (cs_rem.map swc) t
          (n_ext.map sw) (n_t.map sw) preOf0 restoreOf0 (by
            have hclean_p : ∀ m₀ : SlotValMap ctx, (preOf0 (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = preOf m₀ := fun m₀ => by
              simp [preOf0, slotValMap_swapLoan_involutive]
            have hclean_r : ∀ m₀ m' : SlotValMap ctx,
                (restoreOf0 (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = restoreOf m₀ m' := fun m₀ m' => by
              simp [restoreOf0, slotValMap_swapLoan_involutive]
            have hcr_inv : (cs_rem.map swc).map swc = cs_rem := by
              simp [List.map_map, Function.comp_def, swc, swapCoercion_involutive]
            have hm_inv1 : ((cs_rem.map swc).map (fun c => (c.1, c.2.2))).map sw = cs_rem.map (fun c => (c.1, c.2.2)) := by
              simp [List.map_map, Function.comp_def, sw, swc, swapCoercion, swapSlotPair, swapSlotKey_involutive]
            have hm_inv2 : ((cs_rem.map swc).map (fun c => (c.1, c.2.1))).map sw = cs_rem.map (fun c => (c.1, c.2.1)) := by
              simp [List.map_map, Function.comp_def, sw, swc, swapCoercion, swapSlotPair, swapSlotKey_involutive]
            have hco_inv : (coercions.map swc).map swc = coercions := by
              simp [List.map_map, Function.comp_def, swc, swapCoercion_involutive]
            simpa only [swc, sw, hcr_inv, hm_inv1, hm_inv2, hco_inv, BackKeyTree.map_involutive,
              hclean_p, hclean_r] using
              ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩)
        iexists (n_ext.map sw), (n_t.map sw), (o_t.map sw), d_t, (cs_rem.map swc), preOf0, restoreOf0
        isplitr
        · ipureintro; exact ⟨rfl, rfl, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
            hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        isplitl []
        · imodintro; iintro %m₀ %cs %hcs Hin
          have hfr1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hfr_cs c (hcs c hc)
          have hfr2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hfr_cs c (hcs c hc)
          have hm1 : (cs.map swc).map (fun c => (c.1, c.2.1)) = (cs.map fun c => (c.1, c.2.1)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
          have hm2 : (cs.map swc).map (fun c => (c.1, c.2.2)) = (cs.map fun c => (c.1, c.2.2)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
          irevert Hin; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old m₀]; iintro Hin
          ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            (m₀.swapLoan ℓ_new ℓ_old) _ hfr1).1 $$ Hin
          irevert Hin'; rw [← hm1]; iintro Hin'
          ihave Hout' := Hf $$ %(m₀.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
          · ipureintro; intro c hc; rw [mem_map_swapC_iff] at hc
            exact List.mem_map.mpr ⟨_, hcs _ hc, swapCoercion_involutive _ _ _⟩
          irevert Hout'; rw [hm2]; iintro Hout'
          dsimp only [preOf0]; rw [slotValMap_swapLoan_involutive]
          iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            (preOf (m₀.swapLoan ℓ_new ℓ_old)) _ hfr2).2; iexact Hout'
        isplitl []
        · imodintro; iintro %m₀ %m' %cs %⟨hcs, hext, hmc⟩ Hin
          have hfr1 : ∀ p ∈ cs.map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hfr_cs c (hcs c hc)
          have hfr2 : ∀ p ∈ cs.map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; exact hfr_cs c (hcs c hc)
          have hm1 : (cs.map swc).map (fun c => (c.1, c.2.1)) = (cs.map fun c => (c.1, c.2.1)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
          have hm2 : (cs.map swc).map (fun c => (c.1, c.2.2)) = (cs.map fun c => (c.1, c.2.2)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair]
          irevert Hin; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old m']; iintro Hin
          ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            (m'.swapLoan ℓ_new ℓ_old) _ hfr2).1 $$ Hin
          irevert Hin'; rw [← hm2]; iintro Hin'
          ihave Hout' := Hb $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
          · ipureintro; refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
            · rw [mem_map_swapC_iff] at hc; exact List.mem_map.mpr ⟨_, hcs _ hc, swapCoercion_involutive _ _ _⟩
            · exact (by simpa only [preOf0, slotValMap_swapLoan_involutive] using
                (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp hext)
            · rw [mem_map_swapC_iff] at hc
              simpa [preOf0, slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                using hmc _ hc
          irevert Hout'; rw [hm1]; iintro Hout'
          dsimp only [restoreOf0]; rw [slotValMap_swapLoan_involutive]
          iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)) _ hfr1).2; iexact Hout'
        · iapply (ih hf_t m n_t o_t d_t).1; iexact Ht
      · iintro ⟨%n_ext, %n_t, %o_t, %d_t, %cs_rem, %preOf, %restoreOf,
          %⟨hn, ho, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
        let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        have hback := swapLoan_scopedPreWrap_pure_imp ctx ℓ_new ℓ_old wrapFn' (coercions.map swc)
          (cs_rem.map swc) (t.swapLoan ctx ℓ_new ℓ_old) (n_ext.map sw) (n_t.map sw) preOf' restoreOf'
        have hclean_w : ∀ m₀ : SlotValMap ctx,
            (do let x ← wrapFn' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = wrapFn m₀ := fun m₀ => by
          simp [wrapFn', slotValMap_swapLoan_involutive]
        have hclean_p : ∀ m₀ : SlotValMap ctx, (preOf' (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = preOf m₀ := fun m₀ => by
          simp [preOf', slotValMap_swapLoan_involutive]
        have hclean_r : ∀ m₀ m' : SlotValMap ctx,
            (restoreOf' (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = restoreOf m₀ m' := fun m₀ m' => by
          simp [restoreOf', slotValMap_swapLoan_involutive]
        have hrest := hback (by
          simpa only [List.map_map, Function.comp_def, sw, swc, swapCoercion_involutive, swapSlotPair_involutive,
            List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive,
            hclean_w, hclean_p, hclean_r] using
            ⟨h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h3d, h3e, h4, h5, h6, h7, h8⟩)
        iexists (n_ext.map sw), (n_t.map sw), (o_t.map sw), d_t, (cs_rem.map swc), preOf', restoreOf'
        isplitr
        · ipureintro; refine ⟨?_, ?_, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
            hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hn]; rfl
          · rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, ho]; rfl
        isplitl []
        · imodintro; iintro %m₀ %cs %hcs Hin
          have hfr1 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
            have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm; rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
          have hfr2 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
            have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm; rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
          have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map swc).map fun c => (c.1, c.2.1)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
          have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map swc).map fun c => (c.1, c.2.2)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
          irevert Hin; rw [hm1]; iintro Hin
          ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₀ _ hfr1).2 $$ Hin
          ihave Hout' := Hf $$ %(m₀.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
          · ipureintro; intro c hc; rw [mem_map_swapC_iff] at hc
            have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm; simpa only [swc, swapCoercion_involutive] using hm
          irevert Hout'; rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old (preOf (m₀.swapLoan ℓ_new ℓ_old))]; iintro Hout'
          ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            ((preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old) _ hfr2).1 $$ Hout'
          irevert Hout''; rw [← hm2]; iintro Hout''; iexact Hout''
        isplitl []
        · imodintro; iintro %m₀ %m' %cs %⟨hcs, hext, hmc⟩ Hin
          have hfr1 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
            have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm; rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
          have hfr2 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
            rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
            have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm; rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
          have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map swc).map fun c => (c.1, c.2.1)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
          have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map swc).map fun c => (c.1, c.2.2)).map sw := by
            simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
          irevert Hin; rw [hm2]; iintro Hin
          ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m' _ hfr2).2 $$ Hin
          ihave Hout' := Hb $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
          · ipureintro; refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
            · rw [mem_map_swapC_iff] at hc; have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm
              simpa only [swc, swapCoercion_involutive] using hm
            · exact (by simpa only [preOf', slotValMap_swapLoan_involutive] using
                (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp hext)
            · simpa only [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive,
                slotValMap_swapLoan_involutive] using hmc (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
          irevert Hout'
          rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old
            (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old))]
          iintro Hout'
          ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
            ((restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old) _ hfr1).1 $$ Hout'
          irevert Hout''; rw [← hm1]; iintro Hout''; iexact Hout''
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) d_t).2
          irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
    · unfold BackTreeRun BackTree.swapLoan
      have hn_nil : need.flatten = [] ↔ (need.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      have ho_nil : unemOut.flatten = [] ↔ (unemOut.map sw).flatten = [] := by
        rw [BackKeyTree.flatten_map, List.map_eq_nil_iff]
      constructor
      · iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, h2, hbp, h5, h6, h7, h8⟩, Ht⟩
        let preOf0 : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        let restoreOf0 : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        obtain ⟨_, gt, it, wt, _, _, brt, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
        have hc_fst : (coercions.map swc).map Prod.fst = (coercions.map Prod.fst).map swK := by
          simp [List.map_map, Function.comp_def, swc, swK, swapCoercion]
        iexists (n_t.map sw), (o_t.map sw), preOf0, restoreOf0
        isplitr
        · ipureintro
          refine ⟨hn_nil.mp hn,
            (fun n_e n_i he => by
              cases need with
              | scopedPreWrap a b => simp [BackKeyTree.map] at he; rcases he with ⟨_, rfl⟩; rw [hni_eq a b rfl]
              | _ => simp [BackKeyTree.map] at he),
            ho_nil.mp ho,
            fun c hc hc_mem => h2 (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              (by rw [it, wt, gt, ← List.map_append, ← List.map_append]; exact List.mem_map.mpr ⟨c.1, hc_mem, rfl⟩),
            fun b hb k hk hc => hbp (swapBypassSig ℓ_new ℓ_old b) (brt ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
              (swK k) (by rw [swapBypassSig_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩)
              (hc_fst ▸ List.mem_map.mpr ⟨k, hc, rfl⟩),
            fun m₀ => by
              have hfn := h5 (m₀.swapLoan ℓ_new ℓ_old); rw [BackTree.swapLoan_fn] at hfn
              have hfn' : (do let x ← wrapFn m₀; Pure.pure (x.swapLoan ℓ_new ℓ_old)) =
                  (do let x ← t.fn (preOf0 m₀); Pure.pure ((restoreOf0 m₀ x).swapLoan ℓ_new ℓ_old)) := by
                simpa only [wrapFn', preOf0, restoreOf0, slotValMap_swapLoan_involutive, bind_assoc, pure_bind] using hfn
              have hfn'' := congrArg (· >>= fun (y : SlotValMap ctx) => Pure.pure (y.swapLoan ℓ_new ℓ_old)) hfn'
              simpa only [bind_assoc, pure_bind, slotValMap_swapLoan_involutive, bind_pure] using hfn'',
            fun m₀ k hk => by
              have hnot_m : swK k ∉ (coercions.map swc).map Prod.fst := fun hmem => by
                rw [hc_fst, mem_map_swapK_iff] at hmem; apply hk; simpa only [swK, swapSlotKey_involutive] using hmem
              simpa only [preOf0, slotValMap_swapLoan_apply, swK, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                using h6 (m₀.swapLoan ℓ_new ℓ_old) (swK k) hnot_m,
            fun m₀ c hc => by
              simpa [preOf0, slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                using h7 (m₀.swapLoan ℓ_new ℓ_old) (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩),
            fun m₀ m' hext hm' => by
              have hext1 : SlotMapExtends (preOf (m₀.swapLoan ℓ_new ℓ_old)) (m'.swapLoan ℓ_new ℓ_old) := by
                simpa only [preOf0, slotValMap_swapLoan_involutive] using
                  (extends_swapLoan_iff ℓ_new ℓ_old (preOf0 m₀) m').mp hext
              have hm'1 : ∀ c ∈ coercions.map swc, (m'.swapLoan ℓ_new ℓ_old) c.1 = preOf (m₀.swapLoan ℓ_new ℓ_old) c.1 := fun c hc => by
                rw [mem_map_swapC_iff] at hc
                simpa [preOf0, slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                  using hm' _ hc
              obtain ⟨ha, hb⟩ := h8 (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old) hext1 hm'1
              refine ⟨fun k hk => ?_, fun c hc => ?_⟩
              · have hnot_m : swK k ∉ (coercions.map swc).map Prod.fst := fun hmem => by
                  rw [hc_fst, mem_map_swapK_iff] at hmem; apply hk; simpa only [swK, swapSlotKey_involutive] using hmem
                simpa only [restoreOf0, slotValMap_swapLoan_apply, swK, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                  using ha (swK k) hnot_m
              · simpa [restoreOf0, slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                  using hb (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
        · iapply (ih hf_t m n_t o_t true).1; iexact Ht
      · iintro ⟨%n_t, %o_t, %preOf, %restoreOf, %⟨hn, hni_eq, ho, h2, hbp, h5, h6, h7, h8⟩, Ht⟩
        let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
          fun m₀ m' => (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
        obtain ⟨_, gt, it, wt, _, _, brt, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
        have hc_fst : (coercions.map swc).map Prod.fst = (coercions.map Prod.fst).map swK := by
          simp [List.map_map, Function.comp_def, swc, swK, swapCoercion]
        iexists (n_t.map sw), (o_t.map sw), preOf', restoreOf'
        isplitr
        · ipureintro
          refine ⟨hn_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using hn),
            (fun n_e n_i he => by
              have hni := hni_eq (n_e.map sw) (n_i.map sw) (by rw [he]; rfl)
              rw [← BackKeyTree.map_involutive ℓ_new ℓ_old n_i, hni]),
            ho_nil.mpr (by simpa [sw, BackKeyTree.map_involutive] using ho),
            fun c hc hc_mem => by
              rw [mem_map_swapC_iff] at hc
              have hc_mem' : (swc c).1 ∈ t.internalKeys ++ t.writtenKeys ++ t.guardKeys := by
                rw [it, wt, gt, ← List.map_append, ← List.map_append, mem_map_swapK_iff] at hc_mem
                simpa [swc, swapCoercion] using hc_mem
              exact h2 (swc c) hc hc_mem',
            fun b hb k hk hc => by
              rw [brt, mem_map_swapB_iff] at hb
              rw [hc_fst, mem_map_swapK_iff] at hc
              exact hbp (swapBypassSig ℓ_new ℓ_old b) hb (swK k)
                (by rw [swapBypassSig_doneKeys]; exact List.mem_map.mpr ⟨k, hk, rfl⟩) hc,
            fun m₀ => by
              have hfn := h5 (m₀.swapLoan ℓ_new ℓ_old)
              have hfn' : (do let x ← wrapFn (m₀.swapLoan ℓ_new ℓ_old); Pure.pure (x.swapLoan ℓ_new ℓ_old)) =
                  (do let x ← t.fn (preOf (m₀.swapLoan ℓ_new ℓ_old)); Pure.pure ((restoreOf (m₀.swapLoan ℓ_new ℓ_old) x).swapLoan ℓ_new ℓ_old)) := by
                rw [hfn, bind_assoc]; congr 1; funext y; simp
              simpa only [wrapFn', BackTree.swapLoan_fn, preOf', restoreOf', bind_assoc, pure_bind,
                slotValMap_swapLoan_involutive] using hfn',
            fun m₀ k hk => by
              have hnot_m : swK k ∉ coercions.map Prod.fst := fun hmem => hk (by
                rw [hc_fst]; exact List.mem_map.mpr ⟨swK k, hmem, swapSlotKey_involutive _ _ _⟩)
              simpa only [preOf', slotValMap_swapLoan_apply, swK, swapSlotKey_involutive]
                using h6 (m₀.swapLoan ℓ_new ℓ_old) (swK k) hnot_m,
            fun m₀ c hc => by
              rw [mem_map_swapC_iff] at hc
              simpa [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive]
                using h7 (m₀.swapLoan ℓ_new ℓ_old) (swc c) hc,
            fun m₀ m' hext hm' => by
              have hext1 : SlotMapExtends (preOf (m₀.swapLoan ℓ_new ℓ_old)) (m'.swapLoan ℓ_new ℓ_old) := by
                simpa only [preOf', slotValMap_swapLoan_involutive] using
                  (extends_swapLoan_iff ℓ_new ℓ_old (preOf' m₀) m').mp hext
              have hm'1 : ∀ c ∈ coercions, (m'.swapLoan ℓ_new ℓ_old) c.1 = preOf (m₀.swapLoan ℓ_new ℓ_old) c.1 := fun c hc => by
                simpa [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive, slotValMap_swapLoan_involutive]
                  using hm' (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
              obtain ⟨ha, hb⟩ := h8 (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old) hext1 hm'1
              refine ⟨fun k hk => ?_, fun c hc => ?_⟩
              · have hnot_m : swK k ∉ coercions.map Prod.fst := fun hmem => hk (by
                  rw [hc_fst]; exact List.mem_map.mpr ⟨swK k, hmem, swapSlotKey_involutive _ _ _⟩)
                simpa only [restoreOf', slotValMap_swapLoan_apply, swK, swapSlotKey_involutive]
                  using ha (swK k) hnot_m
              · rw [mem_map_swapC_iff] at hc
                simpa [restoreOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive]
                  using hb (swc c) hc⟩
        · iapply (ih hf_t m (n_t.map sw) (o_t.map sw) true).2; irevert Ht; simp only [sw, BackKeyTree.map_involutive]; iintro Ht; iexact Ht
  | bypass fn sig internalKeys =>
    intro m need unemOut done
    have hn_iff : need = .leaf [] ↔ need.map sw = .leaf [] :=
      ⟨by rintro rfl; rfl, fun hm => by rw [← BackKeyTree.map_involutive ℓ_new ℓ_old need, hm]; rfl⟩
    have ho_iff : unemOut = .leaf [] ↔ unemOut.map sw = .leaf [] :=
      ⟨by rintro rfl; rfl, fun hm => by rw [← BackKeyTree.map_involutive ℓ_new ℓ_old unemOut, hm]; rfl⟩
    let fn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m₀ => do let m' ← fn (m₀.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    have h1_iff :
        (∀ m₀, (swapBypassSig ℓ_new ℓ_old sig).IdleAt m₀ → PureRelayEq (fn' m₀) m₀) ↔
        (∀ m₀, sig.IdleAt m₀ → PureRelayEq (fn m₀) m₀) :=
      ⟨fun h m₀ hid => by
         simpa only [slotValMap_swapLoan_involutive] using
           (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn (m₀.swapLoan ℓ_new ℓ_old) (m₀.swapLoan ℓ_new ℓ_old)).mp
             (h (m₀.swapLoan ℓ_new ℓ_old)
               ((idleAt_swapLoan_iff ℓ_new ℓ_old (m₀.swapLoan ℓ_new ℓ_old) sig).mpr
                 (by simpa [slotValMap_swapLoan_involutive] using hid))),
       fun h m₀ hid => (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn m₀ m₀).mpr
         (h (m₀.swapLoan ℓ_new ℓ_old) ((idleAt_swapLoan_iff ℓ_new ℓ_old m₀ sig).mp hid))⟩
    have h2_iff :
        (∀ m₀, (swapBypassSig ℓ_new ℓ_old sig).DoneAt m₀ → PureRelayEq (fn' m₀) m₀) ↔
        (∀ m₀, sig.DoneAt m₀ → PureRelayEq (fn m₀) m₀) :=
      ⟨fun h m₀ hdn => by
         simpa only [slotValMap_swapLoan_involutive] using
           (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn (m₀.swapLoan ℓ_new ℓ_old) (m₀.swapLoan ℓ_new ℓ_old)).mp
             (h (m₀.swapLoan ℓ_new ℓ_old)
               ((doneAt_swapLoan_iff ℓ_new ℓ_old (m₀.swapLoan ℓ_new ℓ_old) sig).mpr
                 (by simpa [slotValMap_swapLoan_involutive] using hdn))),
       fun h m₀ hdn => (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn m₀ m₀).mpr
         (h (m₀.swapLoan ℓ_new ℓ_old) ((doneAt_swapLoan_iff ℓ_new ℓ_old m₀ sig).mp hdn))⟩
    cases done <;> unfold BackTreeRun BackTree.swapLoan <;>
      exact BI.pure_congr (and_congr hn_iff (and_congr ho_iff (and_congr h1_iff h2_iff)))

/-- Loan-swap transport on `InterpBackTreeInit` across all 7 `BackTree` constructors. -/
theorem InterpBackTreeInit_swapLoan
    {L L' : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) {slotRes : SlotResMap ctx GF}
    {ℓ_new ℓ_old : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (t : BackTree ctx GF) (need : BackKeyTree)
    (hfresh : ℓ_new ∉ t.usedLoans) :
    let slotRes' : SlotResMap ctx GF := fun k τ a => slotRes (swapSlotKey ℓ_new ℓ_old k) τ a
    InterpBackTreeInit env ctx bridge L γt slotRes MSpecs t need ⊢@{IProp GF}
      InterpBackTreeInit env ctx bridge L' γt slotRes' MSpecs
        (t.swapLoan ctx ℓ_new ℓ_old) (need.map (swapSlotPair ℓ_new ℓ_old)) := by
  intro slotRes'
  let swK := swapSlotKey ℓ_new ℓ_old
  let sw := swapSlotPair ℓ_new ℓ_old
  let swc := swapCoercion ℓ_new ℓ_old
  induction t generalizing need with
  | leaf u =>
    have hfr_in : ∀ p ∈ u.inKeys, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_filterMap]
                 exact ⟨.loan ℓ_new, List.mem_append_left _ (List.mem_append_left _
                   (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, hc⟩))), rfl⟩)
    have hfr_out : ∀ p ∈ u.outKeys, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_filterMap]
                 exact ⟨.loan ℓ_new, List.mem_append_left _ (List.mem_append_left _
                   (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, hc⟩))), rfl⟩)
    unfold InterpBackTreeInit BackTree.swapLoan BackKeyTree.map
    iintro ⟨%rfl, Hheld, Hspec⟩
    isplitr; · ipureintro; rfl
    isplitl [Hheld]; · iexact Hheld
    iapply (LeafReadySpec_swapLoan_fwd env ctx bridge MSpecs γt hL_new hL_ne u hfr_in hfr_out)
    iexact Hspec
  | compose t₁ t₂ ih₁ ih₂ =>
    have hf1 : ℓ_new ∉ t₁.usedLoans := fun h => hfresh (List.mem_append_left _ h)
    have hf2 : ℓ_new ∉ t₂.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro ⟨%n₁, %n₂, %⟨rfl, h1, h2, h3, h4⟩, H1, H2⟩
    iexists (n₁.map sw), (n₂.map sw)
    isplitr
    · ipureintro; exact ⟨rfl,
        (swapLoan_guard_written_iff ctx ℓ_new ℓ_old t₂ t₁).mpr h1,
        (swapLoan_guard_written_iff ctx ℓ_new ℓ_old t₁ t₂).mpr h2,
        (swapLoan_bypass_written_iff ctx ℓ_new ℓ_old t₂ t₁).mpr h3,
        (swapLoan_bypass_written_iff ctx ℓ_new ℓ_old t₁ t₂).mpr h4⟩
    isplitl [H1]; · iapply (ih₁ n₁ hf1); iexact H1
    · iapply (ih₂ n₂ hf2); iexact H2
  | seq t₁ t₂ ih₁ ih₂ =>
    have hf1 : ℓ_new ∉ t₁.usedLoans := fun h => hfresh (List.mem_append_left _ h)
    have hf2 : ℓ_new ∉ t₂.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    obtain ⟨_, _, i1, _, _, _, _, _, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t₁
    obtain ⟨_, _, _, _, _, _, _, _, o2, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t₂
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro ⟨%n₁, %n₂, %⟨rfl, h1, h2, h3, h4, h5, h6⟩, H1, H2⟩
    iexists (n₁.map sw), (n₂.map sw)
    isplitr
    · ipureintro; refine ⟨rfl,
        (swapLoan_guard_written_iff ctx ℓ_new ℓ_old t₂ t₁).mpr h1,
        (swapLoan_guard_written_iff ctx ℓ_new ℓ_old t₁ t₂).mpr h2,
        (swapLoan_bypass_written_iff ctx ℓ_new ℓ_old t₂ t₁).mpr h3,
        (swapLoan_bypass_written_iff ctx ℓ_new ℓ_old t₁ t₂).mpr h4,
        (fun p hp q hq heq => by
          rw [BackKeyTree.flatten_map, List.mem_map] at hp; rw [o2, List.mem_map] at hq
          rcases hp with ⟨a, ha, rfl⟩; rcases hq with ⟨b, hb, rfl⟩
          exact h5 a ha b hb (swapSlotKey_inj ℓ_new ℓ_old (by simpa [sw, swapSlotPair] using heq))),
        (fun k hk hc => by
          rw [i1, mem_map_swapK_iff] at hk; rw [o2, List.mem_map] at hc; rcases hc with ⟨q, hq, hqk⟩
          rw [mem_map_swapP_iff] at hq
          exact h6 _ hk (List.mem_map.mpr ⟨sw q, hq, by simpa [sw, swapSlotPair, swapSlotKey_involutive] using congrArg swK hqk⟩))⟩
    isplitl [H1]; · iapply (ih₁ n₁ hf1); iexact H1
    · iapply (ih₂ n₂ hf2); iexact H2
  | preWrap pre preNewIn preOldIn preFired preInternal t ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_new : ∀ p ∈ preNewIn, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩), rfl⟩)
    have hfr_old : ∀ p ∈ preOldIn, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩)), rfl⟩)
    obtain ⟨_, _, _, _, _, _, _, bgt, _, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
    let pre' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← pre (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro ⟨%n_ext, %n_t, %⟨rfl, h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf, h5, hbp, h6, h7, h8, h9⟩, #Hconv, Ht⟩
    iexists (n_ext.map sw), (n_t.map sw)
    have hback := swapLoan_preWrap_pure_imp ctx ℓ_new ℓ_old pre' (preNewIn.map sw) (preOldIn.map sw)
      (preFired.map swK) (preInternal.map swK) (t.swapLoan ctx ℓ_new ℓ_old)
      (SlotValMap.empty ctx) false (n_ext.map sw) (n_t.map sw)
    have hclean :
        ∀ m₀ : SlotValMap ctx,
          (do let x ← pre' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = pre m₀ := fun m₀ => by
      simp [pre', slotValMap_swapLoan_involutive]
    have hbp_sw : ∀ k ∈ (t.swapLoan ctx ℓ_new ℓ_old).bypassGuardKeys,
        k ∉ preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst := fun k hk hc => by
      rw [bgt, mem_map_swapK_iff] at hk
      have h_w : preInternal.map swK ++ preFired.map swK ++ (preOldIn.map sw).map Prod.fst =
          (preInternal ++ preFired ++ preOldIn.map Prod.fst).map swK := by
        simp [List.map_append, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [h_w, mem_map_swapK_iff] at hc
      exact hbp _ hk hc
    obtain ⟨r1, rne, rid_pre, r2, r3, r4, r4w1, r4w2, r4wf, rf, _, r8, r9⟩ :=
      hback (by
        simpa only [List.map_map, Function.comp_def, sw, swK, swapSlotPair_involutive, swapSlotKey_involutive,
          List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive, hclean] using
          ⟨h1, hne, hid_pre, h2, h3, h4, h4w1, h4w2, h4wf,
            (fun _ => ⟨(fun _ _ => rfl), h5, h6, h7,
              fun b hb => Or.inr fun k hk => hbp k (List.mem_flatMap.mpr ⟨b, hb, hk⟩)⟩),
            (fun hc => by cases hc), h8, h9⟩)
    obtain ⟨_, r5, r6, r7, _⟩ := rf rfl
    isplitr
    · ipureintro; exact ⟨rfl, r1, rne, rid_pre, r2, r3, r4, r4w1, r4w2, r4wf, r5, hbp_sw, r6, r7, r8, r9⟩
    isplitl []
    · imodintro; iintro %m₀ %m' %⟨hp, he, hdisj, hh⟩ Hin
      ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₀ preNewIn hfr_new).2 $$ Hin
      ihave Hout' := Hconv $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) [] Hin'
      · ipureintro; exact ⟨(pureRelayEq_swapLoan_iff ℓ_new ℓ_old pre _ _).mp hp,
          (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp he,
          (disjoint_map_swapK_iff ℓ_new ℓ_old _ _).mp hdisj,
          (hasKeys_map_swapP_iff ℓ_new ℓ_old _ _).mp hh⟩
      iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m' preOldIn hfr_old).1; iexact Hout'
    · iapply (ih n_t hf_t); iexact Ht
  | postWrap t post postOldOut postNewOut postOverwrite postInternal ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_old : ∀ p ∈ postOldOut, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inl (Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩)), rfl⟩)
    have hfr_new : ∀ p ∈ postNewOut, p.1 ≠ .loan ℓ_new := fun p hp hc =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, Or.inr (List.mem_map.mpr ⟨p, hp, hc⟩), rfl⟩)
    obtain ⟨_, _, _, _, _, _, _, bgt, aot, _, _⟩ := BackTree.swapLoan_props ctx ℓ_new ℓ_old t
    let post' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← post (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro ⟨%n_t, %⟨rfl, hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, hbp, h3, h3n, hnc, h4, h5, hdn, h6⟩, #Hconv, Ht⟩
    iexists (n_t.map sw)
    let o_ext0 : BackKeyTree := .leaf ((removeSlotKeys? postOldOut t.allOutKeys).getD t.allOutKeys ++ postNewOut)
    have hback := swapLoan_postWrap_pure_imp ctx ℓ_new ℓ_old (t.swapLoan ctx ℓ_new ℓ_old) post'
      (postOldOut.map sw) (postNewOut.map sw) (postOverwrite.map swK) (postInternal.map swK)
      (SlotValMap.empty ctx) false (n_t.map sw) (o_ext0.map sw) (t.allOutKeyTree.map sw)
    have hclean : ∀ m₀ : SlotValMap ctx,
        (do let x ← post' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = post m₀ := fun m₀ => by
      simp [post', slotValMap_swapLoan_involutive]
    have hbp_sw : ∀ k ∈ (t.swapLoan ctx ℓ_new ℓ_old).bypassGuardKeys,
        k ∉ postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst := fun k hk hc => by
      rw [bgt, mem_map_swapK_iff] at hk
      have h_w : postInternal.map swK ++ postOverwrite.map swK ++ (postNewOut.map sw).map Prod.fst =
          (postInternal ++ postOverwrite ++ postNewOut.map Prod.fst).map swK := by
        simp [List.map_append, List.map_map, Function.comp_def, sw, swK, swapSlotPair]
      rw [h_w, mem_map_swapK_iff] at hc
      exact hbp _ hk hc
    obtain ⟨rlen, rne, rnd, r1, r2, r2n, r2ni, r2n2, r2o, r2ov, r3, r3n, rnc, _, _, r5, rdn, r6⟩ :=
      hback (by
        simpa only [List.map_map, Function.comp_def, sw, swK, swapSlotPair_involutive, swapSlotKey_involutive,
          List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive, hclean] using
          ⟨hlen, hne, hnd, h1, h2, h2n, h2ni, h2n2, h2o, h2ov, h3, h3n, hnc,
            (fun _ => ⟨(fun _ _ => rfl), (fun _ _ => rfl),
              (fun q => by simpa [BackTree.allOutKeyTree_flatten] using h3 q),
              (fun q => by simp [BackTree.allOutKeyTree_flatten]),
              (fun q => by simpa [o_ext0, BackKeyTree.flatten, BackTree.allOutKeyTree_flatten] using h4 q),
              (fun b hb => Or.inr fun k hk => hbp k (List.mem_flatMap.mpr ⟨b, hb, hk⟩))⟩),
            (fun hc => by cases hc), h5, hdn, h6⟩)
    have h4' : ∀ q, ((removeSlotKeys? (postOldOut.map sw) (t.swapLoan ctx ℓ_new ℓ_old).allOutKeys).getD
        (t.swapLoan ctx ℓ_new ℓ_old).allOutKeys ++ postNewOut.map sw).count q + (postOldOut.map sw).count q =
        (t.swapLoan ctx ℓ_new ℓ_old).allOutKeys.count q + (postNewOut.map sw).count q := fun q => by
      rw [aot, removeSlotKeys?_getD_map (swapSlotPair_inj ℓ_new ℓ_old), ← List.map_append]
      simpa only [sw, list_count_map_swap_gen _ (swapSlotPair_involutive ℓ_new ℓ_old),
        swapSlotPair_involutive] using h4 (sw q)
    isplitr
    · ipureintro; exact ⟨rfl, rlen, rne, rnd, r1, r2, r2n, r2ni, r2n2, r2o, r2ov, hbp_sw, r3, r3n, rnc, h4', r5, rdn, r6⟩
    isplitl []
    · imodintro; iintro %m₁ %m₂ %⟨hp, he, hdisj, hh⟩ Hin
      ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₁ postOldOut hfr_old).2 $$ Hin
      ihave Hout' := Hconv $$ %(m₁.swapLoan ℓ_new ℓ_old) %(m₂.swapLoan ℓ_new ℓ_old) [] Hin'
      · ipureintro
        have hdisj' : SlotMapDisjoint (m₁.swapLoan ℓ_new ℓ_old)
            (if postOverwrite.isEmpty then postNewOut.map Prod.fst else []) := by
          cases postOverwrite <;>
            simp only [List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
          · exact (disjoint_map_swapK_iff ℓ_new ℓ_old _ _).mp
              (by simpa [List.map_map, Function.comp_def, sw, swK, swapSlotPair] using hdisj)
          · exact fun k hk => by cases hk
        exact ⟨(pureRelayEq_swapLoan_iff ℓ_new ℓ_old post _ _).mp hp,
          (extendsExcept_swapLoan_iff ℓ_new ℓ_old _ _ _).mp he,
          hdisj',
          (hasKeys_map_swapP_iff ℓ_new ℓ_old _ _).mp hh⟩
      iapply (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₂ postNewOut hfr_new).1; iexact Hout'
    · iapply (ih n_t hf_t); iexact Ht
  | scopedPreWrap wrapFn coercions t ih =>
    have hf_t : ℓ_new ∉ t.usedLoans := fun h => hfresh (List.mem_append_right _ h)
    have hfr_cs : ∀ c ∈ coercions, c.1 ≠ .loan ℓ_new := fun c hc hck =>
      hfresh (by simp only [BackTree.usedLoans, List.mem_append, List.mem_filterMap]
                 exact Or.inl ⟨.loan ℓ_new, List.mem_map.mpr ⟨c, hc, hck⟩, rfl⟩)
    let wrapFn' : SlotValMap ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SlotValMap ctx) :=
      fun m => do let m' ← wrapFn (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old)
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro ⟨%n_ext, %n_t, %preOf, %restoreOf,
      %⟨rfl, h1, h1ne, h2, h3, hbp, h3a, h3b, h3c, h4, h5, h6, h7, h8⟩, #Hf, #Hb, Ht⟩
    let preOf' : SlotValMap ctx → SlotValMap ctx := fun m₀ => (preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
    let restoreOf' : SlotValMap ctx → SlotValMap ctx → SlotValMap ctx :=
      fun m₀ m' => (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old
    have hback := swapLoan_scopedPreWrap_pure_imp ctx ℓ_new ℓ_old wrapFn' (coercions.map swc)
      (coercions.map swc) (t.swapLoan ctx ℓ_new ℓ_old) (n_ext.map sw) (n_t.map sw) preOf' restoreOf'
    have hclean_w : ∀ m₀ : SlotValMap ctx,
        (do let x ← wrapFn' (m₀.swapLoan ℓ_new ℓ_old); pure (x.swapLoan ℓ_new ℓ_old)) = wrapFn m₀ := fun m₀ => by
      simp [wrapFn', slotValMap_swapLoan_involutive]
    have hclean_p : ∀ m₀ : SlotValMap ctx, (preOf' (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = preOf m₀ := fun m₀ => by
      simp [preOf', slotValMap_swapLoan_involutive]
    have hclean_r : ∀ m₀ m' : SlotValMap ctx,
        (restoreOf' (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old = restoreOf m₀ m' := fun m₀ m' => by
      simp [restoreOf', slotValMap_swapLoan_involutive]
    obtain ⟨r1, r1ne, r2, r3, rbp, r3a, _, _, r3b, r3c, r4, r5, r6, r7, r8⟩ :=
      hback (by
        simpa only [List.map_map, Function.comp_def, sw, swc, swapCoercion_involutive,
          List.map_id', BackKeyTree.map_involutive, BackTree.swapLoan_involutive,
          hclean_w, hclean_p, hclean_r] using
          ⟨h1, h1ne, h2, h3, hbp, (fun c hc => ⟨hc, h3a c hc⟩), (fun c hc _ => hc),
            h1, h3b, h3c, h4, h5, h6, h7, h8⟩)
    iexists (n_ext.map sw), (n_t.map sw), preOf', restoreOf'
    isplitr
    · ipureintro; exact ⟨rfl, r1, r1ne, r2, r3, rbp, (fun c hc => (r3a c hc).2), r3b, r3c, r4, r5, r6, r7, r8⟩
    isplitl []
    · imodintro; iintro %m₀ %cs %hcs Hin
      have hfr1 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
        have hm := hcs (swc c) hc; rw [mem_map_swapC_iff] at hm
        rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
      have hfr2 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
        have hm := hcs (swc c) hc; rw [mem_map_swapC_iff] at hm
        rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
      have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map swc).map fun c => (c.1, c.2.1)).map sw := by
        simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
      have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map swc).map fun c => (c.1, c.2.2)).map sw := by
        simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
      irevert Hin; rw [hm1]; iintro Hin
      ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m₀ _ hfr1).2 $$ Hin
      ihave Hout' := Hf $$ %(m₀.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
      · ipureintro; intro c hc; rw [mem_map_swapC_iff] at hc
        have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm
        simpa only [swc, swapCoercion_involutive] using hm
      irevert Hout'
      rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old (preOf (m₀.swapLoan ℓ_new ℓ_old))]
      iintro Hout'
      ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
        ((preOf (m₀.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old) _ hfr2).1 $$ Hout'
      irevert Hout''; rw [← hm2]; iintro Hout''; iexact Hout''
    isplitl []
    · imodintro; iintro %m₀ %m' %cs %⟨hcs, hext, hmc⟩ Hin
      have hfr1 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.1)), p.1 ≠ .loan ℓ_new := fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
        have hm := hcs (swc c) hc; rw [mem_map_swapC_iff] at hm
        rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
      have hfr2 : ∀ p ∈ (cs.map swc).map (fun c => (c.1, c.2.2)), p.1 ≠ .loan ℓ_new := fun p hp => by
        rw [List.mem_map] at hp; rcases hp with ⟨c, hc, rfl⟩; rw [mem_map_swapC_iff] at hc
        have hm := hcs (swc c) hc; rw [mem_map_swapC_iff] at hm
        rw [swapCoercion_involutive] at hm; exact hfr_cs _ hm
      have hm1 : cs.map (fun c => (c.1, c.2.1)) = ((cs.map swc).map fun c => (c.1, c.2.1)).map sw := by
        simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
      have hm2 : cs.map (fun c => (c.1, c.2.2)) = ((cs.map swc).map fun c => (c.1, c.2.2)).map sw := by
        simp [List.map_map, Function.comp_def, swc, sw, swapCoercion, swapSlotPair, swapSlotKey_involutive]
      irevert Hin; rw [hm2]; iintro Hin
      ihave Hin' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne m' _ hfr2).2 $$ Hin
      ihave Hout' := Hb $$ %(m₀.swapLoan ℓ_new ℓ_old) %(m'.swapLoan ℓ_new ℓ_old) %(cs.map swc) [] Hin'
      · ipureintro
        refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
        · rw [mem_map_swapC_iff] at hc
          have hm := hcs _ hc; rw [mem_map_swapC_iff] at hm
          simpa only [swc, swapCoercion_involutive] using hm
        · exact (by simpa only [preOf', slotValMap_swapLoan_involutive] using
            (extends_swapLoan_iff ℓ_new ℓ_old _ _).mp hext)
        · simpa only [preOf', slotValMap_swapLoan_apply, swc, swapCoercion, swapSlotKey_involutive,
            slotValMap_swapLoan_involutive] using hmc (swc c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      irevert Hout'
      rw [← slotValMap_swapLoan_involutive ℓ_new ℓ_old
        (restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old))]
      iintro Hout'
      ihave Hout'' := (wireSlotBag_swapLoan_iff env ctx bridge γt slotRes hL_new hL_ne
        ((restoreOf (m₀.swapLoan ℓ_new ℓ_old) (m'.swapLoan ℓ_new ℓ_old)).swapLoan ℓ_new ℓ_old) _ hfr1).1 $$ Hout'
      irevert Hout''; rw [← hm1]; iintro Hout''; iexact Hout''
    · iapply (ih n_t hf_t); iexact Ht
  | bypass fn sig _ =>
    unfold InterpBackTreeInit BackTree.swapLoan
    iintro %⟨rfl, h1, h2⟩
    ipureintro
    refine ⟨rfl, fun m₀ hid => ?_, fun m₀ hdn => ?_⟩
    · have hid1 := (idleAt_swapLoan_iff ℓ_new ℓ_old m₀ sig).mp hid
      exact (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn m₀ m₀).mpr (h1 _ hid1)
    · have hdn1 := (doneAt_swapLoan_iff ℓ_new ℓ_old m₀ sig).mp hdn
      exact (pureRelayEq_swapLoan_iff ℓ_new ℓ_old fn m₀ m₀).mpr (h2 _ hdn1)

end BackTreeLoanSubst

end Aeneas.IrisWP
