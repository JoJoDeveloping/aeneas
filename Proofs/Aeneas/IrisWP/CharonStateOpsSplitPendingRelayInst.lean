/-
  Phase-2 Concrete `SplitPendingB3aHooks` Instantiation over `SplitPendingStaticWf` &
  Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingRelayInst`, Milestone `M50` / Phase 2).

  Imports `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingHooks` (`≤ 3,450` LoC, `0` `sorry`,
  `0` banned tokens):
  - **Section 1**: `splitPending_anonTopBorrowMut_extract`, `splitPending_anonTopBot_reinit`,
      Mode-A `sph_modeA_extract`, and unified `sp_splitPending_detachMutBorrowHole`.
  - **Section 2**: Lockstep `OwnWireOrigAt` / `splitPendingPostMap` relay helpers,
      `splitPending_relayOuter_of_outKeys_nil`, `splitPending_relayLeaf_of_slotResWit`,
      `sp_splitPending_relaySingle`, and `sp_splitPending_relayMulti`.
  - **Section 3**: `splitPending_unfold_native` and concrete `splitPendingB3aHooks_of_wf` /
      `ReorgOneWithEnv_splitPending_sound_ofWf{_ext}`.
  - **Section 4**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingHooks

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Mode-A Extraction & Unified `sp_splitPending_detachMutBorrowHole` -/

section SplitPendingInstSection1

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Extract `(a_in, EvalSymVal, SlotCarrierBridgeRel, LoanMutSlotPayload, OwnValShrOnly, NestedInnerAddrPins)`
    from Mode-A Branch 3 (`isUnsizedTarget sc.env ty_in = false`, `sc.env.resolve? ty_in = none`)
    of `AnonValMutPayloads` paired with `OwnValLoanFrac ... v_inner ty_in` (`detachMutBorrowHole` on `.anonHole`). -/
theorem splitPending_anonTopBorrowMut_extract
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
    (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (vals_symB' : SymValEnv sc.ctx)
    (placePin : BackSlotKey → List MrPlace)
    (F_w : BorShrFracMap) (ρ : RegionVar) (ℓ : LLBC.Loan) (ty_in : SymTy)
    (v_inner : SymVal) (v_llbc : LLBCVal)
    (huns : isUnsizedTarget sc.env ty_in = false)
    (hres : sc.env.resolve? ty_in = none)
    (hL' : ∀ ℓ₀, v_inner.containsLoan ℓ₀ = true → L' ℓ₀ = L ℓ₀)
    (hsym_coh : ∀ s τ₀, symValContainsSymTy s τ₀ v_inner →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' env_exec.vals s τ₀)
    (hsymB_coh : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b v_inner → Γ_symB'.get? σ₀ = some e₀ →
      e₀.origTy = τ_b ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ' vals_symB' s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env_exec.vals σ₀ τ_b = some a_b ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          (SymState.empty.withGhostStaticLoans extShr) vals_symB' e₀.valSym τ_b a_b) :
    AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
        sc.opaqueAdts sc.sglobSig Ω env_exec placePin
        (.borrowMut ℓ v_inner) (.ref ρ ty_in .Mut) v_llbc ∗
      OwnValLoanFrac sc.env L' Γ' Γ_symB' S' γt F_w v_inner ty_in
        (match v_llbc with | .borrowMut _ vi => vi | _ => .unit) ⊢@{IProp GF}
      ∃ a_in : sc.ctx.carrier ty_in,
        ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a_in ∧
          SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a_in⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ) ty_in a_in ∗
        OwnValShrOnly sc.env L' Γ_symB' S' γt F_w v_inner ty_in ∗
        NestedInnerAddrPins sc.env.krate L env_exec.innerOrigin placePin ℓ (fun _ => 0) v_inner ty_in := by
  rw [AnonValMutPayloads.eq_def]; dsimp only
  simp only [huns, Bool.false_eq_true, ↓reduceIte, hres]
  iintro ⟨⟨%a_in, %hp, Hw, Hpins⟩, Hfrac⟩
  icases Hw $$ %L' %Γ' %Γ_symB' %S' %vals_symB' %F_w [] Hfrac with ⟨Hpay, Hshr⟩
  · ipureintro; exact ⟨hL', hsym_coh, hsymB_coh⟩
  · iexists a_in
    isplitr; · { ipureintro; exact hp }
    iframe Hpay Hshr Hpins

/-- Re-initializing a detached `AnonValMutPayloads` entry to `.bot (.ref .erased ty_in .Mut)`
    requires zero spatial resources (`iprop(emp)`). -/
theorem splitPending_anonTopBot_reinit
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    (placePin : BackSlotKey → List MrPlace)
    (ρ : RegionVar) (ty_in : SymTy) (v_llbc : LLBCVal := .bot) :
    ⊢@{IProp GF} AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U
      sc.opaqueAdts sc.sglobSig Ω₁ env_exec placePin
      (.bot (.ref .erased ty_in .Mut)) (.ref ρ ty_in .Mut) v_llbc := by
  unfold AnonValMutPayloads
  itrivial

private theorem sph_cbReplShape_det {krate : Crate} :
    ∀ {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ₁ τ₂ : SymTy} {v₁ v₂ : LLBCVal} {r₁ r₂ : LLBCVal → LLBCVal},
      CbReplShape (krate := krate) C τ v_llbc τ₁ v₁ r₁ →
      CbReplShape (krate := krate) C τ v_llbc τ₂ v₂ r₂ →
      τ₁ = τ₂ ∧ v₁ = v₂ ∧ r₁ = r₂ := by
  have happ_inj : ∀ {α : Type} {p1 p2 q1 q2 : List α} {x1 x2 : α},
      p1.length = p2.length → p1 ++ x1 :: q1 = p2 ++ x2 :: q2 → p1 = p2 ∧ x1 = x2 ∧ q1 = q2 := by
    intro α p1 p2 q1 q2 x1 x2 hlen heq
    have h1 : p1 = p2 := by have ht := congrArg (List.take p1.length) heq; simpa [hlen] using ht
    subst h1; simp only [List.append_cancel_left_eq, List.cons.injEq] at heq; exact ⟨rfl, heq⟩
  intro C τ v_llbc τ₁ τ₂ v₁ v₂ r₁ r₂ h1 h2
  induction h1 generalizing τ₂ v₂ r₂ with
  | hole =>
    cases h2 with | hole => exact ⟨rfl, rfl, rfl⟩ | pattern hne _ => exact absurd rfl hne
  | pattern hne _ ih =>
    cases h2 with | hole => exact absurd rfl hne | pattern _ h2' => exact ih h2'
  | tuple htp1 htp2 hvp1 hvp2 _ ih =>
    cases h2 with | tuple htq1 htq2 hvq1 hvq2 h2' =>
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (htp1.trans htq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
    | struct hst _ _ _ _ _ => cases h2
  | struct hst1 htp1 htp2 hvp1 hvp2 _ ih =>
    cases h2 with | struct hst2 htq1 htq2 hvq1 hvq2 h2' =>
      rw [hst1] at hst2; injection hst2 with heq_t
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (htp1.trans htq1.symm) heq_t
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | variant hen1 htp1 htp2 hvp1 hvp2 _ ih =>
    cases h2 with | variant hen2 htq1 htq2 hvq1 hvq2 h2' =>
      rw [hen1] at hen2; injection hen2 with heq_t
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (htp1.trans htq1.symm) heq_t
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | array hvp1 hvp2 _ ih =>
    cases h2 with | array hvq1 hvq2 h2' =>
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | slice hvp1 hvp2 _ ih =>
    cases h2 with | slice hvq1 hvq2 h2' =>
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | sliceArray hvp1 hvp2 _ ih =>
    cases h2 with | sliceArray hvq1 hvq2 h2' =>
      obtain ⟨rfl, rfl, rfl⟩ := happ_inj (hvp1.trans hvq1.symm) ‹_›
      obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | box _ ih => cases h2 with | box h2' => obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩
  | borrowMut _ ih => cases h2 with | borrowMut h2' => obtain ⟨rfl, rfl, rfl⟩ := ih h2'; exact ⟨rfl, rfl, rfl⟩

private theorem sph_anonValMutPayloads_stripPatterns
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF)
    (U : LLBC.Loan → Option Nat) (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (placePin : BackSlotKey → List MrPlace) (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin
        v τ v_llbc =
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin
        v (ovsStripPatternsCore τ) v_llbc
  | .pattern b _ => by
    rw [AnonValMutPayloads.eq_def]; dsimp only [ovsStripPatternsCore]
    exact sph_anonValMutPayloads_stripPatterns L γt slotRes U Ω env_exec placePin v v_llbc b
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

private theorem sph_modeA_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId} {γf : GName}
    {fr : StackFrame (BasicMem T)}
    {wit : CharonStateWit sc γt Ω env_exec}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hstaticWf : SplitPendingStaticWf sc)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (huns : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω)
    (hmut : MutLoanSlotTyCoherent sc.env wit.L wit.U Ω)
    {outerId : AbsId} {idx : Nat} {u : LLBC.Unnamed} {C : SymValCtx} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : (SymHole.anonHole u C).read? Ω = some (.borrowMut ℓ v_inner))
    (hnotInBor : C.insideBorrowMut = false ∧ C.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hnoBdp : boxDerefPtrPlacesInVal v_inner = [])
    (hnoBoxDeref : NoBoxDerefIntoMutHole Ω (.anonHole u C))
    (hsplitOK : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hupd₁ : (SymHole.anonHole u C).write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hu_none : wit.anonApp? u = none) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω -∗
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
    BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω -∗
    LoanPlaceBounds T wit.loanTy? -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
         (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
        ⌜F_bor = ((wit.F_anon u).atCtx C).atInner ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
          SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
          SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
          SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_bor v_inner ty_in ∗
        spDetachRelay sc γt Ω env_exec wit ℓ ty_in v_inner ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω₁ ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω₁ ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω₁ ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? llbcAnon' ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁) := by
  have hredex := hsrCoh.splitPending_redex_coh outerId idx (.anonHole u C) ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK
  rcases hredex with ⟨hnom, hlit, hner, hnbs, h5_fn, hinnerCoh, ⟨_, hcompat_fn, _⟩, _, hnod_shr, hpin_fn, hwire_fn, _⟩
  have hnl : v_inner.hasLoans = false := (sp_valHasNoLoans_of_canSplit v_inner hvalid hnom).1
  have hnr : ∀ ℓ', v_inner.containsBorrowRes ℓ' = false := (sp_valHasNoLoans_of_canSplit v_inner hvalid hnom).2
  have hOrig : SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in :=
    sp_symBOrigTyOk_of_argOK hcoh hsrCoh.symB_slice_orig v_inner ty_in (by rcases hsplitOK with ⟨R, h⟩; exact h)
      (sp_symStateContains_of_hole_borrowMut hbor).2.1
  have hnot_slice : ∀ e_sl, ovsStripPatternsCore ty_in ≠ .slice e_sl :=
    sph_not_slice_of_borrows_redex hcoh hsrCoh hbor hborTy hsplitOK hnbs h5_fn
  have hroot : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
      Ω₁ = Ω.setAnon u (C.plug (.bot (.ref .erased ty_in .Mut))) := by
    simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
    cases hu : Ω.getAnon? u with | none => simp [hu] at hbor | some v_r =>
      rw [hu, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
  obtain ⟨v_r, hu_get, hv_eq, hΩ₁_eq⟩ := hroot
  iintro Hloc Han Hpoly HanPay Hbdp #Hlb
  icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu_get) $$ Han with
    ⟨Han_u, Han_close⟩
  icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu_get) $$ Hpoly with
    ⟨_, Hpoly_close⟩
  unfold OwnAnonSlot at Han_u
  icases Han_u with ⟨%τ_u, %hτ_u, Hfr_u⟩
  rw [← hv_eq] at Hfr_u
  icases (sp_hooks_ownValLoanFrac_focus_hole sc.env wit.L wit.Γ wit.Γ_symB wit.S γt C τ_u (wit.F_anon u)
      (.borrowMut ℓ v_inner) (wit.llbcAnon u) hnotInBor.1 hnotInBor.2) $$ Hfr_u with
    ⟨%τ_sub, %v_sub, %repl, %hsh, Hfr_sub, Hwand_fr⟩
  let llbcAnon' := fun w => if w = u then repl .bot else wit.llbcAnon w
  icases (sp_anonMutPayloads_hole_extract sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
      hbor hnotInBor.1 hnotInBor.2 hnl hupd₁ (Or.inr ⟨u, C, rfl, rfl, Or.inr ⟨τ_u, τ_sub, v_sub, repl, hτ_u, hu_none, hsh, rfl⟩⟩)) $$ HanPay with
    ⟨Hext_u, HanPay'⟩
  dsimp only [SymHole.ctx] at Hext_u; rw [hτ_u, hu_none] at Hext_u
  icases Hext_u with ⟨%τ_sub₁, %v_sub₁, %repl₁, %hsh₁, Hval_pay⟩
  obtain ⟨rfl, rfl, rfl⟩ := sph_cbReplShape_det hsh₁ hsh
  obtain ⟨ρ_m, τ_m, hstrip_sub, hmut_c⟩ := sp_holeMutCompat_of_cbReplShape hsh (hcompat_fn u C τ_u rfl hτ_u)
  have heq_m : τ_m.eqUpToRegions ty_in = true := by
    unfold mutBorrowLoanTyCompat at hmut_c
    rcases Bool.or_eq_true _ _ |>.mp hmut_c with he | hsl; exact he
    exfalso; cases τ_m <;> cases ty_in <;> try simp at hsl
    exact hnot_slice _ (by simp [ovsStripPatternsCore])
  have hbt_m : τ_m.hasBorrows = true := (sp_eqUpToRegions_hasBorrows heq_m).symm ▸ hborTy
  have huns_m : isUnsizedTarget sc.env τ_m = false := by
    simp [isUnsizedTarget, HiTypeEnv.resolveSem?, hstaticWf.borrowsResolveNone _ _ hbt_m, hstaticWf.hSemResNone _ hbt_m]
  have hres_m : sc.env.resolve? τ_m = none := hstaticWf.borrowsResolveNone τ_m _ hbt_m
  icases (sp_hooks_ownValLoanFrac_stripPatternsCore sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
      (.borrowMut ℓ v_inner) τ_sub v_sub).1 $$ Hfr_sub with Hfr_st
  rw [hstrip_sub] at Hfr_st
  icases (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
      ℓ v_inner ρ_m τ_m v_sub huns_m).1 $$ Hfr_st with ⟨%v_in, %hv_sub_eq, Hfr_in⟩
  irevert Hval_pay; rw [sph_anonValMutPayloads_stripPatterns, hstrip_sub]; iintro Hval_pay
  have hsym_coh : ∀ s τ₀, symValContainsSymTy s τ₀ v_inner →
      OssSymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ env_exec.vals s τ₀ := fun s τ₀ hs =>
    hcoh.symCoherent s τ₀ ((sp_symStateContains_of_hole_borrowMut hbor).1 s τ₀ hs)
  have hsymB_coh : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b v_inner → wit.Γ_symB.get? σ₀ = some e₀ →
      e₀.origTy = τ_b ∧
      (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
        OssSymBindingCoherent sc.env sc.ctx sc.bridge wit.Γ wit.vals_symB s τ₀) ∧
      ∃ (a_b : sc.ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
        env_exec.vals σ₀ τ_b = some a_b ∧
        EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig
          (SymState.empty.withGhostStaticLoans extShr) wit.vals_symB e₀.valSym τ_b a_b := by
    intro σ₀ τ_b e₀ hb hg₀
    have hst := (sp_symStateContains_of_hole_borrowMut hbor).2.1 σ₀ τ_b hb
    have hdisj : ∀ ℓ' t snap, findLoanShr? Ω ℓ' = some t → t.isHoleTarget = true →
        t.read? Ω = some (.loanShr ℓ' snap) →
        (Ω.withGhostStaticLoans wit.extShrLoans).getStaticLoan? ℓ' = none ∧
        ∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ' := by
      intro ℓ' t snap hf ht hr
      have hcon : Ω.containsLoanShr ℓ' := sp_containsLoanShr_of_findLoanShr hf ht hr
      have hst_none : Ω.getStaticLoan? ℓ' = none := by
        cases hs : Ω.getStaticLoan? ℓ' with | none => rfl | some ty =>
          exfalso; exact hwf.partialWF.uniqueLoanDefs.loanShr_disj_static ℓ' ⟨ty, hs⟩ hcon
      have hex_none : wit.extShrLoans[ℓ']? = none := hsrCoh.shrSnap_disjStat ℓ' t snap hf ht hr
      refine ⟨by simpa [SymState.withGhostStaticLoans_getStaticLoan?] using Or.inl ⟨hst_none, hex_none⟩, fun gid entry hsg heq => ?_⟩
      have hs' := hcoh.staticSigValid gid entry hsg; rw [heq, hst_none] at hs'; cases hs'
    have hres_nr : ∀ ℓ', e₀.valSym.containsBorrowRes ℓ' = false := fun ℓ' =>
      sp_containsBorrowRes_false_of_hasResBorrow_false (hsrCoh.symB_ok σ₀ hst.1 e₀ hg₀).2.1 ℓ'
    rcases hcoh.symBCoherent σ₀ τ_b hst.1 with
      ⟨e', a_l1, heq, hg', hor', hev_b, heval⟩ | ⟨el, _, _, _, _, _, rfl, _, _, hg', _⟩
    · rw [hg₀] at hg'; cases hg'; rcases hor' with rfl; simp only [cast_eq] at heval
      obtain ⟨extShr, heval'⟩ := oss_evalSymVal_to_empty_ghost_vals wit.extShrLoans heval e₀.noLoans hres_nr hsrCoh.shrSnap_det hdisj
      exact ⟨rfl, fun s τ₀ hs => hcoh.symBPlainSymCoherent σ₀ e₀ hst.2 hg₀ s τ₀ (Or.inl hs), a_l1, extShr, hev_b, heval'⟩
    · rw [hg₀] at hg'; cases hg'
      have hor_sl := hsrCoh.symB_slice_orig σ₀ el e₀ hst.1 hg₀
      have hcon' : ∃ a_l1 extShr, env_exec.vals σ₀ (.slice el) = some a_l1 ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) wit.vals_symB e₀.valSym (.slice el) a_l1 := by
        rcases hcoh.symBCoherent σ₀ (.slice el) hst.1 with ⟨e', a_l1, _, hg'', hor'', hev_b, heval⟩ | ⟨el', len', e', a_arr, a_sl, hsz_eq, hτ, _, _, hg'', hev_b, heval⟩
        · rw [hg₀] at hg''; cases hg''; rcases hor'' with rfl; simp only [cast_eq] at heval
          obtain ⟨extShr, heval'⟩ := oss_evalSymVal_to_empty_ghost_vals wit.extShrLoans heval e₀.noLoans hres_nr hsrCoh.shrSnap_det hdisj
          exact ⟨a_l1, extShr, hev_b, heval'⟩
        · rw [hg₀] at hg''; cases hg''; rw [hor_sl] at hτ; cases hτ
      obtain ⟨a_l1, extShr, hev_b, heval'⟩ := hcon'
      exact ⟨hor_sl, fun s τ₀ hs => hcoh.symBPlainSymCoherent σ₀ e₀ hst.2 hg₀ s τ₀ (Or.inl hs), a_l1, extShr, hev_b, heval'⟩
  icases (splitPending_anonTopBorrowMut_extract sc wit.L wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
      Ω env_exec wit.vals_symB wit.placePin ((wit.F_anon u).atCtx C).atInner ρ_m ℓ τ_m v_inner v_sub
      huns_m hres_m (fun _ _ => rfl) hsym_coh hsymB_coh) $$ [Hval_pay Hfr_in] with
    ⟨%a_m, %⟨hev_m, _⟩, Hpay_m, Hshr_m, Hpins_m⟩
  · subst hv_sub_eq; exact ⟨Hval_pay, Hfr_in⟩
  let her : τ_m.eraseSlotTy = ty_in.eraseSlotTy := sp_hooks_eraseSlotTy_eq_of_eqUpToRegions heq_m
  let a : sc.ctx.carrier ty_in := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her) a_m
  have hev_a : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a :=
    sph_evalSymVal_congr_eqUpToRegions heq_m hsplitOK hnl hnr
      (sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false
        (by rcases hsplitOK with ⟨R, h⟩; exact ⟨R, (sp_splitPendingArgOK_congr_eqUpToRegions (sp_hooks_eqUpToRegions_symm heq_m)).mp h⟩)
        (fun _ _ _ h₁ ty_v h₂ => hnod_shr.2 _ _ _ (sp_nestedBorrowShrAt_congr_eqUpToRegions (sp_hooks_eqUpToRegions_symm heq_m) h₁) ty_v h₂))
      hev_m
  have hbr_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a :=
    sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hborTy a
  have hsr_co := srWit.slotResEraseCoherent hstaticWf.hEraseCoh wit.U (fun _ => True)
  have Hpay : LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a := by
    have hres_in : sc.env.resolve? ty_in = none := hstaticWf.borrowsResolveNone ty_in _ hborTy
    have hlg_in : loanSliceLenGuard sc.ctx (wit.U (wit.L ℓ)) ty_in a :=
      (loanSliceLenGuard_eq_true_of_not_slice sc.ctx (wit.U (wit.L ℓ)) ty_in a fun ⟨e, he⟩ => hnot_slice e he).mpr trivial
    unfold LoanMutSlotPayload at Hpay_m ⊢; rw [hres_m] at Hpay_m; rw [hres_in]
    icases Hpay_m with ⟨_, Hsr_m⟩
    isplitr; · ipureintro; exact hlg_in
    exact hsr_co.1 (.loan ℓ) τ_m ty_in (fun _ _ => heq_m) her a_m $$ Hsr_m
  have hpin_rel : ∀ ℓ_in r j ty' p_in p₀, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in →
      (wit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[0 + j]? = some p₀ →
      ((wit.L ℓ_in) ↦addr p_in) ⊢@{IProp GF} ⌜p_in = p₀⌝ := fun ℓ_in r j ty' p_in p₀ hm hget =>
    hpin_fn ℓ_in r j ty' p_in p₀ hm (by simpa [Nat.zero_add] using hget)
  have hsb_congr : ∀ σ τ_s e, SpNestedSymBAt σ τ_s v_inner ty_in → wit.Γ_symB.get? σ = some e →
      (e.origTy.hasBorrows = false → e.valSym.isPlain = true) ∧
      (e.origTy.hasBorrows = true → ∃ R_e, splitPendingArgOKDag R_e e.valSym e.origTy = true) := fun σ τ_s e hm hg => by
    obtain ⟨_, hbt, hor⟩ := sph_nestedSymBAt_props sc.env.krate wit.Γ_symB hm hsplitOK hOrig
    exact ⟨fun hnb => False.elim (by rw [hor e hg, hbt] at hnb; cases hnb), fun _ => (h5_fn σ τ_s e hm hbt hg).1⟩
  ihave Hshr_in := sph_ownValShrOnly_congr_eqUpToRegions heq_m hvalid hsplitOK hOrig hsb_congr $$ Hshr_m
  icases (sp_hooks_ownValShrOnly_extract_cspiSplitPendingShrReady sc.env wit.L wit.Γ_symB wit.S γt
      ((wit.F_anon u).atCtx C).atInner v_inner ty_in hvalid (by rcases hsplitOK with ⟨R, h⟩; exact h) hOrig) $$ Hshr_in with ⟨%hrdy, Hshr_in'⟩
  ihave Hshr : SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C).atInner v_inner ty_in :=
    OwnValShrOnly_to_SplitPendingValShrOnly sc.env wit.L wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C).atInner v_inner ty_in hvalid hrdy $$ Hshr_in'
  ihave Hpins_in := sph_nestedInnerAddrPins_of_ex_and_coh sc.env.krate wit.L env_exec.innerOrigin wit.placePin ℓ
    v_inner τ_m ty_in (fun _ => 0) (fun _ => 0) heq_m hsplitOK hpin_rel $$ Hpins_m
  have hbot_sub : ⊢@{IProp GF} OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
      (.bot (.ref .erased ty_in .Mut)) τ_sub .bot :=
    (OwnValLoanFrac_bot_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C)
      (.ref .erased ty_in .Mut) τ_sub .bot).mpr .rfl
  icases (Hwand_fr $$ %(.bot (.ref .erased ty_in .Mut)) %.bot hbot_sub) with Hfr_fin
  ihave Han' := Han_close $$ %(C.plug (.bot (.ref .erased ty_in .Mut))) %(repl .bot) (by unfold OwnAnonSlot; rw [hτ_u]; iexact Hfr_fin)
  ihave Hpoly' := Hpoly_close $$ %(C.plug (.bot (.ref .erased ty_in .Mut))) %(repl .bot)
    (by rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon' hτ_u hu_none]; itrivial)
  have hbdp_spec := sp_boxDerefPtrCoherence_of_borrowMut_write_bot sc.env fr sc.localPty? hbor hnoBoxDeref hnoBdp hupd₁
    wit.llbcLoc llbcAnon' (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, .bot, rfl, hsh, rfl, rfl⟩))
  iexists a, ((wit.F_anon u).atCtx C).atInner, wit.llbcLoc, llbcAnon'
  isplitr; · ipureintro; exact ⟨rfl, hev_a, hbr_a, hOrig, hinnerCoh⟩
  isplitl [Hpay]; · iexact Hpay
  isplitl [Hshr]; · iexact Hshr
  isplitl [Hpins_in]
  · iexists srWit; isplitr
    · ipureintro; exact ⟨hsrCoh, hsrCoh.placePin_eq.symm, hwf, hmut, huns, ⟨outerId, idx, .anonHole u C, hloan, hbor, hborTy, hvalid⟩⟩
    · rw [hsrCoh.placePin_eq]; iexact Hpins_in
  isplitl [Hloc]; · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (SymHole.write?_locals_eq hupd₁)]; iexact Hloc
  isplitl [Han']; · rw [hΩ₁_eq]; iexact Han'
  isplitl [Hpoly']; · rw [hΩ₁_eq]; iexact Hpoly'
  isplitl [HanPay']; · iexact HanPay'
  · iapply hbdp_spec; iexact Hbdp

theorem sp_splitPending_detachMutBorrowHole
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hstaticWf : SplitPendingStaticWf sc) :
    ∀ {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
      {Ω Ω₁ : SymState} {env_exec : SymExecEnv sc.ctx} (wit : CharonStateWit sc γt Ω env_exec)
      {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
      (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
      (outerId : AbsId) (idx : Nat)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty_in : SymTy) (v_inner : SymVal)
      (ts : List SplitPendingTarget),
      (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in) →
      h_bor.read? Ω = some (.borrowMut ℓ v_inner) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      ty_in.hasBorrows = true → v_inner.canSplitPendingMut = true →
      boxDerefPtrPlacesInVal v_inner = [] →
      NoBoxDerefIntoMutHole Ω h_bor →
      (ts.map SplitPendingTarget.pipeId).Nodup →
      ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      (∀ t ∈ ts, t.R_reg.Nodup ∧ .erased ∉ t.R_reg) →
      (splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true ∨
        splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true) →
      h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁ →
      StateWF krate sc.opaqueAdts sc.ext Ω →
      SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans →
      CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
      UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω →
      MutLoanSlotTyCoherent sc.env wit.L wit.U Ω →
      (∀ t ∈ ts, ∀ r ∈ t.R_reg,
        Ω.abs.countP (fun A_c => A_c.parents.contains outerId && A_c.regions.contains r) == 1) →
      (∀ t ∈ ts, ∃ A_p, Ω.findAbs? t.pipeId = some A_p ∧ (∀ r ∈ t.R_reg, r ∈ A_p.regions) ∧ outerId ∈ A_p.parents) →
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon -∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω -∗
      wit.callShrBag.inv -∗
      LoanPlaceBounds T wit.loanTy? -∗
      wit.ectx.spWireInv -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (∃ (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
           (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
           (F_loc' : LocalId → BorShrFracMap) (F_anon' : LLBC.Unnamed → BorShrFracMap)
           (anonApp?' : LLBC.Unnamed → Option TyApp),
          ⌜EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
            SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
            SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
            SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in ∧
            (∀ ℓ_phys,
              valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner +
              (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (F_loc' p.1) ℓ_phys v).sum +
              (Ω₁.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (F_anon' p.1) ℓ_phys p.2).sum =
              (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
              (Ω.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum) ∧
            (∀ ℓ_sym,
              valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner +
              (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
              (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
              (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
              (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) ∧
            (∀ ℓ_phys,
              valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v_inner +
              (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
              (Ω₁.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum =
              (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
              (Ω.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum) ∧
            (∀ ℓ_sym,
              (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_loc' p.1) ℓ_sym v).sum +
              (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (F_anon' p.1) ℓ_sym p.2).sum =
              (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
              (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) ∧
            (∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)⌝ ∗
          LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
          SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_bor v_inner ty_in ∗
          spDetachRelayWithWire sc γt Ω env_exec wit ℓ ty_in v_inner ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω₁ ∗
          OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω₁ ∗
          OwnAnonPolyVals sc.env γt wit.anonTy? anonApp?' llbcAnon' Ω₁ ∗
          AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec anonApp?' llbcAnon' ∗
          BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁ ∗
          wit.callShrBag.inv ∗
          (dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in)).spWireInv) := by
  intro γt γf fr Ω Ω₁ env_exec wit srWit hsrCoh outerId idx h_bor ℓ ty_in v_inner ts
    hloan hbor hnotInBor hborTy hvalid hnoBdp hnoBoxDeref htargets_nd htargets_disj htargets_reg hsplitOK
    hupd₁ hwf hcoh hwire huns hmut hcount_pipes hpipe_regs
  let R_all := ts.flatMap SplitPendingTarget.R_reg
  have hsplitOK_ex : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true :=
    ⟨R_all, hsplitOK⟩
  have hredex := hsrCoh.splitPending_redex_coh outerId idx h_bor ℓ ty_in v_inner hloan hbor hborTy hvalid hsplitOK_ex
  have hnr : ∀ ℓ', v_inner.containsBorrowRes ℓ' = false :=
    (sp_valHasNoLoans_of_canSplit v_inner hvalid hredex.1).2
  have hner : SpNoErasedMutRegion v_inner ty_in := hredex.2.2.1
  have hwire_coh_fn := hredex.2.2.2.2.2.2.2.2.2.2.1
  have hnr_old : ∀ ℓ', (SymVal.borrowMut ℓ v_inner).containsBorrowRes ℓ' = false := fun ℓ' => by
    simpa [SymVal.containsBorrowRes] using hnr ℓ'
  have hfrac_all : ∀ F_bor,
      F_bor = (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner →
      (∀ ℓ_phys,
        valShrFracSum wit.S.ownsSnapFn wit.L F_bor ℓ_phys v_inner +
        (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
        (Ω₁.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_phys v).sum +
        (Ω.anons.toList.map fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_phys p.2).sum) ∧
      (∀ ℓ_sym,
        valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_bor ℓ_sym v_inner +
        (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
        (Ω₁.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
        (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) ∧
      (∀ ℓ_phys,
        valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v_inner +
        (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
        (Ω₁.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys v).sum +
        (Ω.anons.toList.map fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_phys p.2).sum) ∧
      (∀ ℓ_sym,
        (Ω₁.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
        (Ω₁.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_sym v).sum +
        (Ω.anons.toList.map fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_sym p.2).sum) := by
    intro F_bor hFb
    cases h_bor with
    | localHole x C =>
      have hroot : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
          Ω₁ = Ω.setLocal x (.live (C.plug (.bot (.ref .erased ty_in .Mut)))) := by
        simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
        cases hx : Ω.getLocal? x with | none => simp [hx] at hbor | some s => cases s with
          | dead _ => simp [hx] at hbor | live v_r =>
            rw [hx, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
      obtain ⟨v_r, hx_get, rfl, hΩ₁_eq⟩ := hroot
      have hp0 := cntExtTreeMap_erase_cons_perm Ω.locals hx_get
      have hp1 := cntExtTreeMap_insert_some_perm Ω.locals (.live (C.plug (.bot (.ref .erased ty_in .Mut)))) hx_get
      have hloc_sum : ∀ f : LocalId × LocalSlot → Rat,
          (Ω₁.locals.toList.map f).sum = f (x, .live (C.plug (.bot (.ref .erased ty_in .Mut)))) + ((Ω.locals.erase x).toList.map f).sum ∧
          (Ω.locals.toList.map f).sum = f (x, .live (C.plug (.borrowMut ℓ v_inner))) + ((Ω.locals.erase x).toList.map f).sum := fun f => by
        rw [hΩ₁_eq]; dsimp only [SymState.setLocal, SymState.eraseLocal] at hp1 hp0 ⊢
        exact ⟨by simpa using (hp1.map f).sum_eq, by simpa using (hp0.map f).sum_eq⟩
      have han_eq : Ω₁.anons = Ω.anons := SymHole.write?_anons_eq hupd₁
      refine ⟨fun ℓ_p => ?_, fun ℓ_s => ?_, fun ℓ_p => ?_, fun ℓ_s => ?_⟩
      · obtain ⟨h1, h0⟩ := hloc_sum fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_loc p.1) ℓ_p v
        rw [h1, h0, han_eq, hFb]; dsimp only
        have hs := sp_valShrFracSum_plug_eq_bot wit.S.ownsSnapFn wit.L ℓ_p ℓ v_inner (.ref .erased ty_in .Mut) C (wit.F_loc x) hnotInBor.2
        grind
      · obtain ⟨h1, h0⟩ := hloc_sum fun p => match p.2 with | .dead _ => 0 | .live v => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_s v
        rw [h1, h0, han_eq, hFb]; dsimp only
        have hs := sp_valShrFracSum_plug_eq_bot (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_s ℓ v_inner (.ref .erased ty_in .Mut) C (wit.F_loc x) hnotInBor.2
        grind
      · obtain ⟨h1, h0⟩ := hloc_sum fun p => match p.2 with | .dead _ => 0 | .live v => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v
        rw [h1, h0, han_eq]; dsimp only
        have hs := sp_valSymBShrFracSum_plug_swap wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.borrowMut ℓ v_inner) (.bot (.ref .erased ty_in .Mut)) C hnotInBor.2
        have hb0 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.borrowMut ℓ v_inner) =
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_inner := by rw [valSymBShrFracSum.eq_def]
        have hb1 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.bot (.ref .erased ty_in .Mut)) = 0 := by rw [valSymBShrFracSum.eq_def]
        grind
      · obtain ⟨h1, h0⟩ := hloc_sum fun p => match p.2 with | .dead _ => 0 | .live v => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_loc p.1) ℓ_s v
        rw [h1, h0, han_eq]; dsimp only
        rw [sp_valResFracSum_plug_eq_bot (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_s hnr_old C (wit.F_loc x) hnotInBor.2]
    | anonHole u C =>
      have hroot : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
          Ω₁ = Ω.setAnon u (C.plug (.bot (.ref .erased ty_in .Mut))) := by
        simp only [SymHole.read?, SymHole.write?] at hbor hupd₁
        cases hu : Ω.getAnon? u with | none => simp [hu] at hbor | some v_r =>
          rw [hu, SymValCtx.extract?_eq_some_iff] at hbor; subst hbor; exact ⟨_, rfl, rfl, hupd₁.symm⟩
      obtain ⟨v_r, hu_get, rfl, hΩ₁_eq⟩ := hroot
      have hp0 := cntExtTreeMap_erase_cons_perm Ω.anons hu_get
      have hp1 := cntExtTreeMap_insert_some_perm Ω.anons (C.plug (.bot (.ref .erased ty_in .Mut))) hu_get
      have han_sum : ∀ f : LLBC.Unnamed × SymVal → Rat,
          (Ω₁.anons.toList.map f).sum = f (u, C.plug (.bot (.ref .erased ty_in .Mut))) + ((Ω.anons.erase u).toList.map f).sum ∧
          (Ω.anons.toList.map f).sum = f (u, C.plug (.borrowMut ℓ v_inner)) + ((Ω.anons.erase u).toList.map f).sum := fun f => by
        rw [hΩ₁_eq]; dsimp only [SymState.setAnon, SymState.eraseAnon] at hp1 hp0 ⊢
        exact ⟨by simpa using (hp1.map f).sum_eq, by simpa using (hp0.map f).sum_eq⟩
      have hloc_eq : Ω₁.locals = Ω.locals := SymHole.write?_locals_eq hupd₁
      refine ⟨fun ℓ_p => ?_, fun ℓ_s => ?_, fun ℓ_p => ?_, fun ℓ_s => ?_⟩
      · obtain ⟨h1, h0⟩ := han_sum fun p => valShrFracSum wit.S.ownsSnapFn wit.L (wit.F_anon p.1) ℓ_p p.2
        rw [h1, h0, hloc_eq, hFb]; dsimp only
        have hs := sp_valShrFracSum_plug_eq_bot wit.S.ownsSnapFn wit.L ℓ_p ℓ v_inner (.ref .erased ty_in .Mut) C (wit.F_anon u) hnotInBor.2
        grind
      · obtain ⟨h1, h0⟩ := han_sum fun p => valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_s p.2
        rw [h1, h0, hloc_eq, hFb]; dsimp only
        have hs := sp_valShrFracSum_plug_eq_bot (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_s ℓ v_inner (.ref .erased ty_in .Mut) C (wit.F_anon u) hnotInBor.2
        grind
      · obtain ⟨h1, h0⟩ := han_sum fun p => valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p p.2
        rw [h1, h0, hloc_eq]; dsimp only
        have hs := sp_valSymBShrFracSum_plug_swap wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.borrowMut ℓ v_inner) (.bot (.ref .erased ty_in .Mut)) C hnotInBor.2
        have hb0 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.borrowMut ℓ v_inner) =
            valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_inner := by rw [valSymBShrFracSum.eq_def]
        have hb1 : valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.bot (.ref .erased ty_in .Mut)) = 0 := by rw [valSymBShrFracSum.eq_def]
        grind
      · obtain ⟨h1, h0⟩ := han_sum fun p => valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (wit.F_anon p.1) ℓ_s p.2
        rw [h1, h0, hloc_eq]; dsimp only
        rw [sp_valResFracSum_plug_eq_bot (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_s hnr_old C (wit.F_anon u) hnotInBor.2]
  have hwire_perm : ∀ t ∈ ts,
      (((wit.ectx.innerOut t.pipeId).filter (fun p => p.1 == env_exec.innerOrigin ℓ && t.R_reg.contains p.2.1 && (ty_in.giveBackSlotTy? [p.2.1]).isSome)).map
        (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ))).Perm (dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in) := fun t ht => by
    obtain ⟨A_p, hfa_p, hregs_p, hpar_p⟩ := hpipe_regs t ht
    exact splitPending_charonWire_hwire_perm hwf.countingWF hwire hloan hborTy hfa_p hpar_p hregs_p
      (htargets_reg t ht) (hcount_pipes t ht)
  letI := Classical.propDecidable
  let isUnpinned : RegionVar → Prop := fun r =>
    (ty_in.giveBackSlotTy? [r]).isSome = true ∧
    ∃ ℓ_in ty' j, SpNestedBorrowMutLeafAt ℓ_in r j ty' v_inner ty_in ∧
      (srWit.placePin (.loanInner (env_exec.innerOrigin ℓ) r))[j]? = none
  let R_act : List RegionVar := R_all.eraseDups.filter (fun r => decide (isUnpinned r))
  have hnd_act : R_act.Nodup := (List.nodup_eraseDups R_all).filter _
  have hr_act_specs : ∀ r ∈ R_act,
      (∀ t ∈ ts, r ∈ t.R_reg → t.pipeId ∈ wit.ectx.spWireActiveAids) ∧
      (ty_in.giveBackSlotTy? [r]).isSome = true ∧
      ∃ γ_w : GName,
        (wit.ectx.spWireCellInv (env_exec.innerOrigin ℓ) r ⊢@{IProp GF} frameMapAuth (GF := GF) γ_w ∅) ∧
        (∀ j p_in, srWit.ticketOf (.loanInner (env_exec.innerOrigin ℓ) r) j p_in ⊢@{IProp GF}
          spWireAgreed (GF := GF) γ_w j p_in) := fun r hr => by
    have hu := of_decide_eq_true (List.mem_filter.mp hr).2
    obtain ⟨hgb, hlex⟩ := hu
    obtain ⟨hAct, γ_w, hcell, htk⟩ := (hwire_coh_fn r hgb).2.2.2.1 hlex
    refine ⟨fun t ht hrt => ?_, hgb, γ_w, hcell, htk⟩
    obtain ⟨A_p, hfa_p, hregs_p, hpar_p⟩ := hpipe_regs t ht
    rw [← os_findAbs?_id hfa_p]
    exact hAct A_p (sp_findAbs?_mem hfa_p) hpar_p (hregs_p r hrt)
  let γMap : RegionVar → Option GName := fun r =>
    if hr : r ∈ R_act then some (Classical.choose (hr_act_specs r hr).2.2) else none
  have hdom : ∀ r, (γMap r).isSome = true → r ∈ R_act := fun r h => by
    dsimp only [γMap] at h; split at h
    · assumption
    · simp at h
  have hleaf_in_Rall : ∀ ℓ_in r j ty' v τ,
      SpNestedBorrowMutLeafAt ℓ_in r j ty' v τ →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoErasedMutRegion v τ →
      (∀ R, (splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) → r ∈ R) ∧
      (τ.giveBackSlotTy? [r]).isSome = true := by
    intro ℓ_in r j ty' v; induction v using SymVal.ind generalizing j with
    | box w ih =>
      intro τ hsp ⟨R, hok⟩ hner; cases τ with
      | pattern b _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
      | box i =>
        obtain ⟨hR, hg⟩ := ih hsp ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
          (by simpa [SpNoErasedMutRegion] using hner)
        exact ⟨fun R' h' => hR R' (by rcases h' with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h),
          by simpa [SymTy.giveBackSlotTy?] using hg⟩
      | _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | borrowMut ℓ₀ w ih =>
      intro τ hsp ⟨R, hok⟩ hner; cases τ with
      | pattern b _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
      | ref ρ i rk => cases rk with
        | Shared => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
        | Mut =>
          rw [SpNestedBorrowMutLeafAt] at hsp
          rcases hsp with ⟨_, rfl, _, _⟩ | ⟨hbt, d, _, hsp'⟩
          · refine ⟨fun R' h' => ?_, by simp [SymTy.giveBackSlotTy?]⟩
            rcases h' with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h
            · exact List.contains_iff_mem.mp h.1.1
            · exact List.contains_iff_mem.mp h.1.1
          · obtain ⟨hR, hg⟩ := ih hsp' ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
              (by simpa [SpNoErasedMutRegion] using hner).2
            refine ⟨fun R' h' => hR R' (by rcases h' with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)), ?_⟩
            rw [SymTy.giveBackSlotTy?]; dsimp only
            by_cases hρ : ([r] : List RegionVar).contains ρ = true
            · simp [hρ]
            · simp [Bool.eq_false_iff.mpr hρ, hg]
      | _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | tuple vs ih =>
      intro τ hsp ⟨R, hok⟩ hner
      obtain ⟨τs, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).1 vs rfl
      rw [SpNestedBorrowMutLeafAt] at hsp
      rcases hsp with ⟨k, hkv, hkt, _, hsp'⟩
      have hvk : vs[k] ∈ vs := List.getElem_mem hkv
      have htk : τs[k] ∈ τs := List.getElem_mem hkt
      have hzm : ∃ hx : vs[k] ∈ vs, (⟨vs[k], hx⟩, τs[k]) ∈ vs.attach.zip τs := by
        refine ⟨hvk, ?_⟩
        rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkv], by simp⟩
      have hok_sub : ∀ R', (splitPendingArgOK R' (.tuple vs) (.tuple τs) = true ∨ splitPendingArgOKDag R' (.tuple vs) (.tuple τs) = true) →
          (splitPendingArgOK R' (vs[k]) (τs[k]) = true ∨ splitPendingArgOKDag R' (vs[k]) (τs[k]) = true) := fun R' h' => by
        rcases h' with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
      have hmem_zip : (vs[k], τs[k]) ∈ vs.zip τs := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hkv, hkt], by simp⟩
      obtain ⟨hR, hg⟩ := ih vs[k] hvk hsp' ⟨R, hok_sub R hok⟩ ((by simpa [SpNoErasedMutRegion] using hner).2 _ hmem_zip)
      obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
      have hne_l : (τs.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun hn => by
        have hf := List.filterMap_eq_nil_iff.mp hn ⟨τs[k], htk⟩ (List.mem_attach _ _)
        rw [hg_eq] at hf; cases hf
      exact ⟨fun R' h' => hR R' (hok_sub R' h'), by rw [SymTy.giveBackSlotTy?]; exact sph_combineTupleBackTys_isSome _ hne_l⟩
    | array et es ih =>
      intro τ hsp ⟨R, hok⟩ hner
      obtain ⟨el, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.1 et es rfl
      rw [SpNestedBorrowMutLeafAt] at hsp; rcases hsp with ⟨k, hke, _, hsp'⟩
      have hek := List.getElem_mem hke
      have hok_sub : ∀ R', (splitPendingArgOK R' (.array et es) (.array el len) = true ∨ splitPendingArgOKDag R' (.array et es) (.array el len) = true) →
          (splitPendingArgOK R' es[k] el = true ∨ splitPendingArgOKDag R' es[k] el = true) := fun R' h' => by
        rcases h' with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨es[k], hek⟩ (List.mem_attach _ _))
      obtain ⟨hR, hg⟩ := ih es[k] hek hsp' ⟨R, hok_sub R hok⟩ ((by simpa [SpNoErasedMutRegion] using hner) _ hek)
      obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
      exact ⟨fun R' h' => hR R' (hok_sub R' h'), by simp [SymTy.giveBackSlotTy?, hg_eq]⟩
    | slice et es ih =>
      intro τ hsp ⟨R, hok⟩ hner
      obtain ⟨el, rfl⟩ := (sp_splitPendingArgOK_container_shape ⟨R, hok⟩).2.2.2 et es rfl
      rw [SpNestedBorrowMutLeafAt] at hsp; rcases hsp with ⟨k, hke, _, hsp'⟩
      have hek := List.getElem_mem hke
      have hok_sub : ∀ R', (splitPendingArgOK R' (.slice et es) (.slice el) = true ∨ splitPendingArgOKDag R' (.slice et es) (.slice el) = true) →
          (splitPendingArgOK R' es[k] el = true ∨ splitPendingArgOKDag R' es[k] el = true) := fun R' h' => by
        rcases h' with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨es[k], hek⟩ (List.mem_attach _ _))
      obtain ⟨hR, hg⟩ := ih es[k] hek hsp' ⟨R, hok_sub R hok⟩ ((by simpa [SpNoErasedMutRegion] using hner) _ hek)
      obtain ⟨g, hg_eq⟩ := Option.isSome_iff_exists.mp hg
      exact ⟨fun R' h' => hR R' (hok_sub R' h'), by simp [SymTy.giveBackSlotTy?, hg_eq]⟩
    | _ =>
      intro τ hsp _ _; exfalso
      cases τ <;> simp [SpNestedBorrowMutLeafAt] at hsp
  iintro Hloc Han Hpoly HanPay Hbdp Hbag #Hlb HwireInv
  icases (spWireInv_split_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts ty_in htargets_nd hwire_perm) $$ HwireInv with
    ⟨HwireInv', Hcells⟩
  have hauth_all : ([∗list] t ∈ ts,
      if t.pipeId ∈ wit.ectx.spWireActiveAids then
        [∗list] p ∈ dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in,
          match p.1 with
          | .loanInner o' r => wit.ectx.spWireCellInv o' r
          | _ => iprop(emp)
      else iprop(emp)) ⊢@{IProp GF}
      spWireAuthMap (GF := GF) R_act γMap (fun _ => ∅) := by
    let cellAuth : RegionVar → IProp GF := fun r =>
      if r ∈ R_act then match γMap r with | some γ_w => frameMapAuth (GF := GF) γ_w ∅ | none => iprop(emp) else iprop(emp)
    have hstep_t : ∀ t ∈ ts,
        (if t.pipeId ∈ wit.ectx.spWireActiveAids then
          [∗list] p ∈ dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in,
            match p.1 with
            | .loanInner o' r => wit.ectx.spWireCellInv o' r
            | _ => iprop(emp)
         else iprop(emp)) ⊢@{IProp GF} [∗list] r ∈ t.R_reg, cellAuth r := fun t ht => by
      have aux : ∀ rs : List RegionVar,
          (∀ r ∈ rs, r ∈ R_act → t.pipeId ∈ wit.ectx.spWireActiveAids) →
          (if t.pipeId ∈ wit.ectx.spWireActiveAids then
            [∗list] p ∈ dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) rs ty_in,
              match p.1 with | .loanInner o' r => wit.ectx.spWireCellInv o' r | _ => iprop(emp)
           else iprop(emp)) ⊢@{IProp GF} [∗list] r ∈ rs, cellAuth r := by
        intro rs; induction rs with
        | nil => intro _; iintro _; itrivial
        | cons r rs ihr =>
          intro hrs
          by_cases hm_act : r ∈ R_act
          · have hmem_w : t.pipeId ∈ wit.ectx.spWireActiveAids := hrs r (.head _) hm_act
            have hgb_r := (hr_act_specs r hm_act).2.1
            obtain ⟨τ_s, hgb_eq⟩ := Option.isSome_iff_exists.mp hgb_r
            simp only [hmem_w, ↓reduceIte, dagSplitPending_wireKeys, List.filterMap_cons, hgb_eq,
              Option.map_some, BigSepL.bigSepL_cons]
            iintro ⟨Hr, Htl⟩
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            isplitl [Hr]
            · dsimp only [cellAuth]; simp only [hm_act, ↓reduceIte, γMap]
              exact (Classical.choose_spec (hr_act_specs r hm_act).2.2).1 $$ Hr
            · exact ihr (fun z hz => hrs z (.tail _ hz)) $$ (by simp only [hmem_w, ↓reduceIte]; exact Htl)
          · iintro H
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
            isplitr; · dsimp only [cellAuth]; simp only [hm_act, ↓reduceIte]; itrivial
            · apply (ihr (fun z hz => hrs z (.tail _ hz))) $$ [H]
              by_cases hw : t.pipeId ∈ wit.ectx.spWireActiveAids
              · simp only [hw, ↓reduceIte, dagSplitPending_wireKeys, List.filterMap_cons] at H ⊢
                cases ty_in.giveBackSlotTy? [r] with
                | none => exact H
                | some τ_s => simp only [Option.map_some] at H; icases H with ⟨_, Htl⟩; iexact Htl
              · simp only [hw, Bool.false_eq_true, ↓reduceIte]; itrivial
      exact aux t.R_reg (fun r hr hact => (hr_act_specs r hact).1 t ht hr)
    have h1 : ([∗list] t ∈ ts,
        if t.pipeId ∈ wit.ectx.spWireActiveAids then
          [∗list] p ∈ dagSplitPending_wireKeys (env_exec.innerOrigin ℓ) t.R_reg ty_in,
            match p.1 with | .loanInner o' r => wit.ectx.spWireCellInv o' r | _ => iprop(emp)
        else iprop(emp)) ⊢@{IProp GF} [∗list] r ∈ R_all, cellAuth r := by
      refine (BigSepL.bigSepL_mono (fun _ t ht => hstep_t t ht)).trans ?_
      dsimp only [R_all]; induction ts with | nil => exact .rfl | cons t ts' iht =>
        simp only [List.flatMap_cons, BigSepL.bigSepL_cons]
        exact (BI.sep_mono .rfl iht).trans (BigSepL.bigSepL_append (PROP := IProp GF)).2
    have hpick : ∀ (ks xs : List RegionVar), ks.Nodup → (∀ k ∈ ks, k ∈ xs) →
        ([∗list] x ∈ xs, cellAuth x) ⊢@{IProp GF} [∗list] k ∈ ks, cellAuth k := by
      intro ks; induction ks with
      | nil => intro _ _ _; iintro _; itrivial
      | cons k ks' ihk =>
        intro xs hnd_k hsub
        rw [List.nodup_cons] at hnd_k
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem (hsub k (.head _))
        iintro H
        icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨Hpre, Hcons⟩
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hk, Hpost⟩
        ihave Hrest := (BigSepL.bigSepL_append (PROP := IProp GF)).2 $$ [Hpre Hpost]; · iframe Hpre Hpost
        have hsub' : ∀ z ∈ ks', z ∈ pre ++ post := fun z hz => by
          have hm := hsub z (.tail _ hz)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with h1 | rfl | h2; exact Or.inl h1; exact absurd hz hnd_k.1; exact Or.inr h2
        ihave Htl := ihk (pre ++ post) hnd_k.2 hsub' $$ Hrest
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hk Htl
    refine h1.trans ((hpick R_act R_all hnd_act (fun r hr => List.mem_eraseDups.mp (List.mem_filter.mp hr).1)).trans ?_)
    apply BigSepL.bigSepL_mono; intro _ r hr
    dsimp only [cellAuth]; simp only [List.mem_of_getElem? hr, ↓reduceIte]; exact .rfl
  ihave Hauth := hauth_all $$ Hcells
  have hfin : LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ (a : sc.ctx.carrier ty_in) (F_bor : BorShrFracMap)
         (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
        ⌜F_bor = (match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_inner ty_in a ∧
          SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty_in a ∧
          SymBOrigTyOk sc.env.krate wit.Γ_symB v_inner ty_in ∧
          SpInnerBorrowMutCoherent sc wit.L wit.U Ω v_inner ty_in⌝ ∗
        LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty_in a ∗
        SplitPendingValShrOnly sc.env.krate wit.L wit.Γ_symB wit.S γt F_bor v_inner ty_in ∗
        spDetachRelay sc γt Ω env_exec wit ℓ ty_in v_inner ∗
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω₁ ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' Ω₁ ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω₁ ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω₁ env_exec wit.anonApp? llbcAnon' ∗
        BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω₁) := by
    cases h_bor with
    | localHole x C =>
      exact sph_localOrModeB_extract hstaticWf hwf hcoh hsrCoh huns hmut hloan hbor hnotInBor hborTy hvalid hnoBdp
        hnoBoxDeref hsplitOK_ex hupd₁ (Or.inl ⟨x, C, rfl⟩) $$ Hloc Han Hpoly HanPay Hbdp Hlb
    | anonHole u C =>
      cases hu : wit.anonApp? u with
      | some t_u =>
        exact sph_localOrModeB_extract hstaticWf hwf hcoh hsrCoh huns hmut hloan hbor hnotInBor hborTy hvalid hnoBdp
          hnoBoxDeref hsplitOK_ex hupd₁ (Or.inr ⟨u, C, t_u, rfl, hu⟩) $$ Hloc Han Hpoly HanPay Hbdp Hlb
      | none =>
        exact sph_modeA_extract hstaticWf hwf hcoh hsrCoh huns hmut hloan hbor hnotInBor hborTy hvalid hnoBdp
          hnoBoxDeref hsplitOK_ex hupd₁ hu $$ Hloc Han Hpoly HanPay Hbdp Hlb
  unfold LUpd1 LUpd; iintro Hframe Hpool
  imod (hfin $$ Hframe Hpool) with ⟨Hframe', Hpool', %a, %F_bor, %llbcLoc', %llbcAnon',
    %⟨hFb, hev, hbr, hOrig, hInCoh⟩, Hpay, Hshr, Hrel, Hloc', Han', Hpoly', HanPay', #Hbdp'⟩
  icases Hrel with ⟨%srWit₀, _, Hpins⟩
  unfold NestedInnerAddrPins at Hpins
  have hgb_of_nz : ∀ {r : RegionVar} {τ : SymTy}, spWireOrigLeafCount r τ ≠ 0 →
      r ≠ .erased ∧ τ.containsRegion r = true ∧ (τ.giveBackSlotTy? [r]).isSome = true := by
    intro r τ hnz; induction τ using SymTy.ind with
    | pattern b _ ih | box b ih =>
      obtain ⟨h1, h2, h3⟩ := ih hnz
      exact ⟨h1, by simpa [SymTy.containsRegion] using h2, by simpa [SymTy.giveBackSlotTy?] using h3⟩
    | ref ρ inner rk ih => cases rk with
      | Shared => simp [spWireOrigLeafCount] at hnz
      | Mut =>
        rw [spWireOrigLeafCount] at hnz; by_cases hρ : (ρ != .erased && ρ == r) = true
        · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hρ
          obtain ⟨hne, rfl⟩ := hρ
          exact ⟨hne, by simp [SymTy.containsRegion, hne], by simp [SymTy.giveBackSlotTy?]⟩
        · have hbf : (ρ != .erased && ρ == r) = false := Bool.eq_false_iff.mpr hρ
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hnz
          obtain ⟨h1, h2, h3⟩ := ih hnz
          refine ⟨h1, by simp [SymTy.containsRegion, h2], ?_⟩
          rw [SymTy.giveBackSlotTy?]; dsimp only; split; rfl; exact h3
    | tuple elems ih =>
      rw [spWireOrigLeafCount] at hnz
      have hex : ∃ e ∈ elems, spWireOrigLeafCount r e ≠ 0 := by
        by_contra hn; apply hnz; rw [List.sum_eq_zero_iff]; intro n hn_m
        simp only [List.mem_map] at hn_m; rcases hn_m with ⟨⟨e, he⟩, _, rfl⟩
        by_contra hc; exact hn ⟨e, he, hc⟩
      rcases hex with ⟨e, he, hne⟩; obtain ⟨h1, h2, h3⟩ := ih e he hne
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
      refine ⟨h1, ?_, ?_⟩
      · simp only [SymTy.containsRegion, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨e, he, h2⟩
      · rw [SymTy.giveBackSlotTy?]
        exact sph_combineTupleBackTys_isSome _ fun hn => by
          have hf := List.filterMap_eq_nil_iff.mp hn ⟨e, he⟩ (List.mem_attach _ _); rw [hs] at hf; cases hf
    | array el len ih =>
      rw [spWireOrigLeafCount] at hnz
      have hne : spWireOrigLeafCount r el ≠ 0 := fun h0 => hnz (by simp [h0])
      obtain ⟨h1, h2, h3⟩ := ih hne; obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
      exact ⟨h1, by simpa [SymTy.containsRegion] using h2, by simp [SymTy.giveBackSlotTy?, hs]⟩
    | _ => simp [spWireOrigLeafCount] at hnz
  have hgb_lift : ∀ {r : RegionVar} {σ : SymId} {ty_s : SymTy} {v : SymVal} {τ : SymTy},
      SpNestedSymBAt σ ty_s v τ → (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      (ty_s.giveBackSlotTy? [r]).isSome = true → (τ.giveBackSlotTy? [r]).isSome = true := by
    intro r σ ty_s v τ hm hok hgb; induction hm with
    | here => exact hgb
    | @box _ ty₀ _ ih =>
      rcases hok with ⟨R, hok⟩
      exact by simpa [SymTy.giveBackSlotTy?] using ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩ hgb
    | @borrowMut ρ₀ _ _ ty₀ _ ih =>
      rcases hok with ⟨R, hok⟩
      have h1 := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩ hgb
      rw [SymTy.giveBackSlotTy?]; dsimp only; split; rfl; exact h1
    | @tuple vs ts vᵢ tᵢ hzm _ ih =>
      rcases hok with ⟨R, hok⟩
      have hlen : vs.length = ts.length := by rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
      have hza : ∃ hx : vᵢ ∈ vs, (⟨vᵢ, hx⟩, tᵢ) ∈ vs.attach.zip ts := by
        clear hok hgb ih; induction vs generalizing ts with | nil => cases hzm | cons x xs ihx => cases ts with | nil => cases hzm | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hzm ⊢
          rcases hzm with ⟨rfl, rfl⟩ | htl; exact ⟨.head _, .head _⟩
          obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
      have h1 := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hza.choose_spec)⟩ hgb
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h1
      rw [SymTy.giveBackSlotTy?]
      exact sph_combineTupleBackTys_isSome _ fun hn => by
        have hf := List.filterMap_eq_nil_iff.mp hn ⟨tᵢ, (List.of_mem_zip hzm).2⟩ (List.mem_attach _ _); rw [hs] at hf; cases hf
    | @array et es len eᵢ ty₀ hm_e _ ih =>
      rcases hok with ⟨R, hok⟩
      have h1 := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))⟩ hgb
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h1; simp [SymTy.giveBackSlotTy?, hs]
    | @slice et es eᵢ ty₀ hm_e _ ih =>
      rcases hok with ⟨R, hok⟩
      have h1 := ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨eᵢ, hm_e⟩ (List.mem_attach _ _))⟩ hgb
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h1; simp [SymTy.giveBackSlotTy?, hs]
  have hpin_symB : ∀ r σ ty_s, symValContainsSymBTy σ ty_s v_inner → spWireOrigLeafCount r ty_s ≠ 0 →
      wit.placePin (.loanInner (env_exec.innerOrigin ℓ) r) = [] := fun r σ ty_s hb hnz => by
    have hsp := sph_nestedSymBAt_of_symValContainsSymBTy hb hsplitOK_ex
    obtain ⟨_, hc, hgb_s⟩ := hgb_of_nz hnz
    have hgb_in := hgb_lift hsp hsplitOK_ex hgb_s
    rw [hsrCoh.placePin_eq]
    exact (hwire_coh_fn r hgb_in).2.2.1 σ ty_s hsp hc |>.2.2.2.2.2.2
  imod (spInsertUnpinnedWireTokens R_act hnd_act sc.env.krate wit.L env_exec.innerOrigin wit.placePin γMap ℓ hdom
      v_inner ty_in (fun _ => 0) (fun _ => 0) (fun _ => ∅) (fun _ _ _ _ _ => rfl)
      hpin_symB (fun _ => Or.inr rfl) hsplitOK_ex $$ Hauth Hpins) with
    ⟨%mMap', _, _, Hpins_agreed⟩
  imodintro
  iframe Hframe' Hpool'
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfrac_all F_bor hFb
  iexists a, F_bor, llbcLoc', llbcAnon', wit.F_loc, wit.F_anon, wit.anonApp?
  isplitr; · ipureintro; exact ⟨hev, hbr, hOrig, hInCoh, hf1, hf2, hf3, hf4, fun _ _ h => h⟩
  isplitl [Hpay]; · iexact Hpay
  isplitl [Hshr]; · iexact Hshr
  isplitl [Hpins_agreed]
  · iexists srWit, γMap; isplitr
    · ipureintro
      refine ⟨hsrCoh, hsrCoh.placePin_eq.symm, hwf, hmut, huns, hOrig,
        ⟨outerId, idx, h_bor, hloan, hbor, hborTy, hvalid⟩, fun ℓ_in r j ty' hsp hnone => ?_⟩
      obtain ⟨hR, hgb⟩ := hleaf_in_Rall ℓ_in r j ty' v_inner ty_in hsp hsplitOK_ex hner
      have hr_act : r ∈ R_act := List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (hR R_all hsplitOK),
        decide_eq_true ⟨hgb, ℓ_in, ty', j, hsp, hnone⟩⟩
      exact ⟨Classical.choose (hr_act_specs r hr_act).2.2, by dsimp only [γMap]; simp [hr_act],
        (Classical.choose_spec (hr_act_specs r hr_act).2.2).2⟩
    · exact Hpins_agreed
  iframe Hloc' Han' Hpoly' HanPay' Hbdp' Hbag HwireInv'

end SplitPendingInstSection1

/-! ## Section 2: Lockstep `OwnWireOrigAt` / `splitPendingPostMap` Relay (`relaySingle` & `relayMulti`) -/

section SplitPendingInstSection2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Direct outer-abstraction relay discharge whenever `outerEs.flatMap absOutKeysOfEntry = []`
    (holding whenever `(splitPendingByTy{,Dag} R v_inner ty_in).1.hasBorrows = false`). -/
theorem splitPending_relayOuter_of_outKeys_nil
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (outerEs : List AbsProjEntry) (m_out : SlotValMap sc.ctx)
    (hnil : outerEs.flatMap absOutKeysOfEntry = []) :
    ⊢@{IProp GF} iprop(emp) -∗
      |={⊤}=> WireSlotBag sc.env sc.ctx sc.bridge L γt slotRes U
        (outerEs.flatMap absOutKeysOfEntry) m_out := by
  iintro Hemp
  iapply (hrelay_outer_of_outKeys_nil sc.env sc.ctx sc.bridge L γt slotRes U outerEs m_out hnil)
  iexact Hemp

/-- Concrete pipe-leaf `.borrowMut ℓ_in (.ignored ty')` relay step for `relaySingle` / `relayMulti`:
    unfolds `slotRes (.loanInner o r)` via `CharonSlotResWit.wire_equiv` at
    `wireOrig? (.loanInner o r) = some (r, .ref r ty' .Mut)` and pairs it with
    `((L ℓ_in) ↦addr p_in)` via `OwnStateSlotRes.m50_relay_leaf_borrowMut` to produce
    `SlotResEntry (.loan ℓ_in) ty' m_post`. -/
theorem splitPending_relayLeaf_of_slotResWit
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (w : CharonSlotResWit sc.env sc.ctx sc.bridge L γt slotRes)
    (o : LLBC.Loan) (r : RegionVar) (ℓ_in : LLBC.Loan) (p_in : MrPlace)
    (ty' τ_slot : SymTy) (a_slot : sc.ctx.carrier τ_slot)
    {H_U : HiTyRel T GF Eff pc}
    (hwOrig : w.wireOrig? (.loanInner o r) = some (r, .ref r ty' .Mut))
    (hpin : (w.placePin (.loanInner o r)).head? = some p_in)
    (hnb : ty'.hasBorrows = false)
    (hres : sc.env.resolve? ty' = some H_U)
    (he : τ_slot.eraseSlotTy = ty'.eraseSlotTy)
    (hU : match ovsStripPatternsCore ty' with | .slice _ => U (L ℓ_in) = none | _ => True)
    (m_post : SlotValMap sc.ctx)
    (hm_get : m_post.getTyped? (.loan ℓ_in) ty' =
      some (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot))
    (hrel_a : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge ty'
      (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot)) :
    ((L ℓ_in) ↦addr p_in) -∗
    slotRes (.loanInner o r) τ_slot a_slot -∗
      SlotResEntry sc.env sc.ctx sc.bridge L γt slotRes U (.loan ℓ_in) ty' m_post := by
  have he_er : τ_slot.eraseSlotTy.eraseSlotTy = ty'.eraseSlotTy :=
    (oss_eraseSlotTy_idem τ_slot).trans he
  let a_er : sc.ctx.carrier τ_slot.eraseSlotTy :=
    cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem τ_slot).symm) a_slot
  have hcast_eq :
      cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he_er) a_er =
        cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq he) a_slot := by
    apply eq_of_heq
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  iintro #Haddr Hsr
  ihave Hwire := (w.wire_equiv o r τ_slot a_slot).1 $$ Hsr
  have hleaf_eq :
      OwnWireSlotRes sc.env sc.ctx sc.bridge w.opaqueSpec γt
        (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r))
        (w.ticketOf (.loanInner o r)) (w.wireOuterLoanOf (.loanInner o r))
        (w.wireOrig? (.loanInner o r)) (w.placePin (.loanInner o r)) τ_slot a_slot =
      OwnWireLeafRes sc.env sc.ctx sc.bridge w.opaqueSpec γt
        (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r))
        (some p_in) (w.ticketOf (.loanInner o r) 0) ty' τ_slot.eraseSlotTy a_er
        (w.wireOuterLoanOf (.loanInner o r)) := by
    unfold OwnWireSlotRes OwnWireSlotResBody
    rw [hwOrig]
    dsimp only [OwnWireOrigAt]
    rw [OwnWireOrigAtStep.eq_def]
    simp only [beq_self_eq_true, ↓reduceIte, hpin]
    rfl
  ihave Hleaf : OwnWireLeafRes sc.env sc.ctx sc.bridge w.opaqueSpec γt
      (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r))
      (some p_in) (w.ticketOf (.loanInner o r) 0) ty' τ_slot.eraseSlotTy a_er
      (w.wireOuterLoanOf (.loanInner o r)) $$ [Hwire] := by
    rw [← hleaf_eq]; iexact Hwire
  iapply (m50_relay_leaf_borrowMut sc.env sc.ctx sc.bridge w.opaqueSpec L γt slotRes U
    (w.shrPoolOf (.loanInner o r)) (w.subTicketOf (.loanInner o r))
    (w.ticketOf (.loanInner o r) 0) ℓ_in p_in ty' τ_slot.eraseSlotTy a_er
    hnb hres he_er hU m_post
    (by rw [hcast_eq]; exact hm_get)
    (by rw [hcast_eq]; exact hrel_a)
    (w.wireOuterLoanOf (.loanInner o r))) $$ Haddr Hleaf

private theorem sph_splitPendingByTyDag_nil_of_disj_reg_gen {R_all R_reg : List RegionVar} :
    ∀ {v : SymVal} {ty : SymTy},
      splitPendingArgOKDag R_all v ty = true → ty.containsAnyRegion R_reg = false →
      (splitPendingByTyDag R_reg v ty).2 = [] := by
  intro v; induction v using SymVal.ind with
  | symB σ ty_s => intro ty _ hnc; rw [splitPendingByTyDag]; simp [hnc]
  | borrowMut _ w ih =>
    intro ty hok hnc; cases ty with | ref ρ' ty' rk => cases rk with | Shared => simp [splitPendingArgOKDag] at hok | Mut =>
      rw [splitPendingByTyDag]; dsimp only
      simp only [SymTy.containsAnyRegion, Bool.or_eq_false_iff, Bool.not_eq_true'] at hnc
      have hrc : R_reg.contains ρ' = false := by
        cases h0 : R_reg.contains ρ' with | false => rfl | true => exfalso; have := hnc.1; simp only [SymTy.containsRegion] at this; split at this <;> simp_all
      simp only [hrc, Bool.false_eq_true, ↓reduceIte]
      exact ih (by simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok; exact hok.2) hnc.2
    | _ => simp [splitPendingArgOKDag] at hok
  | borrowShr _ _ =>
    intro ty hok hnc; cases ty with | ref ρ' ty' rk => cases rk with | Mut => simp [splitPendingArgOKDag] at hok | Shared =>
      rw [splitPendingByTyDag]; dsimp only
      simp only [SymTy.containsAnyRegion, Bool.or_eq_false_iff, Bool.not_eq_true'] at hnc
      have hrc : R_reg.contains ρ' = false := by
        cases h0 : R_reg.contains ρ' with | false => rfl | true => exfalso; have := hnc.1; simp only [SymTy.containsRegion] at this; split at this <;> simp_all
      simp [hrc]
    | _ => simp [splitPendingArgOKDag] at hok
  | box w ih =>
    intro ty hok hnc; cases ty with | box ty' =>
      rw [splitPendingByTyDag]; exact ih (by simpa [splitPendingArgOKDag] using hok) (by simpa [SymTy.containsAnyRegion] using hnc)
    | _ => simp [splitPendingArgOKDag] at hok
  | tuple vs ih =>
    intro ty hok hnc; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape (Or.inr hok)).1 vs rfl
    rw [splitPendingByTyDag]; dsimp only; rw [List.flatten_eq_nil_iff]; intro xs hxs
    simp only [List.mem_map] at hxs; rcases hxs with ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, hm, rfl⟩
    have hok' : splitPendingArgOKDag R_all vᵢ tᵢ = true := by simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 _ hm
    have htᵢ : tᵢ ∈ ts := (List.of_mem_zip hm).2
    have hnc' : tᵢ.containsAnyRegion R_reg = false := by
      simp only [SymTy.containsAnyRegion, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnc
      exact hnc ⟨tᵢ, htᵢ⟩
    exact ih vᵢ hvᵢ hok' hnc'
  | array _ es ih =>
    intro ty hok hnc; obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape (Or.inr hok)).2.2.1 _ es rfl
    rw [splitPendingByTyDag]; dsimp only; rw [List.flatten_eq_nil_iff]; intro xs hxs
    simp only [List.mem_map] at hxs; rcases hxs with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he (by simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok; exact hok.2 ⟨e, he⟩ (List.mem_attach _ _))
      (by simpa [SymTy.containsAnyRegion] using hnc)
  | slice _ es ih =>
    intro ty hok hnc; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape (Or.inr hok)).2.2.2 _ es rfl
    rw [splitPendingByTyDag]; dsimp only; rw [List.flatten_eq_nil_iff]; intro xs hxs
    simp only [List.mem_map] at hxs; rcases hxs with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he (by simp only [splitPendingArgOKDag, List.all_eq_true] at hok; exact hok ⟨e, he⟩ (List.mem_attach _ _))
      (by simpa [SymTy.containsAnyRegion] using hnc)
  | _ => intro _ _ _; simp [splitPendingByTyDag]

theorem sph_interpAbsOutEntries_of_pipeLists
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (wit : CharonStateWit sc γt Ω env_exec)
    (m_post : SlotValMap sc.ctx) (R_reg : List RegionVar)
    (hR_nd : R_reg.Nodup) (hR_ne : .erased ∉ R_reg)
    (R_all : List RegionVar := R_reg) :
    ∀ {isDag : Bool} {v : SymVal} {ty : SymTy} {fs : List AbsEntryFrac},
      (if isDag then splitPendingArgOKDag R_all v ty else splitPendingArgOK R_all v ty) = true →
      (isDag = true → splitPendingTargetNoOverlap R_reg v ty = true) →
      (if isDag then (splitPendingByTyDag R_reg v ty).2 else (splitPendingByTy R_reg v ty).2).length = fs.length →
      ([∗list] r ∈ R_reg,
        ([∗list] p ∈ spPipeBorrowMutsAt r v ty, SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2 m_post) ∗
        ([∗list] q ∈ spPipeProjSymsAt r v ty,
          match q.2.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
          | none => iprop(emp))) ⊢@{IProp GF}
      InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
        m_post (if isDag then (splitPendingByTyDag R_reg v ty).2 else (splitPendingByTy R_reg v ty).2) fs := by
  intro isDag v ty fs hok hnoOv hlen_fs
  let entryOfR : RegionVar → SymVal → SymTy → IProp GF := fun r v₀ ty₀ =>
    iprop(([∗list] p ∈ spPipeBorrowMutsAt r v₀ ty₀, SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan p.1) p.2 m_post) ∗
      ([∗list] q ∈ spPipeProjSymsAt r v₀ ty₀,
        match q.2.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
        | none => iprop(emp)))
  have hsingle_entry : ∀ e : AbsProjEntry, ∀ f : AbsEntryFrac,
      InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e f =
      InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked := by
    intro e f; cases e <;> rfl
  have hzip_ign : ∀ (es : List AbsProjEntry) (fs' : List AbsEntryFrac), es.length = fs'.length →
      ([∗list] p ∈ es.zip fs', InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post p.1 p.2) ⊣⊢@{IProp GF}
      ([∗list] e ∈ es, InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked) := by
    intro es fs' hl; induction es generalizing fs' with
    | nil => cases fs' <;> try simp at hl; exact .rfl
    | cons e es ihe => cases fs' with | nil => simp at hl | cons f fs' =>
      refine BigSepL.bigSepL_cons.trans (.trans (BI.sep_mono ?_ (ihe fs' (Nat.succ.inj hl))) BigSepL.bigSepL_cons.symm)
      rw [hsingle_entry]
  have hcore : ∀ (v₀ : SymVal) (ty₀ : SymTy),
      (if isDag then splitPendingArgOKDag R_all v₀ ty₀ else splitPendingArgOK R_all v₀ ty₀) = true →
      (isDag = true → splitPendingTargetNoOverlap R_reg v₀ ty₀ = true) →
      ([∗list] r ∈ R_reg, entryOfR r v₀ ty₀) ⊢@{IProp GF}
      ([∗list] e ∈ (if isDag then (splitPendingByTyDag R_reg v₀ ty₀).2 else (splitPendingByTy R_reg v₀ ty₀).2),
        InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked) := by
    intro v₀; induction v₀ using SymVal.ind with
    | symB σ ty_s =>
      intro ty₀ hok₀ _
      have heq : ty_s = ty₀ := by
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok₀ <;> exact hok₀.1
      subst heq
      have hsplit_eq : (if isDag then (splitPendingByTyDag R_reg (.symB σ ty_s) ty_s).2 else (splitPendingByTy R_reg (.symB σ ty_s) ty_s).2) =
          if ty_s.containsAnyRegion R_reg then [.projBorrows σ ty_s (R_reg.filter ty_s.containsRegion)] else [] := by
        cases isDag <;> rfl
      rw [hsplit_eq]
      by_cases hca : ty_s.containsAnyRegion R_reg = true
      · simp only [hca, ↓reduceIte, BigSepL.bigSepL_singleton]
        unfold InterpAbsOutEntry
        have hstep_r : ∀ (rs : List RegionVar), (∀ r ∈ rs, r ≠ .erased) →
            ([∗list] r ∈ rs, entryOfR r (.symB σ ty_s) ty_s) ⊢@{IProp GF}
            ([∗list] r ∈ rs.filter ty_s.containsRegion,
              match ty_s.giveBackSlotTy? [r] with
              | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj σ r) τ_s m_post
              | none => iprop(emp)) := by
          intro rs hrs; induction rs with
          | nil => exact .rfl
          | cons r rs ihr =>
            simp only [List.filter_cons]
            refine BigSepL.bigSepL_cons.1.trans ?_
            iintro ⟨Hr, Htl⟩
            ihave Htl' := ihr (fun z hz => hrs z (.tail _ hz)) $$ Htl
            dsimp only [entryOfR, spPipeBorrowMutsAt, spPipeProjSymsAt] at Hr
            by_cases hcr : ty_s.containsRegion r = true
            · simp only [hcr, ↓reduceIte]
              iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
              isplitr [Htl']; · cases hgb : (ty_s.giveBackSlotTy? [r]).isSome with
                | false =>
                  have hn : ty_s.giveBackSlotTy? [r] = none := by cases h0 : ty_s.giveBackSlotTy? [r] <;> simp_all
                  rw [hn]; itrivial
                | true =>
                  simp only [hgb, ↓reduceIte, BigSepL.bigSepL_singleton] at Hr
                  icases Hr with ⟨_, Hq⟩; iexact Hq
              · iexact Htl'
            · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte]; iexact Htl'
        exact hstep_r R_reg (fun r hr he => hR_ne (he ▸ hr))
      · simp only [Bool.eq_false_iff.mpr hca, Bool.false_eq_true, ↓reduceIte, BigSepL.bigSepL_nil]; iintro _; itrivial
    | borrowMut ℓ_in w ih =>
      intro ty₀ hok₀ hno₀
      cases ty₀ with
      | ref ρ' ty' rk => cases rk with | Shared => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok₀ | Mut =>
        have hok_w : (if isDag then splitPendingArgOKDag R_all w ty' else splitPendingArgOK R_all w ty') = true := by
          cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at hok₀ <;> exact hok₀.2
        have hno_w : isDag = true → splitPendingTargetNoOverlap R_reg w ty' = true := fun his => by
          simpa [splitPendingTargetNoOverlap] using hno₀ his
        by_cases hρ : R_reg.contains ρ' = true
        · have hmem_ρ : ρ' ∈ R_reg := List.contains_iff_mem.mp hρ
          have hsplit_eq : (if isDag then (splitPendingByTyDag R_reg (.borrowMut ℓ_in w) (.ref ρ' ty' .Mut)).2
              else (splitPendingByTy R_reg (.borrowMut ℓ_in w) (.ref ρ' ty' .Mut)).2) = [.borrowMut ℓ_in (.ignored ty')] := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true]
            · simp [splitPendingByTy, hρ]
            · have hno' := hno₀ rfl; simp only [splitPendingTargetNoOverlap, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, hρ, true_implies] at hno'
              have hdisj := Bool.eq_false_iff.mp hno'.1
              simp [splitPendingByTyDag, hρ, sph_splitPendingByTyDag_nil_of_disj_reg_gen hok_w hdisj]
          rw [hsplit_eq, BigSepL.bigSepL_singleton]
          unfold InterpAbsOutEntry; simp only [SymVal.absBorrowMutPointeeTy?]
          have hex : ∀ rs : List RegionVar, ρ' ∈ rs →
              ([∗list] r ∈ rs, entryOfR r (.borrowMut ℓ_in w) (.ref ρ' ty' .Mut)) ⊢@{IProp GF}
              SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ_in) ty' m_post := by
            intro rs hm; iintro H
            icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ H with Hr
            dsimp only [entryOfR, spPipeBorrowMutsAt] at Hr
            simp only [beq_self_eq_true, ↓reduceIte, BigSepL.bigSepL_singleton] at Hr
            icases Hr with ⟨⟨Hp, _⟩, _⟩; iexact Hp
          exact hex R_reg hmem_ρ
        · have hcf : R_reg.contains ρ' = false := Bool.eq_false_iff.mpr hρ
          have hsplit_eq : (if isDag then (splitPendingByTyDag R_reg (.borrowMut ℓ_in w) (.ref ρ' ty' .Mut)).2
              else (splitPendingByTy R_reg (.borrowMut ℓ_in w) (.ref ρ' ty' .Mut)).2) =
              (if isDag then (splitPendingByTyDag R_reg w ty').2 else (splitPendingByTy R_reg w ty').2) := by
            cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, hcf]
          rw [hsplit_eq]
          refine (BigSepL.bigSepL_mono (fun _ r hr => ?_)).trans (ih hok_w hno_w)
          have hne : ρ' ≠ r := fun heq => hρ (heq ▸ (List.contains_iff_mem.mpr (List.mem_of_getElem? hr)))
          dsimp only [entryOfR, spPipeBorrowMutsAt, spPipeProjSymsAt]; simp [beq_false_of_ne hne]; exact .rfl
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok₀
    | borrowShr ℓ_s ty_v =>
      intro ty₀ hok₀ _
      cases ty₀ with | ref ρ' ty' rk => cases rk with | Mut => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok₀ | Shared =>
        iintro _; cases isDag <;> simp only [splitPendingByTy, splitPendingByTyDag] <;> split <;>
          first | (rw [BigSepL.bigSepL_nil]; itrivial) | (rw [BigSepL.bigSepL_singleton]; unfold InterpAbsOutEntry; itrivial)
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok₀
    | box w ih =>
      intro ty₀ hok₀ hno₀; cases ty₀ with
      | box ty' =>
        have hok_w : (if isDag then splitPendingArgOKDag R_all w ty' else splitPendingArgOK R_all w ty') = true := by
          cases isDag <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using hok₀
        have hno_w : isDag = true → splitPendingTargetNoOverlap R_reg w ty' = true := fun his => by
          simpa [splitPendingTargetNoOverlap] using hno₀ his
        have hsp_eq : (if isDag then (splitPendingByTyDag R_reg (.box w) (.box ty')).2 else (splitPendingByTy R_reg (.box w) (.box ty')).2) =
            (if isDag then (splitPendingByTyDag R_reg w ty').2 else (splitPendingByTy R_reg w ty').2) := by
          cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag]
        rw [hsp_eq]; exact (BigSepL.bigSepL_mono (fun _ _ _ => by dsimp only [entryOfR, spPipeBorrowMutsAt, spPipeProjSymsAt]; exact .rfl)).trans (ih hok_w hno_w)
      | _ => cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag] at hok₀
    | tuple vs ih =>
      intro ty₀ hok₀ hno₀; obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape (by cases isDag <;> [left; right] <;> exact hok₀)).1 vs rfl
      have hlist : ∀ (ps : List (SymVal × SymTy)), (∀ p ∈ ps, p.1 ∈ vs) →
          (∀ p ∈ ps, (if isDag then splitPendingArgOKDag R_all p.1 p.2 else splitPendingArgOK R_all p.1 p.2) = true) →
          (isDag = true → ∀ p ∈ ps, splitPendingTargetNoOverlap R_reg p.1 p.2 = true) →
          ([∗list] r ∈ R_reg,
            ([∗list] x ∈ (ps.flatMap fun p => spPipeBorrowMutsAt r p.1 p.2), SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan x.1) x.2 m_post) ∗
            ([∗list] q ∈ (ps.flatMap fun p => spPipeProjSymsAt r p.1 p.2),
              match q.2.giveBackSlotTy? [r] with
              | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
              | none => iprop(emp))) ⊢@{IProp GF}
          ([∗list] e ∈ (ps.flatMap fun p => if isDag then (splitPendingByTyDag R_reg p.1 p.2).2 else (splitPendingByTy R_reg p.1 p.2).2),
            InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked) := by
        intro ps hsub hok_p hno_p; induction ps with
        | nil => simp; iintro _; itrivial
        | cons p ps ihp =>
          simp only [List.flatMap_cons]
          have hhd := ih p.1 (hsub p (.head _)) (hok_p p (.head _)) (fun h => hno_p h p (.head _))
          have htl := ihp (fun z hz => hsub z (.tail _ hz)) (fun z hz => hok_p z (.tail _ hz)) (fun h z hz => hno_p h z (.tail _ hz))
          have hsp_r : ([∗list] r ∈ R_reg,
              ([∗list] x ∈ (spPipeBorrowMutsAt r p.1 p.2 ++ ps.flatMap fun q => spPipeBorrowMutsAt r q.1 q.2), _) ∗
              ([∗list] q ∈ (spPipeProjSymsAt r p.1 p.2 ++ ps.flatMap fun q => spPipeProjSymsAt r q.1 q.2), _)) ⊢@{IProp GF}
              ([∗list] r ∈ R_reg, entryOfR r p.1 p.2) ∗ ([∗list] r ∈ R_reg,
                ([∗list] x ∈ (ps.flatMap fun q => spPipeBorrowMutsAt r q.1 q.2), _) ∗
                ([∗list] q ∈ (ps.flatMap fun q => spPipeProjSymsAt r q.1 q.2), _)) := by
            rw [← BigSepL.bigSepL_sep]
            apply BigSepL.bigSepL_mono; intro _ r _
            iintro ⟨Hb, Hp⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hb with ⟨Hb1, Hb2⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp with ⟨Hp1, Hp2⟩
            iframe Hb1 Hp1 Hb2 Hp2
          refine hsp_r.trans ((BI.sep_mono hhd htl).trans (BigSepL.bigSepL_append (PROP := IProp GF)).2)
      have hsp_eq : (if isDag then (splitPendingByTyDag R_reg (.tuple vs) (.tuple ts)).2 else (splitPendingByTy R_reg (.tuple vs) (.tuple ts)).2) =
          (vs.zip ts).flatMap fun p => if isDag then (splitPendingByTyDag R_reg p.1 p.2).2 else (splitPendingByTy R_reg p.1 p.2).2 := by
        clear hlist ih hok₀ hno₀
        have hz : ((vs.attach.zip ts).map fun p => (if isDag then splitPendingByTyDag R_reg p.1.1 p.2 else splitPendingByTy R_reg p.1.1 p.2).2).flatten =
            (vs.zip ts).flatMap fun p => if isDag then (splitPendingByTyDag R_reg p.1 p.2).2 else (splitPendingByTy R_reg p.1 p.2).2 := by
          induction vs generalizing ts with | nil => cases ts <;> rfl | cons x xs ihx => cases ts with | nil => rfl | cons y ys =>
            simp only [List.attach_cons, List.zip_cons_cons, List.map_cons, List.flatten_cons, List.flatMap_cons, List.zip_map_left, List.map_map, Function.comp_def]
            congr 1; exact ihx (Nat.succ.inj hlen)
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def] <;> exact hz
      rw [hsp_eq]
      refine (BigSepL.bigSepL_mono (fun _ _ _ => .rfl)).trans (hlist (vs.zip ts) (fun p hp => (List.of_mem_zip hp).1) ?_ ?_)
      · intro ⟨vᵢ, tᵢ⟩ hm
        have hzm : ∃ hx : vᵢ ∈ vs, (⟨vᵢ, hx⟩, tᵢ) ∈ vs.attach.zip ts := by
          clear hok₀ hno₀ hsp_eq hlist ih; induction vs generalizing ts with | nil => cases hm | cons x xs ihx => cases ts with | nil => cases hm | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hm ⊢
            rcases hm with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
        cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok₀ <;> exact hok₀.2 _ hzm.choose_spec
      · intro his ⟨vᵢ, tᵢ⟩ hm; subst his
        have hzm : ∃ hx : vᵢ ∈ vs, (⟨vᵢ, hx⟩, tᵢ) ∈ vs.attach.zip ts := by
          clear hok₀ hno₀ hsp_eq hlist ih; induction vs generalizing ts with | nil => cases hm | cons x xs ihx => cases ts with | nil => cases hm | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hm ⊢
            rcases hm with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
        have hno' := hno₀ rfl; simp only [splitPendingTargetNoOverlap, List.all_eq_true] at hno'; exact hno' _ hzm.choose_spec
    | array _ es ih =>
      intro ty₀ hok₀ hno₀; obtain ⟨el, len, rfl, _⟩ := (sp_sc_argOK_container_shape (by cases isDag <;> [left; right] <;> exact hok₀)).2.2.1 _ es rfl
      have hlist : ∀ (gs : List SymVal), (∀ g ∈ gs, g ∈ es) →
          ([∗list] r ∈ R_reg,
            ([∗list] x ∈ (gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan x.1) x.2 m_post) ∗
            ([∗list] q ∈ (gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el),
              match q.2.giveBackSlotTy? [r] with
              | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
              | none => iprop(emp))) ⊢@{IProp GF}
          ([∗list] e ∈ (gs.flatMap fun vᵢ => if isDag then (splitPendingByTyDag R_reg vᵢ el).2 else (splitPendingByTy R_reg vᵢ el).2),
            InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked) := by
        intro gs hsub; induction gs with
        | nil => simp; iintro _; itrivial
        | cons g gs ihg =>
          simp only [List.flatMap_cons]
          have hok_g : (if isDag then splitPendingArgOKDag R_all g el else splitPendingArgOK R_all g el) = true := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok₀ <;>
              exact hok₀.2 ⟨g, hsub g (.head _)⟩ (List.mem_attach _ _)
          have hno_g : isDag = true → splitPendingTargetNoOverlap R_reg g el = true := fun his => by
            subst his; have h := hno₀ rfl; simp only [splitPendingTargetNoOverlap, List.all_eq_true] at h; exact h ⟨g, hsub g (.head _)⟩ (List.mem_attach _ _)
          have hhd := ih g (hsub g (.head _)) hok_g hno_g
          have htl := ihg (fun z hz => hsub z (.tail _ hz))
          have hsp_r : ([∗list] r ∈ R_reg,
              ([∗list] x ∈ (spPipeBorrowMutsAt r g el ++ gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), _) ∗
              ([∗list] q ∈ (spPipeProjSymsAt r g el ++ gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el), _)) ⊢@{IProp GF}
              ([∗list] r ∈ R_reg, entryOfR r g el) ∗ ([∗list] r ∈ R_reg,
                ([∗list] x ∈ (gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), _) ∗
                ([∗list] q ∈ (gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el), _)) := by
            rw [← BigSepL.bigSepL_sep]; apply BigSepL.bigSepL_mono; intro _ r _; iintro ⟨Hb, Hp⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hb with ⟨Hb1, Hb2⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp with ⟨Hp1, Hp2⟩
            iframe Hb1 Hp1 Hb2 Hp2
          exact hsp_r.trans ((BI.sep_mono hhd htl).trans (BigSepL.bigSepL_append (PROP := IProp GF)).2)
      have hsp_eq : (if isDag then (splitPendingByTyDag R_reg (.array _ es) (.array el len)).2 else (splitPendingByTy R_reg (.array _ es) (.array el len)).2) =
          es.flatMap fun vᵢ => if isDag then (splitPendingByTyDag R_reg vᵢ el).2 else (splitPendingByTy R_reg vᵢ el).2 := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def, List.flatMap_eq_flatten_map]
      rw [hsp_eq]; exact hlist es fun _ h => h
    | slice _ es ih =>
      intro ty₀ hok₀ hno₀; obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape (by cases isDag <;> [left; right] <;> exact hok₀)).2.2.2 _ es rfl
      have hlist : ∀ (gs : List SymVal), (∀ g ∈ gs, g ∈ es) →
          ([∗list] r ∈ R_reg,
            ([∗list] x ∈ (gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan x.1) x.2 m_post) ∗
            ([∗list] q ∈ (gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el),
              match q.2.giveBackSlotTy? [r] with
              | some τ_s => SlotResEntry sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.proj q.1 r) τ_s m_post
              | none => iprop(emp))) ⊢@{IProp GF}
          ([∗list] e ∈ (gs.flatMap fun vᵢ => if isDag then (splitPendingByTyDag R_reg vᵢ el).2 else (splitPendingByTy R_reg vᵢ el).2),
            InterpAbsOutEntry sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U m_post e .parked) := by
        intro gs hsub; induction gs with
        | nil => simp; iintro _; itrivial
        | cons g gs ihg =>
          simp only [List.flatMap_cons]
          have hok_g : (if isDag then splitPendingArgOKDag R_all g el else splitPendingArgOK R_all g el) = true := by
            cases isDag <;> simp only [↓reduceIte, Bool.false_eq_true, splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at hok₀ <;>
              exact hok₀ ⟨g, hsub g (.head _)⟩ (List.mem_attach _ _)
          have hno_g : isDag = true → splitPendingTargetNoOverlap R_reg g el = true := fun his => by
            subst his; have h := hno₀ rfl; simp only [splitPendingTargetNoOverlap, List.all_eq_true] at h; exact h ⟨g, hsub g (.head _)⟩ (List.mem_attach _ _)
          have hhd := ih g (hsub g (.head _)) hok_g hno_g
          have htl := ihg (fun z hz => hsub z (.tail _ hz))
          have hsp_r : ([∗list] r ∈ R_reg,
              ([∗list] x ∈ (spPipeBorrowMutsAt r g el ++ gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), _) ∗
              ([∗list] q ∈ (spPipeProjSymsAt r g el ++ gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el), _)) ⊢@{IProp GF}
              ([∗list] r ∈ R_reg, entryOfR r g el) ∗ ([∗list] r ∈ R_reg,
                ([∗list] x ∈ (gs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ el), _) ∗
                ([∗list] q ∈ (gs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ el), _)) := by
            rw [← BigSepL.bigSepL_sep]; apply BigSepL.bigSepL_mono; intro _ r _; iintro ⟨Hb, Hp⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hb with ⟨Hb1, Hb2⟩
            icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hp with ⟨Hp1, Hp2⟩
            iframe Hb1 Hp1 Hb2 Hp2
          exact hsp_r.trans ((BI.sep_mono hhd htl).trans (BigSepL.bigSepL_append (PROP := IProp GF)).2)
      have hsp_eq : (if isDag then (splitPendingByTyDag R_reg (.slice _ es) (.slice el)).2 else (splitPendingByTy R_reg (.slice _ es) (.slice el)).2) =
          es.flatMap fun vᵢ => if isDag then (splitPendingByTyDag R_reg vᵢ el).2 else (splitPendingByTy R_reg vᵢ el).2 := by
        cases isDag <;> simp [splitPendingByTy, splitPendingByTyDag, List.map_map, Function.comp_def, List.flatMap_eq_flatten_map]
      rw [hsp_eq]; exact hlist es fun _ h => h
    | _ =>
      intro ty₀ hok₀ _; cases ty₀ <;>
        (cases isDag <;> simp [splitPendingArgOK, splitPendingArgOKDag, splitPendingByTy, splitPendingByTyDag] at hok₀ ⊢; iintro _; itrivial)
  unfold InterpAbsOutEntries; iintro H
  isplitr; · ipureintro; exact hlen_fs
  iapply (hzip_ign _ fs hlen_fs).2; iapply (hcore v ty hok hnoOv); iexact H

theorem sph_ownWireOrigAt_mono {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool₁ shrPool₂ : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket₁ subTicket₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket₁ ticket₂ : Nat → MrPlace → IProp GF) (ℓ_outer₁ ℓ_outer₂ : LLBC.Loan) (r : RegionVar)
    (baseIdx : Nat)
    (hshr : shrPool₁ = shrPool₂)
    (hsub : ∀ ρ k p, subTicket₁ ρ ℓ_outer₁ k p ⊢@{IProp GF} subTicket₂ ρ ℓ_outer₁ k p)
    (htk : ∀ j p, ticket₁ (baseIdx + j) p ⊢@{IProp GF} ticket₂ j p)
    (hℓ : ℓ_outer₁ = ℓ_outer₂) :
    ∀ (fuel k : Nat) (ty_orig : SymTy) (pins : List MrPlace) (τ_er : SymTy) (a_er : sc.ctx.carrier τ_er),
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel (baseIdx + k) ty_orig pins τ_er a_er).1 ⊢@{IProp GF}
        (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₂ subTicket₂ ticket₂ ℓ_outer₂ r fuel k ty_orig [] τ_er a_er).1 ∧
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel (baseIdx + k) ty_orig pins τ_er a_er).2.1 =
        baseIdx + (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₂ subTicket₂ ticket₂ ℓ_outer₂ r fuel k ty_orig [] τ_er a_er).2.1 := by
  subst hshr hℓ
  have hleaf_sub : ∀ (p_pin? : Option MrPlace) (j : Nat) (innerU τ_slot : SymTy) (a_slot : sc.ctx.carrier τ_slot),
      OwnWireLeafRes sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ p_pin? (ticket₁ (baseIdx + j)) innerU τ_slot a_slot ℓ_outer₁ ⊢@{IProp GF}
      OwnWireLeafRes sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ none (ticket₂ j) innerU τ_slot a_slot ℓ_outer₁ := by
    intro p_pin? j innerU τ_slot a_slot
    unfold OwnWireLeafRes
    by_cases hnb : innerU.hasBorrows = false
    · simp only [hnb, Bool.not_false, ↓reduceIte]
      split
      · by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
        · simp only [he, ↓reduceDIte]
          iintro ⟨%p_in, %v_in, %a_hi, %⟨hal, _, hrel⟩, Hown, #Hinb, Htk⟩
          iexists p_in, v_in, a_hi; isplitr; · ipureintro; exact ⟨hal, fun _ h => by cases h, hrel⟩
          isplitl [Hown]; · iexact Hown; isplitr; · iexact Hinb; exact htk j p_in $$ Htk
        · simp only [he, ↓reduceDIte]; exact .rfl
      · exact .rfl
    · have hbt : innerU.hasBorrows = true := Bool.eq_true_of_not_eq_false hnb
      simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases he : τ_slot.eraseSlotTy = innerU.eraseSlotTy
      · simp only [he, ↓reduceDIte]
        iintro ⟨%p_in, %H_pt, %mv_pt, %ty_pt, %⟨hal, _, hty⟩, Hpts, #Hinb, Htk, Hnest⟩
        iexists p_in, H_pt, mv_pt, ty_pt; isplitr; · ipureintro; exact ⟨hal, fun _ h => by cases h, hty⟩
        isplitl [Hpts]; · iexact Hpts; isplitr; · iexact Hinb
        isplitl [Htk]; · exact htk j p_in $$ Htk
        · exact sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool₁ subTicket₁ subTicket₂ γt ℓ_outer₁ hsub 32 innerU _ mv_pt ty_pt (fun _ => 0) $$ Hnest
      · simp only [he, ↓reduceDIte]; exact .rfl
  intro fuel; induction fuel with
  | zero =>
    intro k ty_orig pins τ_er a_er
    rw [OwnWireOrigAtStep.eq_def, OwnWireOrigAtStep.eq_def]; exact ⟨.rfl, rfl⟩
  | succ fuel' ih =>
    have htup : ∀ (k : Nat) (es : List SymTy) (vs : List (Σ τ, sc.ctx.carrier τ)) (pins : List MrPlace),
        (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) es vs pins).1 ⊢@{IProp GF}
          (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k es vs []).1 ∧
        (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) es vs pins).2.1 =
          baseIdx + (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k es vs []).2.1 := by
      intro k es; induction es generalizing k with
      | nil => intro vs pins; cases vs <;> (rw [OwnWireOrigAtTuple.eq_def, OwnWireOrigAtTuple.eq_def]; exact ⟨.rfl, rfl⟩)
      | cons e es ihe =>
        intro vs pins; cases vs with
        | nil => rw [OwnWireOrigAtTuple.eq_def, OwnWireOrigAtTuple.eq_def]; exact ⟨.rfl, rfl⟩
        | cons va vs =>
          rcases va with ⟨τᵢ, aᵢ⟩
          rw [OwnWireOrigAtTuple.eq_def, OwnWireOrigAtTuple.eq_def]; dsimp only
          have h1 := ih k e pins τᵢ aᵢ
          have hidx_eq : (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) e pins τᵢ aᵢ).2.1 =
              baseIdx + (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k e [] τᵢ aᵢ).2.1 := h1.2
          have h2 := ihe (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k e [] τᵢ aᵢ).2.1 vs
            (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) e pins τᵢ aᵢ).2.2
          rw [← hidx_eq] at h2
          exact ⟨BI.sep_mono h1.1 h2.1, h2.2⟩
    have hseq : ∀ (elem elem_er : SymTy) (k : Nat) (xs : List (sc.ctx.carrier elem_er)) (pins : List MrPlace),
        (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' elem elem_er (baseIdx + k) xs pins).1 ⊢@{IProp GF}
          (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' elem elem_er k xs []).1 ∧
        (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' elem elem_er (baseIdx + k) xs pins).2.1 =
          baseIdx + (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' elem elem_er k xs []).2.1 := by
      intro elem elem_er k xs; induction xs generalizing k with
      | nil => intro pins; rw [OwnWireOrigAtSeq.eq_def, OwnWireOrigAtSeq.eq_def]; exact ⟨.rfl, rfl⟩
      | cons x xs ihx =>
        intro pins; rw [OwnWireOrigAtSeq.eq_def, OwnWireOrigAtSeq.eq_def]; dsimp only
        have h1 := ih k elem pins elem_er x
        have hidx_eq : (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) elem pins elem_er x).2.1 =
            baseIdx + (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k elem [] elem_er x).2.1 := h1.2
        have h2 := ihx (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₂ ticket₂ ℓ_outer₁ r fuel' k elem [] elem_er x).2.1
          (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool₁ subTicket₁ ticket₁ ℓ_outer₁ r fuel' (baseIdx + k) elem pins elem_er x).2.2
        rw [← hidx_eq] at h2
        exact ⟨BI.sep_mono h1.1 h2.1, h2.2⟩
    intro k ty_orig pins τ_er a_er
    rw [OwnWireOrigAtStep.eq_def, OwnWireOrigAtStep.eq_def]; dsimp only
    cases ty_orig with
    | pattern base _ | box base => exact ih k base pins τ_er a_er
    | ref ρ innerU rk =>
      cases rk with
      | Shared => exact ⟨.rfl, rfl⟩
      | Mut =>
        dsimp only; split
        · exact ⟨hleaf_sub pins.head? k innerU τ_er a_er, by simp [Nat.add_assoc]⟩
        · exact ih k innerU pins τ_er a_er
    | tuple elems =>
      dsimp only
      cases elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome) with
      | nil => exact ⟨.rfl, rfl⟩
      | cons e₀ rest =>
        cases rest with
        | nil => exact ih k e₀ pins τ_er a_er
        | cons e₂ es =>
          cases τ_er with
          | tuple ts =>
            dsimp only; split
            · exact htup k (e₀ :: e₂ :: es) (unpackRightProd sc.ctx ts (cast (sc.ctx.carrier_tuple ts) a_er)) pins
            · exact ⟨.rfl, rfl⟩
          | _ => exact ⟨.rfl, rfl⟩
    | array elem len =>
      cases τ_er with
      | array elem_er len' =>
        dsimp only; split
        · exact hseq elem elem_er k _ pins
        · exact ⟨.rfl, rfl⟩
      | _ => exact ⟨.rfl, rfl⟩
    | slice elem =>
      cases τ_er with
      | slice elem_er => exact hseq elem elem_er k _ pins
      | _ => exact ⟨.rfl, rfl⟩
    | adt id rs ts cs trs =>
      dsimp only; split
      · rename_i he
        cases hext : extractProjAdtMutSlotsAt sc.env.krate sc.ctx r 32 (.adt id rs ts cs trs)
            (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (by rw [he]; exact oss_eraseSlotTy_idem _)) a_er) with
        | none => exact ⟨.rfl, rfl⟩
        | some extracted =>
          refine ⟨BigSepL.bigSepL_mono fun j p _ => ?_, by simp [Nat.add_assoc]⟩
          rw [show baseIdx + k + j = baseIdx + (k + j) by omega]
          exact hleaf_sub (pins[j]?) (k + j) p.1 p.1 p.2
      · cases structFieldSymTys? sc.env.krate id rs ts cs trs with
        | none => exact ⟨.rfl, rfl⟩
        | some fieldTys =>
          cases fieldTys.filter (fun ty => (ty.giveBackSlotTy? [r]).isSome) with
          | cons ty_f rest => cases rest with
            | nil => exact ih k ty_f pins τ_er a_er
            | cons _ _ => exact ⟨.rfl, rfl⟩
          | nil => exact ⟨.rfl, rfl⟩
    | _ => exact ⟨.rfl, rfl⟩

theorem sph_nestedInnerWireAgreedPins_persistent
    (krateEnv : Crate) (L io : LLBC.Loan → LLBC.Loan)
    (placePin : BackSlotKey → List MrPlace) (γMap : RegionVar → Option GName) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (ni : RegionVar → Nat),
      Persistent (PROP := IProp GF) (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni v τ).1 := by
  have hlist : ∀ (vs : List SymVal) (τs : List SymTy) (ni : RegionVar → Nat),
      (∀ v ∈ vs, ∀ τ' ni', Persistent (PROP := IProp GF) (NestedInnerWireAgreedPinsStep (GF := GF) krateEnv L io placePin γMap ℓ_outer ni' v τ').1) →
      Persistent (PROP := IProp GF) (NestedInnerWireAgreedPinsList (GF := GF) krateEnv L io placePin γMap ℓ_outer ni vs τs).1 := by
    intro vs; induction vs with
    | nil => intro τs ni _; cases τs <;> (rw [NestedInnerWireAgreedPinsList.eq_def]; infer_instance)
    | cons v vs ihv =>
      intro τs ni hih; cases τs with
      | nil => rw [NestedInnerWireAgreedPinsList.eq_def]; infer_instance
      | cons τ τs =>
        rw [NestedInnerWireAgreedPinsList.eq_def]; dsimp only
        exact @BI.sep_persistent _ _ _ (hih v (.head _) τ ni) (ihv τs _ fun z hz => hih z (.tail _ hz))
  intro v; induction v using SymVal.ind with
  | box w ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | box i _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ih i ni
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | borrowMut ℓ_in w ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | ref r i rk _ =>
      cases rk with
      | Shared => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
      | Mut =>
        intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; dsimp only
        have hp_here : Persistent (PROP := IProp GF)
            (match (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
             | some p_in => iprop((L ℓ_in) ↦addr p_in)
             | none => iprop(∃ p_in : MrPlace, (L ℓ_in) ↦addr p_in ∗
                 match γMap r with | some γ_w => spWireAgreed (GF := GF) γ_w (ni r) p_in | none => iprop(emp))) := by
          cases (placePin (.loanInner (io ℓ_outer) r))[ni r]? with
          | some _ => infer_instance
          | none =>
            have hinst : ∀ p_in, Persistent (PROP := IProp GF)
                (iprop((L ℓ_in) ↦addr p_in ∗ match γMap r with | some γ_w => spWireAgreed (GF := GF) γ_w (ni r) p_in | none => iprop(emp))) := fun p_in => by
              cases γMap r with | some _ => unfold spWireAgreed; infer_instance | none => infer_instance
            infer_instance
        cases i.hasBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp_here
        · simp only [↓reduceIte]; exact @BI.sep_persistent _ _ _ hp_here (ih i _)
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | tuple vs ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | tuple τs _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact hlist vs τs ni fun z hz => ih z hz
    | adt id rs ts cs trs _ =>
      intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; dsimp only
      cases structFieldSymTys? krateEnv id rs ts cs trs <;> first | infer_instance | exact hlist vs _ ni fun z hz => ih z hz
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | variant tyId vid disc vs ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | adt id rs ts cs trs _ =>
      intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; dsimp only
      split
      · cases enumVariantFieldSymTys? krateEnv id vid disc rs ts cs trs <;> first | infer_instance | exact hlist vs _ ni fun z hz => ih z hz
      · infer_instance
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | array _ es ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | array el _ _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact hlist es (es.map fun _ => el) ni fun z hz => ih z hz
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | slice _ es ih =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | slice el _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact hlist es (es.map fun _ => el) ni fun z hz => ih z hz
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | symB _ _ =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | ref _ _ rk _ => cases rk <;> (intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance)
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance
  | _ =>
    intro τ; induction τ using SymTy.ind with
    | pattern _ _ ihp => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; exact ihp ni
    | ref _ _ rk _ => cases rk <;> (intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance)
    | _ => intro ni; rw [NestedInnerWireAgreedPinsStep.eq_def]; infer_instance

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_splitPendingRelayAtSlot_preserves_not_mem
    (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    ∀ (fuel : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      (ty.giveBackSlotTy? [r]).isSome = true →
      (∀ ℓ' ty', k = .loan ℓ' → (ℓ', ty') ∉ spPipeBorrowMutsAt r v ty) →
      (∀ σ' r', k = .proj σ' r' → r' ≠ r ∨ ∀ τ_s, (σ', τ_s) ∉ spPipeProjSymsAt r v ty) →
      splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc k = acc k := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ acc _ _ _ _; rfl
  | succ fuel' ih =>
    intro v ty slotTy a_slot acc k hgb hnl hnp
    cases v <;> cases ty <;> try exact (by dsimp only [splitPendingRelayAtSlot]; rfl)
    case borrowMut.ref ℓ_in w ρ' ty' rk =>
      cases rk with
      | Shared => rfl
      | Mut =>
        dsimp only [splitPendingRelayAtSlot]; split
        · rename_i hρ; have hρ' : ρ' = r := beq_iff_eq.mp hρ; subst hρ'
          split
          · simp only [SlotValMap.insert]
            by_cases hk : k = .loan ℓ_in
            · exfalso; exact absurd (.head _) (hnl ℓ_in ty' hk |> fun h => by simpa [spPipeBorrowMutsAt] using h)
            · simp [beq_false_of_ne hk]
          · rfl
        · rename_i hρ
          have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by
            rw [SymTy.giveBackSlotTy?] at hgb; dsimp only at hgb
            have hne : ρ' ≠ r := fun heq => hρ (beq_iff_eq.mpr heq)
            have hcf : ([r] : List RegionVar).contains ρ' = false := by simp [List.contains, hne]
            simpa [hcf] using hgb
          exact ih w ty' slotTy a_slot acc k hgb'
            (fun ℓ' ty₀ hk hm => hnl ℓ' ty₀ hk (by simpa [spPipeBorrowMutsAt, hρ] using hm))
            (fun σ' r' hk => by
              rcases hnp σ' r' hk with hne | hnin
              · exact Or.inl hne
              · exact Or.inr fun τ_s hm => hnin τ_s (by simpa [spPipeProjSymsAt, hρ] using hm))
    case symB.scalar σ' _ | symB.tuple σ' _ | symB.array σ' _ _ | symB.slice σ' _ | symB.adt σ' _ _ _ _
       | symB.box σ' _ | symB.ref σ' _ _ | symB.rawPtr σ' _ | symB.fnDef σ' _ | symB.fnPtr σ' _
       | symB.typeVar σ' _ | symB.traitType σ' _ | symB.never | symB.pattern σ' _ _ =>
      dsimp only [splitPendingRelayAtSlot]; split
      · by_cases hk : k = .proj σ' r
        · subst hk; rcases hnp σ' r rfl with hne | hnin
          · exact absurd rfl hne
          · exfalso; exact hnin _ (by simp [spPipeProjSymsAt, hgb])
        · simp [SlotValMap.insert, beq_false_of_ne hk]
      · rfl
    case box.box w ty' =>
      exact ih w ty' slotTy a_slot acc k (by simpa [SymTy.giveBackSlotTy?] using hgb) hnl hnp
    case box.pattern w base _ =>
      exact ih (.box w) base slotTy a_slot acc k (by simpa [SymTy.giveBackSlotTy?] using hgb) hnl hnp
    case tuple.tuple vs ts =>
      dsimp only [splitPendingRelayAtSlot]
      cases takeSlotArgForTuple? ctx r ts slotTy a_slot with
      | none => rfl
      | some slotVals =>
        let activePairs := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
        have hfold : ∀ (ps : List ((SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ))) (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs.zip ts ∧ (p.1.2.giveBackSlotTy? [r]).isSome = true) →
            (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r fuel' vᵢ tᵢ sTy aᵢ mAcc) m0) k = m0 k := by
          intro ps m0 hps; induction ps generalizing m0 with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldl_cons]
            have hm := (hps p (.head _)).1; have hgb_p := (hps p (.head _)).2
            rw [ihp _ (fun z hz => hps z (.tail _ hz))]
            exact ih p.1.1 p.1.2 p.2.1 p.2.2 m0 k hgb_p
              (fun ℓ' ty' hk hmem => hnl ℓ' ty' hk (by rw [spPipeBorrowMutsAt, List.mem_flatMap]; exact ⟨p.1, hm, hmem⟩))
              (fun σ' r' hk => by
                rcases hnp σ' r' hk with hne | hnin
                · exact Or.inl hne
                · exact Or.inr fun τ_s hmem => hnin τ_s (by rw [spPipeProjSymsAt, List.mem_flatMap]; exact ⟨p.1, hm, hmem⟩))
        exact hfold (activePairs.zip slotVals) acc fun p hp => List.mem_filter.mp (List.of_mem_zip hp).1
    case array.array _ vs ty' len =>
      cases slotTy with
      | array t_s len' =>
        dsimp only [splitPendingRelayAtSlot]
        have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by
          rw [SymTy.giveBackSlotTy?] at hgb; cases h : ty'.giveBackSlotTy? [r] <;> simp [h] at hgb; rfl
        have hfold : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs) →
            (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ mAcc) m0) k = m0 k := by
          intro ps m0 hps; induction ps generalizing m0 with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldl_cons]; rw [ihp _ (fun z hz => hps z (.tail _ hz))]
            exact ih p.1 ty' t_s p.2 m0 k hgb'
              (fun ℓ' ty'' hk hmem => hnl ℓ' ty'' hk (by rw [spPipeBorrowMutsAt, List.mem_flatMap]; exact ⟨p.1, hps p (.head _), hmem⟩))
              (fun σ' r' hk => by
                rcases hnp σ' r' hk with hne | hnin
                · exact Or.inl hne
                · exact Or.inr fun τ_s hmem => hnin τ_s (by rw [spPipeProjSymsAt, List.mem_flatMap]; exact ⟨p.1, hps p (.head _), hmem⟩))
        exact hfold (vs.zip (cast (ctx.carrier_array t_s len') a_slot)) acc fun p hp => (List.of_mem_zip hp).1
      | _ => rfl
    case slice.slice _ vs ty' =>
      cases slotTy with
      | slice t_s =>
        dsimp only [splitPendingRelayAtSlot]
        have hgb' : (ty'.giveBackSlotTy? [r]).isSome = true := by
          rw [SymTy.giveBackSlotTy?] at hgb; cases h : ty'.giveBackSlotTy? [r] <;> simp [h] at hgb; rfl
        have hfold : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m0 : SlotValMap ctx),
            (∀ p ∈ ps, p.1 ∈ vs) →
            (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r fuel' vᵢ ty' t_s aᵢ mAcc) m0) k = m0 k := by
          intro ps m0 hps; induction ps generalizing m0 with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldl_cons]; rw [ihp _ (fun z hz => hps z (.tail _ hz))]
            exact ih p.1 ty' t_s p.2 m0 k hgb'
              (fun ℓ' ty'' hk hmem => hnl ℓ' ty'' hk (by rw [spPipeBorrowMutsAt, List.mem_flatMap]; exact ⟨p.1, hps p (.head _), hmem⟩))
              (fun σ' r' hk => by
                rcases hnp σ' r' hk with hne | hnin
                · exact Or.inl hne
                · exact Or.inr fun τ_s hmem => hnin τ_s (by rw [spPipeProjSymsAt, List.mem_flatMap]; exact ⟨p.1, hps p (.head _), hmem⟩))
        exact hfold (vs.zip (cast (ctx.carrier_slice t_s) a_slot)) acc fun p hp => (List.of_mem_zip hp).1

theorem sph_slotCarrierBridgeRel_of_ownWireOrigAt
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hstaticWf : SplitPendingStaticWf sc)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) :
    ∀ (fuel idx : Nat) (ty_orig : SymTy) (pins : List MrPlace) (slotTy : SymTy) (a_slot : sc.ctx.carrier slotTy),
      ty_orig.giveBackSlotTy? [r] = some slotTy →
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        fuel idx ty_orig pins slotTy.eraseSlotTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)).1 ⊢@{IProp GF}
      ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge slotTy a_slot⌝ := by
  have herase_br : ∀ {τ₁ τ₂ : SymTy} (her : τ₁.eraseSlotTy = τ₂.eraseSlotTy) (a₁ : sc.ctx.carrier τ₁),
      τ₁.eqUpToErasedRegions τ₂ = true →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ₁ a₁ →
      SlotCarrierBridgeRel sc.env sc.ctx sc.bridge τ₂ (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her) a₁) := by
    intro τ₁ τ₂ her a₁ heq hbr H₂ hres₂
    have hres₁ : sc.env.resolve? τ₁ = some H₂ := (hstaticWf.hEraseRes heq).trans hres₂
    obtain ⟨b, hb⟩ := hbr H₂ hres₁
    exact ⟨b, sc.bridge.rel_eq_of_eraseSlotTy_eq hres₁ hres₂ her a₁ b hb⟩
  have hleaf_br : ∀ (p_pin? : Option MrPlace) (tk : MrPlace → IProp GF) (innerU slotTy : SymTy)
      (a_slot : sc.ctx.carrier slotTy) (hnb : innerU.hasBorrows = false)
      (her : slotTy.eraseSlotTy = innerU.eraseSlotTy),
      slotTy.hasBorrows = false →
      slotTy.eqUpToErasedRegions innerU = true →
      OwnWireLeafRes sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket p_pin? tk innerU slotTy.eraseSlotTy
        (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot) ℓ_outer ⊢@{IProp GF}
      ⌜SlotCarrierBridgeRel sc.env sc.ctx sc.bridge slotTy a_slot⌝ := by
    intro p_pin? tk innerU slotTy a_slot hnb her _ heq_er
    unfold OwnWireLeafRes; simp only [hnb, Bool.not_false, ↓reduceIte]
    cases hres : sc.env.resolve? innerU with
    | none => exact BI.false_elim
    | some H_U =>
      have her' : slotTy.eraseSlotTy.eraseSlotTy = innerU.eraseSlotTy := (oss_eraseSlotTy_idem slotTy).trans her
      simp only [her', ↓reduceDIte]
      iintro ⟨%p_in, %v_in, %a_hi, %⟨_, _, hrel⟩, _⟩; ipureintro
      have hbr_u : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge innerU
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her') (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)) := by
        intro H' hres'; rw [hres] at hres'; cases hres'; exact ⟨a_hi, hrel⟩
      have heq_s : innerU.eqUpToErasedRegions slotTy = true := (eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp heq_er).symm
      have hbr_s := herase_br her.symm _ heq_s hbr_u
      have ha_s : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her.symm)
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq her')
            (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)) = a_slot := by
        apply eq_of_heq; exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _))
      simpa [ha_s] using hbr_s
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _; rw [OwnWireOrigAtStep.eq_def]; exact BI.false_elim
  | succ fuel' ih =>
    intro idx ty_orig pins slotTy a_slot hgb
    by_cases hbt : slotTy.hasBorrows = true
    · iintro _; ipureintro; exact sp_slotCarrierBridgeRel_of_borrows hstaticWf.borrowsResolveNone hbt a_slot
    · have hnb : slotTy.hasBorrows = false := Bool.eq_false_iff.mpr hbt
      rw [OwnWireOrigAtStep.eq_def]; dsimp only
      cases ty_orig with
      | pattern base _ | box base =>
        exact ih idx base pins slotTy a_slot (by simpa [SymTy.giveBackSlotTy?] using hgb)
      | ref ρ innerU rk =>
        cases rk with
        | Shared => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb
        | Mut =>
          rw [SymTy.giveBackSlotTy?] at hgb; dsimp only at hgb
          by_cases hρ : ρ = r
          · subst hρ; simp only [List.contains, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hgb
            subst hgb; simp only [beq_self_eq_true, ↓reduceIte]
            have hnb_u : innerU.hasBorrows = false := by
              have h := hnb; cases h0 : innerU.hasBorrows with | false => rfl | true =>
                exfalso; have ht : innerU.eraseSlotTy.hasBorrows = true := (sp_eqUpToErasedRegions_hasBorrows (sp_eqUpToErasedRegions_eraseSlotTy innerU)).symm ▸ h0
                rw [ht] at h; cases h
            exact hleaf_br pins.head? (ticket idx) innerU innerU.eraseSlotTy a_slot hnb_u (oss_eraseSlotTy_idem innerU) hnb
              ((eqUpToErasedRegions_iff _ _).mpr ((eqUpToErasedRegions_iff _ _).mp (sp_eqUpToErasedRegions_eraseSlotTy innerU)).symm)
          · have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hρ]
            have hbf : (ρ == r) = false := beq_false_of_ne hρ
            simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hgb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            exact ih idx innerU pins slotTy a_slot hgb
      | tuple elems =>
        have hact_eq : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = elems.filterMap (·.giveBackSlotTy? [r]) := by
          clear hgb hbt hnb ih; induction elems with | nil => rfl | cons e es ihe =>
            simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]; cases e.giveBackSlotTy? [r] <;> simp [ihe]
        rw [SymTy.giveBackSlotTy?, hact_eq] at hgb
        let activeTys := elems.filterMap (·.giveBackSlotTy? [r])
        let activeElems := elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
        have hact_map : ∀ (es : List SymTy),
            (es.filterMap (·.giveBackSlotTy? [r])).length = (es.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length ∧
            ∀ (k : Nat) (hk : k < (es.filterMap (·.giveBackSlotTy? [r])).length),
              ((es.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[k]'(by omega)).giveBackSlotTy? [r] =
                some ((es.filterMap (·.giveBackSlotTy? [r]))[k]'hk) := by
          intro es; induction es with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons x xs ihx =>
            cases hx : x.giveBackSlotTy? [r] with
            | none => simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_none]; exact ihx
            | some sx =>
              simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_some, List.length_cons]
              refine ⟨congrArg Nat.succ ihx.1, fun k hk => ?_⟩
              cases k with | zero => exact hx | succ k' => exact ihx.2 k' (by omega)
        cases hact : activeTys with
        | nil => rw [hact] at hgb; simp [combineTupleBackTys] at hgb
        | cons t₀ rest =>
          cases rest with
          | nil =>
            simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
            have hl1 : activeElems.length = 1 := by dsimp only [activeElems]; rw [← (hact_map elems).1]; simp [activeTys, hact]
            obtain ⟨e₀, he₀⟩ : ∃ e₀, activeElems = [e₀] := by
              cases activeElems with | nil => simp at hl1 | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl1
            have hgb₀ : e₀.giveBackSlotTy? [r] = some slotTy := by
              have h0 := (hact_map elems).2 0 (by simp [activeTys, hact])
              simpa [activeElems, he₀, activeTys, hact] using h0
            dsimp only; rw [he₀]; exact ih idx e₀ pins slotTy a_slot hgb₀
          | cons t₁ rest' =>
            simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
            have hl_ge : activeElems.length = (t₀ :: t₁ :: rest').length := by
              dsimp only [activeElems]; rw [← (hact_map elems).1]; exact congrArg List.length hact
            obtain ⟨e₀, e₁, es', he_eq⟩ : ∃ e₀ e₁ es', activeElems = e₀ :: e₁ :: es' := by
              cases activeElems with | nil => simp at hl_ge | cons a l1 => cases l1 with | nil => simp at hl_ge | cons b l2 => exact ⟨a, b, l2, rfl⟩
            dsimp only; rw [he_eq]
            simp only [SymTy.eraseSlotTy, map_attach_eq_core]
            have hlen_er : ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy).length = (e₀ :: e₁ :: es').length := by
              rw [List.length_map, ← he_eq]; exact hl_ge.symm
            simp only [hlen_er, ↓reduceDIte]
            let a_tup := cast (sc.ctx.carrier_tuple (t₀ :: t₁ :: rest')) a_slot
            let a_er := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.tuple (t₀ :: t₁ :: rest'))).symm) a_slot
            let a_tup_er := cast (sc.ctx.carrier_tuple ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)) a_er
            have heq_tup : HEq a_tup a_tup_er := by
              exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
            have hup := sph_unpackRightProd_eraseSlotTy (t₀ :: t₁ :: rest') a_tup a_tup_er heq_tup
            have htup_walk : ∀ (k : Nat) (idx' : Nat) (pins' : List MrPlace)
                (es_r : List SymTy) (vs_r : List (Σ τ, sc.ctx.carrier τ)),
                k + es_r.length = (t₀ :: t₁ :: rest').length →
                vs_r.length = es_r.length →
                (∀ i (hi : i < es_r.length),
                  es_r[i] = (e₀ :: e₁ :: es')[k + i]'(by rw [← he_eq, hl_ge]; omega) ∧
                  let p_er := vs_r[i]'(by omega)
                  let p_orig := (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k + i]'(by rw [sc.ctx.unpackRightProd_length]; omega)
                  p_er.1 = p_orig.1.eraseSlotTy ∧ HEq p_orig.2 p_er.2) →
                (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                  fuel' idx' es_r vs_r pins').1 ⊢@{IProp GF}
                ⌜∀ i (hi : i < es_r.length),
                  let p_orig := (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k + i]'(by rw [sc.ctx.unpackRightProd_length]; omega)
                  SlotCarrierBridgeRel sc.env sc.ctx sc.bridge p_orig.1 p_orig.2⌝ := by
              intro k idx' pins' es_r; induction es_r generalizing k idx' pins' with
              | nil => intro vs_r _ _ _; cases vs_r <;> (iintro _; ipureintro; intro _ h; cases h)
              | cons eᵢ es_r ih_r =>
                intro vs_r hsum hl_v hspec; cases vs_r with | nil => simp at hl_v | cons ⟨τᵢ, aᵢ⟩ vs_r =>
                  rw [OwnWireOrigAtTuple.eq_def]; dsimp only
                  have hsp0 := hspec 0 (Nat.zero_lt_succ _)
                  have hgb_i : eᵢ.giveBackSlotTy? [r] = some ((t₀ :: t₁ :: rest')[k]'(by omega)) := by
                    have h0 := (hact_map elems).2 k (by rw [← List.length_map (f := fun x => x)] ; simp [activeTys, hact]; omega)
                    have ha0 : activeTys[k]'(by simp [activeTys, hact]; omega) = (t₀ :: t₁ :: rest')[k]'(by omega) := by simp [activeTys, hact]
                    rw [ha0] at h0; simpa [activeElems, he_eq, hsp0.1] using h0
                  have hpo_fst : (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].1 = (t₀ :: t₁ :: rest')[k] :=
                    sc.ctx.unpackRightProd_fst_eq_getElem (t₀ :: t₁ :: rest') a_tup k (by omega)
                  let s_k := (t₀ :: t₁ :: rest')[k]'(by omega)
                  let a_k : sc.ctx.carrier s_k := cast (congrArg sc.ctx.carrier hpo_fst) (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].2
                  have ha_er_eq : HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem s_k).symm) a_k) aᵢ :=
                    (cast_heq _ _).trans ((cast_heq _ _).trans hsp0.2.2)
                  have hτ_eq : s_k.eraseSlotTy = τᵢ := by rw [← hpo_fst]; exact hsp0.2.1.symm
                  have hstep_eq : OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                        fuel' idx' eᵢ pins' τᵢ aᵢ =
                      OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                        fuel' idx' eᵢ pins' s_k.eraseSlotTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem s_k).symm) a_k) := by
                    clear ih_r hspec; subst hτ_eq; congr 1; exact eq_of_heq ha_er_eq.symm
                  iintro ⟨Hhd, Htl⟩
                  ihave %Hbr_hd := ih idx' eᵢ pins' s_k a_k hgb_i $$ (by rw [← hstep_eq]; iexact Hhd)
                  ihave %Hbr_tl := ih_r (k + 1) _ _ vs_r (by omega) (Nat.succ.inj hl_v) (fun i hi => by
                    have hs := hspec (i + 1) (Nat.succ_lt_succ hi)
                    rw [show k + (i + 1) = k + 1 + i by omega] at hs; exact hs) $$ Htl
                  ipureintro; intro i hi; cases i with
                  | zero =>
                    dsimp only; rw [Nat.add_zero] at *
                    have hbr_0 : SlotCarrierBridgeRel sc.env sc.ctx sc.bridge _ (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].2 := by
                      intro H hres; exact Hbr_hd H (by rw [hpo_fst]; exact hres)
                    clear Hbr_hd Hbr_tl hstep_eq hτ_eq ha_er_eq; cases hpo_fst; exact hbr_0
                  | succ i' =>
                    have h1 := Hbr_tl i' (Nat.lt_of_succ_lt_succ hi)
                    rw [show k + 1 + i' = k + (i' + 1) by omega] at h1; exact h1
            iintro Htup
            ihave %Hall := htup_walk 0 idx pins (e₀ :: e₁ :: es')
              (unpackRightProd sc.ctx ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy) a_tup_er)
              (by simp [← he_eq, hl_ge]) (by rw [sc.ctx.unpackRightProd_length, List.length_map, ← hl_ge, he_eq])
              (fun i hi => by
                have hi' : i < (t₀ :: t₁ :: rest').length := by rw [← hl_ge, he_eq]; exact hi
                have hu := hup.2.2 i hi'
                refine ⟨rfl, hu.2.1.trans (congrArg SymTy.eraseSlotTy hu.1.symm), hu.2.2⟩) $$ Htup
            ipureintro; refine sp_staticWf_tupBridge hstaticWf (t₀ :: t₁ :: rest') a_slot fun p hp heq_p => ?_
            obtain ⟨k, hk_z, hget_z⟩ := List.mem_iff_getElem.mp hp
            have hk_l : k < (t₀ :: t₁ :: rest').length := by
              rw [List.length_zip, sc.ctx.unpackRightProd_length, Nat.min_self] at hk_z; exact hk_z
            have hgz := List.getElem_zip (l₁ := t₀ :: t₁ :: rest') (l₂ := unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup) hk_z
            rw [hget_z] at hgz
            have hk_e : k < (e₀ :: e₁ :: es').length := by rw [← he_eq, hl_ge]; exact hk_l
            have hbr_k := Hall k hk_e
            rw [← hgz.2]; cases heq_p; exact hbr_k
      | array elem len =>
        rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
        rcases hgb with ⟨t_s, hgb_el, rfl⟩
        simp only [SymTy.eraseSlotTy]
        dsimp only; split
        · rename_i hc_len
          simp only [Bool.and_eq_true, beq_iff_eq] at hc_len
          let xs := cast (sc.ctx.carrier_array t_s len) a_slot
          let xs_er := cast (sc.ctx.carrier_array t_s.eraseSlotTy len)
            (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.array t_s len)).symm) a_slot)
          have hseq_br : ∀ (idx' : Nat) (pins' : List MrPlace) (gs : List (sc.ctx.carrier t_s)) (gs_er : List (sc.ctx.carrier t_s.eraseSlotTy)),
              gs.length = gs_er.length →
              (∀ i (hi : i < gs.length), HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gs[i]) (gs_er[i]'(by omega))) →
              (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                fuel' elem t_s.eraseSlotTy idx' gs_er pins').1 ⊢@{IProp GF}
              ⌜∀ g ∈ gs, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge t_s g⌝ := by
            intro idx' pins' gs; induction gs generalizing idx' pins' with
            | nil => intro gs_er _ _ ; cases gs_er <;> (iintro _; ipureintro; intro _ h; cases h)
            | cons g gs ihg =>
              intro gs_er hl_g hheq; cases gs_er with | nil => simp at hl_g | cons g_er gs_er =>
                rw [OwnWireOrigAtSeq.eq_def]; dsimp only
                have heq0 : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) g = g_er :=
                  eq_of_heq (hheq 0 (Nat.zero_lt_succ _))
                iintro ⟨Hhd, Htl⟩
                ihave %Hbr_hd := ih idx' elem pins' t_s g hgb_el $$ (by rw [heq0]; iexact Hhd)
                ihave %Hbr_tl := ihg _ _ gs_er (Nat.succ.inj hl_g) (fun i hi => hheq (i + 1) (Nat.succ_lt_succ hi)) $$ Htl
                ipureintro; intro z hz; rcases List.mem_cons.mp hz with rfl | htl; exact Hbr_hd; exact Hbr_tl z htl
          have heq_xs : HEq (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))) xs_er := by
            have hca : sc.ctx.carrier t_s = sc.ctx.carrier t_s.eraseSlotTy := sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm
            cases hca
            have heq_a : HEq xs xs_er := (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
            simpa using heq_a
          have hlen_xs : xs.length = xs_er.length := by
            have : xs.length = (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))).length := by simp
            rw [this]; exact congrArg List.length (eq_of_heq heq_xs)
          iintro Hseq
          ihave %Hall_x := hseq_br idx pins xs xs_er hlen_xs (fun i hi => by
            have hm := congrArg (fun l => l[i]?) (eq_of_heq heq_xs)
            simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < xs_er.length), Option.map_some, Option.some.injEq] at hm
            rw [hm]) $$ Hseq
          ipureintro; intro H hres
          have hres_cp := hres; dsimp only [HiTypeEnv.resolve?] at hres_cp; rw [resolveSymHiTyRel?.eq_def] at hres_cp; dsimp only at hres_cp
          cases hres_el : resolveSymHiTyRel? sc.env t_s with
          | none => simp [hres_el] at hres_cp
          | some H_el =>
            simp only [hres_el] at hres_cp
            cases hlay : H_el.semInterp.resolvedTy.ty.layout? T with
            | none => simp [hlay] at hres_cp
            | some lay => cases lay with | Slice _ _ => simp [hlay] at hres_cp | TraitObject _ => simp [hlay] at hres_cp | Tuple _ _ => simp [hlay] at hres_cp | Sized elemSz elemAl =>
              simp only [hlay] at hres_cp; split at hres_cp
              · cases hres_cp
                have hfor : ∀ gs : List (sc.ctx.carrier t_s), (∀ g ∈ gs, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge t_s g) →
                    ∃ bs : List H_el.HiTy, bs.length = gs.length ∧ List.Forall₂ (sc.bridge.rel t_s H_el hres_el) gs bs := by
                  intro gs hgs; induction gs with
                  | nil => exact ⟨[], rfl, .nil⟩
                  | cons g gs ihg =>
                    obtain ⟨b, hb⟩ := hgs g (.head _) H_el hres_el
                    obtain ⟨bs, hl_bs, hf_bs⟩ := ihg fun z hz => hgs z (.tail _ hz)
                    exact ⟨b :: bs, congrArg Nat.succ hl_bs, .cons hb hf_bs⟩
                obtain ⟨bs, hl_bs, hf_bs⟩ := hfor xs Hall_x
                have hxs_l : xs.length = len := by rw [hlen_xs]; exact hc_len.2
                exact ⟨⟨bs, hl_bs.trans hxs_l⟩, (sc.bridge.rel_array t_s len H_el elemSz elemAl hlay ‹_› hres_el hres a_slot ⟨bs, hl_bs.trans hxs_l⟩).mpr hf_bs⟩
              · cases hres_cp
        · exact BI.false_elim
      | slice elem =>
        rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
        rcases hgb with ⟨t_s, hgb_el, rfl⟩
        simp only [SymTy.eraseSlotTy]
        let xs := cast (sc.ctx.carrier_slice t_s) a_slot
        let xs_er := cast (sc.ctx.carrier_slice t_s.eraseSlotTy)
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.slice t_s)).symm) a_slot)
        have hseq_br : ∀ (idx' : Nat) (pins' : List MrPlace) (gs : List (sc.ctx.carrier t_s)) (gs_er : List (sc.ctx.carrier t_s.eraseSlotTy)),
            gs.length = gs_er.length →
            (∀ i (hi : i < gs.length), HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gs[i]) (gs_er[i]'(by omega))) →
            (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
              fuel' elem t_s.eraseSlotTy idx' gs_er pins').1 ⊢@{IProp GF}
            ⌜∀ g ∈ gs, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge t_s g⌝ := by
          intro idx' pins' gs; induction gs generalizing idx' pins' with
          | nil => intro gs_er _ _ ; cases gs_er <;> (iintro _; ipureintro; intro _ h; cases h)
          | cons g gs ihg =>
            intro gs_er hl_g hheq; cases gs_er with | nil => simp at hl_g | cons g_er gs_er =>
              rw [OwnWireOrigAtSeq.eq_def]; dsimp only
              have heq0 : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) g = g_er :=
                eq_of_heq (hheq 0 (Nat.zero_lt_succ _))
              iintro ⟨Hhd, Htl⟩
              ihave %Hbr_hd := ih idx' elem pins' t_s g hgb_el $$ (by rw [heq0]; iexact Hhd)
              ihave %Hbr_tl := ihg _ _ gs_er (Nat.succ.inj hl_g) (fun i hi => hheq (i + 1) (Nat.succ_lt_succ hi)) $$ Htl
              ipureintro; intro z hz; rcases List.mem_cons.mp hz with rfl | htl; exact Hbr_hd; exact Hbr_tl z htl
        have heq_xs : HEq (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))) xs_er := by
          have hca : sc.ctx.carrier t_s = sc.ctx.carrier t_s.eraseSlotTy := sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm
          cases hca; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        have hlen_xs : xs.length = xs_er.length := by
          have : xs.length = (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))).length := by simp
          rw [this]; exact congrArg List.length (eq_of_heq heq_xs)
        iintro Hseq
        ihave %Hall_x := hseq_br idx pins xs xs_er hlen_xs (fun i hi => by
          have hm := congrArg (fun l => l[i]?) (eq_of_heq heq_xs)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < xs_er.length), Option.map_some, Option.some.injEq] at hm
          rw [hm]) $$ Hseq
        ipureintro; intro H hres
        have hres_cp := hres; dsimp only [HiTypeEnv.resolve?] at hres_cp; rw [resolveSymHiTyRel?.eq_def] at hres_cp; dsimp only at hres_cp
        cases hres_el : resolveSymHiTyRel? sc.env t_s with
        | none => simp [hres_el] at hres_cp
        | some H_el =>
          simp only [hres_el] at hres_cp; split at hres_cp
          · cases hres_cp
            have hfor : ∀ gs : List (sc.ctx.carrier t_s), (∀ g ∈ gs, SlotCarrierBridgeRel sc.env sc.ctx sc.bridge t_s g) →
                ∃ bs : List H_el.HiTy, List.Forall₂ (sc.bridge.rel t_s H_el hres_el) gs bs := by
              intro gs hgs; induction gs with
              | nil => exact ⟨[], .nil⟩
              | cons g gs ihg =>
                obtain ⟨b, hb⟩ := hgs g (.head _) H_el hres_el
                obtain ⟨bs, hf_bs⟩ := ihg fun z hz => hgs z (.tail _ hz)
                exact ⟨b :: bs, .cons hb hf_bs⟩
            obtain ⟨bs, hf_bs⟩ := hfor xs Hall_x
            exact ⟨bs, (sc.bridge.rel_slice t_s H_el ‹_› hres_el hres a_slot bs).mpr hf_bs⟩
          · cases hres_cp
      | adt id rs ts cs trs =>
        exfalso
        rw [SymTy.giveBackSlotTy?] at hgb; dsimp only at hgb; split at hgb
        · simp only [Option.some.injEq] at hgb; subst hgb
          rename_i hor
          have hbt' : (SymTy.adt id (rs.map fun _ => .erased) (ts.attach.map fun ⟨e, _⟩ => e.eraseSlotTy) cs
              (trs.attach.map fun ⟨r, _⟩ => r.eraseSlotRegions)).hasBorrows = true := by
            rw [SymTy.hasBorrows.eq_def]; simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.map_eq_nil_iff, List.any_eq_true]
            rcases Bool.or_eq_true _ _ |>.mp hor with hrs | hts
            · left; left; cases rs with | nil => simp at hrs | cons _ _ => intro h; cases h
            · left; right; have hne : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := by simpa using hts
              obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
              rw [List.mem_filterMap] at hs; rcases hs with ⟨⟨e, he⟩, _, hg⟩
              have hbe := sp_eqUpToErasedRegions_hasBorrows (sp_eqUpToErasedRegions_eraseSlotTy e)
              have hbt_e : e.hasBorrows = true := by
                cases h0 : e.hasBorrows with | true => rfl | false =>
                  exfalso; have := sp_giveBackSlotTy?_none_of_hasBorrows_false [r] h0; rw [this] at hg; cases hg
              exact ⟨⟨e.eraseSlotTy, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩⟩, List.mem_attach _ _, hbe.symm ▸ hbt_e⟩
          rw [hbt'] at hnb; cases hnb
        · cases hgb
      | _ => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Agreement between a single-region `splitPendingRelayAtSlot` result and the final post-map `m_post`. -/
def spAgreeOnRegionKeys {ctx : PolyTyCtx Eff krate fd}
    (r : RegionVar) (v : SymVal) (ty : SymTy) (m_sub m_post : SlotValMap ctx) : Prop :=
  (∀ ℓ' ty', (ℓ', ty') ∈ spPipeBorrowMutsAt r v ty → m_post (.loan ℓ') = m_sub (.loan ℓ')) ∧
  (∀ σ' τ_s, (σ', τ_s) ∈ spPipeProjSymsAt r v ty → m_post (.proj σ' r) = m_sub (.proj σ' r))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_spPipeBorrowMutsAt_disj_of_ne_reg {r₁ r₂ : RegionVar} (hne : r₁ ≠ r₂) :
    ∀ {v : SymVal} {ty : SymTy} {ℓ' : LLBC.Loan} {ty₁ ty₂ : SymTy},
      (mutBorrowsInVal v).Nodup →
      (ℓ', ty₁) ∈ spPipeBorrowMutsAt r₁ v ty →
      (ℓ', ty₂) ∈ spPipeBorrowMutsAt r₂ v ty → False := by
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ_i w ih =>
    intro ty ℓ' ty₁ ty₂ hnd hm1 hm2
    cases ty with
    | ref ρ' inner rk => cases rk with | Shared => simp [spPipeBorrowMutsAt] at hm1 | Mut =>
      rw [mutBorrowsInVal, collectInVal_borrowMut] at hnd
      obtain ⟨hni, hnd_w⟩ := List.nodup_cons.mp hnd
      simp only [spPipeBorrowMutsAt] at hm1 hm2
      by_cases h1 : ρ' = r₁
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm1
        have hbf : (ρ' == r₂) = false := beq_false_of_ne hne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hm2
        exact hni (hm1.1 ▸ sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm2)
      · have hbf1 : (ρ' == r₁) = false := beq_false_of_ne h1
        simp only [hbf1, Bool.false_eq_true, ↓reduceIte] at hm1
        by_cases h2 : ρ' = r₂
        · subst h2; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm2
          exact hni (hm2.1 ▸ sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm1)
        · have hbf2 : (ρ' == r₂) = false := beq_false_of_ne h2
          simp only [hbf2, Bool.false_eq_true, ↓reduceIte] at hm2
          exact ih hnd_w hm1 hm2
    | _ => simp [spPipeBorrowMutsAt] at hm1
  | box w ih =>
    intro ty ℓ' ty₁ ty₂ hnd hm1 hm2
    cases ty with | box inner =>
      exact ih (by simpa [mutBorrowsInVal, collectInVal_box] using hnd) hm1 hm2
    | _ => simp [spPipeBorrowMutsAt] at hm1
  | tuple vs ih =>
    intro ty ℓ' ty₁ ty₂ hnd hm1 hm2
    cases ty with | tuple ts =>
      simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm1 hm2
      rcases hm1 with ⟨⟨v1, t1⟩, hz1, hm1⟩
      rcases hm2 with ⟨⟨v2, t2⟩, hz2, hm2⟩
      obtain ⟨k1, hk1, hg1⟩ := List.mem_iff_getElem.mp hz1
      obtain ⟨k2, hk2, hg2⟩ := List.mem_iff_getElem.mp hz2
      have hv1 : v1 ∈ vs := (List.of_mem_zip hz1).1
      have hv2 : v2 ∈ vs := (List.of_mem_zip hz2).1
      have hm_1 : ℓ' ∈ mutBorrowsInVal v1 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm1
      have hm_2 : ℓ' ∈ mutBorrowsInVal v2 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm2
      rw [mutBorrowsInVal, collectInVal_tuple] at hnd
      have hnd_v : ∀ g ∈ vs, (mutBorrowsInVal g).Nodup := fun g hg => by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem hg
        rw [hsp, List.flatMap_append, List.flatMap_cons] at hnd
        exact (List.nodup_append.mp (List.nodup_append.mp hnd).2).1
      have hlen_z : vs.zip ts |>.length ≤ vs.length := by simp
      have hk1' : k1 < vs.length := by omega
      have hk2' : k2 < vs.length := by omega
      have hg_v1 : vs[k1] = v1 := (List.getElem_zip hk1).symm ▸ congrArg Prod.fst hg1
      have hg_v2 : vs[k2] = v2 := (List.getElem_zip hk2).symm ▸ congrArg Prod.fst hg2
      by_cases hk_eq : k1 = k2
      · subst hk_eq; rw [hg1] at hg2; cases hg2
        exact ih v1 hv1 (hnd_v v1 hv1) hm1 hm2
      · have hdisj : ∀ (l : List SymVal) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
            i ≠ j → (l.flatMap mutBorrowsInVal).Nodup → ℓ' ∈ mutBorrowsInVal (l[i]) → ℓ' ∈ mutBorrowsInVal (l[j]) → False := by
          intro l; induction l with | nil => intro i _ hi; cases hi | cons x xs ihl =>
            intro i j hi hj hij hnd' hmi hmj
            simp only [List.flatMap_cons, List.nodup_append] at hnd'
            cases i with
            | zero => cases j with
              | zero => exact absurd rfl hij
              | succ j' =>
                exact hnd'.2.2 ℓ' hmi (List.mem_flatMap.mpr ⟨xs[j'], List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hmj⟩)
            | succ i' => cases j with
              | zero =>
                exact hnd'.2.2 ℓ' hmj (List.mem_flatMap.mpr ⟨xs[i'], List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hmi⟩)
              | succ j' =>
                exact ihl i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h)) hnd'.2.1 hmi hmj
        exact hdisj vs k1 k2 hk1' hk2' hk_eq hnd (hg_v1 ▸ hm_1) (hg_v2 ▸ hm_2)
    | _ => simp [spPipeBorrowMutsAt] at hm1
  | array _ es ih | slice _ es ih =>
    intro ty ℓ' ty₁ ty₂ hnd hm1 hm2
    cases ty <;> try simp [spPipeBorrowMutsAt] at hm1
    all_goals
      simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm1 hm2
      rcases hm1 with ⟨e1, he1, hm1⟩; rcases hm2 with ⟨e2, he2, hm2⟩
      obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp he1
      obtain ⟨k2, hk2, rfl⟩ := List.mem_iff_getElem.mp he2
      have hnd' : (es.flatMap mutBorrowsInVal).Nodup := by
        try simpa [mutBorrowsInVal, collectInVal_array] using hnd
        try simpa [mutBorrowsInVal, collectInVal_slice] using hnd
      have hnd_v : ∀ g ∈ es, (mutBorrowsInVal g).Nodup := fun g hg => by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem hg
        rw [hsp, List.flatMap_append, List.flatMap_cons] at hnd'
        exact (List.nodup_append.mp (List.nodup_append.mp hnd').2).1
      by_cases hk_eq : k1 = k2
      · subst hk_eq; exact ih (es[k1]) he1 (hnd_v _ he1) hm1 hm2
      · have hm_1 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm1
        have hm_2 := sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal hm2
        have hdisj : ∀ (l : List SymVal) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
            i ≠ j → (l.flatMap mutBorrowsInVal).Nodup → ℓ' ∈ mutBorrowsInVal (l[i]) → ℓ' ∈ mutBorrowsInVal (l[j]) → False := by
          intro l; induction l with | nil => intro i _ hi; cases hi | cons x xs ihl =>
            intro i j hi hj hij hnd0 hmi hmj
            simp only [List.flatMap_cons, List.nodup_append] at hnd0
            cases i with
            | zero => cases j with
              | zero => exact absurd rfl hij
              | succ j' => exact hnd0.2.2 ℓ' hmi (List.mem_flatMap.mpr ⟨xs[j'], List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hmj⟩)
            | succ i' => cases j with
              | zero => exact hnd0.2.2 ℓ' hmj (List.mem_flatMap.mpr ⟨xs[i'], List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hmi⟩)
              | succ j' => exact ihl i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h)) hnd0.2.1 hmi hmj
        exact hdisj es k1 k2 hk1 hk2 hk_eq hnd' hm_1 hm_2
  | _ => intro ty _ _ _ _ hm1; cases ty <;> simp [spPipeBorrowMutsAt] at hm1

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Structural runtime array-length agreement along `(ty, slotTy, a_slot)` matching `OwnWireOrigAtStep`. -/
def spCarrierArrayLensMatch (ctx : PolyTyCtx Eff krate fd) (r : RegionVar) :
    (ty slotTy : SymTy) → ctx.carrier slotTy → Prop
  | .pattern b _, slotTy, a_slot | .box b, slotTy, a_slot => spCarrierArrayLensMatch ctx r b slotTy a_slot
  | .ref ρ b .Mut, slotTy, a_slot =>
    if ρ == r then True else spCarrierArrayLensMatch ctx r b slotTy a_slot
  | .tuple ts, slotTy, a_slot =>
    let activeElems := ts.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
    match takeSlotArgForTuple? ctx r ts slotTy a_slot with
    | some slotVals =>
      activeElems.length = slotVals.length ∧
      ∀ (p : SymTy × (Σ τ, ctx.carrier τ)), p ∈ activeElems.zip slotVals →
        have : p.1 ∈ ts := (List.mem_filter.mp (List.of_mem_zip ‹_›).1).1
        spCarrierArrayLensMatch ctx r p.1 p.2.1 p.2.2
    | none => False
  | .array el len, .array t_s len', a_slot =>
    let xs := cast (ctx.carrier_array t_s len') a_slot
    len = len' ∧ xs.length = len ∧ ∀ x ∈ xs, spCarrierArrayLensMatch ctx r el t_s x
  | _, _, _ => True
termination_by ty _ _ => sizeOf ty
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have hm : p.1 ∈ ts := (List.mem_filter.mp (List.of_mem_zip ‹_›).1).1; have := SymTy.mem_tuple_sizeOf_lt hm; omega)

theorem sph_ownWireOrigAt_arrayLensMatch
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc) (γt : LLBCThreadId)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (subTicket : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (ticket : Nat → MrPlace → IProp GF) (ℓ_outer : LLBC.Loan) (r : RegionVar) :
    ∀ (fuel idx : Nat) (ty_orig : SymTy) (pins : List MrPlace) (slotTy : SymTy) (a_slot : sc.ctx.carrier slotTy),
      ty_orig.giveBackSlotTy? [r] = some slotTy →
      (OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
        fuel idx ty_orig pins slotTy.eraseSlotTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem slotTy).symm) a_slot)).1 ⊢@{IProp GF}
      ⌜spCarrierArrayLensMatch sc.ctx r ty_orig slotTy a_slot⌝ := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _; rw [OwnWireOrigAtStep.eq_def]; exact BI.false_elim
  | succ fuel' ih =>
    intro idx ty_orig pins slotTy a_slot hgb
    rw [OwnWireOrigAtStep.eq_def]; dsimp only
    cases ty_orig with
    | pattern base _ | box base =>
      rw [spCarrierArrayLensMatch]; exact ih idx base pins slotTy a_slot (by simpa [SymTy.giveBackSlotTy?] using hgb)
    | ref ρ inner rk =>
      cases rk with
      | Shared => rw [SymTy.giveBackSlotTy?] at hgb; cases hgb
      | Mut =>
        rw [spCarrierArrayLensMatch]; dsimp only
        by_cases hρ : ρ = r
        · subst hρ; simp; iintro _; ipureintro; trivial
        · have hbf : (ρ == r) = false := beq_false_of_ne hρ
          have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hρ]
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact ih idx inner pins slotTy a_slot (by rw [SymTy.giveBackSlotTy?] at hgb; simpa [hcf] using hgb)
    | tuple elems =>
      have hact_eq : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) = elems.filterMap (·.giveBackSlotTy? [r]) := by
        clear hgb ih; induction elems with | nil => rfl | cons e es ihe =>
          simp only [List.attach_cons, List.filterMap_cons, List.filterMap_map]; cases e.giveBackSlotTy? [r] <;> simp [ihe]
      rw [SymTy.giveBackSlotTy?, hact_eq] at hgb
      let activeTys := elems.filterMap (·.giveBackSlotTy? [r])
      let activeElems := elems.filter (fun e => (e.giveBackSlotTy? [r]).isSome)
      have hact_map : ∀ (es : List SymTy),
          (es.filterMap (·.giveBackSlotTy? [r])).length = (es.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length ∧
          ∀ (k : Nat) (hk : k < (es.filterMap (·.giveBackSlotTy? [r])).length),
            ((es.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[k]'(by omega)).giveBackSlotTy? [r] =
              some ((es.filterMap (·.giveBackSlotTy? [r]))[k]'hk) := by
        intro es; induction es with | nil => exact ⟨rfl, fun _ h => by cases h⟩ | cons x xs ihx =>
          cases hx : x.giveBackSlotTy? [r] with
          | none => simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_none]; exact ihx
          | some sx =>
            simp only [List.filterMap_cons, List.filter_cons, hx, Option.isSome_some, List.length_cons]
            refine ⟨congrArg Nat.succ ihx.1, fun k hk => ?_⟩
            cases k with | zero => exact hx | succ k' => exact ihx.2 k' (by omega)
      cases hact : activeTys with
      | nil => rw [hact] at hgb; simp [combineTupleBackTys] at hgb
      | cons t₀ rest =>
        cases rest with
        | nil =>
          simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
          have hl1 : activeElems.length = 1 := by dsimp only [activeElems]; rw [← (hact_map elems).1]; simp [activeTys, hact]
          obtain ⟨e₀, he₀⟩ : ∃ e₀, activeElems = [e₀] := by
            cases activeElems with | nil => simp at hl1 | cons x xs => cases xs with | nil => exact ⟨x, rfl⟩ | cons _ _ => simp at hl1
          have hgb₀ : e₀.giveBackSlotTy? [r] = some slotTy := by
            have h0 := (hact_map elems).2 0 (by simp [activeTys, hact])
            simpa [activeElems, he₀, activeTys, hact] using h0
          dsimp only; rw [he₀]
          iintro H; ihave %H0 := ih idx e₀ pins slotTy a_slot hgb₀ $$ H
          ipureintro; rw [spCarrierArrayLensMatch]; dsimp only
          simp [takeSlotArgForTuple?, takeSlotArgForActiveTys?, hact, he₀]; exact H0
        | cons t₁ rest' =>
          simp only [hact, combineTupleBackTys, Option.some.injEq] at hgb; subst hgb
          have hl_ge : activeElems.length = (t₀ :: t₁ :: rest').length := by
            dsimp only [activeElems]; rw [← (hact_map elems).1]; exact congrArg List.length hact
          obtain ⟨e₀, e₁, es', he_eq⟩ : ∃ e₀ e₁ es', activeElems = e₀ :: e₁ :: es' := by
            cases activeElems with | nil => simp at hl_ge | cons a l1 => cases l1 with | nil => simp at hl_ge | cons b l2 => exact ⟨a, b, l2, rfl⟩
          dsimp only; rw [he_eq]
          simp only [SymTy.eraseSlotTy, map_attach_eq_core]
          have hlen_er : ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy).length = (e₀ :: e₁ :: es').length := by
            rw [List.length_map, ← he_eq]; exact hl_ge.symm
          simp only [hlen_er, ↓reduceDIte]
          let a_tup := cast (sc.ctx.carrier_tuple (t₀ :: t₁ :: rest')) a_slot
          let a_er := cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.tuple (t₀ :: t₁ :: rest'))).symm) a_slot
          let a_tup_er := cast (sc.ctx.carrier_tuple ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy)) a_er
          have heq_tup : HEq a_tup a_tup_er := (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
          have hup := sph_unpackRightProd_eraseSlotTy (t₀ :: t₁ :: rest') a_tup a_tup_er heq_tup
          have htup_walk : ∀ (k idx' : Nat) (pins' : List MrPlace) (es_r : List SymTy) (vs_r : List (Σ τ, sc.ctx.carrier τ)),
              k + es_r.length = (t₀ :: t₁ :: rest').length → vs_r.length = es_r.length →
              (∀ i (hi : i < es_r.length),
                es_r[i] = (e₀ :: e₁ :: es')[k + i]'(by rw [← he_eq, hl_ge]; omega) ∧
                let p_er := vs_r[i]'(by omega)
                let p_orig := (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k + i]'(by rw [sc.ctx.unpackRightProd_length]; omega)
                p_er.1 = p_orig.1.eraseSlotTy ∧ HEq p_orig.2 p_er.2) →
              (OwnWireOrigAtTuple sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                fuel' idx' es_r vs_r pins').1 ⊢@{IProp GF}
              ⌜∀ i (hi : i < es_r.length),
                let p_orig := (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k + i]'(by rw [sc.ctx.unpackRightProd_length]; omega)
                spCarrierArrayLensMatch sc.ctx r (e₀ :: e₁ :: es')[k + i] p_orig.1 p_orig.2⌝ := by
            intro k idx' pins' es_r; induction es_r generalizing k idx' pins' with
            | nil => intro vs_r _ _ _; cases vs_r <;> (iintro _; ipureintro; intro _ h; cases h)
            | cons eᵢ es_r ih_r =>
              intro vs_r hsum hl_v hspec; cases vs_r with | nil => simp at hl_v | cons ⟨τᵢ, aᵢ⟩ vs_r =>
                rw [OwnWireOrigAtTuple.eq_def]; dsimp only
                have hsp0 := hspec 0 (Nat.zero_lt_succ _)
                have hgb_i : eᵢ.giveBackSlotTy? [r] = some ((t₀ :: t₁ :: rest')[k]'(by omega)) := by
                  have h0 := (hact_map elems).2 k (by simp [activeTys, hact]; omega)
                  have ha0 : activeTys[k]'(by simp [activeTys, hact]; omega) = (t₀ :: t₁ :: rest')[k]'(by omega) := by simp [activeTys, hact]
                  rw [ha0] at h0; simpa [activeElems, he_eq, hsp0.1] using h0
                have hpo_fst : (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].1 = (t₀ :: t₁ :: rest')[k] :=
                  sc.ctx.unpackRightProd_fst_eq_getElem (t₀ :: t₁ :: rest') a_tup k (by omega)
                let s_k := (t₀ :: t₁ :: rest')[k]'(by omega)
                let a_k : sc.ctx.carrier s_k := cast (congrArg sc.ctx.carrier hpo_fst) (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].2
                have ha_er_eq : HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem s_k).symm) a_k) aᵢ :=
                  (cast_heq _ _).trans ((cast_heq _ _).trans hsp0.2.2)
                have hτ_eq : s_k.eraseSlotTy = τᵢ := by rw [← hpo_fst]; exact hsp0.2.1.symm
                have hstep_eq : OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                      fuel' idx' eᵢ pins' τᵢ aᵢ =
                    OwnWireOrigAtStep sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
                      fuel' idx' eᵢ pins' s_k.eraseSlotTy (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem s_k).symm) a_k) := by
                  clear ih_r hspec; subst hτ_eq; congr 1; exact eq_of_heq ha_er_eq.symm
                iintro ⟨Hhd, Htl⟩
                ihave %Hhd_al := ih idx' eᵢ pins' s_k a_k hgb_i $$ (by rw [← hstep_eq]; iexact Hhd)
                ihave %Htl_al := ih_r (k + 1) _ _ vs_r (by omega) (Nat.succ.inj hl_v) (fun i hi => by
                  have hs := hspec (i + 1) (Nat.succ_lt_succ hi)
                  rw [show k + (i + 1) = k + 1 + i by omega] at hs; exact hs) $$ Htl
                ipureintro; intro i hi; cases i with
                | zero =>
                  dsimp only; rw [Nat.add_zero] at *; rw [← hsp0.1]
                  have : spCarrierArrayLensMatch sc.ctx r eᵢ _ (unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup)[k].2 := by
                    clear Hhd_al Htl_al hstep_eq hτ_eq ha_er_eq; cases hpo_fst; exact Hhd_al
                  exact this
                | succ i' =>
                  have h1 := Htl_al i' (Nat.lt_of_succ_lt_succ hi)
                  rw [show k + 1 + i' = k + (i' + 1) by omega] at h1; exact h1
          iintro Htup
          ihave %Hall := htup_walk 0 idx pins (e₀ :: e₁ :: es')
            (unpackRightProd sc.ctx ((t₀ :: t₁ :: rest').map SymTy.eraseSlotTy) a_tup_er)
            (by simp [← he_eq, hl_ge]) (by rw [sc.ctx.unpackRightProd_length, List.length_map, ← hl_ge, he_eq])
            (fun i hi => by
              have hi' : i < (t₀ :: t₁ :: rest').length := by rw [← hl_ge, he_eq]; exact hi
              have hu := hup.2.2 i hi'; refine ⟨rfl, hu.2.1.trans (congrArg SymTy.eraseSlotTy hu.1.symm), hu.2.2⟩) $$ Htup
          ipureintro; rw [spCarrierArrayLensMatch]; dsimp only
          simp only [takeSlotArgForTuple?, takeSlotArgForActiveTys?, hact, ↓reduceDIte]
          refine ⟨by rw [← he_eq, hl_ge, sc.ctx.unpackRightProd_length], fun p hp => ?_⟩
          obtain ⟨k, hk_z, hget_z⟩ := List.mem_iff_getElem.mp hp
          have hk_l : k < (t₀ :: t₁ :: rest').length := by
            rw [List.length_zip, ← he_eq, hl_ge, sc.ctx.unpackRightProd_length, Nat.min_self] at hk_z; exact hk_z
          have hgz := List.getElem_zip (l₁ := activeElems) (l₂ := unpackRightProd sc.ctx (t₀ :: t₁ :: rest') a_tup) hk_z
          rw [hget_z] at hgz
          have he_k : activeElems[k] = (e₀ :: e₁ :: es')[k] := by simp [he_eq]
          rw [← hgz.1, ← hgz.2, he_k]; exact Hall k (by rw [← he_eq, hl_ge]; exact hk_l)
    | array elem len =>
      rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
      rcases hgb with ⟨t_s, hgb_el, rfl⟩
      simp only [SymTy.eraseSlotTy]; dsimp only; split
      · rename_i hc_len; simp only [Bool.and_eq_true, beq_iff_eq] at hc_len
        let xs := cast (sc.ctx.carrier_array t_s len) a_slot
        let xs_er := cast (sc.ctx.carrier_array t_s.eraseSlotTy len)
          (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem (.array t_s len)).symm) a_slot)
        have hseq_al : ∀ (idx' : Nat) (pins' : List MrPlace) (gs : List (sc.ctx.carrier t_s)) (gs_er : List (sc.ctx.carrier t_s.eraseSlotTy)),
            gs.length = gs_er.length →
            (∀ i (hi : i < gs.length), HEq (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) gs[i]) (gs_er[i]'(by omega))) →
            (OwnWireOrigAtSeq sc.env sc.ctx sc.bridge opaqueSpec γt shrPool subTicket ticket ℓ_outer r
              fuel' elem t_s.eraseSlotTy idx' gs_er pins').1 ⊢@{IProp GF}
            ⌜∀ g ∈ gs, spCarrierArrayLensMatch sc.ctx r elem t_s g⌝ := by
          intro idx' pins' gs; induction gs generalizing idx' pins' with
          | nil => intro gs_er _ _; cases gs_er <;> (iintro _; ipureintro; intro _ h; cases h)
          | cons g gs ihg =>
            intro gs_er hl_g hheq; cases gs_er with | nil => simp at hl_g | cons g_er gs_er =>
              rw [OwnWireOrigAtSeq.eq_def]; dsimp only
              have heq0 : cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm) g = g_er :=
                eq_of_heq (hheq 0 (Nat.zero_lt_succ _))
              iintro ⟨Hhd, Htl⟩
              ihave %Hal_hd := ih idx' elem pins' t_s g hgb_el $$ (by rw [heq0]; iexact Hhd)
              ihave %Hal_tl := ihg _ _ gs_er (Nat.succ.inj hl_g) (fun i hi => hheq (i + 1) (Nat.succ_lt_succ hi)) $$ Htl
              ipureintro; intro z hz; rcases List.mem_cons.mp hz with rfl | htl; exact Hal_hd; exact Hal_tl z htl
        have heq_xs : HEq (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))) xs_er := by
          have hca : sc.ctx.carrier t_s = sc.ctx.carrier t_s.eraseSlotTy := sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm
          cases hca; exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
        have hlen_xs : xs.length = xs_er.length := by
          have : xs.length = (xs.map (cast (sc.ctx.carrier_eq_of_eraseSlotTy_eq (oss_eraseSlotTy_idem t_s).symm))).length := by simp
          rw [this]; exact congrArg List.length (eq_of_heq heq_xs)
        iintro Hseq
        ihave %Hall_x := hseq_al idx pins xs xs_er hlen_xs (fun i hi => by
          have hm := congrArg (fun l => l[i]?) (eq_of_heq heq_xs)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega : i < xs_er.length), Option.map_some, Option.some.injEq] at hm
          rw [hm]) $$ Hseq
        ipureintro; rw [spCarrierArrayLensMatch]; exact ⟨rfl, hlen_xs.trans hc_len.2, Hall_x⟩
      · exact BI.false_elim
    | _ => iintro _; ipureintro; cases ‹SymTy› <;> simp [spCarrierArrayLensMatch]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_splitPendingRelayAtSlot_indep_acc_on_mem
    (ctx : PolyTyCtx Eff krate fd) {r : RegionVar} (hr : r ≠ .erased) :
    ∀ (fuel : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc₁ acc₂ : SlotValMap ctx) (k : BackSlotKey),
      symValFuelSize v + symTyFuelSize ty < fuel →
      (∃ R, splitPendingArgOK R v ty = true ∨ splitPendingArgOKDag R v ty = true) →
      SpNoBorrowSlice v ty →
      ty.giveBackSlotTy? [r] = some slotTy →
      spCarrierArrayLensMatch ctx r ty slotTy a_slot →
      ((∃ ℓ' ty', k = .loan ℓ' ∧ (ℓ', ty') ∈ spPipeBorrowMutsAt r v ty) ∨
       (∃ σ' τ_s, k = .proj σ' r ∧ (σ', τ_s) ∈ spPipeProjSymsAt r v ty)) →
      splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc₁ k =
        splitPendingRelayAtSlot ctx r fuel v ty slotTy a_slot acc₂ k := by
  have hcongr_acc : ∀ (fuel' : Nat) (v : SymVal) (ty slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc₁ acc₂ : SlotValMap ctx) (k : BackSlotKey),
      acc₁ k = acc₂ k →
      splitPendingRelayAtSlot ctx r fuel' v ty slotTy a_slot acc₁ k =
        splitPendingRelayAtSlot ctx r fuel' v ty slotTy a_slot acc₂ k := by
    intro fuel'; induction fuel' with
    | zero => intro _ _ _ _ _ _ _ h; exact h
    | succ f' ih =>
      intro v ty slotTy a_slot acc₁ acc₂ k h
      cases v <;> cases ty <;> try exact h
      case borrowMut.ref ℓ_in w ρ' ty' rk =>
        cases rk with | Shared => exact h | Mut =>
          dsimp only [splitPendingRelayAtSlot]; split
          · split
            · simp only [SlotValMap.insert]; split <;> [rfl; exact h]
            · exact h
          · exact ih w ty' slotTy a_slot acc₁ acc₂ k h
      case symB.scalar σ' _ | symB.tuple σ' _ | symB.array σ' _ _ | symB.slice σ' _ | symB.adt σ' _ _ _ _
         | symB.box σ' _ | symB.ref σ' _ _ | symB.rawPtr σ' _ | symB.fnDef σ' _ | symB.fnPtr σ' _
         | symB.typeVar σ' _ | symB.traitType σ' _ | symB.never | symB.pattern σ' _ _ =>
        dsimp only [splitPendingRelayAtSlot]; split
        · simp only [SlotValMap.insert]; split <;> [rfl; exact h]
        · exact h
      case box.box w ty' => exact ih w ty' slotTy a_slot acc₁ acc₂ k h
      case box.pattern w base _ => exact ih (.box w) base slotTy a_slot acc₁ acc₂ k h
      case tuple.tuple vs ts =>
        dsimp only [splitPendingRelayAtSlot]
        cases takeSlotArgForTuple? ctx r ts slotTy a_slot with
        | none => exact h
        | some slotVals =>
          let activePairs := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
          have hf : ∀ (ps : List ((SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ))) (m₁ m₂ : SlotValMap ctx),
              m₁ k = m₂ k →
              (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r f' vᵢ tᵢ sTy aᵢ mAcc) m₁) k =
                (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r f' vᵢ tᵢ sTy aᵢ mAcc) m₂) k := by
            intro ps; induction ps with | nil => intro _ _ hm; exact hm | cons p ps ihp =>
              intro m₁ m₂ hm; simp only [List.foldl_cons]; exact ihp _ _ (ih p.1.1 p.1.2 p.2.1 p.2.2 m₁ m₂ k hm)
          exact hf (activePairs.zip slotVals) acc₁ acc₂ h
      case array.array _ vs ty' len =>
        cases slotTy with | _ => exact h | array t_s len' =>
          dsimp only [splitPendingRelayAtSlot]
          have hf : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m₁ m₂ : SlotValMap ctx),
              m₁ k = m₂ k →
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f' vᵢ ty' t_s aᵢ mAcc) m₁) k =
                (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f' vᵢ ty' t_s aᵢ mAcc) m₂) k := by
            intro ps; induction ps with | nil => intro _ _ hm; exact hm | cons p ps ihp =>
              intro m₁ m₂ hm; simp only [List.foldl_cons]; exact ihp _ _ (ih p.1 ty' t_s p.2 m₁ m₂ k hm)
          exact hf _ acc₁ acc₂ h
      case slice.slice _ vs ty' =>
        cases slotTy with | _ => exact h | slice t_s =>
          dsimp only [splitPendingRelayAtSlot]
          have hf : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m₁ m₂ : SlotValMap ctx),
              m₁ k = m₂ k →
              (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f' vᵢ ty' t_s aᵢ mAcc) m₁) k =
                (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r f' vᵢ ty' t_s aᵢ mAcc) m₂) k := by
            intro ps; induction ps with | nil => intro _ _ hm; exact hm | cons p ps ihp =>
              intro m₁ m₂ hm; simp only [List.foldl_cons]; exact ihp _ _ (ih p.1 ty' t_s p.2 m₁ m₂ k hm)
          exact hf _ acc₁ acc₂ h
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ fuel' ih =>
    intro v ty slotTy a_slot acc₁ acc₂ k hfuel ⟨R, hok⟩ hnbs hgb hal hmem
    cases v with
    | symB σ ty_s =>
      rcases hmem with ⟨_, _, _, hm⟩ | ⟨σ', τ_s, rfl, hm⟩
      · simp [spPipeBorrowMutsAt] at hm
      · simp only [spPipeProjSymsAt, hgb, Option.isSome_some, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, _⟩ := hm
        have hcr := sph_containsRegion_of_giveBackSlotTy?_some hr hgb
        have hins : ∀ acc, splitPendingRelayAtSlot ctx r (fuel' + 1) (.symB σ ty_s) ty slotTy a_slot acc =
            acc.insert (.proj σ r) slotTy a_slot := fun acc => by cases ty <;> simp [splitPendingRelayAtSlot, hcr]
        rw [hins acc₁, hins acc₂]; simp [SlotValMap.insert]
    | borrowMut ℓ_in w =>
      cases ty with
      | ref ρ' ty' rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        by_cases hρ : ρ' = r
        · subst hρ
          rcases hmem with ⟨ℓ', ty'', rfl, hm⟩ | ⟨_, _, _, hm⟩
          · simp only [spPipeBorrowMutsAt, beq_self_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, _⟩ := hm
            have her : slotTy.eraseSlotTy = ty'.eraseSlotTy := by
              rw [SymTy.giveBackSlotTy?] at hgb; simp only [List.contains, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hgb
              rw [← hgb, oss_eraseSlotTy_idem]
            simp [splitPendingRelayAtSlot, her, SlotValMap.insert]
          · simp [spPipeProjSymsAt] at hm
        · have hbf : (ρ' == r) = false := beq_false_of_ne hρ
          have hcf : ([r] : List RegionVar).contains ρ' = false := by simp [List.contains, hρ]
          have hgb' : ty'.giveBackSlotTy? [r] = some slotTy := by rw [SymTy.giveBackSlotTy?] at hgb; simpa [hcf] using hgb
          have hf' : symValFuelSize w + symTyFuelSize ty' < fuel' := by
            have := sph_symValFuel_mono.2.1 ℓ_in w rfl; have := sph_symTyFuel_mono.2.1 ρ' ty' .Mut; omega
          have hok' : ∃ R', splitPendingArgOK R' w ty' = true ∨ splitPendingArgOKDag R' w ty' = true :=
            ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
          have hal' : spCarrierArrayLensMatch ctx r ty' slotTy a_slot := by
            rw [spCarrierArrayLensMatch] at hal; simpa [hbf] using hal
          have hnbs' : SpNoBorrowSlice w ty' := by simpa [SpNoBorrowSlice] using hnbs
          have hmem' : (∃ ℓ' ty₀, k = .loan ℓ' ∧ (ℓ', ty₀) ∈ spPipeBorrowMutsAt r w ty') ∨
              (∃ σ' τ_s, k = .proj σ' r ∧ (σ', τ_s) ∈ spPipeProjSymsAt r w ty') := by
            simpa [spPipeBorrowMutsAt, spPipeProjSymsAt, hbf] using hmem
          simpa [splitPendingRelayAtSlot, hbf] using ih w ty' slotTy a_slot acc₁ acc₂ k hf' hok' hnbs' hgb' hal' hmem'
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | box w =>
      cases ty with
      | box ty' =>
        have hf' : symValFuelSize w + symTyFuelSize ty' < fuel' := by
          have := sph_symValFuel_mono.1 w ty' rfl; have := sph_symTyFuel_mono.1 ty'; omega
        have hgb' : ty'.giveBackSlotTy? [r] = some slotTy := by simpa [SymTy.giveBackSlotTy?] using hgb
        have hok' : ∃ R', splitPendingArgOK R' w ty' = true ∨ splitPendingArgOKDag R' w ty' = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        have hal' : spCarrierArrayLensMatch ctx r ty' slotTy a_slot := by simpa [spCarrierArrayLensMatch] using hal
        simpa [splitPendingRelayAtSlot] using ih w ty' slotTy a_slot acc₁ acc₂ k hf' hok'
          (by simpa [SpNoBorrowSlice] using hnbs) hgb' hal' hmem
      | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    | tuple vs =>
      obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 vs rfl
      dsimp only [splitPendingRelayAtSlot]
      rw [spCarrierArrayLensMatch] at hal; dsimp only at hal
      cases htk : takeSlotArgForTuple? ctx r ts slotTy a_slot with
      | none => simp [htk] at hal
      | some slotVals =>
        simp only [htk] at hal
        let activePairs := (vs.zip ts).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)
        have hlen_ap : activePairs.length = slotVals.length := by
          have : activePairs.map Prod.snd = ts.filter (fun e => (e.giveBackSlotTy? [r]).isSome) := by
            clear hgb hok htk hal hmem ih; dsimp only [activePairs]; induction vs generalizing ts with
            | nil => cases ts <;> rfl | cons x xs ihx => cases ts with | nil => simp at hlen | cons y ys =>
              simp only [List.zip_cons_cons, List.filter_cons, List.map_cons]; cases (y.giveBackSlotTy? [r]).isSome <;> simp [ihx (Nat.succ.inj hlen)]
          rw [← List.length_map (f := Prod.snd), this]; exact hal.1
        have hzm_ok : ∀ p ∈ vs.zip ts, ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip ts := fun p hm => by
          clear hgb hok htk hal hmem ih hlen_ap; induction vs generalizing ts with | nil => cases hm | cons x xs ihx => cases ts with | nil => cases hm | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hm ⊢
            rcases hm with rfl | htl; exact ⟨.head _, .head _⟩
            obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
        have hmem_ap : ∃ p ∈ activePairs,
            (∃ ℓ' ty', k = .loan ℓ' ∧ (ℓ', ty') ∈ spPipeBorrowMutsAt r p.1 p.2) ∨
            (∃ σ' τ_s, k = .proj σ' r ∧ (σ', τ_s) ∈ spPipeProjSymsAt r p.1 p.2) := by
          rcases hmem with ⟨ℓ', ty', rfl, hm⟩ | ⟨σ', τ_s, rfl, hm⟩
          · simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm; rcases hm with ⟨⟨vᵢ, tᵢ⟩, hz, hmᵢ⟩
            have hokᵢ : ∃ R', splitPendingArgOK R' vᵢ tᵢ = true ∨ splitPendingArgOKDag R' vᵢ tᵢ = true :=
              ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ (hzm_ok _ hz).choose_spec)⟩
            have hgbᵢ : (tᵢ.giveBackSlotTy? [r]).isSome = true := by
              cases h0 : tᵢ.giveBackSlotTy? [r] with | some _ => rfl | none =>
                exfalso; have := (sph_spPipeLists_nil_of_giveBack_none hokᵢ h0).1; rw [this] at hmᵢ; cases hmᵢ
            exact ⟨(vᵢ, tᵢ), List.mem_filter.mpr ⟨hz, hgbᵢ⟩, Or.inl ⟨ℓ', ty', rfl, hmᵢ⟩⟩
          · simp only [spPipeProjSymsAt, List.mem_flatMap] at hm; rcases hm with ⟨⟨vᵢ, tᵢ⟩, hz, hmᵢ⟩
            have hokᵢ : ∃ R', splitPendingArgOK R' vᵢ tᵢ = true ∨ splitPendingArgOKDag R' vᵢ tᵢ = true :=
              ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ (hzm_ok _ hz).choose_spec)⟩
            have hgbᵢ : (tᵢ.giveBackSlotTy? [r]).isSome = true := by
              cases h0 : tᵢ.giveBackSlotTy? [r] with | some _ => rfl | none =>
                exfalso; have := (sph_spPipeLists_nil_of_giveBack_none hokᵢ h0).2; rw [this] at hmᵢ; cases hmᵢ
            exact ⟨(vᵢ, tᵢ), List.mem_filter.mpr ⟨hz, hgbᵢ⟩, Or.inr ⟨σ', τ_s, rfl, hmᵢ⟩⟩
        obtain ⟨p_hit, hp_mem, hkp⟩ := hmem_ap
        obtain ⟨k_idx, hk_ap, hk_p⟩ := List.mem_iff_getElem.mp hp_mem
        have hk_sv : k_idx < (activePairs.zip slotVals).length := by simp [hk_ap, hlen_ap]
        let sv_hit := slotVals[k_idx]'(by omega)
        have hq_mem : (p_hit, sv_hit) ∈ activePairs.zip slotVals := by
          have hg := List.getElem_zip (l₁ := activePairs) (l₂ := slotVals) hk_sv
          rw [hk_p] at hg; exact hk_p ▸ (hg ▸ List.getElem_mem hk_sv)
        have hfold_congr : ∀ (ps : List ((SymVal × SymTy) × (Σ τ : SymTy, ctx.carrier τ))) (m₁ m₂ : SlotValMap ctx),
            m₁ k = m₂ k →
            (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r fuel' vᵢ tᵢ sTy aᵢ mAcc) m₁) k =
              (ps.foldl (fun mAcc ((vᵢ, tᵢ), ⟨sTy, aᵢ⟩) => splitPendingRelayAtSlot ctx r fuel' vᵢ tᵢ sTy aᵢ mAcc) m₂) k := by
          intro ps; induction ps with | nil => intro _ _ hm; exact hm | cons q qs ihq =>
            intro m₁ m₂ hm; simp only [List.foldl_cons]; exact ihq _ _ (hcongr_acc fuel' q.1.1 q.1.2 q.2.1 q.2.2 m₁ m₂ k hm)
        obtain ⟨pre, post, hsplit_z⟩ := List.append_of_mem hq_mem
        rw [hsplit_z, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
        apply hfold_congr post
        have hhz := List.mem_filter.mp hp_mem
        have hv_hit : p_hit.1 ∈ vs := (List.of_mem_zip hhz.1).1
        have ht_hit : p_hit.2 ∈ ts := (List.of_mem_zip hhz.1).2
        have hok_hit : ∃ R', splitPendingArgOK R' p_hit.1 p_hit.2 = true ∨ splitPendingArgOKDag R' p_hit.1 p_hit.2 = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ (hzm_ok _ hhz.1).choose_spec)⟩
        have hnbs_hit : SpNoBorrowSlice p_hit.1 p_hit.2 := (by simpa [SpNoBorrowSlice] using hnbs).2 _ hhz.1
        obtain ⟨sTy_hit, hgb_hit⟩ := Option.isSome_iff_exists.mp hhz.2
        have hsv_eq : sv_hit.1 = sTy_hit := by
          have hm1 : (ts.filterMap (·.giveBackSlotTy? [r])).length = activePairs.length := by
            clear hgb hok htk hal hmem ih hlen_ap hq_mem hsplit_z; dsimp only [activePairs]; induction vs generalizing ts with
            | nil => cases ts <;> rfl | cons x xs ihx => cases ts with | nil => simp at hlen | cons y ys =>
              simp only [List.zip_cons_cons, List.filter_cons, List.filterMap_cons]; cases y.giveBackSlotTy? [r] <;> simp [ihx (Nat.succ.inj hlen)]
          have hfm_get : (ts.filterMap (·.giveBackSlotTy? [r]))[k_idx]'(by omega) = sTy_hit := by
            clear hgb hok htk hal hmem ih hlen_ap hq_mem hsplit_z
            have hact_map : ∀ (us : List SymVal) (ws : List SymTy) (idx : Nat),
                us.length = ws.length → idx < ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).length →
                ∀ s, ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome))[idx].2.giveBackSlotTy? [r] = some s →
                (ws.filterMap (·.giveBackSlotTy? [r]))[idx]'(by
                  have hml : (ws.filterMap (·.giveBackSlotTy? [r])).length = ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).length := by
                    clear hgb hok htk hal hmem ih; induction us generalizing ws with | nil => cases ws <;> rfl | cons x xs ihx => cases ws with | nil => simp_all | cons y ys =>
                      simp only [List.zip_cons_cons, List.filter_cons, List.filterMap_cons]; cases y.giveBackSlotTy? [r] <;> simp [ihx (Nat.succ.inj ‹_›)]
                  omega) = s := by
              intro us; induction us with
              | nil => intro ws idx _ hlt; cases ws <;> simp at hlt
              | cons u us ihu =>
                intro ws idx hl hlt s hs; cases ws with | nil => simp at hl | cons w ws =>
                  simp only [List.zip_cons_cons, List.filter_cons, List.filterMap_cons] at hlt hs ⊢
                  cases hw : w.giveBackSlotTy? [r] with
                  | none => simp only [hw, Option.isSome_none] at hlt hs ⊢; exact ihu ws idx (Nat.succ.inj hl) hlt s hs
                  | some sw =>
                    simp only [hw, Option.isSome_some] at hlt hs ⊢
                    cases idx with
                    | zero => simp only [List.getElem_cons_zero] at hs ⊢; rw [hw] at hs; injection hs
                    | succ idx' => exact ihu ws idx' (Nat.succ.inj hl) (by simp at hlt; omega) s hs
            exact hact_map vs ts k_idx hlen hk_ap sTy_hit (by rw [hk_p]; exact hgb_hit)
          dsimp only [sv_hit, takeSlotArgForTuple?, takeSlotArgForActiveTys?] at htk ⊢
          cases hfm : ts.filterMap (·.giveBackSlotTy? [r]) with
          | nil => rw [hfm] at hm1; omega
          | cons t₀ rest =>
            cases rest with
            | nil =>
              have hk0 : k_idx = 0 := by rw [hfm] at hm1; simp at hm1; omega
              subst hk0; simp only [hfm] at hfm_get htk
              split at htk
              · cases htk; simpa using hfm_get.symm
              · split at htk <;> cases htk; simpa using hfm_get.symm
            | cons t₁ rest' =>
              simp only [hfm] at hfm_get htk
              split at htk
              · cases htk
                have hf1 := ctx.unpackRightProd_fst_eq_getElem (t₀ :: t₁ :: rest') _ k_idx (by rw [← hfm]; omega)
                rw [hf1]; exact hfm_get
              · split at htk; cases htk
                have hf1 := ctx.unpackRightProd_fst_eq_getElem (t₀ :: t₁ :: rest') _ k_idx (by rw [← hfm]; omega)
                rw [hf1]; exact hfm_get; cases htk
        have hal_hit : spCarrierArrayLensMatch ctx r p_hit.2 sv_hit.1 sv_hit.2 := by
          have hp_z : (activeElems[k_idx]'(by omega), sv_hit) ∈ activeElems.zip slotVals := by
            have := List.getElem_zip (l₁ := activeElems) (l₂ := slotVals) (i := k_idx) (by simp [hal.1, hlen_ap, hk_ap])
            rw [← this]; exact List.getElem_mem _
          have h_ap_e : activeElems[k_idx]'(by omega) = p_hit.2 := by
            clear hgb hok htk hal hmem ih hlen_ap hq_mem hsplit_z hok_hit hnbs_hit hgb_hit hsv_eq
            have h1 : ∀ (us : List SymVal) (ws : List SymTy) (idx : Nat),
                us.length = ws.length → idx < ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).length →
                (ws.filter (fun e => (e.giveBackSlotTy? [r]).isSome))[idx]'(by
                  have hml : (ws.filter (fun e => (e.giveBackSlotTy? [r]).isSome)).length = ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome)).length := by
                    clear hgb hok htk hal hmem ih; induction us generalizing ws with | nil => cases ws <;> rfl | cons x xs ihx => cases ws with | nil => simp_all | cons y ys =>
                      simp only [List.zip_cons_cons, List.filter_cons]; cases (y.giveBackSlotTy? [r]).isSome <;> simp [ihx (Nat.succ.inj ‹_›)]
                  omega) = ((us.zip ws).filter (fun p => (p.2.giveBackSlotTy? [r]).isSome))[idx].2 := by
              intro us; induction us with | nil => intro ws idx _ hlt; cases ws <;> simp at hlt | cons u us ihu =>
                intro ws idx hl hlt; cases ws with | nil => simp at hl | cons w ws =>
                  simp only [List.zip_cons_cons, List.filter_cons] at hlt ⊢
                  cases hw : (w.giveBackSlotTy? [r]).isSome with
                  | false => simp only [hw] at hlt ⊢; exact ihu ws idx (Nat.succ.inj hl) hlt
                  | true => simp only [hw] at hlt ⊢; cases idx with | zero => rfl | succ idx' => exact ihu ws idx' (Nat.succ.inj hl) (by simp at hlt; omega)
            have := h1 vs ts k_idx hlen hk_ap; rw [hk_p] at this; exact this
          rw [← h_ap_e]; exact hal.2 _ hp_z
        have hgb_sv : p_hit.2.giveBackSlotTy? [r] = some sv_hit.1 := hsv_eq ▸ hgb_hit
        have hf_hit : symValFuelSize p_hit.1 + symTyFuelSize p_hit.2 < fuel' := by
          have := sph_symValFuel_mono.2.2.1 vs p_hit.1 rfl hv_hit; have := sph_symTyFuel_mono.2.2.1 ts p_hit.2 ht_hit; omega
        exact ih p_hit.1 p_hit.2 sv_hit.1 sv_hit.2 _ _ k hf_hit hok_hit hnbs_hit hgb_sv hal_hit hkp
    | array et es =>
      obtain ⟨el, len, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).2.2.1 et es rfl
      rw [SymTy.giveBackSlotTy?] at hgb; simp only [Option.map_eq_some_iff] at hgb
      rcases hgb with ⟨t_s, hgb_el, rfl⟩
      rw [spCarrierArrayLensMatch] at hal; dsimp only [splitPendingRelayAtSlot] at hal ⊢
      rcases hal with ⟨_, hlen_xs, hal_xs⟩
      let xs := cast (ctx.carrier_array t_s len) a_slot
      have hmem_e : ∃ (k_idx : Nat) (hk_e : k_idx < es.length),
          (∃ ℓ' ty', k = .loan ℓ' ∧ (ℓ', ty') ∈ spPipeBorrowMutsAt r es[k_idx] el) ∨
          (∃ σ' τ_s, k = .proj σ' r ∧ (σ', τ_s) ∈ spPipeProjSymsAt r es[k_idx] el) := by
        rcases hmem with ⟨ℓ', ty', rfl, hm⟩ | ⟨σ', τ_s, rfl, hm⟩
        · simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
          obtain ⟨k_i, hk_i, rfl⟩ := List.mem_iff_getElem.mp he; exact ⟨k_i, hk_i, Or.inl ⟨ℓ', ty', rfl, hme⟩⟩
        · simp only [spPipeProjSymsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
          obtain ⟨k_i, hk_i, rfl⟩ := List.mem_iff_getElem.mp he; exact ⟨k_i, hk_i, Or.inr ⟨σ', τ_s, rfl, hme⟩⟩
      obtain ⟨k_idx, hk_e, hke⟩ := hmem_e
      have hk_x : k_idx < xs.length := by rw [hlen_xs, ← hlen]; exact hk_e
      have hk_z : k_idx < (es.zip xs).length := by simp [hk_e, hk_x]
      have hq_mem : (es[k_idx], xs[k_idx]) ∈ es.zip xs := by
        have hg := List.getElem_zip (l₁ := es) (l₂ := xs) hk_z; rw [← hg]; exact List.getElem_mem hk_z
      obtain ⟨pre, post, hsplit_z⟩ := List.append_of_mem hq_mem
      rw [hsplit_z, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
      have hfold_congr : ∀ (ps : List (SymVal × ctx.carrier t_s)) (m₁ m₂ : SlotValMap ctx),
          m₁ k = m₂ k →
          (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r fuel' vᵢ el t_s aᵢ mAcc) m₁) k =
            (ps.foldl (fun mAcc (vᵢ, aᵢ) => splitPendingRelayAtSlot ctx r fuel' vᵢ el t_s aᵢ mAcc) m₂) k := by
        intro ps; induction ps with | nil => intro _ _ hm; exact hm | cons q qs ihq =>
          intro m₁ m₂ hm; simp only [List.foldl_cons]; exact ihq _ _ (hcongr_acc fuel' q.1 el t_s q.2 m₁ m₂ k hm)
      apply hfold_congr post
      have he_m := List.getElem_mem hk_e; have hx_m := List.getElem_mem hk_x
      have hok_e : ∃ R', splitPendingArgOK R' es[k_idx] el = true ∨ splitPendingArgOKDag R' es[k_idx] el = true :=
        ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨es[k_idx], he_m⟩ (List.mem_attach _ _))⟩
      have hf_e : symValFuelSize es[k_idx] + symTyFuelSize el < fuel' := by
        have := sph_symValFuel_mono.2.2.2 et es es[k_idx] (Or.inl rfl) he_m; have := sph_symTyFuel_mono.2.2.2.1 el len; omega
      exact ih es[k_idx] el t_s xs[k_idx] _ _ k hf_e hok_e ((by simpa [SpNoBorrowSlice] using hnbs) _ he_m) hgb_el (hal_xs _ hx_m) hke
    | slice et es =>
      obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 et es rfl
      exfalso; have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
      rw [SymTy.giveBackSlotTy?] at hgb; have := sp_giveBackSlotTy?_none_of_hasBorrows_false [r] hnb_el; rw [this] at hgb; cases hgb
    | _ =>
      rcases hmem with ⟨_, _, _, hm⟩ | ⟨_, _, _, hm⟩ <;> cases ty <;> simp [spPipeBorrowMutsAt, spPipeProjSymsAt] at hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_splitPendingPostMap_agrees
    (ctx : PolyTyCtx Eff krate fd) (ℓ_orig : LLBC.Loan)
    (R_reg : List RegionVar) (v_inner : SymVal) (ty_in : SymTy) (m_out : SlotValMap ctx)
    (hnd_R : R_reg.Nodup) (hne_R : .erased ∉ R_reg)
    (hnd_m : (mutBorrowsInVal v_inner).Nodup)
    (hok : ∃ R, splitPendingArgOK R v_inner ty_in = true ∨ splitPendingArgOKDag R v_inner ty_in = true)
    (hnbs : SpNoBorrowSlice v_inner ty_in)
    (harr_len : ∀ r ∈ R_reg, ∀ slotTy a_slot, ty_in.giveBackSlotTy? [r] = some slotTy →
      m_out.getTyped? (.loanInner ℓ_orig r) slotTy = some a_slot → spCarrierArrayLensMatch ctx r ty_in slotTy a_slot) :
    ∀ (r : RegionVar) (slotTy : SymTy) (a_slot : ctx.carrier slotTy),
      r ∈ R_reg → ty_in.giveBackSlotTy? [r] = some slotTy →
      m_out.getTyped? (.loanInner ℓ_orig r) slotTy = some a_slot →
      spAgreeOnRegionKeys r v_inner ty_in
        (splitPendingRelayAtSlot ctx r (symValFuelSize v_inner + symTyFuelSize ty_in + 1)
          v_inner ty_in slotTy a_slot (SlotValMap.empty ctx))
        (splitPendingPostMap ctx ℓ_orig R_reg v_inner ty_in m_out) := by
  let fuel := symValFuelSize v_inner + symTyFuelSize ty_in + 1
  let m_clean : SlotValMap ctx :=
    (R_reg.filter fun r => (ty_in.giveBackSlotTy? [r]).isSome).foldl
      (fun acc r => acc.erase (.loanInner ℓ_orig r)) m_out
  have hfold_pres : ∀ (rs : List RegionVar) (r : RegionVar) (acc : SlotValMap ctx) (k : BackSlotKey),
      r ∉ rs →
      (∀ ℓ' ty', k = .loan ℓ' → (ℓ', ty') ∈ spPipeBorrowMutsAt r v_inner ty_in) →
      (∀ σ' r', k = .proj σ' r' → r' = r) →
      (rs.foldl (fun acc r' =>
        match ty_in.giveBackSlotTy? [r'] with
        | some sTy =>
          match m_out.getTyped? (.loanInner ℓ_orig r') sTy with
          | some a_s => splitPendingRelayAtSlot ctx r' fuel v_inner ty_in sTy a_s acc
          | none => acc
        | none => acc) acc) k = acc k := by
    intro rs r acc k hr_nin hkl hkp; induction rs generalizing acc with
    | nil => rfl
    | cons r' rs ihr =>
      simp only [List.foldl_cons]
      have hne : r' ≠ r := fun heq => hr_nin (heq ▸ .head _)
      rw [ihr _ (fun hm => hr_nin (.tail _ hm))]
      cases hg' : ty_in.giveBackSlotTy? [r'] with
      | none => rfl
      | some sTy' =>
        cases hm' : m_out.getTyped? (.loanInner ℓ_orig r') sTy' with
        | none => rfl
        | some a_s' =>
          exact sph_splitPendingRelayAtSlot_preserves_not_mem ctx r' fuel v_inner ty_in sTy' a_s' acc k
            (by simp [hg'])
            (fun ℓ' ty'' hk_eq hm_r' =>
              sph_spPipeBorrowMutsAt_disj_of_ne_reg hne.symm hnd_m (hkl ℓ' ty'' hk_eq) hm_r')
            (fun σ' r'' hk_eq => Or.inl (hkp σ' r'' hk_eq))
  have hfold_hit : ∀ (rs : List RegionVar) (r : RegionVar) (slotTy : SymTy) (a_slot : ctx.carrier slotTy)
      (acc : SlotValMap ctx) (k : BackSlotKey),
      rs.Nodup → r ∈ rs → r ≠ .erased → ty_in.giveBackSlotTy? [r] = some slotTy →
      m_out.getTyped? (.loanInner ℓ_orig r) slotTy = some a_slot →
      spCarrierArrayLensMatch ctx r ty_in slotTy a_slot →
      (∀ ℓ' ty', k = .loan ℓ' → (ℓ', ty') ∈ spPipeBorrowMutsAt r v_inner ty_in) →
      (∀ σ' r', k = .proj σ' r' → r' = r) →
      ((∃ ℓ' ty', k = .loan ℓ' ∧ (ℓ', ty') ∈ spPipeBorrowMutsAt r v_inner ty_in) ∨
       (∃ σ' τ_s, k = .proj σ' r ∧ (σ', τ_s) ∈ spPipeProjSymsAt r v_inner ty_in)) →
      (rs.foldl (fun acc r' =>
        match ty_in.giveBackSlotTy? [r'] with
        | some sTy =>
          match m_out.getTyped? (.loanInner ℓ_orig r') sTy with
          | some a_s => splitPendingRelayAtSlot ctx r' fuel v_inner ty_in sTy a_s acc
          | none => acc
        | none => acc) acc) k =
      (splitPendingRelayAtSlot ctx r fuel v_inner ty_in slotTy a_slot (SlotValMap.empty ctx)) k := by
    intro rs; induction rs with
    | nil => intro _ _ _ _ _ hnd hr; cases hr
    | cons r' rs ihr =>
      intro r slotTy a_slot acc k hnd hr hne_e hgb hm hal hkl hkp hmem
      obtain ⟨hni, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | htl
      · simp only [hgb, hm]
        rw [hfold_pres rs r _ k hni hkl hkp]
        exact sph_splitPendingRelayAtSlot_indep_acc_on_mem ctx hne_e fuel v_inner ty_in slotTy a_slot _ _ k
          (Nat.lt_succ_self _) hok hnbs hgb hal hmem
      · exact ihr r slotTy a_slot _ k hnd_tl htl hne_e hgb hm hal hkl hkp hmem
  intro r slotTy a_slot hr_m hgb hm
  have hne_e : r ≠ .erased := fun heq => hne_R (heq ▸ hr_m)
  have hal := harr_len r hr_m slotTy a_slot hgb hm
  refine ⟨fun ℓ' ty' hm_l => ?_, fun σ' τ_s hm_p => ?_⟩
  · exact hfold_hit R_reg r slotTy a_slot m_clean (.loan ℓ') hnd_R hr_m hne_e hgb hm hal
      (fun _ _ he => by cases he; exact hm_l) (fun _ _ he => by cases he) (Or.inl ⟨ℓ', ty', rfl, hm_l⟩)
  · exact hfold_hit R_reg r slotTy a_slot m_clean (.proj σ' r) hnd_R hr_m hne_e hgb hm hal
      (fun _ _ he => by cases he) (fun _ _ he => by cases he; rfl) (Or.inr ⟨σ', τ_s, rfl, hm_p⟩)


end SplitPendingInstSection2

end Aeneas.IrisWP
