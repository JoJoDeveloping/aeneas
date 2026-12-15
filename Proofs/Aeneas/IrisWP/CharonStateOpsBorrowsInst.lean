/-
  Phase-2 `BorrowsB3aHooks`, `BorrowsOps`, & `NestedEndShrB3aHooks` Concrete Instantiation
  (`Aeneas.IrisWP.CharonStateOpsBorrowsInst`, Milestone `M48` / Phase 2).

  Pre-staged for promotion into `Proofs/Aeneas/IrisWP/CharonStateOpsBorrowsInst.lean`:
  - Deletes obsolete `BorrowsB3aSupply` & `ExpandRefB3aSupply` external-supply wrappers
    (`ExpandRefOps` lives in `CharonStateOpsExpandRefInst`).
  - **Section 1 (Concrete Phase-2 Leaf Operational Theorems)**:
      1. `focusAnonHole_valid` (`OwnAnonPolyVals_focus_hole_acc` with `(anonApp? u).isSome = true`),
      2. `endShrLoan_localSidecar_fupd` & `activateResBor_localSidecar_fupd` (0-step `|={⊤}=>`
         via `unshareStepsApp_hiInstCtx_eq_zero`),
      3. `endShrLoan_absSidecar_fupd` & `endShrLoan_absSidecar_passthrough_fupd`
         (`AbsShrSidecarEntry.fire_unsharePin` + `topLevelOnly = true` passthrough),
      4. `endShrBorHole_reinit_bot`,
      5. `endMutLoanLocal_unsize_sym_extract` & `endMutLoanLocal_unsize_symB_extract`
         (via Phase-2 `SymEnvCoherence.symCoherent` / `symBCoherent`),
      6. `endMutLoanAbs_loanMutSlotPayload_of_resolved` & `endMutLoanAbs_loanMutSlotPayload_of_tyApp`,
      7. `splitPending_relay_outer_nil`,
      8. `mkSubpinShrParkEntry`, `mkSubpinShrParkEntry_recombine_full`, &
         `subpinShrTok_recombine_full`,
      9. `expandSymRefMut_carrier_extract` & `expandSymRefShr_carrier_extract` (no
         `AbsBorrowMutPlain` / `hflatShr` needed under Phase-2 `SymEnvCoherence.symBCoherent`),
     10. `expandSymRefMut_dagEntry` & `expandSymRefShr_dagEntry`.
  - **Section 2 (Concrete Phase-2 Hook Constructors — `#1..#7` Concrete from `CharonBorrowsPost48Delta`)**:
      - `mkNestedEndShrB3aHooks sc delta : NestedEndShrB3aHooks GF sc` (zero extra hypotheses),
      - `mkBorrowsB3aHooks` & `mkBorrowsOps`: concretely proves `#1` (`endShrLoanSymHoleTransport`),
        `#2` (`endShrLoanAbsHoleTransport` with Batch-106 3-way retirement), `#3`
        (`activateResBorTransport`), `#4/#5/#6` (`endShrBorHoleBorrow{Shr,Res}Transport`,
        `endShrBorHoleBorrowFake`), and `Nested` (`endShrLoanNestedTransport`), delegating only
        `#8..#11` mutable-loan transports to `CharonStateOpsBorrowsMut`.
  - **Section 3**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShr
import Proofs.Aeneas.IrisWP.ReorgSoundBorrows
import Proofs.Aeneas.IrisWP.ReorgSoundBorrowsNested
import Proofs.Aeneas.IrisWP.ReorgSoundExpandRef
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.LLBC.Reorg

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Concrete Phase-2 Leaf Operational Theorems -/

section ConcreteLeafOperations

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Concrete 1-hole focus & reassembly for Mode-B `.anonHole u C` (`(anonApp? u).isSome = true`)
    over `OwnAnonSlots ∗ OwnAnonPolyVals` (`OwnAnonPolyVals_focus_hole_acc`). -/
theorem focusAnonHole_valid
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (anonTy? : LLBC.Unnamed → Option SymTy) (anonApp? : LLBC.Unnamed → Option TyApp)
    (F_anon : LLBC.Unnamed → BorShrFracMap) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {C : SymValCtx} {v_root v_sub : SymVal}
    (hu : Ω.getAnon? u = some v_root) (happ : (anonApp? u).isSome = true)
    (hplug : v_root = C.plug v_sub) (hnotInShr : C.insideLoanShr = false)
    (hsz : ∀ τ_u, anonTy? u = some τ_u → SymCtxTraversesSized env C τ_u)
    (hnbot : llbcAnon u ≠ .bot) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ∗
      OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon Ω ⊢@{IProp GF}
      ∃ (τ_u τ_sub : SymTy) (t_u t' : TyApp) (p? : Option MrPlace) (v_llbc : LLBCVal),
        ⌜anonTy? u = some τ_u ∧ anonApp? u = some t_u⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt ((F_anon u).atCtx C) v_sub τ_sub v_llbc ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_h' : BorShrFracMap) (v_sub' : SymVal) (v_sub_llbc' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
            (∀ w v_w, (Ω.eraseAnon u).getAnon? w = some v_w →
              (∀ ℓ, v_w.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
              (∀ σ, v_w.containsSym σ = true → Γ'.get? σ = Γ.get? σ) ∧
              (∀ σ, v_w.containsSymB σ = true → Γ_symB'.get? σ = Γ_symB.get? σ) ∧
              (∀ σ e, v_w.containsSymB σ = true → Γ_symB.get? σ = some e →
                (∀ ℓ, e.valSym.containsLoan ℓ = true → L' ℓ = L ℓ) ∧
                (∀ σ', e.valSym.containsSym σ' = true → Γ'.get? σ' = Γ.get? σ') ∧
                (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨
                  e.valSym.containsBorrowShrRes ℓ = true) → S'.get? (L' ℓ) = S.get? (L ℓ))) ∧
              (∀ ℓ, (v_w.containsLoanShr ℓ = true ∨ v_w.containsBorrowShrRes ℓ = true) →
                S'.get? (L' ℓ) = S.get? (L ℓ)))⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub_llbc' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_h' v_sub' τ_sub v_sub_llbc' -∗
          ∃ v_root_llbc' : LLBCVal,
            let llbcAnon' := fun w => if w = u then v_root_llbc' else llbcAnon w
            let F_anon' := fun w => if w = u then (F_anon u).plugCtx C F_h' else F_anon w
            iprop(OwnAnonSlots env L' Γ' Γ_symB' S' γt anonTy? F_anon' llbcAnon'
                (Ω.setAnon u (C.plug v_sub')) ∗
              OwnAnonPolyVals env γt anonTy? anonApp? llbcAnon'
                (Ω.setAnon u (C.plug v_sub')))) := by
  refine (OwnAnonPolyVals_focus_hole_acc env L Γ Γ_symB S γt anonTy? anonApp? F_anon llbcAnon Ω
    hu happ hplug hnotInShr hsz hnbot).trans ?_
  iintro ⟨%τ_u, %τ_sub, %t_u, %t', %p?, %v_llbc, %hpure, #Htr, Hpl, Hfr, Hw⟩
  iexists τ_u, τ_sub, t_u, t', p?, v_llbc
  isplitr; · { ipureintro; exact ⟨hpure.1, hpure.2.1⟩ }
  iframe Hpl Hfr Hw

/-- Concrete `LocalShrSidecar` (`addrPins`-synced) **0-step** `|={⊤}=>` reassembly & unshare
    (`endShrLoan` on `.symHole h`), delegating to `borrows_unshareLocal_of_sidecar`. -/
theorem endShrLoan_localSidecar_fupd
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcov : side.Covers ledger (some bag.addrPins))
    {e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    (he : e ∈ ledger.entries)
    (hnoBor : ¬ Ω.containsBorrowShrRes e.ℓ_root) :
    bag.inv ∗ e.retTok ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      ∃ s : LocalShrSidecarEntry T GF Eff pc env γt,
        ⌜s ∈ side.entries ∧ s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧
          s.place = e.place ∧ s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧
          s.F_snap = e.F_snap ∧ s.pin = e.pin⌝ ∗
        (|={⊤}=>
          ∃ v' : LLBCVal,
            ⌜ShareRel v' e.pin.valLlbc⌝ ∗
            (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
            (if e.pin.ownsSnap then
               OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
             else iprop(emp)) ∗
            NaPool γt (↑unsyncN)) ∗
        bag.inv :=
  borrows_unshareLocal_of_sidecar hcov he hnoBor

/-- Concrete `LocalShrSidecar` (`addrPins`-synced) **0-step** `|={⊤}=>` reassembly & unshare for
    two-phase `activateResBor`, delegating to `borrows_unshareLocal_activateResBor_of_sidecar`. -/
theorem activateResBor_localSidecar_fupd
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {Ω : SymState} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId}
    {side : LocalShrSidecar T GF Eff pc env γt}
    {ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcov : side.Covers ledger (some bag.addrPins))
    {e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms}
    (he : e ∈ ledger.entries)
    (hnoShr : ¬ SymStateContainsBorrowShr Ω e.ℓ_root)
    (q_resBor : Qp)
    (hres_eq : stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs e.ℓ_phys = q_resBor.val) :
    bag.inv ∗ e.retTok ∗ e.pin.tokOf γt q_resBor e.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      ∃ s : LocalShrSidecarEntry T GF Eff pc env γt,
        ⌜s ∈ side.entries ∧ s.ℓ_root = e.ℓ_root ∧ s.ℓ_phys = e.ℓ_phys ∧
          s.place = e.place ∧ s.τ_snap = e.τ_snap ∧ s.snap = e.snap ∧
          s.F_snap = e.F_snap ∧ s.pin = e.pin⌝ ∗
        (|={⊤}=>
          ∃ v' : LLBCVal,
            ⌜ShareRel v' e.pin.valLlbc⌝ ∗
            (evalTyAppPreds env.hκ.toInstCtx s.t_app).ownPlace γt e.place v' ∗
            (if e.pin.ownsSnap then
               OwnValLoanFrac env L Γ Γ_symB S γt e.F_snap e.snap e.τ_snap v'
             else iprop(emp)) ∗
            NaPool γt (↑unsyncN)) ∗
        bag.inv :=
  borrows_unshareLocal_activateResBor_of_sidecar hcov he hnoShr q_resBor hres_eq

/-- Concrete `AbsShrSidecar` (`addrPins`-synced) 0-step unshare for `endShrLoan` on `.absHole`
    (`s.topLevelOnly = false`), delegating to `borrows_unshareAbs_of_sidecar`. -/
theorem endShrLoan_absSidecar_fupd
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB' : SymBValEnv} {S S' : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcov : side.Covers items (some bag.addrPins))
    {s : AbsShrSidecarEntry T GF Eff pc env γt} (hs : s ∈ side.entries)
    (htop : s.topLevelOnly = false := by rfl)
    (hL : ∀ ℓ, s.snap.containsLoan ℓ = true → L' ℓ = s.L₀ ℓ)
    (hΓ : ∀ σ, s.snap.containsSym σ = true → Γ'.get? σ = s.Γ₀.get? σ)
    (hΓB : ∀ σ, s.snap.containsSymB σ = true → Γ_symB'.get? σ = s.Γ_symB₀.get? σ)
    (hExt : ∀ σ e, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = s.L₀ ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        Γ'.get? σ' = s.Γ₀.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
          e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)))
    (hS : ∀ ℓ, (s.snap.containsLoanShr ℓ = true ∨ s.snap.containsBorrowShrRes ℓ = true) →
      S'.get? (L' ℓ) = s.S₀.get? (s.L₀ ℓ)) :
    bag.inv ∗ s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=>
        (∃ v' : LLBCVal,
          ⌜ShareRel v' s.pin.valLlbc ∧ valToAbsEntries? s.snap = some s.valEntries⌝ ∗
          (if s.pin.ownsSnap then
             OwnValLoanFrac env L' Γ' Γ_symB' S' γt s.F_snap s.snap s.τ_snap v'
           else iprop(emp)) ∗
          NaPool γt (↑unsyncN)) ∗
        bag.inv :=
  borrows_unshareAbs_of_sidecar hcov hs htop hL hΓ hΓB hExt hS

/-- Passthrough `AbsShrSidecar` (`addrPins`-synced) 0-step discharge (`s.topLevelOnly = true`),
    delegating to `borrows_unshareAbs_passthrough_of_sidecar`. -/
theorem endShrLoan_absSidecar_passthrough_fupd
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcov : side.Covers items (some bag.addrPins))
    {s : AbsShrSidecarEntry T GF Eff pc env γt} (hs : s ∈ side.entries)
    (htop : s.topLevelOnly = true) :
    bag.inv ∗ s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ⌜valToAbsEntries? s.snap = some []⌝ ∗ NaPool γt (↑unsyncN) ∗ bag.inv :=
  borrows_unshareAbs_passthrough_of_sidecar hcov hs htop

/-- Concrete `.bot` re-initialization for `endShrBorHole` (`.borrowShr` / `.borrowRes` /
    `.borrowFake` overwritten with `.bot (.ref .erased ty rk)` at LLBC value `.bot`). -/
theorem endShrBorHole_reinit_bot
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (ty : SymTy) (rk : RefKind) (τ_sub : SymTy) :
    ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (.bot (.ref .erased ty rk)) τ_sub .bot := by
  iapply (OwnValLoanFrac_bot_iff env L Γ Γ_symB S γt F (.ref .erased ty rk) τ_sub .bot).mpr
  ipureintro; rfl

/-- Extract the slice carrier `(a_sl, he, hlen)` and `env_exec.vals` lookup for
    `BorrowsB3aHooks.endMutLoanLocalUnsizeSymTransport` from Phase-2 `SymEnvCoherence.symCoherent`. -/
theorem endMutLoanLocal_unsize_sym_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {elemTy elemTy' : SymTy} {len : Nat}
    {σ : SymId} {v_out : SymVal}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))))
    (hcoerce : coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out)
    (hlen_sl : ∀ a_sl : sc.ctx.carrier (.slice elemTy'),
      env_exec.vals σ (.slice elemTy') = some a_sl →
      (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len) :
    ∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
      (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
      (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
      env_exec.vals σ (.slice elemTy') = some a_sl := by
  have heq_reg : elemTy'.eqUpToRegions elemTy = true := by
    dsimp only [coerceEndedMutVal] at hcoerce
    split at hcoerce <;> simp_all
  have he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy :=
    SymTy.eraseSlotTy_eq_of_eqUpToRegions heq_reg
  have hhas : SymStateContainsEnvSymTy Ω σ (.slice elemTy') := by
    cases h_bor with
    | localHole x C =>
      simp only [SymHole.read?] at hbor
      cases hx : Ω.getLocal? x <;> simp [hx] at hbor
      rename_i sl; cases sl <;> simp at hbor; rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inl ⟨x, _, hx, symValContainsSymTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hbor
      cases hu : Ω.getAnon? u <;> simp [hu] at hbor
      rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩)
  rcases hcoh.symCoherent σ (.slice elemTy') hhas with
    ⟨_, _, _, a_sl, _, hval, _⟩ |
    ⟨_, _, _, _, _, a_sl, _, _, _, hval, _⟩
  · exact ⟨a_sl, he, hlen_sl a_sl hval, hval⟩
  · exact ⟨a_sl, he, hlen_sl a_sl hval, hval⟩

/-- Extract the slice carrier `(a_sl, he, hlen)` and `env_exec.vals` lookup for
    `BorrowsB3aHooks.endMutLoanLocalUnsizeSymBTransport` from Phase-2 `SymEnvCoherence.symBCoherent`. -/
theorem endMutLoanLocal_unsize_symB_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {h_bor : SymHole} {ℓ : LLBC.Loan} {elemTy elemTy' : SymTy} {len : Nat}
    {σ : SymId} {v_out : SymVal}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))))
    (hcoerce : coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out)
    (hlen_sl : ∀ a_sl : sc.ctx.carrier (.slice elemTy'),
      env_exec.vals σ (.slice elemTy') = some a_sl →
      (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len) :
    ∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
      (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
      (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
      env_exec.vals σ (.slice elemTy') = some a_sl := by
  have heq_reg : elemTy'.eqUpToRegions elemTy = true := by
    dsimp only [coerceEndedMutVal] at hcoerce
    split at hcoerce <;> simp_all
  have he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy :=
    SymTy.eraseSlotTy_eq_of_eqUpToRegions heq_reg
  have hhas : SymStateContainsEnvSymBTy Ω σ (.slice elemTy') := by
    cases h_bor with
    | localHole x C =>
      simp only [SymHole.read?] at hbor
      cases hx : Ω.getLocal? x <;> simp [hx] at hbor
      rename_i sl; cases sl <;> simp at hbor; rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hbor
      cases hu : Ω.getAnon? u <;> simp [hu] at hbor
      rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hbor; subst hbor
      exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole _ _ (C.comp (.borrowMut ℓ .hole))⟩)
  rcases hcoh.symBCoherent σ (.slice elemTy') hhas with
    ⟨_, a_sl, _, _, _, hval, _⟩ |
    ⟨_, _, _, a_sl, _, _, _, _, _, hval, _⟩
  · exact ⟨a_sl, he, hlen_sl a_sl hval, hval⟩
  · exact ⟨a_sl, he, hlen_sl a_sl hval, hval⟩

/-- Assemble `LoanMutSlotPayload` for `BorrowsB3aHooks.endMutLoanAbsTransport` on any
    borrow-free resolved type (`sc.env.resolve? ty = some H`), requiring zero `CharonSlotResWit`. -/
theorem endMutLoanAbs_loanMutSlotPayload_of_resolved
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {ℓ : LLBC.Loan} {ty : SymTy} {a_l1 : sc.ctx.carrier ty}
    {H : HiTyRel T GF Eff pc} (hres : sc.env.resolve? ty = some H)
    {a_hi : H.HiTy} (hrel : sc.bridge.rel ty H hres a_l1 a_hi)
    (hU : match ovsStripPatternsCore ty with | .slice _ => wit.U (wit.L ℓ) = none | _ => True)
    {p_bor : MrPlace} {v_in_llbc : LLBCVal} :
    ((wit.L ℓ) ↦addr p_bor) -∗
    H.semInterp.ownPlace γt p_bor v_in_llbc -∗
    H.ownRel γt a_hi v_in_llbc -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty a_l1 := by
  iintro #Haddr Hpl Hown
  iapply (LoanMutSlotPayload_of_hiLoanMutTok sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    ℓ ty a_l1 hres a_hi hrel hU)
  iapply (hiLoanMutTok_of_ownHiPlace H γt (wit.L ℓ) p_bor a_hi v_in_llbc) $$ Haddr
  unfold HiTyRel.ownHiPlace
  iframe Hown Hpl

/-- `TyApp`-focused variant of `endMutLoanAbs_loanMutSlotPayload_of_resolved` consuming
    `(evalTyAppPreds sc.env.hκ.toInstCtx t_bor).ownPlace γt p_bor v_in_llbc`. -/
theorem endMutLoanAbs_loanMutSlotPayload_of_tyApp
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {ℓ : LLBC.Loan} {ty : SymTy} {t_bor : TyApp} {a_l1 : sc.ctx.carrier ty}
    {H : HiTyRel T GF Eff pc} (hres : sc.env.resolve? ty = some H)
    {a_hi : H.HiTy} (hrel : sc.bridge.rel ty H hres a_l1 a_hi)
    (hU : match ovsStripPatternsCore ty with | .slice _ => wit.U (wit.L ℓ) = none | _ => True)
    {p_bor : MrPlace} {v_in_llbc : LLBCVal}
    (htoHi : (evalTyAppPreds sc.env.hκ.toInstCtx t_bor).ownPlace γt p_bor v_in_llbc ⊢@{IProp GF}
      H.semInterp.ownPlace γt p_bor v_in_llbc) :
    ((wit.L ℓ) ↦addr p_bor) -∗
    (evalTyAppPreds sc.env.hκ.toInstCtx t_bor).ownPlace γt p_bor v_in_llbc -∗
    H.ownRel γt a_hi v_in_llbc -∗
    LoanMutSlotPayload sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U (.loan ℓ) ty a_l1 := by
  iintro #Haddr Hpl Hown
  ihave Hpl_hi := htoHi $$ Hpl
  iapply (endMutLoanAbs_loanMutSlotPayload_of_resolved hres hrel hU) $$ Haddr Hpl_hi Hown

/-- `M50` (`ReorgSoundSplitPending`) outer-bag relay discharge when `outerEs` emits zero
    output keys (`OwnStateSlotRes.hrelay_outer_of_outKeys_nil`). -/
theorem splitPending_relay_outer_nil
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    (wit : CharonStateWit sc γt Ω env_exec)
    (outerEs : List AbsProjEntry) (m_out : SlotValMap sc.ctx)
    (hnil : outerEs.flatMap absOutKeysOfEntry = []) :
    iprop(emp) ⊢@{IProp GF}
      |={⊤}=> WireSlotBag sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        (outerEs.flatMap absOutKeysOfEntry) m_out :=
  hrelay_outer_of_outKeys_nil sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    outerEs m_out hnil

/-- Construct the `SubpinShrParkEntry` across `expandSymRefShr`
    (`OwnValLoanFrac_expandSymRefShr_subpin`), witnessing `1` of `pin_sub` equals
    `pin_old.tokOf γt q_old.half ℓ_old_phys` via `Qp.one_mul`. -/
noncomputable def mkSubpinShrParkEntry
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (σ : SymId) (ℓ_phys_sub ℓ_old_phys : LLBC.Loan) (q_old : Qp)
    (pin_old : ShrLoanPinEntry T GF Eff pc)
    (e_full e_half : SymBValEntry)
    (valLlbc : LLBCVal) (ownsSnap : Bool) :
    let tok := subpinShrTok pin_old q_old.half ℓ_old_phys
    let hfrac := subpinShrTok_fractional pin_old q_old.half ℓ_old_phys
    let S' := S.insertCompound ℓ_phys_sub valLlbc ownsSnap tok hfrac
    SubpinShrParkEntry T GF Eff pc S' γt :=
  let tok := subpinShrTok pin_old q_old.half ℓ_old_phys
  let hfrac := subpinShrTok_fractional pin_old q_old.half ℓ_old_phys
  { σ          := σ
    ℓ_phys_sub := ℓ_phys_sub
    ℓ_old_phys := ℓ_old_phys
    q_old      := q_old.half
    pin_old    := pin_old
    e_full     := e_full
    e_half     := e_half
    pin_sub    := .compound valLlbc ownsSnap tok hfrac
    hpin_sub   := ShrLoanPin.get?_insertCompound_self S ℓ_phys_sub valLlbc ownsSnap tok hfrac
    hrecombine := by
      dsimp only [ShrLoanPinEntry.tokOf, tok, subpinShrTok]
      rw [Qp.one_mul]
      exact .rfl }

/-- Recombine `1` of `pin_sub` from `mkSubpinShrParkEntry` with `e_half`'s `q_old.half` token to
    restore the full `pin_old.tokOf γt q_old ℓ_old_phys`. -/
theorem mkSubpinShrParkEntry_recombine_full
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (σ : SymId) (ℓ_phys_sub ℓ_old_phys : LLBC.Loan) (q_old : Qp)
    (pin_old : ShrLoanPinEntry T GF Eff pc)
    (e_full e_half : SymBValEntry)
    (valLlbc : LLBCVal) (ownsSnap : Bool) :
    let park := mkSubpinShrParkEntry (S := S) (γt := γt)
      σ ℓ_phys_sub ℓ_old_phys q_old pin_old e_full e_half valLlbc ownsSnap
    park.pin_sub.tokOf γt 1 ℓ_phys_sub ∗ pin_old.tokOf γt q_old.half ℓ_old_phys ⊢@{IProp GF}
      pin_old.tokOf γt q_old ℓ_old_phys := by
  intro park
  iintro ⟨Hsub, Hhalf⟩
  ihave Hhalf1 := park.hrecombine $$ Hsub
  iapply (pin_old.tokOf_half γt q_old ℓ_old_phys).mpr
  iframe Hhalf1 Hhalf

/-- Full `subpinShrTok` recombination restoring `pin_old.tokOf γt q_old ℓ_old_phys` from
    `(q_loan, q_bor)` (`q_loan + q_bor = 1`) and `e_half`'s `q_old.half` token (`[P1-4]`,
    keeping `CallShrWandsBag.subpins = []` in `symBFreeCoherent`). -/
theorem subpinShrTok_recombine_full
    {γt : LLBCThreadId}
    (pin_old : ShrLoanPinEntry T GF Eff pc)
    (q_old q_loan q_bor : Qp) (hq : q_loan + q_bor = 1)
    (ℓ_old_phys ℓ_phys : LLBC.Loan) :
    subpinShrTok pin_old q_old.half ℓ_old_phys γt q_loan ℓ_phys ∗
      subpinShrTok pin_old q_old.half ℓ_old_phys γt q_bor ℓ_phys ∗
      pin_old.tokOf γt q_old.half ℓ_old_phys ⊢@{IProp GF}
      pin_old.tokOf γt q_old ℓ_old_phys := by
  iintro ⟨Hloan, Hbor, Hhalf⟩
  ihave Hhalf1 := subpinShrTok_recombine pin_old q_old.half ℓ_old_phys γt q_loan q_bor hq ℓ_phys $$
    [Hloan Hbor]
  · iframe Hloan Hbor
  iapply (pin_old.tokOf_half γt q_old ℓ_old_phys).mpr
  iframe Hhalf1 Hhalf

/-- Extract `a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut)` with
    `env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref` from Phase-2
    `SymEnvCoherence.symBCoherent` (`ExpandRefB3aHooks.expandSymRefMutTransport`). -/
theorem expandSymRefMut_carrier_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {h : SymHole} {σ : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut))) :
    ∃ a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut),
      env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref := by
  have hhas : SymStateContainsEnvSymBTy Ω σ (.ref ρ innerTy .Mut) := by
    cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hlook
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook
      rename_i sl; cases sl <;> simp at hlook; rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole _ _ C⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hlook
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook
      rename_i v_root
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
      exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole _ _ C⟩)
  rcases hcoh.symBCoherent σ (.ref ρ innerTy .Mut) hhas with
    ⟨_, a_ref, _, _, _, hval, _⟩ |
    ⟨_, _, _, _, _, _, hτ, _⟩
  · exact ⟨a_ref, hval⟩
  · cases hτ

/-- Extract `a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared)` with
    `env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref` from Phase-2
    `SymEnvCoherence.symBCoherent` (`ExpandRefB3aHooks.expandSymRefShrTransport`),
    covering `.symHole` and `.absHole` (`.borrowMut` and `.loanShr`) uniformly without
    requiring `AbsBorrowMutPlain` or `hflatShr`! -/
theorem expandSymRefShr_carrier_extract
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω : SymState} {env_exec : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec}
    {t : SymLoanTarget} {σ : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared))) :
    ∃ a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared),
      env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref := by
  have hhas : SymStateContainsEnvSymBTy Ω σ (.ref ρ innerTy .Shared) := by
    cases t with
    | symHole h =>
      cases h with
      | localHole x C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hx : Ω.getLocal? x <;> simp [hx] at hlook
        rename_i sl; cases sl <;> simp at hlook; rename_i v_root
        rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
        exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole _ _ C⟩
      | anonHole u C =>
        simp only [SymLoanTarget.read?, SymHole.read?] at hlook
        cases hu : Ω.getAnon? u <;> simp [hu] at hlook
        rename_i v_root
        rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
        exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole _ _ C⟩)
    | absHole aid₀ idx C =>
      dsimp only [SymLoanTarget.read?] at hlook
      cases hf : Ω.findAbs? aid₀ with
      | none => rw [hf] at hlook; simp at hlook
      | some A =>
        rw [hf] at hlook
        have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
        cases he : A.entries[idx]? with
        | none => rw [he] at hlook; simp at hlook
        | some ent =>
          rw [he] at hlook; dsimp only at hlook
          cases ent with
          | loanMut _ _ =>
            dsimp only [AbsProjEntry.loanVal?] at hlook
            cases C <;> simp [SymValCtx.extract?] at hlook
          | borrowMut ℓ_b v_b =>
            dsimp only [AbsProjEntry.loanVal?] at hlook
            cases C with
            | hole => simp [SymValCtx.extract?] at hlook
            | borrowMut _ C_i =>
              simp only [Option.bind_some, SymValCtx.extract?] at hlook
              rw [SymValCtx.extract?_eq_some_iff] at hlook
              exact Or.inr (Or.inr ⟨A, hA, Or.inl ⟨ℓ_b, v_b, List.mem_of_getElem? he,
                hlook ▸ symValContainsSymBTy_plug_hole _ _ C_i⟩⟩)
            | _ => simp [SymValCtx.extract?] at hlook
          | loanShr ℓ_s snap =>
            dsimp only [AbsProjEntry.loanVal?] at hlook
            cases C with
            | hole => simp [SymValCtx.extract?] at hlook
            | loanShr _ C_i =>
              simp only [Option.bind_some, SymValCtx.extract?] at hlook
              rw [SymValCtx.extract?_eq_some_iff] at hlook
              exact Or.inr (Or.inr ⟨A, hA, Or.inr ⟨ℓ_s, snap, List.mem_of_getElem? he,
                hlook ▸ symValContainsSymBTy_plug_hole _ _ C_i⟩⟩)
            | _ => simp [SymValCtx.extract?] at hlook
          | borrowShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            simp [AbsProjEntry.loanVal?] at hlook
  rcases hcoh.symBCoherent σ (.ref ρ innerTy .Shared) hhas with
    ⟨_, a_ref, _, _, _, hval, _⟩ |
    ⟨_, _, _, _, _, _, hτ, _⟩
  · exact ⟨a_ref, hval⟩
  · cases hτ

/-- Build the `OwnAbsDagEntry` for `expandSymRefMut`'s relay abstraction (`expandRefMutAbs`). -/
theorem expandSymRefMut_dagEntry
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF}
    {env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {aid : AbsId} {ρ : RegionVar} {σ : SymId} {innerTy : SymTy} {ℓ : LLBC.Loan}
    (hinKeys : absInKeys (expandRefMutAbs aid ρ σ innerTy ℓ) = [(.loan ℓ, innerTy)])
    (houtKeys : absOutKeys (expandRefMutAbs aid ρ σ innerTy ℓ) = [(.proj σ ρ, innerTy.eraseSlotTy)])
    (hwo : ectx'.outWiresOf aid = []) (hcons : ectx'.consumers aid = [])
    (hexOut : edgesExtraOut edges aid = [])
    (hback : ∀ m_in a, m_in.getTyped? (.loan ℓ) innerTy = some a →
      env'.backs aid m_in = pure ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a))
    (hpay : ∀ a : ctx.carrier innerTy, SlotCarrierBridgeRel env ctx bridge innerTy a →
      LoanMutSlotPayload env ctx bridge L γt slotRes' U (.loan ℓ) innerTy a ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes' U (.proj σ ρ) innerTy.eraseSlotTy
          ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U
      ectx' env' edges (expandRefMutAbs aid ρ σ innerTy ℓ) [.none, .none] :=
  OwnAbsDagEntry_of_loan_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' ectx' env' edges
    (expandRefMutAbs aid ρ σ innerTy ℓ) [.none, .none]
    (.loan ℓ) (.proj σ ρ) innerTy innerTy.eraseSlotTy rfl
    hinKeys houtKeys hwo hcons hexOut (fun _ _ _ h => by cases h) hback hpay
    (oss_eraseSlotTy_idem innerTy).symm

/-- Build the `OwnAbsDagEntry` for `expandSymRefShr`'s relay abstraction (`expandRefShrAbs`). -/
theorem expandSymRefShr_dagEntry
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF}
    {env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {aid : AbsId} {ρ : RegionVar} {σ σ_in : SymId} {innerTy : SymTy} {ℓ : LLBC.Loan}
    (fs : List AbsEntryFrac) (hlen : fs.length = 2)
    (houtKeys : absOutKeys (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) = [])
    (hwo : ectx'.outWiresOf aid = [])
    (hcons : ∀ cid ∈ ectx'.consumers aid, ∀ m, ⊢@{IProp GF} ectx'.edgeRes aid cid m)
    (hexOut : edgesExtraOut edges aid = [])
    (hback : env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U
      ectx' env' edges (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) fs :=
  OwnAbsDagEntry_empty env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' ectx' env' edges
    (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) fs (by simp [expandRefShrAbs, hlen])
    houtKeys hwo hcons hexOut hback

end ConcreteLeafOperations

/-! ## Section 2: Concrete Phase-2 Hook Constructors (`#1..#7` & `NestedEndShrB3aHooks`) -/

section ConcreteOpsInstantiation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

/-- Concrete Phase-2 `endShrBorHoleBorrowShrTransport` (`#4`), discharging `(hloc_compat, hmodeB,
    hshadow_end, hdyn_disj)` from `delta : CharonBorrowsPost48Delta sc`. -/
theorem borrows_inst_endShrBorHole_borrowShr
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy),
      h_bor.read? Ω = some (.borrowShr ℓ ty) →
      Ω.containsLoanShr ℓ →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω' →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  fun extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ℓ ty hlook hcont hnotInBor hupd hExtPin =>
    borrows_endShrBorHole_borrowShr_transport sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
      h_bor ℓ ty hlook hcont hnotInBor hupd
      (fun _ _ _ _ h1 h2 h3 => delta.locHoleCompat Ω h1 hnotInBor.2 h2 h3)
      (fun _ _ _ _ h1 h2 h3 h4 => (delta.anonHoleModeBCompat wit h1 hnotInBor.2 h3 h4).2 h2)
      (fun hhost => delta.shadowed_end_bor wit hlook hupd hhost)
      (fun hstat hns => delta.symDynStatPhysDisj wit hstat hns)
      hExtPin

/-- Concrete Phase-2 `endShrBorHoleBorrowResTransport` (`#5`), discharging `(hloc_compat, hmodeB)`
    from `delta : CharonBorrowsPost48Delta sc`. -/
theorem borrows_inst_endShrBorHole_borrowRes
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy),
      h_bor.read? Ω = some (.borrowRes ℓ ty) →
      Ω.containsLoanShr ℓ →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω' →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  fun extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ℓ ty hlook hcont hnotInBor hupd hExtPin =>
    borrows_endShrBorHole_borrowRes_transport sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
      h_bor ℓ ty hlook hcont hnotInBor hupd
      (fun _ _ _ _ h1 h2 h3 => delta.locHoleCompat Ω h1 hnotInBor.2 h2 h3)
      (fun _ _ _ _ h1 h2 h3 h4 => (delta.anonHoleModeBCompat wit h1 hnotInBor.2 h3 h4).2 h2)
      hExtPin

/-- Concrete Phase-2 `endShrBorHoleBorrowFake` (`#6`), discharging `(hloc_compat, hmodeB)`
    from `delta : CharonBorrowsPost48Delta sc`. -/
theorem borrows_inst_endShrBorHole_borrowFake
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc) :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h_bor : SymHole) (ty : SymTy),
      h_bor.read? Ω = some (.borrowFake ty) →
      h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
      h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω' →
      (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
        edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  fun extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit h_bor ty hlook hnotInBor hupd hExtPin =>
    borrows_endShrBorHole_borrowFake_transport sc extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
      h_bor ty hlook hnotInBor hupd
      (fun _ _ _ _ h1 h2 h3 => delta.locHoleCompat Ω h1 hnotInBor.2 h2 h3)
      (fun _ _ _ _ h1 h2 h3 h4 => (delta.anonHoleModeBCompat wit h1 hnotInBor.2 h3 h4).2 h2)
      hExtPin

/-- Concrete Phase-2 constructor `mkNestedEndShrB3aHooks : NestedEndShrB3aHooks GF sc`
    with zero external supply assumptions beyond `delta : CharonBorrowsPost48Delta sc`. -/
noncomputable def mkNestedEndShrB3aHooks
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc) :
    NestedEndShrB3aHooks GF sc where
  endShrLoanNestedTransport := borrows_endShrLoan_nested_transport sc delta

/-- Concrete Phase-2 constructor `mkBorrowsB3aHooks` wiring `#1..#7` directly from `CharonStateOpsBorrowsShr`,
    `CharonStateOpsBorrowsHole`, and `delta : CharonBorrowsPost48Delta sc`, taking only `#8..#11`
    mutable-loan transports from `CharonStateOpsBorrowsMut`. -/
noncomputable def mkBorrowsB3aHooks
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc)
    (endMutLoanLocalPlainTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ ty) →
        h_bor.read? Ω = some (.borrowMut ℓ v_in) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        v_in.canEndMutBor = true →
        coerceEndedMutVal ty v_in = some v_out →
        h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ elemTy len σ elemTy', ty = .array elemTy len →
          v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy')) →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂))
    (endMutLoanLocalUnsizeSymTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
        h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out →
        h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
          (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
            (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
            (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
            ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
            (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
             let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
             let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
             let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
             let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
             CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
    (endMutLoanLocalUnsizeSymBTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
        h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out →
        h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
          (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
            (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
            (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
            ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
            (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
             let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
             let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
             let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
             let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
             CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
    (endMutLoanAbsTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (ty : SymTy) (v_in v_out : SymVal)
        (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
        (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
        C.insideLoanShr = false →
        h_bor.read? Ω = some (.borrowMut ℓ v_in) →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        v_in.canEndMutBor = true →
        Ω.UniqueAbsAt aid →
        v_in.isPlain = true →
        coerceEndedMutVal ty v_in = some v_out →
        h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ env a, valOf env = some a ↔
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
          edges' = wit.edges → ectx' = wit.ectx →
          (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
          (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
            ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
              (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ a_l1 : sc.ctx.carrier ty,
            ⌜valOf env_exec = some a_l1⌝ ∗
            CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂)) :
    BorrowsB3aHooks GF sc where
  endShrLoanSymHoleTransport         := borrows_endShrLoan_symHole_transport sc delta
  endShrLoanAbsHoleTransport         := borrows_endShrLoan_absHole_transport sc delta
  endShrLoanNestedTransport          := borrows_endShrLoan_nested_transport sc delta
  endShrBorHoleBorrowShrTransport    := borrows_inst_endShrBorHole_borrowShr sc delta
  endShrBorHoleBorrowResTransport    := borrows_inst_endShrBorHole_borrowRes sc delta
  endShrBorHoleBorrowFake            := borrows_inst_endShrBorHole_borrowFake sc delta
  activateResBorTransport            := borrows_activateResBor_transport sc delta
  endMutLoanLocalPlainTransport      := endMutLoanLocalPlainTransport
  endMutLoanLocalUnsizeSymTransport  := endMutLoanLocalUnsizeSymTransport
  endMutLoanLocalUnsizeSymBTransport := endMutLoanLocalUnsizeSymBTransport
  endMutLoanAbsTransport             := endMutLoanAbsTransport

/-- Zero-cost conversion `BorrowsB3aHooks GF sc → CharonStateOps.BorrowsOps sc`. -/
noncomputable def BorrowsB3aHooks.toBorrowsOps
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hooks : BorrowsB3aHooks GF sc) : BorrowsOps sc where
  endShrLoanSymHoleTransport         := hooks.endShrLoanSymHoleTransport
  endShrLoanAbsHoleTransport         := hooks.endShrLoanAbsHoleTransport
  endShrLoanNestedTransport          := hooks.endShrLoanNestedTransport
  endShrBorHoleBorrowShrTransport    := hooks.endShrBorHoleBorrowShrTransport
  endShrBorHoleBorrowResTransport    := hooks.endShrBorHoleBorrowResTransport
  endShrBorHoleBorrowFake            := hooks.endShrBorHoleBorrowFake
  activateResBorTransport            := hooks.activateResBorTransport
  endMutLoanLocalPlainTransport      := hooks.endMutLoanLocalPlainTransport
  endMutLoanLocalUnsizeSymTransport  := hooks.endMutLoanLocalUnsizeSymTransport
  endMutLoanLocalUnsizeSymBTransport := hooks.endMutLoanLocalUnsizeSymBTransport
  endMutLoanAbsTransport             := hooks.endMutLoanAbsTransport

/-- Zero-cost conversion `CharonStateOps.BorrowsOps sc → BorrowsB3aHooks GF sc`. -/
noncomputable def BorrowsOps.toBorrowsB3aHooks
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (ops : BorrowsOps sc) : BorrowsB3aHooks GF sc where
  endShrLoanSymHoleTransport         := ops.endShrLoanSymHoleTransport
  endShrLoanAbsHoleTransport         := ops.endShrLoanAbsHoleTransport
  endShrLoanNestedTransport          := ops.endShrLoanNestedTransport
  endShrBorHoleBorrowShrTransport    := ops.endShrBorHoleBorrowShrTransport
  endShrBorHoleBorrowResTransport    := ops.endShrBorHoleBorrowResTransport
  endShrBorHoleBorrowFake            := ops.endShrBorHoleBorrowFake
  activateResBorTransport            := ops.activateResBorTransport
  endMutLoanLocalPlainTransport      := ops.endMutLoanLocalPlainTransport
  endMutLoanLocalUnsizeSymTransport  := ops.endMutLoanLocalUnsizeSymTransport
  endMutLoanLocalUnsizeSymBTransport := ops.endMutLoanLocalUnsizeSymBTransport
  endMutLoanAbsTransport             := ops.endMutLoanAbsTransport

/-- Concrete Phase-2 constructor `mkBorrowsOps` producing all **11** fields of
    `CharonStateOps.BorrowsOps sc`. -/
noncomputable def mkBorrowsOps
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : CharonBorrowsPost48Delta sc)
    (endMutLoanLocalPlainTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy) (v_in v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ ty) →
        h_bor.read? Ω = some (.borrowMut ℓ v_in) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        v_in.canEndMutBor = true →
        coerceEndedMutVal ty v_in = some v_out →
        h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ elemTy len σ elemTy', ty = .array elemTy len →
          v_in ≠ .sym σ (.slice elemTy') ∧ v_in ≠ .symB σ (.slice elemTy')) →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂))
    (endMutLoanLocalUnsizeSymTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
        h_bor.read? Ω = some (.borrowMut ℓ (.sym σ (.slice elemTy'))) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        coerceEndedMutVal (.array elemTy len) (.sym σ (.slice elemTy')) = some v_out →
        h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
          (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
            (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
            (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
            ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
            (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
             let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
             let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
             let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
             let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
             CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
    (endMutLoanLocalUnsizeSymBTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (h_loan : SymLoanTarget) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (elemTy elemTy' : SymTy) (len : Nat) (σ : SymId) (v_out : SymVal),
        h_loan.absId? = none →
        h_loan.read? Ω = some (.loanMut ℓ (.array elemTy len)) →
        h_bor.read? Ω = some (.borrowMut ℓ (.symB σ (.slice elemTy'))) →
        h_loan.insideLoanShr = false →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        coerceEndedMutVal (.array elemTy len) (.symB σ (.slice elemTy')) = some v_out →
        h_bor.write? Ω (.bot (.ref .erased (.array elemTy len) .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        h_loan.replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes →
          (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
          edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ (a_sl : sc.ctx.carrier (.slice elemTy'))
            (he : elemTy'.eraseSlotTy = elemTy.eraseSlotTy)
            (_hlen : (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len),
            ⌜env_exec.vals σ (.slice elemTy') = some a_sl⌝ ∗
            (let xs : List (sc.ctx.carrier elemTy') := cast (sc.ctx.carrier_slice elemTy') a_sl
             let xs' : List (sc.ctx.carrier elemTy) := cast (congrArg List (sc.ctx.carrier_eq_of_eraseSlotTy_eq he)) xs
             let a_arr' : sc.ctx.carrier (.array elemTy' len) := cast (sc.ctx.carrier_array elemTy' len).symm xs
             let a_arr : sc.ctx.carrier (.array elemTy len) := cast (sc.ctx.carrier_array elemTy len).symm xs'
             let env' := (env_exec.insertVal σ (.array elemTy' len) a_arr').insertVal σ (.array elemTy len) a_arr
             CharonStateInterp sc γt γf fr Ω' env' extPin₂)))
    (endMutLoanAbsTransport :
      ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
        (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
        (Ω Ω₁ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
        (aid : AbsId) (idx : Nat) (C : SymValCtx) (h_bor : SymHole) (ℓ : LLBC.Loan)
        (ty : SymTy) (v_in v_out : SymVal)
        (valOf : SymExecEnv sc.ctx → Option (sc.ctx.carrier ty)),
        (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
        C.insideLoanShr = false →
        h_bor.read? Ω = some (.borrowMut ℓ v_in) →
        h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false →
        v_in.canEndMutBor = true →
        Ω.UniqueAbsAt aid →
        v_in.isPlain = true →
        coerceEndedMutVal ty v_in = some v_out →
        h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
        ¬ Ω₁.containsBorrowMut ℓ →
        (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω' →
        (∀ env a, valOf env = some a ↔
          EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env.vals v_in ty a) →
        (∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
          L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
          edges' = wit.edges → ectx' = wit.ectx →
          (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
          (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
            ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
              (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
          shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
          extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
          extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') →
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          (∃ a_l1 : sc.ctx.carrier ty,
            ⌜valOf env_exec = some a_l1⌝ ∗
            CharonStateInterp sc γt γf fr Ω' (env_exec.partialApplyKey aid (.loan ℓ) ty a_l1) extPin₂)) :
    BorrowsOps sc :=
  (mkBorrowsB3aHooks sc delta endMutLoanLocalPlainTransport endMutLoanLocalUnsizeSymTransport
    endMutLoanLocalUnsizeSymBTransport endMutLoanAbsTransport).toBorrowsOps

/-- Zero-cost projection `BorrowsB3aHooks GF sc → NestedEndShrB3aHooks GF sc`. -/
noncomputable def BorrowsB3aHooks.toNestedEndShrB3aHooks
    {sc : CharonStateCtx T GF Eff pc krate fd}
    (hooks : BorrowsB3aHooks GF sc) : NestedEndShrB3aHooks GF sc where
  endShrLoanNestedTransport := hooks.endShrLoanNestedTransport

end ConcreteOpsInstantiation

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section BorrowsInstCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
  [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {sem : SemCtx T GF pc}
  {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : CharonBorrowsPost48Delta sc) :
    NestedEndShrB3aHooks GF sc :=
  mkNestedEndShrB3aHooks sc delta

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : CharonBorrowsPost48Delta sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (h1 : h_loan.read? Ω = some (.loanShr ℓ snap)) (h2 : h_loan.insideLoanShr = true)
    (h3 : ¬ Ω.containsBorrowShrRes ℓ) (h4 : snap.containsLoan ℓ = false)
    (h5 : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (h6 : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_endShrLoanNested_sound sc (mkNestedEndShrB3aHooks sc delta)
    γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6

private example
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (σ : SymId) (ℓ_phys_sub ℓ_old_phys : LLBC.Loan) (q_old : Qp)
    (pin_old : ShrLoanPinEntry T GF Eff pc)
    (e_full e_half : SymBValEntry) (valLlbc : LLBCVal) (ownsSnap : Bool) :
    let park := mkSubpinShrParkEntry (S := S) (γt := γt)
      σ ℓ_phys_sub ℓ_old_phys q_old pin_old e_full e_half valLlbc ownsSnap
    park.pin_sub.tokOf γt 1 ℓ_phys_sub ∗ pin_old.tokOf γt q_old.half ℓ_old_phys ⊢@{IProp GF}
      pin_old.tokOf γt q_old ℓ_old_phys :=
  mkSubpinShrParkEntry_recombine_full σ ℓ_phys_sub ℓ_old_phys q_old pin_old
    e_full e_half valLlbc ownsSnap

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : CharonBorrowsPost48Delta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_bor : SymHole) (ℓ : LLBC.Loan) (ty : SymTy)
    (hlook : h_bor.read? Ω = some (.borrowShr ℓ ty)) (hcont : Ω.containsLoanShr ℓ)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L → S' = wit.S → slotRes' = wit.slotRes → U' = wit.U →
      edges' = wit.edges → ectx' = wit.ectx → F_abs' = wit.F_abs →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  borrows_inst_endShrBorHole_borrowShr sc delta extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    h_bor ℓ ty hlook hcont hnotInBor hupd hExtPin

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : CharonBorrowsPost48Delta sc)
    (h1 h2 h3 h4)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_endShrLoan_sound sc (mkBorrowsB3aHooks sc delta h1 h2 h3 h4)
    γt γf fr env_exec TermPost Ψ hloan hnoBor hnoSelf huniqLoan hupd

end BorrowsInstCanaries

end Aeneas.IrisWP
