/-
  Phase-2 Borrows Core Transport & Deposit Infrastructure
  (`Aeneas.IrisWP.CharonStateOpsBorrowsCore`, Milestone `M48` / Option 1).

  Core companion module imported by `CharonStateOpsBorrowsHole` (and `CharonStateOpsBorrowsInst`):
  - **Section 1 (`addrPins` Sidecar & 4 Shared-Token `deposit` Helpers)**:
      * `borrows_unshareLocal_of_sidecar` & `borrows_unshareLocal_activateResBor_of_sidecar`
      * `borrows_unshareAbs_of_sidecar` & `borrows_unshareAbs_passthrough_of_sidecar`
      * `LocalShrLoanLedgerEntry.deposit`, `LocalShrLoanLedger.deposit_at`,
        `LocalShrLoanLedger.deposit_at_phys`, `AbsShrLoanLedger.deposit_at`,
        `StaticShrLoanReserve.deposit`, and `DynStaticShrLoanReserve.deposit`.
  - **Section 2 (Pure Hole-Write Algebra, 4-Way Partition, `Rat` Sum Shifts, & Conjuncts)**:
      * `borrows_local_dropRoot_false`, 4-way loan partition from `hwf.partialWF.uniqueLoanDefs`
      * `valShrFracSum` / `stateShrFracSumPhys` / `stateShrFracSumSym` delta lemmas for
        `h_bor.write? Ω v_bot = some Ω'`
      * `findLoanShr?` / `EvalSymVal` / `SymEnvCoherence` / `AllShrRefLoansPinned` /
        `UnsizeReadyInv` / `SymBLeafCoherent` / `InterpAbsDag` / `InterpAbsShrDagEager` /
        `stateResOnlyFracSum` / `RootShrShadowed` preservation across `h_bor.write? Ω v_bot = some Ω'`.
  - **Section 3**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.CharonStateOps
import Proofs.Aeneas.IrisWP.ReorgSoundBorrows
import Proofs.Aeneas.IrisWP.OwnStatePlaceHole
import Proofs.Aeneas.IrisWP.OwnStatePlaceAndAnon
import Proofs.Aeneas.IrisWP.OwnStateSlotRes
import Proofs.Aeneas.IrisWP.OwnValReorgAux
import Proofs.LLBC.Reorg

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: `addrPins` Sidecar Wrappers & Shared-Loan `deposit` Helpers -/

section SidecarAddrPinsAndDeposit

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Synced `addrPins` wrapper for `LocalShrSidecar.reassemble_unshareApp_of_not_containsBorrowShrRes`:
    extracts `(s.ℓ_phys ↦addr s.place)` from `bag.inv` via `CallShrWandsBag.extractAddrPin` and
    `hcov.mem_addrPins`, then unshares in `0` steps (`|={⊤}=>`). -/
theorem borrows_unshareLocal_of_sidecar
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
        bag.inv := by
  obtain ⟨s, hs, hroot, h1, h2, h3, h4, h5, h6, h7⟩ := hcov.lookup he
  have hmem_pin : (s.ℓ_phys, s.place) ∈ bag.addrPins := hcov.mem_addrPins hs
  have hstep := LocalShrSidecar.reassemble_unshareApp_of_not_containsBorrowShrRes
    e s h1 h2 h3 h4 h5 h6 h7 hnoBor ⊤ (↑unsyncN) CoPset.subseteq_top
  have hzero :
      (if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64) = 0 := by
    rw [unshareStepsApp_hiInstCtx_eq_zero]
    cases e.pin.ownsSnap <;> rfl
  rw [hzero] at hstep
  dsimp only [step_fupdN] at hstep
  iintro ⟨Hbag, Htok, Hpool⟩
  icases bag.extractAddrPin hmem_pin $$ Hbag with ⟨#Haddr, Hbag'⟩
  ihave Hupd := hstep $$ [Htok Hpool]
  · iframe Htok Haddr Hpool
  iexists s
  isplitr
  · ipureintro
    exact ⟨hs, hroot, h1, h2, h3, h4, h5, h6⟩
  isplitl [Hupd]
  · iexact Hupd
  · iexact Hbag'

/-- Synced `addrPins` wrapper for `LocalShrSidecar.reassemble_unshareApp_activateResBor`:
    extracts `(s.ℓ_phys ↦addr s.place)` from `bag.inv` and unshares in `0` steps (`|={⊤}=>`). -/
theorem borrows_unshareLocal_activateResBor_of_sidecar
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
        bag.inv := by
  obtain ⟨s, hs, hroot, h1, h2, h3, h4, h5, h6, h7⟩ := hcov.lookup he
  have hmem_pin : (s.ℓ_phys, s.place) ∈ bag.addrPins := hcov.mem_addrPins hs
  have hstep := LocalShrSidecar.reassemble_unshareApp_activateResBor
    e s h1 h2 h6 h7 hnoShr q_resBor hres_eq ⊤ (↑unsyncN) CoPset.subseteq_top
  have hzero :
      (if e.pin.ownsSnap then 0 else unshareStepsApp env.hκ.toInstCtx s.t_app e.pin.valLlbc 64) = 0 := by
    rw [unshareStepsApp_hiInstCtx_eq_zero]
    cases e.pin.ownsSnap <;> rfl
  rw [hzero] at hstep
  dsimp only [step_fupdN] at hstep
  iintro ⟨Hbag, Hret, Hbor, Hpool⟩
  icases bag.extractAddrPin hmem_pin $$ Hbag with ⟨#Haddr, Hbag'⟩
  ihave Hupd := hstep $$ [Hret Hbor Hpool]
  · iframe Hret Hbor Haddr Hpool
  iexists s
  isplitr
  · ipureintro
    exact ⟨hs, hroot, h1, h2, h3, h4, h5, h6⟩
  isplitl [Hupd]
  · iexact Hupd
  · iexact Hbag'

/-- Synced `addrPins` wrapper for `AbsShrSidecarEntry.fire_unsharePin_withAddr` (`s.topLevelOnly = false`):
    extracts `s.addrPin?` from `bag.inv` when `some`, preserving `bag.inv`. -/
theorem borrows_unshareAbs_of_sidecar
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
        bag.inv := by
  cases hp : s.addrPin? with
  | none =>
    iintro ⟨Hbag, Htok, Hpool⟩
    ihave H2 := s.fire_unsharePin L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS htop hp $$ [Htok Hpool]
    · iframe Htok Hpool
    imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩
    imodintro
    isplitr [Hbag]
    · iexists v'; isplitr; · ipureintro; exact ⟨hshr, s.hval⟩
      iframe Hsn Hpool'
    · iexact Hbag
  | some p =>
    iintro ⟨Hbag, Htok, Hpool⟩
    icases bag.extractAddrPin (hcov.mem_addrPins hs hp) $$ Hbag with ⟨#Haddr, Hbag'⟩
    have H_u := s.fire_unsharePin_withAddr L' Γ' Γ_symB' S' hL hΓ hΓB hExt hS htop
    rw [hp] at H_u
    ihave H2 := H_u $$ [Haddr Htok Hpool]
    · iframe Haddr Htok Hpool
    imod H2 with ⟨%v', %hshr, Hsn, Hpool'⟩
    imodintro
    isplitr [Hbag']
    · iexists v'; isplitr; · ipureintro; exact ⟨hshr, s.hval⟩
      iframe Hsn Hpool'
    · iexact Hbag'

/-- Synced `addrPins` passthrough wrapper for `AbsShrSidecarEntry.unsharePin`
    (`s.topLevelOnly = true`). -/
theorem borrows_unshareAbs_passthrough_of_sidecar
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId}
    {side : AbsShrSidecar T GF Eff pc env γt}
    {items : List (AbsId × LLBC.Loan × LLBC.Loan × ShrLoanPinEntry T GF Eff pc)}
    {bag : CallShrWandsBag T GF Eff pc S L γt}
    (hcov : side.Covers items (some bag.addrPins))
    {s : AbsShrSidecarEntry T GF Eff pc env γt} (hs : s ∈ side.entries)
    (htop : s.topLevelOnly = true) :
    bag.inv ∗ s.pin.tokOf γt 1 s.ℓ_phys ∗ NaPool γt (↑unsyncN) ⊢@{IProp GF}
      |={⊤}=> ⌜valToAbsEntries? s.snap = some []⌝ ∗ NaPool γt (↑unsyncN) ∗ bag.inv := by
  cases hp : s.addrPin? with
  | none =>
    iintro ⟨Hbag, Htok, Hpool⟩
    have H_u := s.unsharePin
    rw [hp] at H_u
    ihave H2 := H_u $$ [] Htok Hpool
    · itrivial
    imod H2 with ⟨%_, %_, _, Hpool'⟩
    imodintro
    isplitr; · ipureintro; exact (s.htop_empty htop) ▸ s.hval
    iframe Hpool' Hbag
  | some p =>
    iintro ⟨Hbag, Htok, Hpool⟩
    icases bag.extractAddrPin (hcov.mem_addrPins hs hp) $$ Hbag with ⟨#Haddr, Hbag'⟩
    have H_u := s.unsharePin
    rw [hp] at H_u
    ihave H2 := H_u $$ Haddr Htok Hpool
    imod H2 with ⟨%_, %_, _, Hpool'⟩
    imodintro
    isplitr; · ipureintro; exact (s.htop_empty htop) ▸ s.hval
    iframe Hpool' Hbag'

/-! ### 1.2 Shared-Loan `deposit` Helpers (`LocalShrLoanLedger`, `AbsShrLoanLedger`, `StaticShrLoanReserve`, `DynStaticShrLoanReserve`) -/

/-- Deposit `q_add : Qp` back into a single `LocalShrLoanLedgerEntry`, updating `q_ret` to `some (q + q_add)`
    while leaving `ℓ_root`, `ℓ_phys`, `place`, `τ_snap`, `snap`, `F_snap`, `pin`, and `ownSnapRel` fixed. -/
theorem LocalShrLoanLedgerEntry.deposit
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (q_add : Qp)
    (hhost' : ∃ h : SymHole, h.read? Ω' = some (.loanShr e.ℓ_root e.snap))
    (hL' : L' e.ℓ_root = e.ℓ_phys)
    (hS' : S'.get? e.ℓ_phys = some e.pin)
    (hsum' : optQpVal (some (match e.q_ret with | some q => q + q_add | none => q_add)) +
      stateShrFracSumPhys S'.ownsSnapFn env.krate Ω' Γ_symB' L' F_loc' F_anon' F_abs' e.ℓ_phys complSyms' = 1)
    (hshadow' : RootShrShadowed env.krate S'.ownsSnapFn Ω' Γ_symB' L' F_loc' F_anon' F_abs' e.ℓ_root e.ℓ_phys complSyms')
    (hunshare' : ∀ (E F_na : CoPset), ⌜↑syncN ⊆ E⌝ -∗
      e.pin.tokOf γt 1 e.ℓ_phys -∗ (e.ℓ_phys ↦addr e.place) -∗ NaPool γt F_na -∗
        |={E}=> ∃ v' : LLBCVal, ⌜ShareRel v' e.pin.valLlbc⌝ ∗
          ownValPlace env.hκ.toInstCtx γt e.place e.polyTy v' ∗
          (if e.pin.ownsSnap then e.ownSnapRel v' else emp) ∗
          NaPool γt F_na := e.unshareWand)
    (htof' : ∀ v', e.ownSnapRel v' ⊢@{IProp GF}
      OwnValLoanFrac env L' Γ' Γ_symB' S' γt e.F_snap e.snap e.τ_snap v') :
    let e' : LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' :=
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin
        q_ret := some (match e.q_ret with | some q => q + q_add | none => q_add)
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := hhost', hL := hL', hS := hS', hsum := hsum', hshadow := hshadow'
        unshareWand := hunshare', ownSnapToFrac := htof' }
    e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok := by
  dsimp only [LocalShrLoanLedgerEntry.retTok]
  cases hqr : e.q_ret with
  | none =>
    iintro ⟨_, Htok⟩
    iexact Htok
  | some q =>
    iintro ⟨H1, H2⟩
    iapply ((e.pin.instFractionalTokOf γt e.ℓ_phys).fractional q q_add).mpr
    iframe H1 H2

theorem cb_attach_map_eq {α β γ : Type _}
    (xs : List α) (tx : ∀ a ∈ xs, β) (k : β → γ) (k₀ : α → γ)
    (hk : ∀ a ha, k (tx a ha) = k₀ a) :
    (xs.attach.map fun p => tx p.1 p.2).map k = xs.map k₀ := by
  induction xs with
  | nil => rfl
  | cons a xs_t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, hk a (.head _)]
    rw [show (List.map (fun x => k (tx x.1 (.tail a x.2))) xs_t.attach) =
        (xs_t.attach.map fun p => tx p.1 (.tail a p.2)).map k from (List.map_map).symm]
    rw [ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hk x (.tail _ hx))]

omit [LLBCBaseGS GF] in
theorem cb_bigSepL_attach_map_eq {α β : Type _}
    (xs : List α) (tx : ∀ a ∈ xs, β) (f₀ : α → IProp GF) (f₁ : β → IProp GF)
    (hf : ∀ a ha, f₁ (tx a ha) = f₀ a) :
    ([∗list] a ∈ xs, f₀ a) ⊢@{IProp GF} ([∗list] b ∈ (xs.attach.map fun p => tx p.1 p.2), f₁ b) := by
  induction xs with
  | nil => simp only [List.attach_nil, List.map_nil]; exact .rfl
  | cons a xs_t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    iintro H
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Ha, Has⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Ha]
    · rw [hf a (.head _)]; iexact Ha
    · iapply (ih (fun x hx => tx x (.tail _ hx)) (fun x hx => hf x (.tail _ hx)))
      iexact Has

omit [LLBCBaseGS GF] in
theorem cb_bigSepL_attach_map_hit {α β : Type _}
    (key : α → LLBC.Loan) (f₀ : α → IProp GF) (f₁ : β → IProp GF) (T_add : IProp GF) :
    ∀ (xs : List α) (tx : ∀ a ∈ xs, β) (a₀ : α) (_ha₀ : a₀ ∈ xs),
      (xs.map key).Nodup →
      (∀ a (ha : a ∈ xs), key a ≠ key a₀ → f₁ (tx a ha) = f₀ a) →
      (∀ ha' : a₀ ∈ xs, f₀ a₀ ∗ T_add ⊢@{IProp GF} f₁ (tx a₀ ha')) →
      ([∗list] a ∈ xs, f₀ a) ∗ T_add ⊢@{IProp GF}
        ([∗list] b ∈ (xs.attach.map fun p => tx p.1 p.2), f₁ b)
  | [], _, _, ha₀, _, _, _ => by cases ha₀
  | a :: xs_t, tx, a₀, ha₀, hnd, hother, hhit => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.attach_cons, List.map_cons]
    iintro ⟨Hxs, Hadd⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hxs with ⟨Ha, Has⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    by_cases hk : key a = key a₀
    · have ha_eq : a = a₀ := by
        rcases List.mem_cons.mp ha₀ with rfl | hmem
        · rfl
        · exfalso; exact hnd.1 (hk ▸ List.mem_map_of_mem hmem)
      subst ha_eq
      isplitl [Ha Hadd]
      · iapply hhit (.head _)
        iframe Ha Hadd
      · simp only [List.map_map, Function.comp_def]
        iapply (cb_bigSepL_attach_map_eq xs_t (fun x hx => tx x (.tail _ hx)) f₀ f₁ fun x hx =>
          hother x (.tail _ hx) fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hx))
        iexact Has
    · have ha₀_tl : a₀ ∈ xs_t := by
        rcases List.mem_cons.mp ha₀ with rfl | hmem
        · exact absurd rfl hk
        · exact hmem
      isplitl [Ha]
      · rw [hother a (.head _) hk]
        iexact Ha
      · simp only [List.map_map, Function.comp_def]
        iapply (cb_bigSepL_attach_map_hit key f₀ f₁ T_add xs_t (fun x hx => tx x (.tail _ hx))
          a₀ ha₀_tl hnd.2 (fun x hx => hother x (.tail _ hx)) fun ha' => hhit (.tail _ ha'))
        iframe Has Hadd

/-- Deposit `q_add` into a distinguished member `e_hit ∈ l.entries` of `LocalShrLoanLedger`,
    transforming all other entries via `mapOther` and preserving `q_ret.isSome = true` and
    `LocalShrSidecar.Covers ... (some addrPins)`. -/
theorem LocalShrLoanLedger.deposit_at_mem
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (e_hit : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (he_hit : e_hit ∈ l.entries) (q_add : Qp)
    (mapOther :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_root ≠ e_hit.ℓ_root →
        LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms')
    (hother_eq : ∀ e he hne,
      (mapOther e he hne).ℓ_root = e.ℓ_root ∧ (mapOther e he hne).ℓ_phys = e.ℓ_phys ∧
      (mapOther e he hne).place = e.place ∧ (mapOther e he hne).τ_snap = e.τ_snap ∧
      (mapOther e he hne).snap = e.snap ∧ (mapOther e he hne).F_snap = e.F_snap ∧
      (mapOther e he hne).pin = e.pin ∧ (mapOther e he hne).q_ret = e.q_ret ∧
      (∀ v, (mapOther e he hne).ownSnapRel v = e.ownSnapRel v))
    (hcov' : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ')
    (mapHit :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_root = e_hit.ℓ_root →
        { e' : LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' //
          (e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok) ∧
          e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
          e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧
          e'.pin = e.pin ∧ e'.q_ret.isSome = true ∧
          (∀ v, e'.ownSnapRel v = e.ownSnapRel v) }) :
    ∃ l' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms',
      (l.inv ∗ e_hit.pin.tokOf γt q_add e_hit.ℓ_phys ⊢@{IProp GF} l'.inv) ∧
      l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
      (∀ e' ∈ l'.entries, ∃ e ∈ l.entries,
        e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
        e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
        e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
        (e.q_ret.isSome = true → e'.q_ret.isSome = true)) := by
  let tr : ∀ e ∈ l.entries,
      LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    fun e he =>
      if h : e.ℓ_root = e_hit.ℓ_root then (mapHit e he h).1 else mapOther e he h
  have htr_root : ∀ e he, (tr e he).ℓ_root = e.ℓ_root := fun e he => by
    dsimp only [tr]; split
    · exact (mapHit e he ‹_›).2.2.1
    · exact (hother_eq e he ‹_›).1
  have htr_snap : ∀ e he, (tr e he).snap = e.snap := fun e he => by
    dsimp only [tr]; split
    · exact (mapHit e he ‹_›).2.2.2.2.2.2.1
    · exact (hother_eq e he ‹_›).2.2.2.2.1
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) :=
    cb_attach_map_eq l.entries tr (·.ℓ_root) (·.ℓ_root) htr_root
  have hmap_snap : entries'.map (·.snap) = l.entries.map (·.snap) :=
    cb_attach_map_eq l.entries tr (·.snap) (·.snap) htr_snap
  let l' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { entries := entries'
      nodupRoot := hmap_root ▸ l.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov' ℓ_r hr)
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, htr_root e he⟩ }
  refine ⟨l', ?_, hmap_snap, fun e' he' => ?_⟩
  · unfold LocalShrLoanLedger.inv
    refine cb_bigSepL_attach_map_hit (·.ℓ_root) (·.retTok) (·.retTok)
      (e_hit.pin.tokOf γt q_add e_hit.ℓ_phys) l.entries tr e_hit he_hit l.nodupRoot ?_ ?_
    · intro e he hne
      dsimp only [tr]; rw [dite_eq_right_of_eq_false (eq_false hne)]
      have ho := hother_eq e he hne
      simp only [LocalShrLoanLedgerEntry.retTok, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.1]
    · intro ha'
      dsimp only [tr]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
      exact (mapHit e_hit ha' rfl).2.1
  · simp only [l', entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩
    refine ⟨e, he, ?_⟩
    dsimp only [tr]; split
    · obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := mapHit e he ‹_›
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, fun v => (h9 v).symm,
        fun _ => h8⟩
    · have ho := hother_eq e he ‹_›
      exact ⟨ho.1.symm, ho.2.1.symm, ho.2.2.1.symm, ho.2.2.2.1.symm, ho.2.2.2.2.1.symm,
        ho.2.2.2.2.2.1.symm, ho.2.2.2.2.2.2.1.symm, fun v => (ho.2.2.2.2.2.2.2.2 v).symm,
        fun hq => ho.2.2.2.2.2.2.2.1 ▸ hq⟩

/-- Deposit `q_add` into the `LocalShrLoanLedger` entry hosted at `ℓ_root` (`SymHoleHostedLoanShr Ω ℓ_root`). -/
theorem LocalShrLoanLedger.deposit_at
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (ℓ_root : LLBC.Loan) (hosted : SymHoleHostedLoanShr Ω ℓ_root) (q_add : Qp)
    (mapOther :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_root ≠ ℓ_root →
        LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms')
    (hother_eq : ∀ e he hne,
      (mapOther e he hne).ℓ_root = e.ℓ_root ∧ (mapOther e he hne).ℓ_phys = e.ℓ_phys ∧
      (mapOther e he hne).place = e.place ∧ (mapOther e he hne).τ_snap = e.τ_snap ∧
      (mapOther e he hne).snap = e.snap ∧ (mapOther e he hne).F_snap = e.F_snap ∧
      (mapOther e he hne).pin = e.pin ∧ (mapOther e he hne).q_ret = e.q_ret ∧
      (∀ v, (mapOther e he hne).ownSnapRel v = e.ownSnapRel v))
    (hcov' : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ')
    (mapHit :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_root = ℓ_root →
        { e' : LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' //
          (e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok) ∧
          e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
          e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧
          e'.pin = e.pin ∧ e'.q_ret.isSome = true ∧
          (∀ v, e'.ownSnapRel v = e.ownSnapRel v) }) :
    ∃ (e_hit : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
      e_hit ∈ l.entries ∧ e_hit.ℓ_root = ℓ_root ∧
      ∃ l' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms',
        (l.inv ∗ e_hit.pin.tokOf γt q_add e_hit.ℓ_phys ⊢@{IProp GF} l'.inv) ∧
        l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
        (∀ e' ∈ l'.entries, ∃ e ∈ l.entries,
          e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
          e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
          e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
          (e.q_ret.isSome = true → e'.q_ret.isSome = true)) := by
  obtain ⟨e_hit, he_hit, rfl⟩ := l.covers ℓ_root hosted
  exact ⟨e_hit, he_hit, rfl,
    l.deposit_at_mem e_hit he_hit q_add mapOther hother_eq hcov' mapHit⟩

/-- Deposit `q_add` into a `LocalShrLoanLedger` entry matched by physical loan `e.ℓ_phys = ℓ_phys`
    under physical-loan injectivity `huniq_phys`. -/
theorem LocalShrLoanLedger.deposit_at_phys
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {complSyms complSyms' : List SymId}
    (l : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (ℓ_phys : LLBC.Loan) (hex : ∃ e ∈ l.entries, e.ℓ_phys = ℓ_phys)
    (huniq_phys : ∀ e₁ e₂, e₁ ∈ l.entries → e₂ ∈ l.entries → e₁.ℓ_phys = e₂.ℓ_phys → e₁.ℓ_root = e₂.ℓ_root)
    (q_add : Qp)
    (mapOther :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_phys ≠ ℓ_phys →
        LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms')
    (hother_eq : ∀ e he hne,
      (mapOther e he hne).ℓ_root = e.ℓ_root ∧ (mapOther e he hne).ℓ_phys = e.ℓ_phys ∧
      (mapOther e he hne).place = e.place ∧ (mapOther e he hne).τ_snap = e.τ_snap ∧
      (mapOther e he hne).snap = e.snap ∧ (mapOther e he hne).F_snap = e.F_snap ∧
      (mapOther e he hne).pin = e.pin ∧ (mapOther e he hne).q_ret = e.q_ret ∧
      (∀ v, (mapOther e he hne).ownSnapRel v = e.ownSnapRel v))
    (hcov' : ∀ ℓ', SymHoleHostedLoanShr Ω' ℓ' → SymHoleHostedLoanShr Ω ℓ')
    (mapHit :
      ∀ (e : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
        e ∈ l.entries → e.ℓ_phys = ℓ_phys →
        { e' : LocalShrLoanLedgerEntry T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' //
          (e.retTok ∗ e.pin.tokOf γt q_add ℓ_phys ⊢@{IProp GF} e'.retTok) ∧
          e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
          e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧
          e'.pin = e.pin ∧ e'.q_ret.isSome = true ∧
          (∀ v, e'.ownSnapRel v = e.ownSnapRel v) }) :
    ∃ (e_hit : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms),
      e_hit ∈ l.entries ∧ e_hit.ℓ_phys = ℓ_phys ∧
      ∃ l' : LocalShrLoanLedger T GF Eff pc env L' Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms',
        (l.inv ∗ e_hit.pin.tokOf γt q_add ℓ_phys ⊢@{IProp GF} l'.inv) ∧
        l'.entries.map (·.snap) = l.entries.map (·.snap) ∧
        (∀ e' ∈ l'.entries, ∃ e ∈ l.entries,
          e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
          e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧
          e.pin = e'.pin ∧ (∀ v, e.ownSnapRel v = e'.ownSnapRel v) ∧
          (e.q_ret.isSome = true → e'.q_ret.isSome = true)) := by
  obtain ⟨e_hit, he_hit, rfl⟩ := hex
  have hne_phys : ∀ e ∈ l.entries, e.ℓ_root ≠ e_hit.ℓ_root → e.ℓ_phys ≠ e_hit.ℓ_phys := fun e he hne hp =>
    hne (huniq_phys e e_hit he he_hit hp)
  have heq_phys : ∀ e ∈ l.entries, e.ℓ_root = e_hit.ℓ_root → e.ℓ_phys = e_hit.ℓ_phys := fun e he hr => by
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem he_hit
    have hnd := l.nodupRoot
    rw [hsplit, List.map_append, List.map_cons] at hnd
    have hperm := (List.perm_middle (l₁ := pre.map (·.ℓ_root)) (a := e_hit.ℓ_root)
      (l₂ := post.map (·.ℓ_root))).nodup_iff.mp hnd
    rw [hsplit, List.mem_append, List.mem_cons] at he
    rcases he with hp | (rfl | hq)
    · exfalso; exact (List.nodup_cons.mp hperm).1 (hr ▸ List.mem_append_left _ (List.mem_map_of_mem hp))
    · rfl
    · exfalso; exact (List.nodup_cons.mp hperm).1 (hr ▸ List.mem_append_right _ (List.mem_map_of_mem hq))
  exact ⟨e_hit, he_hit, rfl,
    l.deposit_at_mem e_hit he_hit q_add
      (fun e he hne => mapOther e he (hne_phys e he hne))
      (fun e he hne => hother_eq e he (hne_phys e he hne))
      hcov'
      (fun e he hr =>
        ⟨(mapHit e he (heq_phys e he hr)).1,
         (by
           iintro ⟨H1, H2⟩
           iapply (mapHit e he (heq_phys e he hr)).2.1
           rw [← heq_phys e he hr]
           iframe H1 H2),
         (mapHit e he (heq_phys e he hr)).2.2⟩)⟩

/-- Deposit `q_add` into the `AbsShrLoanLedger` entry hosted at `ℓ_root` (`AbsHostedLoanShr Ω ℓ_root`),
    preserving `(e.aid, e.ℓ_root, e.ℓ_phys, e.pin)` identically for `AbsShrSidecar.Covers ... (some addrPins)`. -/
theorem AbsShrLoanLedger.deposit_at
    {env : HiTypeEnv T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {Γ_symB Γ_symB' : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs F_abs' : AbsId → List AbsEntryFrac}
    {shrReqs shrReqs' : AbsId → List (LLBC.Loan × Qp)} {complSyms complSyms' : List SymId}
    {cancelledSym cancelledSym' : LLBC.Loan → Rat}
    (l : AbsShrLoanLedger T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym)
    (ℓ_root : LLBC.Loan) (hosted : AbsHostedLoanShr Ω ℓ_root) (q_add : Qp)
    (mapOther :
      ∀ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym),
        e ∈ l.entries → e.ℓ_root ≠ ℓ_root →
        AbsShrLoanLedgerEntry T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym')
    (hother_eq : ∀ e he hne,
      (mapOther e he hne).aid = e.aid ∧ (mapOther e he hne).ℓ_root = e.ℓ_root ∧
      (mapOther e he hne).ℓ_phys = e.ℓ_phys ∧ (mapOther e he hne).pin = e.pin ∧
      (mapOther e he hne).q_ret = e.q_ret)
    (hcov' : ∀ ℓ', AbsHostedLoanShr Ω' ℓ' → AbsHostedLoanShr Ω ℓ')
    (mapHit :
      ∀ (e : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym),
        e ∈ l.entries → e.ℓ_root = ℓ_root →
        { e' : AbsShrLoanLedgerEntry T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' //
          (e.retTok ∗ e.pin.tokOf γt q_add e.ℓ_phys ⊢@{IProp GF} e'.retTok) ∧
          e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin }) :
    ∃ (e_hit : AbsShrLoanLedgerEntry T GF Eff pc env L Γ_symB S γt Ω F_loc F_anon F_abs shrReqs complSyms cancelledSym),
      e_hit ∈ l.entries ∧ e_hit.ℓ_root = ℓ_root ∧
      ∃ l' : AbsShrLoanLedger T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym',
        (l.inv ∗ e_hit.pin.tokOf γt q_add e_hit.ℓ_phys ⊢@{IProp GF} l'.inv) ∧
        (l'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
          (l.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) := by
  obtain ⟨e_hit, he_hit, rfl⟩ := l.covers ℓ_root hosted
  let tr : ∀ e ∈ l.entries,
      AbsShrLoanLedgerEntry T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
    fun e he =>
      if h : e.ℓ_root = e_hit.ℓ_root then (mapHit e he h).1 else mapOther e he h
  have htr_root : ∀ e he, (tr e he).ℓ_root = e.ℓ_root := fun e he => by
    dsimp only [tr]; split
    · exact (mapHit e he ‹_›).2.2.2.1
    · exact (hother_eq e he ‹_›).2.1
  have htr_tuple : ∀ e he,
      ((tr e he).aid, (tr e he).ℓ_root, (tr e he).ℓ_phys, (tr e he).pin) =
        (e.aid, e.ℓ_root, e.ℓ_phys, e.pin) := fun e he => by
    dsimp only [tr]; split
    · obtain ⟨_, h1, h2, h3, h4⟩ := mapHit e he ‹_›
      simp only [h2, h3, h4]
    · obtain ⟨h1, h2, h3, h4, _⟩ := hother_eq e he ‹_›
      simp only [h1, h2, h3, h4]
  let entries' := l.entries.attach.map fun p => tr p.1 p.2
  have hmap_root : entries'.map (·.ℓ_root) = l.entries.map (·.ℓ_root) :=
    cb_attach_map_eq l.entries tr (·.ℓ_root) (·.ℓ_root) htr_root
  have hmap_tuple :
      (entries'.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) =
        (l.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) :=
    cb_attach_map_eq l.entries tr (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) htr_tuple
  let l' : AbsShrLoanLedger T GF Eff pc env L' Γ_symB' S γt Ω' F_loc' F_anon' F_abs' shrReqs' complSyms' cancelledSym' :=
    { entries := entries'
      nodupRoot := hmap_root ▸ l.nodupRoot
      covers := fun ℓ_r hr => by
        obtain ⟨e, he, rfl⟩ := l.covers ℓ_r (hcov' ℓ_r hr)
        exact ⟨tr e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, htr_root e he⟩ }
  refine ⟨e_hit, he_hit, rfl, l', ?_, hmap_tuple⟩
  unfold AbsShrLoanLedger.inv
  refine cb_bigSepL_attach_map_hit (·.ℓ_root) (·.retTok) (·.retTok)
    (e_hit.pin.tokOf γt q_add e_hit.ℓ_phys) l.entries tr e_hit he_hit l.nodupRoot ?_ ?_
  · intro e he hne
    dsimp only [tr]; rw [dite_eq_right_of_eq_false (eq_false hne)]
    have ho := hother_eq e he hne
    simp only [AbsShrLoanLedgerEntry.retTok, ho.2.2.2.2, ho.2.2.2.1, ho.2.2.1]
  · intro ha'
    dsimp only [tr]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact (mapHit e_hit ha' rfl).2.1

/-- Deposit `q_add` back into a pinned `StaticShrLoanReserve` entry (`L ℓ = ℓ`, `S.get? ℓ = some pin`),
    combining `hiLoanShrTok` via `hiLoanShrTok_combine` and preserving `res.inv` across
    `hstat_eq : Ω'.staticLoans = Ω.staticLoans`. -/
theorem StaticShrLoanReserve.deposit
    {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω Ω' : SymState}
    (res : StaticShrLoanReserve T GF Eff pc sglob S L γt (Ω.crateStaticView sglobSig))
    {ℓ : LLBC.Loan} {symTy : SymTy} {pin : ShrLoanPinEntry T GF Eff pc}
    (hstat : (Ω.crateStaticView sglobSig).getStaticLoan? ℓ = some symTy)
    (hS : S.get? (L ℓ) = some pin) (q_add : Qp)
    (hstat_eq : Ω'.staticLoans = Ω.staticLoans) :
    ∃ (res' : StaticShrLoanReserve T GF Eff pc sglob S L γt (Ω'.crateStaticView sglobSig)),
      res.inv ∗ pin.tokOf γt q_add (L ℓ) ⊢@{IProp GF} res'.inv := by
  obtain ⟨⟨p, ep⟩, hmem, hp_eq⟩ := res.covers ℓ symTy hstat
  have hp_fst : p.1 = ℓ := by cases hp_eq; rfl
  have hp_snd : p.2 = symTy := by cases hp_eq; rfl
  subst hp_fst; subst hp_snd
  have hLℓ : L p.1 = p.1 := res.staticL ⟨p, ep⟩ hmem
  cases ep with
  | unmaterialized eg hmem_g hloan_g hsym_g hunpin =>
    rw [hLℓ, hunpin] at hS; cases hS
  | pinned eg hmem_g hloan_g hsym_g w_pin u_pin q_res hpin =>
    rw [hLℓ] at hS
    have hpin' := hpin
    dsimp only [ShrLoanPin.Pins] at hpin'
    rw [hpin'] at hS
    injection hS with hpin_eq
    subst hpin_eq
    let ep' : StaticShrLoanReserveEntry T GF Eff pc sglob S γt p.1 p.2 :=
      .pinned eg hmem_g hloan_g hsym_g w_pin u_pin (q_res + q_add) hpin
    let tr : ∀ x ∈ res.entries,
        Σ q : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sglob S γt q.1 q.2 :=
      fun x _ => if h : x.1.1 = p.1 then ⟨p, ep'⟩ else x
    have htr_fst : ∀ x hx, (tr x hx).1.1 = x.1.1 := fun x hx => by
      dsimp only [tr]; split
      · exact ‹x.1.1 = p.1›.symm
      · rfl
    have htr_eq_of_ne : ∀ x hx, x.1.1 ≠ p.1 → tr x hx = x := fun x hx hne => by
      dsimp only [tr]; rw [dite_eq_right_of_eq_false (eq_false hne)]
    let entries' := res.entries.attach.map fun q => tr q.1 q.2
    have hmap_loans : entries'.map (fun x => x.1.1) = res.entries.map (fun x => x.1.1) :=
      cb_attach_map_eq res.entries tr (fun x => x.1.1) (fun x => x.1.1) htr_fst
    have hview_eq : ∀ ℓ', (Ω'.crateStaticView sglobSig).getStaticLoan? ℓ' =
        (Ω.crateStaticView sglobSig).getStaticLoan? ℓ' := fun ℓ' => by
      cases h' : (Ω.crateStaticView sglobSig).getStaticLoan? ℓ' with
      | none =>
        cases h'' : (Ω'.crateStaticView sglobSig).getStaticLoan? ℓ' with
        | none => rfl
        | some ty' =>
          exfalso; obtain ⟨hst', hg⟩ := (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω' ℓ' ty').mp h''
          have hst : Ω.getStaticLoan? ℓ' = some ty' := by simpa [SymState.getStaticLoan?, hstat_eq] using hst'
          have := (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω ℓ' ty').mpr ⟨hst, hg⟩
          rw [h'] at this; cases this
      | some ty =>
        obtain ⟨hst, hg⟩ := (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω ℓ' ty).mp h'
        exact (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω' ℓ' ty).mpr
          ⟨by simpa [SymState.getStaticLoan?, hstat_eq] using hst, hg⟩
    let res' : StaticShrLoanReserve T GF Eff pc sglob S L γt (Ω'.crateStaticView sglobSig) :=
      { entries := entries'
        nodupLoans := hmap_loans ▸ res.nodupLoans
        staticL := fun x hx => by
          simp only [entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hx
          rcases hx with ⟨y, hy, rfl⟩
          dsimp only [tr]; split
          · exact hLℓ
          · exact res.staticL y hy
        inView := fun x hx => by
          simp only [entries', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hx
          rcases hx with ⟨y, hy, rfl⟩
          rw [hview_eq]
          dsimp only [tr]; split
          · rw [hp_eq]; exact hstat
          · exact res.inView y hy
        covers := fun ℓ' ty' hst => by
          rw [hview_eq] at hst
          obtain ⟨y, hy, hyp⟩ := res.covers ℓ' ty' hst
          refine ⟨tr y hy, List.mem_map.mpr ⟨⟨y, hy⟩, List.mem_attach _ _, rfl⟩, ?_⟩
          dsimp only [tr]; split
          · rename_i hy1
            have h1 : ℓ' = p.1 := (congrArg Prod.fst hyp).symm.trans hy1
            have hy2 : ty' = p.2 := by rw [h1, hstat, Option.some.injEq] at hst; exact hst.symm
            exact Prod.ext h1.symm hy2.symm
          · exact hyp }
    refine ⟨res', ?_⟩
    unfold StaticShrLoanReserve.inv
    refine cb_bigSepL_attach_map_hit (fun x => x.1.1) (fun x => x.2.resTok) (fun x => x.2.resTok)
      ((ShrLoanPinEntry.hi eg.H eg.hiVal w_pin u_pin none).tokOf γt q_add (L p.1))
      res.entries tr ⟨p, .pinned eg hmem_g hloan_g hsym_g w_pin u_pin q_res hpin⟩ hmem
      res.nodupLoans ?_ ?_
    · intro x hx hne
      rw [htr_eq_of_ne x hx hne]
    · intro _
      dsimp only [tr]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
      dsimp only [ep', StaticShrLoanReserveEntry.resTok, ShrLoanPinEntry.tokOf]
      rw [hLℓ, ← hloan_g]
      iintro ⟨H1, H2⟩
      iapply (hiLoanShrTok_combine eg.H γt q_res q_add eg.staticLoan eg.hiVal w_pin u_pin) $$ H1 H2

/-- Deposit `q_add` back into a `DynStaticShrLoanReserve` entry (`L ℓ`, `S.get? (L ℓ) = some pin`),
    combining `hiLoanShrTok` via `hiLoanShrTok_combine` across `hstat_eq : Ω'.staticLoans = Ω.staticLoans`. -/
theorem DynStaticShrLoanReserve.deposit
    {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {vals : SymValEnv ctx} {Ω Ω' : SymState}
    (res : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω)
    {ℓ : LLBC.Loan} {symTy : SymTy} {pin : ShrLoanPinEntry T GF Eff pc}
    (hstat : Ω.getStaticLoan? ℓ = some symTy)
    (hnonGlob : ∀ gid e, sglobSig gid = some e → e.loanId ≠ ℓ)
    (hS : S.get? (L ℓ) = some pin) (q_add : Qp)
    (hstat_eq : Ω'.staticLoans = Ω.staticLoans) :
    ∃ (res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω'),
      res.inv ∗ pin.tokOf γt q_add (L ℓ) ⊢@{IProp GF} res'.inv := by
  obtain ⟨⟨p, ep⟩, hmem, hp_eq⟩ := res.covers ℓ symTy hstat hnonGlob
  have hp_fst : p.1 = ℓ := by cases hp_eq; rfl
  have hp_snd : p.2 = symTy := by cases hp_eq; rfl
  subst hp_fst; subst hp_snd
  have hpin' := ep.hpin
  dsimp only [ShrLoanPin.Pins] at hpin'
  rw [hpin'] at hS
  injection hS with hpin_eq
  subst hpin_eq
  let ep' : DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals p.1 p.2 :=
    { ep with q_res := ep.q_res + q_add }
  let tr : ∀ x ∈ res.entries,
      Σ q : LLBC.Loan × SymTy, DynStaticShrLoanReserveEntry T GF env ctx bridge S L γt vals q.1 q.2 :=
    fun x _ => if h : x.1.1 = p.1 then ⟨p, ep'⟩ else x
  have htr_fst : ∀ x hx, (tr x hx).1.1 = x.1.1 := fun x hx => by
    dsimp only [tr]; split
    · exact ‹x.1.1 = p.1›.symm
    · rfl
  have htr_eq_of_ne : ∀ x hx, x.1.1 ≠ p.1 → tr x hx = x := fun x hx hne => by
    dsimp only [tr]; rw [dite_eq_right_of_eq_false (eq_false hne)]
  let entries' := res.entries.attach.map fun q => tr q.1 q.2
  have hmap_loans : entries'.map (fun x => x.1.1) = res.entries.map (fun x => x.1.1) :=
    cb_attach_map_eq res.entries tr (fun x => x.1.1) (fun x => x.1.1) htr_fst
  have hview_eq : ∀ ℓ', Ω'.getStaticLoan? ℓ' = Ω.getStaticLoan? ℓ' := fun ℓ' => by
    simp only [SymState.getStaticLoan?, hstat_eq]
  let res' : DynStaticShrLoanReserve T GF env ctx bridge sglobSig S L γt vals Ω' :=
    { entries := entries'
      nodupLoans := hmap_loans ▸ res.nodupLoans
      covers := fun ℓ' ty' hst hng => by
        rw [hview_eq] at hst
        obtain ⟨y, hy, hyp⟩ := res.covers ℓ' ty' hst hng
        refine ⟨tr y hy, List.mem_map.mpr ⟨⟨y, hy⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        dsimp only [tr]; split
        · rename_i hy1
          have h1 : ℓ' = p.1 := (congrArg Prod.fst hyp).symm.trans hy1
          have hy2 : ty' = p.2 := by rw [h1, hstat, Option.some.injEq] at hst; exact hst.symm
          exact Prod.ext h1.symm hy2.symm
        · exact hyp }
  refine ⟨res', ?_⟩
  unfold DynStaticShrLoanReserve.inv
  refine cb_bigSepL_attach_map_hit (fun x => x.1.1) (fun x => x.2.resTok) (fun x => x.2.resTok)
    ((ShrLoanPinEntry.hi ep.H ep.a_hi ep.w_pin ep.u_pin none).tokOf γt q_add (L p.1))
    res.entries tr ⟨p, ep⟩ hmem res.nodupLoans ?_ ?_
  · intro x hx hne
    rw [htr_eq_of_ne x hx hne]
  · intro _
    dsimp only [tr]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
    dsimp only [ep', DynStaticShrLoanReserveEntry.resTok, ShrLoanPinEntry.tokOf]
    iintro ⟨H1, H2⟩
    iapply (hiLoanShrTok_combine ep.H γt ep.q_res q_add (L p.1) ep.a_hi ep.w_pin ep.u_pin) $$ H1 H2

end SidecarAddrPinsAndDeposit


/-! ## Section 2: Pure Hole-Write Invariants, 4-Way Partition, `Rat` Sum Shifts, & Conjunct Transport -/

section PureAndConjunctTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Writing inside a `C.insideBorrowMut = false` context around `.borrowShr`/`.borrowRes`/`.borrowFake`
    can never match `DropGlueRootSlot`'s `.live (.borrowMut _ _)` / `.live (.bot _)` shapes on local `1`. -/
theorem borrows_local_dropRoot_false
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {γf : GName} {fr : StackFrame (BasicMem T)}
    {F_1 : BorShrFracMap} {cfg : DropGlueRootSlotCfg env}
    {C : SymValCtx} {v_old : SymVal}
    (hnb : C.insideBorrowMut = false)
    (hv : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
          (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
          (∃ ty, v_old = .borrowFake ty)) :
    DropGlueRootSlot env L Γ Γ_symB S γt γf fr F_1 cfg (.live (C.plug v_old)) ⊢@{IProp GF} ⌜False⌝ := by
  have hno_bm : ∀ ℓ w, C.plug v_old ≠ .borrowMut ℓ w := by
    cases C with
    | hole => rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ _ h <;> cases h
    | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnb
    | _ => intro _ _ h; cases h
  have hno_bot : ∀ t, C.plug v_old ≠ .bot t := by
    cases C with
    | hole => rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> intro _ h <;> cases h
    | borrowMut _ _ => simp [SymValCtx.insideBorrowMut] at hnb
    | _ => intro _ h; cases h
  unfold DropGlueRootSlot
  cases heq : C.plug v_old with
  | borrowMut ℓ w => exact False.elim (hno_bm ℓ w heq)
  | bot t => exact False.elim (hno_bot t heq)
  | _ =>
    dsimp only
    iintro ⟨_, _, %hf⟩
    exact False.elim hf

omit [LLBCBaseGS GF] in
mutual
private theorem cb_exists_ctx_extract?_loanShr_of_containsLoanShr {ℓ : LLBC.Loan} :
    ∀ (v : SymVal), v.containsLoanShr ℓ = true → ∃ (C : SymValCtx) (snap : SymVal), C.extract? v = some (.loanShr ℓ snap)
  | .loanShr ℓ' snap, hc => by
    simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | h'
    · exact ⟨.hole, snap, rfl⟩
    · obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr snap h'
      exact ⟨.loanShr ℓ' C, sn, by simp [SymValCtx.extract?, he]⟩
  | .borrowMut ℓ' inner, hc => by
    obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr inner (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.borrowMut ℓ' C, sn, by simp [SymValCtx.extract?, he]⟩
  | .box inner, hc => by
    obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr inner (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.box C, sn, by dsimp only [SymValCtx.extract?]; exact he⟩
  | .tuple fs, hc => by
    obtain ⟨pre, mid, post, rfl, C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_list fs (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.tuple pre C post, sn, by simp [SymValCtx.extract?, he]⟩
  | .variant tid vid d fs, hc => by
    obtain ⟨pre, mid, post, rfl, C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_list fs (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.variant tid vid d pre C post, sn, by simp [SymValCtx.extract?, he]⟩
  | .array et es, hc => by
    obtain ⟨pre, mid, post, rfl, C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_list es (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.array et pre C post, sn, by simp [SymValCtx.extract?, he]⟩
  | .slice et es, hc => by
    obtain ⟨pre, mid, post, rfl, C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_list es (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.slice et pre C post, sn, by simp [SymValCtx.extract?, he]⟩
  | .bool _, hc | .int _ _, hc | .char _, hc | .fnDef _, hc | .boxDerefPtr _ _, hc
  | .bot _, hc | .loanMut _ _, hc | .borrowShr _ _, hc | .borrowRes _ _, hc
  | .borrowFake _, hc | .sym _ _, hc | .symB _ _, hc | .ignored _, hc => by
    simp [SymVal.containsLoanShr] at hc

private theorem cb_exists_ctx_extract?_loanShr_list {ℓ : LLBC.Loan} :
    ∀ (vs : List SymVal), vs.any (SymVal.containsLoanShr ℓ) = true →
      ∃ pre mid post, vs = pre ++ mid :: post ∧ ∃ (C : SymValCtx) (sn : SymVal), C.extract? mid = some (.loanShr ℓ sn)
  | [], hc => by simp at hc
  | v :: vs, hc => by
    simp only [List.any_cons, Bool.or_eq_true] at hc
    rcases hc with hv | hvs
    · obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr v hv
      exact ⟨[], v, vs, rfl, C, sn, he⟩
    · obtain ⟨pre, mid, post, rfl, C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_list vs hvs
      exact ⟨v :: pre, mid, post, rfl, C, sn, he⟩
end

theorem cb_symHoleHostedLoanShr_of_local {Ω : SymState} {x : LocalId} {v : SymVal} {ℓ : LLBC.Loan}
    (hx : Ω.getLocal? x = some (.live v)) (hcs : v.containsLoanShr ℓ = true) :
    SymHoleHostedLoanShr Ω ℓ := by
  obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr v hcs
  exact ⟨.localHole x C, sn, by dsimp only [SymHole.read?]; rw [hx]; exact he⟩

theorem cb_symHoleHostedLoanShr_of_anon {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {ℓ : LLBC.Loan}
    (hu : Ω.getAnon? u = some v) (hcs : v.containsLoanShr ℓ = true) :
    SymHoleHostedLoanShr Ω ℓ := by
  obtain ⟨C, sn, he⟩ := cb_exists_ctx_extract?_loanShr_of_containsLoanShr v hcs
  exact ⟨.anonHole u C, sn, by dsimp only [SymHole.read?]; rw [hu]; exact he⟩

/-- 4-way mutually exclusive shared-loan host partition under `StateWF` (`uniqueLoanDefs`)
    and `habs_flat` (no nested loans inside `A.entries`). -/
theorem borrows_shrLoan_four_way_partition
    {ctx : PolyTyCtx Eff krate fd} {ext : ExtSigEnv} {opaqueAdts : List TypeDeclId}
    {sglobSig : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {ℓ : LLBC.Loan}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (habs_flat : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries,
      (∀ ℓ' sn, e = .loanShr ℓ' sn → sn.hasLoans = false) ∧
      (∀ ℓ' v, e = .borrowMut ℓ' v → v.hasLoans = false))
    (hcont : Ω.containsLoanShr ℓ) :
    (SymHoleHostedLoanShr Ω ℓ ∧ ¬ AbsHostedLoanShr Ω ℓ ∧ (Ω.getStaticLoan? ℓ).isSome = false) ∨
    (AbsHostedLoanShr Ω ℓ ∧ ¬ SymHoleHostedLoanShr Ω ℓ ∧ (Ω.getStaticLoan? ℓ).isSome = false) ∨
    ((∃ symTy, (Ω.crateStaticView sglobSig).getStaticLoan? ℓ = some symTy) ∧
      ¬ SymHoleHostedLoanShr Ω ℓ ∧ ¬ AbsHostedLoanShr Ω ℓ) ∨
    ((∃ symTy, Ω.getStaticLoan? ℓ = some symTy) ∧
      (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) ∧
      ¬ SymHoleHostedLoanShr Ω ℓ ∧ ¬ AbsHostedLoanShr Ω ℓ) := by
  have hle : Ω.allLoanDefs.count ℓ ≤ 1 :=
    (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.count_allLoanDefs_eq] at hle
  have hc_pos : 0 < (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
      (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ +
      (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
      (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
    have hca := count_allShrLoans_eq Ω ℓ
    have hm := (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mpr hcont
    have hpos := List.count_pos_iff.mpr hm
    have hst_le : (Ω.staticLoans.toList.map Prod.fst).count ℓ ≤ (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) := by
      cases hs : Ω.getStaticLoan? ℓ with
      | none =>
        have hzero : (Ω.staticLoans.toList.map Prod.fst).count ℓ = 0 := List.count_eq_zero.mpr fun hmem => by
          rw [List.mem_map] at hmem; rcases hmem with ⟨⟨ℓ', ty'⟩, hm', rfl⟩
          rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hm'
          simp only [SymState.getStaticLoan?] at hs; rw [hm'] at hs; cases hs
        exact Nat.le_of_eq (by simpa [hs] using hzero)
      | some _ =>
        have hp_lt : (Ω.staticLoans.toList.map Prod.fst).Pairwise (fun (a b : LLBC.Loan) => compare a b = .lt) :=
          List.pairwise_map.mpr Ω.staticLoans.ordered_keys_toList
        have hnodup : (Ω.staticLoans.toList.map Prod.fst).Nodup :=
          List.nodup_iff_pairwise_ne.mpr (hp_lt.imp fun {a _} h he => by
            subst he; have hc : compare a a = .eq := Std.ReflCmp.compare_self; rw [hc] at h; cases h)
        have hle1 : (Ω.staticLoans.toList.map Prod.fst).count ℓ ≤ 1 := by
          clear hle hca hm hpos hs
          generalize Ω.staticLoans.toList.map Prod.fst = ks at hnodup
          induction ks with
          | nil => simp
          | cons a tl ih =>
            rw [List.nodup_cons] at hnodup
            by_cases ha : a = ℓ
            · subst ha; exact Nat.le_of_eq (by rw [List.count_cons_self, List.count_eq_zero.mpr hnodup.1])
            · rw [List.count_cons_of_ne ha]; exact ih hnodup.2
        simp only [Option.isSome_some, ↓reduceIte]; exact hle1
    omega
  have hsym_of_pos :
      0 < (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
          (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ →
      SymHoleHostedLoanShr Ω ℓ := by
    intro hp
    have hmem : ℓ ∈ Ω.locals.toList.flatMap (fun p => p.2.shrLoans) ∨
        ℓ ∈ Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2) := by
      rcases Nat.lt_or_ge 0 ((Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ) with h1 | h1
      · exact Or.inl (List.count_pos_iff.mp h1)
      · exact Or.inr (List.count_pos_iff.mp (by omega))
    rcases hmem with hloc | han
    · rw [List.mem_flatMap] at hloc
      rcases hloc with ⟨⟨x, s⟩, hm, hls⟩
      cases s with
      | dead _ => simp [LocalSlot.shrLoans] at hls
      | live v =>
        have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
        have hcs : v.containsLoanShr ℓ = true :=
          (mem_shrLoansInVal_iff ℓ v).mp (by simpa [LocalSlot.shrLoans] using hls)
        exact cb_symHoleHostedLoanShr_of_local hx hcs
    · rw [List.mem_flatMap] at han
      rcases han with ⟨⟨u, v⟩, hm, hls⟩
      have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
      have hcs : v.containsLoanShr ℓ = true := (mem_shrLoansInVal_iff ℓ v).mp hls
      exact cb_symHoleHostedLoanShr_of_anon hu hcs
  have habs_of_pos : 0 < (Ω.abs.flatMap shrLoansInAbs).count ℓ → AbsHostedLoanShr Ω ℓ := by
    intro hp
    have hm := List.count_pos_iff.mp hp
    rw [List.mem_flatMap] at hm
    rcases hm with ⟨A, hA, hls⟩
    dsimp only [shrLoansInAbs] at hls
    rw [List.mem_flatMap] at hls
    rcases hls with ⟨e, he, hle'⟩
    cases e with
    | loanShr ℓ' sn =>
      simp only [shrLoansInAbsEntry, shrLoansInVal] at hle'
      rcases List.mem_cons.mp hle' with rfl | hsn
      · exact ⟨A, hA, sn, he⟩
      · exfalso
        have hcs : sn.containsLoanShr ℓ = true := (mem_shrLoansInVal_iff ℓ sn).mp hsn
        have hf := os_containsLoanShr_imp_hasLoans_false ((habs_flat A hA (.loanShr ℓ' sn) he).1 ℓ' sn rfl) ℓ
        rw [hf] at hcs; cases hcs
    | borrowMut ℓ' v =>
      exfalso
      have hv_no : v.hasLoans = false := (habs_flat A hA (.borrowMut ℓ' v) he).2 ℓ' v rfl
      have hcs : v.containsLoanShr ℓ = true :=
        (mem_shrLoansInVal_iff ℓ v).mp (by simpa [shrLoansInAbsEntry] using hle')
      have hf := os_containsLoanShr_imp_hasLoans_false hv_no ℓ
      rw [hf] at hcs; cases hcs
    | _ => simp [shrLoansInAbsEntry] at hle'
  have hsym_count_pos : SymHoleHostedLoanShr Ω ℓ →
      0 < (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
          (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ := by
    rintro ⟨sh, sn, hr⟩
    cases sh with
    | localHole x C =>
      simp only [SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp [hx] at hr
      rename_i s; cases s <;> simp at hr
      rename_i v; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
      have hm := (Ω.getLocal?_eq_some_iff_mem_toList x (.live (C.plug (.loanShr ℓ sn)))).mp hx
      have hmem : ℓ ∈ Ω.locals.toList.flatMap (fun p => p.2.shrLoans) :=
        List.mem_flatMap.mpr ⟨(x, .live (C.plug (.loanShr ℓ sn))), hm, by
          simpa [LocalSlot.shrLoans] using (mem_shrLoansInVal_plug C (.loanShr ℓ sn) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal]))⟩
      exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hmem) (Nat.le_add_right _ _)
    | anonHole u C =>
      simp only [SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp [hu] at hr
      rename_i v; rw [SymValCtx.extract?_eq_some_iff] at hr; subst hr
      have hm := (Ω.getAnon?_eq_some_iff_mem_toList u (C.plug (.loanShr ℓ sn))).mp hu
      have hmem : ℓ ∈ Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2) :=
        List.mem_flatMap.mpr ⟨(u, C.plug (.loanShr ℓ sn)), hm,
          (mem_shrLoansInVal_plug C (.loanShr ℓ sn) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal]))⟩
      exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hmem) (Nat.le_add_left _ _)
  have habs_count_pos : AbsHostedLoanShr Ω ℓ → 0 < (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
    rintro ⟨A, hA, sn, he⟩
    have hmem : ℓ ∈ Ω.abs.flatMap shrLoansInAbs :=
      List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr
        ⟨.loanShr ℓ sn, he, by rw [shrLoansInAbsEntry, shrLoansInVal]; exact List.mem_cons_self⟩⟩
    exact List.count_pos_iff.mpr hmem
  by_cases hs : 0 < (Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
      (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ
  · refine Or.inl ⟨hsym_of_pos hs, fun ha => ?_, ?_⟩
    · have := habs_count_pos ha; omega
    · cases hst : (Ω.getStaticLoan? ℓ).isSome
      · rfl
      · simp only [hst, ↓reduceIte] at hle; omega
  · by_cases ha : 0 < (Ω.abs.flatMap shrLoansInAbs).count ℓ
    · refine Or.inr (Or.inl ⟨habs_of_pos ha, fun hsym => ?_, ?_⟩)
      · have := hsym_count_pos hsym; omega
      · cases hst : (Ω.getStaticLoan? ℓ).isSome
        · rfl
        · simp only [hst, ↓reduceIte] at hle; omega
    · have hst_is : (Ω.getStaticLoan? ℓ).isSome = true := by
        cases hst : (Ω.getStaticLoan? ℓ).isSome
        · exfalso; simp only [hst, Bool.false_eq_true, ↓reduceIte] at hc_pos; omega
        · rfl
      obtain ⟨symTy, hstat⟩ := Option.isSome_iff_exists.mp hst_is
      have hnosym : ¬ SymHoleHostedLoanShr Ω ℓ := fun hsym => absurd (hsym_count_pos hsym) hs
      have hnoabs : ¬ AbsHostedLoanShr Ω ℓ := fun habs => absurd (habs_count_pos habs) ha
      by_cases hglob : ∃ gid entry, sglobSig gid = some entry ∧ entry.loanId = ℓ
      · refine Or.inr (Or.inr (Or.inl ⟨⟨symTy, ?_⟩, hnosym, hnoabs⟩))
        exact (crateStaticView_getStaticLoan?_eq_some_iff sglobSig Ω ℓ symTy).mpr ⟨hstat, hglob⟩
      · refine Or.inr (Or.inr (Or.inr ⟨⟨symTy, hstat⟩, fun gid entry hsg heq => hglob ⟨gid, entry, hsg, heq⟩, hnosym, hnoabs⟩))

/-! ### 2.2 `valShrFracSum`, `stateShrFracSumPhys`, & `stateShrFracSumSym` Delta Lemmas -/

private theorem cb_valShrFracSumList_swap_at
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) (post : List SymVal) :
    ∀ (pre : List SymVal) (F : BorShrFracMap) (k : Nat),
      valShrFracSumList ownsSnap L F ℓ_phys k (pre ++ m₁ :: post) +
        valShrFracSum ownsSnap L (F.atIdx (k + pre.length)) ℓ_phys m₂ =
      valShrFracSumList ownsSnap L F ℓ_phys k (pre ++ m₂ :: post) +
        valShrFracSum ownsSnap L (F.atIdx (k + pre.length)) ℓ_phys m₁
  | [], F, k => by
    simp only [List.nil_append, List.length_nil, Nat.add_zero]
    rw [valShrFracSumList.eq_2, valShrFracSumList.eq_2]
    grind
  | p :: ps, F, k => by
    simp only [List.cons_append, List.length_cons]
    rw [valShrFracSumList.eq_2, valShrFracSumList.eq_2]
    have hidx : k + (ps.length + 1) = (k + 1) + ps.length := by omega
    have ih := cb_valShrFracSumList_swap_at ownsSnap L ℓ_phys m₁ m₂ post ps F (k + 1)
    rw [hidx]; grind

theorem cb_valShrFracSum_plug_swap
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan)
    (m₁ m₂ : SymVal) :
    ∀ (C : SymValCtx) (F : BorShrFracMap),
      C.insideLoanShr = false →
      valShrFracSum ownsSnap L F ℓ_phys (C.plug m₁) +
        valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys m₂ =
      valShrFracSum ownsSnap L F ℓ_phys (C.plug m₂) +
        valShrFracSum ownsSnap L (F.atCtx C) ℓ_phys m₁
  | .hole, F, _ => by simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]; grind
  | .loanShr _ _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
    rw [valShrFracSum.eq_def (v := .box (C_i.plug m₁)), valShrFracSum.eq_def (v := .box (C_i.plug m₂))]
    exact ih
  | .borrowMut ℓ C_i, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i F.atInner
      (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
    rw [valShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₁)),
      valShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug m₂))]
    exact ih
  | .tuple pre C_i post, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length)
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cb_valShrFracSumList_swap_at ownsSnap L ℓ_phys (C_i.plug m₁) (C_i.plug m₂) post pre F 0
    simp only [Nat.zero_add] at hsw
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_tuple]
    rw [valShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug m₂ :: post))]
    dsimp only at *; grind
  | .variant tid vid disc pre C_i post, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length)
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cb_valShrFracSumList_swap_at ownsSnap L ℓ_phys (C_i.plug m₁) (C_i.plug m₂) post pre F 0
    simp only [Nat.zero_add] at hsw
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_variant]
    rw [valShrFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .variant tid vid disc (pre ++ C_i.plug m₂ :: post))]
    dsimp only at *; grind
  | .array et pre C_i post, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length)
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cb_valShrFracSumList_swap_at ownsSnap L ℓ_phys (C_i.plug m₁) (C_i.plug m₂) post pre F 0
    simp only [Nat.zero_add] at hsw
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_array]
    rw [valShrFracSum.eq_def (v := .array et (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .array et (pre ++ C_i.plug m₂ :: post))]
    dsimp only at *; grind
  | .slice et pre C_i post, F, hns => by
    have ih := cb_valShrFracSum_plug_swap ownsSnap L ℓ_phys m₁ m₂ C_i (F.atIdx pre.length)
      (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := cb_valShrFracSumList_swap_at ownsSnap L ℓ_phys (C_i.plug m₁) (C_i.plug m₂) post pre F 0
    simp only [Nat.zero_add] at hsw
    simp only [SymValCtx.plug, BorShrFracMap.atCtx_slice]
    rw [valShrFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₁ :: post)),
      valShrFracSum.eq_def (v := .slice et (pre ++ C_i.plug m₂ :: post))]
    dsimp only at *; grind

private theorem cb_perm_sum_rat {l₁ l₂ : List Rat} (hp : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cb_extTreeMap_insert_sum_eq {α β : Type}
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v₁ v₂ : β} (hm : m[k]? = some v₁) (f : α → β → Rat) :
    ((m.insert k v₂).toList.map fun p => f p.1 p.2).sum + f k v₁ =
      (m.toList.map fun p => f p.1 p.2).sum + f k v₂ := by
  classical
  have hp₁ : m.toList.Perm ((k, v₁) :: (m.erase k).toList) := by
    refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m)
      (List.nodup_cons.mpr ⟨(by
        intro hmem
        simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase,
          Std.ReflCmp.compare_self, ↓reduceIte] at hmem
        cases hmem),
        cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    constructor
    · intro hk'; by_cases heq : k' = k
      · subst heq; rw [hm] at hk'; cases hk'; exact Or.inl rfl
      · exact Or.inr (by rw [ite_eq_right_iff.mpr (fun h => absurd (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm heq)]; exact hk')
    · rintro (hEq | hmem)
      · cases hEq; exact hm
      · split at hmem
        · cases hmem
        · exact hmem
  have hp₂ : (m.insert k v₂).toList.Perm ((k, v₂) :: (m.erase k).toList) := by
    refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup (m.insert k v₂))
      (List.nodup_cons.mpr ⟨(by
        intro hmem
        simp only [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase,
          Std.ReflCmp.compare_self, ↓reduceIte] at hmem
        cases hmem),
        cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', v'⟩ => ?_
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
      List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
    constructor
    · intro hk'; by_cases heq : k' = k
      · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq] at hk'; subst hk'; exact Or.inl rfl
      · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
        simp only [hc, ↓reduceIte] at hk'; exact Or.inr (by rw [ite_eq_right_iff.mpr (fun h => absurd (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm heq)]; exact hk')
    · rintro (hEq | hmem)
      · cases hEq; simp only [Std.ReflCmp.compare_self, ↓reduceIte]
      · by_cases heq : k' = k
        · subst heq; simp only [Std.ReflCmp.compare_self, ↓reduceIte] at hmem; cases hmem
        · have hc : ¬ (cmp k k' = .eq) := fun h => heq (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
          simp only [hc, ↓reduceIte]; simp only [ite_eq_right_iff.mpr (fun h => absurd (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm heq)] at hmem; exact hmem
  have hs₁ := cb_perm_sum_rat (hp₁.map fun p : α × β => f p.1 p.2)
  have hs₂ := cb_perm_sum_rat (hp₂.map fun p : α × β => f p.1 p.2)
  simp only [List.map_cons, List.sum_cons] at hs₁ hs₂
  rw [hs₁, hs₂]; grind

theorem cb_valSymBShrFracSum_plug_bot_eq
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    {v_old : SymVal} {ty_bot : SymTy}
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (ℓ_p : LLBC.Loan) :
    ∀ (C : SymValCtx),
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.bot ty_bot))
  | .hole => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .bot ty_bot)]
    rcases hv_old with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rw [valSymBShrFracSum.eq_def]
  | .box C_i => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .box (C_i.plug v_old)),
      valSymBShrFracSum.eq_def (v := .box (C_i.plug (.bot ty_bot)))]
    exact cb_valSymBShrFracSum_plug_bot_eq ownsSnap Γ_symB L hv_old ℓ_p C_i
  | .borrowMut ℓ C_i => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug v_old)),
      valSymBShrFracSum.eq_def (v := .borrowMut ℓ (C_i.plug (.bot ty_bot)))]
    exact cb_valSymBShrFracSum_plug_bot_eq ownsSnap Γ_symB L hv_old ℓ_p C_i
  | .loanShr ℓ C_i => by
    simp only [SymValCtx.plug]
    rw [valSymBShrFracSum.eq_def (v := .loanShr ℓ (C_i.plug v_old)),
      valSymBShrFracSum.eq_def (v := .loanShr ℓ (C_i.plug (.bot ty_bot)))]
    dsimp only; split
    · rfl
    · exact cb_valSymBShrFracSum_plug_bot_eq ownsSnap Γ_symB L hv_old ℓ_p C_i
  | .tuple pre C_i post | .variant _ _ _ pre C_i post | .array _ pre C_i post | .slice _ pre C_i post => by
    have hlist : ∀ gs : List SymVal,
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug v_old :: post) =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_p (gs ++ C_i.plug (.bot ty_bot) :: post) := fun gs => by
      induction gs with
      | nil =>
        simp only [List.nil_append]
        rw [valSymBShrFracSumList.eq_2, valSymBShrFracSumList.eq_2]
        rw [cb_valSymBShrFracSum_plug_bot_eq ownsSnap Γ_symB L hv_old ℓ_p C_i]
      | cons g gs ih =>
        simp only [List.cons_append]
        rw [valSymBShrFracSumList.eq_2, valSymBShrFracSumList.eq_2]
        rw [ih]
    simp only [SymValCtx.plug]
    first
    | (rw [valSymBShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug v_old :: post)),
          valSymBShrFracSum.eq_def (v := .tuple (pre ++ C_i.plug (.bot ty_bot) :: post))]
       exact hlist pre)
    | (rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ (pre ++ C_i.plug v_old :: post)),
          valSymBShrFracSum.eq_def (v := .variant _ _ _ (pre ++ C_i.plug (.bot ty_bot) :: post))]
       exact hlist pre)
    | (rw [valSymBShrFracSum.eq_def (v := .array _ (pre ++ C_i.plug v_old :: post)),
          valSymBShrFracSum.eq_def (v := .array _ (pre ++ C_i.plug (.bot ty_bot) :: post))]
       exact hlist pre)
    | (rw [valSymBShrFracSum.eq_def (v := .slice _ (pre ++ C_i.plug v_old :: post)),
          valSymBShrFracSum.eq_def (v := .slice _ (pre ++ C_i.plug (.bot ty_bot) :: post))]
       exact hlist pre)

private theorem cb_stateShrFracSum_gen_write_bot
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L L_symB : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hsymB_in : ∀ C : SymValCtx, C.insideLoanShr = false → ∀ ℓ_p,
      valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p (C.plug v_old) =
        valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p (C.plug (.bot ty_bot)))
    (ℓ_p : LLBC.Loan) :
    let F_hole := match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    let sumLoc := fun Ω₀ : SymState => (Ω₀.locals.toList.map fun p => match p.2 with
      | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc p.1) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p v).sum
    let sumAn := fun Ω₀ : SymState => (Ω₀.anons.toList.map fun p =>
      valShrFracSum ownsSnap L (F_anon p.1) ℓ_p p.2 + valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p p.2).sum
    sumLoc Ω + sumAn Ω = sumLoc Ω' + sumAn Ω' + valShrFracSum ownsSnap L F_hole ℓ_p v_old := by
  have hbot0 : ∀ F', valShrFracSum ownsSnap L F' ℓ_p (.bot ty_bot) = 0 := fun F' => by rw [valShrFracSum.eq_def]
  cases h_bor with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
    rename_i s; cases s <;> simp at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    simp [SymValCtx.extract?_plug] at hupd; subst hupd
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.locals hx (v₂ := .live (C.plug (.bot ty_bot))) (fun k sl =>
      match sl with | .dead _ => 0 | .live v => valShrFracSum ownsSnap L (F_loc k) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p v)
    have hsw := cb_valShrFracSum_plug_swap ownsSnap L ℓ_p v_old (.bot ty_bot) C (F_loc x) hns
    rw [hbot0, Rat.add_zero] at hsw; have hsb := hsymB_in C hns ℓ_p
    dsimp only [SymState.setLocal] at hs1 ⊢; grind
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    simp [SymValCtx.extract?_plug] at hupd; subst hupd
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.anons hu (v₂ := C.plug (.bot ty_bot)) (fun k v =>
      valShrFracSum ownsSnap L (F_anon k) ℓ_p v + valSymBShrFracSum ownsSnap Γ_symB L_symB ℓ_p v)
    have hsw := cb_valShrFracSum_plug_swap ownsSnap L ℓ_p v_old (.bot ty_bot) C (F_anon u) hns
    rw [hbot0, Rat.add_zero] at hsw; have hsb := hsymB_in C hns ℓ_p
    dsimp only [SymState.setAnon] at hs1 ⊢; grind

/-- Exact fraction-conservation identity for `stateShrFracSumPhys` across writing `v_bot = .bot ty_bot`
    at `h_bor` (`h_bor.insideLoanShr = false`), relating `Ω` and `Ω'` via `valShrFracSum ... v_old`. -/
theorem cb_stateShrFracSumPhys_write_bot
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hsymB_in : ∀ C : SymValCtx, C.insideLoanShr = false → ∀ ℓ_p,
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old) =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug (.bot ty_bot)))
    (ℓ_phys : LLBC.Loan) :
    let F_hole := match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    stateShrFracSumPhys ownsSnap krate Ω Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms =
      stateShrFracSumPhys ownsSnap krate Ω' Γ_symB L F_loc F_anon F_abs ℓ_phys complSyms +
        valShrFracSum ownsSnap L F_hole ℓ_phys v_old := by
  have hgen := cb_stateShrFracSum_gen_write_bot ownsSnap Γ_symB L L F_loc F_anon hlook hns hupd hsymB_in ℓ_phys
  have habs := SymHole.write?_abs_eq hupd
  unfold stateShrFracSumPhys; dsimp only at hgen ⊢; rw [habs]; grind

/-- Exact fraction-conservation identity for `stateShrFracSumSym` across writing `v_bot = .bot ty_bot`
    at `h_bor` (`h_bor.insideLoanShr = false`). -/
theorem cb_stateShrFracSumSym_write_bot
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hsymB_in : ∀ C : SymValCtx, C.insideLoanShr = false → ∀ ℓ_r,
      valSymBShrFracSum ownsSnap Γ_symB id ℓ_r (C.plug v_old) =
        valSymBShrFracSum ownsSnap Γ_symB id ℓ_r (C.plug (.bot ty_bot)))
    (ℓ_r : LLBC.Loan) :
    let F_hole := match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C
    stateShrFracSumSym ownsSnap krate Ω Γ_symB F_loc F_anon F_abs ℓ_r complSyms =
      stateShrFracSumSym ownsSnap krate Ω' Γ_symB F_loc F_anon F_abs ℓ_r complSyms +
        valShrFracSum ownsSnap id F_hole ℓ_r v_old := by
  have hgen := cb_stateShrFracSum_gen_write_bot ownsSnap Γ_symB id id F_loc F_anon hlook hns hupd hsymB_in ℓ_r
  have habs := SymHole.write?_abs_eq hupd
  unfold stateShrFracSumSym stateShrFracSumPhys; dsimp only at hgen ⊢; rw [habs]; grind

/-! ### 2.3 Pure `endShrBorHole` Write Monotonicity & `findLoanShr?` / `EvalSymVal` Preservation -/

private theorem cb_plug_ind_sub (P : SymVal → Prop)
    (h_box : ∀ {inner}, P (.box inner) → P inner)
    (h_bm : ∀ {ℓ inner}, P (.borrowMut ℓ inner) → P inner)
    (h_ls : ∀ {ℓ snap}, P (.loanShr ℓ snap) → P snap)
    (h_tup : ∀ {fs}, P (.tuple fs) → ∃ f ∈ fs, P f)
    (h_var : ∀ {tid vid d fs}, P (.variant tid vid d fs) → ∃ f ∈ fs, P f)
    (h_arr : ∀ {et es}, P (.array et es) → ∃ e ∈ es, P e)
    (h_sl : ∀ {et es}, P (.slice et es) → ∃ e ∈ es, P e)
    (mk_box : ∀ {inner}, P inner → P (.box inner))
    (mk_bm : ∀ {ℓ inner}, P inner → P (.borrowMut ℓ inner))
    (mk_ls : ∀ {ℓ snap}, P snap → P (.loanShr ℓ snap))
    (mk_tup : ∀ {fs f}, f ∈ fs → P f → P (.tuple fs))
    (mk_var : ∀ {tid vid d fs f}, f ∈ fs → P f → P (.variant tid vid d fs))
    (mk_arr : ∀ {et es e}, e ∈ es → P e → P (.array et es))
    (mk_sl : ∀ {et es e}, e ∈ es → P e → P (.slice et es))
    {v_old : SymVal} {ty_bot : SymTy} (hno_bot : ¬ P (.bot ty_bot)) :
    ∀ (C : SymValCtx), P (C.plug (.bot ty_bot)) → P (C.plug v_old)
  | .hole, h => absurd h hno_bot
  | .box _, h => mk_box (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ (h_box h))
  | .borrowMut _ _, h => mk_bm (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ (h_bm h))
  | .loanShr _ _, h => mk_ls (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
      mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ (h_ls h))
  | .tuple pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_tup h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_tup (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_tup (List.mem_append_right _ (.head _)) (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ hpf)
      · exact mk_tup (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .variant _ _ _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_var h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_var (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_var (List.mem_append_right _ (.head _)) (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ hpf)
      · exact mk_var (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .array _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_arr h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_arr (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_arr (List.mem_append_right _ (.head _)) (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ hpf)
      · exact mk_arr (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf
  | .slice _ pre _ post, h => by
    obtain ⟨f, hf, hpf⟩ := h_sl h; rcases List.mem_append.mp hf with hp | hrest
    · exact mk_sl (List.mem_append_left _ hp) hpf
    · rcases List.mem_cons.mp hrest with rfl | hq
      · exact mk_sl (List.mem_append_right _ (.head _)) (cb_plug_ind_sub P h_box h_bm h_ls h_tup h_var h_arr h_sl
          mk_box mk_bm mk_ls mk_tup mk_var mk_arr mk_sl hno_bot _ hpf)
      · exact mk_sl (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) hpf

theorem cb_plug_containsLoanShr_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} (_hv_no : v_old.containsLoanShr ℓ = false)
    (h : (C.plug (.bot ty_bot)).containsLoanShr ℓ = true) :
    (C.plug v_old).containsLoanShr ℓ = true := by
  have hm := ((mem_shrLoansInVal_plug C (.bot ty_bot) ℓ).mp ((mem_shrLoansInVal_iff ℓ _).mpr h)).elim id
    fun hbot => by simp [shrLoansInVal, collectInVal] at hbot
  exact (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C v_old ℓ).mpr (Or.inl hm))

private theorem cb_plug_containsLoan_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} (h : (C.plug (.bot ty_bot)).containsLoan ℓ = true) :
    (C.plug v_old).containsLoan ℓ = true := by
  have hm := ((mem_loansInVal_plug C (.bot ty_bot) ℓ).mp ((mem_loansInVal_iff ℓ _).mpr h)).elim id
    fun hbot => by simp [loansInVal, collectInVal] at hbot
  exact (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C v_old ℓ).mpr (Or.inl hm))

private theorem cb_list_any_true {xs : List SymVal} {p : SymVal → Bool}
    (h : xs.attach.any (fun ⟨f, _⟩ => p f) = true) : ∃ f ∈ xs, p f = true := by
  rw [List.any_eq_true] at h; rcases h with ⟨⟨f, hf⟩, _, hp⟩; exact ⟨f, hf, hp⟩

private theorem cb_list_any_mk {xs : List SymVal} {f : SymVal} {p : SymVal → Bool}
    (hm : f ∈ xs) (hp : p f = true) : xs.attach.any (fun ⟨g, _⟩ => p g) = true :=
  List.any_eq_true.mpr ⟨⟨f, hm⟩, List.mem_attach _ _, hp⟩

theorem cb_plug_containsBorrowShrRes_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} (h : (C.plug (.bot ty_bot)).containsBorrowShrRes ℓ = true) :
    (C.plug v_old).containsBorrowShrRes ℓ = true :=
  cb_plug_ind_sub (fun v => v.containsBorrowShrRes ℓ = true)
    (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
    (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
    (fun h => cb_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsBorrowShrRes] using h))
    (fun h => by simpa [SymVal.containsBorrowShrRes] using h) (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
    (fun h => by simpa [SymVal.containsBorrowShrRes] using h)
    (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsBorrowShrRes] using cb_list_any_mk hm hp)
    (by simp [SymVal.containsBorrowShrRes]) C h

private theorem cb_plug_containsSym_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {σ : SymId} (h : (C.plug (.bot ty_bot)).containsSym σ = true) :
    (C.plug v_old).containsSym σ = true :=
  cb_plug_ind_sub (fun v => v.containsSym σ = true)
    (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
    (fun h => by simpa [SymVal.containsSym] using h)
    (fun h => cb_list_any_true (by simpa [SymVal.containsSym] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSym] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSym] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSym] using h))
    (fun h => by simpa [SymVal.containsSym] using h) (fun h => by simpa [SymVal.containsSym] using h)
    (fun h => by simpa [SymVal.containsSym] using h)
    (fun hm hp => by simpa [SymVal.containsSym] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSym] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSym] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSym] using cb_list_any_mk hm hp)
    (by simp [SymVal.containsSym]) C h

private theorem cb_plug_containsSymB_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {σ : SymId} (h : (C.plug (.bot ty_bot)).containsSymB σ = true) :
    (C.plug v_old).containsSymB σ = true :=
  cb_plug_ind_sub (fun v => v.containsSymB σ = true)
    (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
    (fun h => by simpa [SymVal.containsSymB] using h)
    (fun h => cb_list_any_true (by simpa [SymVal.containsSymB] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSymB] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSymB] using h))
    (fun h => cb_list_any_true (by simpa [SymVal.containsSymB] using h))
    (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
    (fun h => by simpa [SymVal.containsSymB] using h)
    (fun hm hp => by simpa [SymVal.containsSymB] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSymB] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSymB] using cb_list_any_mk hm hp)
    (fun hm hp => by simpa [SymVal.containsSymB] using cb_list_any_mk hm hp)
    (by simp [SymVal.containsSymB]) C h

private theorem cb_plug_symValContainsSymTy_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {σ : SymId} {τ' : SymTy} (h : symValContainsSymTy σ τ' (C.plug (.bot ty_bot))) :
    symValContainsSymTy σ τ' (C.plug v_old) :=
  cb_plug_ind_sub (symValContainsSymTy σ τ')
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
    (fun h => by cases h) C h

private theorem cb_plug_symValContainsSymBTy_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {σ : SymId} {τ' : SymTy} (h : symValContainsSymBTy σ τ' (C.plug (.bot ty_bot))) :
    symValContainsSymBTy σ τ' (C.plug v_old) :=
  cb_plug_ind_sub (symValContainsSymBTy σ τ')
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
    (fun h => by cases h) C h

private theorem cb_plug_symValContainsBorrowShrTy_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} {ty_b : SymTy} (h : symValContainsBorrowShrTy ℓ ty_b (C.plug (.bot ty_bot))) :
    symValContainsBorrowShrTy ℓ ty_b (C.plug v_old) :=
  cb_plug_ind_sub (symValContainsBorrowShrTy ℓ ty_b)
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
    (fun h => by cases h) C h

private theorem cb_plug_symValContainsBorrowResTy_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} {ty_b : SymTy} (h : symValContainsBorrowResTy ℓ ty_b (C.plug (.bot ty_bot))) :
    symValContainsBorrowResTy ℓ ty_b (C.plug v_old) :=
  cb_plug_ind_sub (symValContainsBorrowResTy ℓ ty_b)
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
    (fun h => by cases h) C h

private theorem cb_plug_symValHasLoanMutAt_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} {ty' : SymTy} (h : SymValHasLoanMutAt ℓ ty' (C.plug (.bot ty_bot))) :
    SymValHasLoanMutAt ℓ ty' (C.plug v_old) :=
  cb_plug_ind_sub (SymValHasLoanMutAt ℓ ty')
    (fun h => by cases h with | box h' => exact h')
    (fun h => by cases h with | borrowMut h' => exact h')
    (fun h => by cases h with | loanShr h' => exact h')
    (fun h => by cases h with | tuple hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | variant hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | array hm h' => exact ⟨_, hm, h'⟩)
    (fun h => by cases h with | slice hm h' => exact ⟨_, hm, h'⟩)
    .box (fun h => .borrowMut h) (fun h => .loanShr h) .tuple .variant .array .slice
    (fun h => by cases h) C h

private theorem cb_plug_symValContainsBorrowShrLeaf_sub {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} (h : symValContainsBorrowShrLeaf ℓ (C.plug (.bot ty_bot))) :
    symValContainsBorrowShrLeaf ℓ (C.plug v_old) := by
  rw [symValContainsBorrowShrLeaf_iff_exists_ty] at h ⊢
  obtain ⟨ty_b, h'⟩ := h
  exact ⟨ty_b, cb_plug_symValContainsBorrowShrTy_sub h'⟩

private theorem cb_plug_symValContainsBorrowShrTy_fwd_of_ne {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} {ty_b : SymTy} (hno : ¬ symValContainsBorrowShrLeaf ℓ v_old)
    (h : symValContainsBorrowShrTy ℓ ty_b (C.plug v_old)) :
    symValContainsBorrowShrTy ℓ ty_b (C.plug (.bot ty_bot)) := by
  induction C with
  | hole =>
    exact absurd (symValContainsBorrowShrLeaf_iff_exists_ty.mpr ⟨ty_b, h⟩) hno
  | box _ ih => cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple _ _ _ ih =>
    cases h with
    | tuple hm h' =>
      rcases List.mem_append.mp hm with hp | hrest
      · exact .tuple (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hrest with rfl | hq
        · exact .tuple (by simp) (ih h')
        · exact .tuple (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) h'
  | variant _ _ _ _ _ _ ih =>
    cases h with
    | variant hm h' =>
      rcases List.mem_append.mp hm with hp | hrest
      · exact .variant (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hrest with rfl | hq
        · exact .variant (by simp) (ih h')
        · exact .variant (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) h'
  | array _ _ _ _ ih =>
    cases h with
    | array hm h' =>
      rcases List.mem_append.mp hm with hp | hrest
      · exact .array (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hrest with rfl | hq
        · exact .array (by simp) (ih h')
        · exact .array (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) h'
  | slice _ _ _ _ ih =>
    cases h with
    | slice hm h' =>
      rcases List.mem_append.mp hm with hp | hrest
      · exact .slice (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hrest with rfl | hq
        · exact .slice (by simp) (ih h')
        · exact .slice (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) h'

theorem cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne {C : SymValCtx} {v_old : SymVal} {ty_bot : SymTy}
    {ℓ : LLBC.Loan} (hno : ¬ symValContainsBorrowShrLeaf ℓ v_old)
    (h : symValContainsBorrowShrLeaf ℓ (C.plug v_old)) :
    symValContainsBorrowShrLeaf ℓ (C.plug (.bot ty_bot)) := by
  rw [symValContainsBorrowShrLeaf_iff_exists_ty] at h ⊢
  obtain ⟨ty_b, h'⟩ := h
  exact ⟨ty_b, cb_plug_symValContainsBorrowShrTy_fwd_of_ne hno h'⟩

private theorem cb_write?_slot2_sub
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (P : SymVal → Prop) (hplug : ∀ C : SymValCtx, P (C.plug (.bot ty_bot)) → P (C.plug v_old)) :
    ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω'.getAnon? u' = some vu ∧ P vu)) →
    ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω.getAnon? u' = some vu ∧ P vu)) := by
  intro h
  rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · rcases h with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; exact Or.inl ⟨y, _, hx, hplug _ hvy⟩
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
    · exact Or.inr ⟨u', vu, hu', hvu⟩
  · rcases h with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩
    · exact Or.inl ⟨y, vy, hy, hvy⟩
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
        subst hu'; exact Or.inr ⟨u', _, hu, hplug _ hvu⟩
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact Or.inr ⟨u', vu, hu', hvu⟩

private theorem cb_write?_slot3_sub
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (P : SymVal → Prop) (Q : RegionAbs → Prop)
    (hplug : ∀ C : SymValCtx, P (C.plug (.bot ty_bot)) → P (C.plug v_old)) :
    ((∃ y vy, Ω'.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω'.getAnon? u' = some vu ∧ P vu) ∨
     (∃ A ∈ Ω'.abs, Q A)) →
    ((∃ y vy, Ω.getLocal? y = some (.live vy) ∧ P vy) ∨
     (∃ u' vu, Ω.getAnon? u' = some vu ∧ P vu) ∨
     (∃ A ∈ Ω.abs, Q A)) := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  rintro (h1 | h2 | ⟨A, hA, hAc⟩)
  · exact (cb_write?_slot2_sub hlook hupd P hplug (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
  · exact (cb_write?_slot2_sub hlook hupd P hplug (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr ⟨A, habs ▸ hA, hAc⟩)

/-- Pure backwards monotonicity & loan/symbol subset facts across `h_bor.write? Ω (.bot ty_bot) = some Ω'`. -/
theorem cb_endShrBorHole_write_bot_sub
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hv_nol : ∀ ℓ, v_old.containsLoanShr ℓ = false) :
    Ω'.abs = Ω.abs ∧
    Ω'.staticLoans = Ω.staticLoans ∧
    (∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms) ∧
    (∀ σ τ', SymStateContainsEnvSymTy Ω' σ τ' → SymStateContainsEnvSymTy Ω σ τ') ∧
    (∀ σ τ', SymStateContainsEnvSymBTy Ω' σ τ' → SymStateContainsEnvSymBTy Ω σ τ') ∧
    (∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) ∧
    (∀ ℓ ∈ Ω'.allLoans, ℓ ∈ Ω.allLoans) ∧
    (∀ ℓ, Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ) ∧
    (∀ ℓ, Ω'.containsBorrowShrRes ℓ → Ω.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → SymHoleHostedLoanShr Ω ℓ) ∧
    (∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ) ∧
    (∀ ℓ ty', hasLoanMutAt Ω' ℓ ty' → hasLoanMutAt Ω ℓ ty') ∧
    (∀ σ r τ', SymStateProjTyAt Ω' σ r τ' → SymStateProjTyAt Ω σ r τ') := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  refine ⟨habs, hstat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [mem_allSyms_iff_containsSym] at hs ⊢
    exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_containsSym_sub) hs
  · intro σ τ' hst; exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_symValContainsSymTy_sub) hst
  · intro σ τ' hst; exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_symValContainsSymBTy_sub) hst
  · intro σ hs; exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_containsSymB_sub) hs
  · intro ℓ hℓ; rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h1 | h2 | hst | ⟨A, hA, ha⟩
    · exact (cb_write?_slot2_sub hlook hupd _ (fun _ => cb_plug_containsLoan_sub) (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact (cb_write?_slot2_sub hlook hupd _ (fun _ => cb_plug_containsLoan_sub) (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
    · dsimp only [SymState.getStaticLoan?] at hst ⊢; rw [hstat] at hst; exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs ▸ hA, ha⟩))
  · intro ℓ hℓ
    rcases hℓ with h1 | h2 | hst | ⟨A, hA, ha⟩
    · exact (cb_write?_slot2_sub hlook hupd _ (fun _ => cb_plug_containsLoanShr_sub (hv_nol ℓ)) (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact (cb_write?_slot2_sub hlook hupd _ (fun _ => cb_plug_containsLoanShr_sub (hv_nol ℓ)) (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl)
    · dsimp only [SymState.getStaticLoan?] at hst ⊢; rw [hstat] at hst; exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, habs ▸ hA, ha⟩))
  · intro ℓ hℓ; exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_containsBorrowShrRes_sub) hℓ
  · intro ℓ ⟨sh, snap, hr⟩
    rcases cntWrite?_root_replace hlook hupd with
      ⟨x, _, _, hx, heq, rfl⟩ | ⟨u, _, _, hu, heq, rfl⟩
    · cases sh with
      | localHole y C₁ =>
        by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          have hcs : (h_bor.ctx.plug (.bot ty_bot)).containsLoanShr ℓ = true := by
            rw [hr]; exact (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
              (Or.inr (by simp [shrLoansInVal])))
          exact cb_symHoleHostedLoanShr_of_local hx (heq ▸ cb_plug_containsLoanShr_sub (hv_nol ℓ) hcs)
        · exact ⟨.localHole y C₁, snap, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr⟩
      | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, snap, hr⟩
    · cases sh with
      | localHole y C₁ => exact ⟨.localHole y C₁, snap, hr⟩
      | anonHole u₁ C₁ =>
        by_cases huu : u₁ = u
        · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
          rw [SymValCtx.extract?_eq_some_iff] at hr
          have hcs : (h_bor.ctx.plug (.bot ty_bot)).containsLoanShr ℓ = true := by
            rw [hr]; exact (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
              (Or.inr (by simp [shrLoansInVal])))
          exact cb_symHoleHostedLoanShr_of_anon hu (heq ▸ cb_plug_containsLoanShr_sub (hv_nol ℓ) hcs)
        · exact ⟨.anonHole u₁ C₁, snap, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr⟩
  · intro ℓ ⟨A, hA, sn, he⟩; exact ⟨A, habs ▸ hA, sn, he⟩
  · intro ℓ ty' hm; exact cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_symValHasLoanMutAt_sub) hm
  · intro σ r τ' hp
    rcases hp with ⟨A, hA, e, he, hm⟩ | ⟨hb, hreg⟩
    · exact Or.inl ⟨A, habs ▸ hA, e, he, hm⟩
    · exact Or.inr ⟨cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_symValContainsSymBTy_sub) hb, hreg⟩

/-- Preserve `findLoanShr?` snapshot lookup across any `SymHole.write?` replacing a `containsLoanShr ℓ = false`
    subvalue outside `.loanShr` (`h.insideLoanShr = false`) with another `containsLoanShr ℓ = false` subvalue. -/
theorem cb_findLoanShr_preserves_snap_of_noLoans_write
    {Ω₁ Ω₂ : SymState} {h : SymHole} {v_old v_new : SymVal}
    (hns : h.insideLoanShr = false)
    (hread : h.read? Ω₁ = some v_old)
    (holdL : v_old.hasLoans = false)
    (hnewL : v_new.hasLoans = false)
    (hwrite : h.write? Ω₁ v_new = some Ω₂) :
    ∀ ℓ t₁ snap,
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap) := by
  have find_none : ∀ (ℓ : LLBC.Loan) {v : SymVal}, v.containsLoanShr ℓ = false →
      findLoanShrInVal? ℓ v = none := by
    intro ℓ v hv
    induction v using SymVal.ind with
    | loanShr ℓ' snap ih =>
      simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
      rw [findLoanShrInVal?.eq_def]
      simp [beq_false_of_ne hv.1.symm, ih hv.2]
    | borrowMut _ inner ih | box inner ih =>
      rw [findLoanShrInVal?.eq_def]; simp [ih (by simpa [SymVal.containsLoanShr] using hv)]
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoanShr, List.any_eq_false] at hv
      have hlist : ∀ gs : List SymVal,
          (∀ g ∈ gs, findLoanShrInVal? ℓ g = none) → findLoanShrInList? ℓ gs = none := by
        intro gs hgs; induction gs with
        | nil => rw [findLoanShrInList?.eq_def]
        | cons g gs ihg =>
          rw [findLoanShrInList?.eq_def]
          simp [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz))]
      have hnone := hlist fs fun f hf =>
        ih f hf (Bool.eq_false_iff.mpr fun ht => hv ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht))
      rw [findLoanShrInVal?.eq_def]; simp [hnone]
    | _ => rw [findLoanShrInVal?.eq_def]
  have find_plug_list : ∀ (ℓ : LLBC.Loan) (pre post : List SymVal) {a₁ a₂ : SymVal},
      ((findLoanShrInVal? ℓ a₁ = none ∧ findLoanShrInVal? ℓ a₂ = none) ∨
       ∃ C₁ C₂ snap,
         findLoanShrInVal? ℓ a₁ = some C₁ ∧ findLoanShrInVal? ℓ a₂ = some C₂ ∧
         C₁.extract? a₁ = some (.loanShr ℓ snap) ∧ C₂.extract? a₂ = some (.loanShr ℓ snap)) →
      ((findLoanShrInList? ℓ (pre ++ a₁ :: post) = none ∧ findLoanShrInList? ℓ (pre ++ a₂ :: post) = none) ∨
       ∃ p₁ p₂ C₁ C₂ q₁ q₂ snap,
         findLoanShrInList? ℓ (pre ++ a₁ :: post) = some (p₁, C₁, q₁) ∧
         findLoanShrInList? ℓ (pre ++ a₂ :: post) = some (p₂, C₂, q₂) ∧
         (∃ mid₁, pre ++ a₁ :: post = p₁ ++ mid₁ :: q₁ ∧ C₁.extract? mid₁ = some (.loanShr ℓ snap)) ∧
         (∃ mid₂, pre ++ a₂ :: post = p₂ ++ mid₂ :: q₂ ∧ C₂.extract? mid₂ = some (.loanShr ℓ snap))) := by
    intro ℓ pre post a₁ a₂ hmid
    induction pre with
    | nil =>
      simp only [List.nil_append, findLoanShrInList?]
      rcases hmid with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · simp only [hn1, hn2]
        cases hpost : findLoanShrInList? ℓ post with
        | none => exact Or.inl ⟨rfl, rfl⟩
        | some triple =>
          rcases triple with ⟨p₀, C₀, q₀⟩
          obtain ⟨mid₀, snap₀, hsp, hex₀⟩ := findLoanShrInList?_sound ℓ post p₀ C₀ q₀ hpost
          exact Or.inr ⟨a₁ :: p₀, a₂ :: p₀, C₀, C₀, q₀, q₀, snap₀, rfl, rfl,
            ⟨mid₀, by simp [hsp], hex₀⟩, ⟨mid₀, by simp [hsp], hex₀⟩⟩
      · simp only [hs1, hs2]
        exact Or.inr ⟨[], [], C₁, C₂, post, post, snap, rfl, rfl, ⟨a₁, rfl, he1⟩, ⟨a₂, rfl, he2⟩⟩
    | cons x xs ih =>
      simp only [List.cons_append, findLoanShrInList?]
      cases hx : findLoanShrInVal? ℓ x with
      | some Cx =>
        obtain ⟨snap, hex⟩ := findLoanShrInVal?_sound ℓ x Cx hx
        exact Or.inr ⟨[], [], Cx, Cx, xs ++ a₁ :: post, xs ++ a₂ :: post, snap, rfl, rfl, ⟨x, rfl, hex⟩, ⟨x, rfl, hex⟩⟩
      | none =>
        rcases ih with ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨mid₁, hsp1, he1⟩, ⟨mid₂, hsp2, he2⟩⟩
        · simp [hn1, hn2]
        · simp only [hs1, hs2, Option.map_some]
          exact Or.inr ⟨x :: p₁, x :: p₂, C₁, C₂, q₁, q₂, snap, rfl, rfl,
            ⟨mid₁, by simp [hsp1], he1⟩, ⟨mid₂, by simp [hsp2], he2⟩⟩
  have find_plug : ∀ (ℓ : LLBC.Loan) {m₁ m₂ : SymVal},
      m₁.containsLoanShr ℓ = false → m₂.containsLoanShr ℓ = false →
      ∀ (C : SymValCtx), C.insideLoanShr = false →
        ((findLoanShrInVal? ℓ (C.plug m₁) = none ∧ findLoanShrInVal? ℓ (C.plug m₂) = none) ∨
         ∃ C₁ C₂ snap,
           findLoanShrInVal? ℓ (C.plug m₁) = some C₁ ∧
           findLoanShrInVal? ℓ (C.plug m₂) = some C₂ ∧
           C₁.extract? (C.plug m₁) = some (.loanShr ℓ snap) ∧
           C₂.extract? (C.plug m₂) = some (.loanShr ℓ snap)) := by
    intro ℓ m₁ m₂ hm1 hm2 C hnsC
    induction C with
    | hole => exact Or.inl ⟨find_none ℓ hm1, find_none ℓ hm2⟩
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hnsC
    | box C_i ih =>
      rcases ih (by simpa [SymValCtx.insideLoanShr] using hnsC) with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.box C₁, .box C₂, snap,
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hs1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, SymValCtx.extract?, he1], by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
    | borrowMut ℓ' C_i ih =>
      rcases ih (by simpa [SymValCtx.insideLoanShr] using hnsC) with ⟨hn1, hn2⟩ | ⟨C₁, C₂, snap, hs1, hs2, he1, he2⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.borrowMut ℓ' C₁, .borrowMut ℓ' C₂, snap,
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hs1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, SymValCtx.extract?, he1], by simp [SymValCtx.plug, SymValCtx.extract?, he2]⟩
    | tuple pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hn1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.tuple p₁ C₁ q₁, .tuple p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | variant tid vid disc pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.variant tid vid disc p₁ C₁ q₁, .variant tid vid disc p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | array et pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.array et p₁ C₁ q₁, .array et p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
    | slice et pre C_i post ih =>
      rcases find_plug_list ℓ pre post (ih (by simpa [SymValCtx.insideLoanShr] using hnsC)) with
        ⟨hn1, hn2⟩ | ⟨p₁, p₂, C₁, C₂, q₁, q₂, snap, hs1, hs2, ⟨_, hsp1, he1⟩, ⟨_, hsp2, he2⟩⟩
      · exact Or.inl ⟨by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn1],
          by rw [SymValCtx.plug, findLoanShrInVal?.eq_def]; simp [hn2]⟩
      · exact Or.inr ⟨.slice et p₁ C₁ q₁, .slice et p₂ C₂ q₂, snap,
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs1],
          by dsimp only [SymValCtx.plug]; rw [findLoanShrInVal?.eq_def]; simp [hs2],
          by simp [SymValCtx.plug, hsp1, SymValCtx.extract?, he1],
          by simp [SymValCtx.plug, hsp2, SymValCtx.extract?, he2]⟩
  have keys_eq : ∀ {α β₁ β₂ : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (m₁ : Std.ExtTreeMap α β₁ cmp) (m₂ : Std.ExtTreeMap α β₂ cmp),
      (∀ k : α, m₁[k]?.isSome = m₂[k]?.isSome) →
      m₁.toList.map Prod.fst = m₂.toList.map Prod.fst := by
    intro α β₁ β₂ cmp _ _ m₁ m₂ hdom
    have hp₁ : (m₁.toList.map Prod.fst).Pairwise (fun a b => cmp a b = .lt) :=
      List.pairwise_map.mpr m₁.ordered_keys_toList
    have hp₂ : (m₂.toList.map Prod.fst).Pairwise (fun a b => cmp a b = .lt) :=
      List.pairwise_map.mpr m₂.ordered_keys_toList
    have hmem : ∀ k : α, k ∈ m₁.toList.map Prod.fst ↔ k ∈ m₂.toList.map Prod.fst := fun k => by
      simp only [List.mem_map, Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      constructor <;> rintro ⟨v, b, hv, rfl⟩
      · have hs : m₂[v]?.isSome = true := (hdom v).symm.trans (by simp [hv])
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs; exact ⟨v, b', hb', rfl⟩
      · have hs : m₁[v]?.isSome = true := (hdom v).trans (by simp [hv])
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp hs; exact ⟨v, b', hb', rfl⟩
    have hlt_irrefl : ∀ a, ¬ (cmp a a = .lt) := fun a ha => by
      rw [Std.ReflCmp.compare_self (cmp := cmp) (a := a)] at ha; cases ha
    have hlt_asymm : ∀ a b, cmp a b = .lt → ¬ (cmp b a = .lt) := fun a b hab hba =>
      hlt_irrefl a (Std.TransCmp.lt_trans hab hba)
    clear hdom
    revert hp₂
    generalize m₁.toList.map Prod.fst = l₁ at hp₁ hmem ⊢
    generalize m₂.toList.map Prod.fst = l₂ at hmem ⊢
    intro hp₂
    induction l₁ generalizing l₂ with
    | nil => cases l₂ with | nil => rfl | cons y _ => exact False.elim (List.not_mem_nil ((hmem y).mpr (.head _)))
    | cons x xs ih =>
      cases l₂ with | nil => exact False.elim (List.not_mem_nil ((hmem x).mp (.head _))) | cons y ys =>
        rw [List.pairwise_cons] at hp₁ hp₂
        have hxy : x = y := by
          rcases List.mem_cons.mp ((hmem x).mp (.head _)) with h0 | hx_ys
          · exact h0
          · rcases List.mem_cons.mp ((hmem y).mpr (.head _)) with h0 | hy_xs
            · exact h0.symm
            · exact False.elim (hlt_asymm x y (hp₁.1 y hy_xs) (hp₂.1 x hx_ys))
        subst hxy; congr 1
        refine ih hp₁.2 ys (fun z => ⟨fun hz => ?_, fun hz => ?_⟩) hp₂.2
        · rcases List.mem_cons.mp ((hmem z).mp (.tail _ hz)) with rfl | h0
          · exact False.elim (hlt_irrefl z (hp₁.1 z hz))
          · exact h0
        · rcases List.mem_cons.mp ((hmem z).mpr (.tail _ hz)) with rfl | h0
          · exact False.elim (hlt_irrefl z (hp₂.1 z hz))
          · exact h0
  have map_fst : ∀ {α β γ : Type} (xs : List (α × β)) (g : α → Option γ),
      xs.findSome? (fun (a, _) => g a) = (xs.map Prod.fst).findSome? g := by
    intro α β γ xs g; induction xs with | nil => rfl | cons p xs ih => simp [List.findSome?_cons, ih]
  have findSome?_mem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β},
      xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
    intro α β xs f b hs; induction xs with
    | nil => simp at hs
    | cons a rest ih =>
      simp only [List.findSome?_cons] at hs
      cases hfa : f a with
      | some y => rw [hfa] at hs; injection hs with hy; subst hy; exact ⟨a, .head _, hfa⟩
      | none => rw [hfa] at hs; obtain ⟨a', ha', hfa'⟩ := ih hs; exact ⟨a', .tail _ ha', hfa'⟩
  have treeMap_step : ∀ {κ β : Type} [DecidableEq κ] {cmp : κ → κ → Ordering}
      [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
      (ℓ : LLBC.Loan) {Ω_a Ω_b : SymState} (m₁ m₂ : Std.ExtTreeMap κ β cmp)
      (val? : β → Option SymVal) (mkHole : κ → SymValCtx → SymHole)
      (k₀ : κ) (C : SymValCtx) (v_a v_b : SymVal),
      v_a.containsLoanShr ℓ = false → v_b.containsLoanShr ℓ = false → C.insideLoanShr = false →
      (∀ k : κ, m₁[k]?.isSome = m₂[k]?.isSome) →
      (m₁[k₀]? >>= val?) = some (C.plug v_a) →
      (m₂[k₀]? >>= val?) = some (C.plug v_b) →
      (∀ k ≠ k₀, m₂[k]? = m₁[k]?) →
      (∀ k Ck sn, (m₁[k]? >>= val?) = some (Ck.plug (.loanShr ℓ sn)) →
        (SymReadTarget.symHole (mkHole k Ck)).read? Ω_a = some (.loanShr ℓ sn)) →
      (∀ k Ck sn, (m₂[k]? >>= val?) = some (Ck.plug (.loanShr ℓ sn)) →
        (SymReadTarget.symHole (mkHole k Ck)).read? Ω_b = some (.loanShr ℓ sn)) →
      let g₁ : κ → Option SymReadTarget := fun k =>
        (m₁[k]? >>= val?).bind fun v' => (findLoanShrInVal? ℓ v').map fun Ck => .symHole (mkHole k Ck)
      let g₂ : κ → Option SymReadTarget := fun k =>
        (m₂[k]? >>= val?).bind fun v' => (findLoanShrInVal? ℓ v').map fun Ck => .symHole (mkHole k Ck)
      (m₁.toList.findSome? (fun (k, _) => g₁ k) = none ∧ m₂.toList.findSome? (fun (k, _) => g₂ k) = none) ∨
      ∃ b₁ b₂ sn, m₁.toList.findSome? (fun (k, _) => g₁ k) = some b₁ ∧
        m₂.toList.findSome? (fun (k, _) => g₂ k) = some b₂ ∧
        b₁.isHoleTarget = true ∧ b₂.isHoleTarget = true ∧
        b₁.read? Ω_a = some (.loanShr ℓ sn) ∧ b₂.read? Ω_b = some (.loanShr ℓ sn) := by
    intro κ β _ cmp _ _ ℓ Ω_a Ω_b m₁ m₂ val? mkHole k₀ C v_a v_b ha hb hnsC hdom hk₀ hk₀' hne hr1 hr2
    intro g₁ g₂
    have hm₁ : m₁.toList.findSome? (fun (k, _) => g₁ k) = (m₁.toList.map Prod.fst).findSome? g₁ :=
      map_fst m₁.toList g₁
    have hm₂ : m₂.toList.findSome? (fun (k, _) => g₂ k) = (m₂.toList.map Prod.fst).findSome? g₂ :=
      map_fst m₂.toList g₂
    rw [hm₁, hm₂, keys_eq m₁ m₂ hdom]
    generalize m₂.toList.map Prod.fst = ks
    induction ks with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons k ks ih =>
      simp only [List.findSome?_cons]
      by_cases hk : k = k₀
      · subst hk; simp only [g₁, g₂, hk₀, hk₀', Option.bind_some]
        rcases find_plug ℓ ha hb C hnsC with ⟨hn1, hn2⟩ | ⟨C₁, C₂, sn, hs1, hs2, he1, he2⟩
        · simp only [hn1, hn2, Option.map_none]; exact ih
        · simp only [hs1, hs2, Option.map_some]
          refine Or.inr ⟨.symHole (mkHole k C₁), .symHole (mkHole k C₂), sn, rfl, rfl, rfl, rfl,
            hr1 k C₁ sn ?_, hr2 k C₂ sn ?_⟩
          · rw [hk₀, SymValCtx.extract?_eq_some_iff.mp he1]
          · rw [hk₀', SymValCtx.extract?_eq_some_iff.mp he2]
      · simp only [g₁, g₂, hne k hk]
        cases hmk : (m₁[k]? >>= val?) with
        | none => simp only [Option.bind_none]; exact ih
        | some vk =>
          cases hfk : findLoanShrInVal? ℓ vk with
          | none => simp only [hfk, Option.bind_some, Option.map_none]; exact ih
          | some Ck =>
            obtain ⟨sn, hex⟩ := findLoanShrInVal?_sound ℓ vk Ck hfk
            simp only [hfk, Option.bind_some, Option.map_some]
            have hpl := hmk.trans (congrArg some (SymValCtx.extract?_eq_some_iff.mp hex))
            exact Or.inr ⟨.symHole (mkHole k Ck), .symHole (mkHole k Ck), sn, rfl, rfl, rfl, rfl,
              hr1 k Ck sn hpl, hr2 k Ck sn (by rw [hne k hk]; exact hpl)⟩
  intro ℓ t₁ snap hf₁ ht₁ hr₁
  have hold_s : v_old.containsLoanShr ℓ = false := os_containsLoanShr_imp_hasLoans_false holdL ℓ
  have hnew_s : v_new.containsLoanShr ℓ = false := os_containsLoanShr_imp_hasLoans_false hnewL ℓ
  have hbind_loc : ∀ (m : Std.ExtTreeMap LocalId LocalSlot compare) (y : LocalId),
      ((m[y]? >>= fun | .dead _ => none | .live v => some v).bind
        fun v' => (findLoanShrInVal? ℓ v').map fun Cy => SymReadTarget.symHole (.localHole y Cy)) =
      match m[y]? with
      | some (.live v') => (findLoanShrInVal? ℓ v').map fun Cy => SymReadTarget.symHole (.localHole y Cy)
      | _ => none := fun m y => by
    cases h0 : m[y]? with
    | none => rfl
    | some sl => cases sl <;> rfl
  have hbind_an : ∀ (m : Std.ExtTreeMap LLBC.Unnamed SymVal compare) (w : LLBC.Unnamed),
      ((m[w]? >>= some).bind fun v' => (findLoanShrInVal? ℓ v').map fun Cw => SymReadTarget.symHole (.anonHole w Cw)) =
      match m[w]? with
      | some v' => (findLoanShrInVal? ℓ v').map fun Cw => SymReadTarget.symHole (.anonHole w Cw)
      | none => none := fun m w => by
    cases h0 : m[w]? <;> rfl
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hx : Ω₁.getLocal? x <;> simp [hx] at hread hwrite
    rename_i s; cases s <;> simp at hread hwrite
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    obtain ⟨_, hwr⟩ := hwrite; subst hwr
    have hstep := treeMap_step ℓ (Ω_a := Ω₁) (Ω_b := Ω₁.setLocal x (.live (C.plug v_new)))
      Ω₁.locals (Ω₁.setLocal x (.live (C.plug v_new))).locals
      (fun | .dead _ => none | .live v => some v) SymHole.localHole x C v_old v_new hold_s hnew_s
      (by dsimp only [SymHole.insideLoanShr, SymHole.ctx] at hns; exact hns)
      (fun y => by
        by_cases hy : y = x
        · subst hy
          change (Ω₁.getLocal? y).isSome = ((Ω₁.setLocal y (.live (C.plug v_new))).getLocal? y).isSome
          rw [hx, SymState.getLocal?_setLocal_self]; rfl
        · change (Ω₁.getLocal? y).isSome = ((Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y).isSome
          rw [SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hy)])
      (by simp [show Ω₁.locals[x]? = some (.live (C.plug v_old)) from hx])
      (by change ((Ω₁.setLocal x (.live (C.plug v_new))).getLocal? x >>= _) = _; simp [SymState.getLocal?_setLocal_self])
      (fun y hy => by
        change (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y = Ω₁.getLocal? y
        exact SymState.getLocal?_setLocal_ne Ω₁ _ (Ne.symm hy))
      (fun y Cy sn hy => by
        cases hgy : Ω₁.getLocal? y <;> simp [show Ω₁.locals[y]? = Ω₁.getLocal? y from rfl, hgy] at hy
        rename_i sy; cases sy <;> simp at hy; simp [SymReadTarget.read?, SymHole.read?, hgy, hy])
      (fun y Cy sn hy => by
        have hgy' : (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? =
            (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y := rfl
        cases hgy : (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y <;> simp [hgy', hgy] at hy
        rename_i sy; cases sy <;> simp at hy; simp [SymReadTarget.read?, SymHole.read?, hgy, hy])
    unfold findLoanShr? at hf₁ ⊢
    rcases hstep with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
    · split at hf₁
      · rename_i t heq
        have hc : (Ω₁.locals.toList.findSome? fun (k, _) => (Ω₁.locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
            fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = some t := by
          rw [← heq]; congr 1; funext ⟨y, _⟩; dsimp only
          cases hy : Ω₁.getLocal? y with
          | none => simp [show Ω₁.locals[y]? = none from hy]
          | some sl => cases sl <;> simp [show Ω₁.locals[y]? = some _ from hy]
        rw [hn1] at hc; cases hc
      · have hnot_loc : ∀ y Cy, t₁ ≠ .symHole (.localHole y Cy) := fun y Cy heq => by
          subst heq; split at hf₁
          · rename_i han; obtain ⟨⟨u, _⟩, _, hfu⟩ := findSome?_mem han
            cases hgu : Ω₁.getAnon? u <;> simp [hgu] at hfu; rcases hfu with ⟨_, _, hEq⟩
            injection hf₁ with ht; rw [← hEq] at ht; cases ht
          · split at hf₁
            · rename_i hab; obtain ⟨A, _, hfA⟩ := findSome?_mem hab
              cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA; rcases hfA with ⟨_, _, _, hEq⟩
              injection hf₁ with ht; rw [← hEq] at ht; cases ht
            · simp only [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
        have hr₂ : t₁.read? (Ω₁.setLocal x (.live (C.plug v_new))) = some (.loanShr ℓ snap) := by
          cases t₁ with
          | symHole sh => cases sh with | localHole y Cy => exact absurd rfl (hnot_loc y Cy) | anonHole _ _ => exact hr₁
          | absHole _ _ _ => exact hr₁ | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
        refine ⟨t₁, ?_, ht₁, hr₂⟩
        split
        · rename_i t heq
          have hc : ((Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? fun (k, _) =>
              ((Ω₁.setLocal x (.live (C.plug v_new))).locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
                fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = some t := by
            rw [← heq]; congr 1; funext ⟨y, _⟩; dsimp only
            cases hy : (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y with
            | none => simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = none from hy]
            | some sl => cases sl <;> simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = some _ from hy]
          rw [hn2] at hc; cases hc
        · exact hf₁
    · split at hf₁
      · rename_i t heq
        have hc : (Ω₁.locals.toList.findSome? fun (k, _) => (Ω₁.locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
            fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = some t := by
          rw [← heq]; congr 1; funext ⟨y, _⟩; dsimp only
          cases hy : Ω₁.getLocal? y with
          | none => simp [show Ω₁.locals[y]? = none from hy]
          | some sl => cases sl <;> simp [show Ω₁.locals[y]? = some _ from hy]
        rw [hs1] at hc; injection hc with hbt; subst hbt
        injection hf₁ with hb; subst hb
        rw [hr₁] at hrb1; injection hrb1 with hsn; injection hsn with _ hsn; subst hsn
        refine ⟨b₂, ?_, hb2, hrb2⟩
        split
        · rename_i t heq2
          have hc2 : ((Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? fun (k, _) =>
              ((Ω₁.setLocal x (.live (C.plug v_new))).locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
                fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = some t := by
            rw [← heq2]; congr 1; funext ⟨y, _⟩; dsimp only
            cases hy : (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y with
            | none => simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = none from hy]
            | some sl => cases sl <;> simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = some _ from hy]
          rw [hs2] at hc2; exact hc2.symm
        · rename_i heq2
          have hc2 : ((Ω₁.setLocal x (.live (C.plug v_new))).locals.toList.findSome? fun (k, _) =>
              ((Ω₁.setLocal x (.live (C.plug v_new))).locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
                fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = none := by
            rw [← heq2]; congr 1; funext ⟨y, _⟩; dsimp only
            cases hy : (Ω₁.setLocal x (.live (C.plug v_new))).getLocal? y with
            | none => simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = none from hy]
            | some sl => cases sl <;> simp [show (Ω₁.setLocal x (.live (C.plug v_new))).locals[y]? = some _ from hy]
          rw [hs2] at hc2; cases hc2
      · rename_i heq
        have hc : (Ω₁.locals.toList.findSome? fun (k, _) => (Ω₁.locals[k]? >>= fun | .dead _ => none | .live v => some v).bind
            fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.localHole k Ck)) = none := by
          rw [← heq]; congr 1; funext ⟨y, _⟩; dsimp only
          cases hy : Ω₁.getLocal? y with
          | none => simp [show Ω₁.locals[y]? = none from hy]
          | some sl => cases sl <;> simp [show Ω₁.locals[y]? = some _ from hy]
        rw [hs1] at hc; cases hc
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?] at hread hwrite
    cases hu : Ω₁.getAnon? u <;> simp [hu] at hread hwrite
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    obtain ⟨_, hwr⟩ := hwrite; subst hwr
    have hstep := treeMap_step ℓ (Ω_a := Ω₁) (Ω_b := Ω₁.setAnon u (C.plug v_new))
      Ω₁.anons (Ω₁.setAnon u (C.plug v_new)).anons some SymHole.anonHole u C v_old v_new hold_s hnew_s
      (by dsimp only [SymHole.insideLoanShr, SymHole.ctx] at hns; exact hns)
      (fun w => by
        by_cases hw : w = u
        · subst hw
          change (Ω₁.getAnon? w).isSome = ((Ω₁.setAnon w (C.plug v_new)).getAnon? w).isSome
          rw [hu, SymState.getAnon?_setAnon_self]; rfl
        · change (Ω₁.getAnon? w).isSome = ((Ω₁.setAnon u (C.plug v_new)).getAnon? w).isSome
          rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hw)])
      (by simp [show Ω₁.anons[u]? = some (C.plug v_old) from hu])
      (by change ((Ω₁.setAnon u (C.plug v_new)).getAnon? u >>= some) = _; simp [SymState.getAnon?_setAnon_self])
      (fun w hw => by
        change (Ω₁.setAnon u (C.plug v_new)).getAnon? w = Ω₁.getAnon? w
        exact SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hw))
      (fun w Cw sn hw => by
        cases hgw : Ω₁.getAnon? w <;> simp [show Ω₁.anons[w]? = Ω₁.getAnon? w from rfl, hgw] at hw
        simp [SymReadTarget.read?, SymHole.read?, hgw, hw])
      (fun w Cw sn hw => by
        have hgw' : (Ω₁.setAnon u (C.plug v_new)).anons[w]? = (Ω₁.setAnon u (C.plug v_new)).getAnon? w := rfl
        cases hgw : (Ω₁.setAnon u (C.plug v_new)).getAnon? w <;> simp [hgw', hgw] at hw
        simp [SymReadTarget.read?, SymHole.read?, hgw, hw])
    unfold findLoanShr? at hf₁ ⊢
    split at hf₁
    · rename_i t_loc heq_loc
      injection hf₁ with htl; subst htl
      obtain ⟨⟨x, _⟩, _, hfx⟩ := findSome?_mem heq_loc
      cases hgx : Ω₁.getLocal? x <;> simp [hgx] at hfx
      rename_i sx; cases sx <;> simp at hfx; rcases hfx with ⟨Cx, _, rfl⟩
      refine ⟨.symHole (.localHole x Cx), ?_, rfl, hr₁⟩
      split
      · rename_i t_loc' heq_loc'
        dsimp only [SymState.setAnon, SymState.getLocal?] at heq_loc heq_loc'
        rw [heq_loc] at heq_loc'; exact heq_loc'.symm
      · rename_i heq_loc'
        dsimp only [SymState.setAnon, SymState.getLocal?] at heq_loc heq_loc'
        rw [heq_loc] at heq_loc'; cases heq_loc'
    · rename_i heq_loc
      rcases hstep with ⟨hn1, hn2⟩ | ⟨b₁, b₂, sn, hs1, hs2, _, hb2, hrb1, hrb2⟩
      · split at hf₁
        · rename_i t heq
          have hc : (Ω₁.anons.toList.findSome? fun (k, _) => (Ω₁.anons[k]? >>= some).bind
              fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = some t := by
            rw [← heq]; congr 1; funext ⟨w, _⟩; dsimp only
            cases hw : Ω₁.getAnon? w with
            | none => simp [show Ω₁.anons[w]? = none from hw]
            | some v' => simp [show Ω₁.anons[w]? = some v' from hw]
          rw [hn1] at hc; cases hc
        · have hnot_an : ∀ w Cw, t₁ ≠ .symHole (.anonHole w Cw) := fun w Cw heq => by
            subst heq; split at hf₁
            · rename_i hab; obtain ⟨A, _, hfA⟩ := findSome?_mem hab
              cases hfa : Ω₁.findAbs? A.id <;> simp [hfa] at hfA; rcases hfA with ⟨_, _, _, hEq⟩
              injection hf₁ with ht; rw [← hEq] at ht; cases ht
            · simp only [Option.map_eq_some_iff] at hf₁; rcases hf₁ with ⟨_, _, hEq⟩; cases hEq
          have hr₂ : t₁.read? (Ω₁.setAnon u (C.plug v_new)) = some (.loanShr ℓ snap) := by
            cases t₁ with
            | symHole sh => cases sh with | localHole _ _ => exact hr₁ | anonHole w Cw => exact absurd rfl (hnot_an w Cw)
            | absHole _ _ _ => exact hr₁ | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₁
          refine ⟨t₁, ?_, ht₁, hr₂⟩
          split
          · rename_i t_loc' heq_loc'
            dsimp only [SymState.setAnon, SymState.getLocal?] at heq_loc heq_loc'
            change _ = none at heq_loc; change _ = some t_loc' at heq_loc'
            rw [heq_loc] at heq_loc'; cases heq_loc'
          · split
            · rename_i t heq
              have hc : ((Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? fun (k, _) =>
                  ((Ω₁.setAnon u (C.plug v_new)).anons[k]? >>= some).bind
                    fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = some t := by
                rw [← heq]; congr 1; funext ⟨w, _⟩; dsimp only
                cases hw : (Ω₁.setAnon u (C.plug v_new)).getAnon? w with
                | none => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = none from hw]
                | some v' => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = some v' from hw]
              rw [hn2] at hc; cases hc
            · exact hf₁
      · split at hf₁
        · rename_i t heq
          have hc : (Ω₁.anons.toList.findSome? fun (k, _) => (Ω₁.anons[k]? >>= some).bind
              fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = some t := by
            rw [← heq]; congr 1; funext ⟨w, _⟩; dsimp only
            cases hw : Ω₁.getAnon? w with
            | none => simp [show Ω₁.anons[w]? = none from hw]
            | some v' => simp [show Ω₁.anons[w]? = some v' from hw]
          rw [hs1] at hc; injection hc with hbt; subst hbt
          injection hf₁ with hb; subst hb
          rw [hr₁] at hrb1; injection hrb1 with hsn; injection hsn with _ hsn; subst hsn
          refine ⟨b₂, ?_, hb2, hrb2⟩
          split
          · rename_i t_loc' heq_loc'
            dsimp only [SymState.setAnon, SymState.getLocal?] at heq_loc heq_loc'
            change _ = none at heq_loc; change _ = some t_loc' at heq_loc'
            rw [heq_loc] at heq_loc'; cases heq_loc'
          · split
            · rename_i t heq2
              have hc2 : ((Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? fun (k, _) =>
                  ((Ω₁.setAnon u (C.plug v_new)).anons[k]? >>= some).bind
                    fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = some t := by
                rw [← heq2]; congr 1; funext ⟨w, _⟩; dsimp only
                cases hw : (Ω₁.setAnon u (C.plug v_new)).getAnon? w with
                | none => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = none from hw]
                | some v' => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = some v' from hw]
              rw [hs2] at hc2; exact hc2.symm
            · rename_i heq2
              have hc2 : ((Ω₁.setAnon u (C.plug v_new)).anons.toList.findSome? fun (k, _) =>
                  ((Ω₁.setAnon u (C.plug v_new)).anons[k]? >>= some).bind
                    fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = none := by
                rw [← heq2]; congr 1; funext ⟨w, _⟩; dsimp only
                cases hw : (Ω₁.setAnon u (C.plug v_new)).getAnon? w with
                | none => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = none from hw]
                | some v' => simp [show (Ω₁.setAnon u (C.plug v_new)).anons[w]? = some v' from hw]
              rw [hs2] at hc2; cases hc2
        · rename_i heq
          have hc : (Ω₁.anons.toList.findSome? fun (k, _) => (Ω₁.anons[k]? >>= some).bind
              fun v' => (findLoanShrInVal? ℓ v').map fun Ck => SymReadTarget.symHole (.anonHole k Ck)) = none := by
            rw [← heq]; congr 1; funext ⟨w, _⟩; dsimp only
            cases hw : Ω₁.getAnon? w with
            | none => simp [show Ω₁.anons[w]? = none from hw]
            | some v' => simp [show Ω₁.anons[w]? = some v' from hw]
          rw [hs1] at hc; cases hc

/-! ### 2.4 Preserving `EvalSymVal`, `SymEnvCoherence`, `InterpAbsDag`, `InterpAbsShrDagEager`, `RootShrShadowed`, & `BoxDerefPtrCoherence` -/

/-- General `EvalSymVal` transport whenever `findLoanShr?` snapshot lookup and dynamic static
    loans are preserved from `Ω₁` to `Ω₂`. -/
theorem cb_evalSymVal_congr_loanShr_pres
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx}
    (hshr : ∀ ℓ t₁ snap,
      findLoanShr? Ω₁ ℓ = some t₁ → t₁.isHoleTarget = true →
      t₁.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t₂, findLoanShr? Ω₂ ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧
        t₂.read? Ω₂ = some (.loanShr ℓ snap))
    (hstat : ∀ ℓ ty_s, (∀ gid entry, sglobSig gid = some entry → entry.loanId ≠ ℓ) →
      Ω₁.getStaticLoan? ℓ = some ty_s → Ω₂.getStaticLoan? ℓ = some ty_s)
    (hvals_stat : ∀ ℓ ty_s a, Γ₁.stat ℓ ty_s = some a → Γ₂.stat ℓ ty_s = some a)
    (hvals_sym : ∀ σ τ' a, Γ₁ σ τ' = some a → Γ₂ σ τ' = some a) :
    ∀ {opaqueAdts : List TypeDeclId} {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a := by
  intro opaqueAdts v τ a h
  exact EvalSymVal.rec
    (motive_1 := fun v τ a _ => EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ v τ a)
    (motive_2 := fun vs el as' _ => EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs el as')
    (motive_3 := fun vs τs tup _ => EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup)
    (fun b => .bool b) (fun uty n u hu => .uint uty n u hu) (fun ity n i hi => .sint ity n i hi)
    (fun c => .char c) (fun hfp heq => .fnDef hfp heq) (fun hty heq => .boxDerefPtr hty heq)
    (fun hg hty heq => .sym (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symB (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symSliceAsArray (hvals_sym _ _ _ hg) hty heq)
    (fun hg hty heq => .symBSliceAsArray (hvals_sym _ _ _ hg) hty heq)
    (fun _ ih => .box ih) (fun _ ih => .borrowMut ih)
    (fun hf ht hr _ ih =>
      let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr _ _ _ hf ht hr
      .borrowShrLocal hf₂ ht₂ hr₂ ih)
    (fun hf ht hr _ ih =>
      let ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr _ _ _ hf ht hr
      .borrowRes hf₂ ht₂ hr₂ ih)
    (fun hs hl hty heq => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq =>
      .borrowShrDynStatic (hstat _ _ hnot hs) hnot (hvals_stat _ _ _ hget) hty heq)
    (fun _ ih => .loanShr ih) (fun hty hlen _ ih => .array hty hlen ih)
    (fun hty _ ih => .slice hty ih) (fun hty _ ih => .arrayAsSlice hty ih)
    (fun hty hlen _ ih => .sliceAsArray hty hlen ih)
    (fun _ heq ha ih => .tuple ih heq ha) (fun _ heq ih => .pattern ih heq)
    (fun hfl _ hpk ih => .structAdt hfl ih hpk) (fun hfl _ hpk ih => .enumAdt hfl ih hpk)
    (fun elemTy => .nil elemTy) (fun _ _ ih1 ih2 => .cons ih1 ih2)
    .nil (fun _ ih => .single ih) (fun _ _ ih1 ih2 => .cons ih1 ih2) h

mutual
  /-- Transport `SymBInnerCoherent` across any `(Ω₁, vals₁) → (Ω₂, vals₂)` preserving `EvalSymVal`. -/
  theorem cb_symBInnerCoherent_congr_eval
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx}
      (heval : ∀ {v τ a},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ v τ a) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₁ vals₁ snap v_sym τ →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₂ vals₂ snap v_sym τ
    | .none, _, _, h => by rw [SymBInnerCoherent.eq_def] at h ⊢; trivial
    | .shr v_in _ sub _ _ _, v_sym, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢; dsimp only at h ⊢
      cases hτ : ovsStripPatternsCore τ <;> simp only [hτ] at h ⊢
      all_goals try trivial
      case ref ρ innerTy k =>
        cases k with
        | Mut => trivial
        | Shared =>
          rcases h with ⟨⟨a_in, hev⟩, hsub⟩
          exact ⟨⟨a_in, heval hev⟩, cb_symBInnerCoherent_congr_eval heval sub v_in innerTy hsub⟩
    | .fields ss, v_sym, τ, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢
      cases v_sym <;> cases hτ : ovsStripPatternsCore τ <;> simp only [hτ] at h ⊢ <;> try trivial
      case box.box inner innerTy =>
        cases hss : ss with
        | nil => simp only [hss] at h ⊢
        | cons s ss_tl =>
          cases htl : ss_tl with
          | nil =>
            simp only [hss, htl] at h ⊢
            exact cb_symBInnerCoherent_congr_eval heval s inner innerTy h
          | cons _ _ => simp only [hss, htl] at h ⊢
      case borrowMut.ref ℓ inner ρ innerTy k =>
        cases k <;> try trivial
        cases hss : ss with
        | nil => simp only [hss] at h ⊢
        | cons s ss_tl =>
          cases htl : ss_tl with
          | nil =>
            simp only [hss, htl] at h ⊢
            exact cb_symBInnerCoherent_congr_eval heval s inner innerTy h
          | cons _ _ => simp only [hss, htl] at h ⊢
      case tuple.tuple fs τs =>
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs τs h | exact h | contradiction
      case tuple.adt fs id rs ts cs trs =>
        cases hs : structFieldSymTys? krate id rs ts cs trs <;> simp only [hs] at h ⊢
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs _ h | exact h | contradiction
      case variant.adt tid vid disc fs tid' rs ts cs trs =>
        by_cases htid : (tid == tid') = true <;> simp only [htid, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hs : enumVariantFieldSymTys? krate tid vid disc rs ts cs trs <;> simp only [hs] at h ⊢
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs _ h | exact h | contradiction
      case array.array et fs el len =>
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs _ h | exact h | contradiction
      case slice.slice et fs el =>
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs _ h | exact h | contradiction
      case slice.array et fs el len =>
        (split at h <;> split) <;> first | exact cb_symBInnerCoherentList_congr_eval heval ss fs _ h | exact h | contradiction
  termination_by snap _ _ _ => sizeOf snap
  decreasing_by all_goals simp_wf; all_goals (try rw [hss, htl]); all_goals (try simp only [List.cons.sizeOf_spec]); all_goals omega

  theorem cb_symBInnerCoherentList_congr_eval
      {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd}
      {sglobSig : StaticGlobalSig Eff krate fd ctx}
      {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv ctx}
      (heval : ∀ {v τ a},
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ vals₁ v τ a →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ vals₂ v τ a) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (ts : List SymTy),
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₁ vals₁ ss fs ts →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₂ vals₂ ss fs ts
    | [], [], [], h => by rw [SymBInnerCoherentList.eq_def] at h ⊢; trivial
    | s :: ss, f :: fs, t :: ts, h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢
      exact ⟨cb_symBInnerCoherent_congr_eval heval s f t h.1,
        cb_symBInnerCoherentList_congr_eval heval ss fs ts h.2⟩
    | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢; trivial
  termination_by ss _ _ _ => sizeOf ss
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `withGhostStaticLoans` commutes cleanly with `SymHole.read?` and `SymHole.write?`. -/
private theorem cb_withGhostStaticLoans_write
    {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω') :
    h.read? (Ω.withGhostStaticLoans extShr) = some v_old ∧
      h.write? (Ω.withGhostStaticLoans extShr) w = some (Ω'.withGhostStaticLoans extShr) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymState.withGhostStaticLoans, SymState.getLocal?] at hr hw ⊢
    cases hx : Ω.locals[x]? <;> simp [hx] at hr hw
    rename_i sl; cases sl <;> simp at hr hw
    obtain ⟨_, rfl⟩ := hw
    simp [hr, SymState.setLocal]
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymState.withGhostStaticLoans, SymState.getAnon?] at hr hw ⊢
    cases hu : Ω.anons[u]? <;> simp [hu] at hr hw
    obtain ⟨_, rfl⟩ := hw
    simp [hr, SymState.setAnon]

private theorem cb_plug_extract?_loanShr_swap
    {v_old : SymVal} {ty_bot : SymTy} {ℓ : LLBC.Loan} {snap : SymVal}
    (_hno_old : v_old.containsLoanShr ℓ = false) :
    ∀ (C_b C₁ : SymValCtx), C_b.insideLoanShr = false →
      C₁.extract? (C_b.plug (.bot ty_bot)) = some (.loanShr ℓ snap) →
      ∃ C₀ : SymValCtx, C₀.extract? (C_b.plug v_old) = some (.loanShr ℓ snap) := by
  intro C_b
  induction C_b with
  | hole =>
    intro C₁ _ hex; cases C₁ <;> simp [SymValCtx.plug, SymValCtx.extract?] at hex
  | loanShr _ _ => intro _ hns _; simp [SymValCtx.insideLoanShr] at hns
  | box C_i ih =>
    intro C₁ hns hex; cases C₁ with
    | hole => simp [SymValCtx.plug, SymValCtx.extract?] at hex
    | box C₁' =>
      simp only [SymValCtx.plug, SymValCtx.extract?] at hex
      obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns) hex
      exact ⟨.box C₀, by simp [SymValCtx.plug, SymValCtx.extract?, hc]⟩
    | _ => simp [SymValCtx.plug, SymValCtx.extract?] at hex
  | borrowMut ℓ_b C_i ih =>
    intro C₁ hns hex; cases C₁ with
    | hole => simp [SymValCtx.plug, SymValCtx.extract?] at hex
    | borrowMut ℓ' C₁' =>
      simp only [SymValCtx.plug, SymValCtx.extract?] at hex
      split at hex <;> try contradiction
      obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns) hex
      exact ⟨.borrowMut ℓ_b C₀, by simp [SymValCtx.plug, SymValCtx.extract?, hc]⟩
    | _ => simp [SymValCtx.plug, SymValCtx.extract?] at hex
  | tuple pre C_i post ih =>
    intro C₁ hns hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C₁ with
    | hole => simp [SymValCtx.plug] at hex
    | tuple pre₁ C₁' post₁ =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at hex
      have hidx : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
          (pre₁ ++ C₁'.plug (.loanShr ℓ snap) :: post₁)[pre₁.length]? := congrArg (·[pre₁.length]?) hex
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
      rcases Nat.lt_trichotomy pre₁.length pre.length with hlt | heq | hgt
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? = pre[pre₁.length]? :=
          List.getElem?_append_left hlt
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.tuple pre_0 C₁' (post_0 ++ C_i.plug v_old :: post), by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug]⟩
      · rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
        injection hidx with heq_mid
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr heq_mid)
        rw [SymValCtx.extract?_eq_some_iff] at hc
        exact ⟨.tuple pre C₀ post, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hc]⟩
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
            post[pre₁.length - pre.length - 1]? := by
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)]
          cases hdiff : pre₁.length - pre.length with
          | zero => omega
          | succ k => simp
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.tuple (pre ++ C_i.plug v_old :: pre_0) C₁' post_0,
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, List.append_assoc]⟩
    | _ => simp [SymValCtx.plug] at hex
  | variant tid vid disc pre C_i post ih =>
    intro C₁ hns hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C₁ with
    | hole => simp [SymValCtx.plug] at hex
    | variant tid₁ vid₁ disc₁ pre₁ C₁' post₁ =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at hex
      have hidx : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
          (pre₁ ++ C₁'.plug (.loanShr ℓ snap) :: post₁)[pre₁.length]? := congrArg (·[pre₁.length]?) hex.2.2.2
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
      rcases Nat.lt_trichotomy pre₁.length pre.length with hlt | heq | hgt
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? = pre[pre₁.length]? :=
          List.getElem?_append_left hlt
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.variant tid vid disc pre_0 C₁' (post_0 ++ C_i.plug v_old :: post),
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug]⟩
      · rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
        injection hidx with heq_mid
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr heq_mid)
        rw [SymValCtx.extract?_eq_some_iff] at hc
        exact ⟨.variant tid vid disc pre C₀ post, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hc]⟩
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
            post[pre₁.length - pre.length - 1]? := by
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)]
          cases hdiff : pre₁.length - pre.length with
          | zero => omega
          | succ k => simp
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.variant tid vid disc (pre ++ C_i.plug v_old :: pre_0) C₁' post_0,
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, List.append_assoc]⟩
    | _ => simp [SymValCtx.plug] at hex
  | array et pre C_i post ih =>
    intro C₁ hns hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C₁ with
    | hole => simp [SymValCtx.plug] at hex
    | array et₁ pre₁ C₁' post₁ =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at hex
      have hidx : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
          (pre₁ ++ C₁'.plug (.loanShr ℓ snap) :: post₁)[pre₁.length]? := congrArg (·[pre₁.length]?) hex.2
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
      rcases Nat.lt_trichotomy pre₁.length pre.length with hlt | heq | hgt
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? = pre[pre₁.length]? :=
          List.getElem?_append_left hlt
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.array et pre_0 C₁' (post_0 ++ C_i.plug v_old :: post),
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug]⟩
      · rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
        injection hidx with heq_mid
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr heq_mid)
        rw [SymValCtx.extract?_eq_some_iff] at hc
        exact ⟨.array et pre C₀ post, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hc]⟩
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
            post[pre₁.length - pre.length - 1]? := by
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)]
          cases hdiff : pre₁.length - pre.length with
          | zero => omega
          | succ k => simp
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.array et (pre ++ C_i.plug v_old :: pre_0) C₁' post_0,
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, List.append_assoc]⟩
    | _ => simp [SymValCtx.plug] at hex
  | slice et pre C_i post ih =>
    intro C₁ hns hex; rw [SymValCtx.extract?_eq_some_iff] at hex
    cases C₁ with
    | hole => simp [SymValCtx.plug] at hex
    | slice et₁ pre₁ C₁' post₁ =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at hex
      have hidx : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
          (pre₁ ++ C₁'.plug (.loanShr ℓ snap) :: post₁)[pre₁.length]? := congrArg (·[pre₁.length]?) hex.2
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
      rcases Nat.lt_trichotomy pre₁.length pre.length with hlt | heq | hgt
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? = pre[pre₁.length]? :=
          List.getElem?_append_left hlt
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.slice et pre_0 C₁' (post_0 ++ C_i.plug v_old :: post),
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug]⟩
      · rw [heq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
        injection hidx with heq_mid
        obtain ⟨C₀, hc⟩ := ih C₁' (by simpa [SymValCtx.insideLoanShr] using hns)
          (SymValCtx.extract?_eq_some_iff.mpr heq_mid)
        rw [SymValCtx.extract?_eq_some_iff] at hc
        exact ⟨.slice et pre C₀ post, by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, hc]⟩
      · have hg1 : (pre ++ C_i.plug (.bot ty_bot) :: post)[pre₁.length]? =
            post[pre₁.length - pre.length - 1]? := by
          rw [List.getElem?_append_right (Nat.le_of_lt hgt)]
          cases hdiff : pre₁.length - pre.length with
          | zero => omega
          | succ k => simp
        rw [hg1] at hidx
        obtain ⟨pre_0, post_0, rfl⟩ := List.append_of_mem (List.mem_of_getElem? hidx)
        exact ⟨.slice et (pre ++ C_i.plug v_old :: pre_0) C₁' post_0,
          by simp [SymValCtx.extract?_eq_some_iff, SymValCtx.plug, List.append_assoc]⟩
    | _ => simp [SymValCtx.plug] at hex

private theorem cb_endShrBorHole_write_bot_loanShr_pres
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    {ℓ : LLBC.Loan} {snap : SymVal} (hv_no : v_old.containsLoanShr ℓ = false)
    (sh : SymHole) (hr : sh.read? Ω' = some (.loanShr ℓ snap)) :
    ∃ sh₀ : SymHole, sh₀.read? Ω = some (.loanShr ℓ snap) := by
  rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · cases sh with
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, hr⟩
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr
        obtain ⟨C₀, hc₀⟩ := cb_plug_extract?_loanShr_swap hv_no h_bor.ctx C₁ hns hr
        exact ⟨.localHole y C₀, by simp [SymHole.read?, hx, hc₀]⟩
      · exact ⟨.localHole y C₁, by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr⟩
  · cases sh with
    | localHole y C₁ => exact ⟨.localHole y C₁, hr⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr
        obtain ⟨C₀, hc₀⟩ := cb_plug_extract?_loanShr_swap hv_no h_bor.ctx C₁ hns hr
        exact ⟨.anonHole u₁ C₀, by simp [SymHole.read?, hu, hc₀]⟩
      · exact ⟨.anonHole u₁ C₁, by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr⟩

/-- Preserve `SymEnvCoherence` across `endShrBorHole` (`h_bor.write? Ω (.bot ty_bot) = some Ω'`). -/
theorem cb_symEnvCoherence_endShrBorHole
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L
      env_exec vals_symB extShrLoans)
    (hlook : h_bor.read? Ω = some v_old)
    (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω' Γ Γ_symB S L
      env_exec vals_symB extShrLoans := by
  have hsub := cb_endShrBorHole_write_bot_sub hlook hupd (os_containsLoanShr_imp_hasLoans_false hv_nol)
  have hstat : Ω'.staticLoans = Ω.staticLoans := hsub.2.1
  have habs : Ω'.abs = Ω.abs := hsub.1
  have hbot_nol : (SymVal.bot ty_bot).hasLoans = false := by simp [SymVal.hasLoans]
  have heval_Ω : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals v τ a :=
    cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
  have ⟨hr_g, hw_g⟩ := cb_withGhostStaticLoans_write extShrLoans hlook hupd
  have heval_g : ∀ {v τ a},
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω.withGhostStaticLoans extShrLoans) vals_symB v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig (Ω'.withGhostStaticLoans extShrLoans) vals_symB v τ a :=
    cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hr_g hv_nol hbot_nol hw_g)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, SymState.withGhostStaticLoans, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
  refine
    { staticSigValid := fun gid entry hsg => by
        simpa [SymState.getStaticLoan?, hstat] using hcoh.staticSigValid gid entry hsg
      staticLoansWf := by simpa [hstat] using hcoh.staticLoansWf
      symCoherent := fun σ τ' h => hcoh.symCoherent σ τ' (hsub.2.2.2.1 σ τ' h)
      symBCoherent := fun σ τ' h => by
        rcases hcoh.symBCoherent σ τ' (hsub.2.2.2.2.1 σ τ' h) with
          ⟨e, a_l1, heq, hg, horig, hval, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, ht, heq_er, hg, hsl, harr, hl, hc, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, horig, hval, heval_g hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, ht, heq_er, hg, hsl, harr, hl, hc, heval_g hev⟩
      symBPlainSymCoherent := fun σ_b e σ τ₀ hcb hg hmem =>
        hcoh.symBPlainSymCoherent σ_b e σ τ₀ (hsub.2.2.2.2.2.1 σ_b hcb) hg hmem
      symBInnerCoherent := fun σ_b e hcb hg =>
        cb_symBInnerCoherent_congr_eval heval_g e.inner e.valSym e.origTy
          (hcoh.symBInnerCoherent σ_b e (hsub.2.2.2.2.2.1 σ_b hcb) hg)
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨sh, hr⟩ hpin => by
        obtain ⟨sh₀, hr₀⟩ := cb_endShrBorHole_write_bot_loanShr_pres hlook hns hupd
          (os_containsLoanShr_imp_hasLoans_false hv_nol ℓ_root) sh hr
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root snap H a_hi w u ⟨sh₀, hr₀⟩ hpin
        exact ⟨τ_s, hres, a_l1, hrel, heval_Ω hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ ty_b τ hocc heq hcar => by
        have hoccΩ := cb_write?_slot3_sub hlook hupd _ _ (fun _ => cb_plug_symValContainsBorrowShrTy_sub) hocc
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ hoccΩ heq hcar with
          ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
        · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ :=
            cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd ℓ t_loan snap hf ht hr
          exact Or.inl ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat] using hs, hng, hgt, heqr, hcr⟩)
      resLoanSnapEval := fun ℓ ty_b τ hocc heq hcar => by
        have hoccΩ := cb_write?_slot2_sub hlook hupd _ (fun _ => cb_plug_symValContainsBorrowResTy_sub) hocc
        obtain ⟨t_loan, snap, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hoccΩ heq hcar
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ :=
          cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd ℓ t_loan snap hf ht hr
        exact ⟨t₂, snap, hf₂, ht₂, hr₂, a_sn, heval_Ω hev⟩ }

/-- Preserve `AllShrRefLoansPinned` across `endShrBorHole` when ledger snapshot list is unchanged. -/
theorem cb_allShrRefLoansPinned_endShrBorHole
    {Ω Ω' : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps : List SymVal} {complSyms : List SymId}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (hlook : h_bor.read? Ω = some v_old)
    (hv_nol : ∀ ℓ, v_old.containsLoanShr ℓ = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    AllShrRefLoansPinned Ω' Γ_symB S L snaps complSyms := by
  have hsub := cb_endShrBorHole_write_bot_sub hlook hupd hv_nol
  have habs := hsub.1
  refine ⟨?_, ?_, ?_, ?_, hpin.2.2.2.2⟩
  · intro x v hx ℓ hlr
    rcases cntWrite?_root_replace hlook hupd with ⟨y, _, _, hy, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
    · by_cases hxy : x = y
      · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx
        subst hx
        rcases hlr with hls | hbr
        · exact hpin.1 x _ hy ℓ (Or.inl (cb_plug_containsLoanShr_sub (hv_nol ℓ) hls))
        · exact hpin.1 x _ hy ℓ (Or.inr (cb_plug_containsBorrowShrRes_sub hbr))
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx
        exact hpin.1 x v hx ℓ hlr
    · exact hpin.1 x v hx ℓ hlr
  · intro u v hu ℓ hlr
    rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨w, _, _, hw, rfl, rfl⟩
    · exact hpin.2.1 u v hu ℓ hlr
    · by_cases huw : u = w
      · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
        subst hu
        rcases hlr with hls | hbr
        · exact hpin.2.1 u _ hw ℓ (Or.inl (cb_plug_containsLoanShr_sub (hv_nol ℓ) hls))
        · exact hpin.2.1 u _ hw ℓ (Or.inr (cb_plug_containsBorrowShrRes_sub hbr))
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu
        exact hpin.2.1 u v hu ℓ hlr
  · intro A hA e he ℓ hlr
    exact hpin.2.2.1 A (habs ▸ hA) e he ℓ hlr
  · intro σ e hc hg
    exact hpin.2.2.2.1 σ e (hc.imp (hsub.2.2.2.2.2.1 σ) id) hg

omit [LLBCBaseGS GF] in
/-- Preserve `UnsizeReadyInv` across `endShrBorHole`. -/
theorem cb_unsizeReadyInv_endShrBorHole
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω' : SymState} {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (huns : UnsizeReadyInv ctx slotRes L U Ω)
    (hlook : h_bor.read? Ω = some v_old)
    (hv_nol : ∀ ℓ, v_old.containsLoanShr ℓ = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    UnsizeReadyInv ctx slotRes L U Ω' := by
  obtain ⟨habs, _, _, _, _, _, hallL, _, _, _, _, hlmut, _⟩ :=
    cb_endShrBorHole_write_bot_sub hlook hupd hv_nol
  refine ⟨fun ℓ e₁ e₂ len ⟨hmem, ℓ_arr, e_arr, len_arr, hm, hL⟩ => ?_,
    fun ℓ_arr e_arr len_arr hm hU A hA => ?_,
    fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n (hlmut ℓ _ hm) hU,
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm₁ hm₂ hL =>
      huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hlmut _ _ hm₁) (hlmut _ _ hm₂) hL⟩
  · exact huns.1 ℓ e₁ e₂ len ⟨hallL ℓ hmem, ℓ_arr, e_arr, len_arr, hlmut ℓ_arr _ hm, hL⟩
  · exact huns.2.1 ℓ_arr e_arr len_arr (hlmut ℓ_arr _ hm) hU A (habs ▸ hA)

/-- Preserve `SymBLeafCoherent` across `endShrBorHole`. -/
theorem cb_symBLeafCoherent_endShrBorHole
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Ω Ω' : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hlook : h_bor.read? Ω = some v_old)
    (hv_nol : ∀ ℓ, v_old.containsLoanShr ℓ = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    SymBLeafCoherent env ctx bridge Ω' Γ Γ_symB vals_symB env_exec := by
  have hsub := cb_endShrBorHole_write_bot_sub hlook hupd hv_nol
  exact ⟨fun s hs τ => hsb.1 s (hsub.2.2.1 s hs) τ,
    fun ℓ ty hs => hsb.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, hsub.2.1] using hs),
    fun σ e hcb hg => hsb.2.2 σ e (hsub.2.2.2.2.2.1 σ hcb) hg⟩

/-- Preserve `InterpAbsDag` across `endShrBorHole`. -/
theorem cb_interpAbsDag_endShrBorHole
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω' : SymState} {env_exec : SymExecEnv ctx}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old)
    (hnb : h_bor.insideBorrowMut = false)
    (_hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hv_nol : ∀ ℓ, v_old.containsLoanShr ℓ = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω' env_exec := by
  obtain ⟨habs, hstat, hallSyms, hsymTy, hsymBTy, hsymB, hallL, hshr, hbsr, hshost, hahost, hlmut, hproj⟩ :=
    cb_endShrBorHole_write_bot_sub hlook hupd hv_nol
  have hcomp_plug : ∀ (ℓ₀ : LLBC.Loan) (τ₂ : SymTy) (C : SymValCtx),
      C.insideBorrowMut = false →
      valLoanMutCompat ℓ₀ τ₂ (C.plug v_old) = true →
      valLoanMutCompat ℓ₀ τ₂ (C.plug (.bot ty_bot)) = true := by
    intro ℓ₀ τ₂ C hnb_c h0
    induction C with
    | hole => simp [valLoanMutCompat]
    | box _ ih =>
      simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.insideBorrowMut] using hnb_c) h0
    | borrowMut _ _ _ => simp [SymValCtx.insideBorrowMut] at hnb_c
    | loanShr _ _ ih =>
      simpa [SymValCtx.plug, valLoanMutCompat] using ih (by simpa [SymValCtx.insideBorrowMut] using hnb_c) h0
    | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
      have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
        intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
      simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
      intro f hf; simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hp | rfl | hp
      · exact h0 f (List.mem_append_left _ hp)
      · exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb_c) (h0 _ (by simp))
      · exact h0 f (List.mem_append_right _ (.tail _ hp))
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨?_, ?_, hEnv,
      fun σ r τ₁ τ₂ h1 h2 => hcoh σ r τ₁ τ₂ (hproj σ r τ₁ h1) (hproj σ r τ₂ h2),
      fun A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv => ?_,
      hsr.mono_active hallL,
      fun aid haid => hfr aid (by unfold SymState.AbsIdFresh SymState.containsAbsId at haid ⊢; rw [habs] at haid; exact haid),
      fun ℓ' hℓ' => hio ℓ' (hallL ℓ' hℓ'),
      by simpa [habs] using hwu, by simpa [habs] using hru⟩
    · simp only [EdgeResCtxWF, SymState.AbsIdFresh, SymState.containsAbsId, habs] at hwf_c ⊢; exact hwf_c
    · simp only [HandoffEdgesWF, habs] at hwf_e ⊢; exact hwf_e
    · rw [habs] at hA₁; obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hlmut ℓ₀ ty hty)⟩
      unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, by simpa [habs] using hcomp.2⟩
      · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            exact hcomp_plug ℓ₀ τ₂ h_bor.ctx hnb (hcomp.1.1 (y, .live (h_bor.ctx.plug v_old))
              ((Ω.getLocal?_eq_some_iff_mem_toList y _).mp hx))
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
      · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
        rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
        · exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
        · by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exact hcomp_plug ℓ₀ τ₂ h_bor.ctx hnb (hcomp.1.2 (u', h_bor.ctx.plug v_old)
              ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu))
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
  · rw [habs]; iexact Hlist

/-- Preserve `InterpAbsShrDagEager` across `endShrBorHole` (`Ω'.abs = Ω.abs`). -/
theorem cb_interpAbsShrDagEager_endShrBorHole
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {shrReqs : AbsId → List (LLBC.Loan × Qp)}
    {F_abs : AbsId → List AbsEntryFrac} {Ω Ω' : SymState}
    (habs : Ω'.abs = Ω.abs) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω' := by
  unfold InterpAbsShrDagEager
  simp only [SymState.AbsIdFresh, SymState.containsAbsId, habs]
  iintro H; iexact H

/-- `stateResOnlyFracSum` is non-increasing across `h_bor.write? Ω (.bot ty_bot) = some Ω'`. -/
theorem cb_stateResOnlyFracSum_write_bot_le
    {ownsSnap : LLBC.Loan → Bool} {Ω Ω' : SymState}
    {L : LLBC.Loan → LLBC.Loan} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') (ℓ₁ : LLBC.Loan) :
    stateResOnlyFracSum ownsSnap Ω' L F_loc F_anon F_abs ℓ₁ ≤
      stateResOnlyFracSum ownsSnap Ω L F_loc F_anon F_abs ℓ₁ := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hle_res_val : ∀ (C : SymValCtx) (F : BorShrFracMap),
      C.insideLoanShr = false →
      valResFracSum ownsSnap L F ℓ₁ (C.plug (.bot ty_bot)) ≤
        valResFracSum ownsSnap L F ℓ₁ (C.plug v_old) := fun C F hnsC => by
    have hres_swap : ∀ m₁ m₂ (C₀ : SymValCtx) (F₀ : BorShrFracMap),
        C₀.insideLoanShr = false →
        valResFracSum ownsSnap L F₀ ℓ₁ (C₀.plug m₁) +
          valResFracSum ownsSnap L (F₀.atCtx C₀) ℓ₁ m₂ =
        valResFracSum ownsSnap L F₀ ℓ₁ (C₀.plug m₂) +
          valResFracSum ownsSnap L (F₀.atCtx C₀) ℓ₁ m₁ := by
      intro m₁ m₂ C₀; induction C₀ with
      | hole => intro F₀ _; simp only [SymValCtx.plug, BorShrFracMap.atCtx_hole]; grind
      | loanShr _ _ => intro _ hc; simp [SymValCtx.insideLoanShr] at hc
      | box C_i ih =>
        intro F₀ hc; have ih' := ih F₀.atInner (by simpa [SymValCtx.insideLoanShr] using hc)
        simp only [SymValCtx.plug, BorShrFracMap.atCtx_box]
        rw [valResFracSum.eq_def (v := .box (C_i.plug m₁)), valResFracSum.eq_def (v := .box (C_i.plug m₂))]; exact ih'
      | borrowMut ℓ' C_i ih =>
        intro F₀ hc; have ih' := ih F₀.atInner (by simpa [SymValCtx.insideLoanShr] using hc)
        simp only [SymValCtx.plug, BorShrFracMap.atCtx_borrowMut]
        rw [valResFracSum.eq_def (v := .borrowMut ℓ' (C_i.plug m₁)), valResFracSum.eq_def (v := .borrowMut ℓ' (C_i.plug m₂))]; exact ih'
      | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
        intro F₀ hc
        have hls : ∀ (gs : List SymVal) (k : Nat),
            valResFracSumList ownsSnap L F₀ ℓ₁ k (gs ++ C_i.plug m₁ :: post) +
              valResFracSum ownsSnap L (F₀.atIdx (k + gs.length)) ℓ₁ (C_i.plug m₂) =
            valResFracSumList ownsSnap L F₀ ℓ₁ k (gs ++ C_i.plug m₂ :: post) +
              valResFracSum ownsSnap L (F₀.atIdx (k + gs.length)) ℓ₁ (C_i.plug m₁) := fun gs k => by
          induction gs generalizing k with
          | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero]; rw [valResFracSumList.eq_2, valResFracSumList.eq_2]; grind
          | cons g gs ihg =>
            simp only [List.cons_append, List.length_cons]; rw [valResFracSumList.eq_2, valResFracSumList.eq_2]
            have hidx : k + (gs.length + 1) = (k + 1) + gs.length := by omega
            have ig := ihg (k + 1); rw [hidx]; grind
        have ih' := ih (F₀.atIdx pre.length) (by simpa [SymValCtx.insideLoanShr] using hc)
        have hs0 := hls pre 0; simp only [Nat.zero_add] at hs0
        simp only [SymValCtx.plug]
        first
        | rw [valResFracSum.eq_def (v := .tuple _), valResFracSum.eq_def (v := .tuple _), BorShrFracMap.atCtx_tuple]
        | rw [valResFracSum.eq_def (v := .variant _ _ _ _), valResFracSum.eq_def (v := .variant _ _ _ _), BorShrFracMap.atCtx_variant]
        | rw [valResFracSum.eq_def (v := .array _ _), valResFracSum.eq_def (v := .array _ _), BorShrFracMap.atCtx_array]
        | rw [valResFracSum.eq_def (v := .slice _ _), valResFracSum.eq_def (v := .slice _ _), BorShrFracMap.atCtx_slice]
        grind
    have hsw := hres_swap (.bot ty_bot) v_old C F hnsC
    have hbot0 : valResFracSum ownsSnap L (F.atCtx C) ℓ₁ (.bot ty_bot) = 0 := by rw [valResFracSum.eq_def]
    have hnn := valResFracSum_nonneg ownsSnap L ℓ₁ (F.atCtx C) v_old
    grind
  cases h_bor with
  | localHole x C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
    rename_i sl; cases sl <;> simp at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    simp [SymValCtx.extract?_plug] at hupd; subst hupd
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.locals hx (v₂ := .live (C.plug (.bot ty_bot))) (fun k s =>
      match s with | .dead _ => 0 | .live v => valResFracSum ownsSnap L (F_loc k) ℓ₁ v)
    have hle_v := hle_res_val C (F_loc x) (by dsimp only [SymHole.ctx] at hns; exact hns)
    unfold stateResOnlyFracSum; dsimp only [SymState.setLocal] at hs1 ⊢; grind
  | anonHole u C =>
    simp only [SymHole.read?, SymHole.write?, SymHole.insideLoanShr] at hlook hupd hns
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    simp [SymValCtx.extract?_plug] at hupd; subst hupd
    have hs1 := cb_extTreeMap_insert_sum_eq Ω.anons hu (v₂ := C.plug (.bot ty_bot)) (fun k v => valResFracSum ownsSnap L (F_anon k) ℓ₁ v)
    have hle_v := hle_res_val C (F_anon u) (by dsimp only [SymHole.ctx] at hns; exact hns)
    unfold stateResOnlyFracSum; dsimp only [SymState.setAnon] at hs1 ⊢; grind

/-- Unconditional `RootShrShadowed` transport across `h_bor.write? Ω (.bot ty_bot) = some Ω'`
    whenever `SymStateContainsBorrowShr Ω e.ℓ_root ↔ SymStateContainsBorrowShr Ω' e.ℓ_root`
    (satisfied unconditionally for `.borrowRes`/`.borrowFake` and for any `ℓ_r ≠ ℓ` under `.borrowShr ℓ`). -/
theorem cb_rootShrShadowed_of_write_bot
    {ownsSnap : LLBC.Loan → Bool} {Ω Ω' : SymState} {Γ_symB : SymBValEnv}
    {L : LLBC.Loan → LLBC.Loan} {F_loc : LocalId → BorShrFracMap}
    {F_anon : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId} {ℓ_root ℓ_phys : LLBC.Loan}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old)
    (hns : h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hno_shr_old : ¬ symValContainsBorrowShrLeaf ℓ_root v_old)
    (hv_old : (∃ ℓ ty, v_old = .borrowShr ℓ ty) ∨
              (∃ ℓ ty, v_old = .borrowRes ℓ ty) ∨
              (∃ ty, v_old = .borrowFake ty))
    (hs : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω' Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hcon_shr : SymStateContainsBorrowShr Ω ℓ_root → SymStateContainsBorrowShr Ω' ℓ_root := by
    rintro (⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨A, hA, e, he, hm⟩)
    · rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · by_cases hyx : y = x
        · subst hyx; rw [hx] at hy; injection hy with hy'; injection hy' with hy''
          rw [← hy''] at hvy
          exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _,
            cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_shr_old hvy⟩
        · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)], hvy⟩
      · exact Or.inl ⟨y, vy, hy, hvy⟩
    · rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
      · by_cases huu : u' = u
        · subst huu; rw [hu] at hu'; injection hu' with hu''; rw [← hu''] at hvu
          exact Or.inr (Or.inl ⟨u', _, SymState.getAnon?_setAnon_self _ _ _,
            cb_plug_symValContainsBorrowShrLeaf_fwd_of_ne hno_shr_old hvu⟩)
        · exact Or.inr (Or.inl ⟨u', vu, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)], hvu⟩)
    · exact Or.inr (Or.inr ⟨A, habs ▸ hA, e, he, hm⟩)
  obtain ⟨⟨hsym_loc, hsym_an, hsym_abs, hsym_comp⟩, ⟨hal_shr, hal_res⟩⟩ := hs
  refine ⟨⟨?_, ?_, ?_, hsym_comp.imp id hcon_shr⟩, ⟨?_, ?_⟩⟩
  · intro y vy hy
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        rcases hsym_loc y _ hx with h0 | hs_Ω
        · left; rw [← cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_old ℓ_phys h_bor.ctx]; exact h0
        · exact Or.inr (hcon_shr hs_Ω)
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact (hsym_loc y vy hy).imp id hcon_shr
    · exact (hsym_loc y vy hy).imp id hcon_shr
  · intro u' vu hu'
    rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
    · exact (hsym_an u' vu hu').imp id hcon_shr
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        rcases hsym_an u' _ hu with h0 | hs_Ω
        · left; rw [← cb_valSymBShrFracSum_plug_bot_eq _ _ _ hv_old ℓ_phys h_bor.ctx]; exact h0
        · exact Or.inr (hcon_shr hs_Ω)
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact (hsym_an u' vu hu').imp id hcon_shr
  · intro A hA; exact (hsym_abs A (habs ▸ hA)).imp id hcon_shr
  · intro ℓ₁ hne hL
    rcases hal_shr ℓ₁ hne hL with h0 | hs_Ω
    · left
      have hstate_le :
          stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω' Γ_symB F_loc F_anon F_abs ℓ₁ complSyms ≤
          stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω Γ_symB F_loc F_anon F_abs ℓ₁ complSyms := by
        have hsym_eq := fun (C : SymValCtx) (_hnsC : C.insideLoanShr = false) (ℓ_r : LLBC.Loan) =>
          cb_valSymBShrFracSum_plug_bot_eq (fun ℓ' => ownsSnap (L ℓ')) Γ_symB id (ty_bot := ty_bot) hv_old ℓ_r C
        have hcon := cb_stateShrFracSumSym_write_bot (krate := krate) (fun ℓ' => ownsSnap (L ℓ')) Γ_symB F_loc F_anon F_abs complSyms hlook hns hupd hsym_eq ℓ₁
        have hnn := valShrFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) id ℓ₁ (match h_bor with | .localHole x C => (F_loc x).atCtx C | .anonHole u C => (F_anon u).atCtx C) v_old
        grind
      have hnn := stateShrFracSumSym_nonneg (fun ℓ' => ownsSnap (L ℓ')) krate Ω' Γ_symB F_loc F_anon F_abs ℓ₁ complSyms
      grind
    · exact Or.inr (hcon_shr hs_Ω)
  · intro ℓ₁ hne hL
    have h0 := hal_res ℓ₁ hne hL
    have hle := cb_stateResOnlyFracSum_write_bot_le (ownsSnap := fun ℓ => ownsSnap (L ℓ)) (L := id) (F_loc := F_loc) (F_anon := F_anon) (F_abs := F_abs) hlook hns hupd ℓ₁
    have hnn := stateResOnlyFracSum_nonneg (fun ℓ => ownsSnap (L ℓ)) Ω' id F_loc F_anon F_abs ℓ₁
    grind

end PureAndConjunctTransport

/-! ## Section 3: Silent Kernel Sanity Canaries (`private example`) -/

section CoreSanityCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example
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
    (he : e ∈ ledger.entries) (hnoBor : ¬ Ω.containsBorrowShrRes e.ℓ_root) :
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

private example
    {opaqueAdts : List TypeDeclId}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {sglob : StaticGlobalEnv T GF Eff pc}
    {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    {F_loc : LocalId → BorShrFracMap} {F_anon : LLBC.Unnamed → BorShrFracMap}
    {F_abs : AbsId → List AbsEntryFrac}
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L
      env_exec vals_symB extShrLoans)
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (ℓ₁ : LLBC.Loan) :
    SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω' Γ Γ_symB S L
      env_exec vals_symB extShrLoans ∧
      stateResOnlyFracSum S.ownsSnapFn Ω' L F_loc F_anon F_abs ℓ₁ ≤
        stateResOnlyFracSum S.ownsSnapFn Ω L F_loc F_anon F_abs ℓ₁ :=
  ⟨cb_symEnvCoherence_endShrBorHole hcoh hlook hns hv_nol hupd,
   cb_stateResOnlyFracSum_write_bot_le hlook hns hupd ℓ₁⟩

end CoreSanityCanaries

end Aeneas.IrisWP
