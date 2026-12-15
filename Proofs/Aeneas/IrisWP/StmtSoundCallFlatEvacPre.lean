/-
  Wave-3C Flat Function Call Pre-Stage-6 Evacuation (`Aeneas.IrisWP.StmtSoundCallFlatEvacPre`,
  Milestone `M62` Part 2a-2 / Phase 2).

  Companion module importing `StmtSoundCallFlatEvac` and imported by `StmtSoundCallFlatRet`, keeping
  every Phase-2 `StmtSoundCallFlat*` module comfortably `≤ 3,350` LoC (`0` `sorry`s, `0` banned tokens):
  - `call_evacuateOneFreshLoan`
  - `call_evacuateFreshLoansCore`
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatEvac
import Proofs.Aeneas.Sym.StateWF.SymEvalWFPending

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open _root_.MiniRust.LLBC.Reg
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 3c-1: `call_evacuateOneFreshLoan` & `call_evacuateFreshLoansCore` -/

section Stage6EvacPre

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem call_evac_inner_containsLoan_rev (ℓ_g ℓ_old ℓ : LLBC.Loan) :
    ∀ s : SymBInnerSnap, (s.substLoan ℓ_g ℓ_old).containsLoan ℓ = true →
      ∃ ℓ₀, s.containsLoan ℓ₀ = true ∧ ℓ = (if ℓ₀ == ℓ_old then ℓ_g else ℓ₀) := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true] at h
    rcases h with hv | hs
    · obtain ⟨ℓ₀, h0, he⟩ := os_val_substLoan_containsLoan_rev_core ℓ_g ℓ_old ℓ v_in hv
      exact ⟨ℓ₀, by rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true]; exact Or.inl h0, he⟩
    · obtain ⟨ℓ₀, h0, he⟩ := ih hs
      exact ⟨ℓ₀, by rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true]; exact Or.inr h0, he⟩
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.substLoan.eq_def] at h
    have hmf : List.map (fun x => x.1.substLoan ℓ_g ℓ_old) fs.attach =
        fs.map (SymBInnerSnap.substLoan ℓ_g ℓ_old) := by
      clear h ih
      induction fs with
      | nil => rfl
      | cons f fs ihs =>
        simp only [List.attach_cons, List.map_cons, List.map_map]
        exact congrArg _ (by simp [Function.comp_def])
    dsimp only at h
    rw [hmf, SymBInnerSnap.containsLoan.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨_, hm⟩, _, hc⟩; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩
    obtain ⟨ℓ₀, h0, he⟩ := ih f hf hc
    exact ⟨ℓ₀, by rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_true]; exact ⟨⟨f, hf⟩, List.mem_attach _ _, h0⟩, he⟩

private theorem call_evac_ledSnaps_pinned_step
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω_preArgs : SymState} {env₀ : SymExecEnv sc.ctx}
    (wit₀ : CharonStateWit sc γt Ω_preArgs env₀)
    {S₁ : ShrLoanPin T GF Eff pc} {L₁ L' : LLBC.Loan → LLBC.Loan} {ℓ_ghost : LLBC.Loan}
    (hfresh_g_pre : Ω_preArgs.LoanFresh ℓ_ghost)
    (hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L₁ ℓ)
    (hpin : ∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (S₁.get? (L₁ ℓ)).isSome = true)
    {sn : SymVal} (hsn : sn ∈ wit₀.ledger.entries.map (·.snap))
    {ℓ : LLBC.Loan} (hlr : sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) :
    (S₁.get? (L' ℓ)).isSome = true := by
  rcases List.mem_map.mp hsn with ⟨e, he, rfl⟩
  obtain ⟨h, hr⟩ := e.hosted
  have hfr := osib_hole_read?_fresh hfresh_g_pre hr
  simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
  have hne : ℓ ≠ ℓ_ghost := fun heq => by
    have hc0 : e.snap.containsLoan ℓ_ghost = true := heq ▸ hlr.elim
      SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes
    rw [hfr.2] at hc0; cases hc0
  rw [hL'_ne ℓ hne]
  exact hpin e.snap (List.mem_map_of_mem he) ℓ hlr

private theorem call_evac_sb_pinned_step
    {sc : CharonStateCtx T GF Eff pc krate fd} {γt : LLBCThreadId}
    {Ω_preArgs : SymState} {env₀ : SymExecEnv sc.ctx}
    (wit₀ : CharonStateWit sc γt Ω_preArgs env₀)
    {ΓB₁ : SymBValEnv} {L₁ L' : LLBC.Loan → LLBC.Loan} {ℓ_ghost ℓ_new : LLBC.Loan}
    (hL_eq : L₁ = wit₀.L) (hΓB_eq : ΓB₁ = wit₀.Γ_symB)
    (hL'_ghost : L' ℓ_ghost = L₁ ℓ_new) (hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L₁ ℓ)
    (hfr_sb_g : ∀ σ e, ΓB₁.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (hpin : ∀ σ e, Ω_preArgs.containsSymB σ → wit₀.Γ_symB.get? σ = some e →
      (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (wit₀.L ℓ)).isSome = true) ∧
      (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (wit₀.L ℓ)).isSome = true))
    (σ : SymId) (e : SymBValEntry) (hc : Ω_preArgs.containsSymB σ)
    (hg : (ΓB₁.substLoan ℓ_ghost ℓ_new).get? σ = some e) :
    (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (L' ℓ)).isSome = true) ∧
    (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
      (wit₀.S.get? (L' ℓ)).isSome = true) := by
  rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
  rcases hg with ⟨e₀, hg₀, rfl⟩
  have h0 := hpin σ e₀ hc (hΓB_eq ▸ hg₀)
  have hfg₀ := hfr_sb_g σ e₀ hg₀
  refine ⟨fun ℓ hb => ?_, fun ℓ hlr => ?_⟩
  · dsimp only [SymBValEntry.substLoan] at hb
    obtain ⟨ℓ₀, hb₀, rfl⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.valSym hb
    have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
      have hc0 : e₀.valSym.containsLoan ℓ_ghost = true := heq ▸ SymVal.containsLoan_of_containsBorrowShrRes hb₀
      rw [hfg₀.1] at hc0; cases hc0
    have hLw : L' (if ℓ₀ == ℓ_new then ℓ_ghost else ℓ₀) = wit₀.L ℓ₀ :=
      osib_substLoan_loan_eq (L := wit₀.L) (L' := L') (hL'_ghost.trans (congrFun hL_eq ℓ_new))
        (fun ℓ h => (hL'_ne ℓ h).trans (congrFun hL_eq ℓ)) hne₀
    rw [hLw]; exact h0.1 ℓ₀ hb₀
  · dsimp only [SymBValEntry.substLoan] at hlr
    rcases hlr with h1 | h2
    · exfalso; rw [os_evac_inner_containsLoanShr_false] at h1; cases h1
    · obtain ⟨ℓ₀, h0', rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.inner h2
      have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
        have hc0 : e₀.inner.containsLoan ℓ_ghost = true := heq ▸ SymBInnerSnap.containsLoan_of_containsBorrowShrRes h0'
        rw [hfg₀.2] at hc0; cases hc0
      have hLw : L' (if ℓ₀ == ℓ_new then ℓ_ghost else ℓ₀) = wit₀.L ℓ₀ :=
        osib_substLoan_loan_eq (L := wit₀.L) (L' := L') (hL'_ghost.trans (congrFun hL_eq ℓ_new))
          (fun ℓ h => (hL'_ne ℓ h).trans (congrFun hL_eq ℓ)) hne₀
      rw [hLw]; exact h0.2 ℓ₀ (Or.inr h0')

private theorem call_evac_symValHasLoanMutAt_containsLoan {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}
    (hv : SymValHasLoanMutAt ℓ ty v) : v.containsLoan ℓ = true := by
  induction hv with
  | loanMut => simp [SymVal.containsLoan]
  | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
  | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hf, ih⟩

private theorem call_evac_hasLoanMutAt_mem_allLoans (Ω_args : SymState) (ℓ : LLBC.Loan) (ty : SymTy)
    (hm : hasLoanMutAt Ω_args ℓ ty) : ℓ ∈ Ω_args.allLoans := by
  rw [mem_allLoans_iff_containsLoan]
  rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hs⟩
  · exact Or.inl ⟨x, v, hx, call_evac_symValHasLoanMutAt_containsLoan hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, call_evac_symValHasLoanMutAt_containsLoan hv⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
      rcases hs with rfl | ⟨_, _, rfl, hv⟩ | ⟨_, _, rfl, hv⟩
      · simp [AbsProjEntry.containsLoan]
      · simp [AbsProjEntry.containsLoan, call_evac_symValHasLoanMutAt_containsLoan hv]
      · simp [AbsProjEntry.containsLoan, call_evac_symValHasLoanMutAt_containsLoan hv]⟩⟩))

omit [LLBCBaseGS GF] in
private theorem call_evac_unsizeReadyInv_step
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L₁ L' : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat} {Ω_args : SymState}
    (huns : UnsizeReadyInv ctx slotRes L₁ U Ω_args)
    (hL'_args : ∀ ℓ ∈ Ω_args.allLoans, L' ℓ = L₁ ℓ)
    (hhas_mut_all : ∀ ℓ ty, hasLoanMutAt Ω_args ℓ ty → ℓ ∈ Ω_args.allLoans) :
    UnsizeReadyInv ctx slotRes L' U Ω_args :=
  ⟨fun ℓ e₁ e₂ len ⟨hℓ, ℓ_a, e_a, l_a, hm_a, hL⟩ hU =>
     huns.1 ℓ e₁ e₂ len ⟨hℓ, ℓ_a, e_a, l_a, hm_a, by rw [← hL'_args ℓ hℓ, ← hL'_args ℓ_a (hhas_mut_all _ _ hm_a)]; exact hL⟩
       (by rw [← hL'_args ℓ hℓ]; exact hU),
   fun ℓ_a e_a l_a hm hu B hB =>
     let h1 := huns.2.1 ℓ_a e_a l_a hm (by rw [← hL'_args ℓ_a (hhas_mut_all _ _ hm)]; exact hu) B hB
     ⟨fun ℓ' ty e_sl he hsl heq => h1.1 ℓ' ty e_sl he hsl (by
        have hl' : ℓ' ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨B, hB,
          List.any_eq_true.mpr ⟨.loanMut ℓ' ty, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        rw [← hL'_args ℓ' hl', ← hL'_args ℓ_a (hhas_mut_all _ _ hm)]; exact heq),
      fun ℓ' v τ e_sl he hpt hsl heq => h1.2 ℓ' v τ e_sl he hpt hsl (by
        have hl' : ℓ' ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨B, hB,
          List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        rw [← hL'_args ℓ' hl', ← hL'_args ℓ_a (hhas_mut_all _ _ hm)]; exact heq)⟩,
   fun ℓ e_a l_a n hm hU => huns.2.2.1 ℓ e_a l_a n hm (by rw [← hL'_args ℓ (hhas_mut_all _ _ hm)]; exact hU),
   fun ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂ heq => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ l₁ l₂ hm₁ hm₂
     (by rw [← hL'_args ℓ₁ (hhas_mut_all _ _ hm₁), ← hL'_args ℓ₂ (hhas_mut_all _ _ hm₂)]; exact heq)⟩

private theorem call_evac_substLoan_containsSymTy_rev (ℓ_g ℓ_old : LLBC.Loan) (s : SymId) (τ₀ : SymTy) :
    ∀ (v : SymVal), SymValContainsSymTy s τ₀ (v.substLoan ℓ_g ℓ_old) → SymValContainsSymTy s τ₀ v := by
  intro v; induction v using SymVal.ind with
  | sym _ _ => intro h; simp only [SymVal.substLoan] at h; cases h; exact .sym
  | box _ ih =>
    intro h; simp only [SymVal.substLoan] at h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih =>
    intro h; simp only [SymVal.substLoan] at h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih =>
    intro h; simp only [SymVal.substLoan] at h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple fs ih =>
    intro h; simp only [SymVal.substLoan, call_evac_map_attach_fn] at h
    cases h with | tuple hm hc =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .tuple hf (ih f hf hc)
  | variant _ _ _ fs ih =>
    intro h; simp only [SymVal.substLoan, call_evac_map_attach_fn] at h
    cases h with | variant hm hc =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .variant hf (ih f hf hc)
  | array _ fs ih =>
    intro h; simp only [SymVal.substLoan, call_evac_map_attach_fn] at h
    cases h with | array hm hc =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .array hf (ih f hf hc)
  | slice _ fs ih =>
    intro h; simp only [SymVal.substLoan, call_evac_map_attach_fn] at h
    cases h with | slice hm hc =>
      rcases List.mem_map.mp hm with ⟨f, hf, rfl⟩; exact .slice hf (ih f hf hc)
  | _ => intro h; simp only [SymVal.substLoan] at h; cases h

private theorem call_evac_sbLeaf_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω_args : SymState} {Γ₁ : SymValTypedEnv T GF Eff pc} {ΓB₁ : SymBValEnv}
    {vals_sb₁ : SymValEnv sc.ctx} {env₁ : SymExecEnv sc.ctx}
    {ℓ_ghost ℓ_new : LLBC.Loan}
    (hsbLeaf : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_args Γ₁ ΓB₁ vals_sb₁ env₁) :
    SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_args Γ₁ (ΓB₁.substLoan ℓ_ghost ℓ_new) vals_sb₁ env₁ :=
  ⟨hsbLeaf.1, hsbLeaf.2.1, fun σ e' hσ hg' => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e, hg, rfl⟩
    have h0 := hsbLeaf.2.2 σ e hσ hg
    refine ⟨fun s τ₀ hs => h0.1 s τ₀ (call_evac_substLoan_containsSymTy_rev ℓ_ghost ℓ_new s τ₀ e.valSym hs),
      fun s τ₀ hs => h0.2 s τ₀ (os_evac_inner_substLoan_ContainsPlainSymTy_rev ℓ_ghost ℓ_new s τ₀ e.inner hs)⟩⟩

private theorem call_evac_symBFreeCoherent_step {γt : LLBCThreadId}
    {ΓB₁ ΓBf₁ : SymBValEnv} {S₁ : ShrLoanPin T GF Eff pc} {L₁ L' : LLBC.Loan → LLBC.Loan}
    {bag₁ : CallShrWandsBag T GF Eff pc S₁ L₁ γt}
    {bag₁' : CallShrWandsBag T GF Eff pc S₁ L' γt} {ℓ_ghost ℓ_new : LLBC.Loan}
    (hsymBf : CallShrWandsBag.symBFreeCoherent ΓB₁ ΓBf₁ bag₁)
    (hsub_nil : bag₁'.subpins = []) :
    CallShrWandsBag.symBFreeCoherent (ΓB₁.substLoan ℓ_ghost ℓ_new) (ΓBf₁.substLoan ℓ_ghost ℓ_new) bag₁' :=
  ⟨hsub_nil, by simp [hsub_nil], fun σ =>
    ⟨fun _ => by
      have hf0 := (hsymBf.2.2 σ).1 fun s hs => by rw [hsymBf.1] at hs; cases hs
      simp [SymBValEnv.get?_substLoan, hf0],
     fun s hs => by simp [hsub_nil] at hs⟩⟩

private theorem call_evac_fAbsFree_step
    {Ω_args : SymState} {S₁ : ShrLoanPin T GF Eff pc} {L₁ L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {F_abs F_abs_free : AbsId → List AbsEntryFrac} {ℓ_ghost ℓ_new : LLBC.Loan}
    (bag₁ : CallShrWandsBag T GF Eff pc S₁ L₁ γt)
    (bag₁' : CallShrWandsBag T GF Eff pc S₁ L' γt)
    (hfAbsFree : CallShrWandsBag.fAbsFreeCoherent Ω_args F_abs F_abs_free bag₁)
    (hfresh_g : Ω_args.LoanFresh ℓ_ghost) (hfresh_n : Ω_args.LoanFresh ℓ_new)
    (hnot_bag : (∀ w ∈ bag₁.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) ∧
      (∀ r ∈ bag₁.relays, r.ℓ_root ≠ ℓ_ghost))
    (hL'_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → L' (if ℓ == ℓ_new then ℓ_ghost else ℓ) = L₁ ℓ)
    (hcanc₁_ren : ∀ ℓ_r, ℓ_r ≠ ℓ_ghost →
      bag₁'.cancelledFracSym (if ℓ_r == ℓ_new then ℓ_ghost else ℓ_r) = bag₁.cancelledFracSym ℓ_r)
    (hpark_frac_eq₁ : ∀ aid idx, bag₁'.parkedActiveFracAt aid idx = bag₁.parkedActiveFracAt aid idx)
    (hw_tr : ∃ tw : ∀ w ∈ bag₁.wands, CallShrRegionWand T GF Eff pc S₁ L' γt,
      (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧
        (tw w hw).retLoans = (w.retLoans.map fun p => (if p.1 == ℓ_new then ℓ_ghost else p.1, p.2)) ∧
        (tw w hw).retCollected = (w.retCollected.map fun p => (if p.1 == ℓ_new then ℓ_ghost else p.1, p.2)) ∧
        (tw w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := if p.ℓ_in == ℓ_new then ℓ_ghost else p.ℓ_in }) ∧
      bag₁'.wands = bag₁.wands.attach.map fun p => tw p.1 p.2)
    (hr_tr : ∃ tr : ∀ r ∈ bag₁.relays, CallRelayLedgerEntry T GF Eff pc S₁ L' γt,
      (∀ r hr, (tr r hr).ℓ_root = (if r.ℓ_root == ℓ_new then ℓ_ghost else r.ℓ_root) ∧
        (tr r hr).ℓ_phys = r.ℓ_phys ∧ (tr r hr).pin = r.pin ∧
        (tr r hr).q_ret = r.q_ret ∧ (tr r hr).q_tot = r.q_tot) ∧
      bag₁'.relays = bag₁.relays.attach.map fun p => tr p.1 p.2) :
    CallShrWandsBag.fAbsFreeCoherent Ω_args F_abs F_abs_free bag₁' := by
  rcases hw_tr with ⟨tw, htw, hw_eq⟩
  rcases hr_tr with ⟨tr, htr, hr_eq⟩
  let ren_g : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then ℓ_ghost else ℓ
  obtain ⟨hpk, ⟨hndr, hrrel⟩, hf, hwl⟩ := hfAbsFree
  have hnd_r' : (bag₁'.relays.map (·.ℓ_root)).Nodup := by
    have hmap : bag₁'.relays.map (·.ℓ_root) = (bag₁.relays.map (·.ℓ_root)).map ren_g := by
      rw [hr_eq, List.map_map, List.map_map]
      have : ∀ (xs : List (CallRelayLedgerEntry T GF Eff pc S₁ L₁ γt))
          (tr' : ∀ r ∈ xs, CallRelayLedgerEntry T GF Eff pc S₁ L' γt),
          (∀ r hr, (tr' r hr).ℓ_root = ren_g r.ℓ_root) →
          (xs.attach.map fun p => (tr' p.1 p.2).ℓ_root) = xs.map fun r => ren_g r.ℓ_root := by
        intro xs tr' htr'; induction xs with | nil => rfl | cons r rs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, htr' r (.head _)]
          exact congrArg _ (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr' z (.tail _ hz)) (fun z hz => htr' z (.tail _ hz)))
      simpa [List.map_map, Function.comp_def] using this bag₁.relays tr fun r hr => (htr r hr).1
    rw [hmap]; exact os_nodup_ren_loan hndr ℓ_ghost ℓ_new fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact hnot_bag.2 r hr
  have hren_act : ∀ w ∈ bag₁.wands, ∀ p ∈ w.parkedIn, p.isCancelled = false → ren_g p.ℓ_in = p.ℓ_in := fun w hw p hp hnc => by
    obtain ⟨A, hA, _, ty, he⟩ := hpk w hw p hp hnc
    have hne : p.ℓ_in ≠ ℓ_new := fun heq => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA,
      List.any_eq_true.mpr ⟨.borrowShr p.ℓ_in ty, List.mem_of_getElem? he, by simp [AbsProjEntry.containsLoan, heq]⟩⟩)))
    dsimp only [ren_g]; simp [hne]
  have hren_inj : ∀ {a b : LLBC.Loan}, a ≠ ℓ_ghost → b ≠ ℓ_ghost → ren_g a = ren_g b → a = b := fun {a b} ha hb heq => by
    by_cases ca : a = ℓ_new <;> by_cases cb : b = ℓ_new <;> simp_all [ren_g, Ne.symm]
  have hwl' : CallShrWandsBag.WandListWf Ω_args bag₁'.wands bag₁'.relays := by
    have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S₁ L₁ γt))
        (tw' : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S₁ L' γt),
        (∀ w hw, (tw' w hw).ownerAid = w.ownerAid ∧ (tw' w hw).retLoans = (w.retLoans.map fun p => (ren_g p.1, p.2)) ∧
          (tw' w hw).retCollected = (w.retCollected.map fun p => (ren_g p.1, p.2)) ∧
          (tw' w hw).parkedIn = w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }) →
        (∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) →
        CallShrWandsBag.WandListWf Ω_args ws bag₁.relays → CallShrWandsBag.WandListWf Ω_args (ws.attach.map fun p => tw' p.1 p.2) bag₁'.relays := by
      intro ws; induction ws with | nil => intro _ _ _ _; trivial | cons w ws ih =>
        intro tw' htw' hfrw hw_w
        obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw' w (.head _)
        have hfw := hfrw w (.head _)
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine ⟨⟨by rw [hrl, List.map_map]; dsimp only [Function.comp_def, ren_g]; exact
                (by simpa [List.map_map, Function.comp_def] using
                  os_nodup_ren_loan hw_w.1.1 ℓ_ghost ℓ_new fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.1 p hp),
            fun p' hp' => by
              rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
              obtain ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p hp
              exact ⟨h1, pin, (hL'_ren p.1 (hfw.1 p hp)).symm ▸ hpin, hsc⟩⟩,
          fun p' hp' w' hw' q' hq' => by
            rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
            rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
            dsimp only at hq'
            rw [(htw' u (.tail _ hu)).2.1, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
            exact fun he => hw_w.2.1 p hp u hu q hq (hren_inj ((hfrw u (.tail _ hu)).1 q hq) (hfw.1 p hp) he),
          fun p' hp' => by
            rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
            refine ⟨fun q' hq' => by
                rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                exact fun he => (hw_w.2.2.1 p hp).1 q hq (hren_inj (hfw.2.2 q hq) (hfw.1 p hp) he),
              fun u' hu' q' hq' => by
                rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
                dsimp only at hq'
                rw [(htw' u (.tail _ hu)).2.2.2, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
                exact fun he => (hw_w.2.2.1 p hp).2 u hu q hq (hren_inj ((hfrw u (.tail _ hu)).2.2 q hq) (hfw.1 p hp) he)⟩,
          fun q' hq' hnc => by rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩; rw [ho]; exact hw_w.2.2.2.1 q hq hnc,
          fun q' hq' hqc => by
            rw [hpk_w, List.mem_map] at hq'; rcases hq' with ⟨q, hq, rfl⟩
            obtain ⟨hsrc, hown⟩ := hw_w.2.2.2.2.1 q hq hqc
            refine ⟨hsrc.elim (fun ⟨A, hA, hid, sn, hsn⟩ => ?_) (fun ⟨r, hr, h1⟩ => ?_),
              fun u' hu' pr' hpr' hnc' he => ?_⟩
            · have hne : q.ℓ_in ≠ ℓ_new := fun he => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan, he]⟩⟩)))
              refine Or.inl ⟨A, hA, hid.trans ho.symm, sn, ?_⟩
              dsimp only [ren_g]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hsn
            · exact Or.inr ⟨tr r hr, by rw [hr_eq]; exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, (htr r hr).1.trans (h1 ▸ rfl)⟩
            · rw [List.mem_map] at hu'; rcases hu' with ⟨⟨u, hu⟩, _, rfl⟩
              dsimp only at hpr' hnc'
              rw [(htw' u (.tail _ hu)).2.1, List.mem_map] at hpr'; rcases hpr' with ⟨pr, hpr, rfl⟩
              have hnc : pr ∉ u.retCollected := fun hm => hnc' (by rw [(htw' u (.tail _ hu)).2.2.1]; exact List.mem_map_of_mem hm)
              exact (htw' u (.tail _ hu)).1.trans ((hown u hu pr hpr hnc (hren_inj ((hfrw u (.tail _ hu)).1 pr hpr) (hfw.2.2 q hq) he)).trans ho.symm),
          by rw [hrc, List.map_map]; dsimp only [Function.comp_def, ren_g]; exact
              (by simpa [List.map_map, Function.comp_def] using
                os_nodup_ren_loan hw_w.2.2.2.2.2.1 ℓ_ghost ℓ_new fun ℓ hℓ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hℓ; exact hfw.2.1 p hp),
          fun c' hc' => by rw [hrc, List.mem_map] at hc'; rcases hc' with ⟨c, hc, rfl⟩; rw [hrl]; exact List.mem_map_of_mem (hw_w.2.2.2.2.2.2.1 c hc),
          fun p' hp' hnc => by
            rw [hrl, List.mem_map] at hp'; rcases hp' with ⟨p, hp, rfl⟩
            have hpn : p ∉ w.retCollected := fun hm => hnc (by rw [hrc]; exact List.mem_map_of_mem hm)
            rcases hw_w.2.2.2.2.2.2.2.1 p hp hpn with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, h1, h2⟩
            · have hne : p.1 ≠ ℓ_new := fun he => hfresh_n (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan, he]⟩⟩)))
              refine Or.inl ⟨A, hA, hid.trans ho.symm, sn, ?_⟩
              dsimp only [ren_g]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hsn
            · exact Or.inr ⟨tr r hr, by rw [hr_eq]; exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩,
                (htr r hr).1.trans (h1 ▸ rfl), (htr r hr).2.2.2.2.trans h2⟩,
          by simpa [List.map_map, Function.comp_def] using
              ih (fun z hz => tw' z (.tail _ hz)) (fun z hz => htw' z (.tail _ hz)) (fun z hz => hfrw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
    rw [hw_eq]
    exact haux bag₁.wands tw htw hnot_bag.1 hwl
  refine ⟨fun w' hw' p' hp' hnc => ?_, ⟨hnd_r', fun r' hr' => ?_⟩, fun A hA => ?_, hwl'⟩
  · rw [hw_eq] at hw'; simp only [List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; rw [(htw w hw).2.2.2] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
    dsimp only; rw [show (if p.ℓ_in == ℓ_new then ℓ_ghost else p.ℓ_in) = ren_g p.ℓ_in from rfl, hren_act w hw p hp hnc]
    exact hpk w hw p hp hnc
  · rw [hr_eq] at hr'; simp only [List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
    rcases hr' with ⟨r, hr, rfl⟩; obtain ⟨hnc, hsm⟩ := hrrel r hr
    have hrt := htr r hr
    refine ⟨fun hc => ?_, ?_⟩
    · rw [hrt.1] at hc; split at hc
      · exact hfresh_g ((mem_allLoans_iff_containsLoan Ω_args ℓ_ghost).mp (by rw [mem_allLoans_iff_containsLoan]; exact hc))
      · exact hnc hc
    · rw [hrt.1, hcanc₁_ren r.ℓ_root (hnot_bag.2 r hr), hrt.2.2.2.1, hrt.2.2.2.2]; exact hsm
  · obtain ⟨hnop, hl1, hl2, hloop⟩ := hf A hA
    refine ⟨hnop, hl1, hl2, fun idx e he => ?_⟩; have h0 := hloop idx e he
    cases e with
    | borrowShr ℓ_in _ =>
      refine ⟨fun w' hw' p' hp' hnc ha hi => ?_, ?_⟩
      · rw [hw_eq] at hw'; simp only [List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
        rcases hw' with ⟨w, hw, rfl⟩; rw [(htw w hw).2.2.2] at hp'; rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        dsimp only at hnc ha hi ⊢
        rw [show (if p.ℓ_in == ℓ_new then ℓ_ghost else p.ℓ_in) = ren_g p.ℓ_in from rfl, hren_act w hw p hp hnc]
        exact h0.1 w hw p hp hnc ha hi
      · rw [hpark_frac_eq₁ A.id idx]; exact h0.2
    | _ => exact h0

private theorem call_evac_absSide_no_step
    {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId}
    (absSideEr : AbsShrSidecar T GF Eff pc env γt)
    (ℓ_ghost ℓ_new : LLBC.Loan) (done : List LLBC.Loan)
    (L₀_tr : ∀ s ∈ absSideEr.entries, LLBC.Loan → LLBC.Loan)
    (hL₀_new : ∀ s (hs : s ∈ absSideEr.entries), L₀_tr s hs ℓ_ghost = s.L₀ ℓ_new)
    (hL₀_ne : ∀ s (hs : s ∈ absSideEr.entries) ℓ, ℓ ≠ ℓ_ghost → L₀_tr s hs ℓ = s.L₀ ℓ)
    (habsEr_root : ∀ s ∈ absSideEr.entries, s.ℓ_root ≠ ℓ_ghost)
    (habsEr_snap : ∀ s ∈ absSideEr.entries, s.snap.containsLoan ℓ_ghost = false)
    (habsEr_sb : ∀ s ∈ absSideEr.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_ghost = false ∧ entry.inner.containsLoan ℓ_ghost = false)
    (hne_gn : ℓ_ghost ≠ ℓ_new)
    (hnot_done : ∀ ℓ ∈ done, ℓ ≠ ℓ_ghost)
    (hsub : ∀ s ∈ absSideEr.entries, s.ℓ_root ≠ ℓ_new ∧
      ∀ ℓ ∈ done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
        ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
          entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) :
    ∀ s ∈ (absSideEr.retargetRoot ℓ_ghost ℓ_new L₀_tr hL₀_new hL₀_ne habsEr_root habsEr_snap habsEr_sb).entries,
      ∀ ℓ ∈ ℓ_new :: done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
        ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
          entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false := fun s hs ℓ hℓ => by
  rw [AbsShrSidecar.retargetRoot, List.mem_map] at hs
  rcases hs with ⟨⟨s₀, hs₀⟩, _, rfl⟩
  have hm₀ := hsub s₀ hs₀
  have hno₀ : s₀.ℓ_root ≠ ℓ_new := hm₀.1
  rcases List.mem_cons.mp hℓ with rfl | hd
  · refine ⟨by dsimp only [AbsShrSidecarEntry.substLoan]; rw [beq_false_of_ne hno₀]; exact hno₀,
      osis_substLoan_val_ne_of_ne hne_gn s₀.snap, fun σ entry _ hg => ?_⟩
    dsimp only [AbsShrSidecarEntry.substLoan] at hg
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
    rcases hg with ⟨e₀, _, rfl⟩
    exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym,
      call_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
  · have h0 := hm₀.2 ℓ hd
    have hne_gℓ : ℓ_ghost ≠ ℓ := (hnot_done ℓ hd).symm
    refine ⟨by dsimp only [AbsShrSidecarEntry.substLoan]; rw [beq_false_of_ne hno₀]; exact h0.1,
      Bool.eq_false_iff.mpr fun hc => ?_, fun σ entry hsb hg => ?_⟩
    · obtain ⟨ℓ₀, h1, heq⟩ := os_val_substLoan_containsLoan_rev_core ℓ_ghost ℓ_new ℓ s₀.snap hc
      by_cases h0n : ℓ₀ = ℓ_new
      · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
      · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rw [h0.2.1] at h1; cases h1
    · dsimp only [AbsShrSidecarEntry.substLoan] at hsb hg
      rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
      rcases hg with ⟨e₀, hg₀, rfl⟩
      have hsb0 : s₀.snap.containsSymB σ = true := by
        suffices haux : ∀ (v : SymVal), (v.substLoan ℓ_ghost ℓ_new).containsSymB σ = true → v.containsSymB σ = true from
          haux s₀.snap hsb
        intro v hsb'; induction v using SymVal.ind with
        | symB _ _ => simpa [SymVal.substLoan, SymVal.containsSymB] using hsb'
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          simpa [SymVal.substLoan, SymVal.containsSymB] using ih (by simpa [SymVal.substLoan, SymVal.containsSymB] using hsb')
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          simp only [SymVal.substLoan, call_evac_map_attach_fn, SymVal.containsSymB,
            List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map] at hsb' ⊢
          rcases hsb' with ⟨_, ⟨f, hf, rfl⟩, hc⟩; exact ⟨f, hf, ih f hf hc⟩
        | _ => simp [SymVal.substLoan, SymVal.containsSymB] at hsb'
      have h0_sb := h0.2.2 σ e₀ hsb0 hg₀
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
      · obtain ⟨ℓ₀, h1, heq⟩ := os_val_substLoan_containsLoan_rev_core ℓ_ghost ℓ_new ℓ e₀.valSym hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq
          rw [h0_sb.1] at h1; cases h1
      · obtain ⟨ℓ₀, h1, heq⟩ := call_evac_inner_containsLoan_rev ℓ_ghost ℓ_new ℓ e₀.inner hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq
          rw [h0_sb.2] at h1; cases h1

private theorem call_evac_coreBody_pure_invs
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr₀ : StackFrame (BasicMem T)}
    {Ω_args : SymState} {env₁ : SymExecEnv sc.ctx}
    (wc₁ : CharonStateWitCore sc γt Ω_args env₁) :
    CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁ ⊢@{IProp GF}
      ⌜SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
          Ω_args wc₁.Γ wc₁.Γ_symB wc₁.S wc₁.L env₁ wc₁.vals_symB wc₁.extShrLoans ∧
        ExtRootLoanMapInj sc.ext Ω_args sc.sglob wc₁.L ∧
        AllShrRefLoansPinned Ω_args wc₁.Γ_symB wc₁.S wc₁.L wc₁.ledSnaps wc₁.complSyms ∧
        UnsizeReadyInv sc.ctx wc₁.slotRes wc₁.L wc₁.U Ω_args ∧
        SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_args wc₁.Γ wc₁.Γ_symB wc₁.vals_symB env₁ ∧
        CallShrWandsBag.symBFreeCoherent wc₁.Γ_symB wc₁.Γ_symB_free wc₁.callShrBag ∧
        CallShrWandsBag.fAbsFreeCoherent Ω_args wc₁.F_abs wc₁.F_abs_free wc₁.callShrBag⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁ := by
  unfold CharonStateCoreBody
  iintro ⟨%hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hsymBFree, hfAbsFree⟩,
    #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, HshrDag, Hbag, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  isplitr; · ipureintro; exact ⟨hcoh, hinj, hpin_all, huns, hsbLeaf, hsymBFree, hfAbsFree⟩
  isplitr; · ipureintro; exact hcoh
  isplitr; · ipureintro; exact hinj
  isplitr; · ipureintro; exact ⟨hwire, hpin_all, huns, hsbLeaf, hsymBFree, hfAbsFree⟩
  iframe Hsglob Hloc Han Hpoly HanM Hbdp Hdag HshrDag Hbag Hstat Hdyn Hcomp Hlb Hret

private theorem call_evac_coreBody_step
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {γt : LLBCThreadId} {γf : GName} {fr₀ : StackFrame (BasicMem T)}
    {Ω_args : SymState} {env₁ : SymExecEnv sc.ctx}
    (wc₁ wc₁' : CharonStateWitCore sc γt Ω_args env₁)
    {L' : LLBC.Loan → LLBC.Loan} {ℓ_ghost ℓ_new : LLBC.Loan}
    (hL'_eq : wc₁'.L = L')
    (hΓ_eq : wc₁'.Γ = wc₁.Γ)
    (hΓB_eq : wc₁'.Γ_symB = wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new)
    (hΓBf_eq : wc₁'.Γ_symB_free = wc₁.Γ_symB_free.substLoan ℓ_ghost ℓ_new)
    (_hvsb_eq : wc₁'.vals_symB = wc₁.vals_symB)
    (hS_eq : wc₁'.S = wc₁.S)
    (hanTy_eq : wc₁'.anonTy? = wc₁.anonTy?)
    (hanApp_eq : wc₁'.anonApp? = wc₁.anonApp?)
    (hFl_eq : wc₁'.F_loc = wc₁.F_loc)
    (hFa_eq : wc₁'.F_anon = wc₁.F_anon)
    (hFab_eq : wc₁'.F_abs = wc₁.F_abs)
    (hFabf_eq : wc₁'.F_abs_free = wc₁.F_abs_free)
    (hcs_eq : wc₁'.complSyms = wc₁.complSyms)
    (hll_eq : wc₁'.llbcLoc = wc₁.llbcLoc)
    (hla_eq : wc₁'.llbcAnon = wc₁.llbcAnon)
    (hsr_eq : wc₁'.slotRes = wc₁.slotRes)
    (hU_eq : wc₁'.U = wc₁.U)
    (hectx_eq : wc₁'.ectx = wc₁.ectx)
    (hed_eq : wc₁'.edges = wc₁.edges)
    (hsrq_eq : wc₁'.shrReqs = wc₁.shrReqs)
    (hlt_eq : wc₁'.loanTy? = wc₁.loanTy?)
    (_hls_eq : wc₁'.ledSnaps = wc₁.ledSnaps)
    (hpp_eq : wc₁'.placePin = wc₁.placePin)
    (hext_eq : wc₁'.extShrRetired = wc₁.extShrRetired)
    (_hextl_eq : wc₁'.extShrLoans = wc₁.extShrLoans)
    (hstat_eq : wc₁'.statRes.inv = wc₁.statRes.inv)
    (hfresh_g : Ω_args.LoanFresh ℓ_ghost)
    (hL'_ghost : L' ℓ_ghost = wc₁.L ℓ_new)
    (hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = wc₁.L ℓ)
    (hL'_args : ∀ ℓ ∈ Ω_args.allLoans, L' ℓ = wc₁.L ℓ)
    (hnot_drop : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_ghost)
    (hfr_sb_g : ∀ σ e, wc₁.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (hfr_sbf_g : ∀ σ e, wc₁.Γ_symB_free.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_args wc₁'.Γ wc₁'.Γ_symB wc₁'.S wc₁'.L env₁ wc₁'.vals_symB wc₁'.extShrLoans)
    (hinj' : ExtRootLoanMapInj sc.ext Ω_args sc.sglob wc₁'.L)
    (hpin_all' : AllShrRefLoansPinned Ω_args wc₁'.Γ_symB wc₁'.S wc₁'.L wc₁'.ledSnaps wc₁'.complSyms)
    (huns' : UnsizeReadyInv sc.ctx wc₁'.slotRes wc₁'.L wc₁'.U Ω_args)
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_args wc₁'.Γ wc₁'.Γ_symB wc₁'.vals_symB env₁)
    (hsymBf' : CallShrWandsBag.symBFreeCoherent wc₁'.Γ_symB wc₁'.Γ_symB_free wc₁'.callShrBag)
    (hfAbsf' : CallShrWandsBag.fAbsFreeCoherent Ω_args wc₁'.F_abs wc₁'.F_abs_free wc₁'.callShrBag)
    (hbag₁_inv : wc₁.callShrBag.inv ⊢@{IProp GF} wc₁'.callShrBag.inv)
    (hDynTrans₁ : wc₁.dynStatRes.inv ⊢@{IProp GF} wc₁'.dynStatRes.inv)
    (hret_relays : ∀ rel₁ ∈ wc₁.callShrBag.relays, rel₁.pin.isCallRetHi = false →
      ∃ rel₂ ∈ wc₁'.callShrBag.relays, rel₂.ℓ_phys = rel₁.ℓ_phys ∧ rel₂.q_tot = rel₁.q_tot ∧ rel₂.pin = rel₁.pin) :
    CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁ ⊢@{IProp GF}
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁' := by
  have hloc_fr : ∀ x s, Ω_args.getLocal? x = some s → s.containsLoan ℓ_ghost = false := fun x s hx => by
    cases s with | dead _ => simp [LocalSlot.containsLoan] | live v =>
      exact Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
  have han_fr : ∀ u v, Ω_args.getAnon? u = some v → v.containsLoan ℓ_ghost = false := fun u v hu =>
    Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
  unfold CharonStateCoreBody
  iintro ⟨_, _, %⟨hwire, _⟩, #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, HshrDag, Hbag, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  iunfold InterpAbsDag at Hdag
  icases Hdag with ⟨%hd, HdagL⟩
  ihave Hdag0 : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt
      wc₁.slotRes wc₁.U wc₁.ectx wc₁.edges wc₁.F_abs Ω_args env₁ $$ [HdagL]
  · unfold InterpAbsDag; isplitr; { ipureintro; exact hd }; iexact HdagL
  have hsr' : SlotResEraseCoherent sc.ctx wc₁.slotRes L' wc₁.U (· ∈ Ω_args.allLoans) :=
    ⟨hd.2.2.2.2.2.1.1, fun ℓ e₁ e₂ len hact h1 h2 h3 h4 h5 hlen hcast =>
      hd.2.2.2.2.2.1.2 ℓ e₁ e₂ len hact h1 h2 h3 h4 (by rw [← hL'_args ℓ hact]; exact h5) hlen hcast⟩
  have hU_abs : ∀ A ∈ Ω_args.abs, ∀ ℓ τ,
      (.loanMut ℓ τ ∈ A.entries ∨ (∃ v, .borrowMut ℓ v ∈ A.entries ∧ v.absBorrowMutPointeeTy? = some τ)) →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → wc₁.U (wc₁.L ℓ) = wc₁.U (L' ℓ) := by
    intro A hA ℓ τ hor _
    have hl : ℓ ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
      by rcases hor with hm | ⟨v, hm, _⟩ <;> exact List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoan]⟩⟩)))
    rw [hL'_args ℓ hl]
  ihave Hdag' := InterpAbsDag_congr_ctx wc₁.Γ wc₁.Γ wc₁.Γ_symB (wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new) wc₁.S wc₁.S
    (fun ℓ hℓ => (hL'_args ℓ hℓ).symm) hsr' hU_abs $$ Hdag0
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hectx_eq ▸ hwire, hpin_all', huns', hsbLeaf', hsymBf', hfAbsf'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · rw [hL'_eq, hΓ_eq, hΓB_eq, hS_eq, hFl_eq, hll_eq]
    suffices hloc' :
        OwnLocalSlots sc.env wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt γf fr₀ sc.localTy? sc.localPty? sc.argCount
            wc₁.F_loc sc.dropRoot? wc₁.llbcLoc Ω_args ⊢@{IProp GF}
          OwnLocalSlots sc.env L' wc₁.Γ (wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new) wc₁.S γt γf fr₀ sc.localTy? sc.localPty? sc.argCount
            wc₁.F_loc sc.dropRoot? wc₁.llbcLoc Ω_args from by iapply hloc'; iexact Hloc
    unfold OwnLocalSlots
    apply BigSepL.bigSepL_mono; intro _ ⟨x, s⟩ hm
    have hx := (Ω_args.getLocal?_eq_some_iff_mem_toList x s).mpr (List.mem_of_getElem? hm)
    have hfr_s := hloc_fr x s hx
    unfold OwnLocalSlot
    by_cases hdg : x = 1 ∧ sc.dropRoot?.isSome
    · simp only [ite_eq_left hdg]
      cases hdr : sc.dropRoot? with
      | none => simp [hdr] at hdg
      | some cfg =>
        refine (BI.sep_congr .rfl ?_).1
        unfold DropGlueRootSlot
        rw [hL'_ne cfg.ptrLoan (hnot_drop cfg hdr)]
        refine BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
        cases s with
        | dead _ => exact .rfl
        | live v =>
          cases v with
          | borrowMut ℓ v_in =>
            refine BI.sep_congr .rfl (BI.exists_congr fun v_in_llbc => BI.sep_congr .rfl ?_)
            simp only [LocalSlot.containsLoan, SymVal.containsLoan, Bool.or_eq_false_iff] at hfr_s
            exact (call_ownValLoanFrac_evacLoan_symB sc.env wc₁.Γ wc₁.Γ_symB wc₁.S γt
              ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wc₁.F_loc 1) v_in cfg.innerSymTy v_in_llbc hfr_s.2).symm
          | _ => exact .rfl
    · simp only [ite_eq_right hdg]
      cases sc.localTy? x with
      | none => exact .rfl
      | some τ_x =>
        cases sc.localPty? x with
        | none => exact .rfl
        | some pty =>
          cases s with
          | dead _ => exact .rfl
          | live v =>
            refine (BI.exists_congr fun id => BI.exists_congr fun ba => BI.exists_congr fun sz =>
              BI.exists_congr fun al => BI.exists_congr fun rty =>
              BI.sep_congr .rfl (BI.sep_congr .rfl (BI.sep_congr .rfl ?_))).1
            exact (call_ownValLoanFrac_evacLoan_symB sc.env wc₁.Γ wc₁.Γ_symB wc₁.S γt
              ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wc₁.F_loc x) v _ (wc₁.llbcLoc x) hfr_s).symm
  isplitl [Han]
  · rw [hL'_eq, hΓ_eq, hΓB_eq, hS_eq, hanTy_eq, hFa_eq, hla_eq]
    suffices han' :
        OwnAnonSlots sc.env wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt wc₁.anonTy? wc₁.F_anon wc₁.llbcAnon Ω_args ⊢@{IProp GF}
          OwnAnonSlots sc.env L' wc₁.Γ (wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new) wc₁.S γt wc₁.anonTy? wc₁.F_anon wc₁.llbcAnon Ω_args from by
      iapply han'; iexact Han
    unfold OwnAnonSlots
    apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
    have hu := (Ω_args.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
    unfold OwnAnonSlot
    cases wc₁.anonTy? u with
    | none => exact .rfl
    | some τ_a =>
      exact (call_ownValLoanFrac_evacLoan_symB sc.env wc₁.Γ wc₁.Γ_symB wc₁.S γt
        ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g (wc₁.F_anon u) v τ_a (wc₁.llbcAnon u) (han_fr u v hu)).2
  isplitl [Hpoly]; · rw [hanTy_eq, hanApp_eq, hla_eq]; iexact Hpoly
  isplitl [HanM]
  · rw [hL'_eq, hsr_eq, hU_eq, hanTy_eq, hpp_eq, hanApp_eq, hla_eq]
    iapply call_anonMutPayloads_congr_vals sc.env sc.ctx sc.bridge γt wc₁.slotRes wc₁.U
      sc.opaqueAdts sc.sglobSig wc₁.anonTy? wc₁.placePin wc₁.anonApp? wc₁.llbcAnon
      (fun ℓ hℓ => (hL'_args ℓ hℓ).symm) rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
    iexact HanM
  isplitr; · rw [hll_eq, hla_eq]; iexact Hbdp
  isplitl [Hdag']
  · rw [hL'_eq, hΓ_eq, hΓB_eq, hS_eq, hsr_eq, hU_eq, hectx_eq, hed_eq, hFab_eq]; iexact Hdag'
  isplitl [HshrDag]
  · rw [hL'_eq, hΓ_eq, hΓBf_eq, hS_eq, hsrq_eq, hFabf_eq]
    iapply (call_interpAbsShrDagEager_evacFreshLoan sc.env wc₁.Γ wc₁.Γ_symB_free wc₁.S γt
      wc₁.shrReqs wc₁.F_abs_free Ω_args ℓ_ghost ℓ_new hfresh_g hL'_ghost hL'_ne hfr_sbf_g)
    iexact HshrDag
  isplitl [Hbag]; · iapply hbag₁_inv; iexact Hbag
  isplitl [Hstat]; · rw [hstat_eq]; iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans₁; iexact Hdyn
  isplitl [Hcomp]
  · rw [hL'_eq, hΓB_eq, hS_eq, hcs_eq]
    suffices hcomp_tr :
        ComplSymsTokBag sc.env.krate wc₁.L wc₁.Γ_symB wc₁.S γt wc₁.complSyms ⊢@{IProp GF}
          ComplSymsTokBag sc.env.krate L' (wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new) wc₁.S γt wc₁.complSyms from by
      iapply hcomp_tr; iexact Hcomp
    unfold ComplSymsTokBag; apply BigSepL.bigSepL_mono; intro _ σ _
    unfold ComplSymTokEntry; rw [SymBValEnv.get?_substLoan]
    cases hget : wc₁.Γ_symB.get? σ with
    | none => exact .rfl
    | some entry =>
      dsimp only [Option.map_some]
      have hfg := hfr_sb_g σ entry hget
      have hbr1 : entry.valSym.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
        have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfg.1] at hc; cases hc
      have hbr2 : entry.inner.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
        have hc := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfg.2] at hc; cases hc
      rw [symBInnerTokBag_substLoan sc.env.krate wc₁.S γt [.erased] entry ℓ_ghost ℓ_new hL'_ghost hL'_ne hbr2]
      dsimp only [SymBValEntry.substLoan]
      rw [typedValShrTokBag_substLoan sc.env.krate wc₁.S γt [.erased] entry.fracMap ℓ_ghost ℓ_new hL'_ghost hL'_ne
        entry.valSym entry.origTy hbr1]
  rw [hlt_eq]
  isplitr; · iexact Hlb
  rw [hext_eq, hectx_eq]
  iapply (CharonExtRetInv_congr hret_relays)
  iexact Hret

private theorem call_evac_extShrLoans_none_of_loanFresh_pending
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState} {pending : List SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hsub : ∀ ℓ ty, extShrLoans[ℓ]? = some ty → ℓ ∈ ext.shrLoans)
    {ℓ : LLBC.Loan} (hfresh : Ω.LoanFresh ℓ) :
    extShrLoans[ℓ]? = none := by
  cases h : extShrLoans[ℓ]? with
  | none => rfl
  | some ty =>
    exfalso
    obtain ⟨A, hA, _, hbor⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ (hsub ℓ ty h)
    rw [pushPendingAnons_abs] at hA
    rw [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbor
    obtain ⟨e, he, hce⟩ := hbor
    exact hfresh (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr
      ⟨e, he, by cases e <;> simp_all [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan, SymVal.containsLoan_of_containsBorrowShrRes]⟩⟩)))

private theorem call_evac_uniqueLoanDefs_of_pending
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState} {pending : List SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending) :
    Ω.UniqueLoanDefs := by
  rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]
  intro ℓ
  have hle := (nodup_iff_count_le_one _).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.count_allLoanDefs_eq, pushPendingAnons_locals, pushPendingAnons_abs,
    SymState.getStaticLoan?, pushPendingAnons_staticLoans, pushPendingAnons_count_anons, pushPendingAnons_count_anons] at hle
  rw [SymState.count_allLoanDefs_eq, SymState.getStaticLoan?]
  omega

/-- Single-loan evacuation at `Ω_args` / `Ω_preArgs` for `(wit₀, wc₁)` in `stmtSound_callFlat`. -/
theorem call_evacuateOneFreshLoan
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr₀ : StackFrame (BasicMem T))
    (Ω_preArgs Ω_args : SymState) (env₀ env₁ : SymExecEnv sc.ctx)
    (wit₀ : CharonStateWit sc γt Ω_preArgs env₀)
    (wc₁ : CharonStateWitCore sc γt Ω_args env₁)
    (F_args : Nat → BorShrFracMap) (argVals : List SymVal) (inputTys : List SymTy)
    (a_args : rightProdType (inputTys.map sc.ctx.carrier))
    (mrArgs : List (MrValue × _root_.MiniRust.Ty))
    (guardSyms : List SymId) (done avoidLoans : List LLBC.Loan)
    {ℓ_new : LLBC.Loan}
    (hwf_args : StateWFWithPending krate sc.opaqueAdts sc.ext Ω_args argVals)
    (hfresh_n : Ω_args.LoanFresh ℓ_new)
    (h_args_abs : Ω_args.abs = Ω_preArgs.abs)
    (h_loc_hosted : ∀ ℓ_r, SymHoleHostedLoanShr Ω_args ℓ_r ↔ SymHoleHostedLoanShr Ω_preArgs ℓ_r)
    (h_args_loans_pre : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω_preArgs.allLoans)
    (h_eq_w : wc₁.L = wit₀.L ∧
      (∀ σ ∈ Ω_args.allSyms, wc₁.Γ.get? σ = wit₀.Γ.get? σ) ∧
      (∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e → ∀ σ',
        (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc₁.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      wc₁.Γ_symB = wit₀.Γ_symB ∧
      wc₁.Γ_symB_free = wit₀.Γ_symB_free ∧
      (∀ ℓ pin, wit₀.S.get? ℓ = some pin → wc₁.S.get? ℓ = some pin) ∧
      wc₁.F_abs = wit₀.F_abs ∧ wc₁.F_abs_free = wit₀.F_abs_free ∧
      wc₁.shrReqs = wit₀.shrReqs ∧ wc₁.complSyms = wit₀.complSyms ∧
      wc₁.ledSnaps = wit₀.ledger.entries.map (·.snap) ∧
      wc₁.localShrSide = wit₀.localShrSide ∧ wc₁.absShrSide = wit₀.absShrSide ∧
      (wc₁.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        wit₀.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
      (wc₁.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        wit₀.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
      (∀ ℓ, wc₁.callShrBag.cancelledFracSym ℓ = wit₀.callShrBag.cancelledFracSym ℓ) ∧
      wc₁.callShrBag.addrPins = wit₀.callShrBag.addrPins)
    (h_sb_sym_evac : ∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (h_done : (∀ σ e, wc₁.Γ_symB.get? σ = some e → ∀ ℓ ∈ done, e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
      (∀ σ e, wc₁.Γ_symB_free.get? σ = some e → ∀ ℓ ∈ done, e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
      (∀ s ∈ wc₁.localShrSide.entries, ∀ ℓ ∈ done, s.ℓ_root ≠ ℓ) ∧
      (∀ s ∈ wc₁.absShrSide.entries, ∀ ℓ ∈ done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
        ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
          entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) ∧
      (∀ w ∈ wc₁.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ∉ done) ∧
        (∀ p ∈ w.retCollected, p.1 ∉ done) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ∉ done)) ∧
      (∀ r ∈ wc₁.callShrBag.relays, r.ℓ_root ∉ done))
    (h_wit0_inv : (∀ e ∈ wit₀.ledger.entries, e.q_ret.isSome = true) ∧
      wit₀.localShrSide.Covers wit₀.ledger (some wit₀.callShrBag.addrPins) ∧
      wit₀.absShrSide.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) ∧
      wit₀.callShrBag.subpins = [] ∧
      (∀ σ e, Ω_preArgs.containsSymB σ → wit₀.Γ_symB.get? σ = some e →
        (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (wit₀.L ℓ)).isSome = true) ∧
        (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          (wit₀.S.get? (wit₀.L ℓ)).isSome = true)) ∧
      (∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
        (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (wit₀.L ℓ)).isSome = true))
    (hsb_old : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
        ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans))
    (h_sum_phys_args : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args wc₁.Γ_symB wc₁.L
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_p wc₁.complSyms +
      callArgListShrFracSum wc₁.S.ownsSnapFn wc₁.L F_args 0 argVals ℓ_p =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms)
    (h_sum_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
      (∀ eg ∈ sc.sglob.entries, wc₁.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) sc.env.krate Ω_args wc₁.Γ_symB
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms +
      callArgListShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id F_args 0 argVals ℓ_v =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (h_res_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateResOnlyFracSum wc₁.S.ownsSnapFn Ω_args id wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v =
      stateResOnlyFracSum wit₀.S.ownsSnapFn Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v)
    (h_symB_loc_args : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0)
    (h_symB_an_args : ∀ ℓ_p,
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0) :
    CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁ -∗
    wit₀.ledger.inv -∗ wit₀.absLedger.inv -∗
    CallArgValListRes sc.env sc.ctx sc.bridge wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt wc₁.loanTy? wc₁.U
      F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs -∗
    ∃ (wit₀' : CharonStateWit sc γt Ω_preArgs env₀)
      (wc₁' : CharonStateWitCore sc γt Ω_args env₁),
      ⌜(∀ ℓ ∈ Ω_args.allLoans, wc₁'.L ℓ = wc₁.L ℓ) ∧
       (∀ ℓ ∈ Ω_preArgs.allLoans, wc₁'.L ℓ = wc₁.L ℓ) ∧
       wc₁'.L = wit₀'.L ∧
       (∀ σ ∈ Ω_args.allSyms, wc₁'.Γ.get? σ = wit₀'.Γ.get? σ) ∧
       (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ σ',
         (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
         wc₁'.Γ.get? σ' = wit₀'.Γ.get? σ') ∧
       wc₁'.Γ_symB = wit₀'.Γ_symB ∧
       wc₁'.Γ_symB_free = wit₀'.Γ_symB_free ∧
       (∀ ℓ pin, wit₀'.S.get? ℓ = some pin → wc₁'.S.get? ℓ = some pin) ∧
       wc₁'.F_abs = wit₀'.F_abs ∧ wc₁'.F_abs_free = wit₀'.F_abs_free ∧
       wc₁'.shrReqs = wit₀'.shrReqs ∧ wc₁'.complSyms = wit₀'.complSyms ∧
       wc₁'.ledSnaps = wit₀'.ledger.entries.map (·.snap) ∧
       wc₁'.localShrSide = wit₀'.localShrSide ∧ wc₁'.absShrSide = wit₀'.absShrSide ∧
       (wc₁'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
         wit₀'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
       (wc₁'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
         wit₀'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
       (∀ ℓ, wc₁'.callShrBag.cancelledFracSym ℓ = wit₀'.callShrBag.cancelledFracSym ℓ) ∧
       wc₁'.callShrBag.addrPins = wit₀'.callShrBag.addrPins ∧
       wc₁'.Γ = wc₁.Γ ∧ wc₁'.vals_symB = wc₁.vals_symB ∧ wc₁'.S = wc₁.S ∧
       wc₁'.anonTy? = wc₁.anonTy? ∧ wc₁'.anonApp? = wc₁.anonApp? ∧
       wc₁'.F_loc = wc₁.F_loc ∧ wc₁'.F_anon = wc₁.F_anon ∧ wc₁'.F_abs = wc₁.F_abs ∧
       wc₁'.F_abs_free = wc₁.F_abs_free ∧ wc₁'.complSyms = wc₁.complSyms ∧
       wc₁'.llbcLoc = wc₁.llbcLoc ∧ wc₁'.llbcAnon = wc₁.llbcAnon ∧
       wc₁'.slotRes = wc₁.slotRes ∧ wc₁'.U = wc₁.U ∧ wc₁'.ectx = wc₁.ectx ∧
       wc₁'.edges = wc₁.edges ∧ wc₁'.shrReqs = wc₁.shrReqs ∧ wc₁'.loanTy? = wc₁.loanTy? ∧
       wc₁'.ledSnaps = wc₁.ledSnaps ∧ wc₁'.extShrRetired = wc₁.extShrRetired ∧
       wc₁'.placePin = wc₁.placePin ∧ wc₁'.extShrLoans = wc₁.extShrLoans ∧
       wc₁'.callShrBag.addrPins = wc₁.callShrBag.addrPins ∧
       wit₀'.U = wit₀.U ∧ wit₀'.extShrRetired = wit₀.extShrRetired ∧
       wit₀'.callShrBag.addrPins = wit₀.callShrBag.addrPins ∧
       (wit₀'.ledger.entries.map (·.ℓ_phys) = wit₀.ledger.entries.map (·.ℓ_phys)) ∧
       (wit₀'.absLedger.entries.map (·.ℓ_phys) = wit₀.absLedger.entries.map (·.ℓ_phys)) ∧
       (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
         e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) ∧
       (∀ σ e, wc₁'.Γ_symB.get? σ = some e → ∀ ℓ ∈ ℓ_new :: done,
         e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
       (∀ σ e, wc₁'.Γ_symB_free.get? σ = some e → ∀ ℓ ∈ ℓ_new :: done,
         e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
       (∀ s ∈ wc₁'.localShrSide.entries, ∀ ℓ ∈ ℓ_new :: done, s.ℓ_root ≠ ℓ) ∧
       (∀ s ∈ wc₁'.absShrSide.entries, ∀ ℓ ∈ ℓ_new :: done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
         ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
           entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) ∧
       (∀ w ∈ wc₁'.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ∉ ℓ_new :: done) ∧
         (∀ p ∈ w.retCollected, p.1 ∉ ℓ_new :: done) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ∉ ℓ_new :: done)) ∧
       (∀ r ∈ wc₁'.callShrBag.relays, r.ℓ_root ∉ ℓ_new :: done) ∧
       (∀ e ∈ wit₀'.ledger.entries, e.q_ret.isSome = true) ∧
       wit₀'.localShrSide.Covers wit₀'.ledger (some wit₀'.callShrBag.addrPins) ∧
       wit₀'.absShrSide.Covers (wit₀'.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
         (some wit₀'.callShrBag.addrPins) ∧
       wit₀'.callShrBag.subpins = [] ∧
       (∀ σ e, Ω_preArgs.containsSymB σ → wit₀'.Γ_symB.get? σ = some e →
         (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
         (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
           (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true)) ∧
       (∀ sn ∈ wit₀'.ledger.entries.map (·.snap), ∀ ℓ,
         (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
         (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
       (∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁'.complSyms) → wc₁'.Γ_symB.get? σ = some entry →
         (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
           ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)) ∧
       (∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
         stateShrFracSumPhys wc₁'.S.ownsSnapFn sc.env.krate Ω_args wc₁'.Γ_symB wc₁'.L
           wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_p wc₁'.complSyms +
         callArgListShrFracSum wc₁'.S.ownsSnapFn wc₁'.L F_args 0 argVals ℓ_p =
         stateShrFracSumPhys wit₀'.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀'.Γ_symB wit₀'.L
           wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_p wit₀'.complSyms) ∧
       (∀ ℓ_v ∈ Ω_args.allLoans,
         (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
         (∀ eg ∈ sc.sglob.entries, wc₁'.L ℓ_v ≠ eg.staticLoan) →
         stateShrFracSumSym (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) sc.env.krate Ω_args wc₁'.Γ_symB
           wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v wc₁'.complSyms +
         callArgListShrFracSum (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) id F_args 0 argVals ℓ_v =
         stateShrFracSumSym (fun ℓ => wit₀'.S.ownsSnapFn (wit₀'.L ℓ)) sc.env.krate Ω_preArgs wit₀'.Γ_symB
           wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v wit₀'.complSyms) ∧
       (∀ ℓ_v ∈ Ω_args.allLoans,
         stateResOnlyFracSum wc₁'.S.ownsSnapFn Ω_args id wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v =
         stateResOnlyFracSum wit₀'.S.ownsSnapFn Ω_preArgs id wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v) ∧
       (∀ ℓ_p,
         (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
         ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
       (∀ ℓ_p,
         (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
         ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
       (∀ w' ∈ wc₁'.callShrBag.wands,
         (∀ p' ∈ w'.retLoans, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retLoans, wc₁'.L p'.1 = wc₁.L p.1) ∧
         (∀ p' ∈ w'.retCollected, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retCollected, wc₁'.L p'.1 = wc₁.L p.1) ∧
         (∀ p' ∈ w'.parkedIn, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.parkedIn, wc₁'.L p'.ℓ_in = wc₁.L p.ℓ_in)) ∧
       (wc₁'.callShrBag.relays.map (·.ℓ_phys) = wc₁.callShrBag.relays.map (·.ℓ_phys))⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁' ∗
      wit₀'.ledger.inv ∗ wit₀'.absLedger.inv ∗
      CallArgValListRes sc.env sc.ctx sc.bridge wc₁'.L wc₁'.Γ wc₁'.Γ_symB wc₁'.S γt wc₁'.loanTy? wc₁'.U
        F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs := by
  rcases h_eq_w with ⟨hL_eq, hΓ_args, hΓ_sb, hΓB_eq, hΓBf_eq, hS_mono, hFab_eq, hFabf_eq,
    hsrq_eq, hcs_eq, hls_eq, hlsd_eq, hasd_eq, hbw_eq, hbr_eq, hbc_eq, hba_eq⟩
  let absSideLoans := wc₁.absShrSide.entries.flatMap fun s =>
    s.ℓ_root :: s.ℓ_phys :: loansInVal s.snap ++
      s.Γ_symB₀.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ call_loansInInner e.inner
  let locSideLoans := wc₁.localShrSide.entries.flatMap fun s =>
    s.ℓ_root :: s.ℓ_phys :: loansInVal s.snap
  let statResLoans := wc₁.statRes.entries.map (·.1.1) ++ wit₀.statRes.entries.map (·.1.1)
  let sglobLoans := sc.sglob.entries.map (·.staticLoan)
  let dropLoans := match sc.dropRoot? with | some cfg => [cfg.ptrLoan] | none => []
  let dynLoans := wc₁.dynStatRes.entries.map (·.1.1) ++ wit₀.dynStatRes.entries.map (·.1.1)
  let extRetLoans := wc₁.extShrRetired.flatMap fun r => [r.1, r.2.1]
  let bagLoans := (wc₁.callShrBag.wands.flatMap fun w =>
      w.retLoans.map (·.1) ++ w.retCollected.map (·.1) ++ w.parkedIn.map (·.ℓ_in)) ++
    wc₁.callShrBag.relays.map (·.ℓ_root) ++
    (wit₀.callShrBag.wands.flatMap fun w =>
      w.retLoans.map (·.1) ++ w.retCollected.map (·.1) ++ w.parkedIn.map (·.ℓ_in)) ++
    wit₀.callShrBag.relays.map (·.ℓ_root)
  let sbLoans := wc₁.Γ_symB.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ call_loansInInner e.inner
  let sbfLoans := wc₁.Γ_symB_free.map.toList.flatMap fun (_, e) => loansInVal e.valSym ++ call_loansInInner e.inner
  let argLoans := argVals.flatMap loansInVal
  let ledLoans := wit₀.ledger.entries.flatMap fun e => e.ℓ_root :: loansInVal e.snap
  let absLedLoans := wit₀.absLedger.entries.map (·.ℓ_root)
  let allAvoidLoans := ℓ_new :: (done ++ avoidLoans ++ Ω_args.allLoans ++ Ω_preArgs.allLoans ++
    argLoans ++ ledLoans ++ absLedLoans ++ sbLoans ++ sbfLoans ++ bagLoans ++
    sc.ext.mutLoans ++ sc.ext.shrLoans ++ extRetLoans ++ statResLoans ++ sglobLoans ++ dropLoans ++
    dynLoans ++ locSideLoans ++ absSideLoans)
  let ℓ_ghost := listMaxNat allAvoidLoans + 1
  have hnot_mem : ℓ_ghost ∉ allAvoidLoans :=
    not_mem_of_listMaxNat_lt (Nat.lt_succ_self (listMaxNat allAvoidLoans))
  have hnot_ex : ∀ ℓ ∈ allAvoidLoans, ℓ_ghost ≠ ℓ := fun ℓ hℓ heq => hnot_mem (heq ▸ hℓ)
  have hne_gn : ℓ_ghost ≠ ℓ_new := hnot_ex ℓ_new (.head _)
  have hnot_done : ∀ ℓ ∈ done, ℓ ≠ ℓ_ghost := fun ℓ hℓ heq =>
    hnot_ex ℓ (by simp [allAvoidLoans, hℓ]) heq.symm
  have hfresh_g : Ω_args.LoanFresh ℓ_ghost := fun hc =>
    hnot_ex ℓ_ghost (by simp [allAvoidLoans, (mem_allLoans_iff_containsLoan Ω_args _).mpr hc]) rfl
  have hfresh_g_pre : Ω_preArgs.LoanFresh ℓ_ghost := fun hc =>
    hnot_ex ℓ_ghost (by simp [allAvoidLoans, (mem_allLoans_iff_containsLoan Ω_preArgs _).mpr hc]) rfl
  have hfr_sb_g : ∀ σ e, wc₁.Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false := fun σ e hg => by
    have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
    · have hm_sub : ℓ_ghost ∈ sbLoans :=
        List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩
      exact hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm_sub]) rfl
    · have hm_sub : ℓ_ghost ∈ sbLoans :=
        List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (call_mem_loansInInner_of_containsLoan hc)⟩
      exact hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm_sub]) rfl
  have hfr_sbf_g : ∀ σ e, wc₁.Γ_symB_free.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false := fun σ e hg => by
    have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
    refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
    · have hm_sub : ℓ_ghost ∈ sbfLoans :=
        List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩
      exact hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm_sub]) rfl
    · have hm_sub : ℓ_ghost ∈ sbfLoans :=
        List.mem_flatMap.mpr ⟨(σ, e), hm, List.mem_append_right _ (call_mem_loansInInner_of_containsLoan hc)⟩
      exact hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm_sub]) rfl
  have hnot_bag : (∀ w ∈ wc₁.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) ∧
      (∀ r ∈ wc₁.callShrBag.relays, r.ℓ_root ≠ ℓ_ghost) :=
    ⟨fun w hw =>
      ⟨fun p hp heq =>
        have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))⟩)))
        hnot_ex p.1 (by simp [allAvoidLoans, hm]) heq.symm,
       fun p hp heq =>
        have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩)))
        hnot_ex p.1 (by simp [allAvoidLoans, hm]) heq.symm,
       fun p hp heq =>
        have hm : p.ℓ_in ∈ bagLoans := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_right _ (List.mem_map_of_mem hp)⟩)))
        hnot_ex p.ℓ_in (by simp [allAvoidLoans, hm]) heq.symm⟩,
     fun r hr heq =>
      have hm : r.ℓ_root ∈ bagLoans := List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hr)))
      hnot_ex r.ℓ_root (by simp [allAvoidLoans, hm]) heq.symm⟩
  have hnot_bag₀ : (∀ w ∈ wit₀.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧
        (∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)) ∧
      (∀ r ∈ wit₀.callShrBag.relays, r.ℓ_root ≠ ℓ_ghost) :=
    ⟨fun w hw =>
      ⟨fun p hp heq =>
        have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))⟩))
        hnot_ex p.1 (by simp [allAvoidLoans, hm]) heq.symm,
       fun p hp heq =>
        have hm : p.1 ∈ bagLoans := List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))⟩))
        hnot_ex p.1 (by simp [allAvoidLoans, hm]) heq.symm,
       fun p hp heq =>
        have hm : p.ℓ_in ∈ bagLoans := List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨w, hw, List.mem_append_right _ (List.mem_map_of_mem hp)⟩))
        hnot_ex p.ℓ_in (by simp [allAvoidLoans, hm]) heq.symm⟩,
     fun r hr heq =>
      have hm : r.ℓ_root ∈ bagLoans := List.mem_append_right _ (List.mem_map_of_mem hr)
      hnot_ex r.ℓ_root (by simp [allAvoidLoans, hm]) heq.symm⟩
  have hnot_ext : ∀ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans, ℓ ≠ ℓ_ghost := fun ℓ hℓ heq => by
    rcases List.mem_append.mp hℓ with hm | hs
    · exact hnot_ex ℓ (by simp [allAvoidLoans, hm]) heq.symm
    · exact hnot_ex ℓ (by simp [allAvoidLoans, hs]) heq.symm
  have hnot_extRet : ∀ x ∈ wc₁.extShrRetired, ℓ_ghost ≠ x.1 ∧ ℓ_ghost ≠ x.2.1 := fun x hx =>
    ⟨have hm : x.1 ∈ extRetLoans := List.mem_flatMap.mpr ⟨x, hx, .head _⟩
     hnot_ex x.1 (by simp [allAvoidLoans, hm]),
     have hm : x.2.1 ∈ extRetLoans := List.mem_flatMap.mpr ⟨x, hx, .tail _ (.head _)⟩
     hnot_ex x.2.1 (by simp [allAvoidLoans, hm])⟩
  have hnot_stat1 : ∀ x ∈ wc₁.statRes.entries, x.1.1 ≠ ℓ_ghost := fun x hx heq =>
    have hm : x.1.1 ∈ statResLoans := List.mem_append_left _ (List.mem_map_of_mem hx)
    hnot_ex x.1.1 (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_stat0 : ∀ x ∈ wit₀.statRes.entries, x.1.1 ≠ ℓ_ghost := fun x hx heq =>
    have hm : x.1.1 ∈ statResLoans := List.mem_append_right _ (List.mem_map_of_mem hx)
    hnot_ex x.1.1 (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_sglob : ∀ e ∈ sc.sglob.entries, e.staticLoan ≠ ℓ_ghost := fun e he heq =>
    have hm : e.staticLoan ∈ sglobLoans := List.mem_map_of_mem he
    hnot_ex e.staticLoan (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_drop : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_ghost := fun cfg hcfg heq =>
    have hm : cfg.ptrLoan ∈ dropLoans := by simp [dropLoans, hcfg]
    hnot_ex cfg.ptrLoan (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_dyn1 : ∀ x ∈ wc₁.dynStatRes.entries, x.1.1 ≠ ℓ_ghost := fun x hx heq =>
    have hm : x.1.1 ∈ dynLoans := List.mem_append_left _ (List.mem_map_of_mem hx)
    hnot_ex x.1.1 (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_dyn0 : ∀ x ∈ wit₀.dynStatRes.entries, x.1.1 ≠ ℓ_ghost := fun x hx heq =>
    have hm : x.1.1 ∈ dynLoans := List.mem_append_right _ (List.mem_map_of_mem hx)
    hnot_ex x.1.1 (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_absSide_root : ∀ s ∈ wc₁.absShrSide.entries, s.ℓ_root ≠ ℓ_ghost := fun s hs heq =>
    have hm : s.ℓ_root ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .head _⟩
    hnot_ex s.ℓ_root (by simp [allAvoidLoans, hm]) heq.symm
  have hnot_absSide_snap : ∀ s ∈ wc₁.absShrSide.entries, s.snap.containsLoan ℓ_ghost = false := fun s hs =>
    Bool.eq_false_iff.mpr fun hc =>
      have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr
        ⟨s, hs, .tail _ (.tail _ (List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)))⟩
      hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm]) rfl
  have hnot_absSide_sb : ∀ s ∈ wc₁.absShrSide.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_ghost = false ∧ entry.inner.containsLoan ℓ_ghost = false :=
    fun s hs σ entry _ hg =>
      have hm_sb := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hg
      ⟨Bool.eq_false_iff.mpr fun hc =>
         have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .tail _ (.tail _
           (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, entry), hm_sb,
             List.mem_append_left _ ((mem_loansInVal_iff _ _).mpr hc)⟩)))⟩
         hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm]) rfl,
       Bool.eq_false_iff.mpr fun hc =>
         have hm : ℓ_ghost ∈ absSideLoans := List.mem_flatMap.mpr ⟨s, hs, .tail _ (.tail _
           (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(σ, entry), hm_sb,
             List.mem_append_right _ (call_mem_loansInInner_of_containsLoan hc)⟩)))⟩
         hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm]) rfl⟩
  have hnot_arg : ∀ v ∈ argVals, v.containsLoan ℓ_ghost = false := fun v hv =>
    Bool.eq_false_iff.mpr fun hc =>
      have hm : ℓ_ghost ∈ argLoans := List.mem_flatMap.mpr ⟨v, hv, (mem_loansInVal_iff _ _).mpr hc⟩
      hnot_ex ℓ_ghost (by simp [allAvoidLoans, hm]) rfl
  let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_ghost then wc₁.L ℓ_new else wc₁.L ℓ
  let Γ_symB' := wc₁.Γ_symB.substLoan ℓ_ghost ℓ_new
  let Γ_symB_free' := wc₁.Γ_symB_free.substLoan ℓ_ghost ℓ_new
  have hL'_ghost : L' ℓ_ghost = wc₁.L ℓ_new := by simp [L']
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = wc₁.L ℓ := fun ℓ hne => by simp [L', hne]
  have hL'_args : ∀ ℓ ∈ Ω_args.allLoans, L' ℓ = wc₁.L ℓ := fun ℓ hℓ =>
    hL'_ne ℓ fun heq => hfresh_g (heq ▸ (mem_allLoans_iff_containsLoan Ω_args ℓ).mp hℓ)
  have hL'_pre : ∀ ℓ ∈ Ω_preArgs.allLoans, L' ℓ = wc₁.L ℓ := fun ℓ hℓ =>
    hL'_ne ℓ fun heq => hfresh_g_pre (heq ▸ (mem_allLoans_iff_containsLoan Ω_preArgs ℓ).mp hℓ)
  have hsb'_no : ∀ σ e, Γ_symB'.get? σ = some e → ∀ ℓ ∈ ℓ_new :: done,
      e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false := fun σ e hg' ℓ hℓ => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, hg₀, rfl⟩
    rcases List.mem_cons.mp hℓ with rfl | hmem_d
    · exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym, call_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
    · have h0 := h_done.1 σ e₀ hg₀ ℓ hmem_d
      have hne_gℓ : ℓ_ghost ≠ ℓ := (hnot_done ℓ hmem_d).symm
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
      · obtain ⟨ℓ₀, h1, heq⟩ := os_val_substLoan_containsLoan_rev_core ℓ_ghost ℓ_new ℓ e₀.valSym hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rw [h0.1] at h1; cases h1
      · obtain ⟨ℓ₀, h1, heq⟩ := call_evac_inner_containsLoan_rev ℓ_ghost ℓ_new ℓ e₀.inner hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rw [h0.2] at h1; cases h1
  have hsbf'_no : ∀ σ e, Γ_symB_free'.get? σ = some e → ∀ ℓ ∈ ℓ_new :: done,
      e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false := fun σ e hg' ℓ hℓ => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, hg₀, rfl⟩
    rcases List.mem_cons.mp hℓ with rfl | hmem_d
    · exact ⟨osis_substLoan_val_ne_of_ne hne_gn e₀.valSym, call_evac_inner_containsLoan_substLoan_ne hne_gn e₀.inner⟩
    · have h0 := h_done.2.1 σ e₀ hg₀ ℓ hmem_d
      have hne_gℓ : ℓ_ghost ≠ ℓ := (hnot_done ℓ hmem_d).symm
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
      · obtain ⟨ℓ₀, h1, heq⟩ := os_val_substLoan_containsLoan_rev_core ℓ_ghost ℓ_new ℓ e₀.valSym hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rw [h0.1] at h1; cases h1
      · obtain ⟨ℓ₀, h1, heq⟩ := call_evac_inner_containsLoan_rev ℓ_ghost ℓ_new ℓ e₀.inner hc
        by_cases h0n : ℓ₀ = ℓ_new
        · simp only [h0n, beq_self_eq_true, ↓reduceIte] at heq; exact hne_gℓ heq.symm
        · simp only [beq_false_of_ne h0n, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; rw [h0.2] at h1; cases h1
  have hsb_sym' : ∀ σ₀ e, Γ_symB'.get? σ₀ = some e → ∀ s ∈ guardSyms,
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀ := fun σ₀ e hg' s hs => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, hg₀, rfl⟩
    have h0 := h_sb_sym_evac σ₀ e₀ hg₀ s hs
    refine ⟨?_, fun τ₀ hc => h0.2 τ₀ (os_evac_inner_substLoan_ContainsPlainSymTy_rev ℓ_ghost ℓ_new s τ₀ e₀.inner hc)⟩
    dsimp only [SymBValEntry.substLoan]
    have hs_eq : ∀ v : SymVal, (v.substLoan ℓ_ghost ℓ_new).containsSym s = v.containsSym s := fun v => by
      induction v using SymVal.ind with
      | sym _ _ => simp [SymVal.substLoan]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.containsSym, ih]
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        apply Bool.eq_iff_iff.mpr
        simp only [SymVal.substLoan, call_evac_map_attach_fn, SymVal.containsSym,
          List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
        exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
          fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩
      | _ => simp [SymVal.substLoan, SymVal.containsSym]
    rw [hs_eq]; exact h0.1
  have hΓ_sb' : ∀ σ₀ e, Γ_symB'.get? σ₀ = some e → ∀ σ',
      (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
      wc₁.Γ.get? σ' = wit₀.Γ.get? σ' := fun σ₀ e hg' σ' hσ' => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, hg₀, rfl⟩
    refine hΓ_sb σ₀ e₀ hg₀ σ' (hσ'.imp (fun hv => ?_) (fun hi => ?_))
    · have hs_eq : ∀ v : SymVal, (v.substLoan ℓ_ghost ℓ_new).containsSym σ' = v.containsSym σ' := fun v => by
        induction v using SymVal.ind with
        | sym _ _ => simp [SymVal.substLoan]
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [SymVal.substLoan, SymVal.containsSym, ih]
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          apply Bool.eq_iff_iff.mpr
          simp only [SymVal.substLoan, call_evac_map_attach_fn, SymVal.containsSym,
            List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists, List.mem_map]
          exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, hc⟩ => ⟨f, hf, (ih f hf) ▸ hc⟩,
            fun ⟨f, hf, hc⟩ => ⟨_, ⟨f, hf, rfl⟩, (ih f hf).symm ▸ hc⟩⟩
        | _ => simp [SymVal.substLoan, SymVal.containsSym]
      dsimp only [SymBValEntry.substLoan] at hv; rwa [← hs_eq e₀.valSym]
    · obtain ⟨τ₀, hty⟩ := call_inner_containsPlainSym_iff_exists.mp hi
      exact call_inner_containsPlainSym_iff_exists.mpr ⟨τ₀, os_evac_inner_substLoan_ContainsPlainSymTy_rev ℓ_ghost ℓ_new σ' τ₀ e₀.inner hty⟩
  have hsb_old' : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁.complSyms) → Γ_symB'.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
        ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans) := fun σ entry hσ hg' ℓ hl => by
    rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg'
    rcases hg' with ⟨e₀, hg₀, rfl⟩
    have h0 := hsb_old σ e₀ hσ hg₀
    rcases hl with h1 | h2
    · obtain ⟨ℓ₀, h0_l, heq⟩ := os_val_substLoan_containsLoan_rev_core ℓ_ghost ℓ_new ℓ e₀.valSym h1
      have hmem := h0 ℓ₀ (Or.inl h0_l)
      have hne0 : ℓ₀ ≠ ℓ_new := fun h => hfresh_n ((mem_allLoans_iff_containsLoan Ω_args ℓ_new).mp (h ▸ hmem.1))
      simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; exact hmem
    · obtain ⟨ℓ₀, h0_l, heq⟩ := call_evac_inner_containsLoan_rev ℓ_ghost ℓ_new ℓ e₀.inner h2
      have hmem := h0 ℓ₀ (Or.inr h0_l)
      have hne0 : ℓ₀ ≠ ℓ_new := fun h => hfresh_n ((mem_allLoans_iff_containsLoan Ω_args ℓ_new).mp (h ▸ hmem.1))
      simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte] at heq; subst heq; exact hmem
  have hfr_sb_all_sr : ∀ σ e, (Ω_args.containsSymB σ ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some e →
      e.valSym.containsLoanShr ℓ_ghost = false ∧ e.valSym.containsBorrowShrRes ℓ_ghost = false := fun σ e _ hg =>
    ⟨Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsLoanShr h; rw [(hfr_sb_g σ e hg).1] at this; cases this),
     Bool.eq_false_iff.mpr (fun h => by have := SymVal.containsLoan_of_containsBorrowShrRes h; rw [(hfr_sb_g σ e hg).1] at this; cases this)⟩
  have hfr_in_all_sr : ∀ σ e, (Ω_args.containsSymB σ ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some e →
      e.inner.containsLoanShr ℓ_ghost = false ∧ e.inner.containsBorrowShrRes ℓ_ghost = false := fun σ e _ hg =>
    ⟨os_evac_inner_containsLoanShr_false ℓ_ghost e.inner,
     Bool.eq_false_iff.mpr (fun h => by have := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [(hfr_sb_g σ e hg).2] at this; cases this)⟩
  have hΩ_args_eq : Ω_args.substLoan ℓ_ghost ℓ_new = Ω_args := osis_substLoan_state_eq_self hfresh_n
  have howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → wc₁.S.ownsSnapFn (L' ℓ) = wc₁.S.ownsSnapFn (wc₁.L ℓ) :=
    fun ℓ h => by rw [hL'_ne ℓ h]
  have howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → wc₁.S.ownsSnapFn (L' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = wc₁.S.ownsSnapFn (wc₁.L ℓ) :=
    fun ℓ h => by rw [osib_substLoan_loan_eq hL'_ghost hL'_ne h]
  have howns_pre_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → wit₀.S.ownsSnapFn (L' ℓ) = wit₀.S.ownsSnapFn (wc₁.L ℓ) :=
    fun ℓ h => by rw [hL'_ne ℓ h]
  have howns_pre_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → wit₀.S.ownsSnapFn (L' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = wit₀.S.ownsSnapFn (wc₁.L ℓ) :=
    fun ℓ h => by rw [osib_substLoan_loan_eq hL'_ghost hL'_ne h]
  have hphys_args_eq : ∀ ℓ_phys,
      stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args Γ_symB' L' wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_phys wc₁.complSyms =
        stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args wc₁.Γ_symB wc₁.L wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_phys wc₁.complSyms :=
    fun ℓ_phys => call_stateShrFracSumPhys_evacLoan_gen wc₁.S.ownsSnapFn wc₁.S.ownsSnapFn sc.env.krate Ω_args wc₁.Γ_symB
      wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_ghost ℓ_new ℓ_phys wc₁.complSyms hfresh_g hfr_sb_g howns_ne howns_ren
      (fun ℓ h => by rw [hL'_ne ℓ h]) (fun ℓ h => by rw [osib_substLoan_loan_eq hL'_ghost hL'_ne h])
  have hphys_pre_eq : ∀ ℓ_phys,
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs Γ_symB' L' wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_phys wit₀.complSyms =
        stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_phys wit₀.complSyms :=
    fun ℓ_phys => by
      rw [← hΓB_eq, ← hL_eq]
      exact call_stateShrFracSumPhys_evacLoan_gen wit₀.S.ownsSnapFn wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wc₁.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_ghost ℓ_new ℓ_phys wit₀.complSyms hfresh_g_pre hfr_sb_g howns_pre_ne howns_pre_ren
        (fun ℓ h => by rw [hL'_ne ℓ h]) (fun ℓ h => by rw [osib_substLoan_loan_eq hL'_ghost hL'_ne h])
  have hsym_args_eq : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω_args Γ_symB'
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms =
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) sc.env.krate Ω_args wc₁.Γ_symB
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms := by
    intro ℓ_v hℓ
    have hne_g : ℓ_v ≠ ℓ_ghost := fun h => hfresh_g ((mem_allLoans_iff_containsLoan Ω_args ℓ_ghost).mp (h ▸ hℓ))
    have hne_n : ℓ_v ≠ ℓ_new := fun h => hfresh_n ((mem_allLoans_iff_containsLoan Ω_args ℓ_new).mp (h ▸ hℓ))
    exact call_stateShrFracSumSym_evacLoan (fun ℓ => wc₁.S.ownsSnapFn (L' ℓ)) (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ))
      sc.env.krate Ω_args wc₁.Γ_symB wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_ghost ℓ_new ℓ_v wc₁.complSyms
      hne_g hne_n hfresh_g hfr_sb_g howns_ne howns_ren
  have hsym_pre_eq : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω_preArgs Γ_symB'
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms := by
    intro ℓ_v hℓ
    have hne_g : ℓ_v ≠ ℓ_ghost := fun h => hfresh_g ((mem_allLoans_iff_containsLoan Ω_args ℓ_ghost).mp (h ▸ hℓ))
    have hne_n : ℓ_v ≠ ℓ_new := fun h => hfresh_n ((mem_allLoans_iff_containsLoan Ω_args ℓ_new).mp (h ▸ hℓ))
    rw [← hΓB_eq, ← hL_eq]
    exact call_stateShrFracSumSym_evacLoan (fun ℓ => wit₀.S.ownsSnapFn (L' ℓ)) (fun ℓ => wit₀.S.ownsSnapFn (wc₁.L ℓ))
      sc.env.krate Ω_preArgs wc₁.Γ_symB wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_ghost ℓ_new ℓ_v wit₀.complSyms
      hne_g hne_n hfresh_g_pre hfr_sb_g howns_pre_ne howns_pre_ren
  have h_sum_phys' : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args Γ_symB' L'
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_p wc₁.complSyms +
      callArgListShrFracSum wc₁.S.ownsSnapFn L' F_args 0 argVals ℓ_p =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs Γ_symB' L'
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms := fun ℓ_p hns => by
    rw [hphys_args_eq ℓ_p, hphys_pre_eq ℓ_p, evac_callArgListShrFracSum_congr wc₁.S.ownsSnapFn wc₁.S.ownsSnapFn L' wc₁.L F_args ℓ_p 0 argVals
      (fun v hv ℓ h => by
        have hfr_g_v := hnot_arg v hv
        have hne : ℓ ≠ ℓ_ghost := fun heq => by subst heq; have hc := SymVal.containsLoan_of_containsLoanShr h; rw [hfr_g_v] at hc; cases hc
        rw [hL'_ne ℓ hne])
      (fun v hv ℓ h => hL'_pre ℓ (h_args_loans_pre v hv ℓ (SymVal.containsLoan_of_containsBorrowShrRes h))),
      h_sum_phys_args ℓ_p hns]
  have h_sum_sym' : ∀ ℓ_v ∈ Ω_args.allLoans,
      (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
      (∀ eg ∈ sc.sglob.entries, L' ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω_args Γ_symB'
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms +
      callArgListShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (L' ℓ)) id F_args 0 argVals ℓ_v =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω_preArgs Γ_symB'
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms := fun ℓ_v hℓ hsg hns => by
    rw [hsym_args_eq ℓ_v hℓ, hsym_pre_eq ℓ_v hℓ,
      evac_callArgListShrFracSum_congr (fun ℓ => wc₁.S.ownsSnapFn (L' ℓ)) (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id id F_args ℓ_v 0 argVals
        (fun v hv ℓ h => howns_ne ℓ (fun heq => by
          have hc := SymVal.containsLoan_of_containsLoanShr h; rw [heq, hnot_arg v hv] at hc; cases hc))
        (fun _ _ _ _ => rfl)]
    exact h_sum_sym_args ℓ_v hℓ hsg fun eg heg => (hL'_args ℓ_v hℓ) ▸ hns eg heg
  have h_symB_loc' : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn Γ_symB' L' ℓ_p v₀ = 0) →
      ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁.S.ownsSnapFn Γ_symB' L' ℓ_p v = 0 := by
    intro ℓ_p hpre x v hx
    have hfr_x : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
    rw [call_valSymBShrFracSum_evacLoan_gen wc₁.S.ownsSnapFn wc₁.Γ_symB ℓ_ghost ℓ_new ℓ_p hL'_ghost hL'_ne hfr_sb_g v hfr_x]
    refine h_symB_loc_args ℓ_p (fun y v₀ hy => ?_) x v hx
    have hfr_y : v₀.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g_pre (Or.inl ⟨y, v₀, hy, hc⟩)
    rw [← hΓB_eq, ← hL_eq,
      ← call_valSymBShrFracSum_evacLoan_gen wit₀.S.ownsSnapFn wc₁.Γ_symB ℓ_ghost ℓ_new ℓ_p hL'_ghost hL'_ne hfr_sb_g v₀ hfr_y]
    exact hpre y v₀ hy
  have h_symB_an' : ∀ ℓ_p,
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn Γ_symB' L' ℓ_p v₀ = 0) →
      ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁.S.ownsSnapFn Γ_symB' L' ℓ_p v = 0 := by
    intro ℓ_p hpre u v hu
    have hfr_u : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
    rw [call_valSymBShrFracSum_evacLoan_gen wc₁.S.ownsSnapFn wc₁.Γ_symB ℓ_ghost ℓ_new ℓ_p hL'_ghost hL'_ne hfr_sb_g v hfr_u]
    refine h_symB_an_args ℓ_p (fun u₀ v₀ hu₀ => ?_) u v hu
    have hfr_u0 : v₀.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g_pre (Or.inr (Or.inl ⟨u₀, v₀, hu₀, hc⟩))
    rw [← hΓB_eq, ← hL_eq,
      ← call_valSymBShrFracSum_evacLoan_gen wit₀.S.ownsSnapFn wc₁.Γ_symB ℓ_ghost ℓ_new ℓ_p hL'_ghost hL'_ne hfr_sb_g v₀ hfr_u0]
    exact hpre u₀ v₀ hu₀
  let trLed₀ : ∀ e ∈ wit₀.ledger.entries, LocalShrLoanLedgerEntry T GF Eff pc sc.env L' wit₀.Γ Γ_symB' wit₀.S γt Ω_preArgs
      wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms := fun e _ =>
    have hne_g_e : e.ℓ_root ≠ ℓ_ghost := fun heq => by
      obtain ⟨h, hr⟩ := e.hosted; have := osib_hole_read?_fresh (heq ▸ hfresh_g_pre) hr; simp [SymVal.containsLoan] at this
    have hne_n_e : e.ℓ_root ≠ ℓ_new := fun heq => by
      obtain ⟨h', sn', hr'⟩ := (h_loc_hosted e.ℓ_root).mpr e.hostedShr
      have := osib_hole_read?_fresh (heq ▸ hfresh_n) hr'; simp [SymVal.containsLoan] at this
    have hsn_g_e : e.snap.containsLoan ℓ_ghost = false := by
      obtain ⟨h, hr⟩ := e.hosted; have hfr := osib_hole_read?_fresh hfresh_g_pre hr
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2
    have hshadow' : RootShrShadowed sc.env.krate wit₀.S.ownsSnapFn Ω_preArgs Γ_symB' L'
        wit₀.F_loc wit₀.F_anon wit₀.F_abs e.ℓ_root e.ℓ_phys wit₀.complSyms := by
      have trShad : ∀ (ΓB1 ΓB2 : SymBValEnv) (L1 L2 : LLBC.Loan → LLBC.Loan) r p,
          ΓB1 = ΓB2 → L1 = L2 →
          RootShrShadowed sc.env.krate wit₀.S.ownsSnapFn Ω_preArgs ΓB1 L1 wit₀.F_loc wit₀.F_anon wit₀.F_abs r p wit₀.complSyms →
          RootShrShadowed sc.env.krate wit₀.S.ownsSnapFn Ω_preArgs ΓB2 L2 wit₀.F_loc wit₀.F_anon wit₀.F_abs r p wit₀.complSyms := by
        rintro _ _ _ _ _ _ rfl rfl h; exact h
      exact call_rootShrShadowed_evacLoan sc.env.krate wit₀.S.ownsSnapFn Ω_preArgs wc₁.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_ghost ℓ_new e.ℓ_root e.ℓ_phys wit₀.complSyms
        hne_g_e hne_n_e hfresh_g_pre hL'_ghost hL'_ne hfr_sb_g
        (trShad wit₀.Γ_symB wc₁.Γ_symB wit₀.L wc₁.L e.ℓ_root e.ℓ_phys hΓB_eq.symm hL_eq.symm e.hshadow)
    { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel, hosted := e.hosted
      hL := (hL'_ne e.ℓ_root hne_g_e).trans ((congrFun hL_eq e.ℓ_root).trans e.hL), hS := e.hS
      hsum := by rw [hphys_pre_eq e.ℓ_phys]; exact e.hsum
      hshadow := hshadow'
      unshareWand := e.unshareWand
      ownSnapToFrac := fun v' =>
        let trFr : ∀ (ΓB1 ΓB2 : SymBValEnv) (L1 L2 : LLBC.Loan → LLBC.Loan),
            ΓB1 = ΓB2 → L1 = L2 →
            OwnValLoanFrac sc.env L1 wit₀.Γ ΓB1 wit₀.S γt e.F_snap e.snap e.τ_snap v' ⊢@{IProp GF}
              OwnValLoanFrac sc.env L2 wit₀.Γ ΓB2 wit₀.S γt e.F_snap e.snap e.τ_snap v' := by
          rintro _ _ _ _ rfl rfl; exact .rfl
        (e.ownSnapToFrac v').trans ((trFr wit₀.Γ_symB wc₁.Γ_symB wit₀.L wc₁.L hΓB_eq.symm hL_eq.symm).trans
          (call_ownValLoanFrac_evacLoan_symB sc.env wit₀.Γ wc₁.Γ_symB wit₀.S γt
            ℓ_ghost ℓ_new hL'_ghost hL'_ne hfr_sb_g
            e.F_snap e.snap e.τ_snap v' hsn_g_e).2) }
  let entries_led₀' := wit₀.ledger.entries.attach.map fun p => trLed₀ p.1 p.2
  have htrLed₀_map : ∀ {β : Type}
      (f : LocalShrLoanLedgerEntry T GF Eff pc sc.env L' wit₀.Γ Γ_symB' wit₀.S γt Ω_preArgs
        wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms → β)
      (g : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt Ω_preArgs
        wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms → β),
      (∀ e (he : e ∈ wit₀.ledger.entries), f (trLed₀ e he) = g e) →
      entries_led₀'.map f = wit₀.ledger.entries.map g := by
    intro β f g hfg
    dsimp only [entries_led₀']; rw [List.map_map]
    have haux : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms))
        (tr : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc sc.env L' wit₀.Γ Γ_symB' wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms),
        (∀ e (he : e ∈ xs), f (tr e he) = g e) →
        (xs.attach.map fun p => f (tr p.1 p.2)) = xs.map g := by
      intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
        exact congr (congrArg List.cons (htr e (.head _)))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
    simpa [Function.comp_def] using haux wit₀.ledger.entries trLed₀ hfg
  have hnd_led₀' : (entries_led₀'.map (·.ℓ_root)).Nodup := by
    have hm : entries_led₀'.map (·.ℓ_root) = wit₀.ledger.entries.map (·.ℓ_root) :=
      htrLed₀_map _ _ fun _ _ => rfl
    exact hm ▸ wit₀.ledger.nodupRoot
  let ledger₀' : LocalShrLoanLedger T GF Eff pc sc.env L' wit₀.Γ Γ_symB' wit₀.S γt Ω_preArgs
      wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms :=
    { entries := entries_led₀', nodupRoot := hnd_led₀'
      covers := fun ℓ hr => by
        obtain ⟨e, he, rfl⟩ := wit₀.ledger.covers ℓ hr
        exact ⟨trLed₀ e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  have hLedTrans₀ : wit₀.ledger.inv ⊢@{IProp GF} ledger₀'.inv := by
    unfold LocalShrLoanLedger.inv; dsimp only [ledger₀', entries_led₀']
    have haux : ∀ (xs : List (LocalShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ wit₀.Γ_symB wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms))
        (tr : ∀ e ∈ xs, LocalShrLoanLedgerEntry T GF Eff pc sc.env L' wit₀.Γ Γ_symB' wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.complSyms),
        (∀ e (he : e ∈ xs), e.retTok ⊢@{IProp GF} (tr e he).retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ xs.attach.map fun p => tr p.1 p.2, e.retTok) := by
      intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        exact BI.sep_mono (htr e (.head _))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
    exact haux wit₀.ledger.entries trLed₀ fun _ _ => .rfl
  have hsn_eq₀ : ledger₀'.entries.map (·.snap) = wit₀.ledger.entries.map (·.snap) :=
    htrLed₀_map _ _ fun _ _ => rfl
  have hphys_led_eq : ledger₀'.entries.map (·.ℓ_phys) = wit₀.ledger.entries.map (·.ℓ_phys) :=
    htrLed₀_map _ _ fun _ _ => rfl
  have hqret₀' : ∀ e' ∈ ledger₀'.entries, e'.q_ret.isSome = true := fun e' he' => by
    dsimp only [ledger₀', entries_led₀'] at he'
    rcases List.mem_map.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    exact h_wit0_inv.1 e he
  let ren_g : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then ℓ_ghost else ℓ
  have hL'_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → L' (ren_g ℓ) = wc₁.L ℓ := fun ℓ hne => osib_substLoan_loan_eq hL'_ghost hL'_ne hne
  let trW : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan}, L₀ = wc₁.L →
      (∀ ℓ, ℓ ≠ ℓ_ghost → L' (ren_g ℓ) = L₀ ℓ) →
      ∀ (w : CallShrRegionWand T GF Eff pc S₀ L₀ γt), (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) →
      (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost) →
      CallShrRegionWand T GF Eff pc S₀ L' γt := fun {S₀ L₀} _ hLr w hw_r hw_p =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans.map fun p => (ren_g p.1, p.2)
      retCollected := w.retCollected.map fun p => (ren_g p.1, p.2)
      parkedIn := w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp; iapply H2
        iapply (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new (hL'_ghost.trans (‹L₀ = wc₁.L› ▸ rfl))
          (fun ℓ h => (hL'_ne ℓ h).trans (‹L₀ = wc₁.L› ▸ rfl)) w.retLoans hw_r).1
        iexact Hreqs
      hinTokens := w.hinTokens.trans (by
        have hmap : ((w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in }).map fun p => (p.ℓ_in, p.q_in)) =
            (w.parkedIn.map fun p => (p.ℓ_in, p.q_in)).map fun p => (ren_g p.1, p.2) := by
          simp only [List.map_map]; rfl
        rw [hmap]
        exact (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new (hL'_ghost.trans (‹L₀ = wc₁.L› ▸ rfl))
          (fun ℓ h => (hL'_ne ℓ h).trans (‹L₀ = wc₁.L› ▸ rfl)) _ fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hw_p p hp).2) }
  let trR : ∀ {S₀ : ShrLoanPin T GF Eff pc} {L₀ : LLBC.Loan → LLBC.Loan},
      (∀ ℓ, ℓ ≠ ℓ_ghost → L' (ren_g ℓ) = L₀ ℓ) →
      ∀ r : CallRelayLedgerEntry T GF Eff pc S₀ L₀ γt, r.ℓ_root ≠ ℓ_ghost →
      CallRelayLedgerEntry T GF Eff pc S₀ L' γt := fun hLr r hr =>
    { ℓ_root := ren_g r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (hLr r.ℓ_root hr).trans r.hL, hS := r.hS }
  let trSub : SubpinShrParkEntry T GF Eff pc wc₁.S γt → SubpinShrParkEntry T GF Eff pc wc₁.S γt := fun s =>
    { s with e_full := s.e_full.substLoan ℓ_ghost ℓ_new, e_half := s.e_half.substLoan ℓ_ghost ℓ_new }
  let trSub₀ : SubpinShrParkEntry T GF Eff pc wit₀.S γt → SubpinShrParkEntry T GF Eff pc wit₀.S γt := fun s =>
    { s with e_full := s.e_full.substLoan ℓ_ghost ℓ_new, e_half := s.e_half.substLoan ℓ_ghost ℓ_new }
  let bag₁' : CallShrWandsBag T GF Eff pc wc₁.S L' γt :=
    { wands := wc₁.callShrBag.wands.attach.map fun p =>
        trW rfl hL'_ren p.1 (hnot_bag.1 p.1 p.2).1 (hnot_bag.1 p.1 p.2).2.2
      subpins := wc₁.callShrBag.subpins.map trSub
      relays := wc₁.callShrBag.relays.attach.map fun p => trR hL'_ren p.1 (hnot_bag.2 p.1 p.2)
      addrPins := wc₁.callShrBag.addrPins }
  let bag₀' : CallShrWandsBag T GF Eff pc wit₀.S L' γt :=
    { wands := wit₀.callShrBag.wands.attach.map fun p =>
        trW hL_eq.symm (fun ℓ h => (hL'_ren ℓ h).trans (congrFun hL_eq ℓ)) p.1 (hnot_bag₀.1 p.1 p.2).1 (hnot_bag₀.1 p.1 p.2).2.2
      subpins := wit₀.callShrBag.subpins.map trSub₀
      relays := wit₀.callShrBag.relays.attach.map fun p =>
        trR (fun ℓ h => (hL'_ren ℓ h).trans (congrFun hL_eq ℓ)) p.1 (hnot_bag₀.2 p.1 p.2)
      addrPins := wit₀.callShrBag.addrPins }
  have hbag_w_eq : bag₁'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
      bag₀'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) := by
    have h1 : bag₁'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        (wc₁.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))).map
          fun t => (t.1, t.2.1.map (fun p => (ren_g p.1, p.2)), t.2.2.1.map (fun p => (ren_g p.1, p.2)),
            t.2.2.2.map (fun p => { p with ℓ_in := ren_g p.ℓ_in })) := by
      dsimp only [bag₁']; rw [List.map_map, List.map_map]
      have : ∀ (xs : List (CallShrRegionWand T GF Eff pc wc₁.S wc₁.L γt))
          (hx : ∀ w ∈ xs, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)),
          (xs.attach.map fun p =>
            let w' := trW rfl hL'_ren p.1 (hx p.1 p.2).1 (hx p.1 p.2).2
            (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn)) =
          xs.map fun w => (w.ownerAid, w.retLoans.map (fun p => (ren_g p.1, p.2)),
            w.retCollected.map (fun p => (ren_g p.1, p.2)),
            w.parkedIn.map (fun p => { p with ℓ_in := ren_g p.ℓ_in })) := by
        intro xs hx; induction xs with | nil => rfl | cons x xs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
          exact congrArg _ (ih fun z hz => hx z (.tail _ hz))
      simpa [List.map_map, Function.comp_def] using
        this wc₁.callShrBag.wands (fun w hw => ⟨(hnot_bag.1 w hw).1, (hnot_bag.1 w hw).2.2⟩)
    have h0 : bag₀'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        (wit₀.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))).map
          fun t => (t.1, t.2.1.map (fun p => (ren_g p.1, p.2)), t.2.2.1.map (fun p => (ren_g p.1, p.2)),
            t.2.2.2.map (fun p => { p with ℓ_in := ren_g p.ℓ_in })) := by
      dsimp only [bag₀']; rw [List.map_map, List.map_map]
      have : ∀ (xs : List (CallShrRegionWand T GF Eff pc wit₀.S wit₀.L γt))
          (hx : ∀ w ∈ xs, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)),
          (xs.attach.map fun p =>
            let w' := trW hL_eq.symm (fun ℓ h => (hL'_ren ℓ h).trans (congrFun hL_eq ℓ)) p.1 (hx p.1 p.2).1 (hx p.1 p.2).2
            (w'.ownerAid, w'.retLoans, w'.retCollected, w'.parkedIn)) =
          xs.map fun w => (w.ownerAid, w.retLoans.map (fun p => (ren_g p.1, p.2)),
            w.retCollected.map (fun p => (ren_g p.1, p.2)),
            w.parkedIn.map (fun p => { p with ℓ_in := ren_g p.ℓ_in })) := by
        intro xs hx; induction xs with | nil => rfl | cons x xs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
          exact congrArg _ (ih fun z hz => hx z (.tail _ hz))
      simpa [List.map_map, Function.comp_def] using
        this wit₀.callShrBag.wands (fun w hw => ⟨(hnot_bag₀.1 w hw).1, (hnot_bag₀.1 w hw).2.2⟩)
    rw [h1, h0, hbw_eq]
  have hbag_r_eq : bag₁'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
      bag₀'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) := by
    have h1 : bag₁'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        (wc₁.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))).map
          fun t => (ren_g t.1, t.2) := by
      dsimp only [bag₁']; rw [List.map_map, List.map_map]
      have : ∀ (xs : List (CallRelayLedgerEntry T GF Eff pc wc₁.S wc₁.L γt))
          (hx : ∀ r ∈ xs, r.ℓ_root ≠ ℓ_ghost),
          (xs.attach.map fun p =>
            let r' := trR hL'_ren p.1 (hx p.1 p.2)
            (r'.ℓ_root, r'.ℓ_phys, r'.pin, r'.q_ret, r'.q_tot)) =
          xs.map fun r => (ren_g r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) := by
        intro xs hx; induction xs with | nil => rfl | cons x xs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
          exact congrArg _ (ih fun z hz => hx z (.tail _ hz))
      simpa [List.map_map, Function.comp_def] using this wc₁.callShrBag.relays hnot_bag.2
    have h0 : bag₀'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        (wit₀.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))).map
          fun t => (ren_g t.1, t.2) := by
      dsimp only [bag₀']; rw [List.map_map, List.map_map]
      have : ∀ (xs : List (CallRelayLedgerEntry T GF Eff pc wit₀.S wit₀.L γt))
          (hx : ∀ r ∈ xs, r.ℓ_root ≠ ℓ_ghost),
          (xs.attach.map fun p =>
            let r' := trR (fun ℓ h => (hL'_ren ℓ h).trans (congrFun hL_eq ℓ)) p.1 (hx p.1 p.2)
            (r'.ℓ_root, r'.ℓ_phys, r'.pin, r'.q_ret, r'.q_tot)) =
          xs.map fun r => (ren_g r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) := by
        intro xs hx; induction xs with | nil => rfl | cons x xs ih =>
          simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
          exact congrArg _ (ih fun z hz => hx z (.tail _ hz))
      simpa [List.map_map, Function.comp_def] using this wit₀.callShrBag.relays hnot_bag₀.2
    rw [h1, h0, hbr_eq]
  have hbag_c_eq : ∀ ℓ, bag₁'.cancelledFracSym ℓ = bag₀'.cancelledFracSym ℓ := fun ℓ => by
    unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs
    have hpk : bag₁'.wands.map (·.parkedIn) = bag₀'.wands.map (·.parkedIn) := by
      have h1 := congrArg (List.map fun x => x.2.2.2) hbag_w_eq
      simpa [List.map_map, Function.comp_def] using h1
    suffices haux : ∀ (ws1 : List (CallShrRegionWand T GF Eff pc wc₁.S L' γt))
        (ws0 : List (CallShrRegionWand T GF Eff pc wit₀.S L' γt)),
        ws1.map (·.parkedIn) = ws0.map (·.parkedIn) →
        (ws1.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else (0 : Rat)).sum =
        (ws0.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else (0 : Rat)).sum from
      haux bag₁'.wands bag₀'.wands hpk
    intro ws1; induction ws1 with
    | nil => intro ws0 hpk'; cases ws0 with | nil => rfl | cons _ _ => simp at hpk'
    | cons w1 ws1 ih =>
      intro ws0 hpk'; cases ws0 with
      | nil => simp at hpk'
      | cons w0 ws0 =>
        simp only [List.map_cons, List.cons.injEq] at hpk'
        simp only [List.flatMap_cons, List.sum_append]
        rw [hpk'.1, ih ws0 hpk'.2]
  have hpark_frac_eq₁ : ∀ aid idx, bag₁'.parkedActiveFracAt aid idx = wc₁.callShrBag.parkedActiveFracAt aid idx := fun aid idx =>
    os_bag_parkedActiveFracAt_congr bag₁' wc₁.callShrBag (by
      dsimp only [bag₁']; rw [List.map_map]
      suffices haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc wc₁.S wc₁.L γt))
          (hx : ∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)),
          (ws.attach.map fun p => (trW rfl hL'_ren p.1 (hx p.1 p.2).1 (hx p.1 p.2).2).parkedIn.map
            fun q => (q.isCancelled, q.aid, q.idx, q.q_in)) =
          ws.map fun w => w.parkedIn.map fun q => (q.isCancelled, q.aid, q.idx, q.q_in) from
        haux wc₁.callShrBag.wands fun w hw => ⟨(hnot_bag.1 w hw).1, (hnot_bag.1 w hw).2.2⟩
      intro ws hx; induction ws with | nil => rfl | cons w ws ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine congr (congrArg List.cons (by simp [trW])) ?_
        exact ih fun z hz => hx z (.tail _ hz)) aid idx
  have hcanc₁_ren : ∀ ℓ_r, ℓ_r ≠ ℓ_ghost → bag₁'.cancelledFracSym (ren_g ℓ_r) = wc₁.callShrBag.cancelledFracSym ℓ_r := fun ℓ_r hne =>
    CallShrWandsBag.cancelledFracSym_substLoan wc₁.callShrBag bag₁' ℓ_ghost ℓ_new ℓ_r (by
      dsimp only [bag₁']; rw [List.map_map]
      suffices ∀ (ws : List (CallShrRegionWand T GF Eff pc wc₁.S wc₁.L γt))
          (hx : ∀ w ∈ ws, (∀ p ∈ w.retLoans, p.1 ≠ ℓ_ghost) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ≠ ℓ_ghost)),
          (ws.attach.map fun p => (trW rfl hL'_ren p.1 (hx p.1 p.2).1 (hx p.1 p.2).2).parkedIn) =
          ws.map fun w => w.parkedIn.map fun p => { p with ℓ_in := ren_g p.ℓ_in } from
        this wc₁.callShrBag.wands fun w hw => ⟨(hnot_bag.1 w hw).1, (hnot_bag.1 w hw).2.2⟩
      intro ws hx; induction ws with | nil => rfl | cons w ws ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
        exact congrArg _ (by simpa [List.map_map, Function.comp_def] using ih fun z hz => hx z (.tail _ hz)))
      (fun w hw => (hnot_bag.1 w hw).2.2) hne
  have hcanc₀_ren : ∀ ℓ_r, ℓ_r ≠ ℓ_ghost → bag₀'.cancelledFracSym (ren_g ℓ_r) = wit₀.callShrBag.cancelledFracSym ℓ_r := fun ℓ_r hne => by
    rw [← hbag_c_eq]; exact (hcanc₁_ren ℓ_r hne).trans (hbc_eq ℓ_r)
  have habs_ne_g : ∀ e ∈ wit₀.absLedger.entries, e.ℓ_root ≠ ℓ_ghost := fun e _ heq => by
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted
    exact hfresh_g_pre (heq ▸ Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  have habs_ne_n : ∀ e ∈ wit₀.absLedger.entries, e.ℓ_root ≠ ℓ_new := fun e _ heq => by
    obtain ⟨A, hA, _, sn, hsn⟩ := e.hosted
    exact hfresh_n (heq ▸ Or.inr (Or.inr (Or.inr ⟨A, h_args_abs ▸ hA, List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  let tr_abs₀ : ∀ e ∈ wit₀.absLedger.entries,
      AbsShrLoanLedgerEntry T GF Eff pc sc.env L' Γ_symB' wit₀.S γt Ω_preArgs
        wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms bag₀'.cancelledFracSym := fun e he =>
    { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
      hosted := e.hosted
      hL := (hL'_ne e.ℓ_root (habs_ne_g e he)).trans ((congrFun hL_eq e.ℓ_root).trans e.hL)
      hS := e.hS, hq_tot := e.hq_tot, hscaledQtot := e.hscaledQtot
      hsum := by
        have hc_e : bag₀'.cancelledFracSym e.ℓ_root = wit₀.callShrBag.cancelledFracSym e.ℓ_root := by
          simpa [ren_g, habs_ne_n e he] using hcanc₀_ren e.ℓ_root (habs_ne_g e he)
        have hsym_eq :
            stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (L' ℓ)) sc.env.krate Ω_preArgs Γ_symB'
              wit₀.F_loc wit₀.F_anon wit₀.F_abs e.ℓ_root wit₀.complSyms =
            stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
              wit₀.F_loc wit₀.F_anon wit₀.F_abs e.ℓ_root wit₀.complSyms := by
          have trSym : ∀ (ΓB₁ ΓB₂ : SymBValEnv) (L₁ L₂ : LLBC.Loan → LLBC.Loan) (r : LLBC.Loan),
              ΓB₁ = ΓB₂ → L₁ = L₂ →
              stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (L₁ ℓ)) sc.env.krate Ω_preArgs ΓB₁
                wit₀.F_loc wit₀.F_anon wit₀.F_abs r wit₀.complSyms =
              stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (L₂ ℓ)) sc.env.krate Ω_preArgs ΓB₂
                wit₀.F_loc wit₀.F_anon wit₀.F_abs r wit₀.complSyms := by
            rintro _ _ _ _ _ rfl rfl; rfl
          exact (call_stateShrFracSumSym_evacLoan
            (fun ℓ => wit₀.S.ownsSnapFn (L' ℓ)) (fun ℓ => wit₀.S.ownsSnapFn (wc₁.L ℓ))
            sc.env.krate Ω_preArgs wc₁.Γ_symB wit₀.F_loc wit₀.F_anon wit₀.F_abs
            ℓ_ghost ℓ_new e.ℓ_root wit₀.complSyms
            (habs_ne_g e he) (habs_ne_n e he) hfresh_g_pre hfr_sb_g howns_pre_ne howns_pre_ren).trans
            (trSym wc₁.Γ_symB wit₀.Γ_symB wc₁.L wit₀.L e.ℓ_root hΓB_eq hL_eq)
        rw [hc_e, hsym_eq]; exact e.hsum }
  let entries_abs₀' := wit₀.absLedger.entries.attach.map fun p => tr_abs₀ p.1 p.2
  have htr_abs₀_map : ∀ {β : Type}
      (f : AbsShrLoanLedgerEntry T GF Eff pc sc.env L' Γ_symB' wit₀.S γt Ω_preArgs
        wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms bag₀'.cancelledFracSym → β)
      (g : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ_symB wit₀.S γt Ω_preArgs
        wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms wit₀.callShrBag.cancelledFracSym → β),
      (∀ e (he : e ∈ wit₀.absLedger.entries), f (tr_abs₀ e he) = g e) →
      entries_abs₀'.map f = wit₀.absLedger.entries.map g := by
    intro β f g hfg
    dsimp only [entries_abs₀']; rw [List.map_map]
    have haux : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ_symB wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms wit₀.callShrBag.cancelledFracSym))
        (tr : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env L' Γ_symB' wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms bag₀'.cancelledFracSym),
        (∀ e (he : e ∈ xs), f (tr e he) = g e) →
        (xs.attach.map fun p => f (tr p.1 p.2)) = xs.map g := by
      intro xs; induction xs with | nil => intro _ _; rfl | cons e es ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
        exact congr (congrArg List.cons (htr e (.head _)))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
    simpa [Function.comp_def] using haux wit₀.absLedger.entries tr_abs₀ hfg
  have hnd_abs₀' : (entries_abs₀'.map (·.ℓ_root)).Nodup := by
    have hmap : entries_abs₀'.map (·.ℓ_root) = wit₀.absLedger.entries.map (·.ℓ_root) :=
      htr_abs₀_map _ _ fun _ _ => rfl
    exact hmap ▸ wit₀.absLedger.nodupRoot
  let absLedger₀' : AbsShrLoanLedger T GF Eff pc sc.env L' Γ_symB' wit₀.S γt Ω_preArgs
      wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms bag₀'.cancelledFracSym :=
    { entries := entries_abs₀', nodupRoot := hnd_abs₀'
      covers := fun ℓ hr => by
        obtain ⟨e, he, rfl⟩ := wit₀.absLedger.covers ℓ hr
        exact ⟨tr_abs₀ e he, List.mem_map.mpr ⟨⟨e, he⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
  have hAbsTrans₀ : wit₀.absLedger.inv ⊢@{IProp GF} absLedger₀'.inv := by
    unfold AbsShrLoanLedger.inv; dsimp only [absLedger₀', entries_abs₀']
    have haux : ∀ (xs : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit₀.L wit₀.Γ_symB wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms wit₀.callShrBag.cancelledFracSym))
        (tr : ∀ e ∈ xs, AbsShrLoanLedgerEntry T GF Eff pc sc.env L' Γ_symB' wit₀.S γt Ω_preArgs
            wit₀.F_loc wit₀.F_anon wit₀.F_abs wit₀.shrReqs wit₀.complSyms bag₀'.cancelledFracSym),
        (∀ e (he : e ∈ xs), e.retTok ⊢@{IProp GF} (tr e he).retTok) →
        ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] e ∈ xs.attach.map fun p => tr p.1 p.2, e.retTok) := by
      intro xs; induction xs with | nil => intro _ _; exact .rfl | cons e es ih =>
        intro tr htr
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
        refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans (.trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).2)
        exact BI.sep_mono (htr e (.head _))
          (by simpa [List.map_map, Function.comp_def] using ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
    exact haux wit₀.absLedger.entries tr_abs₀ fun _ _ => .rfl
  have hphys_abs_eq : absLedger₀'.entries.map (·.ℓ_phys) = wit₀.absLedger.entries.map (·.ℓ_phys) :=
    htr_abs₀_map _ _ fun _ _ => rfl
  have hbag₁_inv : wc₁.callShrBag.inv ⊢@{IProp GF} bag₁'.inv := by
    unfold CallShrWandsBag.inv; dsimp only [bag₁']; refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices hret_ws_inst : ∀ (ws : List (CallShrRegionWand T GF Eff pc wc₁.S wc₁.L γt))
          (hret_ws : ∀ w ∈ ws, ∀ p ∈ w.retCollected, p.1 ≠ ℓ_ghost)
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc wc₁.S L' γt),
          (∀ w hw, (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected.map fun p => (ren_g p.1, p.2)) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        hret_ws_inst wc₁.callShrBag.wands (fun w hw => (hnot_bag.1 w hw).2.1)
          (fun w hw => trW rfl hL'_ren w (hnot_bag.1 w hw).1 (hnot_bag.1 w hw).2.2) (fun _ _ => ⟨rfl, rfl⟩)
      intro ws hfr_ws tw htw; induction ws with | nil => exact .rfl | cons w ws ih =>
        simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (os_interpAbsLoanShrIn_substLoan γt ℓ_ghost ℓ_new hL'_ghost hL'_ne w.retCollected (hfr_ws w (.head _))).2) $$ Hw
        · rw [BigSepL.bigSepL_map]; iapply (ih (fun z hz => hfr_ws z (.tail _ hz)) (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)))
          iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices hrel_inst : ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc wc₁.S wc₁.L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc wc₁.S L' γt),
          (∀ r hr, (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        hrel_inst wc₁.callShrBag.relays (fun r hr => trR hL'_ren r (hnot_bag.2 r hr)) fun _ _ => rfl
      intro rs tr htr; induction rs with | nil => exact .rfl | cons r rs ih =>
        simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; · rw [htr r (.head _)]; iexact Hr
        · rw [BigSepL.bigSepL_map]; iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  have hbag₁_ret : ∀ w' ∈ bag₁'.wands, ∀ p ∈ w'.retCollected, (wc₁.S.get? (L' p.1)).isSome = true := by
    intro w' hw' p hp; simp only [bag₁', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL'_ren p₀.1 ((hnot_bag.1 w hw).2.1 p₀ hp₀)]; exact wc₁.callShrBagRetPinned w hw p₀ hp₀
  have hbag₁_park : ∀ w' ∈ bag₁'.wands, ∀ p ∈ w'.parkedIn, (wc₁.S.get? (L' p.ℓ_in)).isSome = true := by
    intro w' hw' p hp; simp only [bag₁', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL'_ren p₀.ℓ_in ((hnot_bag.1 w hw).2.2 p₀ hp₀)]; exact wc₁.callShrBagParkedPinned w hw p₀ hp₀
  have hbag₀_ret : ∀ w' ∈ bag₀'.wands, ∀ p ∈ w'.retCollected, (wit₀.S.get? (L' p.1)).isSome = true := by
    intro w' hw' p hp; simp only [bag₀', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL'_ren p₀.1 ((hnot_bag₀.1 w hw).2.1 p₀ hp₀), hL_eq]; exact wit₀.callShrBagRetPinned w hw p₀ hp₀
  have hbag₀_park : ∀ w' ∈ bag₀'.wands, ∀ p ∈ w'.parkedIn, (wit₀.S.get? (L' p.ℓ_in)).isSome = true := by
    intro w' hw' p hp; simp only [bag₀', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩; rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rw [hL'_ren p₀.ℓ_in ((hnot_bag₀.1 w hw).2.2 p₀ hp₀), hL_eq]; exact wit₀.callShrBagParkedPinned w hw p₀ hp₀
  have hbag₁_no : (∀ w' ∈ bag₁'.wands, (∀ p ∈ w'.retLoans, p.1 ∉ ℓ_new :: done) ∧
        (∀ p ∈ w'.retCollected, p.1 ∉ ℓ_new :: done) ∧ (∀ p ∈ w'.parkedIn, p.ℓ_in ∉ ℓ_new :: done)) ∧
      (∀ r' ∈ bag₁'.relays, r'.ℓ_root ∉ ℓ_new :: done) := by
    have _hchk : ∀ ℓ₀, ℓ₀ ≠ ℓ_ghost → (∀ ℓ ∈ ℓ_new :: done, ren_g ℓ₀ ≠ ℓ) → ∀ ℓ ∈ ℓ_new :: done, ren_g ℓ₀ ≠ ℓ := fun _ _ h => h
    have hren_not : ∀ ℓ₀, ℓ₀ ∉ done → ren_g ℓ₀ ∉ ℓ_new :: done := fun ℓ₀ hnd hc => by
      rcases List.mem_cons.mp hc with h1 | h2
      · by_cases h0 : ℓ₀ = ℓ_new <;> simp [ren_g, h0, hne_gn] at h1
      · by_cases h0 : ℓ₀ = ℓ_new
        · simp only [ren_g, h0, beq_self_eq_true, ↓reduceIte] at h2; exact hnot_done _ h2 rfl
        · simp only [ren_g, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h2; exact hnd h2
    refine ⟨fun w' hw' => ?_, fun r' hr' => ?_⟩
    · simp only [bag₁', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩; exact hren_not p₀.1 ((h_done.2.2.2.2.1 w hw).1 p₀ hp₀)
      · rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩; exact hren_not p₀.1 ((h_done.2.2.2.2.1 w hw).2.1 p₀ hp₀)
      · rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩; exact hren_not p₀.ℓ_in ((h_done.2.2.2.2.1 w hw).2.2 p₀ hp₀)
    · simp only [bag₁', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩; exact hren_not r.ℓ_root (h_done.2.2.2.2.2 r hr)
  let localShrSide' := wc₁.localShrSide.eraseRoot ℓ_new
  have hlocSide_no : ∀ s ∈ localShrSide'.entries, ∀ ℓ ∈ ℓ_new :: done, s.ℓ_root ≠ ℓ := fun s hs ℓ hℓ => by
    have hm := List.mem_filter.mp hs
    rcases List.mem_cons.mp hℓ with rfl | hd
    · simpa [bne_iff_ne] using hm.2
    · exact h_done.2.2.1 s hm.1 ℓ hd
  let absSideEr := wc₁.absShrSide.eraseRoot ℓ_new
  let L₀_tr : ∀ s ∈ absSideEr.entries, LLBC.Loan → LLBC.Loan := fun s _ ℓ =>
    if ℓ == ℓ_ghost then s.L₀ ℓ_new else s.L₀ ℓ
  have hL₀_new : ∀ s (hs : s ∈ absSideEr.entries), L₀_tr s hs ℓ_ghost = s.L₀ ℓ_new := fun _ _ => by simp [L₀_tr]
  have hL₀_ne : ∀ s (hs : s ∈ absSideEr.entries) ℓ, ℓ ≠ ℓ_ghost → L₀_tr s hs ℓ = s.L₀ ℓ :=
    fun _ _ ℓ hne => by simp [L₀_tr, hne]
  have habsEr_root : ∀ s ∈ absSideEr.entries, s.ℓ_root ≠ ℓ_ghost := fun s hs =>
    hnot_absSide_root s (List.mem_filter.mp hs).1
  have habsEr_snap : ∀ s ∈ absSideEr.entries, s.snap.containsLoan ℓ_ghost = false := fun s hs =>
    hnot_absSide_snap s (List.mem_filter.mp hs).1
  have habsEr_sb : ∀ s ∈ absSideEr.entries, ∀ σ entry, s.snap.containsSymB σ = true →
      s.Γ_symB₀.get? σ = some entry →
      entry.valSym.containsLoan ℓ_ghost = false ∧ entry.inner.containsLoan ℓ_ghost = false := fun s hs =>
    hnot_absSide_sb s (List.mem_filter.mp hs).1
  let absShrSide' := absSideEr.retargetRoot ℓ_ghost ℓ_new L₀_tr hL₀_new hL₀_ne habsEr_root habsEr_snap habsEr_sb
  have habsSide_no : ∀ s ∈ absShrSide'.entries, ∀ ℓ ∈ ℓ_new :: done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
      ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
        entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false :=
    call_evac_absSide_no_step absSideEr ℓ_ghost ℓ_new done L₀_tr hL₀_new hL₀_ne habsEr_root habsEr_snap habsEr_sb
      hne_gn hnot_done fun s hs =>
        have hm₀ := List.mem_filter.mp hs
        ⟨by simpa [bne_iff_ne] using hm₀.2, h_done.2.2.2.1 s hm₀.1⟩
  have hlocSide_cov' : localShrSide'.Covers ledger₀' (some bag₀'.addrPins) := by
    have hcov_r : (wit₀.localShrSide.eraseRoot ℓ_new).Covers ledger₀' (some wit₀.callShrBag.addrPins) :=
      h_wit0_inv.2.1.eraseRoot ℓ_new fun e' he' => by
        dsimp only [ledger₀', entries_led₀'] at he'
        rcases List.mem_map.mp he' with ⟨⟨e, he⟩, _, rfl⟩
        have hne_n : e.ℓ_root ≠ ℓ_new := fun heq => by
          obtain ⟨h', sn', hr'⟩ := (h_loc_hosted e.ℓ_root).mpr e.hostedShr
          have := osib_hole_read?_fresh (heq ▸ hfresh_n) hr'; simp [SymVal.containsLoan] at this
        exact ⟨hne_n, e, he, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    simpa [localShrSide', hlsd_eq, bag₀'] using hcov_r
  have habsSide_cov' : absShrSide'.Covers (absLedger₀'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag₀'.addrPins) := by
    have hcov_er : (wit₀.absShrSide.eraseRoot ℓ_new).Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.of_addrPins (fun p hp => by
        simp only [List.mem_map] at hp; rcases hp with ⟨e, he, rfl⟩
        obtain ⟨s, hs, s1, s2, s3, s4⟩ := h_wit0_inv.2.2.1.lookup (List.mem_map_of_mem he)
        refine ⟨s, List.mem_filter.mpr ⟨hs, bne_iff_ne.mpr (by rw [s2]; exact habs_ne_n e he)⟩, s1, s2, s3, s4⟩)
        (fun s hs q hq => h_wit0_inv.2.2.1.2 s (List.mem_filter.mp hs).1 q hq)
    have hcov_er' : absSideEr.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) := by
      dsimp only [absSideEr]; rw [hasd_eq]; exact hcov_er
    have hcov_rt : absShrSide'.Covers (absLedger₀'.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) :=
      AbsShrSidecar.Covers.retargetRoot hcov_er' ℓ_ghost ℓ_new L₀_tr hL₀_new hL₀_ne habsEr_root habsEr_snap habsEr_sb
        fun p' hp' => by
          rcases List.mem_map.mp hp' with ⟨e', hm_e, rfl⟩
          dsimp only [absLedger₀', entries_abs₀'] at hm_e
          rcases List.mem_map.mp hm_e with ⟨⟨e, he⟩, _, rfl⟩
          refine ⟨(e.aid, e.ℓ_root, e.ℓ_phys, e.pin), List.mem_map_of_mem he, rfl, ?_, rfl, rfl⟩
          dsimp only; simp only [beq_false_of_ne (habs_ne_n e he), Bool.false_eq_true, ↓reduceIte]; rfl
    simpa [bag₀'] using hcov_rt
  let statRes₁' : StaticShrLoanReserve T GF Eff pc sc.sglob wc₁.S L' γt (Ω_args.crateStaticView sc.sglobSig) :=
    { entries := wc₁.statRes.entries, nodupLoans := wc₁.statRes.nodupLoans
      staticL := fun x hx => (hL'_ne x.1.1 (hnot_stat1 x hx)).trans (wc₁.statRes.staticL x hx)
      inView := wc₁.statRes.inView, covers := wc₁.statRes.covers }
  let statRes₀' : StaticShrLoanReserve T GF Eff pc sc.sglob wit₀.S L' γt (Ω_preArgs.crateStaticView sc.sglobSig) :=
    { entries := wit₀.statRes.entries, nodupLoans := wit₀.statRes.nodupLoans
      staticL := fun x hx => (hL'_ne x.1.1 (hnot_stat0 x hx)).trans ((congrFun hL_eq x.1.1).trans (wit₀.statRes.staticL x hx))
      inView := wit₀.statRes.inView, covers := wit₀.statRes.covers }
  obtain ⟨dynStatRes₁', hDynTrans₁⟩ := wc₁.dynStatRes.transport_congr (vals₂ := env₁.vals)
    (fun _ _ h _ => h) (fun p e hm => hL'_ne p.1 (hnot_dyn1 ⟨p, e⟩ hm))
    (fun p e hm => by rw [hL'_ne p.1 (hnot_dyn1 ⟨p, e⟩ hm)]; exact e.hpin)
    (fun _ e _ => e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wc₁.dynStatRes.statUniq ℓ τ₁ τ₂ h1 h2)
  obtain ⟨dynStatRes₀', _⟩ := wit₀.dynStatRes.transport_congr (vals₂ := env₀.vals)
    (fun _ _ h _ => h) (fun p e hm => (hL'_ne p.1 (hnot_dyn0 ⟨p, e⟩ hm)).trans (congrFun hL_eq p.1))
    (fun p e hm => by rw [(hL'_ne p.1 (hnot_dyn0 ⟨p, e⟩ hm)).trans (congrFun hL_eq p.1)]; exact e.hpin)
    (fun _ e _ => e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wit₀.dynStatRes.statUniq ℓ τ₁ τ₂ h1 h2)
  let slotResWit₀' : Option (CharonSlotResWit sc.env sc.ctx sc.bridge L' γt wit₀.slotRes) :=
    open Classical in
    wit₀.slotResWit.bind fun w =>
      if h : (∀ ty_orig, w.loanResKind ℓ_ghost ≠ .full ty_orig) ∧
          (∀ ℓ_in ty_mr pt, w.loanResKind ℓ_ghost ≠ .nestedShell ℓ_in ty_mr pt) ∧
          (∀ ℓ ty_mr pt, w.loanResKind ℓ ≠ .nestedShell ℓ_ghost ty_mr pt) then
        some (w.congr_L
          (fun ℓ ty_orig hk => (hL'_ne ℓ fun heq => h.1 ty_orig (heq ▸ hk)).trans (congrFun hL_eq ℓ))
          (fun ℓ ℓ_in ty_mr pt hk =>
            ⟨(hL'_ne ℓ fun heq => h.2.1 ℓ_in ty_mr pt (heq ▸ hk)).trans (congrFun hL_eq ℓ),
             (hL'_ne ℓ_in fun heq => h.2.2 ℓ ty_mr pt (heq ▸ hk)).trans (congrFun hL_eq ℓ_in)⟩))
      else none
  iintro Hcore Hled₀ Habs₀ HargList
  icases call_evac_coreBody_pure_invs wc₁ $$ Hcore with
    ⟨%⟨hcoh, hinj, hpin_all, huns, hsbLeaf, hsymBFree, hfAbsFree⟩, Hcore⟩
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω_args wc₁.Γ Γ_symB' wc₁.S L' env₁ wc₁.vals_symB wc₁.extShrLoans := by
    have hext_g := call_evac_extShrLoans_none_of_loanFresh_pending hwf_args wc₁.extShrLoansSub hfresh_g
    have hext_n := call_evac_extShrLoans_none_of_loanFresh_pending hwf_args wc₁.extShrLoansSub hfresh_n
    have h0 := SymEnvCoherence_substLoan hcoh ℓ_ghost ℓ_new (call_evac_uniqueLoanDefs_of_pending hwf_args) hfresh_g
      hL'_ghost hL'_ne hfresh_n.getStaticLoan?_eq_none
      (fun σ e hc hg => ⟨hfr_sb_all_sr σ e (Or.inl hc) hg, hfr_in_all_sr σ e (Or.inl hc) hg⟩)
      hext_g hext_n
    rwa [hΩ_args_eq] at h0
  have hinj' : ExtRootLoanMapInj sc.ext Ω_args sc.sglob L' :=
    call_extRootLoanMapInj_fresh hinj hL'_args
  have hpin_all' : AllShrRefLoansPinned Ω_args Γ_symB' wc₁.S L' wc₁.ledSnaps wc₁.complSyms := by
    refine ⟨fun x v hx ℓ hlr => ?_, fun u v hu ℓ hlr => ?_, fun A hA e he ℓ hlr => ?_, fun σ e hc hg => ?_, fun sn hsn ℓ hlr => ?_⟩
    · have hl : ℓ ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inl ⟨x, v, hx,
        hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩)
      rw [hL'_args ℓ hl]; exact hpin_all.1 x v hx ℓ hlr
    · have hl : ℓ ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu,
        hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩))
      rw [hL'_args ℓ hl]; exact hpin_all.2.1 u v hu ℓ hlr
    · have hl : ℓ ∈ Ω_args.allLoans := (mem_allLoans_iff_containsLoan Ω_args ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨e, he, by
          cases e with
          | borrowShr _ _ =>
            rcases hlr with h1 | h2
            · simp [AbsProjEntry.containsLoanShr] at h1
            · simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h2
          | borrowMut _ _ =>
            rcases hlr with h1 | h2
            · simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]
              exact Or.inr (SymVal.containsLoan_of_containsLoanShr (by simpa [AbsProjEntry.containsLoanShr] using h1))
            · simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]
              exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes (by simpa [AbsProjEntry.containsBorrowShrRes] using h2))
          | loanShr _ _ =>
            rcases hlr with h1 | h2
            · simp only [AbsProjEntry.containsLoanShr, Bool.or_eq_true] at h1
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]
              exact h1.imp id SymVal.containsLoan_of_containsLoanShr
            · simp only [AbsProjEntry.containsBorrowShrRes] at h2
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]
              exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes h2)
          | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            rcases hlr with h1 | h2
            · simp [AbsProjEntry.containsLoanShr] at h1
            · simp [AbsProjEntry.containsBorrowShrRes] at h2⟩⟩)))
      rw [hL'_args ℓ hl]; exact hpin_all.2.2.1 A hA e he ℓ hlr
    · rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
      rcases hg with ⟨e₀, hg₀, rfl⟩
      have h0 := hpin_all.2.2.2.1 σ e₀ hc hg₀
      have hfg₀ := hfr_sb_g σ e₀ hg₀
      refine ⟨fun ℓ hb => ?_, fun ℓ hlr => ?_⟩
      · obtain ⟨ℓ₀, hb₀, rfl⟩ := os_evac_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.valSym hb
        have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
          subst heq; have hc0 := SymVal.containsLoan_of_containsBorrowShrRes hb₀; rw [hfg₀.1] at hc0; cases hc0
        rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact h0.1 ℓ₀ hb₀
      · dsimp only [SymBValEntry.substLoan] at hlr
        rcases hlr with h1 | h2
        · exfalso; rw [os_evac_inner_containsLoanShr_false] at h1; cases h1
        · obtain ⟨ℓ₀, h0', rfl⟩ := os_evac_inner_substLoan_containsBorrowShrRes_rev ℓ_ghost ℓ_new ℓ e₀.inner h2
          have hne₀ : ℓ₀ ≠ ℓ_ghost := fun heq => by
            subst heq; have hc0 := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h0'
            rw [hfg₀.2] at hc0; cases hc0
          rw [osib_substLoan_loan_eq hL'_ghost hL'_ne hne₀]; exact h0.2 ℓ₀ (Or.inr h0')
    · rw [hls_eq] at hsn
      exact call_evac_ledSnaps_pinned_step wit₀ hfresh_g_pre hL'_ne (hls_eq ▸ hpin_all.2.2.2.2) hsn hlr
  have hpin_sb₀' : ∀ σ e, Ω_preArgs.containsSymB σ → Γ_symB'.get? σ = some e →
      (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (L' ℓ)).isSome = true) ∧
      (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (L' ℓ)).isSome = true) := fun σ e hc hg =>
    call_evac_sb_pinned_step wit₀ hL_eq hΓB_eq hL'_ghost hL'_ne hfr_sb_g h_wit0_inv.2.2.2.2.1 σ e hc hg
  have hpin_sn₀' : ∀ sn ∈ ledger₀'.entries.map (·.snap), ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
      (wit₀.S.get? (L' ℓ)).isSome = true := fun sn hsn ℓ hlr =>
    call_evac_ledSnaps_pinned_step wit₀ hfresh_g_pre (fun ℓ h => (hL'_ne ℓ h).trans (congrFun hL_eq ℓ))
      h_wit0_inv.2.2.2.2.2 (hsn_eq₀ ▸ hsn) hlr
  have hhas_mut_all : ∀ ℓ ty, hasLoanMutAt Ω_args ℓ ty → ℓ ∈ Ω_args.allLoans :=
    call_evac_hasLoanMutAt_mem_allLoans Ω_args
  have huns' : UnsizeReadyInv sc.ctx wc₁.slotRes L' wc₁.U Ω_args :=
    call_evac_unsizeReadyInv_step huns hL'_args hhas_mut_all
  have hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω_args wc₁.Γ Γ_symB' wc₁.vals_symB env₁ :=
    call_evac_sbLeaf_step hsbLeaf
  have hbag1_sub_nil : bag₁'.subpins = [] := by dsimp only [bag₁']; rw [hsymBFree.1]; rfl
  have hsymBf' : CallShrWandsBag.symBFreeCoherent Γ_symB' Γ_symB_free' bag₁' :=
    call_evac_symBFreeCoherent_step hsymBFree hbag1_sub_nil
  have hfAbsf' : CallShrWandsBag.fAbsFreeCoherent Ω_args wc₁.F_abs wc₁.F_abs_free bag₁' :=
    call_evac_fAbsFree_step wc₁.callShrBag bag₁' hfAbsFree hfresh_g hfresh_n hnot_bag hL'_ren hcanc₁_ren hpark_frac_eq₁
      ⟨fun w hw => trW rfl hL'_ren w (hnot_bag.1 w hw).1 (hnot_bag.1 w hw).2.2,
       fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      ⟨fun r hr => trR hL'_ren r (hnot_bag.2 r hr), fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have hbag₁_sub : ∀ s' ∈ bag₁'.subpins,
      (∀ ℓ, s'.e_half.valSym.containsBorrowShrRes ℓ = true → (wc₁.S.get? (L' ℓ)).isSome = true) ∧
      (∀ ℓ, (s'.e_half.inner.containsLoanShr ℓ = true ∨ s'.e_half.inner.containsBorrowShrRes ℓ = true) →
        (wc₁.S.get? (L' ℓ)).isSome = true) := fun s' hs' => by
    rw [hbag1_sub_nil] at hs'; cases hs'
  have hbag0_sub_nil : bag₀'.subpins = [] := by dsimp only [bag₀']; rw [h_wit0_inv.2.2.2.1]; rfl
  have hbag₀_sub : ∀ s' ∈ bag₀'.subpins,
      (∀ ℓ, s'.e_half.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (L' ℓ)).isSome = true) ∧
      (∀ ℓ, (s'.e_half.inner.containsLoanShr ℓ = true ∨ s'.e_half.inner.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (L' ℓ)).isSome = true) := fun s' hs' => by
    rw [hbag0_sub_nil] at hs'; cases hs'
  let wit₀' : CharonStateWit sc γt Ω_preArgs env₀ :=
    { wit₀ with
      L := L', Γ_symB := Γ_symB', Γ_symB_free := Γ_symB_free'
      callShrBag := bag₀', callShrBagRetPinned := hbag₀_ret, callShrBagParkedPinned := hbag₀_park
      callShrSubpinsPinned := hbag₀_sub
      ledger := ledger₀', absLedger := absLedger₀', statRes := statRes₀', dynStatRes := dynStatRes₀'
      localShrSide := localShrSide', absShrSide := absShrSide', slotResWit := slotResWit₀' }
  let wc₁' : CharonStateWitCore sc γt Ω_args env₁ :=
    { wc₁ with
      L := L', Γ_symB := Γ_symB', Γ_symB_free := Γ_symB_free'
      callShrBag := bag₁', callShrBagRetPinned := hbag₁_ret, callShrBagParkedPinned := hbag₁_park
      callShrSubpinsPinned := hbag₁_sub
      statRes := statRes₁', dynStatRes := dynStatRes₁'
      localShrSide := localShrSide', absShrSide := absShrSide', slotResWit := none }
  have hbag₁_phys :
      (∀ w' ∈ bag₁'.wands,
        (∀ p' ∈ w'.retLoans, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retLoans, L' p'.1 = wc₁.L p.1) ∧
        (∀ p' ∈ w'.retCollected, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retCollected, L' p'.1 = wc₁.L p.1) ∧
        (∀ p' ∈ w'.parkedIn, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.parkedIn, L' p'.ℓ_in = wc₁.L p.ℓ_in)) ∧
      (bag₁'.relays.map (·.ℓ_phys) = wc₁.callShrBag.relays.map (·.ℓ_phys)) := by
    refine ⟨fun w' hw' => ?_, ?_⟩
    · simp only [bag₁', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩
      refine ⟨fun p' hp' => ?_, fun p' hp' => ?_, fun p' hp' => ?_⟩
      · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact ⟨w, hw, p, hp, hL'_ren p.1 ((hnot_bag.1 w hw).1 p hp)⟩
      · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact ⟨w, hw, p, hp, hL'_ren p.1 ((hnot_bag.1 w hw).2.1 p hp)⟩
      · rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        exact ⟨w, hw, p, hp, hL'_ren p.ℓ_in ((hnot_bag.1 w hw).2.2 p hp)⟩
    · dsimp only [bag₁']; rw [List.map_map]
      suffices haux : ∀ (xs : List (CallRelayLedgerEntry T GF Eff pc wc₁.S wc₁.L γt))
          (hx : ∀ r ∈ xs, r.ℓ_root ≠ ℓ_ghost),
          (xs.attach.map fun p => (trR hL'_ren p.1 (hx p.1 p.2)).ℓ_phys) = xs.map (·.ℓ_phys) from
        haux wc₁.callShrBag.relays hnot_bag.2
      intro xs hx; induction xs with | nil => rfl | cons r rs ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def] at ih ⊢
        exact congrArg _ (by simpa [List.map_map, Function.comp_def] using ih fun z hz => hx z (.tail _ hz))
  iexists wit₀', wc₁'
  isplitr
  · ipureintro
    refine ⟨hL'_args, hL'_pre, rfl, hΓ_args, hΓ_sb', rfl, rfl, hS_mono,
      hFab_eq, hFabf_eq, hsrq_eq, hcs_eq, by rw [hsn_eq₀, hls_eq], rfl, rfl,
      hbag_w_eq, hbag_r_eq, hbag_c_eq, hba_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hphys_led_eq, hphys_abs_eq,
      hsb_sym', hsb'_no, hsbf'_no, hlocSide_no, habsSide_no, hbag₁_no.1, hbag₁_no.2,
      hqret₀', hlocSide_cov', habsSide_cov', hbag0_sub_nil,
      hpin_sb₀', hpin_sn₀',
      hsb_old', h_sum_phys', h_sum_sym', h_res_sym_args, h_symB_loc', h_symB_an',
      hbag₁_phys.1, hbag₁_phys.2⟩
  isplitl [Hcore]
  · iapply (call_evac_coreBody_step wc₁ wc₁' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hfresh_g hL'_ghost hL'_ne hL'_args hnot_drop hfr_sb_g hfr_sbf_g
      hcoh' hinj' hpin_all' huns' hsbLeaf' hsymBf' hfAbsf' hbag₁_inv hDynTrans₁
      (fun rel₁ hm₁ _ => ⟨trR hL'_ren rel₁ (hnot_bag.2 rel₁ hm₁),
        List.mem_map.mpr ⟨⟨rel₁, hm₁⟩, List.mem_attach _ _, rfl⟩, rfl, rfl, rfl⟩))
    iexact Hcore
  isplitl [Hled₀]; · iapply hLedTrans₀; iexact Hled₀
  isplitl [Habs₀]; · iapply hAbsTrans₀; iexact Habs₀
  · iapply (call_callArgValListRes_congr_L sc.env sc.ctx sc.bridge wc₁.Γ wc₁.Γ_symB Γ_symB' wc₁.S γt
      wc₁.loanTy? wc₁.U F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs
      fun v hv ℓ hℓ => hL'_pre ℓ (h_args_loans_pre v hv ℓ hℓ)).1
    iexact HargList

/-- Multi-loan Stage-6 pre-pass evacuation fold over `guardLoans : List LLBC.Loan`. -/
theorem call_evacuateFreshLoansCore
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr₀ : StackFrame (BasicMem T))
    (Ω_preArgs Ω_args : SymState) (env₀ env₁ : SymExecEnv sc.ctx)
    (wit₀ : CharonStateWit sc γt Ω_preArgs env₀)
    (wc₁ : CharonStateWitCore sc γt Ω_args env₁)
    (F_args : Nat → BorShrFracMap) (argVals : List SymVal) (inputTys : List SymTy)
    (a_args : rightProdType (inputTys.map sc.ctx.carrier))
    (mrArgs : List (MrValue × _root_.MiniRust.Ty))
    (guardSyms : List SymId) (guardLoans : List LLBC.Loan)
    (hwf_args : StateWFWithPending krate sc.opaqueAdts sc.ext Ω_args argVals)
    (hfresh_all : ∀ ℓ ∈ guardLoans, Ω_args.LoanFresh ℓ)
    (h_args_abs : Ω_args.abs = Ω_preArgs.abs)
    (h_loc_hosted : ∀ ℓ_r, SymHoleHostedLoanShr Ω_args ℓ_r ↔ SymHoleHostedLoanShr Ω_preArgs ℓ_r)
    (h_args_loans_pre : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω_preArgs.allLoans)
    (h_eq_w : wc₁.L = wit₀.L ∧
      (∀ σ ∈ Ω_args.allSyms, wc₁.Γ.get? σ = wit₀.Γ.get? σ) ∧
      (∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e → ∀ σ',
        (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
        wc₁.Γ.get? σ' = wit₀.Γ.get? σ') ∧
      wc₁.Γ_symB = wit₀.Γ_symB ∧
      wc₁.Γ_symB_free = wit₀.Γ_symB_free ∧
      (∀ ℓ pin, wit₀.S.get? ℓ = some pin → wc₁.S.get? ℓ = some pin) ∧
      wc₁.F_abs = wit₀.F_abs ∧ wc₁.F_abs_free = wit₀.F_abs_free ∧
      wc₁.shrReqs = wit₀.shrReqs ∧ wc₁.complSyms = wit₀.complSyms ∧
      wc₁.ledSnaps = wit₀.ledger.entries.map (·.snap) ∧
      wc₁.localShrSide = wit₀.localShrSide ∧ wc₁.absShrSide = wit₀.absShrSide ∧
      (wc₁.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        wit₀.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
      (wc₁.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        wit₀.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
      (∀ ℓ, wc₁.callShrBag.cancelledFracSym ℓ = wit₀.callShrBag.cancelledFracSym ℓ) ∧
      wc₁.callShrBag.addrPins = wit₀.callShrBag.addrPins)
    (h_sb_sym_evac : ∀ σ₀ e, wc₁.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
      e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀)
    (h_wit0_inv : (∀ e ∈ wit₀.ledger.entries, e.q_ret.isSome = true) ∧
      wit₀.localShrSide.Covers wit₀.ledger (some wit₀.callShrBag.addrPins) ∧
      wit₀.absShrSide.Covers (wit₀.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
        (some wit₀.callShrBag.addrPins) ∧
      wit₀.callShrBag.subpins = [] ∧
      (∀ σ e, Ω_preArgs.containsSymB σ → wit₀.Γ_symB.get? σ = some e →
        (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀.S.get? (wit₀.L ℓ)).isSome = true) ∧
        (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
          (wit₀.S.get? (wit₀.L ℓ)).isSome = true)) ∧
      (∀ sn ∈ wit₀.ledger.entries.map (·.snap), ∀ ℓ,
        (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
        (wit₀.S.get? (wit₀.L ℓ)).isSome = true))
    (hsb_old : ∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁.complSyms) → wc₁.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
        ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans))
    (h_sum_phys_args : ∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
      stateShrFracSumPhys wc₁.S.ownsSnapFn sc.env.krate Ω_args wc₁.Γ_symB wc₁.L
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_p wc₁.complSyms +
      callArgListShrFracSum wc₁.S.ownsSnapFn wc₁.L F_args 0 argVals ℓ_p =
      stateShrFracSumPhys wit₀.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀.Γ_symB wit₀.L
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_p wit₀.complSyms)
    (h_sum_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
      (∀ eg ∈ sc.sglob.entries, wc₁.L ℓ_v ≠ eg.staticLoan) →
      stateShrFracSumSym (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) sc.env.krate Ω_args wc₁.Γ_symB
        wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v wc₁.complSyms +
      callArgListShrFracSum (fun ℓ => wc₁.S.ownsSnapFn (wc₁.L ℓ)) id F_args 0 argVals ℓ_v =
      stateShrFracSumSym (fun ℓ => wit₀.S.ownsSnapFn (wit₀.L ℓ)) sc.env.krate Ω_preArgs wit₀.Γ_symB
        wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v wit₀.complSyms)
    (h_res_sym_args : ∀ ℓ_v ∈ Ω_args.allLoans,
      stateResOnlyFracSum wc₁.S.ownsSnapFn Ω_args id wc₁.F_loc wc₁.F_anon wc₁.F_abs ℓ_v =
      stateResOnlyFracSum wit₀.S.ownsSnapFn Ω_preArgs id wit₀.F_loc wit₀.F_anon wit₀.F_abs ℓ_v)
    (h_symB_loc_args : ∀ ℓ_p,
      (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0)
    (h_symB_an_args : ∀ ℓ_p,
      (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀.S.ownsSnapFn wit₀.Γ_symB wit₀.L ℓ_p v₀ = 0) →
      ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁.S.ownsSnapFn wc₁.Γ_symB wc₁.L ℓ_p v = 0) :
    CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁ -∗
    wit₀.ledger.inv -∗ wit₀.absLedger.inv -∗
    CallArgValListRes sc.env sc.ctx sc.bridge wc₁.L wc₁.Γ wc₁.Γ_symB wc₁.S γt wc₁.loanTy? wc₁.U
      F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs -∗
    ∃ (wit₀' : CharonStateWit sc γt Ω_preArgs env₀)
      (wc₁' : CharonStateWitCore sc γt Ω_args env₁),
      ⌜(∀ ℓ ∈ Ω_args.allLoans, wc₁'.L ℓ = wc₁.L ℓ) ∧
       (∀ ℓ ∈ Ω_preArgs.allLoans, wc₁'.L ℓ = wc₁.L ℓ) ∧
       wc₁'.L = wit₀'.L ∧
       (∀ σ ∈ Ω_args.allSyms, wc₁'.Γ.get? σ = wit₀'.Γ.get? σ) ∧
       (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ σ',
         (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
         wc₁'.Γ.get? σ' = wit₀'.Γ.get? σ') ∧
       wc₁'.Γ_symB = wit₀'.Γ_symB ∧
       wc₁'.Γ_symB_free = wit₀'.Γ_symB_free ∧
       (∀ ℓ pin, wit₀'.S.get? ℓ = some pin → wc₁'.S.get? ℓ = some pin) ∧
       wc₁'.F_abs = wit₀'.F_abs ∧ wc₁'.F_abs_free = wit₀'.F_abs_free ∧
       wc₁'.shrReqs = wit₀'.shrReqs ∧ wc₁'.complSyms = wit₀'.complSyms ∧
       wc₁'.ledSnaps = wit₀'.ledger.entries.map (·.snap) ∧
       wc₁'.localShrSide = wit₀'.localShrSide ∧ wc₁'.absShrSide = wit₀'.absShrSide ∧
       (wc₁'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
         wit₀'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
       (wc₁'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
         wit₀'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
       (∀ ℓ, wc₁'.callShrBag.cancelledFracSym ℓ = wit₀'.callShrBag.cancelledFracSym ℓ) ∧
       wc₁'.callShrBag.addrPins = wit₀'.callShrBag.addrPins ∧
       wc₁'.Γ = wc₁.Γ ∧ wc₁'.vals_symB = wc₁.vals_symB ∧ wc₁'.S = wc₁.S ∧
       wc₁'.anonTy? = wc₁.anonTy? ∧ wc₁'.anonApp? = wc₁.anonApp? ∧
       wc₁'.F_loc = wc₁.F_loc ∧ wc₁'.F_anon = wc₁.F_anon ∧ wc₁'.F_abs = wc₁.F_abs ∧
       wc₁'.F_abs_free = wc₁.F_abs_free ∧ wc₁'.complSyms = wc₁.complSyms ∧
       wc₁'.llbcLoc = wc₁.llbcLoc ∧ wc₁'.llbcAnon = wc₁.llbcAnon ∧
       wc₁'.slotRes = wc₁.slotRes ∧ wc₁'.U = wc₁.U ∧ wc₁'.ectx = wc₁.ectx ∧
       wc₁'.edges = wc₁.edges ∧ wc₁'.shrReqs = wc₁.shrReqs ∧ wc₁'.loanTy? = wc₁.loanTy? ∧
       wc₁'.ledSnaps = wc₁.ledSnaps ∧ wc₁'.extShrRetired = wc₁.extShrRetired ∧
       wc₁'.placePin = wc₁.placePin ∧ wc₁'.extShrLoans = wc₁.extShrLoans ∧
       wc₁'.callShrBag.addrPins = wc₁.callShrBag.addrPins ∧
       wit₀'.U = wit₀.U ∧ wit₀'.extShrRetired = wit₀.extShrRetired ∧
       wit₀'.callShrBag.addrPins = wit₀.callShrBag.addrPins ∧
       (wit₀'.ledger.entries.map (·.ℓ_phys) = wit₀.ledger.entries.map (·.ℓ_phys)) ∧
       (wit₀'.absLedger.entries.map (·.ℓ_phys) = wit₀.absLedger.entries.map (·.ℓ_phys)) ∧
       (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
         e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) ∧
       (∀ σ e, wc₁'.Γ_symB.get? σ = some e → ∀ ℓ ∈ guardLoans,
         e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
       (∀ σ e, wc₁'.Γ_symB_free.get? σ = some e → ∀ ℓ ∈ guardLoans,
         e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
       (∀ s ∈ wc₁'.localShrSide.entries, ∀ ℓ ∈ guardLoans, s.ℓ_root ≠ ℓ) ∧
       (∀ s ∈ wc₁'.absShrSide.entries, ∀ ℓ ∈ guardLoans, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
         ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
           entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) ∧
       (∀ w ∈ wc₁'.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ∉ guardLoans) ∧
         (∀ p ∈ w.retCollected, p.1 ∉ guardLoans) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ∉ guardLoans)) ∧
       (∀ r ∈ wc₁'.callShrBag.relays, r.ℓ_root ∉ guardLoans) ∧
       (∀ e ∈ wit₀'.ledger.entries, e.q_ret.isSome = true) ∧
       wit₀'.localShrSide.Covers wit₀'.ledger (some wit₀'.callShrBag.addrPins) ∧
       wit₀'.absShrSide.Covers (wit₀'.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
         (some wit₀'.callShrBag.addrPins) ∧
       wit₀'.callShrBag.subpins = [] ∧
       (∀ σ e, Ω_preArgs.containsSymB σ → wit₀'.Γ_symB.get? σ = some e →
         (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
         (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
           (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true)) ∧
       (∀ sn ∈ wit₀'.ledger.entries.map (·.snap), ∀ ℓ,
         (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
         (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
       (∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁'.complSyms) → wc₁'.Γ_symB.get? σ = some entry →
         (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
           ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)) ∧
       (∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
         stateShrFracSumPhys wc₁'.S.ownsSnapFn sc.env.krate Ω_args wc₁'.Γ_symB wc₁'.L
           wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_p wc₁'.complSyms +
         callArgListShrFracSum wc₁'.S.ownsSnapFn wc₁'.L F_args 0 argVals ℓ_p =
         stateShrFracSumPhys wit₀'.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀'.Γ_symB wit₀'.L
           wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_p wit₀'.complSyms) ∧
       (∀ ℓ_v ∈ Ω_args.allLoans,
         (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
         (∀ eg ∈ sc.sglob.entries, wc₁'.L ℓ_v ≠ eg.staticLoan) →
         stateShrFracSumSym (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) sc.env.krate Ω_args wc₁'.Γ_symB
           wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v wc₁'.complSyms +
         callArgListShrFracSum (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) id F_args 0 argVals ℓ_v =
         stateShrFracSumSym (fun ℓ => wit₀'.S.ownsSnapFn (wit₀'.L ℓ)) sc.env.krate Ω_preArgs wit₀'.Γ_symB
           wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v wit₀'.complSyms) ∧
       (∀ ℓ_v ∈ Ω_args.allLoans,
         stateResOnlyFracSum wc₁'.S.ownsSnapFn Ω_args id wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v =
         stateResOnlyFracSum wit₀'.S.ownsSnapFn Ω_preArgs id wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v) ∧
       (∀ ℓ_p,
         (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
         ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
       (∀ ℓ_p,
         (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
         ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
       (∀ w' ∈ wc₁'.callShrBag.wands,
         (∀ p' ∈ w'.retLoans, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retLoans, wc₁'.L p'.1 = wc₁.L p.1) ∧
         (∀ p' ∈ w'.retCollected, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.retCollected, wc₁'.L p'.1 = wc₁.L p.1) ∧
         (∀ p' ∈ w'.parkedIn, ∃ w ∈ wc₁.callShrBag.wands, ∃ p ∈ w.parkedIn, wc₁'.L p'.ℓ_in = wc₁.L p.ℓ_in)) ∧
       (wc₁'.callShrBag.relays.map (·.ℓ_phys) = wc₁.callShrBag.relays.map (·.ℓ_phys))⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁' ∗
      wit₀'.ledger.inv ∗ wit₀'.absLedger.inv ∗
      CallArgValListRes sc.env sc.ctx sc.bridge wc₁'.L wc₁'.Γ wc₁'.Γ_symB wc₁'.S γt wc₁'.loanTy? wc₁'.U
        F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs := by
  suffices hrec : ∀ (todo done : List LLBC.Loan)
      (wit₀c : CharonStateWit sc γt Ω_preArgs env₀) (wc₁c : CharonStateWitCore sc γt Ω_args env₁),
      (∀ ℓ ∈ todo, Ω_args.LoanFresh ℓ) →
      (wc₁c.L = wit₀c.L ∧
        (∀ σ ∈ Ω_args.allSyms, wc₁c.Γ.get? σ = wit₀c.Γ.get? σ) ∧
        (∀ σ₀ e, wc₁c.Γ_symB.get? σ₀ = some e → ∀ σ',
          (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
          wc₁c.Γ.get? σ' = wit₀c.Γ.get? σ') ∧
        wc₁c.Γ_symB = wit₀c.Γ_symB ∧
        wc₁c.Γ_symB_free = wit₀c.Γ_symB_free ∧
        (∀ ℓ pin, wit₀c.S.get? ℓ = some pin → wc₁c.S.get? ℓ = some pin) ∧
        wc₁c.F_abs = wit₀c.F_abs ∧ wc₁c.F_abs_free = wit₀c.F_abs_free ∧
        wc₁c.shrReqs = wit₀c.shrReqs ∧ wc₁c.complSyms = wit₀c.complSyms ∧
        wc₁c.ledSnaps = wit₀c.ledger.entries.map (·.snap) ∧
        wc₁c.localShrSide = wit₀c.localShrSide ∧ wc₁c.absShrSide = wit₀c.absShrSide ∧
        (wc₁c.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
          wit₀c.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
        (wc₁c.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
          wit₀c.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
        (∀ ℓ, wc₁c.callShrBag.cancelledFracSym ℓ = wit₀c.callShrBag.cancelledFracSym ℓ) ∧
        wc₁c.callShrBag.addrPins = wit₀c.callShrBag.addrPins) →
      (∀ σ₀ e, wc₁c.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
        e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) →
      ((∀ σ e, wc₁c.Γ_symB.get? σ = some e → ∀ ℓ ∈ done, e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
        (∀ σ e, wc₁c.Γ_symB_free.get? σ = some e → ∀ ℓ ∈ done, e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
        (∀ s ∈ wc₁c.localShrSide.entries, ∀ ℓ ∈ done, s.ℓ_root ≠ ℓ) ∧
        (∀ s ∈ wc₁c.absShrSide.entries, ∀ ℓ ∈ done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
          ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
            entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) ∧
        (∀ w ∈ wc₁c.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ∉ done) ∧
          (∀ p ∈ w.retCollected, p.1 ∉ done) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ∉ done)) ∧
        (∀ r ∈ wc₁c.callShrBag.relays, r.ℓ_root ∉ done)) →
      ((∀ e ∈ wit₀c.ledger.entries, e.q_ret.isSome = true) ∧
        wit₀c.localShrSide.Covers wit₀c.ledger (some wit₀c.callShrBag.addrPins) ∧
        wit₀c.absShrSide.Covers (wit₀c.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
          (some wit₀c.callShrBag.addrPins) ∧
        wit₀c.callShrBag.subpins = [] ∧
        (∀ σ e, Ω_preArgs.containsSymB σ → wit₀c.Γ_symB.get? σ = some e →
          (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀c.S.get? (wit₀c.L ℓ)).isSome = true) ∧
          (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
            (wit₀c.S.get? (wit₀c.L ℓ)).isSome = true)) ∧
        (∀ sn ∈ wit₀c.ledger.entries.map (·.snap), ∀ ℓ,
          (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
          (wit₀c.S.get? (wit₀c.L ℓ)).isSome = true)) →
      (∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁c.complSyms) → wc₁c.Γ_symB.get? σ = some entry →
        (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
          ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)) →
      (∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
        stateShrFracSumPhys wc₁c.S.ownsSnapFn sc.env.krate Ω_args wc₁c.Γ_symB wc₁c.L
          wc₁c.F_loc wc₁c.F_anon wc₁c.F_abs ℓ_p wc₁c.complSyms +
        callArgListShrFracSum wc₁c.S.ownsSnapFn wc₁c.L F_args 0 argVals ℓ_p =
        stateShrFracSumPhys wit₀c.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀c.Γ_symB wit₀c.L
          wit₀c.F_loc wit₀c.F_anon wit₀c.F_abs ℓ_p wit₀c.complSyms) →
      (∀ ℓ_v ∈ Ω_args.allLoans,
        (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
        (∀ eg ∈ sc.sglob.entries, wc₁c.L ℓ_v ≠ eg.staticLoan) →
        stateShrFracSumSym (fun ℓ => wc₁c.S.ownsSnapFn (wc₁c.L ℓ)) sc.env.krate Ω_args wc₁c.Γ_symB
          wc₁c.F_loc wc₁c.F_anon wc₁c.F_abs ℓ_v wc₁c.complSyms +
        callArgListShrFracSum (fun ℓ => wc₁c.S.ownsSnapFn (wc₁c.L ℓ)) id F_args 0 argVals ℓ_v =
        stateShrFracSumSym (fun ℓ => wit₀c.S.ownsSnapFn (wit₀c.L ℓ)) sc.env.krate Ω_preArgs wit₀c.Γ_symB
          wit₀c.F_loc wit₀c.F_anon wit₀c.F_abs ℓ_v wit₀c.complSyms) →
      (∀ ℓ_v ∈ Ω_args.allLoans,
        stateResOnlyFracSum wc₁c.S.ownsSnapFn Ω_args id wc₁c.F_loc wc₁c.F_anon wc₁c.F_abs ℓ_v =
        stateResOnlyFracSum wit₀c.S.ownsSnapFn Ω_preArgs id wit₀c.F_loc wit₀c.F_anon wit₀c.F_abs ℓ_v) →
      (∀ ℓ_p,
        (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀c.S.ownsSnapFn wit₀c.Γ_symB wit₀c.L ℓ_p v₀ = 0) →
        ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁c.S.ownsSnapFn wc₁c.Γ_symB wc₁c.L ℓ_p v = 0) →
      (∀ ℓ_p,
        (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀c.S.ownsSnapFn wit₀c.Γ_symB wit₀c.L ℓ_p v₀ = 0) →
        ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁c.S.ownsSnapFn wc₁c.Γ_symB wc₁c.L ℓ_p v = 0) →
      CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁c -∗
      wit₀c.ledger.inv -∗ wit₀c.absLedger.inv -∗
      CallArgValListRes sc.env sc.ctx sc.bridge wc₁c.L wc₁c.Γ wc₁c.Γ_symB wc₁c.S γt wc₁c.loanTy? wc₁c.U
        F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs -∗
      ∃ (wit₀' : CharonStateWit sc γt Ω_preArgs env₀)
        (wc₁' : CharonStateWitCore sc γt Ω_args env₁),
        ⌜(∀ ℓ ∈ Ω_args.allLoans, wc₁'.L ℓ = wc₁c.L ℓ) ∧
         (∀ ℓ ∈ Ω_preArgs.allLoans, wc₁'.L ℓ = wc₁c.L ℓ) ∧
         wc₁'.L = wit₀'.L ∧
         (∀ σ ∈ Ω_args.allSyms, wc₁'.Γ.get? σ = wit₀'.Γ.get? σ) ∧
         (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ σ',
           (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) →
           wc₁'.Γ.get? σ' = wit₀'.Γ.get? σ') ∧
         wc₁'.Γ_symB = wit₀'.Γ_symB ∧
         wc₁'.Γ_symB_free = wit₀'.Γ_symB_free ∧
         (∀ ℓ pin, wit₀'.S.get? ℓ = some pin → wc₁'.S.get? ℓ = some pin) ∧
         wc₁'.F_abs = wit₀'.F_abs ∧ wc₁'.F_abs_free = wit₀'.F_abs_free ∧
         wc₁'.shrReqs = wit₀'.shrReqs ∧ wc₁'.complSyms = wit₀'.complSyms ∧
         wc₁'.ledSnaps = wit₀'.ledger.entries.map (·.snap) ∧
         wc₁'.localShrSide = wit₀'.localShrSide ∧ wc₁'.absShrSide = wit₀'.absShrSide ∧
         (wc₁'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
           wit₀'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
         (wc₁'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
           wit₀'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
         (∀ ℓ, wc₁'.callShrBag.cancelledFracSym ℓ = wit₀'.callShrBag.cancelledFracSym ℓ) ∧
         wc₁'.callShrBag.addrPins = wit₀'.callShrBag.addrPins ∧
         wc₁'.Γ = wc₁c.Γ ∧ wc₁'.vals_symB = wc₁c.vals_symB ∧ wc₁'.S = wc₁c.S ∧
         wc₁'.anonTy? = wc₁c.anonTy? ∧ wc₁'.anonApp? = wc₁c.anonApp? ∧
         wc₁'.F_loc = wc₁c.F_loc ∧ wc₁'.F_anon = wc₁c.F_anon ∧ wc₁'.F_abs = wc₁c.F_abs ∧
         wc₁'.F_abs_free = wc₁c.F_abs_free ∧ wc₁'.complSyms = wc₁c.complSyms ∧
         wc₁'.llbcLoc = wc₁c.llbcLoc ∧ wc₁'.llbcAnon = wc₁c.llbcAnon ∧
         wc₁'.slotRes = wc₁c.slotRes ∧ wc₁'.U = wc₁c.U ∧ wc₁'.ectx = wc₁c.ectx ∧
         wc₁'.edges = wc₁c.edges ∧ wc₁'.shrReqs = wc₁c.shrReqs ∧ wc₁'.loanTy? = wc₁c.loanTy? ∧
         wc₁'.ledSnaps = wc₁c.ledSnaps ∧ wc₁'.extShrRetired = wc₁c.extShrRetired ∧
         wc₁'.placePin = wc₁c.placePin ∧ wc₁'.extShrLoans = wc₁c.extShrLoans ∧
         wc₁'.callShrBag.addrPins = wc₁c.callShrBag.addrPins ∧
         wit₀'.U = wit₀c.U ∧ wit₀'.extShrRetired = wit₀c.extShrRetired ∧
         wit₀'.callShrBag.addrPins = wit₀c.callShrBag.addrPins ∧
         (wit₀'.ledger.entries.map (·.ℓ_phys) = wit₀c.ledger.entries.map (·.ℓ_phys)) ∧
         (wit₀'.absLedger.entries.map (·.ℓ_phys) = wit₀c.absLedger.entries.map (·.ℓ_phys)) ∧
         (∀ σ₀ e, wc₁'.Γ_symB.get? σ₀ = some e → ∀ s ∈ guardSyms,
           e.valSym.containsSym s = false ∧ ∀ τ₀, ¬ e.inner.ContainsPlainSymTy s τ₀) ∧
         (∀ σ e, wc₁'.Γ_symB.get? σ = some e → ∀ ℓ ∈ todo ++ done,
           e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
         (∀ σ e, wc₁'.Γ_symB_free.get? σ = some e → ∀ ℓ ∈ todo ++ done,
           e.valSym.containsLoan ℓ = false ∧ e.inner.containsLoan ℓ = false) ∧
         (∀ s ∈ wc₁'.localShrSide.entries, ∀ ℓ ∈ todo ++ done, s.ℓ_root ≠ ℓ) ∧
         (∀ s ∈ wc₁'.absShrSide.entries, ∀ ℓ ∈ todo ++ done, s.ℓ_root ≠ ℓ ∧ s.snap.containsLoan ℓ = false ∧
           ∀ σ entry, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some entry →
             entry.valSym.containsLoan ℓ = false ∧ entry.inner.containsLoan ℓ = false) ∧
         (∀ w ∈ wc₁'.callShrBag.wands, (∀ p ∈ w.retLoans, p.1 ∉ todo ++ done) ∧
           (∀ p ∈ w.retCollected, p.1 ∉ todo ++ done) ∧ (∀ p ∈ w.parkedIn, p.ℓ_in ∉ todo ++ done)) ∧
         (∀ r ∈ wc₁'.callShrBag.relays, r.ℓ_root ∉ todo ++ done) ∧
         (∀ e ∈ wit₀'.ledger.entries, e.q_ret.isSome = true) ∧
         wit₀'.localShrSide.Covers wit₀'.ledger (some wit₀'.callShrBag.addrPins) ∧
         wit₀'.absShrSide.Covers (wit₀'.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
           (some wit₀'.callShrBag.addrPins) ∧
         wit₀'.callShrBag.subpins = [] ∧
       (∀ σ e, Ω_preArgs.containsSymB σ → wit₀'.Γ_symB.get? σ = some e →
         (∀ ℓ, e.valSym.containsBorrowShrRes ℓ = true → (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
         (∀ ℓ, (e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) →
           (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true)) ∧
       (∀ sn ∈ wit₀'.ledger.entries.map (·.snap), ∀ ℓ,
         (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
         (wit₀'.S.get? (wit₀'.L ℓ)).isSome = true) ∧
         (∀ σ entry, (σ ∈ Ω_args.allSyms ∨ σ ∈ wc₁'.complSyms) → wc₁'.Γ_symB.get? σ = some entry →
           (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) →
             ℓ ∈ Ω_args.allLoans ∧ ℓ ∈ Ω_preArgs.allLoans)) ∧
         (∀ ℓ_p, (∀ eg ∈ sc.sglob.entries, ℓ_p ≠ eg.staticLoan) →
           stateShrFracSumPhys wc₁'.S.ownsSnapFn sc.env.krate Ω_args wc₁'.Γ_symB wc₁'.L
             wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_p wc₁'.complSyms +
           callArgListShrFracSum wc₁'.S.ownsSnapFn wc₁'.L F_args 0 argVals ℓ_p =
           stateShrFracSumPhys wit₀'.S.ownsSnapFn sc.env.krate Ω_preArgs wit₀'.Γ_symB wit₀'.L
             wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_p wit₀'.complSyms) ∧
         (∀ ℓ_v ∈ Ω_args.allLoans,
           (∀ gid entry, sc.sglobSig gid = some entry → entry.loanId ≠ ℓ_v) →
           (∀ eg ∈ sc.sglob.entries, wc₁'.L ℓ_v ≠ eg.staticLoan) →
           stateShrFracSumSym (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) sc.env.krate Ω_args wc₁'.Γ_symB
             wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v wc₁'.complSyms +
           callArgListShrFracSum (fun ℓ => wc₁'.S.ownsSnapFn (wc₁'.L ℓ)) id F_args 0 argVals ℓ_v =
           stateShrFracSumSym (fun ℓ => wit₀'.S.ownsSnapFn (wit₀'.L ℓ)) sc.env.krate Ω_preArgs wit₀'.Γ_symB
             wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v wit₀'.complSyms) ∧
         (∀ ℓ_v ∈ Ω_args.allLoans,
           stateResOnlyFracSum wc₁'.S.ownsSnapFn Ω_args id wc₁'.F_loc wc₁'.F_anon wc₁'.F_abs ℓ_v =
           stateResOnlyFracSum wit₀'.S.ownsSnapFn Ω_preArgs id wit₀'.F_loc wit₀'.F_anon wit₀'.F_abs ℓ_v) ∧
         (∀ ℓ_p,
           (∀ y v₀, Ω_preArgs.getLocal? y = some (.live v₀) → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
           ∀ x v, Ω_args.getLocal? x = some (.live v) → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
         (∀ ℓ_p,
           (∀ u₀ v₀, Ω_preArgs.getAnon? u₀ = some v₀ → valSymBShrFracSum wit₀'.S.ownsSnapFn wit₀'.Γ_symB wit₀'.L ℓ_p v₀ = 0) →
           ∀ u v, Ω_args.getAnon? u = some v → valSymBShrFracSum wc₁'.S.ownsSnapFn wc₁'.Γ_symB wc₁'.L ℓ_p v = 0) ∧
         (∀ w' ∈ wc₁'.callShrBag.wands,
           (∀ p' ∈ w'.retLoans, ∃ w ∈ wc₁c.callShrBag.wands, ∃ p ∈ w.retLoans, wc₁'.L p'.1 = wc₁c.L p.1) ∧
           (∀ p' ∈ w'.retCollected, ∃ w ∈ wc₁c.callShrBag.wands, ∃ p ∈ w.retCollected, wc₁'.L p'.1 = wc₁c.L p.1) ∧
           (∀ p' ∈ w'.parkedIn, ∃ w ∈ wc₁c.callShrBag.wands, ∃ p ∈ w.parkedIn, wc₁'.L p'.ℓ_in = wc₁c.L p.ℓ_in)) ∧
         (wc₁'.callShrBag.relays.map (·.ℓ_phys) = wc₁c.callShrBag.relays.map (·.ℓ_phys))⌝ ∗
        CharonStateCoreBody (sc := sc) γt γf fr₀ Ω_args env₁ wc₁' ∗
        wit₀'.ledger.inv ∗ wit₀'.absLedger.inv ∗
        CallArgValListRes sc.env sc.ctx sc.bridge wc₁'.L wc₁'.Γ wc₁'.Γ_symB wc₁'.S γt wc₁'.loanTy? wc₁'.U
          F_args 0 argVals inputTys (unpackRightProd sc.ctx inputTys a_args) mrArgs by
    have h0 := hrec guardLoans [] wit₀ wc₁ hfresh_all h_eq_w h_sb_sym_evac
      ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
       fun _ _ _ h => (by cases h), fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩,
       fun _ _ h => (by cases h)⟩ h_wit0_inv hsb_old h_sum_phys_args h_sum_sym_args h_res_sym_args h_symB_loc_args h_symB_an_args
    simpa only [List.append_nil] using h0
  intro todo; induction todo with
  | nil =>
    intro done wit₀c wc₁c _ heq hsb hdone hwit0 hsbo hsp hss hrs hsbl hsba
    iintro Hcore Hled Habs Harg
    iexists wit₀c, wc₁c
    isplitr
    · ipureintro
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1,
        heq.2.2.2.2.2.1, heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.1,
        heq.2.2.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.2.2.2.1,
        heq.2.2.2.2.2.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        heq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hsb, hdone.1, hdone.2.1, hdone.2.2.1, hdone.2.2.2.1, hdone.2.2.2.2.1, hdone.2.2.2.2.2,
        hwit0.1, hwit0.2.1, hwit0.2.2.1, hwit0.2.2.2.1, hwit0.2.2.2.2.1, hwit0.2.2.2.2.2, hsbo, hsp, hss, hrs, hsbl, hsba,
        fun w hw => ⟨fun p hp => ⟨w, hw, p, hp, rfl⟩, fun p hp => ⟨w, hw, p, hp, rfl⟩, fun p hp => ⟨w, hw, p, hp, rfl⟩⟩, rfl⟩
    iframe Hcore Hled Habs Harg
  | cons ℓ_hd todo_tl ih =>
    intro done wit₀c wc₁c hfr_td heq hsb hdone hwit0 hsbo hsp hss hrs hsbl hsba
    iintro Hcore Hled Habs Harg
    icases call_evacuateOneFreshLoan sc γt γf fr₀ Ω_preArgs Ω_args env₀ env₁ wit₀c wc₁c
        F_args argVals inputTys a_args mrArgs guardSyms done todo_tl hwf_args (hfr_td ℓ_hd (.head _))
        h_args_abs h_loc_hosted h_args_loans_pre heq hsb hdone hwit0 hsbo hsp hss hrs hsbl hsba $$
        Hcore Hled Habs Harg with
      ⟨%wit₀1, %wc₁1, %⟨hL1_a, hL1_p, heq1_L, heq1_G_a, heq1_G_sb, heq1_GB, heq1_GBf, heq1_S,
        heq1_Fab, heq1_Fabf, heq1_srq, heq1_cs, heq1_ls, heq1_lsd, heq1_asd, heq1_bw, heq1_br, heq1_bc, heq1_ba,
        hc_G, hc_vsb, hc_S, hc_an, hc_app, hc_Fl, hc_Fa, hc_Fab, hc_Fabf, hc_cs, hc_ll, hc_la,
        hc_sr, hc_U, hc_ec, hc_ed, hc_srq, hc_lt, hc_ls, hc_ret, hc_pp, hc_ex, hc_ba,
        h0_U, h0_ret, h0_ba, h0_lp, h0_ap, hsb1, h1_sb, h1_sbf, h1_ls, h1_as, h1_bw, h1_br,
        h1_qr, h1_lc, h1_ac, h1_sp, h1_sbp, h1_snp, h1_sbo, h1_spn, h1_ssn, h1_rsn, h1_sbl, h1_sba, h1_bw_p, h1_br_p⟩,
       Hcore1, Hled1, Habs1, Harg1⟩
    have heq_rec := (And.intro heq1_L (And.intro heq1_G_a (And.intro heq1_G_sb (And.intro heq1_GB (And.intro heq1_GBf
      (And.intro heq1_S (And.intro heq1_Fab
      (And.intro heq1_Fabf (And.intro heq1_srq (And.intro heq1_cs (And.intro heq1_ls
      (And.intro heq1_lsd (And.intro heq1_asd (And.intro heq1_bw (And.intro heq1_br (And.intro heq1_bc heq1_ba))))))))))))))))
    icases ih (ℓ_hd :: done) wit₀1 wc₁1 (fun x hx => hfr_td x (.tail _ hx)) heq_rec hsb1
        ⟨h1_sb, h1_sbf, h1_ls, h1_as, h1_bw, h1_br⟩ ⟨h1_qr, h1_lc, h1_ac, h1_sp, h1_sbp, h1_snp⟩ h1_sbo
        h1_spn h1_ssn h1_rsn h1_sbl h1_sba $$ Hcore1 Hled1 Habs1 Harg1 with
      ⟨%wit₀2, %wc₁2, %⟨hL2_a, hL2_p, rL, rG_a, rG_sb, rGB, rGBf, rS, rFab, rFabf, rsrq, rcs, rls,
        rlsd, rasd, rbw, rbr, rbc, rba, rc_G, rc_vsb, rc_S, rc_an, rc_app, rc_Fl, rc_Fa, rc_Fab, rc_Fabf,
        rc_cs, rc_ll, rc_la, rc_sr, rc_U, rc_ec, rc_ed, rc_srq, rc_lt, rc_ls, rc_ret, rc_pp, rc_ex, rc_ba,
        r0_U, r0_ret, r0_ba, r0_lp, r0_ap, rsb2, r2_sb, r2_sbf, r2_ls, r2_as, r2_bw, r2_br,
        r2_qr, r2_lc, r2_ac, r2_sp, r2_sbp, r2_snp, r2_sbo, r2_spn, r2_ssn, r2_rsn, r2_sbl, r2_sba, r2_bw_p, r2_br_p⟩,
       Hcore2, Hled2, Habs2, Harg2⟩
    have hperm_td : (todo_tl ++ ℓ_hd :: done).Perm (ℓ_hd :: todo_tl ++ done) := by
      simpa only [List.cons_append] using (List.perm_middle (l₁ := todo_tl) (l₂ := done) (a := ℓ_hd))
    iexists wit₀2, wc₁2
    isplitr
    · ipureintro
      refine ⟨fun ℓ hℓ => (hL2_a ℓ hℓ).trans (hL1_a ℓ hℓ), fun ℓ hℓ => (hL2_p ℓ hℓ).trans (hL1_p ℓ hℓ),
        rL, rG_a, rG_sb, rGB, rGBf, rS, rFab, rFabf, rsrq, rcs, rls, rlsd, rasd, rbw, rbr, rbc, rba,
        rc_G.trans hc_G, rc_vsb.trans hc_vsb, rc_S.trans hc_S, rc_an.trans hc_an, rc_app.trans hc_app,
        rc_Fl.trans hc_Fl, rc_Fa.trans hc_Fa, rc_Fab.trans hc_Fab, rc_Fabf.trans hc_Fabf,
        rc_cs.trans hc_cs, rc_ll.trans hc_ll, rc_la.trans hc_la, rc_sr.trans hc_sr, rc_U.trans hc_U,
        rc_ec.trans hc_ec, rc_ed.trans hc_ed, rc_srq.trans hc_srq, rc_lt.trans hc_lt,
        rc_ls.trans hc_ls, rc_ret.trans hc_ret, rc_pp.trans hc_pp, rc_ex.trans hc_ex, rc_ba.trans hc_ba,
        r0_U.trans h0_U, r0_ret.trans h0_ret, r0_ba.trans h0_ba, r0_lp.trans h0_lp, r0_ap.trans h0_ap, rsb2,
        fun σ e hg ℓ hℓ => r2_sb σ e hg ℓ (hperm_td.symm.subset hℓ),
        fun σ e hg ℓ hℓ => r2_sbf σ e hg ℓ (hperm_td.symm.subset hℓ),
        fun s hs ℓ hℓ => r2_ls s hs ℓ (hperm_td.symm.subset hℓ),
        fun s hs ℓ hℓ => r2_as s hs ℓ (hperm_td.symm.subset hℓ),
        fun w hw => ⟨fun p hp => fun h => (r2_bw w hw).1 p hp (hperm_td.symm.subset h),
          fun p hp => fun h => (r2_bw w hw).2.1 p hp (hperm_td.symm.subset h),
          fun p hp => fun h => (r2_bw w hw).2.2 p hp (hperm_td.symm.subset h)⟩,
        fun r hr h => r2_br r hr (hperm_td.symm.subset h),
        r2_qr, r2_lc, r2_ac, r2_sp, r2_sbp, r2_snp, r2_sbo, r2_spn, r2_ssn, r2_rsn, r2_sbl, r2_sba,
        fun w'' hw'' =>
          ⟨fun p'' hp'' =>
            let ⟨w', hw', p', hp', heq'⟩ := (r2_bw_p w'' hw'').1 p'' hp''
            let ⟨w, hw, p, hp, heq⟩ := (h1_bw_p w' hw').1 p' hp'
            ⟨w, hw, p, hp, heq'.trans heq⟩,
           fun p'' hp'' =>
            let ⟨w', hw', p', hp', heq'⟩ := (r2_bw_p w'' hw'').2.1 p'' hp''
            let ⟨w, hw, p, hp, heq⟩ := (h1_bw_p w' hw').2.1 p' hp'
            ⟨w, hw, p, hp, heq'.trans heq⟩,
           fun p'' hp'' =>
            let ⟨w', hw', p', hp', heq'⟩ := (r2_bw_p w'' hw'').2.2 p'' hp''
            let ⟨w, hw, p, hp, heq⟩ := (h1_bw_p w' hw').2.2 p' hp'
            ⟨w, hw, p, hp, heq'.trans heq⟩⟩,
        r2_br_p.trans h1_br_p⟩
    iframe Hcore2 Hled2 Habs2 Harg2

mutual
  theorem call_projOutputDag_no_loanShr {Ω : SymState} :
      ∀ {τ : SymTy} {v_ret : SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        ProjOutputDag Ω τ v_ret A_sub P_sub S_ret →
        ∀ ℓ, v_ret.containsLoanShr ℓ = false
    | _, _, _, _, _, .symbolic _ _, _ => by simp [SymVal.containsLoanShr]
    | _, _, _, _, _, .sharedStatic _ _, _ | _, _, _, _, _, .shared _ _ _ _, _
    | _, _, _, _, _, .sharedUnfold _ _ _ _ _ _, _ => by simp [SymVal.containsLoanShr]
    | _, _, _, _, _, .«mut» _ _ _ _, _ => by simp [SymVal.containsLoanShr]
    | _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _, _ => by simp [SymVal.containsLoanShr]
    | _, _, _, _, _, .symProj _ _ _ _ _, _ => by simp [SymVal.containsLoanShr]
    | _, _, _, _, _, .box _ hi, ℓ => by
      simpa [SymVal.containsLoanShr] using call_projOutputDag_no_loanShr hi ℓ
    | _, _, _, _, _, .pattern _ hi, ℓ => call_projOutputDag_no_loanShr hi ℓ
    | .tuple τs, .tuple vs, _, _, _, .tuple hl, ℓ => by
      have hu := call_projOutputDagList_no_loanShr hl ℓ
      simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, Subtype.forall]
      intro u h _; exact Bool.eq_false_iff.mp (hu u h)

  theorem call_projOutputDagList_no_loanShr {Ω : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        ProjOutputDagList Ω τs vs A_sub P_sub S_ret →
        ∀ ℓ, ∀ u ∈ vs, u.containsLoanShr ℓ = false
    | _, _, _, _, _, .nil, _, _, hu => by cases hu
    | _, _, _, _, _, .cons hhd htl _ _, ℓ, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hus
      · exact call_projOutputDag_no_loanShr hhd ℓ
      · exact call_projOutputDagList_no_loanShr htl ℓ u hus
end

mutual
  theorem call_projOutputDag_borrowShrRes_mem_callRetShrLoans {Ω : SymState} :
      ∀ {τ : SymTy} {v_ret : SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        ProjOutputDag Ω τ v_ret A_sub P_sub S_ret →
        S_ret = [] →
        ∀ ℓ, v_ret.containsBorrowShrRes ℓ = true → ℓ ∈ callRetShrLoans v_ret
    | _, _, _, _, _, .symbolic _ _, _, ℓ, h => by simp [SymVal.containsBorrowShrRes] at h
    | _, _, _, _, _, .sharedStatic _ _, hS, _, _ => by cases hS
    | _, _, _, _, _, .shared _ _ _ _, _, ℓ, h => by
      simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h
      subst h; simp [callRetShrLoans]
    | _, _, _, _, _, .sharedUnfold _ _ _ _ _ _, _, ℓ, h => by
      simp only [SymVal.containsBorrowShrRes, beq_iff_eq] at h
      subst h; simp [callRetShrLoans]
    | _, _, _, _, _, .«mut» _ _ _ _, _, ℓ, h => by simp [SymVal.containsBorrowShrRes] at h
    | _, _, _, _, _, .refMutNested _ _ _ _ _ _ _ _, _, ℓ, h => by simp [SymVal.containsBorrowShrRes] at h
    | _, _, _, _, _, .symProj _ _ _ _ _, _, ℓ, h => by simp [SymVal.containsBorrowShrRes] at h
    | _, _, _, _, _, .box _ hi, hS, ℓ, h =>
      call_projOutputDag_borrowShrRes_mem_callRetShrLoans hi hS ℓ (by simpa [SymVal.containsBorrowShrRes] using h)
    | _, _, _, _, _, .pattern _ hi, hS, ℓ, h =>
      call_projOutputDag_borrowShrRes_mem_callRetShrLoans hi hS ℓ h
    | .tuple τs, .tuple vs, _, _, _, .tuple hl, hS, ℓ, h => by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
      rcases h with ⟨u, hu, hbu⟩
      exact call_projOutputDagList_borrowShrRes_mem_callRetShrLoans hl hS ℓ u hu hbu

  theorem call_projOutputDagList_borrowShrRes_mem_callRetShrLoans {Ω : SymState} :
      ∀ {τs : List SymTy} {vs : List SymVal} {A_sub P_sub : RegionVar → List AbsProjEntry}
        {S_ret : List (LLBC.Loan × SymTy)},
        ProjOutputDagList Ω τs vs A_sub P_sub S_ret →
        S_ret = [] →
        ∀ ℓ, ∀ u ∈ vs, u.containsBorrowShrRes ℓ = true → ℓ ∈ callRetShrLoansList vs
    | _, _, _, _, _, .nil, _, _, _, hu, _ => by cases hu
    | _, _, _, _, _, .cons hhd htl _ _, hS, ℓ, u, hu, hbu => by
      have hsp := List.append_eq_nil_iff.mp hS
      simp only [callRetShrLoansList, List.mem_append]
      rcases List.mem_cons.mp hu with rfl | hus
      · left; exact call_projOutputDag_borrowShrRes_mem_callRetShrLoans hhd hsp.1 ℓ hbu
      · right; exact call_projOutputDagList_borrowShrRes_mem_callRetShrLoans htl hsp.2 ℓ u hus hbu
end

theorem call_pending_filter_eq_append {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (xs : List (PendingRetAbsShr T GF Eff pc L₁ S₁ γt))
    (hL : ∀ x ∈ xs, L₂ x.ℓ_root = x.ℓ_phys) (hS : ∀ x ∈ xs, S₂.get? x.ℓ_phys = some x.pin) :
    (xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)).map (·.ℓ_root) = xs.map (·.ℓ_root) ∧
    (xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)).map (·.ℓ_phys) = xs.map (·.ℓ_phys) ∧
    (PendingRetAbsShrToks xs ⊣⊢@{IProp GF}
      PendingRetAbsShrToks (xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2))) := by
  induction xs with
  | nil => exact ⟨rfl, rfl, .rfl⟩
  | cons x xs ih =>
    have h1 := ih (fun y hy => hL y (.tail _ hy)) (fun y hy => hS y (.tail _ hy))
    have hcons : ((x :: xs).attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)) =
        x.transport (hL x (.head _)) (hS x (.head _)) ::
        (xs.attach.map fun p => p.1.transport (hL p.1 (.tail _ p.2)) (hS p.1 (.tail _ p.2))) := by
      simp only [List.attach_cons, List.map_cons, List.map_map]; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hcons, List.map_cons]; exact congrArg (x.ℓ_root :: ·) h1.1
    · rw [hcons, List.map_cons]; exact congrArg (x.ℓ_phys :: ·) h1.2.1
    · unfold PendingRetAbsShrToks
      rw [hcons]
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).trans ?_
      refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
      exact BI.sep_congr .rfl h1.2.2

theorem call_pending_tr_filter_count {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (xs : List (PendingRetAbsShr T GF Eff pc L₁ S₁ γt))
    (hL : ∀ x ∈ xs, L₂ x.ℓ_root = x.ℓ_phys) (hS : ∀ x ∈ xs, S₂.get? x.ℓ_phys = some x.pin)
    (ρ : RegionVar) :
    ((xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)).filter (·.ρ == ρ)).length =
      (xs.filter (·.ρ == ρ)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    have hrec := ih (fun y hy => hL y (.tail _ hy)) (fun y hy => hS y (.tail _ hy))
    rw [List.filter_cons, List.filter_cons]
    change (if x.ρ == ρ then _ :: _ else _).length = (if x.ρ == ρ then x :: _ else _).length
    cases x.ρ == ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
    · simp only [↓reduceIte, List.length_cons]; congr 1

theorem call_pending_tr_toks_filter {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (xs : List (PendingRetAbsShr T GF Eff pc L₁ S₁ γt))
    (hL : ∀ x ∈ xs, L₂ x.ℓ_root = x.ℓ_phys) (hS : ∀ x ∈ xs, S₂.get? x.ℓ_phys = some x.pin)
    (ρ : RegionVar) :
    ([∗list] x ∈ (xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)).filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) ⊣⊢@{IProp GF}
      ([∗list] x ∈ xs.filter (·.ρ == ρ), x.pin.tokOf γt 1 x.ℓ_phys) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    have hrec := ih (fun y hy => hL y (.tail _ hy)) (fun y hy => hS y (.tail _ hy))
    rw [List.filter_cons, List.filter_cons]
    change ([∗list] x ∈ (if x.ρ == ρ then _ :: _ else _), _) ⊣⊢@{IProp GF}
      ([∗list] x ∈ (if x.ρ == ρ then x :: _ else _), _)
    cases x.ρ == ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec
    · simp only [↓reduceIte]
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).trans ?_
      refine .trans ?_ (BigSepL.bigSepL_cons (PROP := IProp GF)).symm
      exact BI.sep_congr .rfl hrec

theorem call_pending_tr_mem_iff {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    (xs : List (PendingRetAbsShr T GF Eff pc L₁ S₁ γt))
    (hL : ∀ x ∈ xs, L₂ x.ℓ_root = x.ℓ_phys) (hS : ∀ x ∈ xs, S₂.get? x.ℓ_phys = some x.pin)
    (y : PendingRetAbsShr T GF Eff pc L₂ S₂ γt) :
    y ∈ (xs.attach.map fun p => p.1.transport (hL p.1 p.2) (hS p.1 p.2)) →
      ∃ x ∈ xs, y.ρ = x.ρ ∧ y.ℓ_root = x.ℓ_root ∧ y.ℓ_phys = x.ℓ_phys ∧ y.snap = x.snap := by
  intro hy
  rw [List.mem_map] at hy; rcases hy with ⟨⟨x, hx⟩, _, rfl⟩
  exact ⟨x, hx, rfl, rfl, rfl, rfl⟩

mutual
  theorem call_projOutputDag_retShrLoans_in_A {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ →
        ProjOutputDag Ω τ v A P S → S = [] →
        ∀ ℓ ∈ callRetShrLoans v, ∃ ρ sn, .loanShr ℓ sn ∈ A ρ
    | _, _, _, _, _, _, .symbolic _ _, _, ℓ, hℓ => by simp [callRetShrLoans] at hℓ
    | _, _, _, _, _, _, .sharedStatic _ _, hS, _, _ => by cases hS
    | _, _, _, _, _, _, .shared (ρ := ρ₀) (τ := τ₀) (σ := σ₀) (ℓ := ℓ₀) _ _ _ _, _, ℓ, hℓ => by
      simp only [callRetShrLoans, List.mem_singleton] at hℓ; subst hℓ
      exact ⟨ρ₀, .sym σ₀ τ₀, by simp⟩
    | _, _, _, _, _, _, .«mut» _ _ _ _, _, ℓ, hℓ => by simp [callRetShrLoans] at hℓ
    | _, _, _, _, _, ha, .box _ hi, hS, ℓ, hℓ => call_projOutputDag_retShrLoans_in_A hook (hook.allowed_box ha) hi hS ℓ hℓ
    | _, _, _, _, _, ha, .pattern _ hi, hS, ℓ, hℓ => call_projOutputDag_retShrLoans_in_A hook (hook.allowed_pattern ha) hi hS ℓ hℓ
    | _, _, _, _, _, ha, .tuple hl, hS, ℓ, hℓ => call_projOutputDagList_retShrLoans_in_A hook (hook.allowed_tuple ha) hl hS ℓ hℓ
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _, _, _ => False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _, _, _ => False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat _ hhead _, _, _, _ => False.elim (hook.onSymProj hbor hflat hhead ha)

  theorem call_projOutputDagList_retShrLoans_in_A {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
      (hook : ProjRetCompoundHook T GF env Ω) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) →
        ProjOutputDagList Ω τs vs A P S → S = [] →
        ∀ ℓ ∈ callRetShrLoansList vs, ∃ ρ sn, .loanShr ℓ sn ∈ A ρ
    | _, _, _, _, _, _, .nil, _, ℓ, hℓ => by cases hℓ
    | _, _, _, _, _, ha, .cons hhd htl _ _, hS, ℓ, hℓ => by
      have hsp := List.append_eq_nil_iff.mp hS
      simp only [callRetShrLoansList, List.mem_append] at hℓ
      rcases hℓ with h1 | h2
      · obtain ⟨ρ, sn, hm⟩ := call_projOutputDag_retShrLoans_in_A hook (ha _ (.head _)) hhd hsp.1 ℓ h1
        exact ⟨ρ, sn, by simp [hm]⟩
      · obtain ⟨ρ, sn, hm⟩ := call_projOutputDagList_retShrLoans_in_A hook (fun t ht => ha t (.tail _ ht)) htl hsp.2 ℓ h2
        exact ⟨ρ, sn, by simp [hm]⟩
end

theorem call_projOutputDag_nonSym {Ω : SymState} {env : HiTypeEnv T GF Eff pc}
    (hook : ProjRetCompoundHook T GF env Ω) :
    ∀ {τ₀ : SymTy} {w : SymVal} {A₀ P₀ S₀},
      τ₀.hasBorrows = true → hook.allowed τ₀ → ProjOutputDag Ω τ₀ w A₀ P₀ S₀ →
      (∀ s t, w ≠ .sym s t) ∧ (∀ s t, w ≠ .symB s t) ∧ (∀ ℓ sn, w ≠ .loanShr ℓ sn)
  | _, _, _, _, _, hb₀, ha₀, .symbolic hnb _ => by rw [hnb] at hb₀; cases hb₀
  | _, _, _, _, _, _, _, .sharedStatic _ _ | _, _, _, _, _, _, _, .shared _ _ _ _
  | _, _, _, _, _, _, _, .«mut» _ _ _ _ | _, _, _, _, _, _, _, .box _ _ | _, _, _, _, _, _, _, .tuple _ =>
    ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | _, _, _, _, _, _, ha₀, .pattern hb_in hi => call_projOutputDag_nonSym hook hb_in (hook.allowed_pattern ha₀) hi
  | _, _, _, _, _, _, ha₀, .sharedUnfold hne hb_u _ _ _ _ => False.elim (hook.onSharedUnfold hne hb_u ha₀)
  | _, _, _, _, _, _, ha₀, .refMutNested hne hb_m _ _ _ _ _ _ => False.elim (hook.onRefMutNested hne hb_m ha₀)
  | _, _, _, _, _, _, ha₀, .symProj hb_p hfl _ hh _ => False.elim (hook.onSymProj hb_p hfl hh ha₀)

theorem call_bindProjOutput_refShr {mainPairs : List (RegionVar × AbsId)}
    {A_top : RegionVar → List AbsProjEntry} {ctx : PolyTyCtx Eff krate fd}
    {ρ₀ : RegionVar} {τ₀ : SymTy} {ℓ₀ : LLBC.Loan} {snap : SymVal}
    (hne : ρ₀ ≠ .erased)
    (hfind : (A_top ρ₀).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ₀ then some s else none | _ => none) = some snap)
    (a : ctx.carrier (.ref ρ₀ τ₀ .Shared)) (Γ : SymValEnv ctx) :
    bindProjOutput ctx mainPairs A_top (.ref ρ₀ τ₀ .Shared) (.borrowShr ℓ₀ τ₀) a Γ =
      bindProjOutput ctx mainPairs A_top τ₀ snap (cast (ctx.carrier_ref ρ₀ τ₀ .Shared) a) Γ := by
  rw [bindProjOutput.eq_def]
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hc : (A_top ρ₀).findSome? (fun x => match x with | AbsProjEntry.loanShr ℓ' snap => if (ℓ' == ℓ₀) = true then some snap else none | _ => none) =
      (A_top ρ₀).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ₀ then some s else none | _ => none) :=
    congrArg (fun f => (A_top ρ₀).findSome? f) (funext fun e => by cases e <;> rfl)
  split
  · rename_i sn heq
    have hc' : some sn = some snap := heq.symm.trans (hc.trans hfind)
    cases hc'; rfl
  · rename_i heq
    have hc' : (none : Option SymVal) = some snap := heq.symm.trans (hc.trans hfind)
    cases hc'

mutual
  theorem call_bindProjOutput_ne_preserves {mainPairs : List (RegionVar × AbsId)}
      {A_top : RegionVar → List AbsProjEntry} {Ω : SymState} {sc : CharonStateCtx T GF Eff pc krate fd}
      (hook : ProjRetCompoundHook T GF sc.env Ω)
      (σ : SymId) :
      ∀ {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        hook.allowed τ →
        ProjOutputDag Ω τ v A P S → S = [] →
        (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A ρ →
          (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
        v.containsSym σ = false → (∀ ρ e, e ∈ A ρ → e.containsSym σ = false) →
        ∀ (a : sc.ctx.carrier τ) (Γ : SymValEnv sc.ctx) (τ'),
          bindProjOutput sc.ctx mainPairs A_top τ v a Γ σ τ' = Γ σ τ'
    | _, _, _, _, _, _, .symbolic (σ := σ₀) _ _, _, _, hv, _, a, Γ, τ' => by
      have hne : σ ≠ σ₀ := fun h => by subst h; simp [SymVal.containsSym] at hv
      rw [bindProjOutput.eq_def]
      exact SymValEnv.insert_ne Γ _ τ' a (Or.inl hne)
    | _, _, _, _, _, _, .sharedStatic _ _, hS, _, _, _, _, _, _ => by cases hS
    | .ref ρ₀ τ₀ .Shared, _, _, _, _, _, .shared (σ := σ₀) (ℓ := ℓ₀) hne _ _ _, _, hAm, _, hA, a, Γ, τ' => by
      have hne_s : σ ≠ σ₀ := fun h => by
        subst h; have h1 := hA ρ₀ (.loanShr ℓ₀ (.sym σ τ₀)) (by simp)
        simp [AbsProjEntry.containsSym, SymVal.containsSym] at h1
      rw [call_bindProjOutput_refShr hne (hAm ρ₀ ℓ₀ (.sym σ₀ τ₀) (by simp))]
      rw [bindProjOutput.eq_def]
      exact SymValEnv.insert_ne Γ _ τ' _ (Or.inl hne_s)
    | .ref ρ₀ τ₀ .Mut, _, _, _, _, _, .«mut» (σ := σ₀) (ℓ := ℓ₀) _ _ _ _, _, _, hv, _, a, Γ, τ' => by
      have hne_s : σ ≠ σ₀ := fun h => by subst h; simp [SymVal.containsSym] at hv
      rw [bindProjOutput.eq_def]; dsimp only; rw [bindProjOutput.eq_def]
      exact SymValEnv.insert_ne Γ _ τ' _ (Or.inl hne_s)
    | .box _, _, _, _, _, ha, .box _ hi, hS, hAm, hv, hA, _, _, _ =>
      call_bindProjOutput_ne_preserves hook σ (hook.allowed_box ha) hi hS hAm (by simpa [SymVal.containsSym] using hv) hA _ _ _
    | .pattern τ_b pat, v, _, _, _, ha, .pattern hbor hi, hS, hAm, hv, hA, a, Γ, τ' => by
      have ⟨hne_sym, hne_symB, _⟩ := call_projOutputDag_nonSym hook hbor (hook.allowed_pattern ha) hi
      rw [bindProjOutput.eq_def]
      cases v with
      | sym s t => exact False.elim (hne_sym s t rfl)
      | symB s t => exact False.elim (hne_symB s t rfl)
      | _ =>
        dsimp only
        exact call_bindProjOutput_ne_preserves hook σ (hook.allowed_pattern ha) hi hS hAm hv hA _ Γ τ'
    | .tuple τs, .tuple vs, _, _, _, ha, .tuple hl, hS, hAm, hv, hA, a, Γ, τ' => by
      have hv' : ∀ u ∈ vs, u.containsSym σ = false := fun u hu => by
        rw [SymVal.containsSym, List.any_eq_false] at hv
        exact Bool.eq_false_iff.mpr fun ht => hv ⟨u, hu⟩ (List.mem_attach _ _) ht
      exact call_bindProjOutputList_ne_preserves hook σ (hook.allowed_tuple ha) hl hS hAm hv' hA _ Γ τ'
    | _, _, _, _, _, ha, .sharedUnfold hne hbor _ _ _ _, _, _, _, _, _, _, _ =>
      False.elim (hook.onSharedUnfold hne hbor ha)
    | _, _, _, _, _, ha, .refMutNested hne hbor _ _ _ _ _ _, _, _, _, _, _, _, _ =>
      False.elim (hook.onRefMutNested hne hbor ha)
    | _, _, _, _, _, ha, .symProj hbor hflat _ hhead _, _, _, _, _, _, _, _ =>
      False.elim (hook.onSymProj hbor hflat hhead ha)

  theorem call_bindProjOutputList_ne_preserves {mainPairs : List (RegionVar × AbsId)}
      {A_top : RegionVar → List AbsProjEntry} {Ω : SymState} {sc : CharonStateCtx T GF Eff pc krate fd}
      (hook : ProjRetCompoundHook T GF sc.env Ω)
      (σ : SymId) :
      ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)},
        (∀ t ∈ τs, hook.allowed t) →
        ProjOutputDagList Ω τs vs A P S → S = [] →
        (∀ ρ ℓ sn, .loanShr ℓ sn ∈ A ρ →
          (A_top ρ).findSome? (fun | .loanShr ℓ' s => if ℓ' == ℓ then some s else none | _ => none) = some sn) →
        (∀ u ∈ vs, u.containsSym σ = false) → (∀ ρ e, e ∈ A ρ → e.containsSym σ = false) →
        ∀ (as_l1 : List (Σ t : SymTy, sc.ctx.carrier t)) (Γ : SymValEnv sc.ctx) (τ'),
          bindProjOutput.bindProjOutputList sc.ctx mainPairs A_top τs vs as_l1 Γ σ τ' = Γ σ τ'
    | _, _, _, _, _, _, .nil, _, _, _, _, as_l1, Γ, τ' => by
      cases as_l1 <;> rfl
    | _, _, _, _, _, ha, .cons hhd htl _ _, hS, hAm, hv, hA, as_l1, Γ, τ' => by
      have hsp := List.append_eq_nil_iff.mp hS
      cases as_l1 with
      | nil => rfl
      | cons hd as' =>
        rcases hd with ⟨τ₁, a₁⟩
        dsimp only [bindProjOutput.bindProjOutputList]
        split
        · rw [call_bindProjOutputList_ne_preserves hook σ (fun t ht => ha t (.tail _ ht)) htl hsp.2
            (fun ρ ℓ sn hm => hAm ρ ℓ sn (by simp [hm]))
            (fun u hu => hv u (.tail _ hu)) (fun ρ e he => hA ρ e (by simp [he])) as' _ τ']
          exact call_bindProjOutput_ne_preserves hook σ (ha _ (.head _)) hhd hsp.1
            (fun ρ ℓ sn hm => hAm ρ ℓ sn (by simp [hm]))
            (hv _ (.head _)) (fun ρ e he => hA ρ e (by simp [he])) _ Γ τ'
        · exact call_bindProjOutputList_ne_preserves hook σ (fun t ht => ha t (.tail _ ht)) htl hsp.2
            (fun ρ ℓ sn hm => hAm ρ ℓ sn (by simp [hm]))
            (fun u hu => hv u (.tail _ hu)) (fun ρ e he => hA ρ e (by simp [he])) as' Γ τ'
end

end Stage6EvacPre

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

private noncomputable example := @call_stateShrFracSumSym_evacLoan
private noncomputable example := @call_evacuateOneFreshLoan
private noncomputable example := @call_evacuateFreshLoansCore

end SilentCanaries

end Aeneas.IrisWP