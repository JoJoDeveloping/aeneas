/-
  Phase-2 Shared-Borrow Lifecycle Auxiliaries (`AnonMutPayloads`, `RootShrShadowed`,
  `LocalShrLoanLedger`, `#2` `absHole` Splice/Reconciliation, & `CharonBorrowsPost48Delta`)
  (`Aeneas.IrisWP.CharonStateOpsBorrowsShrAux`, Milestone `M48`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrCore` and
  imported by `CharonStateOpsBorrowsShr` (keeping every Phase-2 module `≤ 3,450` LoC,
  `0` `sorry`, `0` banned tokens):
  - **Section 1.2b**: `cs_anonMutPayloads_of_hole_write`, `cs_anonValMutPayloads_noMutBorrow_emp`,
      `cs_nestedInnerAddrPins_noMutBorrow_emp`, `cs_anonValMutPayloads_noMutBorrow_write`,
      `cs_rootShrShadowed_of_hole_write`, `cs_localLedger_end_symHole`.
  - **Section 1.3 (`#2` `absHole` Helpers)**:
      `cs_absHole_read?_loanShr_eq_hole`, `cs_ownValLoanFrac_shrOnly_to_absEntriesF`,
      `cs_callShrWandsBag_spliceAbsEntry`, `cs_absHole_splice_state`.
  - **Section 1.4**: `BorrowsStaticWf` & `BorrowsUpstreamDelta`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrCore
import Proofs.Aeneas.IrisWP.CharonStateOpsPlaceCore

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

/-! ## Section 1.2b: `AnonMutPayloads`, `RootShrShadowed`, & `LocalShrLoanLedger` Hole Helpers -/

section SharedShrAuxHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Preserve `AllShrRefLoansPinned` across a general hole write `h.write? Ω v_new = some Ω'`. -/
theorem cs_allShrRefLoansPinned_of_hole_write
    {Ω Ω' : SymState} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {snaps snaps' : List SymVal} {complSyms : List SymId}
    {h : SymHole} {v_old v_new : SymVal}
    (hpin : AllShrRefLoansPinned Ω Γ_symB S L snaps complSyms)
    (hlook : h.read? Ω = some v_old) (hupd : h.write? Ω v_new = some Ω')
    (hv_pin : ∀ ℓ, (v_new.containsLoanShr ℓ = true ∨ v_new.containsBorrowShrRes ℓ = true) →
      (S.get? (L ℓ)).isSome = true)
    (hsub_symB : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ)
    (hsnaps : ∀ sn ∈ snaps', sn ∈ snaps ∨ ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) → (S.get? (L ℓ)).isSome = true) :
    AllShrRefLoansPinned Ω' Γ_symB S L snaps' complSyms := by
  have habs : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hupd
  have hplug_pin2 : ∀ (C : SymValCtx) ℓ,
      ((C.plug v_new).containsLoanShr ℓ = true ∨ (C.plug v_new).containsBorrowShrRes ℓ = true) →
      (v_new.containsLoanShr ℓ = true ∨ v_new.containsBorrowShrRes ℓ = true) ∨
        ((C.plug v_old).containsLoanShr ℓ = true ∨ (C.plug v_old).containsBorrowShrRes ℓ = true) := by
    intro C ℓ hlr
    induction C with
    | hole => exact Or.inl hlr
    | box _ ih =>
      rcases ih (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using hlr) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
    | borrowMut _ _ ih =>
      rcases ih (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using hlr) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes] using h)
    | loanShr ℓ' _ ih =>
      simp only [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, Bool.or_eq_true] at hlr
      rcases hlr with (h1 | h2) | h3
      · exact Or.inr (Or.inl (by simp [SymValCtx.plug, SymVal.containsLoanShr, h1]))
      · rcases ih (Or.inl h2) with h | (ha | hb)
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simp [SymValCtx.plug, SymVal.containsLoanShr, ha]))
        · exact Or.inr (Or.inr (by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, hb]))
      · rcases ih (Or.inr h3) with h | (ha | hb)
        · exact Or.inl h
        · exact Or.inr (Or.inl (by simp [SymValCtx.plug, SymVal.containsLoanShr, ha]))
        · exact Or.inr (Or.inr (by simp [SymValCtx.plug, SymVal.containsBorrowShrRes, hb]))
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsLoanShr, SymVal.containsBorrowShrRes, List.any_eq_true,
        List.mem_attach, _root_.true_and, Subtype.exists, List.mem_append, List.mem_cons] at hlr
      rcases hlr with ⟨f, (hf | rfl | hf), hcf⟩ | ⟨f, (hf | rfl | hf), hcf⟩
      · exact Or.inr (Or.inl (by
          simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, List.mem_append_left _ hf, hcf⟩))
      · rcases ih (Or.inl hcf) with h | h
        · exact Or.inl h
        · rcases h with h1 | h2
          · exact Or.inr (Or.inl (by
              simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h1⟩))
          · exact Or.inr (Or.inr (by
              simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h2⟩))
      · exact Or.inr (Or.inl (by
          simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, List.mem_append_right _ (.tail _ hf), hcf⟩))
      · exact Or.inr (Or.inr (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, List.mem_append_left _ hf, hcf⟩))
      · rcases ih (Or.inr hcf) with h | h
        · exact Or.inl h
        · rcases h with h1 | h2
          · exact Or.inr (Or.inl (by
              simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h1⟩))
          · exact Or.inr (Or.inr (by
              simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
              exact ⟨_, List.mem_append_right _ (.head _), h2⟩))
      · exact Or.inr (Or.inr (by
          simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
          exact ⟨f, List.mem_append_right _ (.tail _ hf), hcf⟩))
  refine ⟨?_, ?_, fun A hA e he ℓ hlr => hpin.2.2.1 A (habs ▸ hA) e he ℓ hlr,
    fun σ e hc hg => hpin.2.2.2.1 σ e (hc.imp (hsub_symB σ) id) hg, fun sn hsn ℓ hlr => ?_⟩
  · intro x v hx ℓ hlr
    rcases cntWrite?_root_replace hlook hupd with ⟨y, _, _, hy, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
    · by_cases hxy : x = y
      · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx
        subst hx; rcases hplug_pin2 h.ctx ℓ hlr with hnew | hold
        · exact hv_pin ℓ hnew
        · exact hpin.1 x _ hy ℓ hold
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx; exact hpin.1 x v hx ℓ hlr
    · exact hpin.1 x v hx ℓ hlr
  · intro u v hu ℓ hlr
    rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨w, _, _, hw, rfl, rfl⟩
    · exact hpin.2.1 u v hu ℓ hlr
    · by_cases huw : u = w
      · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
        subst hu; rcases hplug_pin2 h.ctx ℓ hlr with hnew | hold
        · exact hv_pin ℓ hnew
        · exact hpin.2.1 u _ hw ℓ hold
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu; exact hpin.2.1 u v hu ℓ hlr
  · rcases hsnaps sn hsn with hm | hp
    · exact hpin.2.2.2.2 sn hm ℓ hlr
    · exact hp ℓ hlr

omit [LLBCBaseGS GF] in
/-- Preserve `UnsizeReadyInv` across `h.write? Ω v_new = some Ω'` when `allLoans` and `hasLoanMutAt`
    only shrink (true for `#1` `endShrLoan` and `Nested` where `v_old = .loanShr`, `v_new = snap`). -/
theorem cs_unsizeReadyInv_of_hole_write
    {ctx : PolyTyCtx Eff krate fd} {slotRes : SlotResMap ctx GF}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω' : SymState} {h : SymHole} {v_new : SymVal}
    (huns : UnsizeReadyInv ctx slotRes L U Ω)
    (hupd : h.write? Ω v_new = some Ω')
    (hsub_loans : ∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans)
    (hsub_lm : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty) :
    UnsizeReadyInv ctx slotRes L U Ω' := by
  have habs := SymHole.write?_abs_eq hupd
  exact ⟨fun ℓ e₁ e₂ len ⟨hmem, ℓ_arr, e_arr, len_arr, hm, hL⟩ =>
      huns.1 ℓ e₁ e₂ len ⟨hsub_loans ℓ hmem, ℓ_arr, e_arr, len_arr, hsub_lm ℓ_arr _ hm, hL⟩,
    fun ℓ_arr e_arr len_arr hm hU A hA =>
      huns.2.1 ℓ_arr e_arr len_arr (hsub_lm ℓ_arr _ hm) hU A (habs ▸ hA),
    fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n (hsub_lm ℓ _ hm) hU,
    fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm₁ hm₂ hL =>
      huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ (hsub_lm _ _ hm₁) (hsub_lm _ _ hm₂) hL⟩

/-- Preserve `SymBLeafCoherent` across a general hole write `h.write? Ω v_new = some Ω'`. -/
theorem cs_symBLeafCoherent_of_hole_write
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {Ω Ω' : SymState}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {vals_symB : SymValEnv ctx} {env_exec : SymExecEnv ctx}
    {h : SymHole} {v_new : SymVal}
    (hsb : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec)
    (hupd : h.write? Ω v_new = some Ω')
    (hsub_sym : ∀ s, s ∈ Ω'.allSyms → s ∈ Ω.allSyms)
    (hsub_symB : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ) :
    SymBLeafCoherent env ctx bridge Ω' Γ Γ_symB vals_symB env_exec :=
  ⟨fun s hs τ => hsb.1 s (hsub_sym s hs) τ,
   fun ℓ ty hs => hsb.2.1 ℓ ty (by simpa [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hupd] using hs),
   fun σ e hcb hg => hsb.2.2 σ e (hsub_symB σ hcb) hg⟩

/-- Preserve `InterpAbsDag` across `h.write? Ω v_new = some Ω'` (`Ω'.abs = Ω.abs`). -/
theorem cs_interpAbsDag_of_hole_write
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω Ω' : SymState} {env_exec : SymExecEnv ctx}
    {h : SymHole} {v_old v_new : SymVal}
    (hlook : h.read? Ω = some v_old)
    (hupd : h.write? Ω v_new = some Ω')
    (hsub_proj : ∀ σ r τ, SymStateProjTyAt Ω' σ r τ → SymStateProjTyAt Ω σ r τ)
    (hsub_lm : ∀ ℓ₀ ty, hasLoanMutAt Ω' ℓ₀ ty → hasLoanMutAt Ω ℓ₀ ty)
    (hsub_loans : ∀ ℓ', ℓ' ∈ Ω'.allLoans → ℓ' ∈ Ω.allLoans)
    (hcomp_new : ∀ ℓ₀ τ₂ (C : SymValCtx),
      valLoanMutCompat ℓ₀ τ₂ (C.plug v_old) = true →
      valLoanMutCompat ℓ₀ τ₂ (C.plug v_new) = true) :
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω' env_exec := by
  have habs := SymHole.write?_abs_eq hupd
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfr, hio, hwu, hru⟩, Hlist⟩
  isplitr
  · ipureintro
    refine ⟨?_, ?_, hEnv,
      fun σ r τ₁ τ₂ h1 h2 => hcoh σ r τ₁ τ₂ (hsub_proj σ r τ₁ h1) (hsub_proj σ r τ₂ h2),
      fun A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv => ?_,
      hsr.mono_active hsub_loans,
      fun aid haid => hfr aid (by simpa [SymState.AbsIdFresh, SymState.containsAbsId, habs] using haid),
      fun ℓ' hℓ' => hio ℓ' (hsub_loans ℓ' hℓ'),
      by simpa [habs] using hwu, by simpa [habs] using hru⟩
    · simp only [EdgeResCtxWF, SymState.AbsIdFresh, SymState.containsAbsId, habs] at hwf_c ⊢; exact hwf_c
    · simp only [HandoffEdgesWF, habs] at hwf_e ⊢; exact hwf_e
    · rw [habs] at hA₁; obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
      refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hsub_lm ℓ₀ ty hty)⟩
      unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, by simpa [habs] using hcomp.2⟩
      · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
        rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
        · by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            exact hcomp_new ℓ₀ τ₂ h.ctx (hcomp.1.1 (y, .live (h.ctx.plug v_old))
              ((Ω.getLocal?_eq_some_iff_mem_toList y _).mp hx))
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
      · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
        rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
        · exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
        · by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exact hcomp_new ℓ₀ τ₂ h.ctx (hcomp.1.2 (u', h.ctx.plug v_old)
              ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu))
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
  · rw [habs]; iexact Hlist

/-- `NestedInnerAddrPins` collapses to `emp` whenever `v.hasMutBorrow = false`. -/
theorem cs_nestedInnerAddrPins_noMutBorrow_emp
    (L io : LLBC.Loan → LLBC.Loan) (placePin : BackSlotKey → List MrPlace)
    (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (nextIdx : RegionVar → Nat),
      v.hasMutBorrow = false →
      (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).1 = iprop(emp) := by
  have step_emp : ∀ (v : SymVal), v.hasMutBorrow = false →
      ∀ (τ : SymTy) (nextIdx : RegionVar → Nat),
        (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer nextIdx v τ).1 = iprop(emp) := by
    intro v
    induction v using SymVal.ind with
    | borrowMut _ _ _ => intro hm; simp [SymVal.hasMutBorrow] at hm
    | box inner ih =>
      intro hm τ nextIdx
      have hi : inner.hasMutBorrow = false := by simpa [SymVal.hasMutBorrow] using hm
      induction τ generalizing nextIdx with
      | pattern τ_in _ ihp =>
        rw [NestedInnerAddrPinsStep.eq_def]; exact ihp nextIdx
      | box τ_in =>
        rw [NestedInnerAddrPinsStep.eq_def]; exact ih hi τ_in nextIdx
      | _ => rw [NestedInnerAddrPinsStep.eq_def]
    | tuple fs ih =>
      intro hm τ nextIdx
      have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have list_emp : ∀ (gs : List SymVal),
          (∀ g ∈ gs, ∀ τ₀ next₀, (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer next₀ g τ₀).1 = iprop(emp)) →
          ∀ (τs : List SymTy) (next₀ : RegionVar → Nat),
            (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer next₀ gs τs).1 = iprop(emp) := by
        intro gs hgs; induction gs with
        | nil => intro τs next₀; cases τs <;> rw [NestedInnerAddrPinsList.eq_def]
        | cons g gs' ihg =>
          intro τs next₀; cases τs with
          | nil => rw [NestedInnerAddrPinsList.eq_def]
          | cons t ts =>
            rw [NestedInnerAddrPinsList.eq_def]; dsimp only
            rw [hgs g (.head _) t next₀, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
      induction τ generalizing nextIdx with
      | pattern τ_in _ ihp => rw [NestedInnerAddrPinsStep.eq_def]; exact ihp nextIdx
      | tuple τs =>
        rw [NestedInnerAddrPinsStep.eq_def]
        exact list_emp fs (fun f hf τ₀ next₀ => ih f hf (hfm f hf) τ₀ next₀) τs nextIdx
      | adt id rs ts cs trs =>
        rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some fTys => exact list_emp fs (fun f hf τ₀ next₀ => ih f hf (hfm f hf) τ₀ next₀) fTys nextIdx
      | _ => rw [NestedInnerAddrPinsStep.eq_def]
    | variant tyId vid disc fs ih =>
      intro hm τ nextIdx
      have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have list_emp : ∀ (gs : List SymVal),
          (∀ g ∈ gs, ∀ τ₀ next₀, (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer next₀ g τ₀).1 = iprop(emp)) →
          ∀ (τs : List SymTy) (next₀ : RegionVar → Nat),
            (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer next₀ gs τs).1 = iprop(emp) := by
        intro gs hgs; induction gs with
        | nil => intro τs next₀; cases τs <;> rw [NestedInnerAddrPinsList.eq_def]
        | cons g gs' ihg =>
          intro τs next₀; cases τs with
          | nil => rw [NestedInnerAddrPinsList.eq_def]
          | cons t ts =>
            rw [NestedInnerAddrPinsList.eq_def]; dsimp only
            rw [hgs g (.head _) t next₀, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
      induction τ generalizing nextIdx with
      | pattern τ_in _ ihp => rw [NestedInnerAddrPinsStep.eq_def]; exact ihp nextIdx
      | adt id rs ts cs trs =>
        rw [NestedInnerAddrPinsStep.eq_def]; dsimp only
        split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => rfl
          | some vTys => exact list_emp fs (fun f hf τ₀ next₀ => ih f hf (hfm f hf) τ₀ next₀) vTys nextIdx
        · rfl
      | _ => rw [NestedInnerAddrPinsStep.eq_def]
    | array _ fs ih | slice _ fs ih =>
      intro hm τ nextIdx
      have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
      have list_emp : ∀ (gs : List SymVal),
          (∀ g ∈ gs, ∀ τ₀ next₀, (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ_outer next₀ g τ₀).1 = iprop(emp)) →
          ∀ (τs : List SymTy) (next₀ : RegionVar → Nat),
            (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ_outer next₀ gs τs).1 = iprop(emp) := by
        intro gs hgs; induction gs with
        | nil => intro τs next₀; cases τs <;> rw [NestedInnerAddrPinsList.eq_def]
        | cons g gs' ihg =>
          intro τs next₀; cases τs with
          | nil => rw [NestedInnerAddrPinsList.eq_def]
          | cons t ts =>
            rw [NestedInnerAddrPinsList.eq_def]; dsimp only
            rw [hgs g (.head _) t next₀, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
      induction τ generalizing nextIdx with
      | pattern τ_in _ ihp => rw [NestedInnerAddrPinsStep.eq_def]; exact ihp nextIdx
      | array elemTy _ | slice elemTy =>
        rw [NestedInnerAddrPinsStep.eq_def]
        exact list_emp fs (fun f hf τ₀ next₀ => ih f hf (hfm f hf) τ₀ next₀) (fs.map fun _ => elemTy) nextIdx
      | _ => rw [NestedInnerAddrPinsStep.eq_def]
    | _ =>
      intro _ τ nextIdx
      induction τ generalizing nextIdx with
      | pattern τ_in _ ihp => rw [NestedInnerAddrPinsStep.eq_def]; exact ihp nextIdx
      | _ =>
        rw [NestedInnerAddrPinsStep.eq_def]
        all_goals (try cases ‹SymTy› <;> try rfl)
        all_goals (dsimp only; try split <;> rfl)
  exact fun v τ nextIdx hm => step_emp v hm τ nextIdx

/-- `AnonValMutPayloads` collapses to `emp` whenever `v.hasMutBorrow = false`. -/
theorem cs_anonValMutPayloads_noMutBorrow_emp
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace) :
    ∀ (v : SymVal), v.hasMutBorrow = false → ∀ (τ : SymTy) (v_llbc : LLBCVal),
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc = iprop(emp) := by
  intro v
  induction v using SymVal.ind with
  | borrowMut _ _ _ => intro hm; simp [SymVal.hasMutBorrow] at hm
  | box inner ih =>
    intro hm τ v_llbc
    have hi : inner.hasMutBorrow = false := by simpa [SymVal.hasMutBorrow] using hm
    induction τ generalizing v_llbc with
    | pattern τ_in _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp v_llbc
    | box τ_in => rw [AnonValMutPayloads.eq_def]; exact ih hi τ_in _
    | _ => rw [AnonValMutPayloads.eq_def]
  | tuple fs ih =>
    intro hm τ v_llbc
    have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
      rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have list_emp : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ τ₀ l₀, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin g τ₀ l₀ = iprop(emp)) →
        ∀ τs ls, AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin gs τs ls = iprop(emp) := by
      intro gs hgs; induction gs with
      | nil => intro τs ls; cases τs <;> rw [AnonValMutPayloadsList.eq_def]
      | cons g gs' ihg =>
        intro τs ls; cases τs with
        | nil => rw [AnonValMutPayloadsList.eq_def]
        | cons t ts =>
          rw [AnonValMutPayloadsList.eq_def]; dsimp only
          rw [hgs g (.head _) t _, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
    induction τ generalizing v_llbc with
    | pattern τ_in _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp v_llbc
    | tuple τs => rw [AnonValMutPayloads.eq_def]; exact list_emp fs (fun f hf => ih f hf (hfm f hf)) τs _
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => rfl
      | some fTys => exact list_emp fs (fun f hf => ih f hf (hfm f hf)) fTys _
    | _ => rw [AnonValMutPayloads.eq_def]
  | variant tyId vid disc fs ih =>
    intro hm τ v_llbc
    have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
      rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have list_emp : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ τ₀ l₀, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin g τ₀ l₀ = iprop(emp)) →
        ∀ τs ls, AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin gs τs ls = iprop(emp) := by
      intro gs hgs; induction gs with
      | nil => intro τs ls; cases τs <;> rw [AnonValMutPayloadsList.eq_def]
      | cons g gs' ihg =>
        intro τs ls; cases τs with
        | nil => rw [AnonValMutPayloadsList.eq_def]
        | cons t ts =>
          rw [AnonValMutPayloadsList.eq_def]; dsimp only
          rw [hgs g (.head _) t _, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
    induction τ generalizing v_llbc with
    | pattern τ_in _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp v_llbc
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def]; dsimp only; split
      · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
        | none => rfl
        | some vTys => exact list_emp fs (fun f hf => ih f hf (hfm f hf)) vTys _
      · rfl
    | _ => rw [AnonValMutPayloads.eq_def]
  | array _ fs ih | slice _ fs ih =>
    intro hm τ v_llbc
    have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
      rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have list_emp : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ τ₀ l₀, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin g τ₀ l₀ = iprop(emp)) →
        ∀ τs ls, AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin gs τs ls = iprop(emp) := by
      intro gs hgs; induction gs with
      | nil => intro τs ls; cases τs <;> rw [AnonValMutPayloadsList.eq_def]
      | cons g gs' ihg =>
        intro τs ls; cases τs with
        | nil => rw [AnonValMutPayloadsList.eq_def]
        | cons t ts =>
          rw [AnonValMutPayloadsList.eq_def]; dsimp only
          rw [hgs g (.head _) t _, ihg (fun z hz => hgs z (.tail _ hz)) ts _, BI.emp_sep]
    induction τ generalizing v_llbc with
    | pattern τ_in _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp v_llbc
    | array elemTy _ | slice elemTy =>
      rw [AnonValMutPayloads.eq_def]; exact list_emp fs (fun f hf => ih f hf (hfm f hf)) (fs.map fun _ => elemTy) _
    | _ => rw [AnonValMutPayloads.eq_def]
  | _ =>
    intro _ τ v_llbc
    induction τ generalizing v_llbc with
    | pattern τ_in _ ihp => rw [AnonValMutPayloads.eq_def]; exact ihp v_llbc
    | _ => rw [AnonValMutPayloads.eq_def] <;> cases ‹SymTy› <;> try rfl
           all_goals (try cases ‹RefKind› <;> rfl)

/-- `AnonMutPayloads` preservation across `h.write? Ω v_new = some Ω'`. -/
theorem cs_anonMutPayloads_of_hole_write
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx)
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal)
    {h_upd : SymHole} {v_old v_new : SymVal}
    (hlook : h_upd.read? Ω = some v_old) (hupd : h_upd.write? Ω v_new = some Ω')
    (heval_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∃ u v_r, Ω'.getAnon? u = some v_r ∧ SubSymVal w v_r) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals w τ_in a_in)
    (hmodeA :
      (h_upd.isLocal = true ∧ llbcAnon' = llbcAnon) ∨
      (∃ u C, h_upd = .anonHole u C ∧ llbcAnon' = (fun w => if w = u then llbcAnon' u else llbcAnon w) ∧
        (anonApp? u).isSome = true) ∨
      (∃ u C, h_upd = .anonHole u C ∧ C.insideBorrowMut = false ∧
        llbcAnon' = (fun w => if w = u then llbcAnon' u else llbcAnon w) ∧
        (∀ τ_u, anonTy? u = some τ_u → anonApp? u = none →
          AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
              (C.plug v_old) τ_u (llbcAnon u) ⊢@{IProp GF}
            AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
              (C.plug v_new) τ_u (llbcAnon' u)))) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω' env_exec anonApp? llbcAnon' := by
  rcases hmodeA with ⟨hloc, rfl⟩ | ⟨u, C, rfl, hll_eq, happ⟩ | ⟨u, C, rfl, _, hll_eq, hadapt⟩
  · have han_eq : Ω'.anons = Ω.anons := by
      cases h_upd with | localHole _ _ => exact SymHole.write?_anons_eq hupd | anonHole _ _ => cases hloc
    exact AnonMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig anonTy?
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun w τ_in a_in u v_r hu hsub hev =>
        heval_congr w τ_in a_in ⟨u, v_r, by simpa [SymState.getAnon?, han_eq] using hu, hsub⟩ hev)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl) han_eq anonApp? llbcAnon
  · have hu_root : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug v_old ∧ Ω' = Ω.setAnon u (C.plug v_new) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd; rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu_get, rfl, rfl⟩ := hu_root
    have hperm₁ := cntExtTreeMap_erase_cons_perm Ω.anons hu_get
    have hperm₂ := cntExtTreeMap_insert_some_perm Ω.anons (C.plug v_new) hu_get
    unfold AnonMutPayloads; iintro Han
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).1 $$ Han with Han'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Han' with ⟨Hu, Hrest⟩
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hu]; · unfold AnonMutSlot; cases anonTy? u <;> simp [happ]; exact .rfl
    · iapply (BigSepL.bigSepL_mono (fun {_} {p} hmem => ?_)) $$ Hrest
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
      dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
      by_cases hpu : p.1 = u
      · subst hpu; simp at hm'
      · have hll_p : llbcAnon' p.1 = llbcAnon p.1 := by rw [hll_eq]; simp [hpu]
        rw [hll_p]; unfold AnonMutSlot; cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact .rfl
        have hu' : (Ω.setAnon u (C.plug v_new)).getAnon? p.1 = some p.2 := by
          rw [SymState.getAnon?_setAnon_ne Ω _ hpu]; exact hm'
        exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon p.1)
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
          (fun w τ_in a_in _ hsub hev => heval_congr w τ_in a_in ⟨p.1, p.2, hu', hsub⟩ hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  · have hu_root : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug v_old ∧ Ω' = Ω.setAnon u (C.plug v_new) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd; rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu_get, rfl, rfl⟩ := hu_root
    have hperm₁ := cntExtTreeMap_erase_cons_perm Ω.anons hu_get
    have hperm₂ := cntExtTreeMap_insert_some_perm Ω.anons (C.plug v_new) hu_get
    unfold AnonMutPayloads; iintro Han
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).1 $$ Han with Han'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Han' with ⟨Hu, Hrest⟩
    iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hu]
    · unfold AnonMutSlot
      cases hτ : anonTy? u with | none => exact .rfl | some τ_u =>
        cases ha : anonApp? u with | some _ => exact .rfl | none => exact hadapt τ_u hτ ha $$ Hu
    · iapply (BigSepL.bigSepL_mono (fun {_} {p} hmem => ?_)) $$ Hrest
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
      dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
      by_cases hpu : p.1 = u
      · subst hpu; simp at hm'
      · have hll_p : llbcAnon' p.1 = llbcAnon p.1 := by rw [hll_eq]; simp [hpu]
        rw [hll_p]; unfold AnonMutSlot; cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact .rfl
        have hu' : (Ω.setAnon u (C.plug v_new)).getAnon? p.1 = some p.2 := by
          rw [SymState.getAnon?_setAnon_ne Ω _ hpu]; exact hm'
        exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon p.1)
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
          (fun w τ_in a_in _ hsub hev => heval_congr w τ_in a_in ⟨p.1, p.2, hu', hsub⟩ hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)

/-- Plug-level `AnonValMutPayloads` transport along `.anonHole u C` when `C.insideBorrowMut = false`
    and a custom leaf transport `hleaf : AnonValMutPayloads ... v_old τ_sub v_sub ⊢ ... v_new τ_sub (repl v_sub')`
    (discharged either by `noMutBorrow_emp` for `#1`/`Nested`/`#3` `h_loan` or by `e.unshareWand` for `#3` `h_bor`). -/
theorem cs_anonValMutPayloads_plug_write
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (hev_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals w τ_in a_in)
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal} {v_old v_new : SymVal} (v_sub' : LLBCVal)
    (hnb : C.insideBorrowMut = false)
    (hbr_new : ∀ ℓ₀, (C.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀)
    (hsh : CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl)
    (P_ctx : IProp GF)
    (hleaf :
      (P_ctx ∗ AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v_old τ_sub v_sub) ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin v_new τ_sub v_sub') :
    (P_ctx ∗ AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin (C.plug v_old) τ v_llbc) ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin (C.plug v_new) τ (repl v_sub') := by
  have hpres_br : ∀ w τ₀ l₀, (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w τ₀ l₀ ⊢@{IProp GF}
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin w τ₀ l₀ := by
    intro w τ₀ l₀ hbr_w
    -- Note: `AnonValMutPayloads_congr_eval_guarded` passes `SubSymVal w' w`, which preserves `containsBorrowShrRes`!
    exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig τ₀ l₀
      (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
      (fun w' τ' a' _ hsub hev => hev_congr w' τ' a' (fun ℓ₀ hc => hbr_w ℓ₀ (SubSymVal.containsBorrowShrRes hsub hc)) hev)
      (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
  have hlist : ∀ (pre post : List SymVal) (m₁ m₂ : SymVal)
      (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid v_mid' : LLBCVal) (vs_post : List LLBCVal),
      (∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      τ_pre.length = pre.length → vs_pre.length = pre.length →
      (P_ctx ∗ AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin m₁ τ_mid v_mid ⊢@{IProp GF}
       AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin m₂ τ_mid v_mid') →
      (P_ctx ∗ AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ m₁ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)) ⊢@{IProp GF}
        AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
          (pre ++ m₂ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid' :: vs_post) := by
    intro pre; induction pre with
    | nil =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨HP, Hm, Htl⟩
      isplitl [HP Hm]; · iapply hmid; iframe HP Hm
      clear hmid HP Hm m₁ m₂ v_mid v_mid' τ_mid
      induction post generalizing τ_post vs_post with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
      | cons p ps ih =>
        cases τ_post with
        | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htl
        | cons tp tps =>
          rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; irevert Htl; iintro ⟨Hp, Hps⟩
          isplitl [Hp]; · iapply (hpres_br p tp _ fun ℓ₀ hc => hbr_l p (.head _) ℓ₀ hc); iexact Hp
          · iapply (ih (fun z hz => hbr_l z (.tail _ hz)) tps vs_post.tail); iexact Hps
    | cons p pre' ih =>
      intro post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post hbr_l hτ hvs hmid
      cases τ_pre <;> cases vs_pre <;> try (simp at hτ hvs; done)
      simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      dsimp only [List.headD, List.tail]; iintro ⟨HP, Hp, Htl⟩
      isplitl [Hp]; · iapply (hpres_br p _ _ fun ℓ₀ hc => hbr_l p (.head _) ℓ₀ hc); iexact Hp
      · iapply (ih post m₁ m₂ _ τ_mid τ_post _ v_mid v_mid' vs_post (fun z hz => hbr_l z (.tail _ hz))
          (by simpa using hτ) (by simpa using hvs) hmid); iframe HP Htl
  revert hbr_new
  induction hsh with
  | hole _ _ => intro _; exact hleaf
  | pattern _ _ ih =>
    intro hbr_n; simp only [show ∀ w l, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w (.pattern _ _) l =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin w _ l from fun _ _ => AnonValMutPayloads.eq_def]
    simp only [show ∀ w l, AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin w (.pattern _ _) l =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin w _ l from fun _ _ => AnonValMutPayloads.eq_def]
    exact ih hnb hbr_n
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp _ hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) τ_pre τ_mid τ_post vs_pre v_mid (repl_i v_sub') vs_post
      hbr_f hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp _ hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only [hst]; rw [hst]
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) τ_pre τ_mid τ_post vs_pre v_mid (repl_i v_sub') vs_post
      hbr_f hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp _ hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) τ_pre τ_mid τ_post vs_pre v_mid (repl_i v_sub') vs_post
      hbr_f hτp hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug v_new :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate]]
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i v_sub') vs_post hbr_f (by simp) hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug v_new :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate]]
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i v_sub') vs_post hbr_f (by simp) hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @sliceArray et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug v_old :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug v_new :: post).map (fun _ => elemTy') = List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by simp [List.map_append, List.map_replicate]]
    have hbr_f : ∀ w ∈ pre ++ post, ∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun w hw ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨w, (List.mem_append.mp hw).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h)), hc⟩)
    have hbr_c : ∀ ℓ₀, (C_i.plug v_new).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
      hbr_n ℓ₀ (by simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                   exact ⟨C_i.plug v_new, by simp, hc⟩)
    exact hlist pre post (C_i.plug v_old) (C_i.plug v_new) (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i v_sub') vs_post hbr_f (by simp) hvsp (ih (by simpa [SymValCtx.insideBorrowMut] using hnb) hbr_c)
  | @box C_i innerTy p_heap inner_v _ _ repl_i _ ih =>
    intro hbr_n; simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (fun ℓ₀ hc => hbr_n ℓ₀ (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hc))
  | borrowMut _ _ _ => simp [SymValCtx.insideBorrowMut] at hnb

/-- Set `.anonHole u` value + update `F_anon'`/`llbcAnon'` at `u` when all `w ≠ u` agree. -/
theorem cs_ownAnonSlots_setAnon_F
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (anonTy? : LLBC.Unnamed → Option SymTy)
    (F_anon F_anon' : LLBC.Unnamed → BorShrFracMap) (llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal)
    (Ω : SymState) {u : LLBC.Unnamed} {v_old v_new : SymVal}
    (hsome : Ω.getAnon? u = some v_old)
    (hF_ne : ∀ w, w ≠ u → F_anon' w = F_anon w)
    (hll_ne : ∀ w, w ≠ u → llbcAnon' w = llbcAnon w) :
    OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω ∗
      OwnAnonSlot env L Γ Γ_symB S γt anonTy? F_anon' llbcAnon' u v_new ⊢@{IProp GF}
      OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon' llbcAnon' (Ω.setAnon u v_new) := by
  have hperm := cntExtTreeMap_insert_some_perm Ω.anons v_new hsome
  iintro ⟨Han, Hu'⟩
  icases (OwnAnonSlots_extract env L Γ Γ_symB S γt anonTy? F_anon llbcAnon Ω hsome).1 $$ Han with ⟨_, Hrest⟩
  have Hrest' : OwnAnonSlots env L Γ Γ_symB S γt anonTy? F_anon' llbcAnon' (Ω.eraseAnon u) := by
    iapply (BigSepL.bigSepL_mono (fun {_} {p} hm => ?_)) $$ Hrest
    have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
    dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
    have hne : p.1 ≠ u := fun heq => by subst heq; simp at hm'
    simp only [OwnAnonSlot, hF_ne p.1 hne, hll_ne p.1 hne]; exact .rfl
  unfold OwnAnonSlots; dsimp only [SymState.setAnon]
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm).2
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  iframe Hu' Hrest'

/-- General `RootShrShadowed` preservation across `h_upd.write? Ω v_new = some Ω'` (`#1`, `#3`, `Nested`),
    when `Ω'.abs = Ω.abs`, `SymStateContainsBorrowShr Ω e.ℓ_root → SymStateContainsBorrowShr Ω' e.ℓ_root`,
    and the updated `F_loc'`/`F_anon'` keep `valSymBShrFracSum`, `valShrFracSum`, and `valResFracSum` bounded. -/
theorem cs_rootShrShadowed_of_hole_write
    {ownsSnap : LLBC.Loan → Bool} {Ω Ω' : SymState} {Γ_symB : SymBValEnv}
    {L : LLBC.Loan → LLBC.Loan} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap} {F_abs : AbsId → List AbsEntryFrac}
    {complSyms : List SymId} {ℓ_root ℓ_phys : LLBC.Loan}
    {h_upd : SymHole} {v_old v_new : SymVal}
    (hlook : h_upd.read? Ω = some v_old) (hupd : h_upd.write? Ω v_new = some Ω')
    (hcon_shr : SymStateContainsBorrowShr Ω ℓ_root → SymStateContainsBorrowShr Ω' ℓ_root)
    (hsymB_le : ∀ ℓ_p,
      (match h_upd with | .localHole _ C => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_new)
                        | .anonHole _ C => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_new)) ≤
      (match h_upd with | .localHole _ C => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old)
                        | .anonHole _ C => valSymBShrFracSum ownsSnap Γ_symB L ℓ_p (C.plug v_old)))
    (hsym_le : ∀ ℓ₁, ℓ₁ ≠ ℓ_root → L ℓ₁ = ℓ_phys →
      stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω' Γ_symB F_loc' F_anon' F_abs ℓ₁ complSyms ≤
      stateShrFracSumSym (fun ℓ' => ownsSnap (L ℓ')) krate Ω Γ_symB F_loc F_anon F_abs ℓ₁ complSyms)
    (hres_le : ∀ ℓ₁, ℓ₁ ≠ ℓ_root → L ℓ₁ = ℓ_phys →
      stateResOnlyFracSum (fun ℓ' => ownsSnap (L ℓ')) Ω' id F_loc' F_anon' F_abs ℓ₁ ≤
      stateResOnlyFracSum (fun ℓ' => ownsSnap (L ℓ')) Ω id F_loc F_anon F_abs ℓ₁)
    (hs : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω' Γ_symB L F_loc' F_anon' F_abs ℓ_root ℓ_phys complSyms := by
  have habs := SymHole.write?_abs_eq hupd
  obtain ⟨⟨hsym_loc, hsym_an, hsym_abs, hsym_comp⟩, ⟨hal_shr, hal_res⟩⟩ := hs
  refine ⟨⟨?_, ?_, fun A hA => (hsym_abs A (habs ▸ hA)).imp id hcon_shr, hsym_comp.imp id hcon_shr⟩, ⟨?_, ?_⟩⟩
  · intro y vy hy
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, hbx, hx, hr_eq, rfl⟩ | ⟨_, _, hbu, _, _, rfl⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        rcases hsym_loc y _ hx with h0 | hs_Ω
        · left; have hle := hsymB_le ℓ_phys; rw [hbx] at hle; dsimp only at hle
          rw [← hr_eq] at hle; have hnn := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_upd.ctx.plug v_new); grind
        · exact Or.inr (hcon_shr hs_Ω)
      · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy; exact (hsym_loc y vy hy).imp id hcon_shr
    · exact (hsym_loc y vy hy).imp id hcon_shr
  · intro u' vu hu'
    rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, _, rfl⟩ | ⟨u, _, hbu, hu, hr_eq, rfl⟩
    · exact (hsym_an u' vu hu').imp id hcon_shr
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        rcases hsym_an u' _ hu with h0 | hs_Ω
        · left; have hle := hsymB_le ℓ_phys; rw [hbu] at hle; dsimp only at hle
          rw [← hr_eq] at hle; have hnn := valSymBShrFracSum_nonneg ownsSnap Γ_symB L ℓ_phys (h_upd.ctx.plug v_new); grind
        · exact Or.inr (hcon_shr hs_Ω)
      · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'; exact (hsym_an u' vu hu').imp id hcon_shr
  · intro ℓ₁ hne hL
    rcases hal_shr ℓ₁ hne hL with h0 | hs_Ω
    · left; have hle := hsym_le ℓ₁ hne hL
      have hnn := stateShrFracSumSym_nonneg (fun ℓ' => ownsSnap (L ℓ')) krate Ω' Γ_symB F_loc' F_anon' F_abs ℓ₁ complSyms
      grind
    · exact Or.inr (hcon_shr hs_Ω)
  · intro ℓ₁ hne hL
    have h0 := hal_res ℓ₁ hne hL
    have hle := hres_le ℓ₁ hne hL
    have hnn := stateResOnlyFracSum_nonneg (fun ℓ' => ownsSnap (L ℓ')) Ω' id F_loc' F_anon' F_abs ℓ₁
    grind

/-! ## Section 1.3: `#2` `absHole` Unconditional `C = .hole`, Splice, & 3-Way Reconciliation -/

section AbsHoleShrHelpers

/-- Under `hwf : StateWF krate opaqueAdts ext Ω` and `C.insideLoanShr = false`, an `absHole` reading
    `.loanShr ℓ snap` MUST have `C = .hole`. -/
theorem cs_absHole_read?_loanShr_eq_hole
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω)
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {ℓ : LLBC.Loan} {snap : SymVal}
    (hns : C.insideLoanShr = false)
    (habs_flat : ∀ A ∈ Ω.abs,
      (∀ ℓ' sn, .loanShr ℓ' sn ∈ A.entries → sn.hasLoans = false) ∧
      (∀ ℓ' v, .borrowMut ℓ' v ∈ A.entries → v.hasLoans = false))
    (hread : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap)) :
    C = .hole ∧ ∃ A ∈ Ω.abs, A.id = aid ∧ A.entries[idx]? = some (.loanShr ℓ snap) := by
  dsimp only [SymLoanTarget.read?] at hread
  cases hf : Ω.findAbs? aid with
  | none => rw [hf] at hread; cases hread
  | some A =>
    rw [hf] at hread; dsimp only at hread
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
    have hAid : A.id = aid := os_findAbs?_id hf
    cases he : A.entries[idx]? with
    | none => rw [he] at hread; cases hread
    | some ent =>
      rw [he] at hread; dsimp only at hread
      cases hlv : ent.loanVal? with
      | none => rw [hlv] at hread; cases hread
      | some v_root =>
        rw [hlv] at hread; simp only [Option.bind_some] at hread
        cases C with
        | hole =>
          simp only [SymValCtx.extract?_hole, Option.some.injEq] at hread; subst hread
          cases ent <;> simp [AbsProjEntry.loanVal?] at hlv; rw [hlv.1, hlv.2] at he
          exact ⟨rfl, A, hA, hAid, he⟩
        | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
        | borrowMut _ C_i =>
          cases ent with
          | borrowMut ℓ_b v_b =>
            dsimp only [AbsProjEntry.loanVal?] at hlv; cases hlv
            exfalso
            have hno := (habs_flat A hA).2 ℓ_b v_b (List.mem_of_getElem? he)
            have hex : C_i.extract? v_b = some (.loanShr ℓ snap) := by simpa [SymValCtx.extract?] using hread
            rw [SymValCtx.extract?_eq_some_iff] at hex
            have hcl : v_b.containsLoan ℓ = true := by
              rw [hex]; exact (mem_loansInVal_iff ℓ _).mp ((mem_loansInVal_plug C_i (.loanShr ℓ snap) ℓ).mpr
                (Or.inr (by simp [loansInVal])))
            have hcf := os_containsLoan_false_of_hasLoans hno ℓ
            rw [hcf] at hcl; cases hcl
          | _ => simp [AbsProjEntry.loanVal?] at hlv <;> subst hlv <;> simp [SymValCtx.extract?] at hread
        | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
          cases ent <;> simp [AbsProjEntry.loanVal?] at hlv <;> subst hlv <;> simp [SymValCtx.extract?] at hread

mutual
  /-- Extract `InterpAbsEntriesF` (`∀ f ∈ fs, f ≠ .parked` and `∀ e ∈ es, ∃ ℓ ty, e = .borrowShr ℓ ty`)
      directly from `OwnValLoanFrac` on a loan-free, mut-borrow-free, `symB`-free snapshot `snap`. -/
  theorem cs_ownValLoanFrac_shrOnly_to_absEntriesF
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (snap : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (es : List AbsProjEntry),
        snap.hasLoans = false → snap.hasMutBorrow = false → snap.hasNoSymB = true →
        valToAbsEntries? snap = some es →
        OwnValLoanFrac env L Γ Γ_symB S γt F snap τ v_llbc ⊢@{IProp GF}
          ∃ fs : List AbsEntryFrac,
            ⌜(∀ f ∈ fs, f ≠ .parked) ∧
              (∀ e ∈ es, ∃ ℓ ty, e = .borrowShr ℓ ty) ∧
              (∀ (ownsSnap' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ_phys,
                absEntriesShrFracSum ownsSnap' L' es fs ℓ_phys = valShrFracSum ownsSnap' L' F ℓ_phys snap)⌝ ∗
            InterpAbsEntriesF env L Γ Γ_symB S γt es fs
    | .bool _, _, _, es, _, _, _, hve | .int _ _, _, _, es, _, _, _, hve
    | .char _, _, _, es, _, _, _, hve | .fnDef _, _, _, es, _, _, _, hve
    | .boxDerefPtr _ _, _, _, es, _, _, _, hve | .bot _, _, _, es, _, _, _, hve
    | .sym _ _, _, _, es, _, _, _, hve | .ignored _, _, _, es, _, _, _, hve
    | .borrowFake _, _, _, es, _, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iexists []; isplitr
      · ipureintro; exact ⟨fun _ h => by cases h, fun _ h => by cases h, fun _ _ _ => by rw [valShrFracSum.eq_def]; rfl⟩
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | .loanMut _ _, _, _, _, hl, _, _, _ | .loanShr _ _, _, _, _, hl, _, _, _ => by
      simp [SymVal.hasLoans] at hl
    | .borrowMut _ _, _, _, _, _, hm, _, _ => by simp [SymVal.hasMutBorrow] at hm
    | .symB _ _, _, _, _, _, _, hs, _ => by simp [SymVal.hasNoSymB] at hs
    | .borrowRes _ _, _, _, _, _, _, _, hve => by simp [valToAbsEntries?] at hve
    | .borrowShr ℓ ty, τ, v_llbc, es, _, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro ⟨%q, %hq, Hf⟩
      iexists [.shr q]; isplitr
      · ipureintro
        refine ⟨fun f hf => by cases List.mem_singleton.mp hf; simp,
          fun e he => by cases List.mem_singleton.mp he; exact ⟨ℓ, ty, rfl⟩,
          fun _ _ ℓ_phys => by simp [absEntriesShrFracSum_cons, absEntryFracVal, valShrFracSum, hq]⟩
      · iapply (InterpAbsEntriesF_cons ..).mpr; isplitl [Hf]; · iexact Hf
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | .box inner, τ, v_llbc, es, hl, hm, hs, hve => by
      have h1 : inner.hasLoans = false := by simpa [SymVal.hasLoans] using hl
      have h2 : inner.hasMutBorrow = false := by simpa [SymVal.hasMutBorrow] using hm
      have h3 : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hs
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hst : ovsStripPatterns τ with
      | pattern base pat => exact absurd hst (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
          refine (cs_ownValLoanFrac_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F.atInner
            inner innerTy inner_v es h1 h2 h3 hve).trans ?_
          iintro ⟨%fs, %⟨hnp, hbs, hsum⟩, Habs⟩; iexists fs; isplitr
          · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .tuple gs, τ, v_llbc, es, hl, hm, hs, hve => by
      have hgl : ∀ g ∈ gs, g.hasLoans = false := fun g hg => by
        rw [SymVal.hasLoans, List.any_eq_false] at hl
        exact Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgm : ∀ g ∈ gs, g.hasMutBorrow = false := fun g hg => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgs : ∀ g ∈ gs, g.hasNoSymB = true := fun g hg => by
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
        exact Bool.not_eq_false.mp fun hf => hs ⟨g, hg⟩ (List.mem_attach _ _) (by simpa [hf])
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple gs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hst : ovsStripPatterns τ with
      | pattern base pat => exact absurd hst (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F gs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs τs vs es hgl hgm hgs hve) $$ Hlist with
            ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
          iexists fs_ab; isplitr
          · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hstr : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hstr]; iintro %hf; cases hf
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F gs id rs ts cs trs vs hstr).1.trans ?_
            iintro ⟨_, Hlist⟩
            icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs fTys vs es hgl hgm hgs hve) $$ Hlist with
              ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
            iexists fs_ab; isplitr
            · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
            · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .variant tyId vid disc gs, τ, v_llbc, es, hl, hm, hs, hve => by
      have hgl : ∀ g ∈ gs, g.hasLoans = false := fun g hg => by
        rw [SymVal.hasLoans, List.any_eq_false] at hl
        exact Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgm : ∀ g ∈ gs, g.hasMutBorrow = false := fun g hg => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgs : ∀ g ∈ gs, g.hasNoSymB = true := fun g hg => by
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
        exact Bool.not_eq_false.mp fun hf => hs ⟨g, hg⟩ (List.mem_attach _ _) (by simpa [hf])
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc gs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hst : ovsStripPatterns τ with
      | pattern base pat => exact absurd hst (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc gs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩
                icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs vTys vs es hgl hgm hgs hve) $$ Hlist with
                  ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
                iexists fs_ab; isplitr
                · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
                · iexact Habs
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .array elemTy gs, τ, v_llbc, es, hl, hm, hs, hve => by
      have hgl : ∀ g ∈ gs, g.hasLoans = false := fun g hg => by
        rw [SymVal.hasLoans, List.any_eq_false] at hl
        exact Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgm : ∀ g ∈ gs, g.hasMutBorrow = false := fun g hg => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgs : ∀ g ∈ gs, g.hasNoSymB = true := fun g hg => by
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
        exact Bool.not_eq_false.mp fun hf => hs ⟨g, hg⟩ (List.mem_attach _ _) (by simpa [hf])
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy gs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hst : ovsStripPatterns τ with
      | pattern base pat => exact absurd hst (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' gs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs (List.replicate gs.length elemTy') vs es hgl hgm hgs hve) $$ Hlist with
            ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
          iexists fs_ab; isplitr
          · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .slice elemTy gs, τ, v_llbc, es, hl, hm, hs, hve => by
      have hgl : ∀ g ∈ gs, g.hasLoans = false := fun g hg => by
        rw [SymVal.hasLoans, List.any_eq_false] at hl
        exact Bool.eq_false_iff.mpr fun ht => hl ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgm : ∀ g ∈ gs, g.hasMutBorrow = false := fun g hg => by
        rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
        exact Bool.eq_false_iff.mpr fun ht => hm ⟨g, hg⟩ (List.mem_attach _ _) (by simpa using ht)
      have hgs : ∀ g ∈ gs, g.hasNoSymB = true := fun g hg => by
        simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
        exact Bool.not_eq_false.mp fun hf => hs ⟨g, hg⟩ (List.mem_attach _ _) (by simpa [hf])
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy gs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hst : ovsStripPatterns τ with
      | pattern base pat => exact absurd hst (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' gs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs (List.replicate gs.length elemTy') vs es hgl hgm hgs hve) $$ Hlist with
            ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
          iexists fs_ab; isplitr
          · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' gs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F 0 gs (List.replicate gs.length elemTy') vs es hgl hgm hgs hve) $$ Hlist with
            ⟨%fs_ab, %⟨hnp, hbs, hsum⟩, Habs⟩
          iexists fs_ab; isplitr
          · ipureintro; exact ⟨hnp, hbs, fun ownsSnap' L' ℓ_p => by rw [valShrFracSum.eq_def]; exact hsum ownsSnap' L' ℓ_p⟩
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by snap _ _ _ => sizeOf snap
  decreasing_by all_goals simp_wf; all_goals omega

  theorem cs_ownValLoanFracList_shrOnly_to_absEntriesF (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (es : List AbsProjEntry),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasMutBorrow = false) → (∀ g ∈ gs, g.hasNoSymB = true) →
        valListToAbsEntries? gs = some es →
        OwnValLoanFracList env L Γ Γ_symB S γt F k gs τs vs ⊢@{IProp GF}
          ∃ fs_ab : List AbsEntryFrac,
            ⌜(∀ f ∈ fs_ab, f ≠ .parked) ∧
              (∀ e ∈ es, ∃ ℓ ty, e = .borrowShr ℓ ty) ∧
              (∀ (ownsSnap' : LLBC.Loan → Bool) (L' : LLBC.Loan → LLBC.Loan) ℓ_phys,
                absEntriesShrFracSum ownsSnap' L' es fs_ab ℓ_phys = valShrFracSumList ownsSnap' L' F ℓ_phys k gs)⌝ ∗
            InterpAbsEntriesF env L Γ Γ_symB S γt es fs_ab
    | _, [], _, _, es, _, _, _, hve => by
      simp only [valListToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iexists []; isplitr
      · ipureintro; exact ⟨fun _ h => by cases h, fun _ h => by cases h, fun _ _ _ => by rw [valShrFracSumList.eq_def]; rfl⟩
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | _, _ :: _, [], _, _, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) [] _ (by simp)).1.trans ?_
      iintro %hf; cases hf
    | _, _ :: _, _ :: _, [], _, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) (_ :: _) [] (by simp)).1.trans ?_
      iintro %hf; cases hf
    | k, g :: gs', t :: ts, v :: vs', es, hgl, hgm, hgs, hve => by
      simp only [valListToAbsEntries?, bind, Option.bind] at hve
      cases h1 : valToAbsEntries? g with
      | none => rw [h1] at hve; cases hve
      | some e₁ =>
        rw [h1] at hve; dsimp only at hve
        cases h2 : valListToAbsEntries? gs' with
        | none => rw [h2] at hve; cases hve
        | some e₂ =>
          rw [h2] at hve; injection hve with he; subst he
          refine (OwnValLoanFracList_cons env L Γ Γ_symB S γt F k g gs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (cs_ownValLoanFrac_shrOnly_to_absEntriesF env L Γ Γ_symB S γt (F.atIdx k)
              g t v e₁ (hgl g (.head _)) (hgm g (.head _)) (hgs g (.head _)) h1) $$ Hhd with
            ⟨%fs₁, %⟨hnp1, hbs1, hs1⟩, Ha1⟩
          icases (cs_ownValLoanFracList_shrOnly_to_absEntriesF env L Γ Γ_symB S γt F (k + 1)
              gs' ts vs' e₂ (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz))
              (fun z hz => hgs z (.tail _ hz)) h2) $$ Htl with
            ⟨%fs₂, %⟨hnp2, hbs2, hs2⟩, Ha2⟩
          icases (InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt e₁ fs₁).1 $$ Ha1 with %hlen1
          iexists (fs₁ ++ fs₂)
          isplitr
          · ipureintro
            refine ⟨fun f hf => (List.mem_append.mp hf).elim (hnp1 f) (hnp2 f),
              fun e he => (List.mem_append.mp he).elim (hbs1 e) (hbs2 e),
              fun ownsSnap' L' ℓ_phys => ?_⟩
            rw [absEntriesShrFracSum_append _ _ hlen1, hs1 ownsSnap' L' ℓ_phys, hs2 ownsSnap' L' ℓ_phys, valShrFracSumList.eq_def]
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt e₁ e₂ fs₁ fs₂ hlen1).mpr
            iframe Ha1 Ha2
  termination_by _ gs _ _ => sizeOf gs
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- `LocalShrLoanLedger` + `LocalShrSidecar` drop at `e_root = ℓ` for non-nested `#1` and `#3`
    (`LocalShrLoanLedger.end_nested_symHole` + `LocalShrSidecar.Covers.eraseRoot`). -/
theorem cs_localLedger_end_symHole
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB Γ_symB' : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {Ω Ω' : SymState} {F_loc F_loc' : LocalId → BorShrFracMap}
    {F_anon F_anon' : LLBC.Unnamed → BorShrFracMap}
    {F_abs F_abs' : AbsId → List AbsEntryFrac} {complSyms complSyms' : List SymId}
    (ledger : LocalShrLoanLedger T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
    (hq_all : ∀ e ∈ ledger.entries, e.q_ret.isSome = true)
    (side : LocalShrSidecar T GF Eff pc env γt) (addrPins : List (LLBC.Loan × MrPlace))
    (hcov : side.Covers ledger (some addrPins))
    {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
    (hread : h.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hsub : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → ℓ_r ≠ ℓ ∧ SymHoleHostedLoanShr Ω ℓ_r)
    (hupd_rem : ∀ e ∈ ledger.entries, e.ℓ_root ≠ ℓ →
      { e' : LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' //
        e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.place = e.place ∧
        e'.τ_snap = e.τ_snap ∧ e'.snap = e.snap ∧ e'.F_snap = e.F_snap ∧ e'.pin = e.pin ∧
        (∀ v, e'.ownSnapRel v = e.ownSnapRel v) ∧
        (e.q_ret.isSome = true → e'.q_ret.isSome = true) ∧
        (e.retTok ⊢@{IProp GF} e'.retTok) }) :
    ledger.inv ⊢@{IProp GF}
      ∃ (e_inner : LocalShrLoanLedgerEntry T GF Eff pc env L Γ Γ_symB S γt Ω F_loc F_anon F_abs complSyms)
        (ledger' : LocalShrLoanLedger T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms'),
        ⌜e_inner.ℓ_root = ℓ ∧ e_inner.q_ret = some 1 ∧
          (∀ e' ∈ ledger'.entries, ∃ e ∈ ledger.entries, e.ℓ_root = e'.ℓ_root ∧ e.snap = e'.snap) ∧
          (∀ e' ∈ ledger'.entries, e'.q_ret.isSome = true) ∧
          (side.eraseRoot ℓ).Covers ledger' (some addrPins)⌝ ∗
        e_inner.pin.tokOf γt 1 e_inner.ℓ_phys ∗ ledger'.inv := by
  obtain ⟨e_in, hmem_in, hr_in⟩ := ledger.covers ℓ ⟨h, snap, hread⟩
  have hq1 : e_in.q_ret = some 1 := e_in.q_ret_eq_one_of_not_containsBorrowShrRes (hr_in ▸ hnoBor)
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem_in
  have hnd_all := ledger.nodupRoot; rw [hsplit, List.map_append, List.map_cons] at hnd_all
  have hperm_mid : (pre.map (·.ℓ_root) ++ e_in.ℓ_root :: post.map (·.ℓ_root)).Perm
      (e_in.ℓ_root :: (pre.map (·.ℓ_root) ++ post.map (·.ℓ_root))) := List.perm_middle
  have hnd_rem := List.nodup_cons.mp (hperm_mid.nodup_iff.mp hnd_all)
  have hne_rem : ∀ e ∈ pre ++ post, e.ℓ_root ≠ ℓ := fun e he heq => by
    rw [← hr_in] at heq; exact hnd_rem.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem he)
  have he_in_led : ∀ {e}, e ∈ pre ++ post → e ∈ ledger.entries := fun {e} he => by
    rw [hsplit]; exact (List.mem_append.mp he).elim (fun a => List.mem_append_left _ a) (fun b => List.mem_append_right _ (.tail _ b))
  let tr : ∀ e ∈ pre ++ post,
      LocalShrLoanLedgerEntry T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' := fun e he =>
    (hupd_rem e (he_in_led he) (hne_rem e he)).1
  have htr_p : ∀ e (he : e ∈ pre ++ post),
      (tr e he).ℓ_root = e.ℓ_root ∧ (tr e he).ℓ_phys = e.ℓ_phys ∧ (tr e he).place = e.place ∧
      (tr e he).τ_snap = e.τ_snap ∧ (tr e he).snap = e.snap ∧ (tr e he).F_snap = e.F_snap ∧
      (tr e he).pin = e.pin ∧ (∀ v, (tr e he).ownSnapRel v = e.ownSnapRel v) ∧
      (e.q_ret.isSome = true → (tr e he).q_ret.isSome = true) ∧
      (e.retTok ⊢@{IProp GF} (tr e he).retTok) := fun e he => (hupd_rem e (he_in_led he) (hne_rem e he)).2
  let entries' := (pre ++ post).attach.map fun p => tr p.1 p.2
  have hmap_eq : entries'.map (·.ℓ_root) = (pre ++ post).map (·.ℓ_root) := by
    refine List.ext_getElem (by simp [entries']) fun i hi _ => ?_
    simp only [entries', List.getElem_map, List.getElem_attach]; exact (htr_p _ _).1
  let ledger' : LocalShrLoanLedger T GF Eff pc env L Γ' Γ_symB' S' γt Ω' F_loc' F_anon' F_abs' complSyms' :=
    { entries := entries'
      nodupRoot := by rw [hmap_eq]; simpa [List.map_append] using hnd_rem.2
      covers := fun ℓ_r hhr => by
        obtain ⟨hne, hho⟩ := hsub ℓ_r hhr; obtain ⟨e, he_m, rfl⟩ := ledger.covers ℓ_r hho
        rw [hsplit, List.mem_append, List.mem_cons] at he_m
        rcases he_m with h1 | (rfl | h2)
        · have hm : e ∈ pre ++ post := List.mem_append_left _ h1
          exact ⟨tr e hm, List.mem_map.mpr ⟨⟨e, hm⟩, List.mem_attach _ _, rfl⟩, (htr_p e hm).1⟩
        · exact absurd hr_in.symm hne.symm
        · have hm : e ∈ pre ++ post := List.mem_append_right _ h2
          exact ⟨tr e hm, List.mem_map.mpr ⟨⟨e, hm⟩, List.mem_attach _ _, rfl⟩, (htr_p e hm).1⟩ }
  have hmap_side : ∀ e' ∈ ledger'.entries, e'.ℓ_root ≠ ℓ ∧ ∃ e ∈ ledger.entries,
      e.ℓ_root = e'.ℓ_root ∧ e.ℓ_phys = e'.ℓ_phys ∧ e.place = e'.place ∧
      e.τ_snap = e'.τ_snap ∧ e.snap = e'.snap ∧ e.F_snap = e'.F_snap ∧ e.pin = e'.pin ∧
      (∀ v, e.ownSnapRel v = e'.ownSnapRel v) := fun e' he' => by
    simp only [ledger', entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
    rcases he' with ⟨e, he, rfl⟩; have hp := htr_p e he
    exact ⟨hp.1 ▸ hne_rem e he, e, he_in_led he, hp.1.symm, hp.2.1.symm, hp.2.2.1.symm, hp.2.2.2.1.symm,
      hp.2.2.2.2.1.symm, hp.2.2.2.2.2.1.symm, hp.2.2.2.2.2.2.1.symm, fun v => (hp.2.2.2.2.2.2.2.1 v).symm⟩
  have hlist_tr : ∀ xs (hxs : ∀ e ∈ xs, e ∈ pre ++ post),
      ([∗list] e ∈ xs, e.retTok) ⊢@{IProp GF} ([∗list] p ∈ xs.attach.map (fun q => tr q.1 (hxs q.1 q.2)), p.retTok) := by
    intro xs hxs; induction xs with
    | nil => exact .rfl
    | cons x xs ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
      iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hx]; · iapply (htr_p x (hxs x (.head _))).2.2.2.2.2.2.2.2.2; iexact Hx
      · iapply ih (fun y hy => hxs y (.tail _ hy)); iexact Hxs
  iintro Hinv; irevert Hinv; unfold LocalShrLoanLedger.inv; rw [hsplit]; iintro Hinv
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hinv with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hein, Hpost⟩
  iexists e_in, ledger'; isplitr
  · ipureintro
    refine ⟨hr_in, hq1, fun e' he' => let ⟨_, e, he, h1, _, _, _, h5, _⟩ := hmap_side e' he'; ⟨e, he, h1, h5⟩,
      fun e' he' => by
        simp only [ledger', entries', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
        rcases he' with ⟨e, he, rfl⟩
        exact (htr_p e he).2.2.2.2.2.2.2.2.1 (hq_all e (he_in_led he)),
      LocalShrSidecar.Covers.eraseRoot hcov ℓ hmap_side⟩
  isplitl [Hein]; · dsimp only [LocalShrLoanLedgerEntry.retTok]; rw [hq1]; iexact Hein
  · dsimp only [ledger', entries']; iapply (hlist_tr (pre ++ post) (fun _ h => h))
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hpre Hpost

/-- `CallShrWandsBag` index remap for splicing `es` (zero-loan `.borrowShr` entries) in place of
    `.loanShr ℓ snap` at `pre.length` inside `A.entries = pre ++ [.loanShr ℓ snap] ++ suf`, plus
    optional insertion of a retired `CallRelayLedgerEntry` `r_new` (`canEnd = false`). -/
noncomputable def cs_callShrWandsBag_spliceAbsEntry
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k m : Nat)
    (r_opt : Option (CallRelayLedgerEntry T GF Eff pc S L γt)) :
    CallShrWandsBag T GF Eff pc S L γt :=
  { bag with
    wands := bag.wands.map fun w =>
      { w with
        parkedIn := w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx + m - 1 } else p
        hinTokens := by
          have hm : (w.parkedIn.map fun p =>
              if !p.isCancelled && (p.aid == aid) && (k < p.idx) then { p with idx := p.idx + m - 1 } else p).map
                (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split <;> rfl
          rw [hm]; exact w.hinTokens }
    relays := match r_opt with | some r => r :: bag.relays | none => bag.relays }

theorem cs_callShrWandsBag_spliceAbsEntry_cancelled
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k m : Nat)
    (r_opt : Option (CallRelayLedgerEntry T GF Eff pc S L γt)) (ℓ_r : LLBC.Loan) :
    (cs_callShrWandsBag_spliceAbsEntry bag aid k m r_opt).cancelledFracSym ℓ_r = bag.cancelledFracSym ℓ_r := by
  unfold CallShrWandsBag.cancelledFracSym CallShrWandsBag.cancelledFracWs cs_callShrWandsBag_spliceAbsEntry; dsimp only
  congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
    rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]; split <;> rfl

theorem cs_callShrWandsBag_spliceAbsEntry_inv
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (aid : AbsId) (k m : Nat)
    (r_opt : Option (CallRelayLedgerEntry T GF Eff pc S L γt)) :
    (bag.inv ∗ (match r_opt with | some r => r.retTok | none => iprop(emp))) ⊢@{IProp GF}
      (cs_callShrWandsBag_spliceAbsEntry bag aid k m r_opt).inv := by
  unfold CallShrWandsBag.inv cs_callShrWandsBag_spliceAbsEntry; dsimp only
  cases r_opt with
  | none =>
    iintro ⟨⟨Hw, Hr, Ha⟩, _⟩; isplitl [Hw]; · rw [BigSepL.bigSepL_map]; exact Hw
    iframe Hr Ha
  | some r =>
    iintro ⟨⟨Hw, Hr, Ha⟩, Htok⟩; isplitl [Hw]; · rw [BigSepL.bigSepL_map]; exact Hw
    isplitl [Hr Htok]; · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Htok Hr
    iexact Ha

private theorem cs_rat_sum_eq_zero {α : Type _} (xs : List α) (f : α → Rat) (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with | nil => rfl | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (.head _), ih (fun z hz => h z (.tail _ hz)), Rat.zero_add]

private theorem cs_nodup_mem_eq_of_key {α β : Type _} (key : α → β) :
    ∀ xs : List α, (xs.map key).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → key a = key b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | _ :: xs, hnd, _, _, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (he ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (he.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact cs_nodup_mem_eq_of_key key xs hnd.2 ha' hb' he

theorem cs_callShrWandsBag_spliceAbsEntry_fAbsFree
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt)
    {Ω : SymState} {F_abs F_abs_free : AbsId → List AbsEntryFrac}
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre es suf : List AbsProjEntry}
    {fs_pre fs_es fs_suf gs_pre gs_suf : List AbsEntryFrac} {f_drop : AbsEntryFrac}
    {r_opt : Option (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (hA : Ω.findAbs? aid = some A) (hua : Ω.AllUniqueAbs)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hf_eq : F_abs aid = fs_pre ++ [f_drop] ++ fs_suf)
    (hg_eq : F_abs_free aid = gs_pre ++ [f_drop] ++ gs_suf)
    (hf_p : fs_pre.length = pre.length) (hf_e : fs_es.length = es.length) (hf_s : fs_suf.length = suf.length)
    (hg_p : gs_pre.length = pre.length) (hg_s : gs_suf.length = suf.length)
    (hes_shr : ∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty')
    (hfs_np : ∀ f ∈ fs_es, f ≠ .parked)
    (hr_prop : match r_opt with
      | none => ∀ w ∈ bag.wands,
          (∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∧
          (∀ q ∈ w.parkedIn, q.isCancelled = true → q.ℓ_in ≠ ℓ)
      | some r => r.ℓ_root = ℓ ∧ optQpVal r.q_ret + bag.cancelledFracSym ℓ = r.q_tot.val ∧
          (∀ w ∈ bag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r.q_tot = p.2))
    (hℓ_not_in_rel : ∀ r₀ ∈ bag.relays, r₀.ℓ_root ≠ ℓ)
    (hno_loan' : ∀ r₀, r_opt = some r₀ → ¬ (Ω.updateAbsEntries aid (pre ++ es ++ suf)).containsLoan ℓ)
    (hf : CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ es ++ suf)
    let F_abs' := fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else F_abs id
    let F_abs_free' := fun id => if id == aid then gs_pre ++ fs_es ++ gs_suf else F_abs_free id
    CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free'
      (cs_callShrWandsBag_spliceAbsEntry bag aid pre.length es.length r_opt) := by
  intro Ω' F_abs' F_abs_free'
  let bag' := cs_callShrWandsBag_spliceAbsEntry bag aid pre.length es.length r_opt
  let A' : RegionAbs := { A with entries := pre ++ es ++ suf }
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hA'_mem : A' ∈ Ω'.abs := List.mem_map.mpr ⟨A, hA_mem, by simp [A', hAid]⟩
  have hsub_abs : ∀ B' ∈ Ω'.abs, (B' ∈ Ω.abs ∧ B'.id ≠ aid) ∨ B' = A' := fun B' hB' => by
    simp only [Ω', SymState.updateAbsEntries, List.mem_map] at hB'; rcases hB' with ⟨C, hC, rfl⟩
    by_cases hc : C.id = aid
    · have hCA := hua.eq_of_findAbs? hA hC hc; subst hCA; right; simp [A', hAid]
    · left; exact ⟨hC, hc⟩
  have hes_nol : ∀ e ∈ es, (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') := fun e he ℓ' sn' heq => by
    obtain ⟨_, _, rfl⟩ := hes_shr e he; cases heq
  have hloans_sub : ∀ ℓ₀, Ω'.containsLoan ℓ₀ → Ω.containsLoan ℓ₀ := fun ℓ₀ hl => by
    rcases hl with h1 | h2 | h3 | ⟨B', hB', hc⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases hsub_abs B' hB' with ⟨hB, _⟩ | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨B', hB, hc⟩))
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        simp only [A', List.mem_append] at he
        rcases he with (h1 | h2) | h3
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1), hce⟩⟩))
        · obtain ⟨_, _, rfl⟩ := hes_shr e h2; simp [AbsProjEntry.containsLoan] at hce
        · exact Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨e, by rw [hes]; exact List.mem_append_right _ h3, hce⟩⟩))
  have hget_splice : ∀ {α : Type _} (ys mid zs : List α) (x₀ : α) (j : Nat),
      ys.length = pre.length → mid.length = es.length →
      j < pre.length →
      (ys ++ mid ++ zs)[j]? = (ys ++ [x₀] ++ zs)[j]? := fun ys mid zs x₀ j hy _ hj => by
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (hy ▸ hj), List.getElem?_append_left (hy ▸ hj)]
  have hget_splice_hi : ∀ {α : Type _} (ys mid zs : List α) (x₀ : α) (j : Nat),
      ys.length = pre.length → mid.length = es.length →
      pre.length + es.length ≤ j →
      (ys ++ mid ++ zs)[j]? = (ys ++ [x₀] ++ zs)[j - es.length + 1]? := fun ys mid zs x₀ j hy _ hj => by
    have h1 : ys.length + mid.length ≤ j := by omega
    rw [List.getElem?_append_right h1, List.append_assoc, List.getElem?_append_right (by omega : ys.length ≤ j - es.length + 1)]
    have hd : j - es.length + 1 - ys.length = (j - (ys.length + mid.length)) + 1 := by omega
    rw [hd, List.getElem?_cons_succ]
  have hget_splice_mid : ∀ {α : Type _} (ys mid zs : List α) (j : Nat),
      ys.length = pre.length → mid.length = es.length →
      pre.length ≤ j → j < pre.length + es.length →
      (ys ++ mid ++ zs)[j]? = mid[j - pre.length]? := fun ys mid zs j hy _ h1 h2 => by
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (hy ▸ h1), hy]
  have hpark_ne : ∀ bid idx, bid ≠ aid → bag'.parkedActiveFracAt bid idx = bag.parkedActiveFracAt bid idx := fun bid idx hbid => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
      rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
      by_cases hc : (!p.isCancelled && (p.aid == aid) && (pre.length < p.idx)) = true
      · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        simp [beq_false_of_ne (hc.1.2.symm ▸ hbid.symm)]
      · simp [Bool.eq_false_iff.mpr hc]
  have hpark_aid_lo : ∀ idx, idx < pre.length → bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx := fun idx hlt => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
      rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
      split
      · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
        have h1 : (p.idx + es.length - 1 == idx) = false := beq_false_of_ne (by omega)
        have h2 : (p.idx == idx) = false := beq_false_of_ne (by omega)
        simp [hc.1.1, hc.1.2, h1, h2]
      · rfl
  have hpark_aid_hi : ∀ idx, pre.length + es.length ≤ idx →
      bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid (idx - es.length + 1) := fun idx hge => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    congr 1; induction bag.wands with | nil => rfl | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]; congr 1
      rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def]
      by_cases hnc : p.isCancelled = false
      · by_cases ha : p.aid = aid
        · by_cases hlt : pre.length < p.idx
          · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
            have h1 : (p.idx + es.length - 1 == idx) = (p.idx == idx - es.length + 1) :=
              Bool.eq_iff_iff.mpr ⟨fun h => by simp at h; omega, fun h => by simp at h; omega⟩
            simp [h1]
          · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_false, Bool.and_false, ↓reduceIte]
            have hne1 : p.idx ≠ idx := by omega
            have hne2 : p.idx ≠ idx - es.length + 1 := by omega
            simp [beq_false_of_ne hne1, beq_false_of_ne hne2]
        · simp [hnc, beq_false_of_ne ha]
      · have hct : p.isCancelled = true := by cases c : p.isCancelled <;> simp_all
        simp [hct]
  have hpark_aid_mid : ∀ idx, pre.length ≤ idx → idx < pre.length + es.length →
      bag'.parkedActiveFracAt aid idx = 0 := fun idx h1 h2 => by
    unfold CallShrWandsBag.parkedActiveFracAt bag' cs_callShrWandsBag_spliceAbsEntry; dsimp only
    apply cs_rat_sum_eq_zero; intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨w, hw, p, hp, rfl⟩; dsimp only [Function.comp_def]
    by_cases hnc : p.isCancelled = false
    · by_cases ha : p.aid = aid
      · by_cases hlt : pre.length < p.idx
        · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte]
          have hne : (p.idx + es.length - 1 == idx) = false := beq_false_of_ne (by omega)
          simp [hne]
        · simp only [hnc, ha, hlt, Bool.not_false, beq_self_eq_true, Bool.and_self, decide_false, Bool.and_false, ↓reduceIte]
          have hne : p.idx ≠ idx := by
            intro heq; subst heq
            obtain ⟨A₀, hA₀, hid₀, ty₀, hget₀⟩ := hf.1 w hw p hp hnc
            have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst hA_eq
            have hne_pre : p.idx ≠ pre.length := fun hp_eq => by
              rw [hes, hp_eq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget₀
              cases hget₀
            omega
          simp [hnc, ha, beq_false_of_ne hne]
      · simp [hnc, beq_false_of_ne ha]
    · have hct : p.isCancelled = true := by cases c : p.isCancelled <;> simp_all
      simp [hct]
  let trP : CallParkedBorrow → CallParkedBorrow := fun p =>
    if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p
  let trW : CallShrRegionWand T GF Eff pc S L γt → CallShrRegionWand T GF Eff pc S L γt := fun w =>
    { w with
      parkedIn := w.parkedIn.map trP
      hinTokens := by
        have hm : (w.parkedIn.map trP).map (fun p => (p.ℓ_in, p.q_in)) = w.parkedIn.map (fun p => (p.ℓ_in, p.q_in)) := by
          rw [List.map_map]; apply List.map_congr_left; intro p _; dsimp only [Function.comp_def, trP]; split <;> rfl
        rw [hm]; exact w.hinTokens }
  have hmap_shr : ∀ {B₀ : RegionAbs} {ℓ₀ : LLBC.Loan} {sn₀ : SymVal},
      B₀ ∈ Ω.abs → .loanShr ℓ₀ sn₀ ∈ B₀.entries → ℓ₀ ≠ ℓ →
      ∃ B' ∈ Ω'.abs, B'.id = B₀.id ∧ ∃ sn', .loanShr ℓ₀ sn' ∈ B'.entries := by
    intro B₀ ℓ₀ sn₀ hB₀ hsn hne₀
    by_cases hid : B₀.id = aid
    · have hBA := hua.eq_of_findAbs? hA hB₀ hid; subst hBA
      rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hsn
      refine ⟨A', hA'_mem, hAid, sn₀, ?_⟩
      dsimp only [A']; rcases hsn with (h1 | hc) | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · injection hc with hl _; exact absurd hl hne₀
      · exact List.mem_append_right _ h2
    · exact ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [beq_false_of_ne hid]⟩, rfl, sn₀, hsn⟩
  have htrP_c : ∀ q : CallParkedBorrow, (trP q).isCancelled = q.isCancelled := fun q => by dsimp only [trP]; split <;> rfl
  have htrP_aid : ∀ q : CallParkedBorrow, (trP q).aid = q.aid := fun q => by dsimp only [trP]; split <;> rfl
  have htrP_l : ∀ q : CallParkedBorrow, (trP q).ℓ_in = q.ℓ_in := fun q => by dsimp only [trP]; split <;> rfl
  have hwl' : CallShrWandsBag.WandListWf Ω' bag'.wands bag'.relays := by
    have haux : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
        (∀ w ∈ ws, w ∈ bag.wands) →
        CallShrWandsBag.WandListWf Ω ws bag.relays →
        CallShrWandsBag.WandListWf Ω' (ws.map trW) bag'.relays := by
      intro ws hws_mem hw; induction ws with
      | nil => trivial
      | cons w ws ih =>
        have hwm := hws_mem w (.head _)
        refine ⟨hw.1,
          fun p hp w' hw' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact hw.2.1 p hp w₀ hw₀,
          fun p hp => ⟨fun q' hq' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hw.2.2.1 p hp).1 q hq,
            fun w' hw' q' hq' => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_l]; exact (hw.2.2.1 p hp).2 w₀ hw₀ q hq⟩,
          fun q' hq' hnc' => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hnc'; rw [htrP_aid]; exact hw.2.2.2.1 q hq hnc',
          fun q' hq' hqc' => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'; rw [htrP_c] at hqc'; rw [htrP_l]
            obtain ⟨hor, haid⟩ := hw.2.2.2.2.1 q hq hqc'
            refine ⟨?_, fun w' hw' pr hpr_in hnc_pr hpr => by obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'; exact haid w₀ hw₀ pr hpr_in hnc_pr hpr⟩
            rcases hor with ⟨B₀, hB₀, hid, sn₀, hsn₀⟩ | ⟨r, hr, hr1⟩
            · by_cases hql : q.ℓ_in = ℓ
              · cases r_opt with
                | none => exact absurd hql ((hr_prop w hwm).2 q hq hqc')
                | some r => exact Or.inr ⟨r, .head _, hr_prop.1.trans hql.symm⟩
              · obtain ⟨B', hB', hid', sn', hsn'⟩ := hmap_shr hB₀ hsn₀ hql
                exact Or.inl ⟨B', hB', hid'.trans hid, sn', hsn'⟩
            · exact Or.inr ⟨r, by cases r_opt with | none => exact hr | some _ => exact .tail _ hr, hr1⟩,
          hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
          fun p hp hnc => by
            rcases hw.2.2.2.2.2.2.2.1 p hp hnc with ⟨B₀, hB₀, hid, sn₀, hsn₀⟩ | ⟨r, hr, hr1, hr2⟩
            · by_cases hpl : p.1 = ℓ
              · cases r_opt with
                | none => exact absurd hpl ((hr_prop w hwm).1 p hp hnc)
                | some r => exact Or.inr ⟨r, .head _, hr_prop.1.trans hpl.symm, (hr_prop.2.2 w hwm p hp hnc hpl).symm⟩
              · obtain ⟨B', hB', hid', sn', hsn'⟩ := hmap_shr hB₀ hsn₀ hpl
                exact Or.inl ⟨B', hB', hid'.trans hid, sn', hsn'⟩
            · exact Or.inr ⟨r, by cases r_opt with | none => exact hr | some _ => exact .tail _ hr, hr1, hr2⟩,
          ih (fun z hz => hws_mem z (.tail _ hz)) hw.2.2.2.2.2.2.2.2⟩
    exact haux bag.wands (fun _ h => h) hf.2.2.2
  have hrel_nd : (bag'.relays.map (·.ℓ_root)).Nodup := by
    cases r_opt with
    | none => exact hf.2.1.1
    | some r =>
      dsimp only [bag', cs_callShrWandsBag_spliceAbsEntry]
      rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨r₀, hr₀, heq⟩ := List.mem_map.mp hm; exact hℓ_not_in_rel r₀ hr₀ (heq.trans hr_prop.1), hf.2.1.1⟩
  have hrel_prop : ∀ r' ∈ bag'.relays, ¬ Ω'.containsLoan r'.ℓ_root ∧
      optQpVal r'.q_ret + bag'.cancelledFracSym r'.ℓ_root = r'.q_tot.val := fun r' hr' => by
    rw [cs_callShrWandsBag_spliceAbsEntry_cancelled]
    cases r_opt with
    | none =>
      obtain ⟨hno, hsum⟩ := hf.2.1.2 r' hr'; exact ⟨fun hc => hno (hloans_sub _ hc), hsum⟩
    | some r =>
      rcases List.mem_cons.mp hr' with rfl | hr_tl
      · exact ⟨hr_prop.1.symm ▸ hno_loan' r rfl, hr_prop.2.1⟩
      · obtain ⟨hno, hsum⟩ := hf.2.1.2 r' hr_tl; exact ⟨fun hc => hno (hloans_sub _ hc), hsum⟩
  refine ⟨?_, ⟨hrel_nd, hrel_prop⟩, fun B' hB' => ?_, hwl'⟩
  · intro w' hw' p' hp' hnc'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have hnc : p.isCancelled = false := by
      cases hc : p.isCancelled
      · rfl
      · have : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).isCancelled = true := by simp [hc]
        rw [this] at hnc'; cases hnc'
    obtain ⟨A₀, hA₀, hid₀, ty, hget⟩ := hf.1 w hw p hp hnc
    by_cases ha : p.aid = aid
    · have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst hA_eq
      have hne_len : p.idx ≠ pre.length := fun heq => by
        rw [hes, heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget; cases hget
      by_cases hlt : pre.length < p.idx
      · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = { p with idx := p.idx + es.length - 1 } := by
          simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_splice_hi pre es suf (.loanShr ℓ snap) (p.idx + es.length - 1) rfl rfl (by omega)]
        rw [show p.idx + es.length - 1 - es.length + 1 = p.idx by omega, ← hes]; exact hget
      · have hlt' : p.idx < pre.length := by omega
        have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
          simp [hnc, ha, hlt]
        rw [htr]; refine ⟨A', hA'_mem, by simp [A', hAid, ha], ty, ?_⟩
        dsimp only [A']; rw [hget_splice pre es suf (.loanShr ℓ snap) p.idx rfl rfl hlt', ← hes]; exact hget
    · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
        simp [hnc, beq_false_of_ne ha]
      rw [htr]; have hA₀_ne : A₀.id ≠ aid := hid₀.symm ▸ ha
      exact ⟨A₀, List.mem_map.mpr ⟨A₀, hA₀, by simp [beq_false_of_ne hA₀_ne]⟩, hid₀, ty, hget⟩
  · rcases hsub_abs B' hB' with ⟨hB, hBne⟩ | rfl
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf.2.2.1 B' hB
      simp only [F_abs', F_abs_free', beq_false_of_ne hBne, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hnp, hl1, hl2, fun idx e he => ?_⟩
      have h0 := hloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        rw [hpark_ne B'.id idx hBne]
        refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
        have hnc : p.isCancelled = false := by
          cases hc : p.isCancelled
          · rfl
          · have : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).isCancelled = true := by simp [hc]
            rw [this] at hnc'; cases hnc'
        by_cases ha : p.aid = aid
        · exfalso; have htr_aid : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).aid = aid := by
            split <;> exact ha
          exact hBne (htr_aid.symm.trans hid')
        · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
            simp [hnc, beq_false_of_ne ha]
          rw [htr] at hid' hidx' ⊢; exact h0.1 w hw p hp hnc hid' hidx'
      | _ => exact h0
    · obtain ⟨hnp, hl1, hl2, hloop⟩ := hf.2.2.1 A hA_mem
      simp only [A', hAid, F_abs', F_abs_free', beq_self_eq_true, ↓reduceIte]
      have hnp' : ∀ f ∈ fs_pre ++ fs_es ++ fs_suf, f ≠ .parked := fun f hfm => by
        rw [List.mem_append, List.mem_append] at hfm
        rcases hfm with (h1 | h2) | h3
        · exact hnp f (by rw [hAid, hf_eq]; exact List.mem_append_left _ (List.mem_append_left _ h1))
        · exact hfs_np f h2
        · exact hnp f (by rw [hAid, hf_eq]; exact List.mem_append_right _ h3)
      refine ⟨hnp', by simp [hf_p, hf_e, hf_s], by simp [hg_p, hf_e, hg_s], fun idx e he => ?_⟩
      by_cases hlt : idx < pre.length
      · have hA_get : A.entries[idx]? = some e := by
          rw [hes, ← hget_splice pre es suf (.loanShr ℓ snap) idx rfl rfl hlt]; exact he
        have hf_get : (F_abs' aid)[idx]? = (F_abs aid)[idx]? := by
          dsimp only [F_abs']; simp only [beq_self_eq_true, ↓reduceIte, hf_eq]
          exact hget_splice fs_pre fs_es fs_suf f_drop idx hf_p hf_e hlt
        have hg_get : (F_abs_free' aid)[idx]? = (F_abs_free aid)[idx]? := by
          dsimp only [F_abs_free']; simp only [beq_self_eq_true, ↓reduceIte, hg_eq]
          exact hget_splice gs_pre fs_es gs_suf f_drop idx hg_p hf_e hlt
        have h0 := hloop idx e hA_get
        cases e with
        | borrowShr ℓ_in _ =>
          dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
          simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
          rw [hf_get, hg_get, hpark_aid_lo idx hlt]
          refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by
            cases hc : p.isCancelled
            · rfl
            · have : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).isCancelled = true := by simp [hc]
              rw [this] at hnc'; cases hnc'
          have ha : p.aid = aid := by
            by_cases ha0 : p.aid = aid; exact ha0
            · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
                simp [hnc, beq_false_of_ne ha0]
              rw [htr] at hid'; exact absurd hid' ha0
          have hp_idx : p.idx = idx := by
            by_cases hltp : pre.length < p.idx
            · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = { p with idx := p.idx + es.length - 1 } := by
                simp [hnc, ha, hltp]
              rw [htr] at hidx'; dsimp only at hidx'; omega
            · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
                simp [hnc, ha, hltp]
              rw [htr] at hidx'; exact hidx'
          have hℓ_tr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).ℓ_in = p.ℓ_in := by split <;> rfl
          rw [hℓ_tr]; exact h0.1 w hw p hp hnc ha hp_idx
        | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
          dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
          simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
          rw [hf_get, hg_get]; exact h0
      · by_cases hmid : idx < pre.length + es.length
        · have hget_m := hget_splice_mid pre es suf idx rfl rfl (Nat.le_of_not_lt hlt) hmid
          rw [hget_m] at he
          obtain ⟨ℓ_in, ty_in, rfl⟩ := hes_shr e (List.mem_of_getElem? he)
          have hpk0 := hpark_aid_mid idx (Nat.le_of_not_lt hlt) hmid
          have hf_eq_m : (fs_pre ++ fs_es ++ fs_suf)[idx]? = fs_es[idx - pre.length]? :=
            hget_splice_mid fs_pre fs_es fs_suf idx hf_p hf_e (Nat.le_of_not_lt hlt) hmid
          have hg_eq_m : (gs_pre ++ fs_es ++ gs_suf)[idx]? = fs_es[idx - pre.length]? :=
            hget_splice_mid gs_pre fs_es gs_suf idx hg_p hf_e (Nat.le_of_not_lt hlt) hmid
          rw [hpk0, hf_eq_m, hg_eq_m]
          refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, Or.inl ⟨rfl, rfl⟩⟩
          exfalso
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
          have hnc : p.isCancelled = false := by
            cases hc : p.isCancelled
            · rfl
            · have : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).isCancelled = true := by simp [hc]
              rw [this] at hnc'; cases hnc'
          by_cases ha : p.aid = aid
          · by_cases hltp : pre.length < p.idx
            · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = { p with idx := p.idx + es.length - 1 } := by
                simp [hnc, ha, hltp]
              rw [htr] at hidx'; dsimp only at hidx'; omega
            · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
                simp [hnc, ha, hltp]
              rw [htr] at hidx'; subst hidx'
              obtain ⟨A₀, hA₀, hid₀, ty₀, hget₀⟩ := hf.1 w hw p hp hnc
              have hA_eq := hua.eq_of_findAbs? hA hA₀ (hid₀.trans ha); subst hA_eq
              have hne_pre : p.idx ≠ pre.length := fun hp_eq => by
                rw [hes, hp_eq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hget₀; cases hget₀
              omega
          · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
              simp [hnc, beq_false_of_ne ha]
            rw [htr] at hid'; exact ha hid'
        · have hge : pre.length + es.length ≤ idx := Nat.le_of_not_lt hmid
          let idx₀ := idx - es.length + 1
          have hA_get : A.entries[idx₀]? = some e := by
            rw [hes, ← hget_splice_hi pre es suf (.loanShr ℓ snap) idx rfl rfl hge]; exact he
          have hf_get : (F_abs' aid)[idx]? = (F_abs aid)[idx₀]? := by
            dsimp only [F_abs']; simp only [beq_self_eq_true, ↓reduceIte, hf_eq]
            exact hget_splice_hi fs_pre fs_es fs_suf f_drop idx hf_p hf_e hge
          have hg_get : (F_abs_free' aid)[idx]? = (F_abs_free aid)[idx₀]? := by
            dsimp only [F_abs_free']; simp only [beq_self_eq_true, ↓reduceIte, hg_eq]
            exact hget_splice_hi gs_pre fs_es gs_suf f_drop idx hg_p hf_e hge
          have h0 := hloop idx₀ e hA_get
          cases e with
          | borrowShr ℓ_in _ =>
            dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
            simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
            rw [hf_get, hg_get, hpark_aid_hi idx hge]
            refine ⟨fun w' hw' p' hp' hnc' hid' hidx' => ?_, h0.2⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
            have hnc : p.isCancelled = false := by
              cases hc : p.isCancelled
              · rfl
              · have : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).isCancelled = true := by simp [hc]
                rw [this] at hnc'; cases hnc'
            have ha : p.aid = aid := by
              by_cases ha0 : p.aid = aid; exact ha0
              · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
                  simp [hnc, beq_false_of_ne ha0]
                rw [htr] at hid'; exact absurd hid' ha0
            have hp_idx : p.idx = idx₀ := by
              by_cases hltp : pre.length < p.idx
              · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = { p with idx := p.idx + es.length - 1 } := by
                  simp [hnc, ha, hltp]
                rw [htr] at hidx'; dsimp only at hidx'; omega
              · have htr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p) = p := by
                  simp [hnc, ha, hltp]
                rw [htr] at hidx'; subst hidx'; omega
            have hℓ_tr : (if !p.isCancelled && (p.aid == aid) && (pre.length < p.idx) then { p with idx := p.idx + es.length - 1 } else p).ℓ_in = p.ℓ_in := by split <;> rfl
            rw [hℓ_tr]; exact h0.1 w hw p hp hnc ha hp_idx
          | loanMut _ _ | borrowMut _ _ | loanShr _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
            dsimp only [F_abs', F_abs_free'] at hf_get hg_get ⊢
            simp only [beq_self_eq_true, ↓reduceIte] at hf_get hg_get ⊢
            rw [hf_get, hg_get]; exact h0

/-- Splice zero-loan `.borrowShr` entries `(es, fs_es)` back into `OwnAbsShrEntryEager` in place
    of a removed `.loanShr ℓ snap` entry (`OwnAbsShrEntryEager.extract_loanShr_split` companion). -/
theorem cs_ownAbsShrEntryEager_insert_borrowShr_splice
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : List (LLBC.Loan × Qp)) (A : RegionAbs)
    {pre es suf : List AbsProjEntry} {f_pre f_es f_suf : List AbsEntryFrac}
    (hpre : pre.length = f_pre.length) (hes_len : es.length = f_es.length)
    (hes_shr : ∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') :
    OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs { A with entries := pre ++ suf } (f_pre ++ f_suf) ∗
      InterpAbsEntriesF env L Γ Γ_symB S γt es f_es ⊢@{IProp GF}
      OwnAbsShrEntryEager env L Γ Γ_symB S γt shrReqs { A with entries := pre ++ es ++ suf }
        (f_pre ++ f_es ++ f_suf) := by
  have hes_not_loan : ∀ p ∈ es.zip f_es, p.1.isLoanShr = false := fun p hp => by
    obtain ⟨_, _, rfl⟩ := hes_shr p.1 (List.of_mem_zip hp).1; rfl
  have hzip_old : (pre ++ suf).zip (f_pre ++ f_suf) = pre.zip f_pre ++ suf.zip f_suf := List.zip_append hpre
  have hzip_new : (pre ++ es ++ suf).zip (f_pre ++ f_es ++ f_suf) =
      pre.zip f_pre ++ es.zip f_es ++ suf.zip f_suf := by
    rw [List.zip_append (by simp [hpre, hes_len]), List.zip_append hpre]
  have hf_l : ((pre ++ es ++ suf).zip (f_pre ++ f_es ++ f_suf)).filter (fun p => p.1.isLoanShr) =
      ((pre ++ suf).zip (f_pre ++ f_suf)).filter (fun p => p.1.isLoanShr) := by
    rw [hzip_new, hzip_old, List.filter_append, List.filter_append, List.filter_append]
    have h0 : (es.zip f_es).filter (fun p => p.1.isLoanShr) = [] := by
      induction es.zip f_es with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, hes_not_loan x (.head _), Bool.false_eq_true, ↓reduceIte]
        exact ih fun z hz => hes_not_loan z (.tail _ hz)
    rw [h0, List.append_nil]
  have hf_nl : (((pre ++ es ++ suf).zip (f_pre ++ f_es ++ f_suf)).filter (fun p => !p.1.isLoanShr)).Perm
      ((((pre ++ suf).zip (f_pre ++ f_suf)).filter (fun p => !p.1.isLoanShr)) ++ es.zip f_es) := by
    rw [hzip_new, hzip_old, List.filter_append, List.filter_append, List.filter_append]
    have h1 : (es.zip f_es).filter (fun p => !p.1.isLoanShr) = es.zip f_es := by
      induction es.zip f_es with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, hes_not_loan x (.head _), Bool.not_false, ↓reduceIte]
        exact congrArg (x :: ·) (ih fun z hz => hes_not_loan z (.tail _ hz))
    rw [h1]
    exact List.perm_append_right_assoc _ _ _ |>.symm.trans
      (List.Perm.append (List.perm_append_comm) .rfl) |>.trans
      (List.perm_append_assoc _ _ _)
  unfold OwnAbsShrEntryEager InterpAbsEntriesF
  iintro ⟨⟨%_, Hl, Hnl⟩, ⟨%_, Hes⟩⟩
  isplitr; · ipureintro; simp [hpre, hes_len, ‹_›]
  isplitl [Hl]; · rw [hf_l]; iexact Hl
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hf_nl).2
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  iframe Hnl Hes

private theorem cs_valToAbsEntries?_borrowShr_mem :
    ∀ (snap : SymVal) {es : List AbsProjEntry} {ℓ : LLBC.Loan} {ty : SymTy},
      valToAbsEntries? snap = some es → .borrowShr ℓ ty ∈ es → symValContainsBorrowShrTy ℓ ty snap := by
  intro snap; induction snap using SymVal.ind with
  | borrowShr ℓ₀ ty₀ =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?, Option.some.injEq] at hv; subst hv
    cases List.mem_singleton.mp hm; exact .borrowShr
  | box inner ih =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv; exact .box (ih hv hm)
  | symB _ _ =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv; split at hv <;> cases hv
    · cases hm
    · cases List.mem_singleton.mp hm
  | tuple fs ih =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv
    have haux : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ {es₀ : List AbsProjEntry}, valToAbsEntries? g = some es₀ → .borrowShr ℓ ty ∈ es₀ → symValContainsBorrowShrTy ℓ ty g) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → .borrowShr ℓ ty ∈ es₀ → ∃ g ∈ gs, symValContainsBorrowShrTy ℓ ty g := by
      intro gs hgs; induction gs with
      | nil => intro _ hv' hm'; simp [valListToAbsEntries?] at hv'; subst hv'; cases hm'
      | cons g gs' ihg =>
        intro es₀ hv' hm'; simp only [valListToAbsEntries?, bind, Option.bind] at hv'
        cases h1 : valToAbsEntries? g with | none => rw [h1] at hv'; cases hv' | some e₁ =>
          rw [h1] at hv'; dsimp only at hv'
          cases h2 : valListToAbsEntries? gs' with | none => rw [h2] at hv'; cases hv' | some e₂ =>
            rw [h2] at hv'; injection hv' with heq; subst heq
            rcases List.mem_append.mp hm' with h1' | h2'
            · exact ⟨g, .head _, hgs g (.head _) h1 h1'⟩
            · obtain ⟨g', hg', hc'⟩ := ihg (fun z hz => hgs z (.tail _ hz)) h2 h2'; exact ⟨g', .tail _ hg', hc'⟩
    obtain ⟨f, hf, hcf⟩ := haux fs (fun g hg => ih g hg) hv hm; exact .tuple hf hcf
  | variant _ _ _ fs ih =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv
    have haux : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ {es₀ : List AbsProjEntry}, valToAbsEntries? g = some es₀ → .borrowShr ℓ ty ∈ es₀ → symValContainsBorrowShrTy ℓ ty g) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → .borrowShr ℓ ty ∈ es₀ → ∃ g ∈ gs, symValContainsBorrowShrTy ℓ ty g := by
      intro gs hgs; induction gs with
      | nil => intro _ hv' hm'; simp [valListToAbsEntries?] at hv'; subst hv'; cases hm'
      | cons g gs' ihg =>
        intro es₀ hv' hm'; simp only [valListToAbsEntries?, bind, Option.bind] at hv'
        cases h1 : valToAbsEntries? g with | none => rw [h1] at hv'; cases hv' | some e₁ =>
          rw [h1] at hv'; dsimp only at hv'
          cases h2 : valListToAbsEntries? gs' with | none => rw [h2] at hv'; cases hv' | some e₂ =>
            rw [h2] at hv'; injection hv' with heq; subst heq
            rcases List.mem_append.mp hm' with h1' | h2'
            · exact ⟨g, .head _, hgs g (.head _) h1 h1'⟩
            · obtain ⟨g', hg', hc'⟩ := ihg (fun z hz => hgs z (.tail _ hz)) h2 h2'; exact ⟨g', .tail _ hg', hc'⟩
    obtain ⟨f, hf, hcf⟩ := haux fs (fun g hg => ih g hg) hv hm; exact .variant hf hcf
  | array _ fs ih =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv
    have haux : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ {es₀ : List AbsProjEntry}, valToAbsEntries? g = some es₀ → .borrowShr ℓ ty ∈ es₀ → symValContainsBorrowShrTy ℓ ty g) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → .borrowShr ℓ ty ∈ es₀ → ∃ g ∈ gs, symValContainsBorrowShrTy ℓ ty g := by
      intro gs hgs; induction gs with
      | nil => intro _ hv' hm'; simp [valListToAbsEntries?] at hv'; subst hv'; cases hm'
      | cons g gs' ihg =>
        intro es₀ hv' hm'; simp only [valListToAbsEntries?, bind, Option.bind] at hv'
        cases h1 : valToAbsEntries? g with | none => rw [h1] at hv'; cases hv' | some e₁ =>
          rw [h1] at hv'; dsimp only at hv'
          cases h2 : valListToAbsEntries? gs' with | none => rw [h2] at hv'; cases hv' | some e₂ =>
            rw [h2] at hv'; injection hv' with heq; subst heq
            rcases List.mem_append.mp hm' with h1' | h2'
            · exact ⟨g, .head _, hgs g (.head _) h1 h1'⟩
            · obtain ⟨g', hg', hc'⟩ := ihg (fun z hz => hgs z (.tail _ hz)) h2 h2'; exact ⟨g', .tail _ hg', hc'⟩
    obtain ⟨f, hf, hcf⟩ := haux fs (fun g hg => ih g hg) hv hm; exact .array hf hcf
  | slice _ fs ih =>
    intro es ℓ ty hv hm; simp only [valToAbsEntries?] at hv
    have haux : ∀ (gs : List SymVal),
        (∀ g ∈ gs, ∀ {es₀ : List AbsProjEntry}, valToAbsEntries? g = some es₀ → .borrowShr ℓ ty ∈ es₀ → symValContainsBorrowShrTy ℓ ty g) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → .borrowShr ℓ ty ∈ es₀ → ∃ g ∈ gs, symValContainsBorrowShrTy ℓ ty g := by
      intro gs hgs; induction gs with
      | nil => intro _ hv' hm'; simp [valListToAbsEntries?] at hv'; subst hv'; cases hm'
      | cons g gs' ihg =>
        intro es₀ hv' hm'; simp only [valListToAbsEntries?, bind, Option.bind] at hv'
        cases h1 : valToAbsEntries? g with | none => rw [h1] at hv'; cases hv' | some e₁ =>
          rw [h1] at hv'; dsimp only at hv'
          cases h2 : valListToAbsEntries? gs' with | none => rw [h2] at hv'; cases hv' | some e₂ =>
            rw [h2] at hv'; injection hv' with heq; subst heq
            rcases List.mem_append.mp hm' with h1' | h2'
            · exact ⟨g, .head _, hgs g (.head _) h1 h1'⟩
            · obtain ⟨g', hg', hc'⟩ := ihg (fun z hz => hgs z (.tail _ hz)) h2 h2'; exact ⟨g', .tail _ hg', hc'⟩
    obtain ⟨f, hf, hcf⟩ := haux fs (fun g hg => ih g hg) hv hm; exact .slice hf hcf
  | borrowRes _ _ => intro _ _ _ hv _; simp [valToAbsEntries?] at hv
  | _ => intro _ _ _ hv hm; simp [valToAbsEntries?] at hv; subst hv; cases hm

theorem cs_replaceAbsHole_eq_updateAbsEntries
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre es suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A) (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hval : valToAbsEntries? snap = some es) :
    (SymLoanTarget.absHole aid pre.length .hole).replaceWithVal? Ω snap =
      some (Ω.updateAbsEntries aid (pre ++ es ++ suf)) := by
  simp only [SymLoanTarget.replaceWithVal?, hA, hes]
  have hidx : (pre ++ [.loanShr ℓ snap] ++ suf)[pre.length]? = some (.loanShr ℓ snap) := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rw [hidx]; dsimp only [AbsProjEntry.replaceLoanWith?]; rw [hval]; dsimp only
  have htake : (pre ++ [.loanShr ℓ snap] ++ suf).take pre.length = pre := by
    rw [List.append_assoc, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (pre ++ [.loanShr ℓ snap] ++ suf).drop (pre.length + 1) = suf := by
    rw [List.append_assoc, List.drop_append_eq_append_drop,
      List.drop_of_length_le (Nat.le_of_lt (Nat.lt_succ_self _)), List.nil_append]
    have hd : pre.length + 1 - pre.length = 1 := by omega
    rw [hd]; rfl
  rw [htake, hdrop]; rfl

/-- Unified `#2` (`absHole`) 20-conjunct `CharonStateInterpBody` splice transport replacing
    `.loanShr ℓ snap` in `A.entries = pre ++ [.loanShr ℓ snap] ++ suf` with zero-loan `.borrowShr`
    entries `es`, supporting both `canEnd = false` (`es = []`, 3-way `extShrRetired` / `relays` /
    `cancelledFracSym` retirement) and `canEnd = true` (`AbsShrSidecar` 0-step unshare). -/
theorem cs_absHole_splice_state
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec)
    {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
    {pre es suf : List AbsProjEntry}
    (hA : Ω.findAbs? aid = some A)
    (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (hes_shr : ∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty')
    (hnoSymB : ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
      e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false)
    (hval_eq : valToAbsEntries? snap = some es)
    (hsnap_nol : snap.hasLoans = false) (hsnap_nom : snap.hasMutBorrow = false)
    (extPin : CharonExtPinHook T GF sc)
    (hreconcile : ∀ (fs_pre fs_suf : List AbsEntryFrac) (f_drop : AbsEntryFrac)
        (e_drop : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
        (absRem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
          wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)),
      let Ω' := Ω.updateAbsEntries aid (pre ++ es ++ suf)
      wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf →
      fs_pre.length = pre.length → fs_suf.length = suf.length →
      e_drop ∈ wit.absLedger.entries →
      e_drop.ℓ_root = ℓ → e_drop.aid = aid →
      (∀ e' ∈ absRem, e'.ℓ_root ≠ ℓ) →
      (absRem.map (·.ℓ_root)).Nodup →
      (∀ e' ∈ absRem, e' ∈ wit.absLedger.entries) →
      (∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω' ℓ' → ∃ e' ∈ absRem, e'.ℓ_root = ℓ') →
      InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (.loanShr ℓ snap) f_drop -∗
      e_drop.retTok -∗
      ([∗list] x ∈ absRem, x.retTok) -∗
      wit.callShrBag.inv -∗
      wit.ledger.inv -∗
      CharonExtRetInv wit.callShrBag.relays wit.extShrRetired wit.ectx -∗
      NaPool γt (↑unsyncN) -∗
      |={⊤}=> ∃ (fs_es : List AbsEntryFrac)
          (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω'
            wit.F_loc wit.F_anon (fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id) wit.complSyms)
          (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω'
            wit.F_loc wit.F_anon (fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id)
            wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)
          (r_opt : Option (CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt))
          (extRet' : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
        ⌜fs_es.length = es.length ∧ (∀ f ∈ fs_es, f ≠ .parked) ∧
          (match r_opt with
            | none => ∀ w ∈ wit.callShrBag.wands,
                (∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∧
                (∀ q ∈ w.parkedIn, q.isCancelled = true → q.ℓ_in ≠ ℓ)
            | some r => r.ℓ_root = ℓ ∧ optQpVal r.q_ret + wit.callShrBag.cancelledFracSym ℓ = r.q_tot.val ∧
                (∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r.q_tot = p.2)) ∧
          (∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
          (∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
          wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) ∧
          (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
            e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin) ∧
          extPin Ω' wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
            (fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id)
            wit.shrReqs extRet'⌝ ∗
        InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt es fs_es ∗
        ledger'.inv ∗ absLedger'.inv ∗
        (cs_callShrWandsBag_spliceAbsEntry wit.callShrBag aid pre.length es.length r_opt).inv ∗
        CharonExtRetInv (cs_callShrWandsBag_spliceAbsEntry wit.callShrBag aid pre.length es.length r_opt).relays extRet' wit.ectx ∗
        NaPool γt (↑unsyncN)) :
    let Ω' := Ω.updateAbsEntries aid (pre ++ es ++ suf)
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin -∗
    NaPool γt (↑unsyncN) -∗
    |={⊤}=> (NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_exec extPin) := by
  intro Ω'
  iintro Hbody Hpool
  irevert Hbody
  unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, _, hlocSide, habsSide, hsymBF, hfAbsF, _⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have huniq := hwf.partialWF.allUniqueAbs
  have hAid := os_findAbs?_id hA
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hhost : AbsHostedLoanShr Ω ℓ := ⟨A, hA_mem, snap, by rw [hes]; simp⟩
  have hupd_eq_replace := cs_replaceAbsHole_eq_updateAbsEntries hA hes hval_eq
  have hread_abs : (SymLoanTarget.absHole aid pre.length .hole).read? Ω = some (.loanShr ℓ snap) := by
    simp only [SymLoanTarget.read?, hA, hes]
    have hidx : (pre ++ [.loanShr ℓ snap] ++ suf)[pre.length]? = some (.loanShr ℓ snap) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rw [hidx]; rfl
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    StateWF.reorgOne (ReorgOne.endShrLoan (h_loan := .absHole aid pre.length .hole)
      hread_abs rfl hnoBor hnoSelf (fun _ _ => huniq) hupd_eq_replace) hwf
  obtain ⟨e_drop, he_drop_mem, he_root⟩ := wit.absLedger.covers ℓ hhost
  obtain ⟨pre_abs, post_abs, hsp_abs⟩ := List.append_of_mem he_drop_mem
  have hnd_abs : (pre_abs.map (·.ℓ_root) ++ e_drop.ℓ_root :: post_abs.map (·.ℓ_root)).Nodup := by
    have h1 := wit.absLedger.nodupRoot; rw [hsp_abs, List.map_append, List.map_cons] at h1; exact h1
  have hnd_abs' := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hnd_abs)
  let absRem := pre_abs ++ post_abs
  have hrem_ne : ∀ e' ∈ absRem, e'.ℓ_root ≠ ℓ := fun e' he' heq => by
    rw [← he_root] at heq; exact hnd_abs'.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem he')
  have hrem_cov : ∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω ℓ' → ∃ e' ∈ absRem, e'.ℓ_root = ℓ' := fun ℓ' hne' hh' => by
    obtain ⟨e', hm', rfl⟩ := wit.absLedger.covers ℓ' hh'; rw [hsp_abs, List.mem_append, List.mem_cons] at hm'
    rcases hm' with h1 | (rfl | h2)
    · exact ⟨e', List.mem_append_left _ h1, rfl⟩
    · exact absurd he_root hne'.symm
    · exact ⟨e', List.mem_append_right _ h2, rfl⟩
  irevert HabsLed; unfold AbsShrLoanLedger.inv; rw [hsp_abs]; iintro HabsLed
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ HabsLed with ⟨Habs_pre, Habs_cons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Habs_cons with ⟨He_tok, Habs_post⟩
  ihave Hrem_tok : ([∗list] x ∈ absRem, x.retTok) $$ [Habs_pre Habs_post]
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Habs_pre Habs_post
  have he_aid : e_drop.aid = aid := by
    obtain ⟨B, hB, hBid, _, hsn⟩ := e_drop.hosted
    rw [he_root] at hsn
    have h1 := hwf.partialWF.uniqueLoanDefs.1 ℓ (.abs A (.loanShr ℓ snap)) (.abs B (.loanShr ℓ _))
      (by simp [mem_allLoanDefs_iff]; exact ⟨A, hA_mem, .loanShr ℓ snap, by rw [hes]; simp, rfl⟩)
      (by simp [mem_allLoanDefs_iff]; exact ⟨B, hB, .loanShr ℓ _, hsn, rfl⟩)
    cases h1; exact hBid.symm.trans hAid
  have hlen_f : (wit.F_abs A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.1
  have hlen_g : (wit.F_abs_free A.id).length = A.entries.length := (hfAbsF.2.2.1 A hA_mem).2.2.1
  have hn_lt : pre.length < A.entries.length := by rw [hes]; simp
  let fs_pre := (wit.F_abs aid).take pre.length
  let f_drop := (wit.F_abs aid)[pre.length]'(by rw [← hAid, hlen_f]; exact hn_lt)
  let fs_suf := (wit.F_abs aid).drop (pre.length + 1)
  have hlp_f : fs_pre.length = pre.length := by simp [fs_pre]; rw [← hAid, hlen_f]; omega
  have hfs_eq : wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf := by
    have h1 := (List.take_append_drop pre.length (wit.F_abs aid)).symm
    have h2 := List.drop_eq_getElem_cons (i := pre.length) (l := wit.F_abs aid) (by rw [← hAid, hlen_f]; exact hn_lt)
    rw [h1, h2]; simp [fs_pre, f_drop, fs_suf, List.append_assoc]
  have hls_f : fs_suf.length = suf.length := by
    have h1 := congrArg List.length hfs_eq; have h2 := congrArg List.length hes
    rw [← hAid, hlen_f] at h1; simp at h1 h2; omega
  let gs_pre := (wit.F_abs_free aid).take pre.length
  let g_drop := (wit.F_abs_free aid)[pre.length]'(by rw [← hAid, hlen_g]; exact hn_lt)
  let gs_suf := (wit.F_abs_free aid).drop (pre.length + 1)
  have hlp_g : gs_pre.length = pre.length := by simp [gs_pre]; rw [← hAid, hlen_g]; omega
  have hgs_eq : wit.F_abs_free aid = gs_pre ++ [g_drop] ++ gs_suf := by
    have h1 := (List.take_append_drop pre.length (wit.F_abs_free aid)).symm
    have h2 := List.drop_eq_getElem_cons (i := pre.length) (l := wit.F_abs_free aid) (by rw [← hAid, hlen_g]; exact hn_lt)
    rw [h1, h2]; simp [gs_pre, g_drop, gs_suf, List.append_assoc]
  have hls_g : gs_suf.length = suf.length := by
    have h1 := congrArg List.length hgs_eq; have h2 := congrArg List.length hes
    rw [← hAid, hlen_g] at h1; simp at h1 h2; omega
  have hfg_drop : g_drop = f_drop := by
    have hget_A : A.entries[pre.length]? = some (.loanShr ℓ snap) := by
      rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have h0 := (hfAbsF.2.2.1 A hA_mem).2.2.2 pre.length (.loanShr ℓ snap) hget_A
    dsimp only at h0; rw [hAid] at h0
    rw [List.getElem?_eq_getElem (by rw [← hAid, hlen_g]; exact hn_lt),
        List.getElem?_eq_getElem (by rw [← hAid, hlen_f]; exact hn_lt), Option.some.injEq] at h0
    exact h0
  let A' : RegionAbs := { A with entries := pre ++ es ++ suf }
  have hupd_eq : Ω' = Ω.updateAbs aid (fun _ => A') := by
    dsimp only [Ω', SymState.updateAbsEntries, SymState.updateAbs]; congr 1
    refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = aid
    · have hBA := huniq.eq_of_findAbs? hA hB hid; simp [beq_iff_eq.mpr hid, hBA, A']
    · simp [beq_false_of_ne hid]
  have hA'_mem : A' ∈ Ω'.abs := by rw [hupd_eq]; exact List.mem_map.mpr ⟨A, hA_mem, by simp [hAid, A']⟩
  obtain ⟨pre_a, suf_a, hsp_a⟩ := List.append_of_mem hA_mem
  have hne_pre_suf : ∀ B ∈ pre_a ++ suf_a, B.id ≠ aid := fun B hB hid => by
    have hcnt : (pre_a ++ A :: suf_a).countP (fun X => X.id == aid) = 1 := hsp_a ▸ hwf.partialWF.allUniqueAbs
    rw [List.countP_append, List.countP_cons, beq_iff_eq.mpr hAid] at hcnt
    have hc_ps : (pre_a ++ suf_a).countP (fun X => X.id == aid) = 0 := by rw [List.countP_append]; simp only [↓reduceIte] at hcnt; omega
    have hpos := List.countP_pos_iff.mpr ⟨B, hB, beq_iff_eq.mpr hid⟩; omega
  have hupd_abs : Ω'.abs = pre_a ++ A' :: suf_a := by
    rw [hupd_eq]; dsimp only [SymState.updateAbs]; rw [hsp_a, List.map_append, List.map_cons]
    have hm1 : pre_a.map (fun B => if B.id == aid then A' else B) = pre_a :=
      (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_pre_suf B (List.mem_append_left _ hB))])).trans (List.map_id pre_a)
    have hm2 : suf_a.map (fun B => if B.id == aid then A' else B) = suf_a :=
      (List.map_congr_left (fun B hB => by simp [beq_false_of_ne (hne_pre_suf B (List.mem_append_right _ hB))])).trans (List.map_id suf_a)
    rw [hm1, hm2, hAid, beq_self_eq_true]; rfl
  icases HshrDag with ⟨%⟨hnd_shr, hmem_shr, hfr_shr⟩, HshrList⟩
  irevert HshrList; rw [hsp_a]; iintro HshrList
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ HshrList with ⟨Hshr_pre, Hshr_cons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hshr_cons with ⟨HA_shr, Hshr_suf⟩
  irevert HA_shr; rw [hAid]; iintro HA_shr
  icases (OwnAbsShrEntryEager.extract_loanShr_split sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
      (wit.shrReqs aid) A (wit.F_abs_free aid) hes hgs_eq hlp_g.symm) $$ HA_shr with ⟨Hdrop_f, HA'_shr⟩
  rw [hfg_drop] at Hdrop_f
  have hΓ_free_eq : ∀ σ, wit.Γ_symB_free.get? σ = wit.Γ_symB.get? σ := fun σ =>
    (hsymBF.2.2 σ).1 fun s hs => by rw [hsymBF.1] at hs; cases hs
  ihave Hdrop := (InterpAbsEntryF_congr_ctx sc.env γt f_drop (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ _ => hΓ_free_eq σ) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ => rfl)).1 $$ Hdrop_f
  have hsub_abs : ∀ B ∈ Ω'.abs, B ∈ Ω.abs ∨ (B = A' ∧ A ∈ Ω.abs) := fun B hB => by
    rw [hupd_eq] at hB; simp only [SymState.updateAbs, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩; by_cases hid : C.id = aid | true => simp [hid, hA_mem, A'] | false => simp [beq_false_of_ne hid, hC]
  have hes_nol : ∀ e ∈ es, (∀ ℓ' sn', e ≠ .loanShr ℓ' sn') := fun e he ℓ' sn' h => by obtain ⟨_, _, rfl⟩ := hes_shr e he; cases h
  have hes_nom : ∀ e ∈ es, (∀ ℓ' v', e ≠ .borrowMut ℓ' v') := fun e he ℓ' v' h => by obtain ⟨_, _, rfl⟩ := hes_shr e he; cases h
  have hes_nolm : ∀ e ∈ es, (∀ ℓ' ty', e ≠ .loanMut ℓ' ty') := fun e he ℓ' ty' h => by obtain ⟨_, _, rfl⟩ := hes_shr e he; cases h
  have hcov' : ∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω' ℓ' → ∃ e' ∈ absRem, e'.ℓ_root = ℓ' := fun ℓ' hne ⟨B, hB, sn, hs⟩ => by
    apply hrem_cov ℓ' hne
    rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
    · exact ⟨B, hB0, sn, hs⟩
    · dsimp only [A'] at hs; rw [List.mem_append, List.mem_append] at hs
      rcases hs with (h1 | h2) | h3
      · exact ⟨A, hA0, sn, by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1)⟩
      · exact absurd rfl (hes_nol _ h2 ℓ' sn)
      · exact ⟨A, hA0, sn, by rw [hes]; exact List.mem_append_right _ h3⟩
  have hrem_nd : (absRem.map (·.ℓ_root)).Nodup := by
    dsimp only [absRem]; rw [List.map_append]; exact hnd_abs'.2
  have hrem_mem : ∀ e' ∈ absRem, e' ∈ wit.absLedger.entries := fun e' he' => by
    rw [hsp_abs]; exact (List.mem_append.mp he').elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (.tail _ h))
  imod (hreconcile fs_pre fs_suf f_drop e_drop absRem hfs_eq hlp_f hls_f he_drop_mem he_root he_aid hrem_ne hrem_nd hrem_mem hcov') $$
      Hdrop He_tok Hrem_tok Hbag Hled Hret Hpool with
    ⟨%fs_es, %ledger', %absLedger', %r_opt, %extRet', %⟨hf_e, hfs_np, hr_prop, hqret', hsn_led, hlocSide', habs_cov, hext_pin'⟩,
      Hes_f, Hled', HabsLed', Hbag', Hret', Hpool'⟩
  let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id
  let F_abs_free' : AbsId → List AbsEntryFrac := fun id => if id == aid then gs_pre ++ fs_es ++ gs_suf else wit.F_abs_free id
  have hΓ_symB_back : ∀ σ, wit.Γ_symB.get? σ = wit.Γ_symB_free.get? σ := fun σ => (hΓ_free_eq σ).symm
  ihave Hes_f_free := (InterpAbsEntriesF_congr_ctx sc.env γt es fs_es (fun _ _ => rfl) (fun _ _ => rfl)
    (fun σ _ => hΓ_symB_back σ) (fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (fun _ _ => rfl)).1 $$ Hes_f
  ihave HA'_shr_spliced := cs_ownAbsShrEntryEager_insert_borrowShr_splice sc.env wit.L wit.Γ wit.Γ_symB_free wit.S γt
    (wit.shrReqs aid) A (pre := pre) (es := es) (suf := suf) (f_pre := gs_pre) (f_es := fs_es) (f_suf := gs_suf)
    hlp_g.symm hf_e.symm hes_shr $$ [HA'_shr Hes_f_free]
  · iframe HA'_shr Hes_f_free
  have habs_sub_gen : ∀ B ∈ Ω'.abs, ∀ e ∈ B.entries, (∃ ℓ₀ ty₀, e = .borrowShr ℓ₀ ty₀) ∨ ∃ B₀ ∈ Ω.abs, e ∈ B₀.entries := fun B hB e he => by
    rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
    · exact Or.inr ⟨B, hB0, he⟩
    · dsimp only [A'] at he; rw [List.mem_append, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact Or.inr ⟨A, hA0, by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1)⟩
      · exact Or.inl (hes_shr e h2)
      · exact Or.inr ⟨A, hA0, by rw [hes]; exact List.mem_append_right _ h3⟩
  have hsb_sub : ∀ σ, Ω'.containsSymB σ → Ω.containsSymB σ := fun σ hc => by
    rcases hc with h1 | h2 | ⟨B, hB, ha⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
      rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
      · simp [AbsProjEntry.containsSymB] at hce
      · exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩)
  have hsyms_sub : ∀ s ∈ Ω'.allSyms, s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with h1 | h2 | ⟨B, hB, ha⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
      rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
      · simp [AbsProjEntry.containsSym] at hce
      · exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩)
  have hloans_sub : ∀ ℓ₀ ∈ Ω'.allLoans, ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hℓ₀ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ₀ ⊢
    rcases hℓ₀ with h | h | h | ⟨B, hB, hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
      rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
      · simp [AbsProjEntry.containsLoan] at hce
      · exact Or.inr (Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
  have hno_loan' : ∀ r₀, r_opt = some r₀ → ¬ Ω'.containsLoan ℓ := fun _ _ hcl => by
    have hdef : Ω.allLoanDefs.count ℓ ≤ 1 := (uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
    rw [count_allLoanDefs_eq] at hdef
    have hpos_old : 1 ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
      have hm : ℓ ∈ shrLoansInAbs A := by
        simp only [shrLoansInAbs, List.mem_flatMap]; exact ⟨.loanShr ℓ snap, by rw [hes]; simp, by simp [shrLoansInAbsEntry]⟩
      rw [hsp_a]; simp [List.flatMap_append, List.flatMap_cons, List.count_append, List.count_pos_iff.mpr hm]; omega
    have hloc_eq : Ω'.locals = Ω.locals := rfl
    have han_eq : Ω'.anons = Ω.anons := rfl
    have hstat_eq : Ω'.staticLoans = Ω.staticLoans := rfl
    have hmut_abs_eq : (Ω'.abs.flatMap mutLoansInAbs).count ℓ = (Ω.abs.flatMap mutLoansInAbs).count ℓ := by
      have hme : mutLoansInAbs A' = mutLoansInAbs A := by
        have hnil : es.flatMap mutLoansInAbsEntry = [] := by
          suffices h : ∀ gs : List AbsProjEntry, (∀ e ∈ gs, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
              gs.flatMap mutLoansInAbsEntry = [] from h es hes_shr
          intro gs hgs; induction gs with
          | nil => rfl
          | cons e gs ih =>
            obtain ⟨_, _, rfl⟩ := hgs e (.head _)
            simp [mutLoansInAbsEntry, ih (fun z hz => hgs z (.tail _ hz))]
        simp only [mutLoansInAbs, A', hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, mutLoansInAbsEntry, hnil]; simp
      rw [hupd_abs, hsp_a]; simp [List.flatMap_append, List.flatMap_cons, hme]
    have hshr_abs_lt : (Ω'.abs.flatMap shrLoansInAbs).count ℓ + 1 ≤ (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
      have hse : (shrLoansInAbs A').count ℓ + 1 = (shrLoansInAbs A).count ℓ := by
        have hnil : es.flatMap shrLoansInAbsEntry = [] := by
          suffices h : ∀ gs : List AbsProjEntry, (∀ e ∈ gs, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
              gs.flatMap shrLoansInAbsEntry = [] from h es hes_shr
          intro gs hgs; induction gs with
          | nil => rfl
          | cons e gs ih =>
            obtain ⟨_, _, rfl⟩ := hgs e (.head _)
            simp [shrLoansInAbsEntry, ih (fun z hz => hgs z (.tail _ hz))]
        simp only [shrLoansInAbs, A', hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, shrLoansInAbsEntry, hnil]
        simp [List.count_append]; omega
      rw [hupd_abs, hsp_a]; simp only [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    have hpos_new : 1 ≤ Ω'.allLoanDefs.count ℓ := by
      rw [count_allLoanDefs_eq]
      rcases hcl with ⟨x, vx, hx, hc⟩ | ⟨u, vu, hu, hc⟩ | hst | ⟨B, hB, hc⟩
      · simp only [SymVal.containsLoan, Bool.or_eq_true] at hc
        have hloc_mem : ℓ ∈ (LocalSlot.live vx).shrLoans ++ (LocalSlot.live vx).mutLoans := by
          rcases hc with h1 | h2
          · exact List.mem_append_left _ ((mem_shrLoansInVal_iff ℓ vx).mpr h1)
          · exact List.mem_append_right _ ((mem_mutLoansInVal_iff ℓ vx).mpr h2)
        rcases List.mem_append.mp hloc_mem with hs | hm
        · have : ℓ ∈ Ω'.locals.toList.flatMap (fun p => p.2.shrLoans) :=
            List.mem_flatMap.mpr ⟨(x, .live vx), (Ω'.getLocal?_eq_some_iff_mem_toList x (.live vx)).mp hx, hs⟩
          have := List.count_pos_iff.mpr this; omega
        · have : ℓ ∈ Ω'.locals.toList.flatMap (fun p => p.2.mutLoans) :=
            List.mem_flatMap.mpr ⟨(x, .live vx), (Ω'.getLocal?_eq_some_iff_mem_toList x (.live vx)).mp hx, hm⟩
          have := List.count_pos_iff.mpr this; omega
      · simp only [SymVal.containsLoan, Bool.or_eq_true] at hc
        rcases hc with h1 | h2
        · have : ℓ ∈ Ω'.anons.toList.flatMap (fun p => shrLoansInVal p.2) :=
            List.mem_flatMap.mpr ⟨(u, vu), (Ω'.getAnon?_eq_some_iff_mem_toList u vu).mp hu, (mem_shrLoansInVal_iff ℓ vu).mpr h1⟩
          have := List.count_pos_iff.mpr this; omega
        · have : ℓ ∈ Ω'.anons.toList.flatMap (fun p => mutLoansInVal p.2) :=
            List.mem_flatMap.mpr ⟨(u, vu), (Ω'.getAnon?_eq_some_iff_mem_toList u vu).mp hu, (mem_mutLoansInVal_iff ℓ vu).mpr h2⟩
          have := List.count_pos_iff.mpr this; omega
      · rw [hst]; simp; omega
      · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        have hce' : ℓ ∈ shrLoansInAbsEntry e ∨ ℓ ∈ mutLoansInAbsEntry e := by
          cases e with
          | loanShr ℓ' sn' =>
            simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at hce
            rcases hce with (rfl | h1) | h2
            · exact Or.inl (by simp [shrLoansInAbsEntry])
            · exact Or.inl (by simp [shrLoansInAbsEntry, (mem_shrLoansInVal_iff ℓ sn').mpr h1])
            · exact Or.inr (by simp [mutLoansInAbsEntry, (mem_mutLoansInVal_iff ℓ sn').mpr h2])
          | loanMut ℓ' ty' =>
            simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hce; subst hce
            exact Or.inr (by simp [mutLoansInAbsEntry])
          | borrowMut _ v' =>
            simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_eq_true] at hce
            rcases hce with h1 | h2
            · exact Or.inl (by simp [shrLoansInAbsEntry, (mem_shrLoansInVal_iff ℓ v').mpr h1])
            · exact Or.inr (by simp [mutLoansInAbsEntry, (mem_mutLoansInVal_iff ℓ v').mpr h2])
          | _ => simp [AbsProjEntry.containsLoan] at hce
        rcases hce' with h1 | h2
        · have : ℓ ∈ Ω'.abs.flatMap shrLoansInAbs :=
            List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨e, he, h1⟩⟩
          have := List.count_pos_iff.mpr this; omega
        · have : ℓ ∈ Ω'.abs.flatMap mutLoansInAbs :=
            List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨e, he, h2⟩⟩
          have := List.count_pos_iff.mpr this; omega
    rw [count_allLoanDefs_eq] at hpos_new; omega
  have habs_shr : ∀ ℓ' aid₀ idx₀ C₀ sn₀, ℓ' ≠ ℓ →
      findLoanShr? Ω ℓ' = some (.absHole aid₀ idx₀ C₀) →
      (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ' sn₀) →
      ∃ t', findLoanShr? Ω' ℓ' = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? Ω' = some (.loanShr ℓ' sn₀) := fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => by
    refine os_findLoanShr?_abs_preserve rfl rfl hwf'.partialWF.allUniqueAbs hwf'.partialWF.uniqueLoanDefs hf0 ?_
    simp only [SymReadTarget.read?] at hr0
    cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hr0 <;> try contradiction
    rename_i A₀; cases hent : A₀.entries[idx₀]? <;> simp only [hent] at hr0 <;> try contradiction
    rename_i e₀; simp only [Option.bind_eq_some_iff] at hr0; rcases hr0 with ⟨v₀, hv₀, hex₀⟩
    have hA₀_mem := List.mem_of_find?_eq_some hfa
    by_cases ha : A₀.id = aid
    · have hA_eq := huniq.eq_of_findAbs? hA hA₀_mem ha; subst hA_eq
      have hne_len : idx₀ ≠ pre.length := fun heq => by
        subst heq; have he_eq : e₀ = .loanShr ℓ snap := by
          rw [hes, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hent
          cases hent; rfl
        subst he_eq; simp only [AbsProjEntry.val?, Option.some.injEq] at hv₀; subst hv₀
        cases C₀ with
        | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanShr.injEq] at hex₀; exact hne hex₀.1.symm
        | loanShr _ C' =>
          simp only [SymValCtx.extract?] at hex₀; split at hex₀ <;> try contradiction
          have hcon := SymVal.containsLoanShr_of_extract? C' snap sn₀ hex₀
          have hl := SymVal.containsLoan_of_containsLoanShr hcon
          rw [SymVal.containsLoan_false_of_hasLoans hsnap_nol] at hl; cases hl
        | _ => simp [SymValCtx.extract?] at hex₀
      by_cases hlt : idx₀ < pre.length
      · refine ⟨A', hA'_mem, idx₀, C₀, ?_⟩
        dsimp only [A']; rw [List.append_assoc, List.getElem?_append_left hlt]
        have he_pre : pre[idx₀]? = some e₀ := by
          rw [hes, List.append_assoc, List.getElem?_append_left hlt] at hent; exact hent
        rw [he_pre]; simp [hv₀, hex₀]
      · refine ⟨A', hA'_mem, idx₀ + es.length - 1, C₀, ?_⟩
        have hgt : pre.length < idx₀ := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne_len.symm
        dsimp only [A']; rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have he_suf : suf[idx₀ - 1 - pre.length]? = some e₀ := by
          rw [hes, List.append_assoc, List.getElem?_append_right (by omega)] at hent
          cases hd : idx₀ - pre.length with | zero => omega | succ d =>
            rw [hd] at hent; simp only [List.getElem?_cons_succ] at hent
            simpa [show idx₀ - 1 - pre.length = d by omega] using hent
        rw [show idx₀ + es.length - 1 - pre.length - es.length = idx₀ - 1 - pre.length by omega, he_suf]; simp [hv₀, hex₀]
    · refine ⟨A₀, ?_, idx₀, C₀, ?_⟩
      · simp only [Ω', SymState.updateAbsEntries, List.mem_map]; exact ⟨A₀, hA₀_mem, by simp [beq_false_of_ne ha]⟩
      · rw [hent]; simp [hv₀, hex₀]
  have hsub_host : ∀ ℓ_root, SymHoleHostedLoanShr Ω' ℓ_root → SymHoleHostedLoanShr Ω ℓ_root := fun ℓ' ⟨sh, sn, hr⟩ =>
    ⟨sh, sn, by cases sh <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?] using hr⟩
  have hkeep_Ω : ∀ (t : SymReadTarget) ℓ' sn₀ ℓ₀, t.isHoleTarget = true →
      t.read? Ω = some (.loanShr ℓ' sn₀) → sn₀.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ := fun t ℓ' sn₀ ℓ₀ ht hr hs heq =>
    hnoBor (heq ▸ os_readTarget_loanShr_containsBorrowShrRes_p2 ht hr hs)
  have hev_ne : ∀ {v τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      (∀ ℓ₀, v.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded_p2 rfl rfl rfl (fun ℓ₀ => ℓ₀ ≠ ℓ) habs_shr hkeep_Ω rfl
  have hext_shr : ∀ ℓ' aid₀ idx₀ C₀ sn₀, ℓ' ≠ ℓ →
      findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ' = some (.absHole aid₀ idx₀ C₀) →
      (SymReadTarget.absHole aid₀ idx₀ C₀).read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ' sn₀) →
      ∃ t', findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ' = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ' sn₀) := fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => by
    have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ' (t := .absHole aid₀ idx₀ C₀) rfl).mp hf0
    have hr1 : (SymReadTarget.absHole aid₀ idx₀ C₀).read? Ω = some (.loanShr ℓ' sn₀) := by
      rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans rfl]
    obtain ⟨t', hf', ht', hr'⟩ := habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf1 hr1
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ' ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr'⟩
  have hkeep_ext : ∀ (t : SymReadTarget) ℓ' sn₀ ℓ₀, t.isHoleTarget = true →
      t.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ' sn₀) →
      sn₀.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ := fun t ℓ' sn₀ ℓ₀ ht hr hs =>
    hkeep_Ω t ℓ' sn₀ ℓ₀ ht ((SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht).symm.trans hr) hs
  have hev_ne_sb : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      (∀ ℓ₀, v.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a :=
    os_evalSymVal_congr_loc_an_stat_guarded_p2 rfl rfl rfl (fun ℓ₀ => ℓ₀ ≠ ℓ) hext_shr hkeep_ext rfl
  have hin_ne_sb : ∀ {sn₀ v_sym τ},
      SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB sn₀ v_sym τ →
      (∀ ℓ₀, sn₀.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ) →
      SymBInnerCoherent sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB sn₀ v_sym τ :=
    fun hc hk => os_symBInnerCoherent_congr_loc_an_stat_guarded rfl rfl rfl (fun ℓ₀ => ℓ₀ ≠ ℓ) hext_shr hkeep_ext rfl _ _ _ hc hk
  have hc_ty_res : ∀ {ℓ₀ ty_b v}, symValContainsBorrowShrTy ℓ₀ ty_b v → v.containsBorrowShrRes ℓ₀ = true := by
    intro ℓ₀ ty_b v h; induction h with
    | borrowShr => simp [SymVal.containsBorrowShrRes]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowShrRes] using ih
    | tuple hmem _ ih | variant hmem _ ih | array hmem _ ih | slice hmem _ ih =>
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨_, hmem, ih⟩
  have hsub_envSym : ∀ σ τ', SymStateContainsEnvSymTy Ω' σ τ' → SymStateContainsEnvSymTy Ω σ τ' := fun σ τ' hc => by
    rcases hc with h1 | h2 | ⟨B, hB, hor⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hor with ⟨ℓ₀, v₀, he, hv⟩ | ⟨ℓ₀, sn₀, he, hv⟩
      · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
        · cases h
        · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inl ⟨ℓ₀, v₀, he₀, hv⟩⟩)
      · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
        · cases h
        · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inr ⟨ℓ₀, sn₀, he₀, hv⟩⟩)
  have hsub_envSymB : ∀ σ τ', SymStateContainsEnvSymBTy Ω' σ τ' → SymStateContainsEnvSymBTy Ω σ τ' := fun σ τ' hc => by
    rcases hc with h1 | h2 | ⟨B, hB, hor⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases hor with ⟨ℓ₀, v₀, he, hv⟩ | ⟨ℓ₀, sn₀, he, hv⟩
      · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
        · cases h
        · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inl ⟨ℓ₀, v₀, he₀, hv⟩⟩)
      · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
        · cases h
        · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inr ⟨ℓ₀, sn₀, he₀, hv⟩⟩)
  have hcs_envB : ∀ {σ τ' v}, symValContainsSymBTy σ τ' v → v.containsSymB σ = true := by
    intro σ τ' v h; induction h with
    | symB => simp [SymVal.containsSymB] | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsSymB] using ih
    | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
      simp only [SymVal.containsSymB, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨_, hm, ih⟩
  have hsb_from_env : ∀ {σ τ}, SymStateContainsEnvSymBTy Ω' σ τ → Ω'.containsSymB σ := fun hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ⟨ℓ₀, v, he, hv⟩ | ⟨ℓ₀, sn, he, hv⟩⟩
    · exact Or.inl ⟨x, v, hx, hcs_envB hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hcs_envB hv⟩)
    · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v, he, by simpa [AbsProjEntry.containsSymB] using hcs_envB hv⟩⟩)
    · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ₀ sn, he, by simpa [AbsProjEntry.containsSymB] using hcs_envB hv⟩⟩)
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := hcoh.staticSigValid
      staticLoansWf := hcoh.staticLoansWf
      symCoherent := fun σ τ' hc => hcoh.symCoherent σ τ' (hsub_envSym σ τ' hc)
      symBCoherent := fun σ τ' hc => by
        have hσ := hsb_from_env hc
        rcases hcoh.symBCoherent σ τ' (hsub_envSymB σ τ' hc) with
          ⟨e, a_l1, heq, hget, horig, hv, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hget, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hget, horig, hv, hev_ne_sb hev fun ℓ₀ hc' heq' => by
            rw [heq', (hnoSymB σ e (hsb_sub σ hσ) hget).1] at hc'; cases hc'⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hget, hsl, harr, hlen, hcast,
            hev_ne_sb hev fun ℓ₀ hc' heq' => by rw [heq', (hnoSymB σ e (hsb_sub σ hσ) hget).1] at hc'; cases hc'⟩
      symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsb_sub σ_b hΩ)
      symBInnerCoherent := fun σ_b e hΩ hg =>
        hin_ne_sb (hcoh.symBInnerCoherent σ_b e (hsb_sub σ_b hΩ) hg) fun ℓ₀ hc heq => by
          rw [heq, (hnoSymB σ_b e (hsb_sub σ_b hΩ) hg).2] at hc; cases hc
      pinCoherent := fun ℓ_root sn H a w u ⟨sh, hr⟩ hp => by
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root sn H a w u ⟨sh, hr⟩ hp
        exact ⟨τ_s, hres, a_l1, hrel, hev_ne hev fun ℓ₀ hc heq => hkeep_Ω (.symHole sh) ℓ_root sn ℓ₀ rfl hr hc heq⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hc heq hcar => by
        have hocc_Ω : ((∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
            (∃ B ∈ Ω.abs, (.borrowShr ℓ' ty_b ∈ B.entries) ∨
              (∃ ℓ₀ v, .loanShr ℓ₀ v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v) ∨
              (∃ ℓ₀ v, .borrowMut ℓ₀ v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ' ty_b v))) := by
          rcases hc with h1 | h2 | ⟨B, hB, he | ⟨ℓ₀, v, he, hv⟩ | ⟨ℓ₀, v, he, hv⟩⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · rcases hsub_abs B hB with hB0 | rfl
            · exact Or.inr (Or.inr ⟨B, hB0, Or.inl he⟩)
            · dsimp only [A'] at he; rw [List.mem_append, List.mem_append] at he
              rcases he with (h1 | h2) | h3
              · exact Or.inr (Or.inr ⟨A, hA_mem, Or.inl (by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1))⟩)
              · exact Or.inr (Or.inr ⟨A, hA_mem, Or.inr (Or.inl ⟨ℓ, snap, by rw [hes]; simp,
                  cs_valToAbsEntries?_borrowShr_mem snap hval_eq h2⟩)⟩)
              · exact Or.inr (Or.inr ⟨A, hA_mem, Or.inl (by rw [hes]; exact List.mem_append_right _ h3)⟩)
          · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
            · cases h
            · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inr (Or.inl ⟨ℓ₀, v, he₀, hv⟩)⟩)
          · rcases habs_sub_gen B hB _ he with ⟨_, _, h⟩ | ⟨B₀, hB₀, he₀⟩
            · cases h
            · exact Or.inr (Or.inr ⟨B₀, hB₀, Or.inr (Or.inr ⟨ℓ₀, v, he₀, hv⟩)⟩)
        have hne : ℓ' ≠ ℓ := fun heql => hnoBor (by
          subst heql; rcases hocc_Ω with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hm | ⟨ℓ₀, v, hm, hv⟩ | ⟨ℓ₀, v, hm, hv⟩⟩
          · exact Or.inl ⟨x, v, hx, hc_ty_res hv⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, hc_ty_res hv⟩)
          · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.borrowShr ℓ' ty_b, hm, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩)
          · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ₀ v, hm, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩)
          · exact Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v, hm, by simp [AbsProjEntry.containsBorrowShrRes, hc_ty_res hv]⟩⟩))
        rcases hcoh.shrLoanSnapEval ℓ' ty_b τ hocc_Ω heq hcar with
          ⟨t_loan, sn₀, hf, ht, hr, a_sn, hev⟩ | hglob | hst
        · obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω' ℓ' = some t' ∧ t'.isHoleTarget = true ∧
              t'.read? Ω' = some (.loanShr ℓ' sn₀) := by
            cases t_loan with
            | symHole sh => exact ⟨.symHole sh, os_findLoanShr?_symHole_preserve rfl rfl hf, ht,
                by cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr⟩
            | absHole aid₀ idx₀ C₀ => exact habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf hr
            | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
          exact Or.inl ⟨t', sn₀, hf', ht', hr', a_sn, hev_ne hev fun ℓ₀ hc' heq' => hkeep_Ω t_loan ℓ' sn₀ ℓ₀ ht hr hc' heq'⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr hst)
      resLoanSnapEval := fun ℓ' ty_b τ hc heq hcar => by
        have hne : ℓ' ≠ ℓ := fun heql => hnoBor (by
          have hbr_to_cb : ∀ {w : SymVal} {ℓ₀ : LLBC.Loan} {ty₀ : SymTy},
              symValContainsBorrowRes ℓ₀ ty₀ w → w.containsBorrowRes ℓ₀ = true := by
            intro w ℓ₀ ty₀ hw
            induction hw with
            | borrowRes => simp [SymVal.containsBorrowRes]
            | box _ ih | borrowMut _ ih | loanShr _ ih => simpa [SymVal.containsBorrowRes] using ih
            | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
              simp only [SymVal.containsBorrowRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨_, hm, ih⟩
          subst heql; rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
          · exact Or.inl ⟨x, v, hx, SymVal.containsBorrowShrRes_of_containsBorrowRes (hbr_to_cb hv)⟩
          · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsBorrowShrRes_of_containsBorrowRes (hbr_to_cb hv)⟩))
        obtain ⟨t_loan, sn₀, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ hc heq hcar
        obtain ⟨t', hf', ht', hr'⟩ : ∃ t', findLoanShr? Ω' ℓ' = some t' ∧ t'.isHoleTarget = true ∧
            t'.read? Ω' = some (.loanShr ℓ' sn₀) := by
          cases t_loan with
          | symHole sh => exact ⟨.symHole sh, os_findLoanShr?_symHole_preserve rfl rfl hf, ht,
              by cases sh <;> simpa [SymReadTarget.read?, SymHole.read?] using hr⟩
          | absHole aid₀ idx₀ C₀ => exact habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf hr
          | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
        exact ⟨t', sn₀, hf', ht', hr', a_sn, hev_ne hev fun ℓ₀ hc' heq' => hkeep_Ω t_loan ℓ' sn₀ ℓ₀ ht hr hc' heq'⟩ }
  have hsbLeaf' := os_symBLeafCoherent_congr_merge rfl hsyms_sub hsb_sub hsbLeaf
  have hsub_A'_ent : ∀ e ∈ A'.entries, (∃ ℓ₀ ty₀, e = .borrowShr ℓ₀ ty₀) ∨ e ∈ A.entries := fun e he => by
    dsimp only [A'] at he; rw [List.mem_append, List.mem_append] at he
    rcases he with (h1 | h2) | h3
    · exact Or.inr (by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1))
    · exact Or.inl (hes_shr e h2)
    · exact Or.inr (by rw [hes]; exact List.mem_append_right _ h3)
  have hbm_iff : ∀ ℓ₀ v₀, AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A'.entries ↔ AbsProjEntry.borrowMut ℓ₀ v₀ ∈ A.entries := fun ℓ₀ v₀ =>
    ⟨fun h => (hsub_A'_ent _ h).elim (fun ⟨_, _, h'⟩ => by cases h') id, fun h => by
      dsimp only [A']; rw [hes, List.mem_append, List.mem_append] at h ⊢
      rcases h with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · simp at h2
      · exact Or.inr h3⟩
  have hlm_iff : ∀ ℓ₀ ty₀, AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A'.entries ↔ AbsProjEntry.loanMut ℓ₀ ty₀ ∈ A.entries := fun ℓ₀ ty₀ =>
    ⟨fun h => (hsub_A'_ent _ h).elim (fun ⟨_, _, h'⟩ => by cases h') id, fun h => by
      dsimp only [A']; rw [hes, List.mem_append, List.mem_append] at h ⊢
      rcases h with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · simp at h2
      · exact Or.inr h3⟩
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx := by
    refine ⟨hwire.outerPipeIn_backed, fun C hC o r τ hm => ?_, fun P hP o r τ hm => ?_,
      fun A₁ hA₁ ℓ₁ ty₁ he₁ A₂ hA₂ ℓ₂ ty₂ he₂ heq => ?_,
      fun B hB hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ => ?_,
      fun Ao hAo ℓ₀ ty_in he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0, hr0⟩ => ?_,
      fun P hP hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0, hr0⟩ => ?_⟩
    · have ⟨C₀, hC₀, hCid, hCreg, hCpar, hCcan, hCent⟩ :
          ∃ C₀ ∈ Ω.abs, C₀.id = C.id ∧ C₀.regions = C.regions ∧ C₀.parents = C.parents ∧ C₀.canEnd = C.canEnd ∧
            ∀ e ∈ C.entries, (∃ ℓ₀ ty₀, e = .borrowShr ℓ₀ ty₀) ∨ e ∈ C₀.entries := by
        rcases hsub_abs C hC with hC0 | ⟨rfl, hA0⟩
        · exact ⟨C, hC0, rfl, rfl, rfl, rfl, fun _ h => Or.inr h⟩
        · exact ⟨A, hA0, rfl, rfl, rfl, rfl, hsub_A'_ent⟩
      rw [← hCid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerIn_backed C₀ hC₀ o r τ hm
      refine ⟨hCreg ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨P, hP, hp1, ℓ₁, v₁, ty₁, he_p, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · left; by_cases hp_id : P.id = aid
        · have hPA := huniq.eq_of_findAbs? hA hP hp_id; subst hPA
          exact ⟨A', hA'_mem, hCpar ▸ hp1, ℓ₁, v₁, ty₁, (hbm_iff ℓ₁ v₁).mpr he_p, rest⟩
        · exact ⟨P, List.mem_map.mpr ⟨P, hP, by simp [beq_false_of_ne hp_id]⟩, hCpar ▸ hp1, ℓ₁, v₁, ty₁, he_p, rest⟩
      · right; by_cases hm_id : M.id = aid
        · have hMA := huniq.eq_of_findAbs? hA hM hm_id; subst hMA
          exact ⟨A', hA'_mem, hCpar ▸ hmpar, hcM⟩
        · exact ⟨M, List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hCpar ▸ hmpar, hcM⟩
    · have ⟨P₀, hP₀, hPid, hPreg, hPpar⟩ :
          ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.regions = P.regions ∧ P₀.parents = P.parents := by
        rcases hsub_abs P hP with hP0 | ⟨rfl, hA0⟩
        · exact ⟨P, hP0, rfl, rfl, rfl⟩
        · exact ⟨A, hA0, rfl, rfl, rfl⟩
      rw [← hPid] at hm; obtain ⟨hr1, hr2, hdisj⟩ := hwire.innerOut_backed P₀ hP₀ o r τ hm
      refine ⟨hPreg ▸ hr1, hr2, ?_⟩
      rcases hdisj with ⟨Al, hAl, hpa, ℓ₁, ty₁, hm_al, rest⟩ | ⟨M, hM, hmpar, hcM⟩
      · left; by_cases ha_id : Al.id = aid
        · have hAlA := huniq.eq_of_findAbs? hA hAl ha_id; subst hAlA
          exact ⟨A', hA'_mem, hPpar ▸ hpa, ℓ₁, ty₁, (hlm_iff ℓ₁ ty₁).mpr hm_al, rest⟩
        · exact ⟨Al, List.mem_map.mpr ⟨Al, hAl, by simp [beq_false_of_ne ha_id]⟩, hPpar ▸ hpa, ℓ₁, ty₁, hm_al, rest⟩
      · right; by_cases hm_id : M.id = aid
        · have hMA := huniq.eq_of_findAbs? hA hM hm_id; subst hMA
          exact ⟨A', hA'_mem, hPpar ▸ hmpar, hcM⟩
        · exact ⟨M, List.mem_map.mpr ⟨M, hM, by simp [beq_false_of_ne hm_id]⟩, hPpar ▸ hmpar, hcM⟩
    · obtain ⟨A₁₀, hA₁₀, he₁₀⟩ := (habs_sub_gen A₁ hA₁ _ he₁).elim (fun ⟨_, _, h⟩ => by cases h) id
      obtain ⟨A₂₀, hA₂₀, he₂₀⟩ := (habs_sub_gen A₂ hA₂ _ he₂).elim (fun ⟨_, _, h⟩ => by cases h) id
      exact hwire.loanMut_origin_ty_compat A₁₀ hA₁₀ ℓ₁ ty₁ he₁₀ A₂₀ hA₂₀ ℓ₂ ty₂ he₂₀ heq
    · rcases hsub_abs B hB with hB0 | ⟨rfl, hA0⟩
      · exact hwire.borrowMut_origin_inj B hB0 hcB ℓ₁ v₁ ty₁ he₁ hpt₁ htb₁ ℓ₂ v₂ ty₂ he₂ hpt₂ htb₂ hneℓ
      · exact hwire.borrowMut_origin_inj A hA0 hcB ℓ₁ v₁ ty₁ ((hbm_iff ℓ₁ v₁).mp he₁) hpt₁ htb₁
          ℓ₂ v₂ ty₂ ((hbm_iff ℓ₂ v₂).mp he₂) hpt₂ htb₂ hneℓ
    · have ⟨Ao₀, hAo₀, hAoid, he₀⟩ : ∃ Ao₀ ∈ Ω.abs, Ao₀.id = Ao.id ∧ .loanMut ℓ₀ ty_in ∈ Ao₀.entries := by
        rcases hsub_abs Ao hAo with h0 | ⟨rfl, hA0⟩
        · exact ⟨Ao, h0, rfl, he⟩
        · exact ⟨A, hA0, rfl, (hlm_iff ℓ₀ ty_in).mp he⟩
      have ⟨P₀', hP₀', hP0par, hP0reg⟩ : ∃ P₀' ∈ Ω.abs, Ao₀.id ∈ P₀'.parents ∧ r ∈ P₀'.regions := by
        rcases hsub_abs P₀ hP₀ with h0 | ⟨rfl, hA0⟩ <;> exact ⟨_, ‹_›, hAoid ▸ hp0, hr0⟩
      obtain ⟨Pt, hPt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerOut_unsplit_complete_exact Ao₀ hAo₀ ℓ₀ ty_in he₀ htb r τ hne hcr hgb ⟨P₀', hP₀', hP0par, hP0reg⟩
      by_cases hpt_id : Pt.id = aid
      · have hPtA := huniq.eq_of_findAbs? hA hPt hpt_id; subst hPtA
        exact ⟨A', hA'_mem, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
      · exact ⟨Pt, List.mem_map.mpr ⟨Pt, hPt, by simp [beq_false_of_ne hpt_id]⟩, hAoid ▸ hp_t, hr_t, hin_t, hex_t⟩
    · have ⟨P₀, hP₀, hP0id, hP0can, he₀⟩ :
          ∃ P₀ ∈ Ω.abs, P₀.id = P.id ∧ P₀.canEnd = true ∧ .borrowMut ℓ₀ v₀ ∈ P₀.entries := by
        rcases hsub_abs P hP with h0 | ⟨rfl, hA0⟩
        · exact ⟨P, h0, rfl, hcP, he⟩
        · exact ⟨A, hA0, rfl, hcP, (hbm_iff ℓ₀ v₀).mp he⟩
      have ⟨C₀', hC₀', hC0par, hC0reg⟩ : ∃ C₀' ∈ Ω.abs, P₀.id ∈ C₀'.parents ∧ r ∈ C₀'.regions := by
        rcases hsub_abs C₀ hC₀ with h0 | ⟨rfl, hA0⟩ <;> exact ⟨_, ‹_›, hP0id ▸ hp0, hr0⟩
      obtain ⟨Ct, hCt, hp_t, hr_t, hin_t, hex_t⟩ :=
        hwire.innerIn_unreleased_complete_exact P₀ hP₀ hP0can ℓ₀ v₀ ty₀ he₀ hpt htb r τ hne hcr hgb ⟨C₀', hC₀', hC0par, hC0reg⟩
      by_cases hct_id : Ct.id = aid
      · have hCtA := huniq.eq_of_findAbs? hA hCt hct_id; subst hCtA
        exact ⟨A', hA'_mem, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
      · exact ⟨Ct, List.mem_map.mpr ⟨Ct, hCt, by simp [beq_false_of_ne hct_id]⟩, hP0id ▸ hp_t, hr_t, hin_t, hex_t⟩
  have hpin_all' : AllShrRefLoansPinned Ω' wit.Γ_symB wit.S wit.L (ledger'.entries.map (·.snap)) wit.complSyms := by
    refine ⟨hpin_all.1, hpin_all.2.1, fun B hB e he ℓ₀ hlr => ?_, fun σ e hc hg => hpin_all.2.2.2.1 σ e (hc.imp (hsb_sub σ) id) hg,
      fun sn hsn => hpin_all.2.2.2.2 sn (hsn_led sn hsn)⟩
    rcases hsub_abs B hB with ⟨hB₀, _⟩ | rfl
    · exact hpin_all.2.2.1 B hB₀ e he ℓ₀ hlr
    · dsimp only [A'] at he; rw [List.mem_append, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact hpin_all.2.2.1 A hA_mem e (by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ h1)) ℓ₀ hlr
      · obtain ⟨ℓ', ty', rfl⟩ := hes_shr e h2
        simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsBorrowShrRes, Bool.false_or, beq_iff_eq] at hlr
        subst hlr
        have hc_snap := hc_ty_res (cs_valToAbsEntries?_borrowShr_mem snap hval_eq h2)
        exact hpin_all.2.2.1 A hA_mem (.loanShr ℓ snap) (by rw [hes]; simp) ℓ₀ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes, hc_snap]))
      · exact hpin_all.2.2.1 A hA_mem e (by rw [hes]; exact List.mem_append_right _ h3) ℓ₀ hlr
  have hlm_sub : ∀ ℓ₀ ty₀, hasLoanMutAt Ω' ℓ₀ ty₀ → hasLoanMutAt Ω ℓ₀ ty₀ := fun ℓ₀ ty₀ hm => by
    rcases hm with h | h | ⟨B, hB, e, he, hs⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
      · cases hs
      · exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hs⟩)
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' :=
    os_unsizeReadyInv_mono hloans_sub hlm_sub (fun B hB =>
      ⟨fun ℓ' ty hm => (habs_sub_gen B hB _ hm).elim (fun ⟨_, _, h⟩ => by cases h) id,
       fun ℓ' v hm => (habs_sub_gen B hB _ hm).elim (fun ⟨_, _, h⟩ => by cases h) id⟩) huns
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun _ _ _ h => h)
      (fun _ hr => by
        rcases hr with h1 | h2 | h3 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · refine Or.inr (Or.inr (Or.inr ⟨he, ?_⟩))
          rcases hbm with h | h | ⟨B, hB, hm⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm
            rcases habs_sub_gen B hB e he' with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
            · simp [AbsProjEntry.containsBorrowMut] at hce
            · exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
      (fun _ hns => by
        rcases hns with h1 | h2 | ⟨he, hbm⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨he, ?_⟩)
          rcases hbm with h | h | ⟨B, hB, hm⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · obtain ⟨e, he', hce⟩ := List.any_eq_true.mp hm
            rcases habs_sub_gen B hB e he' with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
            · simp [AbsProjEntry.containsBorrowMut] at hce
            · exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he₀, hce⟩⟩))
      (fun _ h => h) (fun _ ⟨B, hB, sn, hs⟩ => by
        rcases habs_sub_gen B hB _ hs with ⟨_, _, h⟩ | ⟨B₀, hB₀, hs₀⟩
        · cases h
        · exact ⟨B₀, hB₀, sn, hs₀⟩)
  irevert Hdag; unfold InterpAbsDag; iintro ⟨%⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩, HdagL⟩
  have hdag_repack : ([∗list] B ∈ Ω.abs, OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx env_exec wit.edges B (wit.F_abs B.id)) ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes wit.U
        wit.ectx wit.edges wit.F_abs Ω env_exec := by
    iintro Hl; unfold InterpAbsDag; isplitr; · ipureintro; exact ⟨hwc, hwe, hEnv, hcoh_d, hmut_d, hsr_d, hfr_d, hio_d, hwu_d, hru_d⟩
    iexact Hl
  ihave Hdag0 := hdag_repack $$ HdagL
  icases (InterpAbsDag_focus_abs_update_F hA huniq) $$ Hdag0 with ⟨HA_dag, Hdag_close⟩
  have hsub_proj : ∀ σ r τ, SymStateProjTyAt (Ω.updateAbs aid (fun _ => A')) σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
    rw [← hupd_eq] at hp; rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
      · cases hm
      · exact Or.inl ⟨B₀, hB₀, e, he₀, hm⟩
    · refine Or.inr ⟨?_, hreg⟩; rcases hb with h1 | h2 | ⟨B, hB, e, he, hsub⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases habs_sub_gen B hB e he with ⟨_, _, rfl⟩ | ⟨B₀, hB₀, he₀⟩
        · cases hsub
        · exact Or.inr (Or.inr ⟨B₀, hB₀, e, he₀, hsub⟩)
  have hcoh_upd : ProjSlotTyCoherent (Ω.updateAbs aid (fun _ => A')) := fun σ r τ₁ τ₂ h1 h2 =>
    hcoh_d σ r τ₁ τ₂ (hsub_proj σ r τ₁ h1) (hsub_proj σ r τ₂ h2)
  have hmut_upd : MutLoanSlotTyCoherent sc.env wit.L wit.U (Ω.updateAbs aid (fun _ => A')) := fun B hB e he ℓ₀ v₀ heq hv => by
    rw [← hupd_eq] at hB
    obtain ⟨B₀, hB₀, he₀⟩ := (habs_sub_gen B hB e he).elim (fun ⟨_, _, rfl⟩ => by cases heq) id
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut_d B₀ hB₀ e he₀ ℓ₀ v₀ heq hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (by rw [← hupd_eq] at hty; exact hlm_sub ℓ₀ ty hty)⟩
    unfold loanMutEraseTyCompat at hcomp ⊢; simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
    refine ⟨hcomp.1, fun C hC => ?_⟩; rw [← hupd_eq] at hC
    rcases hsub_abs C hC with ⟨hC0, _⟩ | rfl
    · exact hcomp.2 C hC0
    · simp only [AbsProjEntry.loanMutEraseTyCompat, List.all_eq_true]; intro e₁ he₁
      rcases hsub_A'_ent e₁ he₁ with ⟨_, _, rfl⟩ | he₀'
      · rfl
      · exact List.all_eq_true.mp (hcomp.2 A hA_mem) e₁ he₀'
  have hloans_A' : ∀ ℓ' ∈ loansInAbs A', ℓ' ∈ Ω.allLoans := fun ℓ' hℓ' =>
    hloans_sub ℓ' ((mem_allLoans_iff_containsLoan Ω' ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A', hA'_mem, by
      simpa only [RegionAbs.containsLoan, ← mem_loansInAbs_iff] using hℓ'⟩))))
  have hio_upd : ∀ ℓ' ∈ (Ω.updateAbs aid (fun _ => A')).allLoans, env_exec.innerOrigin ℓ' ∈ env_exec.usedOrigins := fun ℓ' hℓ' =>
    hio_d ℓ' (hloans_sub ℓ' (hupd_eq ▸ hℓ'))
  have hes_out_emp : ∀ m_out, InterpAbsOutEntries sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
      (U := wit.U) m_out es fs_es ⊣⊢@{IProp GF} ⌜es.length = fs_es.length⌝ := fun m_out => by
    unfold InterpAbsOutEntries
    isplit
    · iintro ⟨%hl, _⟩; ipureintro; exact hl
    · iintro %hl; isplitr; · ipureintro; exact hl
      iapply (BigSepL.bigSepL_forall (PROP := IProp GF)).mpr
      iintro %p %hp
      obtain ⟨_, _, heq⟩ := hes_shr p.1 (List.of_mem_zip hp).1
      dsimp only [InterpAbsOutEntry]; rw [heq]; itrivial
  have hout_eq_keys : absOutKeys A = absOutKeys A' := by
    have hnil : es.flatMap absOutKeysOfEntry = [] := by
      suffices h : ∀ gs : List AbsProjEntry, (∀ e ∈ gs, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
          gs.flatMap absOutKeysOfEntry = [] from h es hes_shr
      intro gs hgs; induction gs with
      | nil => rfl
      | cons e gs ih =>
        obtain ⟨_, _, rfl⟩ := hgs e (.head _)
        simp [absOutKeysOfEntry, ih (fun z hz => hgs z (.tail _ hz))]
    dsimp only [absOutKeys, A']; rw [hes]; simp [List.flatMap_append, absOutKeysOfEntry, hnil]
  ihave HA_dag' : OwnAbsDagEntry sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx env_exec wit.edges A' (fs_pre ++ fs_es ++ fs_suf) $$ [HA_dag]
  · unfold OwnAbsDagEntry InterpAbsDagWand
    icases HA_dag with ⟨%held, Hheld, %_, Hw⟩
    iexists held; isplitl [Hheld]; · iexact Hheld
    isplitr; · ipureintro; dsimp only [A']; simp [hlp_f, hf_e, hls_f]
    iintro %m_in %TermPost %Ψ Hh Hpool_i Hin Hwin Hpar HexIn Hwp
    have Hin_full : InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A'.entries ⊢@{IProp GF}
        InterpAbsInEntries sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U m_in A.entries := by
      rw [hes]; dsimp only [A']; unfold InterpAbsInEntries
      iintro H; icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H with ⟨H12, H3⟩
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H12 with ⟨H1, _⟩
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [H1]
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; isplitl [H1]; · iexact H1
        iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; unfold InterpAbsInEntry; itrivial
      · iexact H3
    dsimp only [A'] at Hpar HexIn
    ihave Hin' := Hin_full $$ Hin
    imod Hw $$ %m_in %TermPost %Ψ Hh Hpool_i Hin' Hwin Hpar HexIn Hwp with
      ⟨%m_out, %hdom, Hpool_o, Hout, Hwout, Hcons, HexOut, Hψ⟩
    imodintro; iexists m_out
    have hdom' : OutputKeyDom A' (wit.ectx.outWiresOf A'.id) (wit.ectx.retiredWires A'.id) m_out :=
      OutputKeyDom_mono (A := A) (A' := A') rfl (fun k hk => by rwa [← hout_eq_keys]) hdom
    isplitr; · ipureintro; exact hdom'
    iframe Hpool_o Hwout Hcons HexOut Hψ
    irevert Hout; rw [hes, hAid, hfs_eq]; iintro Hout
    icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out (pre ++ [.loanShr ℓ snap]) suf (fs_pre ++ [f_drop]) fs_suf (by simp [hlp_f])).mp $$ Hout with ⟨H12, H3⟩
    icases (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out pre [.loanShr ℓ snap] fs_pre [f_drop] hlp_f.symm).mp $$ H12 with ⟨H1', _⟩
    iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
      (U := wit.U) m_out (pre ++ es) suf (fs_pre ++ fs_es) fs_suf (by simp [hlp_f, hf_e])).mpr
    isplitl [H1']; · iapply (InterpAbsOutEntries_append sc.env sc.ctx sc.bridge wit.L wit.Γ wit.Γ_symB wit.S γt wit.slotRes
        (U := wit.U) m_out pre es fs_pre fs_es hlp_f.symm).mpr
      isplitl [H1']; · iexact H1'
      · iapply (hes_out_emp m_out).2; ipureintro; exact hf_e.symm
    · iexact H3
  ihave Hdag_upd := Hdag_close $$ %A' %(fs_pre ++ fs_es ++ fs_suf) %env_exec
    %⟨hAid, rfl, hcoh_upd, hmut_upd, hloans_A', hio_upd, (fun _ h => h), (fun _ _ => rfl)⟩ HA_dag'
  have hperm_dag : (Ω.updateAbs aid (fun _ => A')).abs.Perm Ω'.abs := by rw [hupd_eq]
  ihave Hdag' := InterpAbsDag_absPerm rfl rfl rfl hperm_dag $$ Hdag_upd
  let bag' := cs_callShrWandsBag_spliceAbsEntry wit.callShrBag aid pre.length es.length r_opt
  have hℓ_not_in_rel : ∀ r₀ ∈ wit.callShrBag.relays, r₀.ℓ_root ≠ ℓ := fun r₀ hr₀ heq => by
    have hcl : Ω.containsLoan ℓ := Or.inr (Or.inr (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨.loanShr ℓ snap, by rw [hes]; simp, by simp [AbsProjEntry.containsLoan]⟩⟩))
    exact (hfAbsF.2.1.2 r₀ hr₀).1 (heq ▸ hcl)
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' F_abs' F_abs_free' bag' :=
    cs_callShrWandsBag_spliceAbsEntry_fAbsFree wit.callShrBag hA huniq hes hfs_eq hgs_eq
      hlp_f hf_e hls_f hlp_g hls_g hes_shr hfs_np hr_prop hℓ_not_in_rel hno_loan' hfAbsF
  have hbag_canc : bag'.cancelledFracSym = wit.callShrBag.cancelledFracSym := by
    funext ℓ_r; exact cs_callShrWandsBag_spliceAbsEntry_cancelled wit.callShrBag aid pre.length es.length r_opt ℓ_r
  have hbagRet' : ∀ w ∈ bag'.wands, ∀ p ∈ w.retCollected, (wit.S.get? (wit.L p.1)).isSome = true := by
    intro w hw p hp; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; exact wit.callShrBagRetPinned w₀ hw₀ p hp
  have hbagParked' : ∀ w ∈ bag'.wands, ∀ p ∈ w.parkedIn, (wit.S.get? (wit.L p.ℓ_in)).isSome = true := by
    intro w hw p hp; obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw; obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    have hℓ_eq : (if !p₀.isCancelled && (p₀.aid == aid) && (pre.length < p₀.idx) then { p₀ with idx := p₀.idx + es.length - 1 } else p₀).ℓ_in = p₀.ℓ_in := by
      split <;> rfl
    rw [hℓ_eq]; exact wit.callShrBagParkedPinned w₀ hw₀ p₀ hp₀
  have hbagSub' := wit.callShrSubpinsPinned
  have hsymBF' : CallShrWandsBag.symBFreeCoherent wit.Γ_symB wit.Γ_symB_free bag' := hsymBF
  obtain ⟨absLedger'', hAbsLed''⟩ := absLedger'.transport_congr_full
    (L₂ := wit.L) (Γ_symB₂ := wit.Γ_symB) (S₂ := wit.S) (Ω₂ := Ω')
    (F_loc₂ := wit.F_loc) (F_anon₂ := wit.F_anon) (F_abs₂ := F_abs')
    (shrReqs₂ := wit.shrReqs) (complSyms₂ := wit.complSyms) (cancelledSym₂ := bag'.cancelledFracSym)
    (fun _ h => h) (fun e _ => e.hL) (fun e _ => e.hS) (fun e _ _ => e.hosted)
    (fun e _ => e.hq_tot) (fun e _ => by rw [hbag_canc])
  have habsSide' : wit.absShrSide.Covers (absLedger''.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some bag'.addrPins) :=
    AbsShrSidecar.Covers.of_addrPins (fun p' hp' => by
      simp only [List.mem_map] at hp'; rcases hp' with ⟨e'', he'', rfl⟩
      obtain ⟨e', he', ha', hr', hp', hpin', _⟩ := hAbsLed''.2 e'' he''
      obtain ⟨e, he, ha, hr, hp, hpin⟩ := habs_cov e' he'
      obtain ⟨s, hs, h1, h2, h3, h4⟩ := habsSide.lookup (List.mem_map_of_mem he)
      exact ⟨s, hs, (ha' ▸ ha) ▸ h1, (hr' ▸ hr) ▸ h2, (hp' ▸ hp) ▸ h3, (hpin' ▸ hpin) ▸ h4⟩) habsSide.2
  ihave HanonMut' := os_anonMutPayloads_congr_eval_p2 sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
    sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω Ω' env_exec env_exec wit.anonApp? wit.llbcAnon
    rfl rfl (fun _ _ => rfl) (fun _ hbr hev => os_evalSymVal_congr_loc_an_stat_guarded_p2 rfl rfl rfl (fun ℓ₀ => ℓ₀ ≠ ℓ)
      (fun ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0 => habs_shr ℓ' aid₀ idx₀ C₀ sn₀ hne hf0 hr0)
      (fun t ℓ' sn₀ ℓ₀ ht hr hs heq => hnoBor (heq ▸ os_readTarget_loanShr_containsBorrowShrRes_p2 ht hr hs))
      rfl hev (fun ℓ₀ hc heq => hnoBor (heq ▸ hbr ℓ₀ hc))) $$ HanonMut
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ₀ τ₀ hs => wit.statRes.covers ℓ₀ τ₀ hs }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (fun _ _ h _ => h) (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  let wit' : CharonStateWit sc γt Ω' env_exec :=
    { wit with F_abs := F_abs', F_abs_free := F_abs_free', callShrBag := bag',
      callShrBagRetPinned := hbagRet', callShrBagParkedPinned := hbagParked',
      callShrSubpinsPinned := hbagSub', ledger := ledger', absLedger := absLedger'',
      statRes := statRes', dynStatRes := dynStatRes', extShrRetired := extRet' }
  imodintro
  isplitl [Hpool']; · iexact Hpool'
  rw [CharonStateInterp_unfold]; iexists wit'
  unfold CharonStateInterpBody
  isplitr; · ipureintro; exact hwf'
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret',
    LocalShrSidecar.Covers.of_addrPins hlocSide' hlocSide.2, habsSide', hsymBF', hfAbsF', hext_pin'⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]; · iexact Hloc
  isplitl [Han]; · iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanonMut']; · iexact HanonMut'
  isplitr; · iapply (os_boxDerefPtrCoherence_congr_loc_an sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon rfl rfl); iexact Hbdp
  isplitl [Hdag']; · iexact Hdag'
  isplitl [Hshr_pre HA'_shr_spliced Hshr_suf]
  · unfold InterpAbsShrDagEager; rw [hupd_abs]
    isplitr
    · ipureintro; refine ⟨?_, ?_, ?_⟩
      · have hfm : ((pre_a ++ A' :: suf_a).flatMap fun B => wit.shrReqs B.id) =
            ((pre_a ++ A :: suf_a).flatMap fun B => wit.shrReqs B.id) := by
          simp [List.flatMap_append, List.flatMap_cons, A', hAid]
        rw [hfm, ← hsp_a]; exact hnd_shr
      · intro B hB p hp
        rcases List.mem_append.mp hB with hB1 | hB2
        · exact hmem_shr B (hsp_a ▸ List.mem_append_left _ hB1) p hp
        · rcases List.mem_cons.mp hB2 with rfl | hB3
          · have hp_aid : p ∈ wit.shrReqs aid := hAid ▸ hp
            have hne_p : p.1 ≠ ℓ := by rw [wit.shrReqsNil aid] at hp_aid; cases hp_aid
            obtain ⟨sn₀, hsn₀⟩ := hmem_shr A hA_mem p hp_aid
            refine ⟨sn₀, ?_⟩
            dsimp only [A']; rw [hes] at hsn₀
            rcases List.mem_append.mp hsn₀ with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_left _ h1)
              · simp only [List.mem_singleton, AbsProjEntry.loanShr.injEq] at h2
                exact absurd h2.1.symm hne_p
            · exact List.mem_append_right _ h3
          · exact hmem_shr B (hsp_a ▸ List.mem_append_right _ (.tail _ hB3)) p hp
      · intro bid hfb
        exact hfr_shr bid fun ⟨B, hB, hid⟩ => by
          rw [hsp_a, List.mem_append, List.mem_cons] at hB
          rcases hB with h1 | rfl | h3
          · exact hfb ⟨B, List.mem_append_left _ h1, hid⟩
          · exact hfb ⟨A', List.mem_append_right _ (.head _), hid⟩
          · exact hfb ⟨B, List.mem_append_right _ (.tail _ h3), hid⟩
    · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hshr_pre]
      · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hm => by
          have hne := hne_pre_suf B (List.mem_append_left _ (List.mem_of_getElem? hm))
          simp only [F_abs_free', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
        iexact Hshr_pre
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [HA'_shr_spliced]
        · dsimp only [F_abs_free']; simp only [A', hAid, beq_self_eq_true, ↓reduceIte]; iexact HA'_shr_spliced
        · iapply (BigSepL.bigSepL_mono (PROP := IProp GF) fun {_ B} hm => by
            have hne := hne_pre_suf B (List.mem_append_right _ (List.mem_of_getElem? hm))
            simp only [F_abs_free', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
          iexact Hshr_suf
  isplitl [Hbag']; · iexact Hbag'
  isplitl [Hled']; · iexact Hled'
  isplitl [HabsLed']; · iapply hAbsLed''.1; iexact HabsLed'
  isplitl [Hstat]; · iexact Hstat
  isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
  iframe Hcomp Hlb Hret'

end AbsHoleShrHelpers

/-! ## Section 1.4: `BorrowsStaticWf` & Minimal Post-`#48` `BorrowsUpstreamDelta` -/

section Post48DeltaSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure `Rat` zeroing: a loan-free, borrow-free `SymVal` contributes `0` to `valShrFracSum`. -/
theorem cs_valShrFracSum_eq_zero_of_noLoans_noBorrows
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.hasLoans = false → v.hasBorrows = false → valShrFracSum ownsSnap L F ℓ_phys v = 0
  | _, .bool _, _, _ | _, .int _ _, _, _ | _, .char _, _, _ | _, .fnDef _, _, _
  | _, .boxDerefPtr _ _, _, _ | _, .bot _, _, _ | _, .sym _ _, _, _ | _, .ignored _, _, _ => by
    rw [valShrFracSum.eq_def]
  | _, .loanMut _ _, hl, _ | _, .loanShr _ _, hl, _ => by simp [SymVal.hasLoans] at hl
  | _, .borrowMut _ _, _, hb | _, .borrowShr _ _, _, hb | _, .borrowRes _ _, _, hb
  | _, .borrowFake _, _, hb | _, .symB _ _, _, hb => by simp [SymVal.hasBorrows] at hb
  | F, .box inner, hl, hb => by
    rw [valShrFracSum.eq_def]
    exact cs_valShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap L ℓ_phys F.atInner inner
      (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasBorrows] using hb)
  | F, .tuple fs, hl, hb | F, .variant _ _ _ fs, hl, hb | F, .array _ fs, hl, hb | F, .slice _ fs, hl, hb => by
    rw [valShrFracSum.eq_def]
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfb : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
      rw [SymVal.hasBorrows, List.any_eq_false] at hb
      exact Bool.eq_false_iff.mpr fun ht => hb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    suffices h : ∀ (gs : List SymVal) (k : Nat),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasBorrows = false) →
        valShrFracSumList ownsSnap L F ℓ_phys k gs = 0 from h fs 0 hfl hfb
    intro gs; induction gs with
    | nil => intro k _ _; rw [valShrFracSumList.eq_def]
    | cons g gs ih =>
      intro k hgl hgb; rw [valShrFracSumList.eq_def]
      rw [cs_valShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap L ℓ_phys (F.atIdx k) g (hgl g (.head _)) (hgb g (.head _)),
        ih (k + 1) (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgb z (.tail _ hz)), Rat.zero_add]
termination_by _ v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

/-- Pure `Rat` zeroing: a loan-free, borrow-free `SymVal` contributes `0` to `valSymBShrFracSum`. -/
theorem cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal),
      v.hasLoans = false → v.hasBorrows = false → valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v = 0
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by
    rw [valSymBShrFracSum.eq_def]
  | .loanMut _ _, hl, _ | .loanShr _ _, hl, _ => by simp [SymVal.hasLoans] at hl
  | .borrowMut _ _, _, hb | .borrowShr _ _, _, hb | .borrowRes _ _, _, hb
  | .borrowFake _, _, hb | .symB _ _, _, hb => by simp [SymVal.hasBorrows] at hb
  | .box inner, hl, hb => by
    rw [valSymBShrFracSum.eq_def]
    exact cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap Γ_symB L ℓ_phys inner
      (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasBorrows] using hb)
  | .tuple fs, hl, hb | .variant _ _ _ fs, hl, hb | .array _ fs, hl, hb | .slice _ fs, hl, hb => by
    rw [valSymBShrFracSum.eq_def]
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfb : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
      rw [SymVal.hasBorrows, List.any_eq_false] at hb
      exact Bool.eq_false_iff.mpr fun ht => hb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    suffices h : ∀ (gs : List SymVal),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasBorrows = false) →
        valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs = 0 from h fs hfl hfb
    intro gs; induction gs with
    | nil => intro _ _; rw [valSymBShrFracSumList.eq_def]
    | cons g gs ih =>
      intro hgl hgb; rw [valSymBShrFracSumList.eq_def]
      rw [cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows ownsSnap Γ_symB L ℓ_phys g (hgl g (.head _)) (hgb g (.head _)),
        ih (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgb z (.tail _ hz)), Rat.zero_add]
termination_by v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

/-- Pure `Rat` zeroing: a loan-free, `.borrowRes`-free `SymVal` contributes `0` to `valResFracSum`. -/
theorem cs_valResFracSum_eq_zero_of_noLoans_noRes
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.hasLoans = false → v.hasResBorrow = false → valResFracSum ownsSnap L F ℓ_phys v = 0
  | _, .bool _, _, _ | _, .int _ _, _, _ | _, .char _, _, _ | _, .fnDef _, _, _
  | _, .boxDerefPtr _ _, _, _ | _, .bot _, _, _ | _, .sym _ _, _, _ | _, .symB _ _, _, _
  | _, .ignored _, _, _ | _, .borrowShr _ _, _, _ | _, .borrowFake _, _, _ => by
    rw [valResFracSum.eq_def]
  | _, .loanMut _ _, hl, _ | _, .loanShr _ _, hl, _ => by simp [SymVal.hasLoans] at hl
  | _, .borrowRes _ _, _, hr => by simp [SymVal.hasResBorrow] at hr
  | F, .box inner, hl, hr => by
    rw [valResFracSum.eq_def]
    exact cs_valResFracSum_eq_zero_of_noLoans_noRes ownsSnap L ℓ_phys F.atInner inner
      (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasResBorrow] using hr)
  | F, .borrowMut _ inner, hl, hr => by
    rw [valResFracSum.eq_def]
    exact cs_valResFracSum_eq_zero_of_noLoans_noRes ownsSnap L ℓ_phys F.atInner inner
      (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasResBorrow] using hr)
  | F, .tuple fs, hl, hr | F, .variant _ _ _ fs, hl, hr | F, .array _ fs, hl, hr | F, .slice _ fs, hl, hr => by
    rw [valResFracSum.eq_def]
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfr : ∀ f ∈ fs, f.hasResBorrow = false := fun f hf => by
      rw [SymVal.hasResBorrow, List.any_eq_false] at hr
      exact Bool.eq_false_iff.mpr fun ht => hr ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    suffices h : ∀ (gs : List SymVal) (k : Nat),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasResBorrow = false) →
        valResFracSumList ownsSnap L F ℓ_phys k gs = 0 from h fs 0 hfl hfr
    intro gs; induction gs with
    | nil => intro k _ _; rw [valResFracSumList.eq_def]
    | cons g gs ih =>
      intro k hgl hgr; rw [valResFracSumList.eq_def]
      rw [cs_valResFracSum_eq_zero_of_noLoans_noRes ownsSnap L ℓ_phys (F.atIdx k) g (hgl g (.head _)) (hgr g (.head _)),
        ih (k + 1) (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgr z (.tail _ hz)), Rat.zero_add]
termination_by _ v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

/-- Compute the inner target `SymTy` along any context `C` (including `.slice`) from root type `τ`. -/
def csCtxTargetTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .box C_i, τ =>
    match ovsStripPatternsCore τ with | .box inner => csCtxTargetTy? krate C_i inner | _ => none
  | .borrowMut _ C_i, τ =>
    match ovsStripPatternsCore τ with | .ref _ inner .Mut => csCtxTargetTy? krate C_i inner | _ => none
  | .loanShr _ _, _ => none
  | .tuple pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .tuple τs => (τs[pre.length]?).bind (csCtxTargetTy? krate C_i)
    | .adt id rs ts cs trs =>
      ((structFieldSymTys? krate id rs ts cs trs).bind (fun fs => fs[pre.length]?)).bind
        (csCtxTargetTy? krate C_i)
    | _ => none
  | .variant tid vid disc pre C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .adt tid' rs ts cs trs =>
      if tid == tid' then
        ((enumVariantFieldSymTys? krate tid vid disc rs ts cs trs).bind (fun fs => fs[pre.length]?)).bind
          (csCtxTargetTy? krate C_i)
      else none
    | _ => none
  | .array _ _ C_i _, τ =>
    match ovsStripPatternsCore τ with | .array el _ => csCtxTargetTy? krate C_i el | _ => none
  | .slice _ _ C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .slice el | .array el _ => csCtxTargetTy? krate C_i el
    | _ => none

/-- Compute the inner target `SymTy` of a `SymHole` using `localTy?` / `anonTy?`. -/
def csHoleTargetTy? (krate : Crate) (localTy? : LocalId → Option SymTy)
    (anonTy? : LLBC.Unnamed → Option SymTy) : SymHole → Option SymTy
  | .localHole x C => (localTy? x).bind (csCtxTargetTy? krate C)
  | .anonHole u C => (anonTy? u).bind (csCtxTargetTy? krate C)

/-- Crate/resolver static obligations beyond `CharonFunStaticWf sc ac` needed for Phase-2
    borrows & `&mut [T]` slice-focusing transports (`BorrowsB3aHooks`, `BorrowsOps`,
    `NestedEndShrB3aHooks`), parallel to `CharonAdtStaticWf` in `CharonStateOpsExpandAdtInst`. -/
structure BorrowsStaticWf
    (sc : CharonStateCtx T GF Eff pc krate fd) : Type 2 where
  /-- Slice `SemTyInterp` bridge & region-erasure invariance on `sc.env` (`[P1-3c]`). -/
  sliceCoh : CbSliceSemBridgeCoh sc.env
  /-- Every `isUnsizedTarget sc.env τ` strips patterns to `.slice el` (`[P1-3c]`). -/
  huns_only_slice : ∀ τ_u, isUnsizedTarget sc.env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el
  /-- `#9`: `HiCarrierBridge` & `ownRel` transport from `sliceHiTyRel` to `.array elemTy len`
      when `cast (carrier_array ...) a_arr = cast (carrier_slice ...) a_sl` (`SymEnvCoherence` disjunct 2). -/
  arraySliceBridgeRel :
    ∀ (elemTy : SymTy) (len : Nat) (H_el : HiTyRel T GF Eff pc)
      (hsz : H_el.semInterp.resolvedTy.pointee.layout.isSized = true)
      (H_arr : HiTyRel T GF Eff pc)
      (hres_sl : sc.env.resolve? (.slice elemTy) = some (sliceHiTyRel H_el hsz))
      (hres_arr : sc.env.resolve? (.array elemTy len) = some H_arr)
      (a_sl : sc.ctx.carrier (.slice elemTy)) (a_arr : sc.ctx.carrier (.array elemTy len))
      (xs : List H_el.HiTy) (_hlen : xs.length = len),
      (cast (sc.ctx.carrier_slice elemTy) a_sl).length = len →
      cast (sc.ctx.carrier_array elemTy len) a_arr = cast (sc.ctx.carrier_slice elemTy) a_sl →
      sc.bridge.rel (.slice elemTy) (sliceHiTyRel H_el hsz) hres_sl a_sl xs →
      ∃ a_arr_hi : H_arr.HiTy,
        sc.bridge.rel (.array elemTy len) H_arr hres_arr a_arr a_arr_hi ∧
        ∀ γt vs, H_arr.ownRel γt a_arr_hi (.array vs) ⊣⊢@{IProp GF}
          (sliceHiTyRel H_el hsz).ownRel γt xs (.slice vs)
  /-- `#8`: Region-erased `ownPlace` equivalence across `SymTyAppCompat` when `τ₁.eqUpToErasedRegions τ₂ = true`
      (handles both resolved and borrow-bearing types). -/
  ownPlace_eqUpToErasedRegions :
    ∀ {τ₁ τ₂ : SymTy} {t₁ t₂ : TyApp},
      SymTyAppCompat sc.env τ₁ t₁ → SymTyAppCompat sc.env τ₂ t₂ →
      τ₁.eqUpToErasedRegions τ₂ = true →
      ∀ γt p v, (evalTyAppPreds sc.env.hκ.toInstCtx t₁).ownPlace γt p v ⊢@{IProp GF}
        (evalTyAppPreds sc.env.hκ.toInstCtx t₂).ownPlace γt p v
  /-- `#8/#9/#10`: Any `I_slice.ownPlace γt p_wide v_slice` pins slice metadata `ElementCount vs.length`. -/
  slice_ownPlace_metadata_some :
    ∀ {elemTy : SymTy} {I_slice : SemTyInterp T GF pc},
      sc.env.resolveSem? (.slice elemTy) = some I_slice →
      ∀ γt p_wide v_slice,
        I_slice.ownPlace γt p_wide v_slice ⊢@{IProp GF}
          ⌜∃ vs, v_slice = .slice vs ∧ p_wide.ptr.metadata = some (.ElementCount (Int.ofNat vs.length))⌝ ∗
          I_slice.ownPlace γt p_wide v_slice
  /-- `#8/#9/#10`: Convert widened `I_slice.ownPlace` back to array `ownPlace` at `p_thin`. -/
  slice_to_array_ownPlace :
    ∀ {elemTy elemTy' : SymTy} {len : Nat} {I_slice : SemTyInterp T GF pc}
      {p_thin p_wide : MrPlace} {arrMiniTy : _root_.MiniRust.Ty} {id : AllocId} {off : Offset}
      {t_arr : TyApp} (γt : LLBCThreadId) (vs : List LLBCVal),
      sc.env.resolveSem? (.slice elemTy') = some I_slice →
      elemTy'.eqUpToErasedRegions elemTy = true →
      SymTyAppCompat sc.env (.array elemTy len) t_arr →
      p_thin.ptr.metadata = none →
      p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat len))) →
      p_wide.aligned = p_thin.aligned →
      (∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy → arrMiniTy = .Array elemMiniTy (Int.ofNat len)) →
      place_meta T p_thin arrMiniTy id off -∗
      I_slice.ownPlace γt p_wide (.slice vs) -∗
      (evalTyAppPreds sc.env.hκ.toInstCtx t_arr).ownPlace γt p_thin (.array vs)

/-- Minimal post-`#48` runtime witness delta beyond `CharonFunStaticWf sc ac`, `BorrowsStaticWf sc`,
    and current 20-conjunct `CharonStateInterpBody` — strictly `CharonStateInterpBody`-guarded on
    every field (ZERO vacuity from arbitrary bogus `Ω` or `wit`). -/
structure BorrowsUpstreamDelta
    (sc : CharonStateCtx T GF Eff pc krate fd) : Prop where
  /-- `absClean`-free flat abstraction loan invariant on reachable `CharonStateInterp` states. -/
  absEntriesNoNestedLoans :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ A ∈ Ω.abs,
          (∀ ℓ sn, .loanShr ℓ sn ∈ A.entries → sn.hasLoans = false) ∧
          (∀ ℓ v, .borrowMut ℓ v ∈ A.entries → v.hasLoans = false)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- Placed-hole admissibility (`[P1-3c]`): no bare `.slice` outside `.borrowMut`, and
      no unsized target directly at `.borrowMut ℓ_s .hole`. -/
  holeCtxAdmissible :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜(∀ (h : SymHole) (C_o : SymValCtx) (ℓ_s : LLBC.Loan) (τ τ_r : SymTy)
            (ρ : RegionVar) (inT : SymTy),
            h.read? Ω ≠ none → h.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
            cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
            ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false) ∧
         (∀ (h : SymHole), h.read? Ω ≠ none → cbNoBareSlice h.ctx = true)⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#4/#5/#6` & `#8/#9/#10` (`h_bor` `.bot` overwrite): non-hole Mode-B `.anonHole u C`
      crossing a composite value at a `.borrow*` leaf traverses at least one `.box`/`.borrowMut` hop. -/
  anonModeB_writeBot_hasAddrHop :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {u C τ_u t_u v_sub},
          (SymHole.anonHole u C).read? Ω = some v_sub →
          C.insideLoanShr = false → C ≠ .hole →
          wit.anonTy? u = some τ_u → wit.anonApp? u = some t_u →
          ((∃ ℓ ty, v_sub = .borrowShr ℓ ty) ∨ (∃ ℓ ty, v_sub = .borrowRes ℓ ty) ∨
            (∃ ty, v_sub = .borrowFake ty) ∨ (∃ ℓ v_in, v_sub = .borrowMut ℓ v_in)) →
          cbHasAddrHop C = true⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#4`: `RootShrShadowed` survival when `SymHoleHostedLoanShr Ω ℓ` and all borrows of `ℓ` vanish. -/
  shadowed_end_bor :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {Ω' : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy},
          h_bor.read? Ω = some (.borrowShr ℓ ty) →
          h_bor.write? Ω (.bot (.ref .erased ty .Shared)) = some Ω' →
          SymHoleHostedLoanShr Ω ℓ →
          SymStateContainsBorrowShr Ω' ℓ ∨
            RootShrShadowed sc.env.krate wit.S.ownsSnapFn Ω' wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs
              ℓ (wit.L ℓ) wit.complSyms⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#4`: Dynamic `&'static T` loan disjointness from local ledger physical loans. -/
  symDynStatPhysDisj :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {ℓ : LLBC.Loan},
          (∃ symTy, Ω.getStaticLoan? ℓ = some symTy) →
          (∀ gid e, sc.sglobSig gid = some e → e.loanId ≠ ℓ) →
          ∀ e ∈ wit.ledger.entries, wit.L ℓ ≠ e.ℓ_phys⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#1/#2/#3/Nested`: Live `Γ_symB` entries hold no `.borrowShr`/`.borrowRes` when `¬ Ω.containsBorrowShrRes ℓ`. -/
  symB_no_ended_bsr :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {ℓ : LLBC.Loan}, ¬ Ω.containsBorrowShrRes ℓ →
          ∀ σ e, Ω.containsSymB σ → wit.Γ_symB.get? σ = some e →
            e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#1/#3/Nested`: Ledger snapshot alignment, loan-freedom, `ownsSnap`, `.boxDerefPtr` freedom, Mode-A,
      and `s.t_app.ownPlace` conversion. -/
  localLedger_snap_ty_align :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {e} (_he : e ∈ wit.ledger.entries),
          boxDerefPtrPlacesInVal e.snap = [] ∧
          e.snap.hasLoans = false ∧
          (e.pin.ownsSnap = true → e.snap.hasBorrows = false) ∧
          (∀ {h : SymHole} {τ_sub : SymTy},
            h.read? Ω = some (.loanShr e.ℓ_root e.snap) →
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h = some τ_sub →
            e.τ_snap.eqUpToErasedRegions τ_sub = true) ∧
          (∀ {u : LLBC.Unnamed} {C : SymValCtx},
            wit.anonApp? u = none → (SymHole.anonHole u C).read? Ω = some (.loanShr e.ℓ_root e.snap) →
            e.snap.hasMutBorrow = false ∧ C.insideBorrowMut = false) ∧
          (∀ {s : LocalShrSidecarEntry T GF Eff pc sc.env γt}, s ∈ wit.localShrSide.entries → s.ℓ_root = e.ℓ_root →
            ∀ {τ_sub : SymTy} {t_sub : TyApp} (p? : Option MrPlace) (v' : LLBCVal),
              SymTyAppCompat sc.env τ_sub t_sub → e.τ_snap.eqUpToErasedRegions τ_sub = true →
              ShareRel v' s.pin.valLlbc →
              ((evalTyAppPreds sc.env.hκ.toInstCtx s.t_app).ownPlace γt s.place v' ⊢@{IProp GF}
                (match p? with
                 | some p_w => ⌜p_w = s.place⌝ ∗ (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownPlace γt p_w v'
                 | none => (evalTyAppPreds sc.env.hκ.toInstCtx t_sub).ownNoAddr γt v')))⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#3`: Two-phase `activateResBor` context, place-predicate conversion, & unsized-coercion bridge. -/
  activateResBor_compat :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {Ω₁ Ω₂ Ω₃ Ω' : SymState}
          {h_loan h_bor : SymHole} {ℓ : LLBC.Loan} {ty_bor ty_loan : SymTy} {v v_bor : SymVal}
          (e : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
            wit.F_loc wit.F_anon wit.F_abs wit.complSyms),
          h_loan.read? Ω = some (.loanShr ℓ v) → h_bor.read? Ω = some (.borrowRes ℓ ty_bor) →
          e ∈ wit.ledger.entries → e.ℓ_root = ℓ →
          ((ty_loan = ty_bor ∧ v_bor = v) ∨
            (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
              v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true)) →
          h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁ →
          h_loan.write? Ω₁ v = some Ω₂ →
          h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃ →
          h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω' →
          boxDerefPtrPlacesInVal v_bor = [] ∧
          e.τ_snap.eqUpToErasedRegions ty_loan = true ∧
          (∀ τ_bor_hole ρ innerTy,
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor_hole →
            ovsStripPatternsCore τ_bor_hole = .ref ρ innerTy .Mut →
            ty_bor.eqUpToErasedRegions innerTy = true) ∧
          (∀ (p : MrPlace) (v' : LLBCVal) (t_in : TyApp),
            (SymTyAppCompat sc.env ty_bor t_in →
              ownValPlace sc.env.hκ.toInstCtx γt p e.polyTy v' ⊢@{IProp GF}
                (evalTyAppPreds sc.env.hκ.toInstCtx t_in).ownPlace γt p v') ∧
            (∀ I : SemTyInterp T GF pc, sc.env.resolveSem? ty_bor = some I →
              ownValPlace sc.env.hκ.toInstCtx γt p e.polyTy v' ⊢@{IProp GF} I.ownPlace γt p v') ∧
            (∀ H : HiTyRel T GF Eff pc, sc.env.resolve? ty_bor = some H →
              ownValPlace sc.env.hκ.toInstCtx γt p e.polyTy v' ⊢@{IProp GF} H.semInterp.ownPlace γt p v')) ∧
          (∀ u C τ_bor_hole ρ innerTy,
            h_bor = .anonHole u C → wit.anonApp? u = none →
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor_hole →
            ovsStripPatternsCore τ_bor_hole = .ref ρ innerTy .Mut →
            v_bor.hasMutBorrow = false ∧
            (isUnsizedTarget sc.env innerTy = true ∨ (sc.env.resolve? innerTy).isSome = true) ∧
            (∃ a_in : sc.ctx.carrier innerTy,
              EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals v_bor innerTy a_in ∧
              SlotCarrierBridgeRel sc.env sc.ctx sc.bridge innerTy a_in)) ∧
          (ty_loan = ty_bor → isUnsizedTarget sc.env ty_bor = true →
            (∃ I : SemTyInterp T GF pc, sc.env.resolveSem? ty_bor = some I) ∧
            (∀ vs, e.pin.valLlbc ≠ .array vs)) ∧
          (∀ elemTy elemTy' elemTy₀ es,
            ty_bor = .slice elemTy' → ty_loan = .array elemTy es.length →
            v = .array elemTy₀ es → v_bor = .slice elemTy₀ es →
            elemTy'.eqUpToErasedRegions elemTy = true ∧
            ∃ (I_slice : SemTyInterp T GF pc)
              (arrPty elemPty : PolyTyId) (arrRty : ResolvedTy) (count : PolyConst)
              (I_elem : SemTyInterp T GF pc) (_br : SliceSemBridge pc I_elem I_slice),
              sc.env.resolveSem? (.slice elemTy') = some I_slice ∧
              e.polyTy = arrPty ∧
              sc.env.hκ.toInstCtx.resolvePoly? arrPty false 64 = .ok arrRty ∧
              getPolyTy? pc.bundle arrPty = .ok (.Array elemPty count) ∧
              sc.env.hκ.toInstCtx.resolvePoly? elemPty false 64 = .ok I_elem.resolvedTy ∧
              arrRty.ty = .Array I_elem.resolvedTy.ty (Int.ofNat es.length) ∧
              I_slice.resolvedTy.ty = .Slice I_elem.resolvedTy.ty ∧
              (∀ γt' p' v', ownValPlace sc.env.hκ.toInstCtx γt' p' elemPty v' ⊢@{IProp GF}
                I_elem.ownPlace γt' p' v') ∧
              e.place.ptr.thin_pointer.addr ≠ 0) ∧
          (UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω → UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#2`: `absHole` `endShrLoan` `AbsShrSidecar` / `SymBShrReachableShadowed` alignment (`[P1-3b]`). -/
  absSide_snap_and_dag_align :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {aid : AbsId} {A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal}
          {pre suf : List AbsProjEntry},
          Ω.findAbs? aid = some A →
          A.entries = pre ++ [.loanShr ℓ snap] ++ suf →
          ¬ Ω.containsBorrowShrRes ℓ →
          SymBShrReachableShadowed sc.env.krate (fun ℓ₀ => wit.S.ownsSnapFn (wit.L ℓ₀)) Ω wit.Γ_symB id wit.F_abs ℓ ℓ wit.complSyms ∧
          (A.canEnd = false → valToAbsEntries? snap = some [] ∧ snap.hasNoSymB = true ∧
            ∀ s ∈ wit.absShrSide.entries, s.ℓ_root = ℓ → s.snap = snap) ∧
          (A.canEnd = true →
            ∀ s ∈ wit.absShrSide.entries, s.aid = aid → s.ℓ_root = ℓ →
              s.snap = snap ∧ snap.hasNoSymB = true ∧
              (s.topLevelOnly = false →
                snap.hasLoans = false ∧ snap.hasMutBorrow = false ∧ snap.hasNoSymB = true ∧
                (s.pin.ownsSnap = true → snap.hasBorrows = false) ∧
                (∀ ℓ₀, snap.containsLoan ℓ₀ = true → wit.L ℓ₀ = s.L₀ ℓ₀) ∧
                (∀ σ, snap.containsSym σ = true → wit.Γ.get? σ = s.Γ₀.get? σ) ∧
                (∀ σ, snap.containsSymB σ = true → wit.Γ_symB.get? σ = s.Γ_symB₀.get? σ) ∧
                (∀ ℓ₀, (snap.containsLoanShr ℓ₀ = true ∨ snap.containsBorrowShrRes ℓ₀ = true) →
                  wit.S.get? (wit.L ℓ₀) = s.S₀.get? (s.L₀ ℓ₀))))⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#8/#9/#10`: Mode-A `.anonHole`, `[P0-ENDMUT-BOXPTR]` `noBoxDerefIntoMutHole`, & slice-length alignment. -/
  endMutLoanLocal_compat :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {Ω₁ Ω' : SymState} {hl h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal},
          hl.read? Ω = some (.loanMut ℓ ty) →
          h_bor.read? Ω = some (.borrowMut ℓ v_in) →
          hl.insideLoanShr = false → h_bor.insideBorrowMut = false → h_bor.insideLoanShr = false →
          v_in.canEndMutBor = true →
          coerceEndedMutVal ty v_in = some v_out →
          h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
          hl.write? Ω₁ v_out = some Ω' →
          boxDerefPtrPlacesInVal v_out = [] ∧
          noBoxDerefIntoMutHole Ω h_bor = true ∧
          (∀ τ_bor ρ innerTy,
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
            ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
            ty.eqUpToErasedRegions innerTy = true ∨
              (∃ elemTy elemTy' len, ty = .array elemTy len ∧
                ovsStripPatternsCore innerTy = .slice elemTy' ∧
                elemTy'.eqUpToErasedRegions elemTy = true)) ∧
          (∀ τ_loan, csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? hl = some τ_loan →
            ty.eqUpToErasedRegions τ_loan = true) ∧
          isUnsizedTarget sc.env ty = false ∧
          (∀ (elemTy : SymTy) (len : Nat) (τ_bor : SymTy) (ρ : RegionVar) (innerTy : SymTy)
              (I_slice : SemTyInterp T GF pc) (p_w : MrPlace) (vs : List LLBCVal),
            ty = .array elemTy len →
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
            ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
            (sc.env.resolveSem? innerTy = some I_slice →
              (I_slice.ownPlace γt p_w (.slice vs) ⊢@{IProp GF} ⌜vs.length = len⌝) ∧
              (∀ σ₀ τ₀, v_in = .sym σ₀ τ₀ ∨ v_in = .symB σ₀ τ₀ → ∃ el₀, τ₀ = .slice el₀))) ∧
          (∀ u C, h_bor = .anonHole u C → wit.anonApp? u = none →
            C.insideBorrowMut = false ∧ v_in.hasMutBorrow = false ∧
            (∀ τ_bor ρ innerTy,
              csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
              ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
              isUnsizedTarget sc.env innerTy = true ∨ (sc.env.resolve? innerTy).isSome = true)) ∧
          (∀ u C, hl = .anonHole u C → (wit.anonApp? u).isSome = true) ∧
          (∀ elemTy len p_l, ty = .array elemTy len →
            (((wit.L ℓ) ↦addr p_l) ⊢@{IProp GF} ⌜p_l.ptr.metadata = none⌝)) ∧
          (∀ elemTy elemTy' len σ, ty = .array elemTy len →
            (v_in = .sym σ (.slice elemTy') ∨ v_in = .symB σ (.slice elemTy')) →
            elemTy'.eqUpToRegions elemTy = true ∧ elemTy'.eqUpToErasedRegions elemTy = true ∧
            (∀ a_sl : sc.ctx.carrier (.slice elemTy'),
              env_exec.vals σ (.slice elemTy') = some a_sl →
              (cast (sc.ctx.carrier_slice elemTy') a_sl).length = len) ∧
            (∃ H_arr' : HiTyRel T GF Eff pc, sc.env.resolve? (.array elemTy' len) = some H_arr') ∧
            (∃ H_arr : HiTyRel T GF Eff pc, sc.env.resolve? (.array elemTy len) = some H_arr) ∧
            (∀ e σ_e τ_b, v_in = .symB σ (.slice elemTy') → wit.Γ_symB.get? σ = some e →
              e.valSym = .sym σ_e τ_b → ¬ Ω.containsSym σ_e ∧
              e.origTy = .slice elemTy' ∧
              (∀ τ₀, ¬ e.inner.ContainsPlainSymTy σ_e τ₀) ∧
              ∀ σ₂ e₂, σ₂ ≠ σ → Ω.containsSymB σ₂ → wit.Γ_symB.get? σ₂ = some e₂ →
              e₂.valSym.containsSym σ_e = false ∧ e₂.inner.containsPlainSym σ_e = false)) ∧
          (UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω → UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin
  /-- `#11`: Mode-A `.anonHole`, `[P0-ENDMUT-BOXPTR]` `noBoxDerefIntoMutHole`, `EvalSymVal`, & `UnsizeReadyInv`
      alignment for `endMutLoanAbs`. -/
  endMutLoanAbs_compat :
    ∀ {extPin γt γf fr Ω env_exec wit},
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin ⊢@{IProp GF}
        ⌜∀ {Ω₁ Ω' : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx}
          {h_bor : SymHole} {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal},
          (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanMut ℓ ty) →
          h_bor.read? Ω = some (.borrowMut ℓ v_in) →
          h_bor.insideBorrowMut = false → h_bor.insideLoanShr = false →
          v_in.isPlain = true →
          coerceEndedMutVal ty v_in = some v_out →
          h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁ →
          (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω₁ v_out = some Ω' →
          boxDerefPtrPlacesInVal v_out = [] ∧
          noBoxDerefIntoMutHole Ω h_bor = true ∧
          (∃ H : HiTyRel T GF Eff pc, sc.env.resolve? ty = some H) ∧
          (∃ a_l1 : sc.ctx.carrier ty,
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v_in ty a_l1) ∧
          (match ovsStripPatternsCore ty with
           | .slice _ => wit.U (wit.L ℓ) = none ∧
             ∀ p_t, (((wit.L ℓ) ↦addr p_t) ⊢@{IProp GF} ⌜p_t.ptr.metadata.isSome = true⌝)
           | _ => True) ∧
          (∀ τ_bor ρ innerTy,
            csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_bor →
            ovsStripPatternsCore τ_bor = .ref ρ innerTy .Mut →
            ty.eqUpToErasedRegions innerTy = true) ∧
          (∀ u C_b, h_bor = .anonHole u C_b → wit.anonApp? u = none →
            C_b.insideBorrowMut = false ∧ v_in.hasMutBorrow = false) ∧
          (CharonWireCoherent Ω env_exec.innerOrigin wit.ectx →
            CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx) ∧
          (UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω → UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω')⌝ ∗
        CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin

end Post48DeltaSection

end Aeneas.IrisWP