/-
  Phase-2 Shared-Borrow Lifecycle Concrete Transports (`#1`, `#2`, `#3`, & `Nested`)
  (`Aeneas.IrisWP.CharonStateOpsBorrowsShr`, Milestone `M48`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrAux` (`≤ 3,450` LoC,
  `0` `sorry`, `0` banned tokens):
  - **Section 2 (`#1`: `borrows_endShrLoan_symHole_transport`)**:
      Concrete `CharonStateInterpBody ... wit extPin₁ -∗ LUpd1 ... (CharonStateInterp ... Ω' env_exec extPin₂)`
      for `ReorgOneWithEnv.endShrLoan` on `.symHole h` (`h.insideLoanShr = false`), handling
      `localHole x C`, Mode-A `anonHole u C`, and Mode-B `anonHole u C`.
  - **Section 3 (`#2`: `borrows_endShrLoan_absHole_transport`)**:
      Unconditional `C = .hole` proof (`cs_absHole_read?_loanShr_eq_hole`), `A.canEnd = false` 3-way
      retirement (`extShrRetired` ∨ `cancelledFracSym ≠ 0` ∨ `retLoans`), and `A.canEnd = true`
      `AbsShrSidecar` 0-step unshare + `cs_absHole_splice_state`.
  - **Section 4 (`#3`: `borrows_activateResBor_transport`)**:
      Two-phase `.borrowRes ℓ ty_bor` + `.loanShr ℓ v` → `.borrowMut ℓ v_bor` + `.loanMut ℓ ty_loan`
      (`CharonStateInterpBody_activateResBor_extract` + `OwnValLoanFrac_unsize_array_to_slice_mut`).
  - **Section 5 (`Nested`: `borrows_endShrLoan_nested_transport`)**:
      Unconditional `.absHole` impossibility (`noNestedInAbs`) and `SymHole` ancestor contradiction
      (`nested_ancestors_noLoans`).
  - **Section 6**: Silent kernel sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsShrAct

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

/-! ## Section 2 (`#1`): Concrete `endShrLoan` on `.symHole h` (`h.insideLoanShr = false`) -/

section EndShrLoanSymHoleTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cs_shr_plug_ctx_preserve_mutCompat (v_old v_new : SymVal)
    (hmc : ∀ ℓ₀ τ₂, valLoanMutCompat ℓ₀ τ₂ v_old = true → valLoanMutCompat ℓ₀ τ₂ v_new = true) :
    ∀ ℓ₀ τ₂ (C : SymValCtx),
      valLoanMutCompat ℓ₀ τ₂ (C.plug v_old) = true →
      valLoanMutCompat ℓ₀ τ₂ (C.plug v_new) = true := by
  intro ℓ₀ τ₂ C h0
  induction C with
  | hole => exact hmc ℓ₀ τ₂ h0
  | box _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h0
  | borrowMut _ _ ih =>
    simp only [SymValCtx.plug, valLoanMutCompat, Bool.and_eq_true] at h0 ⊢; exact ⟨h0.1, ih h0.2⟩
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    have hall : ∀ xs : List SymVal, valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
      intro xs; induction xs with | nil => simp [valListLoanMutCompat] | cons z zs ihz => simp [valListLoanMutCompat, ihz]
    simp only [SymValCtx.plug, valLoanMutCompat] at h0 ⊢; rw [hall] at h0 ⊢
    intro f hf; simp only [List.mem_append, List.mem_cons] at hf
    rcases hf with hp | rfl | hp
    · exact h0 f (List.mem_append_left _ hp)
    · exact ih (h0 _ (by simp))
    · exact h0 f (List.mem_append_right _ (.tail _ hp))

private theorem cs_plug_hasLoans_sub (hsub_l : ∀ ℓ₀, v_new.containsLoan ℓ₀ = true → v_old.containsLoan ℓ₀ = true) :
    ∀ (C : SymValCtx) ℓ₀, (C.plug v_new).containsLoan ℓ₀ = true → (C.plug v_old).containsLoan ℓ₀ = true := by
  intro C ℓ₀ hc
  have hm := (mem_loansInVal_plug C v_new ℓ₀).mp ((mem_loansInVal_iff ℓ₀ _).mpr hc)
  exact (mem_loansInVal_iff ℓ₀ _).mp ((mem_loansInVal_plug C v_old ℓ₀).mpr
    (hm.imp id fun h => (mem_loansInVal_iff ℓ₀ v_old).mpr (hsub_l ℓ₀ ((mem_loansInVal_iff ℓ₀ v_new).mp h))))

private theorem cs_plug_hasMut_sub (hsub_lm : ∀ ℓ₀, v_new.containsLoanMut ℓ₀ = true → v_old.containsLoanMut ℓ₀ = true) :
    ∀ (C : SymValCtx) ℓ₀, (C.plug v_new).containsLoanMut ℓ₀ = true → (C.plug v_old).containsLoanMut ℓ₀ = true := by
  intro C ℓ₀ hc
  have hm := (mem_mutLoansInVal_plug C v_new ℓ₀).mp ((mem_mutLoansInVal_iff ℓ₀ _).mpr hc)
  exact (mem_mutLoansInVal_iff ℓ₀ _).mp ((mem_mutLoansInVal_plug C v_old ℓ₀).mpr
    (hm.imp id fun h => (mem_mutLoansInVal_iff ℓ₀ v_old).mpr (hsub_lm ℓ₀ ((mem_mutLoansInVal_iff ℓ₀ v_new).mp h))))

private theorem cs_evalSymVal_hole_write_guarded
    {opaqueAdts : List TypeDeclId} {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {Γ : SymValEnv ctx}
    (hstat : Ω'.staticLoans = Ω.staticLoans)
    (hshr_pres : ∀ ℓ t₁ snap,
      findLoanShr? Ω ℓ = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ snap) →
      (∃ t₂, findLoanShr? Ω' ℓ = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ snap)) ∨
        ¬ Ω'.containsBorrowShrRes ℓ) :
    ∀ {v : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → Ω'.containsBorrowShrRes ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ v τ a →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ v τ a := by
  have hread_res' : ∀ {t : SymReadTarget} {ℓ' : LLBC.Loan} {snap : SymVal} {ℓ₀ : LLBC.Loan},
      t.isHoleTarget = true → t.read? Ω' = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := by
    intro t ℓ' snap ℓ₀ ht hr hs
    have hc_plug : ∀ (C : SymValCtx) (v : SymVal), C.extract? v = some (.loanShr ℓ' snap) →
        v.containsBorrowShrRes ℓ₀ = true := by
      intro C v hex; induction C generalizing v with
      | hole => simp only [SymValCtx.extract?_hole, Option.some.injEq] at hex; subst hex; simpa [SymVal.containsBorrowShrRes] using hs
      | box _ ih => cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction; simpa [SymVal.containsBorrowShrRes] using ih _ hex
      | borrowMut _ _ ih | loanShr _ _ ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction; split at hex <;> try contradiction
        simpa [SymVal.containsBorrowShrRes] using ih _ hex
      | tuple _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction
        all_goals
          try (split at hex <;> try contradiction)
          simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
          rcases hex with ⟨mid, rfl, hm⟩
          simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨mid, by simp, ih _ hm⟩
      | variant _ _ _ _ _ _ ih =>
        cases v <;> simp only [SymValCtx.extract?] at hex <;> try contradiction; split at hex <;> try contradiction
        simp only [Option.bind_eq_some_iff, matchListAround?_eq_some_iff] at hex
        rcases hex with ⟨mid, rfl, hm⟩
        simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨mid, by simp, ih _ hm⟩
    cases t with
    | symHole sh => cases sh with
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hx : Ω'.getLocal? x <;> simp only [hx] at hr <;> try contradiction
        rename_i sl; cases sl <;> simp only at hr <;> try contradiction
        exact Or.inl ⟨x, _, hx, hc_plug C _ hr⟩
      | anonHole u C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hr
        cases hu : Ω'.getAnon? u <;> simp only [hu] at hr <;> try contradiction
        exact Or.inr (Or.inl ⟨u, _, hu, hc_plug C _ hr⟩)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hr
      cases hfa : Ω'.findAbs? aid <;> simp only [hfa] at hr <;> try contradiction
      rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hr <;> try contradiction
      rename_i e; simp only [Option.bind_eq_some_iff] at hr; rcases hr with ⟨v, hv, hex⟩
      refine Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, List.any_eq_true.mpr ⟨e, List.mem_of_getElem? he, ?_⟩⟩)
      cases e with
      | borrowMut _ _ | loanShr _ _ => simp only [AbsProjEntry.val?, Option.some.injEq] at hv; subst hv; simpa [AbsProjEntry.containsBorrowShrRes, SymVal.containsBorrowShrRes] using hc_plug C _ hex
      | _ => simp [AbsProjEntry.val?] at hv
    | staticLoan _ _ _ | global _ _ => simp only [SymReadTarget.isHoleTarget] at ht; cases ht
  intro v τ a hbv hev
  exact EvalSymVal.rec
    (motive_1 := fun w τ₀ a₀ _ => (∀ ℓ, w.containsBorrowShrRes ℓ = true → Ω'.containsBorrowShrRes ℓ) →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' Γ w τ₀ a₀)
    (motive_2 := fun ws el as' _ => (∀ w ∈ ws, ∀ ℓ, w.containsBorrowShrRes ℓ = true → Ω'.containsBorrowShrRes ℓ) →
      EvalSymValList krate opaqueAdts ctx sglobSig Ω' Γ ws el as')
    (motive_3 := fun ws τs tup _ => (∀ w ∈ ws, ∀ ℓ, w.containsBorrowShrRes ℓ = true → Ω'.containsBorrowShrRes ℓ) →
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω' Γ ws τs tup)
    (fun b _ => .bool b) (fun uty n u hu _ => .uint uty n u hu) (fun ity n i hi _ => .sint ity n i hi)
    (fun c _ => .char c) (fun hfp heq _ => .fnDef hfp heq) (fun hty heq _ => .boxDerefPtr hty heq)
    (fun hg hty heq _ => .sym hg hty heq) (fun hg hty heq _ => .symB hg hty heq)
    (fun hg hty heq _ => .symSliceAsArray hg hty heq) (fun hg hty heq _ => .symBSliceAsArray hg hty heq)
    (fun _ ih hb => .box (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun _ ih hb => .borrowMut (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun {ℓ} _ _ _ _ hf ht hr _ ih hb =>
      (hshr_pres ℓ _ _ hf ht hr).elim
        (fun ⟨t₂, hf₂, ht₂, hr₂⟩ => .borrowShrLocal hf₂ ht₂ hr₂ (ih fun ℓ' hc => hread_res' ht₂ hr₂ hc))
        (fun hn' => absurd (hb ℓ (by simp [SymVal.containsBorrowShrRes])) hn'))
    (fun {ℓ} _ _ _ _ hf ht hr _ ih hb =>
      (hshr_pres ℓ _ _ hf ht hr).elim
        (fun ⟨t₂, hf₂, ht₂, hr₂⟩ => .borrowRes hf₂ ht₂ hr₂ (ih fun ℓ' hc => hread_res' ht₂ hr₂ hc))
        (fun hn' => absurd (hb ℓ (by simp [SymVal.containsBorrowShrRes])) hn'))
    (fun hs hl hty heq _ => .borrowShrStatic hs hl hty heq)
    (fun hs hnot hget hty heq _ => .borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat] using hs) hnot hget hty heq)
    (fun _ ih hb => .loanShr (ih fun ℓ hc => hb ℓ (by simpa [SymVal.containsBorrowShrRes] using hc)))
    (fun hty hlen _ ih hb => .array hty hlen (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)))
    (fun hty _ ih hb => .slice hty (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)))
    (fun hty _ ih hb => .arrayAsSlice hty (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)))
    (fun hty hlen _ ih hb => .sliceAsArray hty hlen (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)))
    (fun _ heq ha ih hb => .tuple (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)) heq ha)
    (fun _ heq ih hb => .pattern (ih hb) heq)
    (fun hfl _ hpk ih hb => .structAdt hfl (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)) hpk)
    (fun hfl _ hpk ih hb => .enumAdt hfl (ih fun f hf ℓ hc => hb ℓ (by
      simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hc⟩)) hpk)
    (fun elemTy _ => .nil elemTy)
    (fun _ _ ih1 ih2 hb => .cons (ih1 (hb _ (.head _))) (ih2 fun z hz => hb z (.tail _ hz)))
    (fun _ => .nil)
    (fun _ ih hb => .single (ih (hb _ (.head _))))
    (fun _ _ ih1 ih2 hb => .cons (ih1 (hb _ (.head _))) (ih2 fun z hz => hb z (.tail _ hz)))
    hev hbv

private theorem cs_hasResBorrow_false_of_hasBorrows_false :
    ∀ {v : SymVal}, v.hasBorrows = false → v.hasResBorrow = false :=
  fun hb => srelWF_hasResBorrow_false_of_hasBorrows_false hb

private theorem cs_ownValLoanFrac_ne_bot_of_ne_hole
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    (v_hole : SymVal) :
    ∀ τ : SymTy, OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ .bot ⊢@{IProp GF} ⌜False⌝ := by
  intro τ
  induction τ with
  | pattern base pat ih =>
    have hnot : ∀ t ℓ' σ snap, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ' t ∧
        C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
        C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ' snap := fun t ℓ' σ snap => by
      cases C with
      | hole => exact absurd rfl hne
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
      | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
    exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat .bot hnot).1.trans ih
  | _ =>
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      all_goals try (iintro %hf; exact False.elim hf)
      all_goals (repeat (first | split | exact (by iintro %hf; exact False.elim hf)))
    | borrowMut ℓ C_i =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      repeat (first | split | exact (by iintro %hf; exact False.elim hf))
      iintro ⟨%ℓ_w, %p', %v_in, %hf, _⟩; cases hf

private theorem cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr (krate : Crate) :
    ∀ C τ, csCtxTargetTy? krate C τ = cbCtxTargetTy? krate C τ
  | .hole, _ | .loanShr _ _, _ => rfl
  | .box C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]
  | .borrowMut _ C_i, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]
  | .tuple pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]
  | .variant tid vid disc pre C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]
  | .array _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?, SymCtxStepTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]
  | .slice _ _ C_i _, τ => by
    simp only [csCtxTargetTy?, cbCtxTargetTy?]
    cases ovsStripPatternsCore τ <;> simp [cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr krate C_i]

private theorem cs_ownNoAddr_loanShr_false_shr
    {env : HiTypeEnv T GF Eff pc} {γt : LLBCThreadId} {τ : SymTy} {t : TyApp}
    (hcomp : SymTyAppCompat env τ t) (ℓ : LLBC.Loan) (u : LLBCVal) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt (.loanShr ℓ u) ⊢@{IProp GF} ⌜False⌝ := by
  induction hcomp with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt (.loanShr ℓ u)
    exact h1.1.trans ih
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hf _ _ ih =>
    have h1 := evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt (.loanShr ℓ u)
    iintro H; iapply ih; iapply (hf γt (.loanShr ℓ u)).1; rw [← h1]; iexact H
  | patternPoly _ _ _ _ _ _ _ hf _ _ ih =>
    exact (hf γt (.loanShr ℓ u)).1.trans ih
  | patternSym _ _ ih => exact ih
  | @hiResolved _ _ _ H rty _ _ _ hsz_hi hres_t hty hpt _ hna _ =>
    iintro Hn
    have H1 := (hna γt (.loanShr ℓ u)).1 $$ Hn
    exact (H.semInterp.ownNoAddr_iff γt (.loanShr ℓ u)).1.trans
      (by iintro %hf; exact False.elim hf) $$ H1
  | structTuple hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ | structAdt _ hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ _
  | enumAdt hres hrl htrs hgp _ _ _ _ _ _ _ _ _ _ _ | array hres hrl htrs hgp _ _ _ _ _ _ _ _ _
  | refMut hres hrl htrs hgp _ _ | box hres hrl htrs hgp _ _ | adtBox hres hrl htrs hgp _ _ _ _ _ _ _ _
  | refShr hres hrl htrs hgp _ _ | rawPtr hres hrl htrs hgp _ _ | fnPtr hres hrl htrs hgp _ _
  | never hres hrl htrs hgp _ | slice hres hrl htrs hgp _ _ | unsafeCell _ _ hres hrl htrs hgp _ _ _ _ _ _ _ =>
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]
    conv => lhs; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro %hf; exact False.elim hf

private theorem cs_plug_symValContainsBorrowShrLeaf_fwd_of_ne
    {C : SymValCtx} {v_old v_new : SymVal} {ℓ : LLBC.Loan}
    (hv : ¬ symValContainsBorrowShrLeaf ℓ v_old) :
    symValContainsBorrowShrLeaf ℓ (C.plug v_old) → symValContainsBorrowShrLeaf ℓ (C.plug v_new) := by
  induction C with
  | hole => exact fun h => absurd h hv
  | box _ ih => intro h; cases h with | box h' => exact .box (ih h')
  | borrowMut _ _ ih => intro h; cases h with | borrowMut h' => exact .borrowMut (ih h')
  | loanShr _ _ ih => intro h; cases h with | loanShr h' => exact .loanShr (ih h')
  | tuple pre _ post ih =>
    intro h; cases h with | tuple hm h' =>
      rcases List.mem_append.mp hm with hp | hr
      · exact .tuple (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hr with rfl | hq
        · exact .tuple (by simp) (ih h')
        · exact .tuple (List.mem_append_right _ (.tail _ hq)) h'
  | variant _ _ _ pre _ post ih =>
    intro h; cases h with | variant hm h' =>
      rcases List.mem_append.mp hm with hp | hr
      · exact .variant (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hr with rfl | hq
        · exact .variant (by simp) (ih h')
        · exact .variant (List.mem_append_right _ (.tail _ hq)) h'
  | array _ pre _ post ih =>
    intro h; cases h with | array hm h' =>
      rcases List.mem_append.mp hm with hp | hr
      · exact .array (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hr with rfl | hq
        · exact .array (by simp) (ih h')
        · exact .array (List.mem_append_right _ (.tail _ hq)) h'
  | slice _ pre _ post ih =>
    intro h; cases h with | slice hm h' =>
      rcases List.mem_append.mp hm with hp | hr
      · exact .slice (List.mem_append_left _ hp) h'
      · rcases List.mem_cons.mp hr with rfl | hq
        · exact .slice (by simp) (ih h')
        · exact .slice (List.mem_append_right _ (.tail _ hq)) h'

private theorem cs_exists_ctx_extract?_loanShr {ℓ : LLBC.Loan} :
    ∀ v : SymVal, v.containsLoanShr ℓ = true →
      ∃ (C : SymValCtx) (snap : SymVal), C.extract? v = some (.loanShr ℓ snap) := by
  intro v hc; induction v using SymVal.ind with
  | loanShr ℓ' snap ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · exact ⟨.hole, snap, rfl⟩
    · obtain ⟨C, sn, hext⟩ := ih hc'; exact ⟨.loanShr ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | borrowMut ℓ' _ ih =>
    obtain ⟨C, sn, hext⟩ := ih (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.borrowMut ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | box _ ih =>
    obtain ⟨C, sn, hext⟩ := ih (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.box C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | tuple fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.tuple pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | variant tid vid d fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.variant tid vid d pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | array et fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.array et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | slice et fs ih =>
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    obtain ⟨C, sn, hext⟩ := ih f hf hcf; obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.slice et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowShr _ _
  | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simp [SymVal.containsLoanShr] at hc

theorem borrows_endShrLoan_symHole_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h : SymHole) (ℓ : LLBC.Loan) (snap : SymVal)
    (hlook : h.read? Ω = some (.loanShr ℓ snap))
    (hnotInShr : h.insideLoanShr = false)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (hupd : h.write? Ω snap = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  unfold LUpd1 LUpd
  iintro Hbody Hframe Hpool
  icases delta.localLedger_snap_ty_align $$ Hbody with ⟨%hloc_align, Hbody⟩
  icases delta.symB_no_ended_bsr $$ Hbody with ⟨%hno_bsr_sb, Hbody⟩
  icases delta.holeCtxAdmissible $$ Hbody with ⟨%hadm_hole, Hbody⟩
  irevert Hbody; unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBF, hfAbsF, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    StateWF.reorgOne (ReorgOne.endShrLoan (h_loan := .symHole h) hlook hnoBor hnoSelf (fun _ h => by cases h) hupd) hwf
  have hnot_in' : ¬ Ω'.containsLoanShr ℓ :=
    cs_symHole_write?_containsLoanShr_false_of_self hwf hlook hnoSelf hupd
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    cs_extRootLoanMapInj_endShrLoan_symHole hinj hlook hupd
  have hsub := cs_symHole_write?_sub hlook hupd
    (fun _ hc => by simp [SymVal.containsLoan, hc])
    (fun _ hc => by simp [SymVal.containsLoanShr, hc])
    (fun _ hc => by simpa [SymVal.containsBorrowShrRes] using hc)
    (fun _ hc => by simpa [SymVal.containsSym] using hc)
    (fun _ hc => by simpa [SymVal.containsSymB] using hc)
    (fun _ _ hc => .loanShr hc) (fun _ _ hc => .loanShr hc)
    (fun _ _ hc => .loanShr hc) (fun _ _ hc => .loanShr hc)
    (fun _ _ hc => .loanShr hc)
  have habs := hsub.1
  have hstat := hsub.2.1
  have hhost : SymHoleHostedLoanShr Ω ℓ := ⟨h, snap, hlook⟩
  obtain ⟨e_in, he_mem, he_root⟩ := wit.ledger.covers ℓ hhost
  have halign := hloc_align he_mem
  have hsnap_eq : e_in.snap = snap :=
    cs_symHole_read?_loanShr_unique hwf (he_root ▸ e_in.hosted.choose_spec) hlook
  have hbdp0_snap : boxDerefPtrPlacesInVal snap = [] := hsnap_eq ▸ halign.1
  have hsnap_nl : snap.hasLoans = false := hsnap_eq ▸ halign.2.1
  have hos_nb : e_in.pin.ownsSnap = true → snap.hasBorrows = false := fun hos => hsnap_eq ▸ halign.2.2.1 hos
  have hos_nr : e_in.pin.ownsSnap = true → snap.hasResBorrow = false := fun hos =>
    cs_hasResBorrow_false_of_hasBorrows_false (hos_nb hos)
  have hnot_bsr' : ¬ Ω'.containsBorrowShrRes ℓ := fun hbr' =>
    hnoBor (hsub.2.2.2.2.2.2.2.2.1 ℓ hbr')
  have hshr_pres : ∀ ℓ₁ t₁ sn₁,
      findLoanShr? Ω ℓ₁ = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ₁ sn₁) →
      (∃ t₂, findLoanShr? Ω' ℓ₁ = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ₁ sn₁)) ∨
        (¬ Ω.containsBorrowShrRes ℓ₁ ∧ ¬ Ω'.containsBorrowShrRes ℓ₁ ∧
          ∀ σ e, Ω'.containsSymB σ → wit.Γ_symB.get? σ = some e →
            e.valSym.containsBorrowShrRes ℓ₁ = false ∧ e.inner.containsBorrowShrRes ℓ₁ = false) := by
    intro ℓ₁ t₁ sn₁ hf₁ ht₁ hr₁
    by_cases h1 : ℓ₁ = ℓ
    · subst h1; exact Or.inr ⟨hnoBor, hnot_bsr', hno_bsr_sb hnot_bsr'⟩
    · exact Or.inl (cs_findLoanShr?_endShrLoan_symHole hnotInShr hlook hupd ℓ₁ t₁ sn₁ h1 hf₁ ht₁ hr₁)
  have hsub_proj : ∀ σ r τ, SymStateProjTyAt Ω' σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · exact Or.inl ⟨B, habs ▸ hB, e, he, hm⟩
    · exact Or.inr ⟨hsub.2.2.2.2.1 _ hb, hreg⟩
  have hsub_lm : ∀ ℓ₀ ty, hasLoanMutAt Ω' ℓ₀ ty → hasLoanMutAt Ω ℓ₀ ty := fun ℓ₀ ty hm => by
    rcases hm with h1 | h2 | ⟨B, hB, e, he, hs⟩
    · exact Or.inl (by
        obtain ⟨x, v, hx, hcx⟩ := h1
        rcases cntWrite?_root_replace hlook hupd with ⟨y, _, _, hy, hr_eq, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
        · by_cases hxy : x = y
          · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
            exact ⟨x, _, hy, cs_plug_hasMut_sub (fun ℓ₁ hc => by simp [SymVal.containsLoanMut, hc]) h.ctx ℓ₀ hcx⟩
          · exact ⟨x, v, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx, hcx⟩
        · exact ⟨x, v, hx, hcx⟩)
    · exact Or.inr (Or.inl (by
        obtain ⟨u, v, hu, hcu⟩ := h2
        rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨w, _, _, hw, hr_eq, rfl⟩
        · exact ⟨u, v, hu, hcu⟩
        · by_cases huw : u = w
          · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
            exact ⟨u, _, hw, cs_plug_hasMut_sub (fun ℓ₁ hc => by simp [SymVal.containsLoanMut, hc]) h.ctx ℓ₀ hcu⟩
          · exact ⟨u, v, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu, hcu⟩))
    · exact Or.inr (Or.inr ⟨B, habs ▸ hB, e, he, hs⟩)
  have hsub_loans : ∀ ℓ₀, ℓ₀ ∈ Ω'.allLoans → ℓ₀ ∈ Ω.allLoans := fun ℓ₀ hl => by
    rw [mem_allLoans_iff_containsLoan] at hl ⊢
    rcases hl with ⟨x, v, hx, hc⟩ | ⟨u, v, hu, hc⟩ | hs | ⟨B, hB, hc⟩
    · rcases cntWrite?_root_replace hlook hupd with ⟨y, _, _, hy, hr_eq, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · by_cases hxy : x = y
        · subst hxy; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hx; subst hx
          exact Or.inl ⟨x, _, hy, cs_plug_hasLoans_sub (fun ℓ₁ hc' => by simp [SymVal.containsLoan, hc']) h.ctx ℓ₀ hc⟩
        · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)] at hx, hc⟩
      · exact Or.inl ⟨x, v, hx, hc⟩
    · rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨w, _, _, hw, hr_eq, rfl⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hc⟩)
      · by_cases huw : u = w
        · subst huw; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          exact Or.inr (Or.inl ⟨u, _, hw, cs_plug_hasLoans_sub (fun ℓ₁ hc' => by simp [SymVal.containsLoan, hc']) h.ctx ℓ₀ hc⟩)
        · exact Or.inr (Or.inl ⟨u, v, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hu, hc⟩)
    · exact Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hstat] using hs)))
    · exact Or.inr (Or.inr (Or.inr ⟨B, habs ▸ hB, hc⟩))
  have hcoh' := cs_symEnvCoherence_of_hole_write hcoh hlook hupd
    hsub.2.2.2.1 hsub.2.2.2.2.1 hsub.2.2.2.2.2.1
    (fun _ _ h' => cs_symHoleHostedLoanShr_snap_sub hlook hnotInShr hupd (fun _ _ C₂ hc => ⟨.loanShr ℓ C₂, hc⟩) h')
    hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hshr_pres
  have huns' := cs_unsizeReadyInv_of_hole_write huns hupd hsub_loans hsub_lm
  have hsbLeaf' := os_symBLeafCoherent_congr_merge rfl hsub.2.2.1 hsub.2.2.2.2.2.1 hsbLeaf
  have hdag_upd : InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
      wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag sc.env sc.ctx sc.bridge sc.MSpecs wit.L wit.Γ wit.Γ_symB wit.S γt
        wit.slotRes wit.U wit.ectx wit.edges wit.F_abs Ω' env_exec :=
    cs_interpAbsDag_of_hole_write hlook hupd hsub_proj hsub_lm hsub_loans
      (cs_shr_plug_ctx_preserve_mutCompat (.loanShr ℓ snap) snap fun ℓ₀ τ₂ hmc => by
        simpa [valLoanMutCompat] using hmc)
  ihave Hdag' := hdag_upd $$ Hdag
  let F_hole := match h with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C
  let F_hole' : BorShrFracMap :=
    if e_in.pin.ownsSnap then e_in.F_snap else F_hole.atInner
  let F_loc' : LocalId → BorShrFracMap := match h with
    | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C F_hole' else wit.F_loc y
    | .anonHole _ _ => wit.F_loc
  let F_anon' : LLBC.Unnamed → BorShrFracMap := match h with
    | .localHole _ _ => wit.F_anon
    | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C F_hole' else wit.F_anon w
  have hL_eq : wit.L ℓ = e_in.ℓ_phys := he_root ▸ e_in.hL
  have hS_ℓ : wit.S.get? (wit.L ℓ) = some e_in.pin := hL_eq ▸ e_in.hS
  have hos_eq : wit.S.ownsSnapFn (wit.L ℓ) = e_in.pin.ownsSnap := by simp [ShrLoanPin.ownsSnapFn, hS_ℓ]
  have hshift_eq : ∀ ℓ_p,
      valShrFracSum wit.S.ownsSnapFn wit.L F_hole' ℓ_p snap =
      valShrFracSum wit.S.ownsSnapFn wit.L F_hole ℓ_p (.loanShr ℓ snap) := fun ℓ_p => by
    rw [valShrFracSum.eq_def (v := .loanShr ℓ snap), hos_eq]
    dsimp only [F_hole']; cases hos : e_in.pin.ownsSnap
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      exact cs_valShrFracSum_eq_zero_of_noLoans_noBorrows wit.S.ownsSnapFn wit.L ℓ_p e_in.F_snap snap
        hsnap_nl (hos_nb hos)
  have hsymB_in_eq : ∀ ℓ_r,
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_r (.loanShr ℓ snap) =
      valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_r snap := fun ℓ_r => by
    rw [valSymBShrFracSum.eq_def (v := .loanShr ℓ snap), hos_eq]
    cases hos : e_in.pin.ownsSnap
    · simp
    · simp only [↓reduceIte]
      exact (cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_r snap
        hsnap_nl (hos_nb hos)).symm
  have hphys_eq : ∀ ℓ_p,
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω' wit.Γ_symB wit.L F_loc' F_anon' wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun ℓ_p => by
    have hsw := cs_stateShrFracSumPhys_write_hole wit.S.ownsSnapFn wit.Γ_symB wit.L
      wit.F_loc wit.F_anon wit.F_abs wit.complSyms F_hole' hlook hnotInShr hupd hsymB_in_eq ℓ_p
    have hs1 := hshift_eq ℓ_p
    cases h <;> dsimp only [F_loc', F_anon', F_hole] at hs1 hsw ⊢ <;> grind
  have hsym_eq : ∀ ℓ_r,
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω' wit.Γ_symB F_loc' F_anon' wit.F_abs ℓ_r wit.complSyms =
      stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r => by
    have hshift_id :
        valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_hole' ℓ_r snap =
        valShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_hole ℓ_r (.loanShr ℓ snap) := by
      rw [valShrFracSum.eq_def (v := .loanShr ℓ snap), hos_eq]
      dsimp only [F_hole']; cases hos : e_in.pin.ownsSnap
      · simp
      · simp only [↓reduceIte]
        exact cs_valShrFracSum_eq_zero_of_noLoans_noBorrows (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r
          e_in.F_snap snap hsnap_nl (hos_nb hos)
    have hsw := cs_stateShrFracSumSym_write_hole (krate := sc.env.krate) (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ'))
      wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms F_hole' hlook hnotInShr hupd
      (fun ℓ' => by
        rw [valSymBShrFracSum.eq_def (v := .loanShr ℓ snap), hos_eq]
        cases hos : e_in.pin.ownsSnap
        · simp
        · simp only [↓reduceIte]
          exact (cs_valSymBShrFracSum_eq_zero_of_noLoans_noBorrows (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ'))
            wit.Γ_symB id ℓ' snap hsnap_nl (hos_nb hos)).symm) ℓ_r
    cases h <;> dsimp only [F_loc', F_anon', F_hole] at hshift_id hsw ⊢ <;> grind
  have hres_le : ∀ ℓ_r,
      stateResOnlyFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω' id F_loc' F_anon' wit.F_abs ℓ_r ≤
      stateResOnlyFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_r := fun ℓ_r => by
    have hsw := cs_stateResOnlyFracSum_write_hole (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id
      wit.F_loc wit.F_anon wit.F_abs F_hole' hlook hnotInShr hupd ℓ_r
    have hshift_r :
        valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_hole' ℓ_r snap =
        valResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id F_hole ℓ_r (.loanShr ℓ snap) := by
      rw [valResFracSum.eq_def (v := .loanShr ℓ snap), hos_eq]
      dsimp only [F_hole']; cases hos : e_in.pin.ownsSnap
      · simp
      · simp only [↓reduceIte]
        exact cs_valResFracSum_eq_zero_of_noLoans_noRes (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r
          e_in.F_snap snap hsnap_nl (hos_nr hos)
    cases h <;> dsimp only [F_loc', F_anon', F_hole] at hshift_r hsw ⊢ <;> grind
  have hhost_sub_led : ∀ ℓ_r, SymHoleHostedLoanShr Ω' ℓ_r → ℓ_r ≠ ℓ ∧ SymHoleHostedLoanShr Ω ℓ_r := fun ℓ_r hh' =>
    ⟨fun heq => hnot_in' (heq ▸ let ⟨sh', sn', hr'⟩ := hh'; cs_symHole_read?_loanShr_containsLoanShr hr'),
     hsub.2.2.2.2.2.2.2.2.2.1 ℓ_r hh'⟩
  have hcon_shr : ∀ ℓ_r, ℓ_r ≠ ℓ → SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω' ℓ_r := by
    intro ℓ_r _ hbr; rcases hbr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hm⟩
    · rcases cntWrite?_root_replace hlook hupd with ⟨y, _, _, hy, hr_eq, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩
      · by_cases hxy : x = y
        · subst hxy; rw [hy] at hx; injection hx with hx'; injection hx' with hx''; rw [hx'', hr_eq] at hv
          exact Or.inl ⟨x, _, SymState.getLocal?_setLocal_self _ _ _,
            cs_plug_symValContainsBorrowShrLeaf_fwd_of_ne (fun h => by cases h with | loanShr h' => exact h) hv⟩
        · exact Or.inl ⟨x, v, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxy)], hv⟩
      · exact Or.inl ⟨x, v, hx, hv⟩
    · rcases cntWrite?_root_replace hlook hupd with ⟨_, _, _, _, rfl, rfl⟩ | ⟨w, _, _, hw, hr_eq, rfl⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
      · by_cases huw : u = w
        · subst huw; rw [hw] at hu; injection hu with hu'; rw [hu', hr_eq] at hv
          exact Or.inr (Or.inl ⟨u, _, SymState.getAnon?_setAnon_self _ _ _,
            cs_plug_symValContainsBorrowShrLeaf_fwd_of_ne (fun h => by cases h with | loanShr h' => exact h) hv⟩)
        · exact Or.inr (Or.inl ⟨u, v, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)], hv⟩)
    · exact Or.inr (Or.inr ⟨A, habs ▸ hA, e, he, hm⟩)
  have hhost_rem_pres : ∀ e ∈ wit.ledger.entries, e.ℓ_root ≠ ℓ →
      ∃ h_r : SymHole, h_r.read? Ω' = some (.loanShr e.ℓ_root e.snap) := fun e _ hne => by
    obtain ⟨h_l, hr_l⟩ := e.hosted
    rcases cntWrite?_root_replace hlook hupd with ⟨x, _, _, hx, hr_eq, rfl⟩ | ⟨u, _, _, hu, hr_eq, rfl⟩
    · cases h_l with
      | anonHole u' C' => exact ⟨.anonHole u' C', hr_l⟩
      | localHole y C' =>
        by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hr_l; rw [hr_eq] at hr_l
          have hc_new : (h.ctx.plug snap).containsLoanShr e.ℓ_root = true := by
            have hm := (mem_shrLoansInVal_plug h.ctx (.loanShr ℓ snap) e.ℓ_root).mp
              ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (by
                rw [hr_l]; exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug C' (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
            rcases hm with hctx | hin
            · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h.ctx snap e.ℓ_root).mpr (Or.inl hctx))
            · have hin' := (mem_shrLoansInVal_iff e.ℓ_root (.loanShr ℓ snap)).mp hin
              simp only [SymVal.containsLoanShr, beq_iff_eq] at hin'
              rcases hin' with heq | hs'
              · exact absurd heq.symm hne
              · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h.ctx snap e.ℓ_root).mpr
                  (Or.inr ((mem_shrLoansInVal_iff e.ℓ_root snap).mpr hs')))
          obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr (h.ctx.plug snap) hc_new
          have hr_new : (SymHole.localHole y C_new).read? (Ω.setLocal y (.live (h.ctx.plug snap))) = some (.loanShr e.ℓ_root sn_new) := by
            simp [SymHole.read?, SymState.getLocal?_setLocal_self, hex_new]
          have hsn_eq : sn_new = e.snap := by
            obtain ⟨h_o, sn_o, hr_o⟩ := (hhost_sub_led e.ℓ_root ⟨.localHole y C_new, sn_new, hr_new⟩).2
            exact cs_symHole_read?_loanShr_unique hwf hr_o hr_l
          exact ⟨.localHole y C_new, hsn_eq ▸ hr_new⟩
        · exact ⟨.localHole y C', by rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr_l⟩
    · cases h_l with
      | localHole y C' => exact ⟨.localHole y C', hr_l⟩
      | anonHole w C' =>
        by_cases huw : w = u
        · subst huw; simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hr_l; rw [hr_eq] at hr_l
          have hc_new : (h.ctx.plug snap).containsLoanShr e.ℓ_root = true := by
            have hm := (mem_shrLoansInVal_plug h.ctx (.loanShr ℓ snap) e.ℓ_root).mp
              ((mem_shrLoansInVal_iff e.ℓ_root _).mpr (by
                rw [hr_l]; exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug C' (.loanShr e.ℓ_root e.snap) e.ℓ_root).mpr (Or.inr (by simp [shrLoansInVal])))))
            rcases hm with hctx | hin
            · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h.ctx snap e.ℓ_root).mpr (Or.inl hctx))
            · have hin' := (mem_shrLoansInVal_iff e.ℓ_root (.loanShr ℓ snap)).mp hin
              simp only [SymVal.containsLoanShr, beq_iff_eq] at hin'
              rcases hin' with heq | hs'
              · exact absurd heq.symm hne
              · exact (mem_shrLoansInVal_iff e.ℓ_root _).mp ((mem_shrLoansInVal_plug h.ctx snap e.ℓ_root).mpr
                  (Or.inr ((mem_shrLoansInVal_iff e.ℓ_root snap).mpr hs')))
          obtain ⟨C_new, sn_new, hex_new⟩ := cs_exists_ctx_extract?_loanShr (h.ctx.plug snap) hc_new
          have hr_new : (SymHole.anonHole w C_new).read? (Ω.setAnon w (h.ctx.plug snap)) = some (.loanShr e.ℓ_root sn_new) := by
            simp [SymHole.read?, SymState.getAnon?_setAnon_self, hex_new]
          have hsn_eq : sn_new = e.snap := by
            obtain ⟨h_o, sn_o, hr_o⟩ := (hhost_sub_led e.ℓ_root ⟨.anonHole w C_new, sn_new, hr_new⟩).2
            exact cs_symHole_read?_loanShr_unique hwf hr_o hr_l
          exact ⟨.anonHole w C_new, hsn_eq ▸ hr_new⟩
        · exact ⟨.anonHole w C', by rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huw)] at hr_l⟩
  icases (cs_localLedger_end_symHole wit.ledger hqret wit.localShrSide wit.callShrBag.addrPins hlocSide hlook hnoBor hhost_sub_led
    fun e he hne => ⟨{
      ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
      place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
      F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
      hosted := hhost_rem_pres e he hne
      hL := e.hL, hS := e.hS
      hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
      hshadow := cs_rootShrShadowed_of_hole_write hlook hupd (hcon_shr e.ℓ_root hne)
        (fun ℓ_p => by
          have hs := cs_valSymBShrFracSum_plug_swap wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.loanShr ℓ snap) snap
            (hsymB_in_eq ℓ_p) h.ctx hnotInShr
          cases h <;> dsimp only [SymHole.ctx] at hs ⊢ <;> exact le_of_eq hs.symm)
        (fun ℓ₁ _ _ => le_of_eq (hsym_eq ℓ₁))
        (fun ℓ₁ _ _ => hres_le ℓ₁)
        e.hshadow
      unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h, .rfl⟩) $$ Hled with
    ⟨%e_drop, %ledger', %⟨hed_root, _, hsn_led, hqret', hlocSide'⟩, Htok_drop, Hled'⟩
  obtain ⟨s, hs_mem, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hlocSide.lookup he_mem
  have hmem_pin : (s.ℓ_phys, s.place) ∈ wit.callShrBag.addrPins := hlocSide.mem_addrPins hs_mem
  icases wit.callShrBag.extractAddrPin hmem_pin $$ Hbag with ⟨#Haddr_pin, Hbag'⟩
  have hzero : (if s.pin.ownsSnap then 0 else unshareStepsApp sc.env.hκ.toInstCtx s.t_app s.pin.valLlbc 64) = 0 := by
    rw [unshareStepsApp_hiInstCtx_eq_zero]; cases s.pin.ownsSnap <;> rfl
  have hunsh := s.unshareApp ⊤ (↑unsyncN) CoPset.subseteq_top
  rw [hzero] at hunsh; dsimp only [step_fupdN] at hunsh
  have hdrop_L : e_drop.ℓ_phys = s.ℓ_phys :=
    e_drop.hL.symm.trans ((congrArg wit.L (hed_root.trans he_root.symm)).trans (e_in.hL.trans hs2.symm))
  have hdrop_pin : e_drop.pin = s.pin := by
    have h1 := e_drop.hS; rw [hdrop_L, hs2, e_in.hS] at h1; exact Option.some.inj (h1.trans (congrArg some hs7.symm))
  imod (hunsh $$ [Htok_drop Hpool]) with ⟨%v', %hsh_v', Hpl_e, Hsn_e, Hpool'⟩
  · rw [hdrop_L, hdrop_pin]; iframe Htok_drop Haddr_pin Hpool
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  have hos_eq' : e_in.pin.ownsSnap = s.pin.ownsSnap := congrArg ShrLoanPinEntry.ownsSnap hs7.symm
  have hsub_to_snap : ∀ (τ_sub : SymTy) (v_sub : LLBCVal),
      e_in.τ_snap.eqUpToErasedRegions τ_sub = true →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole (.loanShr ℓ snap) τ_sub v_sub ∗
        (if s.pin.ownsSnap then s.ownSnapRel v' else emp) ⊢@{IProp GF}
      ⌜v_sub = .loanShr (wit.L ℓ) e_in.pin.valLlbc⌝ ∗
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole' snap τ_sub v' := by
    intro τ_sub v_sub hτ_eq
    iintro ⟨Hfr, Hsn⟩
    cases hos : e_in.pin.ownsSnap
    · icases (OwnValLoanFrac_loanShr_compound_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole ℓ snap τ_sub v_sub hS_ℓ hos).mp $$ Hfr with
        ⟨%hv_eq, Hinner⟩
      isplitr; · ipureintro; exact hv_eq
      have hv'_eq : v' = e_in.pin.valLlbc := ShareRel.eq_of_isDeepFreezeVal_left (hs7 ▸ hsh_v') (hs7 ▸ s.hdf_compound (hos_eq' ▸ hos))
      rw [hv'_eq]; dsimp only [F_hole']; simp only [hos, Bool.false_eq_true, ↓reduceIte]; iexact Hinner
    · icases (OwnValLoanFrac_loanShr_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_hole ℓ snap τ_sub v_sub hS_ℓ hos).mp $$ Hfr with %hv_eq
      isplitr; · ipureintro; exact hv_eq
      irevert Hsn; rw [← hos_eq', hos]; simp only [↓reduceIte, hs8 v']; iintro Hsn
      ihave Hsn_fr := e_in.ownSnapToFrac v' $$ Hsn
      rw [hsnap_eq] at Hsn_fr; dsimp only [F_hole']; simp only [hos, ↓reduceIte]
      exact OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem e_in.F_snap snap e_in.τ_snap τ_sub v' hτ_eq $$ Hsn_fr
  have hpin_all' := cs_allShrRefLoansPinned_of_hole_write hpin_all hlook hupd
    (fun ℓ₀ hc => by
      rcases hc with h1 | h2
      · rw [SymVal.containsLoan_false_of_hasLoans hsnap_nl] at h1; cases h1
      · exact hpin_all.2.2.2.2 snap (hsnap_eq ▸ List.mem_map_of_mem he_mem) ℓ₀ (Or.inr h2))
    hsub.2.2.2.2.2.1 fun sn hsn => Or.inl (hsn_led sn hsn)
  have hstatRes' : StaticShrLoanReserve T GF Eff pc sc.sglob wit.S wit.L γt (Ω'.crateStaticView sc.sglobSig) :=
    { entries := wit.statRes.entries, nodupLoans := wit.statRes.nodupLoans, staticL := wit.statRes.staticL
      inView := fun x hx => wit.statRes.inView x hx, covers := fun ℓ₀ τ₀ hs => by
        simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstat] using wit.statRes.covers ℓ₀ τ₀ (by
          simpa [SymState.crateStaticView, SymState.getStaticLoan?, hstat] using hs) }
  obtain ⟨dynStatRes', hDyn⟩ := wit.dynStatRes.transport_congr
    (fun ℓ₀ ty₀ hs _ => by simpa [SymState.getStaticLoan?, hstat] using hs)
    (fun _ _ _ => rfl) (fun _ e _ => e.hpin) (fun _ e _ => e.hstat)
  have habs_cov' : wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin))
      (some wit.callShrBag.addrPins) := habsSide
  obtain ⟨absLedger', hAbsLed'⟩ := wit.absLedger.transport_congr
    (fun ℓ₀ ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)
    (fun e _ => e.hL) (fun e _ => e.hS)
    (fun e _ ⟨A, hA, sn, hs⟩ => ⟨A, habs ▸ hA, sn, hs⟩)
    (fun e _ A hA hc q hq => e.hq_tot A (habs ▸ hA) hc q hq)
    (fun e _ => by rw [hsym_eq e.ℓ_root])
  have hfAbsF' : CallShrWandsBag.fAbsFreeCoherent Ω' wit.F_abs wit.F_abs_free wit.callShrBag := by
    refine ⟨fun w hw p hp hc => by
        obtain ⟨A, hA, hid, ty, hg⟩ := hfAbsF.1 w hw p hp hc; exact ⟨A, habs ▸ hA, hid, ty, hg⟩,
      ⟨hfAbsF.2.1.1, fun r hr => let ⟨hno, hsum⟩ := hfAbsF.2.1.2 r hr; ⟨fun hc => hno (hsub.2.2.2.2.2.2.2.2.2.2.1 _ hc), hsum⟩⟩,
      fun B hB => hfAbsF.2.2.1 B (habs ▸ hB),
      hfAbsF.2.2.2.mono_abs (by rw [habs])⟩
  have hwire' : CharonWireCoherent Ω' env_exec.innerOrigin wit.ectx :=
    ⟨fun C hC => hwire.outerPipeIn_backed C (habs ▸ hC) |> fun h => fun x hx =>
        let ⟨P, hP, hrest⟩ := h x hx; ⟨P, habs ▸ hP, hrest⟩,
     fun C hC o r τ hm => let ⟨h1, h2, h3⟩ := hwire.innerIn_backed C (habs ▸ hC) o r τ hm
        ⟨h1, h2, h3.imp (fun ⟨P, hP, hr⟩ => ⟨P, habs ▸ hP, hr⟩) (fun ⟨M, hM, hr⟩ => ⟨M, habs ▸ hM, hr⟩)⟩,
     fun P hP o r τ hm => let ⟨h1, h2, h3⟩ := hwire.innerOut_backed P (habs ▸ hP) o r τ hm
        ⟨h1, h2, h3.imp (fun ⟨Al, hAl, hr⟩ => ⟨Al, habs ▸ hAl, hr⟩) (fun ⟨M, hM, hr⟩ => ⟨M, habs ▸ hM, hr⟩)⟩,
     fun A₁ hA₁ => hwire.loanMut_origin_ty_compat A₁ (habs ▸ hA₁),
     fun B hB => hwire.borrowMut_origin_inj B (habs ▸ hB),
     fun Ao hAo ℓ₀ ty he htb r τ hne hcr hgb ⟨P₀, hP₀, hp0⟩ =>
       let ⟨Pt, hPt, hrest⟩ := hwire.innerOut_unsplit_complete_exact Ao (habs ▸ hAo) ℓ₀ ty he htb r τ hne hcr hgb ⟨P₀, habs ▸ hP₀, hp0⟩
       ⟨Pt, habs ▸ hPt, hrest⟩,
     fun P hP hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, hC₀, hp0⟩ =>
       let ⟨Ct, hCt, hrest⟩ := hwire.innerIn_unreleased_complete_exact P (habs ▸ hP) hcP ℓ₀ v₀ ty₀ he hpt htb r τ hne hcr hgb ⟨C₀, habs ▸ hC₀, hp0⟩
       ⟨Ct, habs ▸ hCt, hrest⟩⟩
  have hev_congr : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∃ u v_r, Ω'.getAnon? u = some v_r ∧ SubSymVal w v_r) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals w τ_in a_in := fun w τ_in a_in ⟨u, v_r, hu, hs_sub⟩ hev =>
    cs_evalSymVal_hole_write_guarded hstat (fun ℓ₁ t₁ sn₁ hf₁ ht₁ hr₁ =>
      (hshr_pres ℓ₁ t₁ sn₁ hf₁ ht₁ hr₁).imp id fun h => h.2.1)
      (fun ℓ₀ hc => Or.inr (Or.inl ⟨u, v_r, hu, SubSymVal.containsBorrowShrRes hs_sub hc⟩)) hev
  have hExt' := hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl hextPin
  have hrepack : ∀ {llbcLoc' : LocalId → LLBCVal} {llbcAnon' : LLBC.Unnamed → LLBCVal},
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω' -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' -∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' -∗
      CharonStateInterp sc γt γf fr Ω' env_exec extPin₂ := by
    intro llbcLoc' llbcAnon'
    iintro Hloc' Han' Hpoly' HanonMut' #Hbdp'
    rw [CharonStateInterp_unfold]
    iexists { wit with F_loc := F_loc', F_anon := F_anon', llbcLoc := llbcLoc', llbcAnon := llbcAnon',
      ledger := ledger', absLedger := absLedger', statRes := hstatRes', dynStatRes := dynStatRes',
      localShrSide := wit.localShrSide.eraseRoot ℓ }
    unfold CharonStateInterpBody
    isplitr; · ipureintro; exact hwf'
    isplitr; · ipureintro; exact hcoh'
    isplitr; · ipureintro; exact hinj'
    isplitr; · ipureintro; exact ⟨hwire', hpin_all', huns', hsbLeaf', hqret', hlocSide', habs_cov', hsymBF, hfAbsF', hExt'⟩
    isplitr; · iexact Hsglob
    isplitl [Hloc']; · iexact Hloc'
    isplitl [Han']; · iexact Han'
    isplitl [Hpoly']; · iexact Hpoly'
    isplitl [HanonMut']; · iexact HanonMut'
    isplitr; · iexact Hbdp'
    isplitl [Hdag']; · iexact Hdag'
    isplitl [HshrDag]
    · unfold InterpAbsShrDagEager; rw [habs]; iexact HshrDag
    isplitl [Hbag']; · iexact Hbag'
    isplitl [Hled']; · iexact Hled'
    isplitl [HabsLed]; · iapply hAbsLed'; iexact HabsLed
    isplitl [Hstat]; · iexact Hstat
    isplitl [Hdyn]; · iapply hDyn; iexact Hdyn
    iframe Hcomp Hlb Hret
  have hno_u_h : ∀ C_o ℓ_s τ_r ρ inT,
      h.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false :=
    fun C_o ℓ_s τ_r ρ inT hC τ htgt href =>
      hadm_hole.1 h C_o ℓ_s τ τ_r ρ inT (by simp [hlook]) hC htgt href
  have hno_bs_h : cbNoBareSlice h.ctx = true :=
    hadm_hole.2 h (by simp [hlook])
  cases h with
  | localHole x C =>
    have hx_dest : ∃ v_r, Ω.getLocal? x = some (.live v_r) ∧ v_r = C.plug (.loanShr ℓ snap) ∧
        Ω' = Ω.setLocal x (.live (C.plug snap)) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hx : Ω.getLocal? x <;> simp [hx] at hlook hupd
      rename_i sl; cases sl <;> simp at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_dest
    have han_eq : (Ω.setLocal x (.live (C.plug snap))).anons = Ω.anons := rfl
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
          sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
            sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).mp $$ Hloc with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; cases hf
        | some pty =>
          have hinfo := hwf_st.localInfo x τ_x hty
          have hpty_eq : hinfo.pty = pty := by
            have h1 := hinfo.hpty; rw [hpty] at h1; exact Option.some.inj h1
          have hcomp : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := by
            rw [hwf_st.hκ, ← hpty_eq]; exact hinfo.hcompat
          ihave Hacc := lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty hpty $$ Hloc Hframe Hpool'
          imod Hacc with ⟨Hframe', Hpool'', ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩⟩
          unfold OwnValPlace at Hvp; icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            wit.L wit.Γ wit.Γ_symB wit.S γt (by simpa [SymHole.insideLoanShr] using hnotInShr)
            hcomp rfl (fun C_o ℓ_s τ_r ρ inT hC => hno_u_h C_o ℓ_s τ_r ρ inT hC τ_x) hno_bs_h) $$ [Hpl Hfrac] with
            ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, hsh⟩, Ht', Hfr_sub, Hw⟩
          have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
            halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hlook) (by
              simp only [csHoleTargetTy?, hty, Option.bind_some, cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr, htgt_cb])
          icases hsub_to_snap τ_sub v_sub hτ_eq $$ [Hfr_sub Hsn_e] with ⟨%hv_sub, Hfr_snap⟩
          ihave Ht'_snap := halign.2.2.2.2.2 hs_mem (hs1.trans he_root) (some p') v' hcomp' hτ_eq (hs7 ▸ hsh_v') $$ Hpl_e
          icases Ht'_snap with ⟨_, Ht'_out⟩
          have Hvp' : OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).plugCtx C F_hole')
              (stackPlace id ba) (C.plug snap) τ_x pty (repl v') := by
            icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_hole' %snap %v'
              %(hctx_pres_refl C) Ht'_out Hfr_snap with ⟨Hpl_out, Hfr_out⟩
            unfold OwnValPlace; iframe Hfr_out Hpl_out
          ihave Hloc_upd := Hclose $$ %(C.plug snap) %(repl v') %⊤ %(↑unsyncN) Hvp' Hframe' Hpool''
          imod Hloc_upd with ⟨Hframe'', Hpool''', Hloc'⟩
          let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then repl v' else wit.llbcLoc y
          have Hloc'_fix : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' (Ω.setLocal x (.live (C.plug snap))) := Hloc'
          imodintro; iframe Hframe'' Hpool'''
          iapply (hrepack (llbcLoc' := llbcLoc') (llbcAnon' := wit.llbcAnon))
          · exact Hloc'_fix
          · rw [OwnAnonSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' wit.llbcAnon han_eq]
            dsimp only [F_anon']; exact Han
          · rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon han_eq]; exact Hpoly
          · iapply (cs_anonMutPayloads_of_hole_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon wit.llbcAnon
              hlook hupd hev_congr (Or.inl ⟨rfl, rfl⟩))
            exact HanonMut
          · have hbdp_arg : (∃ (x_b : LocalId) (C_b : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u : LLBCVal),
                SymHole.localHole x C = .localHole x_b C_b ∧
                CbReplShape (krate := sc.env.krate) C_b τ (wit.llbcLoc x_b) τ_sub v_sub repl_b ∧
                llbcLoc' = (fun y => if y = x_b then repl_b u else wit.llbcLoc y) ∧
                wit.llbcAnon = wit.llbcAnon) ∨
                (∃ (u : LLBC.Unnamed) (C_b : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u_new : LLBCVal),
                  SymHole.localHole x C = .anonHole u C_b ∧
                  CbReplShape (krate := sc.env.krate) C_b τ (wit.llbcAnon u) τ_sub v_sub repl_b ∧
                  llbcLoc' = wit.llbcLoc ∧ wit.llbcAnon = (fun w => if w = u then repl_b u_new else wit.llbcAnon w)) ∨
                (∃ (u : LLBC.Unnamed) (u_new : LLBCVal),
                  SymHole.localHole x C = .anonHole u .hole ∧
                  llbcLoc' = wit.llbcLoc ∧ wit.llbcAnon = (fun w => if w = u then u_new else wit.llbcAnon w)) ∨
                (llbcLoc' = wit.llbcLoc ∧ wit.llbcAnon = wit.llbcAnon) := by
              by_cases hbm : cbHasBorrowMutSlice C = true
              · refine Or.inr (Or.inr (Or.inr ⟨funext fun y => ?_, rfl⟩))
                by_cases hy : y = x
                · subst hy; simp [llbcLoc', hsh.2 hbm v']
                · simp [llbcLoc', hy]
              · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
                exact Or.inl ⟨x, C, τ_x, τ_sub, v_sub, repl, v', rfl,
                  CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) (by simpa [SymHole.insideLoanShr] using hnotInShr), rfl, rfl⟩
            iapply (cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hlook hupd
              (by simp [boxDerefPtrPlacesInVal, hbdp0_snap]) hbdp0_snap (Or.inr ⟨ℓ, snap, rfl⟩)
              llbcLoc' wit.llbcAnon hbdp_arg)
            exact Hbdp
    · exfalso
      rcases hwf_st.hdropGuard 1 with h1 | hnone
      · have hx1 : x = 1 := Classical.byContradiction fun hne => hndg (Or.inl hne)
        exact h1 hx1
      · exact hndg (Or.inr hnone)
  | anonHole u C =>
    have hu_dest : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.loanShr ℓ snap) ∧
        Ω' = Ω.setAnon u (C.plug snap) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_dest
    have hloc_eq : (Ω.setAnon u (C.plug snap)).locals = Ω.locals := rfl
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).mp $$ Han with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : wit.anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      cases ha : wit.anonApp? u with
      | none =>
        have ⟨hnom_snap, hnb_C⟩ := halign.2.2.2.2.1 ha (he_root ▸ hsnap_eq ▸ hlook)
        icases (borrows_ownValLoanFrac_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          hnb_C (by simpa [SymHole.insideLoanShr] using hnotInShr) rfl) $$ Hu_fr with
          ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
        have hτ_tgt : csCtxTargetTy? sc.env.krate C τ_u = some τ_sub :=
          (cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr sc.env.krate C τ_u).trans
            (cb_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymHole.insideLoanShr] using hnotInShr))
        have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
          halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hlook) (by simp only [csHoleTargetTy?, hτ, Option.bind_some, hτ_tgt])
        icases hsub_to_snap τ_sub v_sub hτ_eq $$ [Hsub Hsn_e] with ⟨%hv_sub, Hfr_snap⟩
        have Hfr_out := Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_hole' %snap %v'
          %(hctx_pres_refl C) Hfr_snap
        let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl v' else wit.llbcAnon w
        have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon'
            (Ω.setAnon u (C.plug snap)) := by
          iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon'
            wit.llbcAnon llbcAnon' Ω hu (fun w hw => by dsimp only [F_anon']; simp [hw])
            (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
          isplitl [Han]; · iexact Han
          unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte]; exact Hfr_out
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with ⟨_, Hclose_poly⟩
        have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
            (Ω.setAnon u (C.plug snap)) := by
          iapply (Hclose_poly $$ %(C.plug snap) %(repl v'))
          rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ hτ ha]; itrivial
        imodintro; iframe Hframe Hpool'
        iapply (hrepack (llbcLoc' := wit.llbcLoc) (llbcAnon' := llbcAnon'))
        · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? wit.llbcLoc hloc_eq]
          dsimp only [F_loc']; exact Hloc
        · exact Han'
        · exact Hpoly'
        · have hbr_snap : ∀ ℓ₀, (C.plug snap).containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
            Or.inr (Or.inl ⟨u, C.plug snap, SymState.getAnon?_setAnon_self _ _ _, hc⟩)
          iapply (cs_anonMutPayloads_of_hole_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
            hlook hupd hev_congr (Or.inr (Or.inr ⟨u, C, hnb_C, rfl, fun τ_u' hτ' _ => by
              rw [hτ] at hτ'; injection hτ' with heq; subst heq
              exact (BI.emp_sep (PROP := IProp GF)).2.trans (cs_anonValMutPayloads_plug_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                sc.opaqueAdts sc.sglobSig env_exec wit.placePin
                (fun w τ' a' hbr hev => cs_evalSymVal_hole_write_guarded hstat
                  (fun ℓ₁ t₁ sn₁ hf₁ ht₁ hr₁ => (hshr_pres ℓ₁ t₁ sn₁ hf₁ ht₁ hr₁).imp id fun h => h.2.1)
                  hbr hev)
                v' hnb_C hbr_snap hsh iprop(emp) (by
                  rw [cs_anonValMutPayloads_noMutBorrow_emp sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                    sc.opaqueAdts sc.sglobSig Ω' env_exec wit.placePin snap (hsnap_eq ▸ hnom_snap) τ_sub v',
                    cs_anonValMutPayloads_noMutBorrow_emp sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                    sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (.loanShr ℓ snap) (by simp [SymVal.hasMutBorrow]) τ_sub v_sub]
                  iintro _; itrivial))⟩)))
          exact HanonMut
        · iapply (cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hlook hupd
            (by simp [boxDerefPtrPlacesInVal, hbdp0_snap]) hbdp0_snap (Or.inr ⟨ℓ, snap, rfl⟩)
            wit.llbcLoc llbcAnon' (Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, v', rfl, hsh, rfl, rfl⟩)))
          exact Hbdp
      | some t_u =>
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).mp $$ Hpoly with
          ⟨Hu_pl, Hclose_poly⟩
        rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ ha] at Hu_pl
        icases Hu_pl with ⟨%hcomp_u, Hna⟩
        have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
            (C.plug (.loanShr ℓ snap)) τ_u (wit.llbcAnon u) ⊢@{IProp GF}
            ⌜wit.llbcAnon u ≠ .bot⌝ ∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (C.plug (.loanShr ℓ snap)) τ_u (wit.llbcAnon u) := by
          by_cases h1 : wit.llbcAnon u = .bot
          · iintro Hfr; iexfalso; rw [h1] at Hfr
            cases C with
            | hole =>
              unfold OwnValLoanFrac at Hfr; rw [ownValLoanFracCore.eq_def] at Hfr
              dsimp only at Hfr; cases wit.S.get? (wit.L ℓ) with
              | none => irevert Hfr; iintro ⟨%_, %hf, _⟩; cases hf
              | some e_s =>
                dsimp only at Hfr; cases e_s.ownsSnap <;> simp only [↓reduceIte] at Hfr
                · irevert Hfr; iintro ⟨%hf, _⟩; cases hf
                · irevert Hfr; iintro %hf; cases hf
            | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hnotInShr
            | _ =>
              iapply (cs_ownValLoanFrac_ne_bot_of_ne_hole sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (wit.F_anon u) (by cases ‹SymValCtx› <;> simp) (by simpa [SymHole.insideLoanShr] using hnotInShr)
                (.loanShr ℓ snap) τ_u); iexact Hfr
          · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
        icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
        irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
        icases (borrows_anon_modeB_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
          wit.L wit.Γ wit.Γ_symB wit.S γt (by simpa [SymHole.insideLoanShr] using hnotInShr) hcomp_u rfl
          (fun C_o ℓ_s τ_r ρ inT hC => hno_u_h C_o ℓ_s τ_r ρ inT hC τ_u) hno_bs_h) $$ [Hna Hu_fr] with
          ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, _, hsh⟩, Hown_p?, Hfr_sub, Hw⟩
        have hτ_eq : e_in.τ_snap.eqUpToErasedRegions τ_sub = true :=
          halign.2.2.2.1 (he_root ▸ hsnap_eq ▸ hlook) (by
            simp only [csHoleTargetTy?, hτ, Option.bind_some, cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr, htgt_cb])
        icases hsub_to_snap τ_sub v_sub hτ_eq $$ [Hfr_sub Hsn_e] with ⟨%hv_sub, Hfr_snap⟩
        cases p? with
        | none =>
          subst hv_sub; dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
          iexfalso; iapply (cs_ownNoAddr_loanShr_false_shr hcomp' (wit.L ℓ) e_in.pin.valLlbc); iexact Hown_p?
        | some p' =>
          dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p?
          ihave Ht'_snap := halign.2.2.2.2.2 hs_mem (hs1.trans he_root) (some p') v' hcomp' hτ_eq (hs7 ▸ hsh_v') $$ Hpl_e
          icases Ht'_snap with ⟨_, Ht'_out⟩
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_hole' %snap %v'
            %(hctx_pres_refl C) Ht'_out Hfr_snap with ⟨Hna_out, Hfr_out⟩
          let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl v' else wit.llbcAnon w
          have hnbot' : repl v' ≠ .bot := by
            by_cases hbm : cbHasBorrowMutSlice C = true
            · rw [hsh.2 hbm]; exact hnbot
            · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
              have hrec : ∀ {C₀ : SymValCtx} {τ₀ τ_s : SymTy} {v₀ v_s : LLBCVal} {r₀ : LLBCVal → LLBCVal},
                  OwnValCtxShape sc.env wit.L wit.S C₀ τ₀ v₀ τ_s v_s r₀ → r₀ v' ≠ .bot := by
                intro C₀ τ₀ τ_s v₀ v_s r₀ hs
                induction hs with
                | hole => exact hsh_v'.ne_bot_left
                | pattern _ _ _ ih => exact ih
                | tuple | struct | variant | array | slice | box | borrowMut | loanShrUnpinned => intro h; cases h
              exact hrec (hsh.1 hbm_f)
          have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon'
              (Ω.setAnon u (C.plug snap)) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon'
              wit.llbcAnon llbcAnon' Ω hu (fun w hw => by dsimp only [F_anon']; simp [hw])
              (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
            isplitl [Han]; · iexact Han
            unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte]; exact Hfr_out
          have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
              (Ω.setAnon u (C.plug snap)) := by
            iapply (Hclose_poly $$ %(C.plug snap) %(repl v'))
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon', ↓reduceIte]
            rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot']; exact Hna_out
          imodintro; iframe Hframe Hpool'
          iapply (hrepack (llbcLoc' := wit.llbcLoc) (llbcAnon' := llbcAnon'))
          · rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? wit.llbcLoc hloc_eq]
            dsimp only [F_loc']; exact Hloc
          · exact Han'
          · exact Hpoly'
          · iapply (cs_anonMutPayloads_of_hole_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin env_exec wit.anonApp? wit.llbcAnon llbcAnon'
              hlook hupd hev_congr (Or.inr (Or.inl ⟨u, C, rfl, rfl, by simp [ha]⟩)))
            exact HanonMut
          · have hbdp_arg : (∃ (x_b : LocalId) (C_b : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u_b : LLBCVal),
                SymHole.anonHole u C = .localHole x_b C_b ∧
                CbReplShape (krate := sc.env.krate) C_b τ (wit.llbcLoc x_b) τ_sub v_sub repl_b ∧
                wit.llbcLoc = (fun y => if y = x_b then repl_b u_b else wit.llbcLoc y) ∧
                llbcAnon' = wit.llbcAnon) ∨
                (∃ (u_b : LLBC.Unnamed) (C_b : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u_new : LLBCVal),
                  SymHole.anonHole u C = .anonHole u_b C_b ∧
                  CbReplShape (krate := sc.env.krate) C_b τ (wit.llbcAnon u_b) τ_sub v_sub repl_b ∧
                  wit.llbcLoc = wit.llbcLoc ∧ llbcAnon' = (fun w => if w = u_b then repl_b u_new else wit.llbcAnon w)) ∨
                (∃ (u_b : LLBC.Unnamed) (u_new : LLBCVal),
                  SymHole.anonHole u C = .anonHole u_b .hole ∧
                  wit.llbcLoc = wit.llbcLoc ∧ llbcAnon' = (fun w => if w = u_b then u_new else wit.llbcAnon w)) ∨
                (wit.llbcLoc = wit.llbcLoc ∧ llbcAnon' = wit.llbcAnon) := by
              by_cases hbm : cbHasBorrowMutSlice C = true
              · refine Or.inr (Or.inr (Or.inr ⟨rfl, funext fun w => ?_⟩))
                by_cases hw : w = u
                · subst hw; simp [llbcAnon', hsh.2 hbm v']
                · simp [llbcAnon', hw]
              · have hbm_f : cbHasBorrowMutSlice C = false := Bool.eq_false_iff.mpr hbm
                exact Or.inr (Or.inl ⟨u, C, τ_u, τ_sub, v_sub, repl, v', rfl,
                  CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) (by simpa [SymHole.insideLoanShr] using hnotInShr), rfl, rfl⟩)
            iapply (cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hlook hupd
              (by simp [boxDerefPtrPlacesInVal, hbdp0_snap]) hbdp0_snap (Or.inr ⟨ℓ, snap, rfl⟩)
              wit.llbcLoc llbcAnon' hbdp_arg)
            exact Hbdp

end EndShrLoanSymHoleTransport

/-! ## Section 3 (`#2`): Concrete `endShrLoan` on `.absHole aid idx C` (`[P1-B99-FSIFC-1]`) -/

section EndShrLoanAbsHoleTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cs_valToAbsEntries?_empty_imp_hasMutBorrow_false :
    ∀ v : SymVal, valToAbsEntries? v = some [] → v.hasMutBorrow = false
  | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
  | .bot _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .borrowFake _, _ => by simp [SymVal.hasMutBorrow]
  | .borrowMut _ _, h => by simp [valToAbsEntries?] at h
  | .box inner, h => by
    simpa [SymVal.hasMutBorrow] using cs_valToAbsEntries?_empty_imp_hasMutBorrow_false inner (by simpa [valToAbsEntries?] using h)
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    simp only [valToAbsEntries?] at h
    have aux : ∀ gs : List SymVal, valListToAbsEntries? gs = some [] → ∀ g ∈ gs, g.hasMutBorrow = false := by
      intro gs hgs; induction gs with
      | nil => intro g hg; cases hg
      | cons g gs ih =>
        simp only [valListToAbsEntries?, bind, Option.bind] at hgs
        cases h1 : valToAbsEntries? g <;> rw [h1] at hgs <;> try contradiction
        cases h2 : valListToAbsEntries? gs <;> rw [h2] at hgs <;> try contradiction
        injection hgs with ha; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ha
        intro x hx; rcases List.mem_cons.mp hx with rfl | htl
        · exact cs_valToAbsEntries?_empty_imp_hasMutBorrow_false x h1
        · exact ih h2 x htl
    simp only [SymVal.hasMutBorrow, List.any_eq_false]; intro ⟨f, hf⟩ _
    rw [aux fs h f hf]; decide

private theorem cs_cancelledFracSym_zero_imp_parked_ne
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) {ℓ : LLBC.Loan}
    (hz : bag.cancelledFracSym ℓ = 0) :
    ∀ w ∈ bag.wands, ∀ q ∈ w.parkedIn, q.isCancelled = true → q.ℓ_in ≠ ℓ := by
  have hnonneg : ∀ xs : List Rat, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum := by
    intro xs hx; induction xs with | nil => exact Rat.le_refl | cons a as ih =>
      simp only [List.sum_cons]; have := hx a (.head _); have := ih (fun z h => hx z (.tail _ h)); grind
  have aux_w : ∀ ws : List (CallShrRegionWand T GF Eff pc S L γt),
      cancelledFracWs ws ℓ = 0 → ∀ w ∈ ws, ∀ q ∈ w.parkedIn, q.isCancelled = true → q.ℓ_in ≠ ℓ := by
    intro ws; induction ws with
    | nil => intro _ w hw; cases hw
    | cons w₀ ws ih =>
      unfold cancelledFracWs; rw [List.flatMap_cons, List.sum_append]
      intro hs w hw q hq hc heq
      have hn1 : 0 ≤ (w₀.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0).sum :=
        hnonneg _ fun _ hm => by rcases List.mem_map.mp hm with ⟨p, _, rfl⟩; split; exact Rat.le_of_lt p.q_in.2; exact Rat.le_refl
      have hn2 : 0 ≤ (ws.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0).sum :=
        hnonneg _ fun _ hm => by simp only [List.mem_flatMap, List.mem_map] at hm; rcases hm with ⟨_, _, p, _, rfl⟩; split; exact Rat.le_of_lt p.q_in.2; exact Rat.le_refl
      rcases List.mem_cons.mp hw with rfl | htl
      · obtain ⟨pre_p, post_p, hsp⟩ := List.append_of_mem hq
        have hs0 : (w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0).sum = 0 := by grind
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hs0
        have hn_pre : 0 ≤ (pre_p.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0).sum :=
          hnonneg _ fun _ hm => by rcases List.mem_map.mp hm with ⟨p, _, rfl⟩; split; exact Rat.le_of_lt p.q_in.2; exact Rat.le_refl
        have hn_post : 0 ≤ (post_p.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else 0).sum :=
          hnonneg _ fun _ hm => by rcases List.mem_map.mp hm with ⟨p, _, rfl⟩; split; exact Rat.le_of_lt p.q_in.2; exact Rat.le_refl
        have hpos : (if q.isCancelled && (q.ℓ_in == ℓ) then q.q_in.val else 0) = q.q_in.val := by simp [hc, heq]
        have hqpos := q.q_in.2; grind
      · exact ih (by unfold cancelledFracWs; grind) w htl q hq hc heq
  exact aux_w bag.wands hz

private theorem cs_valToAbsEntries?_shrOnly :
    ∀ (snap : SymVal) {es : List AbsProjEntry},
      snap.hasLoans = false → snap.hasMutBorrow = false → snap.hasNoSymB = true →
      valToAbsEntries? snap = some es → ∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty'
  | .bool _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .int _ _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .char _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .fnDef _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .boxDerefPtr _ _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .bot _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .sym _ _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .ignored _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .borrowFake _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv; subst hv; intro _ h; cases h
  | .borrowRes _ _, _, _, _, _, hv => by simp [valToAbsEntries?] at hv
  | .loanMut _ _, _, hl, _, _, _ | .loanShr _ _, _, hl, _, _, _ => by simp [SymVal.hasLoans] at hl
  | .borrowMut _ _, _, _, hm, _, _ => by simp [SymVal.hasMutBorrow] at hm
  | .symB _ _, _, _, _, hs, _ => by simp [SymVal.hasNoSymB] at hs
  | .borrowShr ℓ₀ ty₀, _, _, _, _, hv => by
    simp only [valToAbsEntries?, Option.some.injEq] at hv; subst hv
    intro e he; cases List.mem_singleton.mp he; exact ⟨ℓ₀, ty₀, rfl⟩
  | .box inner, _, hl, hm, hs, hv =>
    cs_valToAbsEntries?_shrOnly inner (by simpa [SymVal.hasLoans] using hl)
      (by simpa [SymVal.hasMutBorrow] using hm) (by simpa [SymVal.hasNoSymB] using hs)
      (by simpa [valToAbsEntries?] using hv)
  | .tuple fs, _, hl, hm, hs, hv | .variant _ _ _ fs, _, hl, hm, hs, hv
  | .array _ fs, _, hl, hm, hs, hv | .slice _ fs, _, hl, hm, hs, hv => by
    simp only [valToAbsEntries?] at hv
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
      rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
      exact Bool.not_eq_false.mp fun ht => hs ⟨f, hf⟩ (List.mem_attach _ _) (by simpa [ht])
    suffices aux : ∀ gs : List SymVal,
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasMutBorrow = false) → (∀ g ∈ gs, g.hasNoSymB = true) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → ∀ e ∈ es₀, ∃ ℓ' ty', e = .borrowShr ℓ' ty' from
      aux fs hfl hfm hfs hv
    intro gs; induction gs with
    | nil => intro _ _ _ _ hv' e he; simp [valListToAbsEntries?] at hv'; subst hv'; cases he
    | cons g gs' ih =>
      intro hgl hgm hgs _ hv' e he
      simp only [valListToAbsEntries?, bind, Option.bind] at hv'
      cases h1 : valToAbsEntries? g <;> rw [h1] at hv' <;> try contradiction
      dsimp only at hv'
      cases h2 : valListToAbsEntries? gs' <;> rw [h2] at hv' <;> try contradiction
      injection hv' with heq; subst heq
      rcases List.mem_append.mp he with h1' | h2'
      · exact cs_valToAbsEntries?_shrOnly g (hgl g (.head _)) (hgm g (.head _)) (hgs g (.head _)) h1 e h1'
      · exact ih (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz)) h2 e h2'
termination_by snap _ => sizeOf snap
decreasing_by all_goals simp_wf; all_goals omega

private theorem cs_valToAbsEntries?_borrowShrLeaf_mem
    {ℓ_r : LLBC.Loan} :
    ∀ (snap : SymVal) {es : List AbsProjEntry},
      snap.hasLoans = false → snap.hasMutBorrow = false →
      valToAbsEntries? snap = some es → symValContainsBorrowShrLeaf ℓ_r snap →
      ∃ ty, .borrowShr ℓ_r ty ∈ es
  | .borrowShr ℓ₀ ty₀, _, _, _, hv, hlf => by
    cases hlf; simp only [valToAbsEntries?, Option.some.injEq] at hv; subst hv; exact ⟨ty₀, by simp⟩
  | .loanShr _ _, _, hl, _, _, _ => by simp [SymVal.hasLoans] at hl
  | .borrowMut _ _, _, _, hm, _, _ => by simp [SymVal.hasMutBorrow] at hm
  | .box inner, _, hl, hm, hv, hlf => by
    cases hlf with | box h' =>
      exact cs_valToAbsEntries?_borrowShrLeaf_mem inner
        (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasMutBorrow] using hm)
        (by simpa [valToAbsEntries?] using hv) h'
  | .tuple fs, _, hl, hm, hv, hlf | .variant _ _ _ fs, _, hl, hm, hv, hlf
  | .array _ fs, _, hl, hm, hv, hlf | .slice _ fs, _, hl, hm, hv, hlf => by
    have hmem : ∃ f ∈ fs, symValContainsBorrowShrLeaf ℓ_r f := by
      cases hlf with
      | tuple hf h' | variant hf h' | array hf h' | slice hf h' => exact ⟨_, hf, h'⟩
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfm : ∀ f ∈ fs, f.hasMutBorrow = false := fun f hf => by
      rw [SymVal.hasMutBorrow, List.any_eq_false] at hm
      exact Bool.eq_false_iff.mpr fun ht => hm ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    simp only [valToAbsEntries?] at hv
    suffices aux : ∀ gs : List SymVal,
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasMutBorrow = false) →
        (∃ g ∈ gs, symValContainsBorrowShrLeaf ℓ_r g) →
        ∀ {es₀}, valListToAbsEntries? gs = some es₀ → ∃ ty, .borrowShr ℓ_r ty ∈ es₀ from
      aux fs hfl hfm hmem hv
    intro gs; induction gs with
    | nil => intro _ _ ⟨g, hg, _⟩; cases hg
    | cons g gs' ih =>
      intro hgl hgm ⟨f, hf, hlf'⟩ _ hv'
      simp only [valListToAbsEntries?, bind, Option.bind] at hv'
      cases h1 : valToAbsEntries? g <;> rw [h1] at hv' <;> try contradiction
      dsimp only at hv'
      cases h2 : valListToAbsEntries? gs' <;> rw [h2] at hv' <;> try contradiction
      injection hv' with heq; subst heq
      rcases List.mem_cons.mp hf with rfl | htl
      · obtain ⟨ty, hty⟩ := cs_valToAbsEntries?_borrowShrLeaf_mem f (hgl f (.head _)) (hgm f (.head _)) h1 hlf'
        exact ⟨ty, List.mem_append_left _ hty⟩
      · obtain ⟨ty, hty⟩ := ih (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgm z (.tail _ hz)) ⟨f, htl, hlf'⟩ h2
        exact ⟨ty, List.mem_append_right _ hty⟩
  | .bool _, _, _, _, _, hlf | .int _ _, _, _, _, _, hlf | .char _, _, _, _, _, hlf | .fnDef _, _, _, _, _, hlf
  | .boxDerefPtr _ _, _, _, _, _, hlf | .bot _, _, _, _, _, hlf | .loanMut _ _, _, _, _, _, hlf
  | .borrowRes _ _, _, _, _, _, hlf | .borrowFake _, _, _, _, _, hlf | .sym _ _, _, _, _, _, hlf
  | .symB _ _, _, _, _, _, hlf | .ignored _, _, _, _, _, hlf => by cases hlf
termination_by snap _ => sizeOf snap
decreasing_by all_goals simp_wf; all_goals omega

private theorem cs_valToAbsEntries?_eq_nil_of_noLoans_noBorrows :
    ∀ v : SymVal, v.hasLoans = false → v.hasBorrows = false → valToAbsEntries? v = some []
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _
  | .boxDerefPtr _ _, _, _ | .bot _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by simp [valToAbsEntries?]
  | .loanMut _ _, hl, _ | .loanShr _ _, hl, _ => by simp [SymVal.hasLoans] at hl
  | .borrowMut _ _, _, hb | .borrowShr _ _, _, hb | .borrowRes _ _, _, hb
  | .borrowFake _, _, hb | .symB _ _, _, hb => by simp [SymVal.hasBorrows] at hb
  | .box inner, hl, hb =>
    cs_valToAbsEntries?_eq_nil_of_noLoans_noBorrows inner (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasBorrows] using hb)
  | .tuple fs, hl, hb | .variant _ _ _ fs, hl, hb | .array _ fs, hl, hb | .slice _ fs, hl, hb => by
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfb : ∀ f ∈ fs, f.hasBorrows = false := fun f hf => by
      rw [SymVal.hasBorrows, List.any_eq_false] at hb
      exact Bool.eq_false_iff.mpr fun ht => hb ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    suffices aux : ∀ gs : List SymVal,
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasBorrows = false) → valListToAbsEntries? gs = some [] by
      simpa [valToAbsEntries?] using aux fs hfl hfb
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g gs' ih =>
      intro hgl hgb
      simp [valListToAbsEntries?, cs_valToAbsEntries?_eq_nil_of_noLoans_noBorrows g (hgl g (.head _)) (hgb g (.head _)),
        ih (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgb z (.tail _ hz))]
termination_by v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

private theorem cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil
    (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      v.hasLoans = false → v.hasNoSymB = true → valToAbsEntries? v = some [] →
      valShrFracSum ownsSnap L F ℓ_phys v = 0
  | _, .bool _, _, _, _ | _, .int _ _, _, _, _ | _, .char _, _, _, _ | _, .fnDef _, _, _, _
  | _, .boxDerefPtr _ _, _, _, _ | _, .bot _, _, _, _ | _, .sym _ _, _, _, _ | _, .ignored _, _, _, _
  | _, .borrowFake _, _, _, _ => by rw [valShrFracSum.eq_def]
  | _, .loanMut _ _, hl, _, _ | _, .loanShr _ _, hl, _, _ => by simp [SymVal.hasLoans] at hl
  | _, .symB _ _, _, hs, _ => by simp [SymVal.hasNoSymB] at hs
  | _, .borrowShr _ _, _, _, hv | _, .borrowMut _ _, _, _, hv | _, .borrowRes _ _, _, _, hv => by
    simp [valToAbsEntries?] at hv
  | F, .box inner, hl, hs, hv => by
    rw [valShrFracSum.eq_def]
    exact cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil ownsSnap L ℓ_phys F.atInner inner
      (by simpa [SymVal.hasLoans] using hl) (by simpa [SymVal.hasNoSymB] using hs) (by simpa [valToAbsEntries?] using hv)
  | F, .tuple fs, hl, hs, hv | F, .variant _ _ _ fs, hl, hs, hv
  | F, .array _ fs, hl, hs, hv | F, .slice _ fs, hl, hs, hv => by
    rw [valShrFracSum.eq_def]; simp only [valToAbsEntries?] at hv
    have hfl : ∀ f ∈ fs, f.hasLoans = false := fun f hf => by
      rw [SymVal.hasLoans, List.any_eq_false] at hl
      exact Bool.eq_false_iff.mpr fun ht => hl ⟨f, hf⟩ (List.mem_attach _ _) (by simpa using ht)
    have hfs : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hs
      exact Bool.not_eq_false.mp fun ht => hs ⟨f, hf⟩ (List.mem_attach _ _) (by simpa [ht])
    suffices aux : ∀ (gs : List SymVal) (k : Nat),
        (∀ g ∈ gs, g.hasLoans = false) → (∀ g ∈ gs, g.hasNoSymB = true) →
        valListToAbsEntries? gs = some [] → valShrFracSumList ownsSnap L F ℓ_phys k gs = 0 from
      aux fs 0 hfl hfs hv
    intro gs; induction gs with
    | nil => intro k _ _ _; rw [valShrFracSumList.eq_def]
    | cons g gs' ih =>
      intro k hgl hgs hgs'
      simp only [valListToAbsEntries?, bind, Option.bind] at hgs'
      cases h1 : valToAbsEntries? g <;> rw [h1] at hgs' <;> try contradiction
      dsimp only at hgs'
      cases h2 : valListToAbsEntries? gs' <;> rw [h2] at hgs' <;> try contradiction
      injection hgs' with ha; obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp ha
      rw [valShrFracSumList.eq_def,
        cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil ownsSnap L ℓ_phys (F.atIdx k) g (hgl g (.head _)) (hgs g (.head _)) h1,
        ih (k + 1) (fun z hz => hgl z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz)) h2, Rat.zero_add]
termination_by _ v => sizeOf v
decreasing_by all_goals simp_wf; all_goals omega

private theorem cs_wandListWf_retLoans_props {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {Ω : SymState} {ws : List (CallShrRegionWand T GF Eff pc S L γt)} {relays : List (CallRelayLedgerEntry T GF Eff pc S L γt)}
    (hwf : CallShrWandsBag.WandListWf Ω ws relays) :
    ∀ w ∈ ws, ∀ p ∈ w.retLoans, p.2 = 1 ∧ ∃ pin, S.get? (L p.1) = some pin ∧ pin.isScaledHi = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons w₀ ws ih =>
    intro w hw p hp; rcases List.mem_cons.mp hw with rfl | htl
    · obtain ⟨hp1, pin, hSp, hcr⟩ := hwf.1.2 p hp
      exact ⟨hp1, pin, hSp, pin.isScaledHi_of_isCallRetHi hcr⟩
    · exact ih hwf.2.2.2.2.2.2.2.2 w htl p hp

private theorem cs_absEntriesSymBShrFracSum_append (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    ∀ (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac), es₁.length = fs₁.length →
      absEntriesSymBShrFracSum ownsSnap Γ_symB L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
        absEntriesSymBShrFracSum ownsSnap Γ_symB L es₁ fs₁ ℓ_phys +
        absEntriesSymBShrFracSum ownsSnap Γ_symB L es₂ fs₂ ℓ_phys
  | [], _, [], _, _ => by simp [absEntriesSymBShrFracSum]
  | e :: es₁, es₂, f :: fs₁, fs₂, hl => by
    simp only [List.cons_append, absEntriesSymBShrFracSum_cons]
    rw [cs_absEntriesSymBShrFracSum_append ownsSnap Γ_symB L ℓ_phys es₁ es₂ fs₁ fs₂ (by simpa using hl)]; grind
  | _ :: _, _, [], _, h | [], _, _ :: _, _, h => by simp at h

private theorem cs_absProjBorrowsShrFracSum_append (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) (es₁ es₂ : List AbsProjEntry) :
    absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys (es₁ ++ es₂) =
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₁ + absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys es₂ := by
  simp [absProjBorrowsShrFracSum, List.map_append, List.sum_append]

private theorem cs_absEntriesResFracSum_zero_of_shrOnly (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_r : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), (∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
      absEntriesResFracSum ownsSnap L es fs ℓ_r = 0
  | [], _, _ | _, [], _ => by simp [absEntriesResFracSum]
  | e :: es, f :: fs, h => by
    obtain ⟨_, _, rfl⟩ := h e (.head _)
    rw [absEntriesResFracSum_cons]
    have h0 : absEntryResFracVal ownsSnap L ℓ_r (.borrowShr _ _) f = 0 := by cases f <;> rfl
    rw [h0, Rat.zero_add, cs_absEntriesResFracSum_zero_of_shrOnly ownsSnap L ℓ_r es fs fun z hz => h z (.tail _ hz)]

private theorem cs_absEntriesSymBShrFracSum_zero_of_shrOnly (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac), (∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
      absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_p = 0
  | [], _, _ | _, [], _ => by simp [absEntriesSymBShrFracSum]
  | e :: es, f :: fs, h => by
    obtain ⟨_, _, rfl⟩ := h e (.head _)
    rw [absEntriesSymBShrFracSum_cons]
    have h0 : absEntrySymBShrFracVal ownsSnap Γ_symB L ℓ_p (.borrowShr _ _) f = 0 := by cases f <;> rfl
    rw [h0, Rat.zero_add, cs_absEntriesSymBShrFracSum_zero_of_shrOnly ownsSnap Γ_symB L ℓ_p es fs fun z hz => h z (.tail _ hz)]

private theorem cs_absProjBorrowsShrFracSum_zero_of_shrOnly (krate : Crate) (Γ_symB : SymBValEnv)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ es : List AbsProjEntry, (∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
      absProjBorrowsShrFracSum krate Γ_symB L ℓ_p es = 0
  | [], _ => rfl
  | e :: es, h => by
    obtain ⟨_, _, rfl⟩ := h e (.head _)
    have htl := cs_absProjBorrowsShrFracSum_zero_of_shrOnly krate Γ_symB L ℓ_p es fun z hz => h z (.tail _ hz)
    simp only [absProjBorrowsShrFracSum, List.map_cons, List.sum_cons] at htl ⊢; grind

/-- Concrete Phase-2 transport for `ReorgOneWithEnv.endShrLoan` on `.absHole aid idx C` (`#2`),
    exposing the exact 3-way `(extRet' ∨ cancelledFracSym ≠ 0 ∨ w.retLoans)` postcondition with
    `(pin.isScaledHi = true → q_tot = 1)` (`[P1-B99-FSIFC-1]`) for `canEnd = false`, and
    `AbsShrSidecar` 0-step unshare for `canEnd = true`. -/
theorem borrows_endShrLoan_absHole_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (aid : AbsId) (idx : Nat) (C : SymValCtx) (ℓ : LLBC.Loan) (snap : SymVal)
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap))
    (hnotInShr : C.insideLoanShr = false)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : Ω.UniqueAbsAt aid)
    (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω snap = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1 ∧
        (r ∉ wit.extShrRetired → S'.get? r.2.1 = some r.2.2.2)) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∀ id p, p ∈ shrReqs' id → p ∈ wit.shrReqs id) →
      (∀ r ∈ wit.extShrRetired, r ∈ extRet') →
      ((∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false ∧ C = .hole) →
        ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
          wit.S.get? (wit.L ℓ) = some pin ∧
          (pin.isScaledHi = true → q_tot = 1) ∧
          ((ℓ, wit.L ℓ, q_tot, pin) ∈ extRet' ∨ pin.isCallRetHi = true)) →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    |={⊤}=> (NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  iintro Hbody Hpool
  icases delta.absEntriesNoNestedLoans $$ Hbody with ⟨%habs_flat, Hbody⟩
  icases delta.symB_no_ended_bsr $$ Hbody with ⟨%hno_bsr_sb, Hbody⟩
  icases delta.absSide_snap_and_dag_align $$ Hbody with ⟨%habs_align_all, Hbody⟩
  have hwf_peek : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω ∧
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired ∧
        CallShrWandsBag.fAbsFreeCoherent Ω wit.F_abs wit.F_abs_free wit.callShrBag ∧
        wit.absShrSide.Covers (wit.absLedger.entries.map fun e => (e.aid, e.ℓ_root, e.ℓ_phys, e.pin)) (some wit.callShrBag.addrPins)⌝ ∗
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ := by
    unfold CharonStateInterpBody
    iintro ⟨%hwf, %hcoh, %hinj, %⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, H⟩
    isplitr; · ipureintro; exact ⟨hwf, h10, h9, h7⟩
    isplitr; · ipureintro; exact hwf
    isplitr; · ipureintro; exact hcoh
    isplitr; · ipureintro; exact hinj
    isplitr; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    · iexact H
  icases hwf_peek $$ Hbody with ⟨%⟨hwf, hextPin₁, hfAbsF, habsSide⟩, Hbody⟩
  obtain ⟨rfl, A, hA_mem, hAid, hA_idx⟩ :=
    cs_absHole_read?_loanShr_eq_hole hwf hnotInShr habs_flat hloan
  have hA : Ω.findAbs? aid = some A := by
    simp only [SymLoanTarget.read?] at hloan
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hloan
    · cases hloan
    · rename_i A₀
      have heq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hfa hA_mem hAid
      subst heq; exact hfa
  obtain ⟨hlt_A, hA_elem⟩ := List.getElem?_eq_some_iff.mp hA_idx
  let pre := A.entries.take idx
  let suf := A.entries.drop (idx + 1)
  have hpre_len : pre.length = idx := by simp [pre]; omega
  have hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf := by
    have h1 := (List.take_append_drop idx A.entries).symm
    have h2 := List.drop_eq_getElem_cons hlt_A
    rw [hA_elem] at h2
    rw [h1, h2]; simp [pre, suf, List.append_assoc]
  have hsnap_nol : snap.hasLoans = false :=
    (habs_flat A hA_mem).1 ℓ snap (by rw [hes]; simp)
  have hnoSymB := hno_bsr_sb hnoBor
  have habsAlign := habs_align_all hA (hpre_len ▸ hes) hnoBor
  have hsymB_shad := habsAlign.1
  have hzeroSym := os_stateShrFracSumSym_eq_zero_of_not_containsBorrowShrRes
    (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ wit.complSyms
    hnoBor hsymB_shad
  let extPinMix : CharonExtPinHook T GF sc := fun Ω_x L_x S_x sr_x U_x ed_x ec_x Fa_x sh_x er_x =>
    extPin₂ Ω_x L_x S_x sr_x U_x ed_x ec_x Fa_x sh_x er_x ∨
    (Ω_x = Ω ∧ L_x = wit.L ∧ S_x = wit.S ∧ sr_x = wit.slotRes ∧ U_x = wit.U ∧
     ed_x = wit.edges ∧ ec_x = wit.ectx ∧ Fa_x = wit.F_abs ∧ sh_x = wit.shrReqs ∧
     er_x = wit.extShrRetired ∧
     extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
  have hΩ_ne : ∀ es : List AbsProjEntry, (∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
      Ω.updateAbsEntries aid (pre ++ es ++ suf) ≠ Ω := fun es hes_shr heq => by
    have hlt_cnt : ((Ω.updateAbsEntries aid (pre ++ es ++ suf)).abs.flatMap shrLoansInAbs).count ℓ + 1 ≤
        (Ω.abs.flatMap shrLoansInAbs).count ℓ := by
      obtain ⟨pa, qa, hsp⟩ := List.append_of_mem hA_mem
      have hne_ps : ∀ B ∈ pa ++ qa, B.id ≠ aid := fun B hB hid => by
        have hcnt : (pa ++ A :: qa).countP (fun X => X.id == aid) = 1 := hsp ▸ hwf.partialWF.allUniqueAbs
        rw [List.countP_append, List.countP_cons, beq_iff_eq.mpr hAid] at hcnt
        have hc0 : (pa ++ qa).countP (fun X => X.id == aid) = 0 := by rw [List.countP_append]; simp only [↓reduceIte] at hcnt; omega
        have hpos := List.countP_pos_iff.mpr ⟨B, hB, beq_iff_eq.mpr hid⟩; omega
      let A' : RegionAbs := { A with entries := pre ++ es ++ suf }
      have hupd_abs : (Ω.updateAbsEntries aid (pre ++ es ++ suf)).abs = pa ++ A' :: qa := by
        simp only [SymState.updateAbsEntries]; rw [hsp, List.map_append, List.map_cons]
        have hm1 : pa.map (fun B => if B.id == aid then { B with entries := pre ++ es ++ suf } else B) = pa :=
          (List.map_congr_left fun B hB => by simp [beq_false_of_ne (hne_ps B (List.mem_append_left _ hB))]).trans (List.map_id pa)
        have hm2 : qa.map (fun B => if B.id == aid then { B with entries := pre ++ es ++ suf } else B) = qa :=
          (List.map_congr_left fun B hB => by simp [beq_false_of_ne (hne_ps B (List.mem_append_right _ hB))]).trans (List.map_id qa)
        rw [hm1, hm2, hAid, beq_self_eq_true]; rfl
      have hnil : es.flatMap shrLoansInAbsEntry = [] := by
        suffices h : ∀ gs : List AbsProjEntry, (∀ e ∈ gs, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
            gs.flatMap shrLoansInAbsEntry = [] from h es hes_shr
        intro gs hgs; induction gs with
        | nil => rfl
        | cons e gs ih =>
          obtain ⟨_, _, rfl⟩ := hgs e (.head _)
          simp [shrLoansInAbsEntry, ih (fun z hz => hgs z (.tail _ hz))]
      have hse : (shrLoansInAbs A').count ℓ + 1 = (shrLoansInAbs A).count ℓ := by
        simp only [shrLoansInAbs, A', hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, shrLoansInAbsEntry, hnil]
        simp [List.count_append]; omega
      rw [hupd_abs, hsp]; simp only [List.flatMap_append, List.flatMap_cons, List.count_append]; omega
    rw [heq] at hlt_cnt; omega
  ihave Hbody_m := hext_to_mix $$ Hbody
  -- Shared transport of `ledger'` / `absLedger'` across splicing `(pre ++ es ++ suf)` when `absEntriesShrFracSum` agrees and `absEntriesResFracSum` shrinks:
  have hmk_ledgers : ∀ (es : List AbsProjEntry) (fs_pre fs_es fs_suf : List AbsEntryFrac) (f_drop : AbsEntryFrac)
      (absRem : List (AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym)),
      let Ω_upd := Ω.updateAbsEntries aid (pre ++ es ++ suf)
      let F_abs' : AbsId → List AbsEntryFrac := fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id
      wit.F_abs aid = fs_pre ++ [f_drop] ++ fs_suf →
      fs_pre.length = pre.length → fs_es.length = es.length → fs_suf.length = suf.length →
      valToAbsEntries? snap = some es → snap.hasMutBorrow = false →
      (∀ e ∈ es, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
      (∀ ℓ_p, absEntriesShrFracSum wit.S.ownsSnapFn wit.L es fs_es ℓ_p =
        absEntryFracVal wit.S.ownsSnapFn wit.L ℓ_p (.loanShr ℓ snap) f_drop) →
      (∀ ℓ_r, absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id es fs_es ℓ_r =
        absEntryFracVal (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r (.loanShr ℓ snap) f_drop) →
      (absRem.map (·.ℓ_root)).Nodup →
      (∀ e' ∈ absRem, e' ∈ wit.absLedger.entries) →
      (∀ e' ∈ absRem, e'.ℓ_root ≠ ℓ) →
      (∀ ℓ', ℓ' ≠ ℓ → AbsHostedLoanShr Ω_upd ℓ' → ∃ e' ∈ absRem, e'.ℓ_root = ℓ') →
      wit.ledger.inv ∗ ([∗list] x ∈ absRem, x.retTok) ⊢@{IProp GF}
      ∃ (ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_upd wit.F_loc wit.F_anon F_abs' wit.complSyms)
        (absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_upd wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
        ⌜(∀ e ∈ ledger'.entries, e.q_ret.isSome = true) ∧
         (∀ sn ∈ ledger'.entries.map (·.snap), sn ∈ wit.ledger.entries.map (·.snap)) ∧
         wit.localShrSide.Covers ledger' (some wit.callShrBag.addrPins) ∧
         (∀ e' ∈ absLedger'.entries, ∃ e ∈ wit.absLedger.entries,
           e'.aid = e.aid ∧ e'.ℓ_root = e.ℓ_root ∧ e'.ℓ_phys = e.ℓ_phys ∧ e'.pin = e.pin)⌝ ∗
        ledger'.inv ∗ absLedger'.inv := by
    intro es fs_pre fs_es fs_suf f_drop absRem Ω_upd F_abs' hfs_eq hlp_f hle_f hls_f hval_es hsnap_nom hes_shr hsum_p hsum_s hrem_nd hrem_mem hrem_ne hcov'
    have hupd_eq : Ω_upd = Ω.updateAbs aid (fun _ => { A with entries := pre ++ es ++ suf }) := by
      dsimp only [Ω_upd, SymState.updateAbsEntries, SymState.updateAbs]; congr 1
      refine List.map_congr_left fun B hB => ?_
      by_cases hid : B.id = aid
      · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hid; simp [beq_iff_eq.mpr hid, hBA]
      · simp [beq_false_of_ne hid]
    obtain ⟨pa, qa, hsp⟩ := List.append_of_mem hA_mem
    have hne_ps : ∀ B ∈ pa ++ qa, B.id ≠ aid := fun B hB hid => by
      have hcnt : (pa ++ A :: qa).countP (fun X => X.id == aid) = 1 := hsp ▸ hwf.partialWF.allUniqueAbs
      rw [List.countP_append, List.countP_cons, beq_iff_eq.mpr hAid] at hcnt
      have hc0 : (pa ++ qa).countP (fun X => X.id == aid) = 0 := by rw [List.countP_append]; simp only [↓reduceIte] at hcnt; omega
      have hpos := List.countP_pos_iff.mpr ⟨B, hB, beq_iff_eq.mpr hid⟩; omega
    let A' : RegionAbs := { A with entries := pre ++ es ++ suf }
    have hupd_abs : Ω_upd.abs = pa ++ A' :: qa := by
      rw [hupd_eq]; dsimp only [SymState.updateAbs]; rw [hsp, List.map_append, List.map_cons]
      have hm1 : pa.map (fun B => if B.id == aid then A' else B) = pa :=
        (List.map_congr_left fun B hB => by simp [beq_false_of_ne (hne_ps B (List.mem_append_left _ hB))]).trans (List.map_id pa)
      have hm2 : qa.map (fun B => if B.id == aid then A' else B) = qa :=
        (List.map_congr_left fun B hB => by simp [beq_false_of_ne (hne_ps B (List.mem_append_right _ hB))]).trans (List.map_id qa)
      rw [hm1, hm2, hAid, beq_self_eq_true]; rfl
    have habs_shr_eq : ∀ (ownsSnap : LLBC.Loan → Bool) (L₀ : LLBC.Loan → LLBC.Loan) ℓ_p,
        (∀ ℓ_a, absEntriesShrFracSum ownsSnap L₀ es fs_es ℓ_a = absEntryFracVal ownsSnap L₀ ℓ_a (.loanShr ℓ snap) f_drop) →
        (Ω_upd.abs.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_p).sum =
        (Ω.abs.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (wit.F_abs B.id) ℓ_p).sum := by
      intro ownsSnap L₀ ℓ_p hsp_fn
      rw [hupd_abs, hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hm1 : (pa.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_p) =
          (pa.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (wit.F_abs B.id) ℓ_p) :=
        List.map_congr_left fun B hB => by simp [F_abs', beq_false_of_ne (hne_ps B (List.mem_append_left _ hB))]
      have hm2 : (qa.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (F_abs' B.id) ℓ_p) =
          (qa.map fun B => absEntriesShrFracSum ownsSnap L₀ B.entries (wit.F_abs B.id) ℓ_p) :=
        List.map_congr_left fun B hB => by simp [F_abs', beq_false_of_ne (hne_ps B (List.mem_append_right _ hB))]
      have hA_eq : absEntriesShrFracSum ownsSnap L₀ A'.entries (F_abs' A'.id) ℓ_p =
          absEntriesShrFracSum ownsSnap L₀ A.entries (wit.F_abs A.id) ℓ_p := by
        dsimp only [A', F_abs']; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte]; rw [hes, hfs_eq]
        rw [absEntriesShrFracSum_append _ _ _ _ _ _ (by simp [hlp_f, hle_f]),
            absEntriesShrFracSum_append _ _ _ _ _ _ hlp_f.symm,
            absEntriesShrFracSum_append _ _ _ _ _ _ (by simp [hlp_f]),
            absEntriesShrFracSum_append _ _ _ _ _ _ hlp_f.symm,
            absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, Rat.add_zero, hsp_fn ℓ_p]
      rw [hm1, hm2, hA_eq]
    have habs_res_le : ∀ ℓ_r,
        (Ω_upd.abs.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (F_abs' B.id) ℓ_r).sum ≤
        (Ω.abs.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (wit.F_abs B.id) ℓ_r).sum := by
      intro ℓ_r
      rw [hupd_abs, hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hm1 : (pa.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (F_abs' B.id) ℓ_r) =
          (pa.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (wit.F_abs B.id) ℓ_r) :=
        List.map_congr_left fun B hB => by simp [F_abs', beq_false_of_ne (hne_ps B (List.mem_append_left _ hB))]
      have hm2 : (qa.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (F_abs' B.id) ℓ_r) =
          (qa.map fun B => absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id B.entries (wit.F_abs B.id) ℓ_r) :=
        List.map_congr_left fun B hB => by simp [F_abs', beq_false_of_ne (hne_ps B (List.mem_append_right _ hB))]
      have hA_le : absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id A'.entries (F_abs' A'.id) ℓ_r ≤
          absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id A.entries (wit.F_abs A.id) ℓ_r := by
        dsimp only [A', F_abs']; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte]; rw [hes, hfs_eq]
        have happ : ∀ e₁ e₂ f₁ f₂, e₁.length = f₁.length →
            absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id (e₁ ++ e₂) (f₁ ++ f₂) ℓ_r =
              absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id e₁ f₁ ℓ_r +
              absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id e₂ f₂ ℓ_r := fun e₁ e₂ f₁ f₂ hl => by
          simp [absEntriesResFracSum, List.zip_append hl, List.map_append, List.sum_append]
        rw [happ _ _ _ _ (by simp [hlp_f, hle_f]), happ _ _ _ _ hlp_f.symm,
            happ _ _ _ _ (by simp [hlp_f]), happ _ _ _ _ hlp_f.symm,
            absEntriesResFracSum_cons, show absEntriesResFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id [] [] ℓ_r = 0 from rfl, Rat.add_zero]
        have h0 := cs_absEntriesResFracSum_zero_of_shrOnly (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r es fs_es hes_shr
        have hnn := absEntryResFracVal_nonneg (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r (.loanShr ℓ snap) f_drop
        grind
      rw [hm1, hm2]; grind
    have hphys_eq : ∀ ℓ_p,
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω_upd wit.Γ_symB wit.L wit.F_loc wit.F_anon F_abs' ℓ_p wit.complSyms =
        stateShrFracSumPhys wit.S.ownsSnapFn sc.env.krate Ω wit.Γ_symB wit.L wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun ℓ_p => by
      unfold stateShrFracSumPhys
      have hl : Ω_upd.locals = Ω.locals := rfl; have ha : Ω_upd.anons = Ω.anons := rfl
      rw [hl, ha, habs_shr_eq wit.S.ownsSnapFn wit.L ℓ_p hsum_p]
    have hsym_eq : ∀ ℓ_r,
        stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω_upd wit.Γ_symB wit.F_loc wit.F_anon F_abs' ℓ_r wit.complSyms =
        stateShrFracSumSym (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs ℓ_r wit.complSyms := fun ℓ_r => by
      unfold stateShrFracSumSym stateShrFracSumPhys
      have hl : Ω_upd.locals = Ω.locals := rfl; have ha : Ω_upd.anons = Ω.anons := rfl
      rw [hl, ha, habs_shr_eq (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r hsum_s]
    have hres_le : ∀ ℓ_r,
        stateResOnlyFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω_upd id wit.F_loc wit.F_anon F_abs' ℓ_r ≤
        stateResOnlyFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω id wit.F_loc wit.F_anon wit.F_abs ℓ_r := fun ℓ_r => by
      unfold stateResOnlyFracSum
      have hl : Ω_upd.locals = Ω.locals := rfl; have ha : Ω_upd.anons = Ω.anons := rfl
      rw [hl, ha]; have := habs_res_le ℓ_r; grind
    have hcon_shr : ∀ ℓ_r, SymStateContainsBorrowShr Ω ℓ_r → SymStateContainsBorrowShr Ω_upd ℓ_r := by
      intro ℓ_r hbr; rcases hbr with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hm⟩
      · exact Or.inl ⟨x, v, hx, hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
      · rw [hsp, List.mem_append, List.mem_cons] at hB
        rcases hB with h1 | rfl | h2
        · exact Or.inr (Or.inr ⟨B, hupd_abs ▸ List.mem_append_left _ h1, e, he, hm⟩)
        · rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at he
          rcases he with (h1 | rfl) | h2
          · exact Or.inr (Or.inr ⟨A', hupd_abs ▸ List.mem_append_right _ (.head _), e, List.mem_append_left _ (List.mem_append_left _ h1), hm⟩)
          · obtain ⟨ty_b, hty_b⟩ := cs_valToAbsEntries?_borrowShrLeaf_mem snap hsnap_nol hsnap_nom hval_es hm
            exact Or.inr (Or.inr ⟨A', hupd_abs ▸ List.mem_append_right _ (.head _), .borrowShr ℓ_r ty_b,
              List.mem_append_left _ (List.mem_append_right _ hty_b), rfl⟩)
          · exact Or.inr (Or.inr ⟨A', hupd_abs ▸ List.mem_append_right _ (.head _), e, List.mem_append_right _ h2, hm⟩)
        · exact Or.inr (Or.inr ⟨B, hupd_abs ▸ List.mem_append_right _ (.tail _ h2), e, he, hm⟩)
    have hA_sb_le : ∀ ℓ_p,
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A'.entries +
          absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A'.entries (F_abs' A'.id) ℓ_p ≤
        absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p A.entries +
          absEntriesSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L A.entries (wit.F_abs A.id) ℓ_p := fun ℓ_p => by
      dsimp only [A', F_abs']; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte]; rw [hes, hfs_eq]
      rw [cs_absProjBorrowsShrFracSum_append, cs_absProjBorrowsShrFracSum_append,
        cs_absProjBorrowsShrFracSum_append, cs_absProjBorrowsShrFracSum_append,
        cs_absProjBorrowsShrFracSum_zero_of_shrOnly sc.env.krate wit.Γ_symB wit.L ℓ_p es hes_shr,
        show absProjBorrowsShrFracSum sc.env.krate wit.Γ_symB wit.L ℓ_p [.loanShr ℓ snap] = 0 from by
          simp [absProjBorrowsShrFracSum],
        cs_absEntriesSymBShrFracSum_append _ _ _ _ _ _ _ _ (by simp [hlp_f, hle_f]),
        cs_absEntriesSymBShrFracSum_append _ _ _ _ _ _ _ _ hlp_f.symm,
        cs_absEntriesSymBShrFracSum_append _ _ _ _ _ _ _ _ (by simp [hlp_f]),
        cs_absEntriesSymBShrFracSum_append _ _ _ _ _ _ _ _ hlp_f.symm,
        cs_absEntriesSymBShrFracSum_zero_of_shrOnly wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p es fs_es hes_shr,
        absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_nil, Rat.add_zero]
      have hnn := absEntrySymBShrFracVal_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p (.loanShr ℓ snap) f_drop
      grind
    let trLoc : LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.complSyms →
        LocalShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_upd
          wit.F_loc wit.F_anon F_abs' wit.complSyms := fun e =>
      { ℓ_root := e.ℓ_root, snap := e.snap, τ_snap := e.τ_snap, polyTy := e.polyTy
        place := e.place, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret
        F_snap := e.F_snap, ownSnapRel := e.ownSnapRel
        hosted := let ⟨sh, hr⟩ := e.hosted; ⟨sh, by cases sh <;> exact hr⟩
        hL := e.hL, hS := e.hS
        hsum := by rw [hphys_eq e.ℓ_phys]; exact e.hsum
        hshadow := by
          obtain ⟨⟨hs_loc, hs_an, hs_abs, hs_comp⟩, ⟨ha_shr, ha_res⟩⟩ := e.hshadow
          refine ⟨⟨fun y vy hy => (hs_loc y vy hy).imp id (hcon_shr e.ℓ_root),
            fun u vu hu => (hs_an u vu hu).imp id (hcon_shr e.ℓ_root),
            fun B hB => ?_, (hs_comp).imp id (hcon_shr e.ℓ_root)⟩,
            ⟨fun ℓ_v hne hL => by rw [hsym_eq ℓ_v]; exact (ha_shr ℓ_v hne hL).imp id (hcon_shr e.ℓ_root),
             fun ℓ_v hne hL => by
               have h0 := ha_res ℓ_v hne hL
               have hle := hres_le ℓ_v
               have hnn := stateResOnlyFracSum_nonneg (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) Ω_upd id wit.F_loc wit.F_anon F_abs' ℓ_v
               grind⟩⟩
          rw [hupd_abs, List.mem_append, List.mem_cons] at hB
          rcases hB with h1 | rfl | h2
          · have hB0 : B ∈ Ω.abs := hsp ▸ List.mem_append_left _ h1
            have hne : B.id ≠ aid := hne_ps B (List.mem_append_left _ h1)
            simpa only [F_abs', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using
              (hs_abs B hB0).imp id (hcon_shr e.ℓ_root)
          · rcases hs_abs A hA_mem with h0 | hsb
            · left
              have hle := hA_sb_le e.ℓ_phys
              have hn1 := absProjBorrowsShrFracSum_nonneg sc.env.krate wit.Γ_symB wit.L e.ℓ_phys A'.entries
              have hn2 := absEntriesSymBShrFracSum_nonneg wit.S.ownsSnapFn wit.Γ_symB wit.L e.ℓ_phys A'.entries (F_abs' A'.id)
              rw [hAid] at h0; grind
            · exact Or.inr (hcon_shr e.ℓ_root hsb)
          · have hB0 : B ∈ Ω.abs := hsp ▸ List.mem_append_right _ (.tail _ h2)
            have hne : B.id ≠ aid := hne_ps B (List.mem_append_right _ h2)
            simpa only [F_abs', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] using
              (hs_abs B hB0).imp id (hcon_shr e.ℓ_root)
        unshareWand := e.unshareWand, ownSnapToFrac := e.ownSnapToFrac }
    let ledger' : LocalShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt Ω_upd
        wit.F_loc wit.F_anon F_abs' wit.complSyms :=
      { entries := wit.ledger.entries.map trLoc
        nodupRoot := by rw [List.map_map]; exact wit.ledger.nodupRoot
        covers := fun ℓ_r ⟨sh, sn, hr⟩ => by
          obtain ⟨e, he, hr'⟩ := wit.ledger.covers ℓ_r ⟨sh, sn, by cases sh <;> exact hr⟩
          exact ⟨trLoc e, List.mem_map_of_mem he, hr'⟩ }
    have hno_abs_upd : ¬ AbsHostedLoanShr Ω_upd ℓ := fun ⟨B, hB, sn, hs⟩ => by
      have hdef : Ω.allLoanDefs.count ℓ ≤ 1 := (uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
      rw [count_allLoanDefs_eq] at hdef
      have hpos_A : 1 ≤ (shrLoansInAbs A).count ℓ := List.count_pos_iff.mpr
        (by simp only [shrLoansInAbs, List.mem_flatMap]; exact ⟨.loanShr ℓ snap, by rw [hes]; simp, by simp [shrLoansInAbsEntry]⟩)
      have hnil_es : es.flatMap shrLoansInAbsEntry = [] := by
        suffices h : ∀ gs : List AbsProjEntry, (∀ e ∈ gs, ∃ ℓ' ty', e = .borrowShr ℓ' ty') →
            gs.flatMap shrLoansInAbsEntry = [] from h es hes_shr
        intro gs hgs; induction gs with
        | nil => rfl
        | cons e gs ih =>
          obtain ⟨_, _, rfl⟩ := hgs e (.head _); simp [shrLoansInAbsEntry, ih (fun z hz => hgs z (.tail _ hz))]
      have hcnt_B : 1 ≤ (shrLoansInAbs B).count ℓ := List.count_pos_iff.mpr
        (by simp only [shrLoansInAbs, List.mem_flatMap]; exact ⟨.loanShr ℓ sn, hs, by simp [shrLoansInAbsEntry]⟩)
      rw [hupd_abs, List.mem_append, List.mem_cons] at hB
      rcases hB with h1 | rfl | h2
      · obtain ⟨pa₁, pa₂, rfl⟩ := List.append_of_mem h1
        rw [hsp] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega
      · dsimp only [A'] at hs; rw [List.mem_append, List.mem_append] at hs
        have hor : .loanShr ℓ sn ∈ pre ∨ .loanShr ℓ sn ∈ suf := by
          rcases hs with (h1 | h2) | h3
          · exact Or.inl h1
          · obtain ⟨_, _, hc⟩ := hes_shr (.loanShr ℓ sn) h2; cases hc
          · exact Or.inr h3
        have hpos2 : 2 ≤ (shrLoansInAbs A).count ℓ := by
          rcases hor with hp | hq
          · obtain ⟨p1, p2, hp_eq⟩ := List.append_of_mem hp
            simp only [shrLoansInAbs, hes, hp_eq]; simp [List.flatMap_append, List.flatMap_cons, List.count_append, shrLoansInAbsEntry]; omega
          · obtain ⟨q1, q2, hq_eq⟩ := List.append_of_mem hq
            simp only [shrLoansInAbs, hes, hq_eq]; simp [List.flatMap_append, List.flatMap_cons, List.count_append, shrLoansInAbsEntry]; omega
        rw [hsp] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega
      · obtain ⟨qa₁, qa₂, rfl⟩ := List.append_of_mem h2
        rw [hsp] at hdef; simp [List.flatMap_append, List.flatMap_cons, List.count_append] at hdef; omega
    let trAbs : ∀ (e : AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω
        wit.F_loc wit.F_anon wit.F_abs wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym),
        e ∈ absRem →
        AbsShrLoanLedgerEntry T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_upd
          wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym := fun e he =>
      { aid := e.aid, ℓ_root := e.ℓ_root, ℓ_phys := e.ℓ_phys, pin := e.pin, q_ret := e.q_ret, q_tot := e.q_tot
        hosted := by
          obtain ⟨B, hB, hid, sn, hs⟩ := e.hosted
          by_cases hBa : B.id = aid
          · have hBA := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB hBa; subst hBA
            rw [hes, List.mem_append, List.mem_append, List.mem_singleton] at hs
            refine ⟨A', hupd_abs ▸ List.mem_append_right _ (.head _), hAid ▸ hBa ▸ hid, sn, ?_⟩
            dsimp only [A']; rcases hs with (h1 | hc) | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · injection hc with heq _; exact absurd heq (hrem_ne e he)
            · exact List.mem_append_right _ h2
          · rw [hsp, List.mem_append, List.mem_cons] at hB
            rcases hB with h1 | rfl | h2
            · exact ⟨B, hupd_abs ▸ List.mem_append_left _ h1, hid, sn, hs⟩
            · exact absurd hAid hBa
            · exact ⟨B, hupd_abs ▸ List.mem_append_right _ (.tail _ h2), hid, sn, hs⟩
        hL := e.hL, hS := e.hS
        hq_tot := fun B hB hid hcan q hq => by
          rw [hupd_abs, List.mem_append, List.mem_cons] at hB
          rcases hB with h1 | rfl | h2
          · exact e.hq_tot B (hsp ▸ List.mem_append_left _ h1) hid hcan q hq
          · exact e.hq_tot A hA_mem (by simpa [A', hAid] using hid) hcan q hq
          · exact e.hq_tot B (hsp ▸ List.mem_append_right _ (.tail _ h2)) hid hcan q hq
        hscaledQtot := e.hscaledQtot
        hsum := by rw [hsym_eq e.ℓ_root]; exact e.hsum }
    let entries_abs' := absRem.attach.map fun p => trAbs p.1 p.2
    have hmap_abs_eq : entries_abs'.map (·.ℓ_root) = absRem.map (·.ℓ_root) := by
      refine List.ext_getElem (by simp [entries_abs']) fun i _ _ => rfl
    let absLedger' : AbsShrLoanLedger T GF Eff pc sc.env wit.L wit.Γ_symB wit.S γt Ω_upd
        wit.F_loc wit.F_anon F_abs' wit.shrReqs wit.complSyms wit.callShrBag.cancelledFracSym :=
      { entries := entries_abs'
        nodupRoot := by rw [hmap_abs_eq]; exact hrem_nd
        covers := fun ℓ' hhr => by
          by_cases hℓ' : ℓ' = ℓ
          · exact absurd (hℓ' ▸ hhr) hno_abs_upd
          · obtain ⟨e', he', rfl⟩ := hcov' ℓ' hℓ' hhr
            exact ⟨trAbs e' he', List.mem_map.mpr ⟨⟨e', he'⟩, List.mem_attach _ _, rfl⟩, rfl⟩ }
    iintro ⟨Hled, Hrem⟩
    iexists ledger', absLedger'
    isplitr
    · ipureintro
      refine ⟨fun e' he' => by obtain ⟨e, _, rfl⟩ := List.mem_map.mp he'; exact hqret e ‹_›,
        fun sn hsn => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hsn
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          exact List.mem_map_of_mem he,
        LocalShrSidecar.Covers.of_addrPins (fun e' he' => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
          obtain ⟨s, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hlocSide.lookup he
          exact ⟨s, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩) hlocSide.2,
        fun e' he' => by
          simp only [absLedger', entries_abs', List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
          rcases he' with ⟨e, he, rfl⟩
          exact ⟨e, hrem_mem e he, rfl, rfl, rfl, rfl⟩⟩
    isplitl [Hled]
    · unfold LocalShrLoanLedger.inv; dsimp only [ledger']; rw [BigSepL.bigSepL_map]
      iexact Hled
    · unfold AbsShrLoanLedger.inv; dsimp only [absLedger', entries_abs']
      suffices h : ∀ xs : List { x // x ∈ absRem },
          ([∗list] x ∈ xs, x.1.retTok) ⊢@{IProp GF} ([∗list] x ∈ xs.map (fun p => trAbs p.1 p.2), x.retTok) by
        have hm : (absRem.attach.map (fun p => (trAbs p.1 p.2).retTok)) =
            (absRem.attach.map (fun p => trAbs p.1 p.2)).map (fun x => x.retTok) := by
          simp only [List.map_map, Function.comp_def]
        exact (by simpa only [List.map_map, Function.comp_def] using h absRem.attach)
      intro xs; induction xs with
      | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
      | cons x xs ih =>
        simp only [List.map_cons]
        iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [Hx]; · iexact Hx
        · exact ih $$ Hxs
  cases hcan : A.canEnd
  · -- Case 1: `A.canEnd = false`
    obtain ⟨hval_eq, hsn_nob, _⟩ := habsAlign.2.1 hcan
    have hnom_snap := cs_valToAbsEntries?_empty_imp_hasMutBorrow_false snap hval_eq
    have hsp_eq := cs_absHole_splice_state sc γt γf fr Ω env_exec wit hA hes hnoBor hnoSelf
      (fun _ h => by cases h) hnoSymB hval_eq hsnap_nol hnom_snap extPinMix
      (fun fs_pre fs_suf f_drop e_drop absRem hfs_eq hlp_f hls_f he_mem he_root he_aid hrem_ne hrem_nd hrem_mem hcov' => by
        iintro Hdrop He_tok Hrem Hbag Hled Hret Hpool
        have hz_sum_p : ∀ ℓ_p, absEntryFracVal wit.S.ownsSnapFn wit.L ℓ_p (.loanShr ℓ snap) f_drop = 0 := fun ℓ_p => by
          cases f_drop <;> simp only [absEntryFracVal]; split <;> try rfl
          exact cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil wit.S.ownsSnapFn wit.L ℓ_p _ snap hsnap_nol hsn_nob hval_eq
        have hz_sum_s : ∀ ℓ_r, absEntryFracVal (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r (.loanShr ℓ snap) f_drop = 0 := fun ℓ_r => by
          cases f_drop <;> simp only [absEntryFracVal]; split <;> try rfl
          exact cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r _ snap hsnap_nol hsn_nob hval_eq
        icases (hmk_ledgers [] fs_pre [] fs_suf f_drop absRem hfs_eq hlp_f rfl hls_f hval_eq hnom_snap
            (fun _ h => by cases h) (fun ℓ_p => (hz_sum_p ℓ_p).symm) (fun ℓ_r => (hz_sum_s ℓ_r).symm)
            hrem_nd hrem_mem hrem_ne hcov') $$ [Hled Hrem] with
          ⟨%ledger', %absLedger', %⟨hqret', hsn_led, hlocSide', habs_cov⟩, Hled', HabsLed'⟩
        · iframe Hled Hrem
        by_cases hclean : wit.callShrBag.cancelledFracSym ℓ = 0 ∧
            ∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ
        · have he_qret : e_drop.q_ret = some e_drop.q_tot := by
            have hs := e_drop.hsum
            rw [he_root, hzeroSym, hclean.1, Rat.add_zero, Rat.add_zero] at hs
            cases hqr : e_drop.q_ret with
            | none => rw [hqr, optQpVal_none] at hs; exfalso; have := e_drop.q_tot.2; rw [← hs] at this; exact absurd this (by decide)
            | some q => rw [hqr, optQpVal_some] at hs; exact congrArg some (Subtype.ext hs)
          let r_ret : LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc := (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin)
          let extRet' := r_ret :: wit.extShrRetired
          have hext_clean : extPinMix (Ω.updateAbsEntries aid (pre ++ [] ++ suf)) wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
              (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs extRet' := by
            refine Or.inl (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
              (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs extRet'
              rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun r hr => ⟨rfl, fun hno => by
                rcases List.mem_cons.mp hr with rfl | htl
                · exact e_drop.hS
                · exact absurd htl hno⟩)
              rfl rfl rfl rfl ?_ (fun _ _ h => h) (fun r hr => List.mem_cons_of_mem _ hr) ?_ hextPin₁)
            · intro B hB B₀ hB₀ hid hBcan ℓ₀ τ₀ q₀ hz
              by_cases hBa : B.id = aid
              · have hB_eq := (hwf.partialWF.allUniqueAbs.updateAbsEntries aid _).eq_of_findAbs?
                  (SymState.findAbs?_updateAbsEntries_self hA _) hB (by simp [hAid, hBa])
                have hB₀_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB₀ (hBa ▸ hid)
                subst hB_eq; subst hB₀_eq
                dsimp only; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte] at hz ⊢
                rw [hes, hfs_eq, List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm,
                  List.mem_append, List.mem_append, List.mem_singleton] at hz
                rw [List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm, List.mem_append, List.mem_append]
                rcases hz with (h1 | hc) | h2
                · exact Or.inl (Or.inl h1)
                · injection hc with he _; cases he
                · exact Or.inr h2
              · have hB_mem : B ∈ Ω.abs := by
                  simp only [SymState.updateAbsEntries, List.mem_map] at hB
                  rcases hB with ⟨C, hC, rfl⟩; by_cases hc : C.id = aid
                  · exfalso; exact hBa (by simp [hc])
                  · simpa [beq_false_of_ne hc] using hC
                have hBeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs?
                  ((hwf.partialWF.allUniqueAbs.findAbs?_eq_some_iff_mem B₀).mpr hB₀) hB_mem hid; subst hBeq
                simpa [beq_false_of_ne hBa] using hz
            · intro _
              refine ⟨e_drop.q_tot, e_drop.pin, (he_root ▸ e_drop.hL) ▸ e_drop.hS, e_drop.hscaledQtot, Or.inl ?_⟩
              have hLp : e_drop.ℓ_phys = wit.L ℓ := (he_root ▸ e_drop.hL).symm
              simpa only [r_ret, hLp] using List.mem_cons_self (a := r_ret) (l := wit.extShrRetired)
          imodintro
          iexists [], ledger', absLedger', none, extRet'
          isplitr
          · ipureintro
            refine ⟨rfl, fun _ h => by cases h, fun w hw => ⟨hclean.2 w hw, cs_cancelledFracSym_zero_imp_parked_ne _ hclean.1 w hw⟩,
              hqret', hsn_led, hlocSide', habs_cov, hext_clean⟩
          isplitr; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          isplitl [Hled']; · iexact Hled'
          isplitl [HabsLed']; · iexact HabsLed'
          isplitl [Hbag]; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag; itrivial
          isplitl [He_tok Hret]
          · iunfold CharonExtRetInv at Hret ⊢
            icases Hret with ⟨Hret_l, Hsp_w⟩
            isplitr [Hsp_w]
            · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
              isplitl [He_tok]
              · unfold CharonExtRetEntryProp; ileft; dsimp only [AbsShrLoanLedgerEntry.retTok] at He_tok; rw [he_qret] at He_tok; iexact He_tok
              · exact Hret_l
            · exact Hsp_w
          · iexact Hpool
        · let r_new : CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt :=
            { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin, q_ret := e_drop.q_ret,
              q_tot := e_drop.q_tot, hL := he_root ▸ e_drop.hL, hS := e_drop.hS }
          have hr_prop : r_new.ℓ_root = ℓ ∧ optQpVal r_new.q_ret + wit.callShrBag.cancelledFracSym ℓ = r_new.q_tot.val ∧
              (∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r_new.q_tot = p.2) := by
            refine ⟨rfl, ?_, fun w hw p hp _ hpl => ?_⟩
            · have hs := e_drop.hsum; rw [he_root, hzeroSym, Rat.add_zero] at hs; exact hs
            · obtain ⟨hp1, pin_p, hSp, hsc_p⟩ := cs_wandListWf_retLoans_props hfAbsF.2.2.2 w hw p hp
              have hpin_eq : pin_p = e_drop.pin := by
                have h1 := e_drop.hS; rw [← e_drop.hL, he_root, ← hpl, hSp] at h1; exact Option.some.inj h1
              have hq1 : e_drop.q_tot = 1 := e_drop.hscaledQtot (hpin_eq ▸ hsc_p)
              exact hq1.trans hp1.symm
          have hrel_bag : (cs_callShrWandsBag_spliceAbsEntry wit.callShrBag aid pre.length ([] : List AbsProjEntry).length (some r_new)).relays =
              r_new :: wit.callShrBag.relays := rfl
          by_cases hcr : e_drop.pin.isCallRetHi = true
          · have hext_rel : extPinMix (Ω.updateAbsEntries aid (pre ++ [] ++ suf)) wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
                (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs wit.extShrRetired := by
              refine Or.inl (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
                (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs wit.extShrRetired
                rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun r hr => ⟨rfl, fun hno => absurd hr hno⟩)
                rfl rfl rfl rfl ?_ (fun _ _ h => h) (fun _ h => h) ?_ hextPin₁)
              · intro B hB B₀ hB₀ hid hBcan ℓ₀ τ₀ q₀ hz
                by_cases hBa : B.id = aid
                · have hB_eq := (hwf.partialWF.allUniqueAbs.updateAbsEntries aid _).eq_of_findAbs?
                    (SymState.findAbs?_updateAbsEntries_self hA _) hB (by simp [hAid, hBa])
                  have hB₀_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB₀ (hBa ▸ hid)
                  subst hB_eq; subst hB₀_eq
                  dsimp only; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte] at hz ⊢
                  rw [hes, hfs_eq, List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm,
                    List.mem_append, List.mem_append, List.mem_singleton] at hz
                  rw [List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm, List.mem_append, List.mem_append]
                  rcases hz with (h1 | hc) | h2
                  · exact Or.inl (Or.inl h1)
                  · injection hc with he _; cases he
                  · exact Or.inr h2
                · have hB_mem : B ∈ Ω.abs := by
                    simp only [SymState.updateAbsEntries, List.mem_map] at hB
                    rcases hB with ⟨C, hC, rfl⟩; by_cases hc : C.id = aid
                    · exfalso; exact hBa (by simp [hc])
                    · simpa [beq_false_of_ne hc] using hC
                  have hBeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs?
                    ((hwf.partialWF.allUniqueAbs.findAbs?_eq_some_iff_mem B₀).mpr hB₀) hB_mem hid; subst hBeq
                  simpa [beq_false_of_ne hBa] using hz
              · intro _
                exact ⟨e_drop.q_tot, e_drop.pin, (he_root ▸ e_drop.hL) ▸ e_drop.hS, e_drop.hscaledQtot, Or.inr hcr⟩
            imodintro
            iexists [], ledger', absLedger', some r_new, wit.extShrRetired
            isplitr
            · ipureintro; exact ⟨rfl, fun _ h => by cases h, hr_prop, hqret', hsn_led, hlocSide', habs_cov, hext_rel⟩
            isplitr; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            isplitl [Hled']; · iexact Hled'
            isplitl [HabsLed']; · iexact HabsLed'
            isplitl [Hbag He_tok]; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag He_tok
            isplitl [Hret]
            · rw [hrel_bag]
              iapply (CharonExtRetInv_congr (fun rel hm _ => ⟨rel, .tail _ hm, rfl, rfl, rfl⟩))
              iexact Hret
            · iexact Hpool
          · have hcr_f : e_drop.pin.isCallRetHi = false := Bool.eq_false_iff.mpr hcr
            let r_ret : LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc := (ℓ, e_drop.ℓ_phys, e_drop.q_tot, e_drop.pin)
            let extRet' := r_ret :: wit.extShrRetired
            have hext_rel : extPinMix (Ω.updateAbsEntries aid (pre ++ [] ++ suf)) wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
                (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs extRet' := by
              refine Or.inl (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
                (fun id => if id == aid then fs_pre ++ [] ++ fs_suf else wit.F_abs id) wit.shrReqs extRet'
                rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
                (fun r hr => ⟨rfl, fun hno => by
                  rcases List.mem_cons.mp hr with rfl | htl
                  · exact e_drop.hS
                  · exact absurd htl hno⟩)
                rfl rfl rfl rfl ?_ (fun _ _ h => h) (fun r hr => List.mem_cons_of_mem _ hr) ?_ hextPin₁)
              · intro B hB B₀ hB₀ hid hBcan ℓ₀ τ₀ q₀ hz
                by_cases hBa : B.id = aid
                · have hB_eq := (hwf.partialWF.allUniqueAbs.updateAbsEntries aid _).eq_of_findAbs?
                    (SymState.findAbs?_updateAbsEntries_self hA _) hB (by simp [hAid, hBa])
                  have hB₀_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB₀ (hBa ▸ hid)
                  subst hB_eq; subst hB₀_eq
                  dsimp only; rw [hAid, beq_self_eq_true]; simp only [↓reduceIte] at hz ⊢
                  rw [hes, hfs_eq, List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm,
                    List.mem_append, List.mem_append, List.mem_singleton] at hz
                  rw [List.zip_append (by simp [hlp_f]), List.zip_append hlp_f.symm, List.mem_append, List.mem_append]
                  rcases hz with (h1 | hc) | h2
                  · exact Or.inl (Or.inl h1)
                  · injection hc with he _; cases he
                  · exact Or.inr h2
                · have hB_mem : B ∈ Ω.abs := by
                    simp only [SymState.updateAbsEntries, List.mem_map] at hB
                    rcases hB with ⟨C, hC, rfl⟩; by_cases hc : C.id = aid
                    · exfalso; exact hBa (by simp [hc])
                    · simpa [beq_false_of_ne hc] using hC
                  have hBeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs?
                    ((hwf.partialWF.allUniqueAbs.findAbs?_eq_some_iff_mem B₀).mpr hB₀) hB_mem hid; subst hBeq
                  simpa [beq_false_of_ne hBa] using hz
              · intro _
                refine ⟨e_drop.q_tot, e_drop.pin, (he_root ▸ e_drop.hL) ▸ e_drop.hS, e_drop.hscaledQtot, Or.inl ?_⟩
                have hLp : e_drop.ℓ_phys = wit.L ℓ := (he_root ▸ e_drop.hL).symm
                simpa only [r_ret, hLp] using List.mem_cons_self (a := r_ret) (l := wit.extShrRetired)
            imodintro
            iexists [], ledger', absLedger', some r_new, extRet'
            isplitr
            · ipureintro; exact ⟨rfl, fun _ h => by cases h, hr_prop, hqret', hsn_led, hlocSide', habs_cov, hext_rel⟩
            isplitr; · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
            isplitl [Hled']; · iexact Hled'
            isplitl [HabsLed']; · iexact HabsLed'
            isplitl [Hbag He_tok]; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag He_tok
            isplitl [Hret]
            · rw [hrel_bag]; iunfold CharonExtRetInv at Hret ⊢
              icases Hret with ⟨Hret_l, Hsp_w⟩
              isplitr [Hsp_w]
              · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
                isplitr
                · unfold CharonExtRetEntryProp; iright; ipureintro; exact ⟨hcr_f, r_new, .head _, rfl, rfl, rfl⟩
                · iapply (CharonExtRetList_congr_relays wit.extShrRetired (fun rel hm _ => ⟨rel, .tail _ hm, rfl, rfl, rfl⟩))
                  exact Hret_l
              · exact Hsp_w
            · iexact Hpool)
    imod (hsp_eq $$ Hbody_m Hpool) with ⟨Hpool', Hstate'⟩
    imodintro; iframe Hpool'
    exact hext_from_mix [] (fun _ h => by cases h) $$ Hstate'
  · -- Case 2: `A.canEnd = true`
    have hs_align_fn := habsAlign.2.2 hcan
    have hhost_init : AbsHostedLoanShr Ω ℓ := ⟨A, hA_mem, snap, by rw [hes]; simp⟩
    obtain ⟨e₀, he₀_mem, he₀_root⟩ := wit.absLedger.covers ℓ hhost_init
    have he₀_aid : e₀.aid = aid := by
      obtain ⟨B, hB, hBid, _, hsn⟩ := e₀.hosted; rw [he₀_root] at hsn
      have h1 := hwf.partialWF.uniqueLoanDefs.1 ℓ (.abs A (.loanShr ℓ snap)) (.abs B (.loanShr ℓ _))
        (by simp [mem_allLoanDefs_iff]; exact ⟨A, hA_mem, .loanShr ℓ snap, by rw [hes]; simp, rfl⟩)
        (by simp [mem_allLoanDefs_iff]; exact ⟨B, hB, .loanShr ℓ _, hsn, rfl⟩)
      cases h1; exact hBid.symm.trans hAid
    obtain ⟨s, hs_mem, hs_aid, hs_root, hs_phys, hs_pin⟩ := habsSide.lookup (List.mem_map_of_mem he₀_mem)
    obtain ⟨hs_snap, hsn_nob, hs_false_fn⟩ := hs_align_fn s hs_mem (hs_aid.trans he₀_aid) (hs_root.trans he₀_root)
    have hval_eq : valToAbsEntries? snap = some s.valEntries := hs_snap ▸ s.hval
    have hnom_snap : snap.hasMutBorrow = false := by
      cases htop : s.topLevelOnly
      · exact (hs_false_fn htop).2.1
      · exact cs_valToAbsEntries?_empty_imp_hasMutBorrow_false snap (by rw [s.htop_empty htop] at hval_eq; exact hval_eq)
    have hes_shr := cs_valToAbsEntries?_shrOnly snap hsnap_nol hnom_snap hsn_nob hval_eq
    have hsp_eq := cs_absHole_splice_state sc γt γf fr Ω env_exec wit hA hes hnoBor hnoSelf
      hes_shr hnoSymB hval_eq hsnap_nol hnom_snap extPinMix
      (fun fs_pre fs_suf f_drop e_drop absRem hfs_eq hlp_f hls_f he_mem he_root he_aid hrem_ne hrem_nd hrem_mem hcov' => by
        iintro Hdrop He_tok Hrem Hbag Hled Hret Hpool
        have hext_true : ∀ fs_es : List AbsEntryFrac, fs_es.length = s.valEntries.length →
            extPinMix (Ω.updateAbsEntries aid (pre ++ s.valEntries ++ suf)) wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
              (fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id) wit.shrReqs wit.extShrRetired := fun fs_es hlen_fs => by
          refine Or.inl (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx
            (fun id => if id == aid then fs_pre ++ fs_es ++ fs_suf else wit.F_abs id) wit.shrReqs wit.extShrRetired
            rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun r hr => ⟨rfl, fun hno => absurd hr hno⟩)
            rfl rfl rfl rfl ?_ (fun _ _ h => h) (fun _ h => h) ?_ hextPin₁)
          · intro B hB B₀ hB₀ hid hBcan ℓ₀ τ₀ q₀ hz
            by_cases hBa : B.id = aid
            · have hB₀_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hB₀ (hBa ▸ hid); subst hB₀_eq
              rw [hcan] at hBcan; cases hBcan
            · have hB_mem : B ∈ Ω.abs := by
                simp only [SymState.updateAbsEntries, List.mem_map] at hB
                rcases hB with ⟨C, hC, rfl⟩; by_cases hc : C.id = aid
                · exfalso; exact hBa (by simp [hc])
                · simpa [beq_false_of_ne hc] using hC
              have hBeq := hwf.partialWF.allUniqueAbs.eq_of_findAbs?
                ((hwf.partialWF.allUniqueAbs.findAbs?_eq_some_iff_mem B₀).mpr hB₀) hB_mem hid; subst hBeq
              simpa [beq_false_of_ne hBa] using hz
          · rintro ⟨A₀, hA₀, hid₀, hcan₀, _⟩
            have hA₀_eq := hwf.partialWF.allUniqueAbs.eq_of_findAbs? hA hA₀ hid₀; subst hA₀_eq
            rw [hcan] at hcan₀; cases hcan₀
        have he_phys_eq : e_drop.ℓ_phys = s.ℓ_phys :=
          e_drop.hL.symm.trans ((congrArg wit.L (he_root.trans he₀_root.symm)).trans (e₀.hL.trans hs_phys.symm))
        have he_pin_eq : e_drop.pin = s.pin := by
          have h1 := e_drop.hS; rw [he_phys_eq, hs_phys, e₀.hS] at h1; exact Option.some.inj (h1.trans (congrArg some hs_pin.symm))
        have hS_ℓ : wit.S.get? (wit.L ℓ) = some s.pin := by rw [← he_root, e_drop.hL, he_phys_eq, he_pin_eq]; exact e_drop.hS
        have hmk_fs_es :
            InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (.loanShr ℓ snap) f_drop ⊢@{IProp GF}
              ∃ fs_es : List AbsEntryFrac,
                ⌜fs_es.length = s.valEntries.length ∧ (∀ f ∈ fs_es, f ≠ .parked) ∧
                 (∀ ℓ_p, absEntriesShrFracSum wit.S.ownsSnapFn wit.L s.valEntries fs_es ℓ_p =
                   absEntryFracVal wit.S.ownsSnapFn wit.L ℓ_p (.loanShr ℓ snap) f_drop) ∧
                 (∀ ℓ_r, absEntriesShrFracSum (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id s.valEntries fs_es ℓ_r =
                   absEntryFracVal (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r (.loanShr ℓ snap) f_drop)⌝ ∗
                InterpAbsEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt s.valEntries fs_es := by
          cases htop : s.topLevelOnly
          · obtain ⟨_, _, _, howns_nb, _, _, _, _⟩ := hs_false_fn htop
            cases howns : s.pin.ownsSnap
            · have howns_fn : wit.S.ownsSnapFn (wit.L ℓ) = false := by simp [ShrLoanPin.ownsSnapFn, hS_ℓ, howns]
              iintro Hd
              icases (show InterpAbsEntryF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (.loanShr ℓ snap) f_drop ⊢@{IProp GF}
                  ∃ (F_in : BorShrFracMap) (τ_s : SymTy), ⌜f_drop = .sub F_in⌝ ∗
                    OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in snap τ_s s.pin.valLlbc by
                unfold InterpAbsEntryF; simp only [hS_ℓ, howns, Bool.false_eq_true, ↓reduceIte]
                cases f_drop with
                | sub F_in => iintro ⟨%τ_s, Hfr⟩; iexists F_in, τ_s; isplitr; { ipureintro; rfl }; exact Hfr
                | none | parked | shr _ => iintro %hf; cases hf) $$ Hd with ⟨%F_in, %τ_s, %hf_sub, Hfr⟩
              icases (cs_ownValLoanFrac_shrOnly_to_absEntriesF sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in
                  snap τ_s s.pin.valLlbc s.valEntries hsnap_nol hnom_snap hsn_nob hval_eq) $$ Hfr with
                ⟨%fs_es, %⟨hnp_es, _, hsum_all⟩, Hes_f⟩
              icases (InterpAbsEntriesF_length_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt s.valEntries fs_es).1 $$ Hes_f with %hlen_es
              iexists fs_es; isplitr
              · ipureintro
                refine ⟨hlen_es.symm, hnp_es, ?_, ?_⟩
                · intro ℓ_p; rw [hsum_all wit.S.ownsSnapFn wit.L ℓ_p, hf_sub]; dsimp only [absEntryFracVal]; rw [howns_fn]; rfl
                · intro ℓ_r; rw [hsum_all (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r, hf_sub]; dsimp only [absEntryFracVal, id]; rw [howns_fn]; rfl
              · exact Hes_f
            · have hnb_sn := howns_nb howns
              have hval_nil : s.valEntries = [] :=
                Option.some.inj (hval_eq.symm.trans (cs_valToAbsEntries?_eq_nil_of_noLoans_noBorrows snap hsnap_nol hnb_sn))
              have howns_fn : wit.S.ownsSnapFn (wit.L ℓ) = true := by simp [ShrLoanPin.ownsSnapFn, hS_ℓ, howns]
              iintro _; iexists []
              isplitr
              · ipureintro; refine ⟨by simp [hval_nil], fun _ h => by cases h, ?_, ?_⟩
                · intro ℓ_p; rw [hval_nil]; cases f_drop <;> simp [absEntriesShrFracSum, absEntryFracVal, howns_fn]
                · intro ℓ_r; rw [hval_nil]; cases f_drop <;> simp [absEntriesShrFracSum, absEntryFracVal, howns_fn]
              · rw [hval_nil]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          · have hval_nil : s.valEntries = [] := s.htop_empty htop
            have hval0 : valToAbsEntries? snap = some [] := hval_nil ▸ hval_eq
            iintro _; iexists []
            isplitr
            · ipureintro; refine ⟨by simp [hval_nil], fun _ h => by cases h, ?_, ?_⟩
              · intro ℓ_p; rw [hval_nil]; cases f_drop <;> simp only [absEntriesShrFracSum, absEntryFracVal]; split <;> try rfl
                exact (cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil wit.S.ownsSnapFn wit.L ℓ_p _ snap hsnap_nol hsn_nob hval0).symm
              · intro ℓ_r; rw [hval_nil]; cases f_drop <;> simp only [absEntriesShrFracSum, absEntryFracVal]; split <;> try rfl
                exact (cs_valShrFracSum_eq_zero_of_valToAbsEntries?_nil (fun ℓ' => wit.S.ownsSnapFn (wit.L ℓ')) id ℓ_r _ snap hsnap_nol hsn_nob hval0).symm
            · rw [hval_nil]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        by_cases hclean : wit.callShrBag.cancelledFracSym ℓ = 0 ∧
            (∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∧
            e_drop.q_tot = 1
        · obtain ⟨hcanc0, hwands_ret, hq1_e⟩ := hclean
          have hwands0 : ∀ w ∈ wit.callShrBag.wands,
              (∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 ≠ ℓ) ∧
              (∀ q ∈ w.parkedIn, q.isCancelled = true → q.ℓ_in ≠ ℓ) := fun w hw =>
            ⟨hwands_ret w hw, cs_cancelledFracSym_zero_imp_parked_ne _ hcanc0 w hw⟩
          have he_qret1 : e_drop.q_ret = some 1 := by
            have hs := e_drop.hsum
            rw [he_root, hzeroSym, hcanc0, Rat.add_zero, Rat.add_zero, hq1_e] at hs
            cases hqr : e_drop.q_ret with
            | none => rw [hqr, optQpVal_none] at hs; cases hs
            | some q => rw [hqr, optQpVal_some] at hs; exact congrArg some (Subtype.ext (by simpa using hs))
          have Htok_s : s.pin.tokOf γt 1 s.ℓ_phys $$ [He_tok]
          · dsimp only [AbsShrLoanLedgerEntry.retTok] at He_tok
            rw [he_qret1, he_phys_eq, he_pin_eq] at He_tok; iexact He_tok
          icases hmk_fs_es $$ Hdrop with ⟨%fs_es, %⟨hlen_es, hnp_es, hsum_p, hsum_s⟩, Hes_f⟩
          icases (hmk_ledgers s.valEntries fs_pre fs_es fs_suf f_drop absRem hfs_eq hlp_f hlen_es hls_f
              hval_eq hnom_snap hes_shr hsum_p hsum_s hrem_nd hrem_mem hrem_ne hcov') $$ [Hled Hrem] with
            ⟨%ledger', %absLedger', %⟨hqret', hsn_led, hlocSide', habs_cov⟩, Hled', HabsLed'⟩
          · iframe Hled Hrem
          cases htop : s.topLevelOnly
          · obtain ⟨_, _, _, _, hLs, hΓs, hΓBs, hSs⟩ := hs_false_fn htop
            have hs_ext : ∀ σ e_sb, s.snap.containsSymB σ = true → s.Γ_symB₀.get? σ = some e_sb →
                (∀ ℓ₀, (e_sb.valSym.containsLoan ℓ₀ = true ∨ e_sb.inner.containsLoan ℓ₀ = true) → wit.L ℓ₀ = s.L₀ ℓ₀) ∧
                (∀ σ', (e_sb.valSym.containsSym σ' = true ∨ e_sb.inner.containsPlainSym σ' = true) → wit.Γ.get? σ' = s.Γ₀.get? σ') ∧
                (∀ ℓ₀, (e_sb.valSym.containsLoanShr ℓ₀ = true ∨ e_sb.valSym.containsBorrowShrRes ℓ₀ = true ∨
                    e_sb.inner.containsLoanShr ℓ₀ = true ∨ e_sb.inner.containsBorrowShrRes ℓ₀ = true) →
                  wit.S.get? (wit.L ℓ₀) = s.S₀.get? (s.L₀ ℓ₀)) := fun σ _ hsb _ => by
              rw [hs_snap, ovs_containsSymB_false_of_hasNoSymB snap hsn_nob σ] at hsb; cases hsb
            imod (borrows_unshareAbs_of_sidecar habsSide hs_mem htop hLs hΓs hΓBs hs_ext hSs) $$
                [Hbag Htok_s Hpool] with ⟨⟨_, _, _, Hpool'⟩, Hbag'⟩
            · iframe Hbag Htok_s Hpool
            imodintro
            iexists fs_es, ledger', absLedger', none, wit.extShrRetired
            isplitr
            · ipureintro; exact ⟨hlen_es, hnp_es, hwands0, hqret', hsn_led, hlocSide', habs_cov, hext_true fs_es hlen_es⟩
            isplitl [Hes_f]; · iexact Hes_f
            isplitl [Hled']; · iexact Hled'
            isplitl [HabsLed']; · iexact HabsLed'
            isplitl [Hbag']; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag'; itrivial
            · iframe Hret Hpool'
          · imod (borrows_unshareAbs_passthrough_of_sidecar habsSide hs_mem htop) $$ [Hbag Htok_s Hpool] with
              ⟨_, Hpool', Hbag'⟩
            · iframe Hbag Htok_s Hpool
            imodintro
            iexists fs_es, ledger', absLedger', none, wit.extShrRetired
            isplitr
            · ipureintro; exact ⟨hlen_es, hnp_es, hwands0, hqret', hsn_led, hlocSide', habs_cov, hext_true fs_es hlen_es⟩
            isplitl [Hes_f]; · iexact Hes_f
            isplitl [Hled']; · iexact Hled'
            isplitl [HabsLed']; · iexact HabsLed'
            isplitl [Hbag']; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag'; itrivial
            · iframe Hret Hpool'
        · -- `¬ hclean`: push `r_new : CallRelayLedgerEntry` onto `bag'.relays` directly (`[P1-3b]`)!
          let r_new : CallRelayLedgerEntry T GF Eff pc wit.S wit.L γt :=
            { ℓ_root := ℓ, ℓ_phys := e_drop.ℓ_phys, pin := e_drop.pin, q_ret := e_drop.q_ret,
              q_tot := e_drop.q_tot, hL := he_root ▸ e_drop.hL, hS := e_drop.hS }
          have hr_prop : r_new.ℓ_root = ℓ ∧ optQpVal r_new.q_ret + wit.callShrBag.cancelledFracSym ℓ = r_new.q_tot.val ∧
              (∀ w ∈ wit.callShrBag.wands, ∀ p ∈ w.retLoans, p ∉ w.retCollected → p.1 = ℓ → r_new.q_tot = p.2) := by
            refine ⟨rfl, ?_, fun w hw p hp _ hpl => ?_⟩
            · have hs := e_drop.hsum; rw [he_root, hzeroSym, Rat.add_zero] at hs; exact hs
            · obtain ⟨hp1, pin_p, hSp, hsc_p⟩ := cs_wandListWf_retLoans_props hfAbsF.2.2.2 w hw p hp
              have hpin_eq : pin_p = e_drop.pin := by
                have h1 := e_drop.hS; rw [← e_drop.hL, he_root, ← hpl, hSp] at h1; exact Option.some.inj h1
              have hq1 : e_drop.q_tot = 1 := e_drop.hscaledQtot (hpin_eq ▸ hsc_p)
              exact hq1.trans hp1.symm
          icases hmk_fs_es $$ Hdrop with ⟨%fs_es, %⟨hlen_es, hnp_es, hsum_p, hsum_s⟩, Hes_f⟩
          icases (hmk_ledgers s.valEntries fs_pre fs_es fs_suf f_drop absRem hfs_eq hlp_f hlen_es hls_f
              hval_eq hnom_snap hes_shr hsum_p hsum_s hrem_nd hrem_mem hrem_ne hcov') $$ [Hled Hrem] with
            ⟨%ledger', %absLedger', %⟨hqret', hsn_led, hlocSide', habs_cov⟩, Hled', HabsLed'⟩
          · iframe Hled Hrem
          imodintro
          iexists fs_es, ledger', absLedger', some r_new, wit.extShrRetired
          isplitr
          · ipureintro; exact ⟨hlen_es, hnp_es, hr_prop, hqret', hsn_led, hlocSide', habs_cov, hext_true fs_es hlen_es⟩
          isplitl [Hes_f]; · iexact Hes_f
          isplitl [Hled']; · iexact Hled'
          isplitl [HabsLed']; · iexact HabsLed'
          isplitl [Hbag He_tok]; · iapply cs_callShrWandsBag_spliceAbsEntry_inv; iframe Hbag He_tok
          isplitl [Hret]
          · change CharonExtRetInv (r_new :: wit.callShrBag.relays) wit.extShrRetired wit.ectx
            iapply (CharonExtRetInv_congr (fun rel hm _ => ⟨rel, .tail _ hm, rfl, rfl, rfl⟩))
            iexact Hret
          · iexact Hpool)
    imod (hsp_eq $$ Hbody_m Hpool) with ⟨Hpool', Hstate'⟩
    imodintro; iframe Hpool'
    exact hext_from_mix s.valEntries hes_shr $$ Hstate'

end EndShrLoanAbsHoleTransport

/-! ## Section 4 (`#3`): Concrete Two-Phase `activateResBor` Transport (`BorrowsOps`) -/

section ActivateResBorTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Concrete Phase-2 transport for `ReorgOneWithEnv.activateResBor` (`#3`), handling both
    native sized/unsized activation (`ty_loan = ty_bor`) and `array`-to-`slice` wide coercion. -/
theorem borrows_activateResBor_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac)
    (bswf : BorrowsStaticWf sc)
    (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ Ω₂ Ω₃ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_loan h_bor : SymHole) (ℓ : LLBC.Loan) (ty_bor ty_loan : SymTy) (v v_bor : SymVal)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
    (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ)
    (hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ)
    (hnoFin : ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ)
    (hhostFin : SymHoleHostedLoanMut Ω' ℓ)
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  unfold LUpd1 LUpd
  iintro Hbody Hframe Hpool
  icases delta.localLedger_snap_ty_align $$ Hbody with ⟨%hloc_align, Hbody⟩
  icases delta.activateResBor_compat $$ Hbody with ⟨%hact_compat_all, Hbody⟩
  icases delta.holeCtxAdmissible $$ Hbody with ⟨%hadm_hole, Hbody⟩
  icases delta.symB_no_ended_bsr $$ Hbody with ⟨%hno_bsr_sb, Hbody⟩
  irevert Hbody; unfold CharonStateInterpBody
  iintro ⟨%hwf, %hcoh, %hinj, %⟨hwire, hpin_all, huns, hsbLeaf, hqret, hlocSide, habsSide, hsymBF, hfAbsF, hextPin⟩,
    #Hsglob, Hloc, Han, Hpoly, HanonMut, #Hbdp, Hdag, HshrDag, Hbag, Hled, HabsLed, Hstat, Hdyn, Hcomp, #Hlb, Hret⟩
  have hhost : SymHoleHostedLoanShr Ω ℓ := ⟨h_loan, v, hloan⟩
  obtain ⟨e_in, he_mem, he_root⟩ := wit.ledger.covers ℓ hhost
  have hsnap_eq : e_in.snap = v :=
    let ⟨h_i, hr_i⟩ := e_in.hosted
    cs_symHole_read?_loanShr_unique hwf (he_root ▸ hr_i) hloan
  have hL_eq : wit.L ℓ = e_in.ℓ_phys := he_root ▸ e_in.hL
  have hS_ℓ : wit.S.get? (wit.L ℓ) = some e_in.pin := hL_eq ▸ e_in.hS
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' :=
    StateWF.reorgOne (ReorgOne.activateResBor hloan hbor hnotInShrLoan hnotInBor hvalid hactCompat
      hclear₁ hclear₂ hfresh hupd₁ hupd₂) hwf
  obtain ⟨hdisj_loc, hdisj_an, hloan_Ω₃, hbor_Ω'⟩ :=
    cs_activateResBor_disjoint_roots hbor hloan hnotInBor.2 hnotInShrLoan hupd₁ hupd₂
  obtain ⟨Ω_mid, hupd_l, hupd_b, hbor_mid⟩ :=
    cs_activateResBor_comm hbor hloan hupd₁ hupd₂ hdisj_loc hdisj_an
  have halign := hloc_align he_mem
  have hv_bdp0 : boxDerefPtrPlacesInVal v = [] := hsnap_eq ▸ halign.1
  have hv_nol : v.hasLoans = false := hsnap_eq ▸ halign.2.1
  have hact := hact_compat_all e_in hloan hbor he_mem he_root hactCompat hclear₁ hclear₂ hupd₁ hupd₂
  have hvbor_bdp0 : boxDerefPtrPlacesInVal v_bor = [] := hact.1
  have he_τ_loan : e_in.τ_snap.eqUpToErasedRegions ty_loan = true := hact.2.1
  have hτ_bor_align := hact.2.2.1
  have hown_conv := hact.2.2.2.1
  have hanon_mA_act := hact.2.2.2.2.1
  have hunsized_eq := hact.2.2.2.2.2.1
  have hunsize_slice := hact.2.2.2.2.2.2.1
  have huns' : UnsizeReadyInv sc.ctx wit.slotRes wit.L wit.U Ω' := hact.2.2.2.2.2.2.2 huns
  obtain ⟨hv_sub_loan, hv_sub_lshr, hv_sub_bsr, hv_sub_bm, hv_sub_sym, hv_sub_symB,
    hv_sub_symTy, hv_sub_symBTy, hv_sub_bsTy, hv_sub_brTy, hv_sub_lmAt, hv_sub_proj,
    hv_sub_bsLeaf, hv_eq_sbFrac, hv_eq_shrFrac, hv_eq_resFrac⟩ := cs_activateResBor_pure_v_vbor hactCompat
  obtain ⟨habs', hstat', hsub_sym, hsub_envSym, hsub_envSymB, hsub_symB, hsub_loans, hsub_lshr,
    hsub_host, hsub_abs, hsub_lmAt, hsub_proj, hsub_mut_host, hsub_ext_mut, hsub_bsTy, hsub_brTy⟩ :=
    cs_activateResBor_back_sub hloan hbor hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hactCompat
  have hvbor_nol : v_bor.hasLoans = false := by
    cases h : v_bor.hasLoans
    · rfl
    · exfalso; obtain ⟨ℓ', hc'⟩ := SymVal.exists_containsLoan_of_hasLoans h
      rw [hv_sub_loan, SymVal.containsLoan_false_of_hasLoans hv_nol] at hc'; cases hc'
  have hno_shr_v : ∀ ℓ', v.containsLoanShr ℓ' = true → False := fun ℓ' h => by
    rw [SymVal.containsLoan_false_of_hasLoans hv_nol] at h; cases h
  have hshr_pres : ∀ ℓ' t₁ sn₁, ℓ' ≠ ℓ →
      findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁) := by
    intro ℓ' t₁ sn₁ hne hf₁ ht₁ hr₁
    have hfl_v : findLoanShrInVal? ℓ' v = none := by
      cases h : findLoanShrInVal? ℓ' v with
      | none => rfl
      | some Cv =>
        exfalso; obtain ⟨sn₀, hex₀⟩ := findLoanShrInVal?_sound ℓ' v Cv h
        rw [SymValCtx.extract?_eq_some_iff] at hex₀
        exact hno_shr_v ℓ' ((mem_shrLoansInVal_iff ℓ' v).mp (hex₀ ▸ (mem_shrLoansInVal_plug Cv (.loanShr ℓ' sn₀) ℓ').mpr (Or.inr (by simp [shrLoansInVal]))))
    have hfl_vb : findLoanShrInVal? ℓ' v_bor = none := by
      cases h : findLoanShrInVal? ℓ' v_bor with
      | none => rfl
      | some Cv =>
        exfalso; obtain ⟨sn₀, hex₀⟩ := findLoanShrInVal?_sound ℓ' v_bor Cv h
        rw [SymValCtx.extract?_eq_some_iff] at hex₀
        have hc := (mem_shrLoansInVal_iff ℓ' v_bor).mp (hex₀ ▸ (mem_shrLoansInVal_plug Cv (.loanShr ℓ' sn₀) ℓ').mpr (Or.inr (by simp [shrLoansInVal])))
        rw [hv_sub_lshr] at hc; exact hno_shr_v ℓ' hc
    have hmid₁ := cs_findLoanShr?_preserves_of_hole_write hnotInBor.2 hbor hupd₁ ℓ' t₁ sn₁
      (Or.inl ⟨by simp [findLoanShrInVal?], by simp [findLoanShrInVal?, hfl_vb]⟩) hf₁ ht₁ hr₁
    obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hmid₁
    exact cs_findLoanShr?_preserves_of_hole_write hnotInShrLoan hloan_Ω₃ hupd₂ ℓ' t₂ sn₁
      (Or.inl ⟨by simp [findLoanShrInVal?, hne.symm, hfl_v], by simp [findLoanShrInVal?]⟩) hf₂ ht₂ hr₂
  have hsymB_in_Ω₁ : ∀ σ, Ω.containsSymB σ → Ω₁.containsSymB σ := fun σ hσ => by
    have hplug_sb : ∀ (C : SymValCtx) (a b : SymVal), (∀ σ', a.containsSymB σ' = true → b.containsSymB σ' = true) →
        (C.plug a).containsSymB σ = true → (C.plug b).containsSymB σ = true := fun C a b hab hc =>
      cs_plug_ind_sub (fun w => w.containsSymB σ = true)
        (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
        (fun h => by simpa [SymVal.containsSymB] using h) cs_list_any_true cs_list_any_true cs_list_any_true cs_list_any_true
        (fun h => by simpa [SymVal.containsSymB] using h) (fun h => by simpa [SymVal.containsSymB] using h)
        (fun h => by simpa [SymVal.containsSymB] using h) cs_list_any_mk cs_list_any_mk cs_list_any_mk cs_list_any_mk
        (hab σ) C hc
    rcases cntWrite?_root_replace hbor hclear₁ with ⟨x_b, _, _, hxb, hb_root, rfl⟩ | ⟨u_b, _, _, hub, hb_root, rfl⟩
    · rcases hσ with ⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | ⟨A, hA, ha⟩
      · by_cases hyx : y = x_b
        · subst hyx; rw [hxb] at hy; injection hy with hy'; subst hy'; rw [hb_root] at hvy
          exact Or.inl ⟨y, _, SymState.getLocal?_setLocal_self _ _ _, hplug_sb _ _ _ (fun _ h => by simp [SymVal.containsSymB] at h) hvy⟩
        · exact Or.inl ⟨y, vy, by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)], hvy⟩
      · exact Or.inr (Or.inl ⟨u, vu, hu, hvu⟩)
      · exact Or.inr (Or.inr ⟨A, hA, ha⟩)
    · rcases hσ with ⟨y, vy, hy, hvy⟩ | ⟨u, vu, hu, hvu⟩ | ⟨A, hA, ha⟩
      · exact Or.inl ⟨y, vy, hy, hvy⟩
      · by_cases huu : u = u_b
        · subst huu; rw [hub] at hu; injection hu with hu'; subst hu'; rw [hb_root] at hvu
          exact Or.inr (Or.inl ⟨u, _, SymState.getAnon?_setAnon_self _ _ _, hplug_sb _ _ _ (fun _ h => by simp [SymVal.containsSymB] at h) hvu⟩)
        · exact Or.inr (Or.inl ⟨u, vu, by rwa [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)], hvu⟩)
      · exact Or.inr (Or.inr ⟨A, hA, ha⟩)
  have hshr_pres_any : ∀ ℓ' t₁ sn₁,
      findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      (∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁)) ∨
        ¬ Ω'.containsBorrowShrRes ℓ' := fun ℓ' t₁ sn₁ hf ht hr => by
    by_cases hℓ' : ℓ' = ℓ
    · subst hℓ'; exact Or.inr hnoFin.2
    · exact Or.inl (hshr_pres ℓ' t₁ sn₁ hℓ' hf ht hr)
  have hshr_pres_live : ∀ ℓ' t₁ sn₁, Ω'.containsBorrowShrRes ℓ' →
      findLoanShr? Ω ℓ' = some t₁ → t₁.isHoleTarget = true → t₁.read? Ω = some (.loanShr ℓ' sn₁) →
      ∃ t₂, findLoanShr? Ω' ℓ' = some t₂ ∧ t₂.isHoleTarget = true ∧ t₂.read? Ω' = some (.loanShr ℓ' sn₁) :=
    fun ℓ' t₁ sn₁ hbr hf ht hr =>
      (hshr_pres_any ℓ' t₁ sn₁ hf ht hr).elim id fun hn => absurd hbr hn
  have hread_res' : ∀ {t : SymReadTarget} {ℓ' : LLBC.Loan} {snap : SymVal} {ℓ₀ : LLBC.Loan},
      t.isHoleTarget = true → t.read? Ω' = some (.loanShr ℓ' snap) →
      snap.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀ :=
    fun ht hr hs => os_readTarget_loanShr_containsBorrowShrRes_p2 ht hr hs
  have hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω' wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans :=
    { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat'] using hcoh.staticSigValid g e hs
      staticLoansWf := by simpa [hstat'] using hcoh.staticLoansWf
      symCoherent := fun σ τ' hc => hcoh.symCoherent σ τ' (hsub_envSym σ τ' hc)
      symBCoherent := fun σ τ' hc => by
        have hσ : Ω'.containsSymB σ := by
          rcases hc with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A, hA, ⟨ℓ₀, v', he, hv'⟩ | ⟨ℓ₀, sn', he, hv'⟩⟩
          · exact Or.inl ⟨x, v', hx, os_containsSymBTy_imp_containsSymB hv'⟩
          · exact Or.inr (Or.inl ⟨u, v', hu, os_containsSymBTy_imp_containsSymB hv'⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v', he, by simpa [AbsProjEntry.containsSymB] using os_containsSymBTy_imp_containsSymB hv'⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₀ sn', he, by simpa [AbsProjEntry.containsSymB] using os_containsSymBTy_imp_containsSymB hv'⟩⟩)
        have hno_ℓ : ∀ e, wit.Γ_symB.get? σ = some e →
            e.valSym.containsBorrowShrRes ℓ = false ∧ e.inner.containsBorrowShrRes ℓ = false := fun e hg =>
          hno_bsr_sb hnoRes₁ σ e (hsymB_in_Ω₁ σ (hsub_symB σ hσ)) hg
        have hev_g : ∀ {w τ₀ a₀},
            (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → ℓ₀ ≠ ℓ) →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB w τ₀ a₀ →
            EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB w τ₀ a₀ := fun hk hev =>
          os_evalSymVal_congr_loc_an_stat_guarded_p2 rfl rfl hstat' (fun ℓ₀ => ℓ₀ ≠ ℓ)
            (fun ℓ' t₁ sn₁ hne hf₁ ht₁ hr₁ => by
              have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ' ht₁).mp hf₁
              have hr1 := (SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht₁).symm.trans hr₁
              obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t₁ sn₁ hne hf1 hr1
              exact ⟨t₂, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ' ht₂).mpr hf₂, ht₂,
                (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht₂).trans hr₂⟩)
            (fun t₂ ℓ' sn₀ ℓ₀ ht hr hs heq => hnoFin.2 (heq ▸ os_readTarget_loanShr_containsBorrowShrRes_p2 ht
              ((SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht).symm.trans hr) hs))
            rfl hev hk
        rcases hcoh.symBCoherent σ τ' (hsub_envSymB σ τ' hc) with
          ⟨e, a_l1, heq, hg, horig, hv, hev⟩ |
          ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hg, hsl, harr, hlen, hcast, hev⟩
        · exact Or.inl ⟨e, a_l1, heq, hg, horig, hv, hev_g (fun ℓ₀ hc' heq' => by
            rw [heq', (hno_ℓ e hg).1] at hc'; cases hc') hev⟩
        · exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, heq_er, hg, hsl, harr, hlen, hcast,
            hev_g (fun ℓ₀ hc' heq' => by rw [heq', (hno_ℓ e hg).1] at hc'; cases hc') hev⟩
      symBPlainSymCoherent := fun σ_b e s τ₀ hΩ => hcoh.symBPlainSymCoherent σ_b e s τ₀ (hsub_symB σ_b hΩ)
      symBInnerCoherent := fun σ_b e hΩ hg =>
        os_symBInnerCoherent_congr_loc_an_stat_guarded rfl rfl hstat' (fun ℓ₀ => ℓ₀ ≠ ℓ)
          (fun ℓ' t₁ sn₁ hne hf₁ ht₁ hr₁ => by
            have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ' ht₁).mp hf₁
            have hr1 := (SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht₁).symm.trans hr₁
            obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres ℓ' t₁ sn₁ hne hf1 hr1
            exact ⟨t₂, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ' ht₂).mpr hf₂, ht₂,
              (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht₂).trans hr₂⟩)
          (fun t₂ ℓ' sn₀ ℓ₀ ht hr hs heq => hnoFin.2 (heq ▸ os_readTarget_loanShr_containsBorrowShrRes_p2 ht
            ((SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht).symm.trans hr) hs))
          rfl e.inner e.valSym e.origTy (hcoh.symBInnerCoherent σ_b e (hsub_symB σ_b hΩ) hg)
          (fun ℓ₀ hc' heq' => by rw [heq', (hno_bsr_sb hnoRes₁ σ_b e (hsymB_in_Ω₁ σ_b (hsub_symB σ_b hΩ)) hg).2] at hc'; cases hc')
      pinCoherent := fun ℓ_root snap H a_hi w u ⟨sh, hr⟩ hpin => by
        obtain ⟨sh₀, sn₀, hr₀⟩ := hsub_host ℓ_root ⟨sh, snap, hr⟩
        obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_root sn₀ H a_hi w u ⟨sh₀, hr₀⟩ hpin
        exact ⟨τ_s, hres, a_l1, hrel, cs_evalSymVal_hole_write_guarded hstat' hshr_pres_any
          (fun ℓ₀ hc => hread_res' (t := .symHole sh) rfl hr hc) hev⟩
      sglobCoherent := hcoh.sglobCoherent
      shrLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
        have hbr' : Ω'.containsBorrowShrRes ℓ' := by
          rcases hocc with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | ⟨A, hA, he | ⟨ℓ₀, v', he, hv'⟩ | ⟨ℓ₀, v', he, hv'⟩⟩
          · exact Or.inl ⟨x, v', hx, os_containsBorrowShrTy_imp_res hv'⟩
          · exact Or.inr (Or.inl ⟨u, v', hu, os_containsBorrowShrTy_imp_res hv'⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowShr ℓ' ty_b, he, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₀ v', he, by simp [AbsProjEntry.containsBorrowShrRes, os_containsBorrowShrTy_imp_res hv']⟩⟩)
          · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ₀ v', he, by simp [AbsProjEntry.containsBorrowShrRes, os_containsBorrowShrTy_imp_res hv']⟩⟩)
        rcases hcoh.shrLoanSnapEval ℓ' ty_b τ (hsub_bsTy ℓ' ty_b hocc) heq hcar with
          ⟨t_loan, sn₀, hf, ht, hr, a_sn, hev⟩ | hglob | ⟨ty_s, a_st, hs, hng, hgt, heqr, hcr⟩
        · obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres_live ℓ' t_loan sn₀ hbr' hf ht hr
          exact Or.inl ⟨t₂, sn₀, hf₂, ht₂, hr₂, a_sn, cs_evalSymVal_hole_write_guarded hstat' hshr_pres_any
            (fun ℓ₀ hs' => hread_res' ht₂ hr₂ hs') hev⟩
        · exact Or.inr (Or.inl hglob)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat'] using hs, hng, hgt, heqr, hcr⟩)
      resLoanSnapEval := fun ℓ' ty_b τ hocc heq hcar => by
        have hbr' : Ω'.containsBorrowShrRes ℓ' := by
          rcases hocc with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩
          · exact Or.inl ⟨x, v', hx, os_containsBorrowResTy_imp_res hv'⟩
          · exact Or.inr (Or.inl ⟨u, v', hu, os_containsBorrowResTy_imp_res hv'⟩)
        obtain ⟨t_loan, sn₀, hf, ht, hr, a_sn, hev⟩ := hcoh.resLoanSnapEval ℓ' ty_b τ (hsub_brTy ℓ' ty_b hocc) heq hcar
        obtain ⟨t₂, hf₂, ht₂, hr₂⟩ := hshr_pres_live ℓ' t_loan sn₀ hbr' hf ht hr
        exact ⟨t₂, sn₀, hf₂, ht₂, hr₂, a_sn, cs_evalSymVal_hole_write_guarded hstat' hshr_pres_any
          (fun ℓ₀ hs' => hread_res' ht₂ hr₂ hs') hev⟩ }
  have hinj' : ExtRootLoanMapInj sc.ext Ω' sc.sglob wit.L :=
    hinj.mono (fun _ _ _ hs => by simpa [SymState.getStaticLoan?, hstat'] using hs)
      (fun ℓ' hr => by
        rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
        · exact Or.inl (hsub_host ℓ' h1)
        · exact Or.inr (Or.inl ⟨e, he, hid, by simpa [SymState.getStaticLoan?, hstat'] using hs⟩)
        · rcases hsub_mut_host ℓ' h3 with rfl | h0
          · exact Or.inl hhost
          · exact Or.inr (Or.inr (Or.inl h0))
        · rcases hsub_ext_mut sc.ext ℓ' h4 with rfl | h0
          · exact Or.inl hhost
          · exact Or.inr (Or.inr (Or.inr h0)))
      (fun ℓ' hns => by
        rcases hns with h1 | h2 | h3
        · exact Or.inl (hsub_host ℓ' h1)
        · rcases hsub_mut_host ℓ' h2 with rfl | h0
          · exact Or.inl hhost
          · exact Or.inr (Or.inl h0)
        · rcases hsub_ext_mut sc.ext ℓ' h3 with rfl | h0
          · exact Or.inl hhost
          · exact Or.inr (Or.inr h0))
      hsub_host hsub_abs
  -- Step 1: Update `h_loan` (`Ω → Ω_mid`) first so both `ownsSnap = false` payload and `llbc*_mid` are ready cleanly:
  have hno_u_l : ∀ C_o ℓ_s τ_r ρ inT,
      h_loan.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false :=
    fun C_o ℓ_s τ_r ρ inT hC τ htgt href =>
      hadm_hole.1 h_loan C_o ℓ_s τ τ_r ρ inT (by simp [hloan]) hC htgt href
  have hno_bs_l : cbNoBareSlice h_loan.ctx = true :=
    hadm_hole.2 h_loan (by simp [hloan])
  ihave Hloan_upd := cs_activateResBor_loan_update sc hwf_st bswf γt γf fr wit he_root hsnap_eq hL_eq hS_ℓ
    hloan hnotInShrLoan hupd_l halign hno_u_l hno_bs_l $$ [Hloc Han Hpoly] Hframe Hpool
  · iframe Hloc Han Hpoly
  imod Hloan_upd with ⟨Hframe_m, Hpool_m, %llbcLoc_mid, %llbcAnon_mid, %hloan_bdp_spec, Hsn_mid, Hloc_m, Han_m, Hpoly_m⟩
  -- Step 2: Focus `h_bor` on `Ω_mid` (`Ω_mid` agrees with `Ω` on `h_bor` and on `wit.F_loc`, `wit.F_anon`),
  -- extract `(q_bor, Htok_bor, Hdisj_res)`, fire `e_in.reassemble_unshare_activateResBor`, and reassemble `h_bor` into `Ω'`:
  have hext_borrowRes_leaf : ∀ (F_s : BorShrFracMap) (τ_s : SymTy) (v_s : LLBCVal),
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.borrowRes ℓ ty_bor) τ_s v_s ⊢@{IProp GF}
      ∃ (ρ : RegionVar) (innerTy : SymTy) (ℓ_w : LLBC.Loan) (q_b : Qp),
        ⌜ovsStripPatternsCore τ_s = .ref ρ innerTy .Mut ∧ v_s = .borrowRes ℓ_w ∧ F_s.get? [] ℓ = some q_b⌝ ∗
        (⌜ℓ_w = wit.L ℓ ∧ (isUnsizedTarget sc.env innerTy = true → ∀ vs, e_in.pin.valLlbc ≠ .array vs)⌝ ∨
          ⌜isUnsizedTarget sc.env innerTy = true⌝ ∗
            ∃ (p_thin p_wide : MrPlace) (N : Nat),
              (wit.L ℓ ↦addr p_thin) ∗ (ℓ_w ↦addr p_wide) ∗
              ⌜p_thin.ptr.metadata = none ∧
                p_wide.ptr = ThinPointer.widen p_thin.ptr.thin_pointer (some (.ElementCount (Int.ofNat N))) ∧
                p_wide.aligned = p_thin.aligned ∧
                (IntType.usizeTy T).canRepresent (Int.ofNat N) = true ∧
                (∃ vs, e_in.pin.valLlbc = .array vs ∧ vs.length = N)⌝) ∗
        e_in.pin.tokOf γt q_b e_in.ℓ_phys := by
    intro F_s τ_s v_s; induction τ_s with
    | pattern base pat ih =>
      have hnot : ∀ t ℓ' σ sn, SymVal.borrowRes ℓ ty_bor ≠ .bot t ∧ SymVal.borrowRes ℓ ty_bor ≠ .loanMut ℓ' t ∧
          SymVal.borrowRes ℓ ty_bor ≠ .ignored t ∧ SymVal.borrowRes ℓ ty_bor ≠ .sym σ t ∧
          SymVal.borrowRes ℓ ty_bor ≠ .symB σ t ∧ SymVal.borrowRes ℓ ty_bor ≠ .loanShr ℓ' sn :=
        fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      exact (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ _ hnot).1.trans (by simpa only [ovsStripPatternsCore] using ih)
    | ref ρ innerTy .Mut =>
      refine (OwnValLoanFrac_borrowRes_pinned_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s ℓ ty_bor ρ innerTy v_s hS_ℓ).1.trans ?_
      iintro ⟨%ℓ_w, %q_b, %⟨hv_eq, hq_b⟩, #Hdisj, Htok⟩
      iexists ρ, innerTy, ℓ_w, q_b; isplitr; · ipureintro; exact ⟨rfl, hv_eq, hq_b⟩
      isplitr; · iexact Hdisj
      · rw [hL_eq] at Htok; exact Htok
    | ref _ _ .Shared | scalar _ | tuple _ | array _ _ | slice _ | adt _ _ _ _ _ | box _
    | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  have hctx_pres_refl : ∀ C : SymValCtx,
      OvsCtxPreserves C wit.L wit.L wit.Γ wit.Γ wit.Γ_symB wit.Γ_symB wit.S wit.S := fun _ =>
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
     fun _ _ => rfl⟩
  -- Split `wit.ledger` at `e_in` (`pre_led ++ e_in :: post_led`, `rem_led = pre_led ++ post_led`):
  obtain ⟨pre_led, post_led, hsp_led⟩ := List.append_of_mem he_mem
  have hnd_led := wit.ledger.nodupRoot; rw [hsp_led, List.map_append, List.map_cons] at hnd_led
  have hnd_led' := List.nodup_cons.mp (List.perm_middle.nodup_iff.mp hnd_led)
  let rem_led := pre_led ++ post_led
  have hrem_ne : ∀ e ∈ rem_led, e.ℓ_root ≠ ℓ := fun e he heq => by
    rw [← he_root] at heq; exact hnd_led'.1 (by rw [← heq, ← List.map_append]; exact List.mem_map_of_mem he)
  have hrem_mem : ∀ e ∈ rem_led, e ∈ wit.ledger.entries := fun e he => by
    rw [hsp_led]; exact (List.mem_append.mp he).elim (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ (.tail _ h))
  irevert Hled; unfold LocalShrLoanLedger.inv; rw [hsp_led]; iintro Hled
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ Hled with ⟨Hled_pre, Hled_cons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hled_cons with ⟨He_tok, Hled_post⟩
  ihave Hrem_tok : ([∗list] x ∈ rem_led, x.retTok) $$ [Hled_pre Hled_post]
  · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr; iframe Hled_pre Hled_post
  obtain ⟨s, hs_mem, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hlocSide.lookup he_mem
  have hmem_pin : (s.ℓ_phys, s.place) ∈ wit.callShrBag.addrPins := hlocSide.mem_addrPins hs_mem
  icases wit.callShrBag.extractAddrPin hmem_pin $$ Hbag with ⟨#Haddr_pin, Hbag'⟩
  have Haddr_e : (e_in.ℓ_phys ↦addr e_in.place) := by rw [hs2, hs3]; exact Haddr_pin
  -- Fire `e_in.reassemble_unshare_activateResBor` + build `(F_in, Hfr_snap)` & output `OwnValLoanFrac`:
  have hrun_act : ∀ (F_s : BorShrFracMap) (τ_s : SymTy) (v_s : LLBCVal),
      (csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? h_bor = some τ_s) →
      (F_s = match h_bor with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C) →
      OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_s (.borrowRes ℓ ty_bor) τ_s v_s -∗
      e_in.retTok -∗
      (if e_in.pin.ownsSnap then iprop(emp) else
        ∃ τ_l : SymTy, ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner
            v τ_l e_in.pin.valLlbc) -∗
      NaPool γt (↑unsyncN) -∗
      |={⊤}=> ∃ (ρ : RegionVar) (innerTy : SymTy) (v' v_bor_llbc' : LLBCVal) (F_in : BorShrFracMap),
        let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
        ⌜ovsStripPatternsCore τ_s = .ref ρ innerTy .Mut ∧ ty_bor.eqUpToErasedRegions innerTy = true ∧
         (isUnsizedTarget sc.env innerTy = false → v_s = .borrowRes (wit.L ℓ)) ∧
         (e_in.pin.ownsSnap = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false) ∧
         (e_in.pin.ownsSnap = false →
           F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
           (∀ ℓ_p, valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
           (∀ ℓ_p, valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
           (∀ ℓ_p, valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_bor = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v)) ∧
         (isUnsizedTarget sc.env innerTy = true → v_bor_llbc' = v_s) ∧
         (isUnsizedTarget sc.env innerTy = false → v_bor_llbc' = .borrowMut (wit.L ℓ) v')⌝ ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' (.borrowMut ℓ v_bor) τ_s v_bor_llbc' ∗
        (match isUnsizedTarget sc.env innerTy with
         | true => iprop(emp)
         | false => ownValPlace sc.env.hκ.toInstCtx γt e_in.place e_in.polyTy v') ∗
        NaPool γt (↑unsyncN) := by
    intro F_s τ_s v_s hτ_s hFs_eq
    iintro Hfr_res He_tok Hsn_mid Hpool_i
    icases hext_borrowRes_leaf F_s τ_s v_s $$ Hfr_res with ⟨%ρ, %innerTy, %ℓ_w, %q_b, %⟨hstr_s, hv_eq, hq_b⟩, #Hdisj, Htok_bor⟩
    have heq_ty : ty_bor.eqUpToErasedRegions innerTy = true := hτ_bor_align τ_s ρ innerTy hτ_s hstr_s
    have hres_eq : stateResOnlyFracSum wit.S.ownsSnapFn Ω wit.L wit.F_loc wit.F_anon wit.F_abs e_in.ℓ_phys = q_b.val := by
      have h0 := cs_stateResOnlyFracSum_activateResBor_eq (ownsSnap := wit.S.ownsSnapFn) (L := wit.L)
        (F_loc := wit.F_loc) (F_anon := wit.F_anon) (F_abs := wit.F_abs)
        hbor hnotInBor.2 hclear₁ hnoRes₁ hL_eq e_in.hshadow.2.2
      rw [← hFs_eq, hq_b, optQpVal_some] at h0; exact h0
    imod (e_in.reassemble_unshare_activateResBor hnoShr q_b hres_eq ⊤ (↑unsyncN) CoPset.subseteq_top) $$
        [He_tok Htok_bor Haddr_e Hpool_i] with ⟨%v', %hsh_v', Hpl_e, Hsn_e, Hpool_o⟩
    · iframe He_tok Htok_bor Haddr_e Hpool_i
    have hF_prop_true : e_in.pin.ownsSnap = true →
        v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false := fun hos => by
      have hvb := halign.2.2.1 (by rwa [← hsnap_eq])
      have hvbb : v_bor.hasBorrows = false := by
        cases h : v_bor.hasBorrows
        · rfl
        · exfalso; rcases hactCompat with ⟨_, rfl⟩ | ⟨_, _, _, es, _, _, rfl, rfl, _⟩
          · rw [hvb] at h; cases h
          · simp [SymVal.hasBorrows] at hvb h; rw [hvb] at h; cases h
      exact ⟨hv_nol, hvb, hvbor_nol, hvbb⟩
    -- Unify `(F_in, τ_snap', Hfr_snap)` across `ownsSnap = true` / `false`:
    icases (show (if e_in.pin.ownsSnap then e_in.ownSnapRel v' else emp) ∗
        (if e_in.pin.ownsSnap then iprop(emp) else
          ∃ τ_l : SymTy, ⌜e_in.τ_snap.eqUpToErasedRegions τ_l = true⌝ ∗
            OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
              (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner
              v τ_l e_in.pin.valLlbc) ⊢@{IProp GF}
        ∃ (F_in : BorShrFracMap) (τ_snap' : SymTy),
          ⌜e_in.τ_snap.eqUpToErasedRegions τ_snap' = true ∧
           (e_in.pin.ownsSnap = false → F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner)⌝ ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in v τ_snap' v' by
      iintro ⟨Hs1, Hs2⟩
      cases hos : e_in.pin.ownsSnap
      · simp only [hos, Bool.false_eq_true, ↓reduceIte] at Hs2
        icases Hs2 with ⟨%τ_l, %hτ_eq, Hfr_in⟩
        have hv'_eq : v' = e_in.pin.valLlbc := ShareRel.eq_of_isDeepFreezeVal_left hsh_v' (hs7 ▸ s.hdf_compound (hs7 ▸ hos))
        rw [hv'_eq]; iexists _, τ_l; isplitr; · { ipureintro; exact ⟨hτ_eq, fun _ => rfl⟩ }; exact Hfr_in
      · simp only [hos, ↓reduceIte] at Hs1
        iexists e_in.F_snap, e_in.τ_snap
        isplitr; · { ipureintro; exact ⟨by simp [SymTy.eqUpToErasedRegions], fun h => by cases h⟩ }
        rw [← hsnap_eq]; iapply e_in.ownSnapToFrac v'; exact Hs1) $$ [Hsn_e Hsn_mid] with
      ⟨%F_in, %τ_snap', %⟨hτ_sn_eq, hF_in_false⟩, Hfr_snap⟩
    · iframe Hsn_e Hsn_mid
    let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
    have hF_bor_atInner : F_bor'.atInner = F_in := BorShrFracMap.plugPath_cons_atIdx_eq 0 [] .empty F_in
    have hF_prop_false : e_in.pin.ownsSnap = false →
        F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
        (∀ ℓ_p, valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_bor = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v) := fun hf =>
      ⟨hF_in_false hf, hv_eq_shrFrac wit.S.ownsSnapFn wit.L F_in, hv_eq_resFrac wit.S.ownsSnapFn wit.L F_in,
        hv_eq_sbFrac wit.S.ownsSnapFn wit.Γ_symB wit.L⟩
    have huns_eq : isUnsizedTarget sc.env innerTy = isUnsizedTarget sc.env ty_bor := by
      simp only [isUnsizedTarget, bswf.sliceCoh.eraseSem heq_ty]
    -- Strip patterns on `τ_s` so we only construct `OwnValLoanFrac ... (.ref ρ innerTy .Mut)`:
    have hwrap_pat : ∀ (w_llbc : LLBCVal),
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' (.borrowMut ℓ v_bor) (ovsStripPatternsCore τ_s) w_llbc ⊢@{IProp GF}
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' (.borrowMut ℓ v_bor) τ_s w_llbc := fun w_llbc => by
      suffices h : ∀ (τ₀ : SymTy),
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' (.borrowMut ℓ v_bor) (ovsStripPatternsCore τ₀) w_llbc ⊢@{IProp GF}
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' (.borrowMut ℓ v_bor) τ₀ w_llbc from h τ_s
      intro τ₀; induction τ₀ with
      | pattern base pat ih =>
        have hnot : ∀ t ℓ' σ sn, SymVal.borrowMut ℓ v_bor ≠ .bot t ∧ SymVal.borrowMut ℓ v_bor ≠ .loanMut ℓ' t ∧
            SymVal.borrowMut ℓ v_bor ≠ .ignored t ∧ SymVal.borrowMut ℓ v_bor ≠ .sym σ t ∧
            SymVal.borrowMut ℓ v_bor ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_bor ≠ .loanShr ℓ' sn :=
          fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
        exact ih.trans (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ _ hnot).2
      | _ => exact .rfl
    rw [hstr_s] at hwrap_pat
    rcases hactCompat with ⟨rfl, rfl⟩ | ⟨elemTy, elemTy', elemTy₀, es, rfl, rfl, rfl, rfl, heq_reg⟩
    · -- Native case (`ty_loan = ty_bor`, `v_bor = v`):
      have hτ_inner_eq : τ_snap'.eqUpToErasedRegions innerTy = true := by
        simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hτ_sn_eq he_τ_loan heq_ty ⊢
        exact hτ_sn_eq.symm.trans (he_τ_loan.trans heq_ty)
      ihave Hfr_in := OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in v τ_snap' innerTy v' hτ_inner_eq $$ Hfr_snap
      cases huns : isUnsizedTarget sc.env innerTy
      · have huns_tb : isUnsizedTarget sc.env ty_bor = false := huns_eq ▸ huns
        icases Hdisj with ⟨%⟨hℓ_eq, _⟩ | ⟨%huf, _⟩⟩
        · subst hℓ_eq
          imodintro
          iexists ρ, innerTy, v', .borrowMut (wit.L ℓ) v', F_in
          isplitr
          · ipureintro; refine ⟨hstr_s, heq_ty, fun _ => hv_eq, hF_prop_true, hF_prop_false,
              fun hu => by rw [huns] at hu; cases hu, fun _ => rfl⟩
          isplitl [Hfr_in]
          · iapply hwrap_pat
            iapply (OwnValLoanFrac_borrowMut_sized_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' ℓ v ρ innerTy
              (.borrowMut (wit.L ℓ) v') huns).mpr
            iexists v'; isplitr; · ipureintro; rfl
            rw [hF_bor_atInner]; exact Hfr_in
          · rw [huns]; dsimp only; iframe Hpl_e Hpool_o
        · rw [huns] at huf; cases huf
      · have huns_tb : isUnsizedTarget sc.env ty_bor = true := huns_eq ▸ huns
        obtain ⟨⟨I, hsem_tb⟩, hno_arr⟩ := hunsized_eq rfl huns_tb
        have hsem_in : sc.env.resolveSem? innerTy = some I := by rw [← bswf.sliceCoh.eraseSem heq_ty]; exact hsem_tb
        have huns_I : I.resolvedTy.pointee.layout.isSized = false := by
          simp only [isUnsizedTarget, hsem_in, Bool.not_eq_true'] at huns
          cases hb : I.resolvedTy.pointee.layout.isSized <;> simp_all
        icases Hdisj with ⟨%⟨hℓ_eq, _⟩ | ⟨_, %_, %_, %_, _, _, %⟨_, _, _, _, vs, hvs, _⟩⟩⟩
        · subst hℓ_eq
          ihave Hpl_I := (hown_conv.2.1 I hsem_tb) $$ Hpl_e
          have Hfr_bm : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor'
              (.borrowMut ℓ v) (.ref ρ innerTy .Mut) (.borrowRes (wit.L ℓ)) := by
            iapply (OwnValLoanFrac_borrowMut_unsized_of_native sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' ℓ v ρ innerTy
              e_in.place v' hsem_in huns_I)
            isplitr; · exact hL_eq ▸ Haddr_e
            isplitl [Hpl_I]; · exact Hpl_I
            rw [hF_bor_atInner]; exact Hfr_in
          imodintro
          iexists ρ, innerTy, v', v_s, F_in
          isplitr
          · ipureintro; refine ⟨hstr_s, heq_ty, fun hu => by rw [huns] at hu; cases hu,
              hF_prop_true, hF_prop_false, fun _ => rfl, fun hu => by rw [huns] at hu; cases hu⟩
          isplitl [Hfr_bm]; · iapply hwrap_pat; rw [hv_eq]; exact Hfr_bm
          · rw [huns]; dsimp only; exact Hpool_o
        · exact False.elim (hno_arr vs hvs)
    · -- Array-to-slice unsize case (`ty_bor = .slice elemTy'`, `ty_loan = .array elemTy es.length`):
      obtain ⟨heq_el, I_slice, arrPty, elemPty, arrRty, count, I_elem, br, hsem_sl, he_poly, hres_arr, hgp, hres_elem, harr_ty, hsl_ty, hOwnEquiv, hnz⟩ :=
        hunsize_slice elemTy elemTy' elemTy₀ es rfl rfl rfl rfl
      have hsem_in : sc.env.resolveSem? innerTy = some I_slice := by rw [← bswf.sliceCoh.eraseSem heq_ty]; exact hsem_sl
      have huns_in : isUnsizedTarget sc.env innerTy = true := by simp [isUnsizedTarget, hsem_in, br.slice_unsized]
      have hτ_arr_eq : τ_snap'.eqUpToErasedRegions (.array elemTy' es.length) = true := by
        have h_arr_compat : (SymTy.array elemTy es.length).eqUpToErasedRegions (.array elemTy' es.length) = true := by
          simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_el ⊢
          simp [SymTy.eraseAllRegions, heq_el.symm]
        simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at hτ_sn_eq he_τ_loan h_arr_compat ⊢
        exact hτ_sn_eq.symm.trans (he_τ_loan.trans h_arr_compat)
      ihave Hfr_arr := OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.array elemTy₀ es) τ_snap' (.array elemTy' es.length) v' hτ_arr_eq $$ Hfr_snap
      have hv_arr_ex : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.array elemTy₀ es) (.array elemTy' es.length) v' ⊢@{IProp GF}
          ⌜∃ vs, v' = .array vs ∧ vs.length = es.length⌝ ∗
          OwnValLoanFracList sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in 0 es (List.replicate es.length elemTy') (match v' with | .array vs => vs | _ => []) := by
        cases v' with
        | array vs =>
          refine (OwnValLoanFrac_array_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy' es es.length vs).1.trans ?_
          iintro ⟨%⟨_, hlen⟩, Hlist⟩; isplitr; · { ipureintro; exact ⟨vs, rfl, hlen⟩ }; exact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      icases hv_arr_ex $$ Hfr_arr with ⟨%⟨vs, rfl, hlen_vs⟩, Hlist_es⟩
      obtain ⟨vs₀, hval_arr₀, _⟩ := cs_shareRel_array_inv hsh_v'
      icases Hdisj with ⟨%⟨_, hno_arr⟩ | ⟨_, %p_thin, %p_wide, %N, #Ha_thin, #Ha_wide, %hmeta, %hwiden, %hal, %husize, %vs₁, %hvs₁, %hlen₁⟩⟩
      · exact False.elim (hno_arr huns_in vs₀ hval_arr₀)
      · rw [hval_arr₀] at hvs₁; injection hvs₁ with hvs_eq; subst hvs_eq
        ihave %hp_eq := loanAddrTok_agree_wand $$ Ha_thin Haddr_e
        subst hp_eq
        have hN_eq : es.length = N := by omega
        subst hN_eq
        irevert Hpl_e; rw [he_poly]; iintro Harr_pl
        icases (LLBC.ownValPlace_array_iff_ownSlicePlace sc.env.hκ.toInstCtx hres_arr hgp hres_elem harr_ty
            br.elem_layout γt e_in.place vs hnz husize).mp $$ Harr_pl with ⟨%_, ⟨%id, %off, #Hpm⟩, Hsl⟩
        have hp_wide_eq : { e_in.place with ptr := e_in.place.ptr.thin_pointer.widen (some (.ElementCount (Int.ofNat es.length))) } = p_wide := by
          cases e_in.place; cases p_wide; dsimp only at hwiden hal; subst hwiden hal; rfl
        have harrTy : ∀ elemMiniTy, I_slice.resolvedTy.ty = .Slice elemMiniTy →
            arrRty.ty = .Array elemMiniTy (Int.ofNat es.length) := fun elemMiniTy hst => by
          rw [hsl_ty] at hst; rw [harr_ty, _root_.MiniRust.Ty.Slice.inj hst]
        have Hsl_in : I_slice.ownPlace γt p_wide (.slice vs) $$ [Hsl]
        · rw [← hp_wide_eq]; iapply (br.ownPlace_slice_iff γt _ vs).mpr
          iunfold LLBC.ownSlicePlace at Hsl; dsimp only [sliceOwnPlace]
          icases Hsl with ⟨%rty', %sz', %al', %hp, Helems⟩
          have hr : rty' = I_elem.resolvedTy := Except.ok.inj (hp.1.symm.trans hres_elem); subst hr
          have hszal : sz' = br.elem_sz ∧ al' = br.elem_al := by
            have h := Option.some.inj (hp.2.1.symm.trans br.elem_layout); cases h; exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := hszal
          isplitr; · ipureintro; exact hp.2.2
          iapply BigSepL.bigSepL_mono; · { intro i v_i _; exact hOwnEquiv γt _ v_i }
          exact Helems
        have Hfr_sl_list : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in (.slice elemTy₀ es) innerTy (.slice vs) := by
          have hτ_sl_eq : (SymTy.slice elemTy').eqUpToErasedRegions innerTy = true := by
            simp only [SymTy.eqUpToErasedRegions, beq_iff_eq] at heq_ty ⊢; exact heq_ty
          iapply (OwnValLoanFrac_eqUpToErasedRegions sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            hwf_st.hiBridge.eraseRes bswf.sliceCoh.eraseSem F_in (.slice elemTy₀ es) (.slice elemTy') innerTy (.slice vs) hτ_sl_eq)
          iapply (OwnValLoanFrac_slice_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_in elemTy₀ elemTy' es vs).mpr
          isplitr; · { ipureintro; exact hlen_vs }; exact Hlist_es
        have Hfr_bm : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor'
            (.borrowMut ℓ (.slice elemTy₀ es)) (.ref ρ innerTy .Mut) (.borrowRes ℓ_w) := by
          iapply (OwnValLoanFrac_borrowMut_unsized_of_wide sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_bor' ℓ ℓ_w
            (.slice elemTy₀ es) ρ innerTy e_in.place p_wide es.length arrRty.ty id off (.slice vs)
            hsem_in br.slice_unsized hmeta hwiden hal rfl harrTy)
          isplitr; · iexact Ha_wide
          isplitr; · exact hL_eq ▸ Ha_thin
          isplitr; · iexact Hpm
          isplitl [Hsl_in]; · exact Hsl_in
          rw [hF_bor_atInner]; exact Hfr_sl_list
        imodintro
        iexists ρ, innerTy, .array vs, v_s, F_in
        isplitr
        · ipureintro; refine ⟨hstr_s, heq_ty, fun hu => by rw [huns_in] at hu; cases hu,
            hF_prop_true, hF_prop_false, fun _ => rfl, fun hu => by rw [huns_in] at hu; cases hu⟩
        isplitl [Hfr_bm]; · iapply hwrap_pat; rw [hv_eq]; exact Hfr_bm
        · rw [huns_in]; dsimp only; exact Hpool_o
  -- Step 3: Shared post-`h_bor` repack helper delegating directly to `cs_activateResBor_repack_state` (`ShrAct`):
  have hExt' := hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
    rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl hextPin
  have hev_congr : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      (∀ ℓ₀, w.containsBorrowShrRes ℓ₀ = true → Ω'.containsBorrowShrRes ℓ₀) →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env_exec.vals w τ_in a_in := fun w τ_in a_in hbr hev =>
    cs_evalSymVal_hole_write_guarded hstat' hshr_pres_any hbr hev
  have hanon_mA_loan : ∀ u C, h_loan = .anonHole u C → wit.anonApp? u = none →
      v.hasMutBorrow = false ∧ C.insideBorrowMut = false := fun u C h_eq ha =>
    halign.2.2.2.2.1 ha (he_root ▸ hsnap_eq ▸ (h_eq ▸ hloan))
  have hrepack_fin : ∀ (F_in : BorShrFracMap) (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal),
      let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
      let F_loc' := match h_bor with | .localHole x C => fun y => if y = x then (wit.F_loc x).plugCtx C F_bor' else wit.F_loc y | .anonHole _ _ => wit.F_loc
      let F_anon' := match h_bor with | .localHole _ _ => wit.F_anon | .anonHole u C => fun w => if w = u then (wit.F_anon u).plugCtx C F_bor' else wit.F_anon w
      (e_in.pin.ownsSnap = true → v.hasLoans = false ∧ v.hasBorrows = false ∧ v_bor.hasLoans = false ∧ v_bor.hasBorrows = false) →
      (e_in.pin.ownsSnap = false →
        F_in = (match h_loan with | .localHole x C => (wit.F_loc x).atCtx C | .anonHole u C => (wit.F_anon u).atCtx C).atInner ∧
        (∀ ℓ_p, valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valShrFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v_bor = valResFracSum wit.S.ownsSnapFn wit.L F_in ℓ_p v) ∧
        (∀ ℓ_p, valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v_bor = valSymBShrFracSum wit.S.ownsSnapFn wit.Γ_symB wit.L ℓ_p v)) →
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
        sc.localTy? sc.localPty? sc.argCount F_loc' sc.dropRoot? llbcLoc' Ω' -∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon' Ω' -∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' Ω' -∗
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω' env_exec wit.anonApp? llbcAnon' -∗
      BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc' llbcAnon' Ω' -∗
      CharonStateInterp sc γt γf fr Ω' env_exec extPin₂ := by
    intro F_in llbcLoc' llbcAnon' _ _ _ hF_true hF_false
    iintro Hloc' Han' Hpoly' HanonMut' #Hbdp'
    exact cs_activateResBor_repack_state sc extPin₂ γt γf fr wit hloan hbor hnotInShrLoan hnotInBor.2
      hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hactCompat hwf hwf' hcoh' hinj hinj' huns'
      he_mem he_root hsnap_eq hL_eq hS_ℓ hv_nol hnoFin hwire hpin_all hsbLeaf hqret hlocSide habsSide
      hsymBF hfAbsF F_in llbcLoc' llbcAnon' hF_true hF_false rem_led ⟨pre_led, post_led, hsp_led, rfl⟩
      hnd_led'.2 hrem_ne hrem_mem hExt' $$ Hsglob Hloc' Han' Hpoly' HanonMut' Hbdp' Hdag HshrDag Hbag'
      Hrem_tok HabsLed Hstat Hdyn Hcomp Hlb Hret
  have hloan_bdp_spec' := hloan_bdp_spec.imp id fun h =>
    h.imp (fun ⟨u_id, C, τ, τ_sub, v_sub, repl, u, h1, _, h3, h4, h5⟩ =>
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u, h1, h3, h4, h5⟩)
      (fun h => h.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
  have hll_ne_m : ∀ w, (∀ C_l, h_loan ≠ .anonHole w C_l) → llbcAnon_mid w = wit.llbcAnon w := fun w hl => by
    rcases hloan_bdp_spec with ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨u_id, _, _, _, _, repl_l, _, rfl, _, _, _, rfl⟩ |
        ⟨u_id, _, rfl, _, rfl⟩ | ⟨_, rfl, _⟩
    · rfl
    · simp [hl u_id _ rfl]
    · simp [hl u_id .hole rfl]
    · rfl
  have hloan_slot_m : ∀ u C_l τ_u, h_loan = .anonHole u C_l → wit.anonTy? u = some τ_u → wit.anonApp? u = none →
      ∃ τ_sub v_sub repl,
        CbReplShape (krate := sc.env.krate) C_l τ_u (wit.llbcAnon u) τ_sub v_sub repl ∧
        llbcAnon_mid u = repl (.loanMut (wit.L ℓ)) := by
    intro u C_l τ_u h_eq hτ ha
    rcases hloan_bdp_spec with ⟨_, _, _, _, _, _, rfl, rfl⟩ | ⟨u_id, C_i, τ_i, τ_sub_i, v_sub_i, repl_i, u_i, hl, hτ_i, hsh_i, _, rfl⟩ |
        ⟨u_id, u_new, hl, _, rfl⟩ | ⟨_, _, hnb⟩
    · cases h_eq ▸ hl
    · injection h_eq.symm.trans hl with rfl rfl
      rw [hτ] at hτ_i; injection hτ_i with rfl
      exact ⟨τ_sub_i, v_sub_i, repl_i, hsh_i, by simp⟩
    · cases h_eq ▸ hl
    · exact absurd ha (hnb u C_l h_eq)
  have hno_u_b : ∀ C_o ℓ_s τ_r ρ inT,
      h_bor.ctx = C_o.comp (.borrowMut ℓ_s .hole) →
      ∀ τ, cbCtxTargetTy? sc.env.krate C_o τ = some τ_r →
      ovsStripPatternsCore τ_r = .ref ρ inT .Mut → isUnsizedTarget sc.env inT = false :=
    fun C_o ℓ_s τ_r ρ inT hC τ htgt href =>
      hadm_hole.1 h_bor C_o ℓ_s τ τ_r ρ inT (by simp [hbor]) hC htgt href
  have hno_bs_b : cbNoBareSlice h_bor.ctx = true :=
    hadm_hole.2 h_bor (by simp [hbor])
  have hbdp_mid : BoxDerefPtrCoherence sc.env fr sc.localPty? llbcLoc_mid llbcAnon_mid Ω_mid :=
    cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hloan hupd_l hv_bdp0 (by simp [boxDerefPtrPlacesInVal])
      (Or.inr ⟨ℓ, v, rfl⟩) llbcLoc_mid llbcAnon_mid hloan_bdp_spec' $$ Hbdp
  cases h_bor with
  | localHole x C_b =>
    have hx_m : ∃ v_r, Ω_mid.getLocal? x = some (.live v_r) ∧ v_r = C_b.plug (.borrowRes ℓ ty_bor) ∧
        Ω' = Ω_mid.setLocal x (.live (C_b.plug (.borrowMut ℓ v_bor))) := by
      simp only [SymHole.read?, SymHole.write?] at hbor_mid hupd_b
      cases hx : Ω_mid.getLocal? x <;> simp [hx] at hbor_mid hupd_b
      rename_i sl; cases sl <;> simp at hbor_mid hupd_b
      rw [SymValCtx.extract?_eq_some_iff] at hbor_mid; subst hbor_mid; exact ⟨_, rfl, rfl, hupd_b.symm⟩
    obtain ⟨v_r, hx, rfl, rfl⟩ := hx_m
    have han_eq : (Ω_mid.setLocal x (.live (C_b.plug (.borrowMut ℓ v_bor)))).anons = Ω_mid.anons := rfl
    by_cases hndg : x ≠ 1 ∨ sc.dropRoot? = none
    · cases hty : sc.localTy? x with
      | none =>
        iexfalso
        icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
          sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid Ω_mid hx).mp $$ Hloc_m with ⟨Hx, _⟩
        have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
          rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
        irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty]; iintro %hf; cases hf
      | some τ_x =>
        cases hpty : sc.localPty? x with
        | none =>
          iexfalso
          icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
            sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid Ω_mid hx).mp $$ Hloc_m with ⟨Hx, _⟩
          have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, h2⟩ => by
            rcases hndg with h1' | h2'; exact h1' h1; rw [h2'] at h2; cases h2
          irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty, hpty]; iintro %hf; cases hf
        | some pty =>
          have hinfo := hwf_st.localInfo x τ_x hty
          have hpty_eq : hinfo.pty = pty := by
            have h1 := hinfo.hpty; rw [hpty] at h1; exact Option.some.inj h1
          have hcomp : SymTyAppCompat sc.env τ_x (TyApp.ofPoly sc.env.hκ.toInstCtx pty) := by
            rw [hwf_st.hκ, ← hpty_eq]; exact hinfo.hcompat
          ihave Hacc := lupd_locals_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            wit.F_loc llbcLoc_mid (E := ⊤) (F := ↑unsyncN) Ω_mid hndg hx hty hpty $$ Hloc_m Hframe_m Hpool_m
          imod Hacc with ⟨Hframe', Hpool', ⟨%id, %ba, %sz, %al, %rty, _, _, _, Hvp, Hclose⟩⟩
          unfold OwnValPlace at Hvp; icases Hvp with ⟨Hfrac, Hpl⟩
          icases (borrows_placed_hole_focus_acc sc.env bswf.sliceCoh bswf.huns_only_slice
            wit.L wit.Γ wit.Γ_symB wit.S γt hnotInBor.2 hcomp rfl
            (fun C_o ℓ_s τ_r ρ inT hC => hno_u_b C_o ℓ_s τ_r ρ inT hC τ_x) hno_bs_b) $$ [Hpl Hfrac] with
            ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hcomp', htgt_cb, hsh⟩, Ht', Hfr_sub, Hw⟩
          have htgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.localHole x C_b) = some τ_sub := by
            simp only [csHoleTargetTy?, hty, Option.bind_some, cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr, htgt_cb]
          imod (hrun_act ((wit.F_loc x).atCtx C_b) τ_sub v_sub htgt rfl $$
              Hfr_sub He_tok Hsn_mid Hpool') with
            ⟨%ρ, %innerTy, %v', %v_bor_llbc', %F_in, %⟨hst, heq_ty, hv_eq_s, hF_t, hF_f, hvb_u, hvb_s⟩,
              Hfr_bm, Hpl_e_opt, Hpool''⟩
          have Ht'_out : (evalTyAppPreds sc.env.hκ.toInstCtx t').ownPlace γt p' v_bor_llbc' $$ [Ht' Hpl_e_opt]
          · cases huns : isUnsizedTarget sc.env innerTy
            · rw [hvb_s huns]
              rw [huns] at Hpl_e_opt; dsimp only at Hpl_e_opt
              rw [hv_eq_s huns] at Ht'
              exact cs_ownPlace_borrowRes_to_borrowMut γt p' e_in.place e_in.polyTy (wit.L ℓ) v'
                hst hcomp' heq_ty hown_conv.1 $$ Ht' (hL_eq ▸ Haddr_e) Hpl_e_opt
            · rw [hvb_u huns]; exact Ht'
          let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_bor' %(.borrowMut ℓ v_bor) %v_bor_llbc'
            %(hctx_pres_refl C_b) Ht'_out Hfr_bm with ⟨Hpl_out, Hfr_out⟩
          have Hvp' : OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).plugCtx C_b F_bor')
              (stackPlace id ba) (C_b.plug (.borrowMut ℓ v_bor)) τ_x pty (repl v_bor_llbc') := by
            unfold OwnValPlace; iframe Hfr_out Hpl_out
          ihave Hloc_upd := Hclose $$ %(C_b.plug (.borrowMut ℓ v_bor)) %(repl v_bor_llbc') %⊤ %(↑unsyncN) Hvp' Hframe' Hpool''
          imod Hloc_upd with ⟨Hframe'', Hpool''', Hloc'⟩
          let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then repl v_bor_llbc' else llbcLoc_mid y
          have Han_eq' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid
              (Ω_mid.setLocal x (.live (C_b.plug (.borrowMut ℓ v_bor)))) := by
            rw [OwnAnonSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid han_eq]; exact Han_m
          have Hpoly_eq' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid
              (Ω_mid.setLocal x (.live (C_b.plug (.borrowMut ℓ v_bor)))) := by
            rw [OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid han_eq]; exact Hpoly_m
          ihave HanonMut' := cs_activateResBor_anonMut_upd sc γt wit hloan hbor hnotInShrLoan hnotInBor.2 hnotInBor.1
            hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hev_congr hanon_mA_loan llbcAnon_mid
            (fun w _ hl => hll_ne_m w hl) hloan_slot_m
            (fun _ _ _ h => by cases h) iprop(emp) (fun _ => .rfl) $$ [] Haddr_e HanonMut
          · itrivial
          have hbdp_bor_arg : (∃ (x_b : LocalId) (C_b' : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u : LLBCVal),
                SymHole.localHole x C_b = .localHole x_b C_b' ∧
                CbReplShape (krate := sc.env.krate) C_b' τ (llbcLoc_mid x_b) τ_sub v_sub repl_b ∧
                llbcLoc' = (fun y => if y = x_b then repl_b u else llbcLoc_mid y) ∧
                llbcAnon_mid = llbcAnon_mid) ∨
                (∃ (u : LLBC.Unnamed) (C_b' : SymValCtx) (τ τ_sub : SymTy) (v_sub : LLBCVal)
                  (repl_b : LLBCVal → LLBCVal) (u_new : LLBCVal),
                  SymHole.localHole x C_b = .anonHole u C_b' ∧
                  CbReplShape (krate := sc.env.krate) C_b' τ (llbcAnon_mid u) τ_sub v_sub repl_b ∧
                  llbcLoc' = llbcLoc_mid ∧ llbcAnon_mid = (fun w => if w = u then repl_b u_new else llbcAnon_mid w)) ∨
                (∃ (u : LLBC.Unnamed) (u_new : LLBCVal),
                  SymHole.localHole x C_b = .anonHole u .hole ∧
                  llbcLoc' = llbcLoc_mid ∧ llbcAnon_mid = (fun w => if w = u then u_new else llbcAnon_mid w)) ∨
                (llbcLoc' = llbcLoc_mid ∧ llbcAnon_mid = llbcAnon_mid) := by
            by_cases hbm : cbHasBorrowMutSlice C_b = true
            · refine Or.inr (Or.inr (Or.inr ⟨funext fun y => ?_, rfl⟩))
              by_cases hy : y = x
              · subst hy; simp [llbcLoc', hsh.2 hbm v_bor_llbc']
              · simp [llbcLoc', hy]
            · have hbm_f : cbHasBorrowMutSlice C_b = false := Bool.eq_false_iff.mpr hbm
              exact Or.inl ⟨x, C_b, τ_x, τ_sub, v_sub, repl, v_bor_llbc', rfl,
                CbReplShape.of_ownValCtxShape (hsh.1 hbm_f) hnotInBor.2, rfl, rfl⟩
          ihave #Hbdp' := cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hbor_mid hupd_b
            (by simp [boxDerefPtrPlacesInVal]) hvbor_bdp0 (Or.inl rfl) llbcLoc' llbcAnon_mid hbdp_bor_arg $$ hbdp_mid
          imodintro; iframe Hframe'' Hpool'''
          exact hrepack_fin F_in llbcLoc' llbcAnon_mid hF_t hF_f $$ Hloc' Han_eq' Hpoly_eq' HanonMut' Hbdp'
    | _ =>
      have hx1 : x = 1 ∧ ∃ cfg, sc.dropRoot? = some cfg := by
        cases hdr : sc.dropRoot? with
        | none => exfalso; exact hndg (Or.inr hdr)
        | some cfg => by_cases hx1 : x = 1 | true => exact ⟨hx1, cfg, rfl⟩ | false => exfalso; exact hndg (Or.inl hx1)
      rcases hx1 with ⟨rfl, cfg, hcfg⟩
      iexfalso
      icases (OwnLocalSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty?
        sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid Ω_mid hx).mp $$ Hloc_m with ⟨H1, _⟩
      rw [hcfg, OwnLocalSlot_dropRoot_eq] at H1
      icases H1 with ⟨_, Hdg⟩
      exact borrows_local_dropRoot_false hnotInBor.1 (Or.inr (Or.inl ⟨ℓ, ty_bor, rfl⟩)) $$ Hdg
  | anonHole u C_b =>
    have hu_m : ∃ v_r, Ω_mid.getAnon? u = some v_r ∧ v_r = C_b.plug (.borrowRes ℓ ty_bor) ∧
        Ω' = Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor)) := by
      simp only [SymHole.read?, SymHole.write?] at hbor_mid hupd_b
      cases hu : Ω_mid.getAnon? u <;> simp [hu] at hbor_mid hupd_b
      rw [SymValCtx.extract?_eq_some_iff] at hbor_mid; subst hbor_mid; exact ⟨_, rfl, rfl, hupd_b.symm⟩
    obtain ⟨v_r, hu, rfl, rfl⟩ := hu_m
    have hloc_eq : (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))).locals = Ω_mid.locals := rfl
    have hu_ll_eq : wit.llbcAnon u = llbcAnon_mid u :=
      (hll_ne_m u (fun C_l hl => hdisj_an u u C_b C_l rfl hl rfl)).symm
    icases (OwnAnonSlots_update sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon_mid Ω_mid hu).mp $$ Han_m with
      ⟨Hu_fr, Hclose_an⟩
    unfold OwnAnonSlot
    cases hτ : wit.anonTy? u with
    | none => iexfalso; iexact Hu_fr
    | some τ_u =>
      cases ha : wit.anonApp? u with
      | none =>
        icases (borrows_ownValLoanFrac_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          hnotInBor.1 hnotInBor.2 rfl) $$ Hu_fr with
          ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hw⟩
        have hτ_tgt : csCtxTargetTy? sc.env.krate C_b τ_u = some τ_sub :=
          (cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr sc.env.krate C_b τ_u).trans
            (cb_ctxTargetTy?_of_ownValCtxShape hsh hnotInBor.2)
        have htgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u C_b) = some τ_sub := by
          simp only [csHoleTargetTy?, hτ, Option.bind_some, hτ_tgt]
        imod (hrun_act ((wit.F_anon u).atCtx C_b) τ_sub v_sub htgt rfl $$
            Hsub He_tok Hsn_mid Hpool_m) with
          ⟨%ρ, %innerTy, %v', %v_bor_llbc', %F_in, %⟨hst, heq_ty, _, hF_t, hF_f, _, hvb_s⟩,
            Hfr_bm, Hpl_e_opt, Hpool''⟩
        have ⟨hnom_vbor, hres_ok, a_in, hev_in, hbr_in⟩ := hanon_mA_act u C_b τ_sub ρ innerTy rfl ha htgt hst
        let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
        let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then (wit.F_anon u).plugCtx C_b F_bor' else wit.F_anon w
        have Hfr_out := Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_bor' %(.borrowMut ℓ v_bor) %v_bor_llbc'
          %(hctx_pres_refl C_b) Hfr_bm
        let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl v_bor_llbc' else llbcAnon_mid w
        have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon'
            (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
          iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon'
            llbcAnon_mid llbcAnon' Ω_mid hu (fun w hw => by dsimp only [F_anon']; simp [hw])
            (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
          isplitl [Han_m]; · iexact Han_m
          unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte]; exact Hfr_out
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid Ω_mid hu).mp $$ Hpoly_m with
          ⟨_, Hclose_poly⟩
        have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
            (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
          iapply (Hclose_poly $$ %(C_b.plug (.borrowMut ℓ v_bor)) %(repl v_bor_llbc'))
          rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt _ hτ ha]; itrivial
        have hbr_bor : ∀ ℓ₀, (C_b.plug (.borrowMut ℓ v_bor)).containsBorrowShrRes ℓ₀ = true →
            (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))).containsBorrowShrRes ℓ₀ := fun ℓ₀ hc =>
          Or.inr (Or.inl ⟨u, C_b.plug (.borrowMut ℓ v_bor), SymState.getAnon?_setAnon_self _ _ _, hc⟩)
        let P_ctx : IProp GF :=
          match isUnsizedTarget sc.env innerTy with
          | true => iprop(emp)
          | false => ownValPlace sc.env.hκ.toInstCtx γt e_in.place e_in.polyTy v'
        ihave HanonMut' := cs_activateResBor_anonMut_upd sc γt wit hloan hbor hnotInShrLoan hnotInBor.2 hnotInBor.1
          hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hev_congr hanon_mA_loan llbcAnon'
          (fun w hb hl => by dsimp only [llbcAnon']; simp [hb u C_b rfl]; exact hll_ne_m w hl)
          (fun w C_l τ_w hw_eq hτ_w ha_w => by
            have hne_w : w ≠ u := fun heq => hdisj_an u w C_b C_l rfl (heq ▸ hw_eq) rfl
            dsimp only [llbcAnon']; simp only [hne_w, ↓reduceIte]
            exact hloan_slot_m w C_l τ_w hw_eq hτ_w ha_w)
          (fun u₀ C₀ τ₀ h_eq hτ₀ ha₀ => by
            injection h_eq with rfl rfl
            rw [hτ] at hτ₀; injection hτ₀ with rfl
            iintro HP Horig #Haddr
            rw [hu_ll_eq]
            dsimp only [llbcAnon']; simp only [↓reduceIte]
            iapply (cs_anonValMutPayloads_plug_write sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
              sc.opaqueAdts sc.sglobSig env_exec wit.placePin hev_congr v_bor_llbc' hnotInBor.1 hbr_bor hsh
              P_ctx (by
                iintro ⟨HP_in, _⟩
                have hstrip_anon : ∀ (w : SymVal) (l : LLBCVal),
                    AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                      sc.opaqueAdts sc.sglobSig (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor)))
                      env_exec wit.placePin w τ_sub l =
                    AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                      sc.opaqueAdts sc.sglobSig (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor)))
                      env_exec wit.placePin w (.ref ρ innerTy .Mut) l := by
                  intro w l
                  suffices h : ∀ τ_a : SymTy,
                      AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                        sc.opaqueAdts sc.sglobSig (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor)))
                        env_exec wit.placePin w τ_a l =
                      AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
                        sc.opaqueAdts sc.sglobSig (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor)))
                        env_exec wit.placePin w (ovsStripPatternsCore τ_a) l by
                    rw [h τ_sub, hst]
                  intro τ_a; induction τ_a with
                  | pattern τ_a' _ ih => rw [AnonValMutPayloads.eq_def]; exact ih
                  | _ => rfl
                rw [hstrip_anon (.borrowMut ℓ v_bor) v_bor_llbc', AnonValMutPayloads.eq_def]
                dsimp only
                cases huns : isUnsizedTarget sc.env innerTy
                · dsimp only [P_ctx] at HP_in; rw [huns] at HP_in
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hres_s : (sc.env.resolve? innerTy).isSome = true := by
                    rcases hres_ok with hu' | hr'; rw [huns] at hu'; cases hu'; exact hr'
                  obtain ⟨H, hres⟩ := Option.isSome_iff_exists.mp hres_s
                  rw [hres]
                  have hres_tb : sc.env.resolve? ty_bor = some H := by rw [hwf_st.hiBridge.eraseRes heq_ty]; exact hres
                  rw [hvb_s huns]; dsimp only
                  iexists a_in, e_in.place
                  isplitr; · ipureintro; exact ⟨hev_in, hbr_in⟩
                  isplitr; · exact hL_eq ▸ Haddr
                  isplitl [HP_in]; · exact (hown_conv.2.2 H hres_tb) $$ HP_in
                  · unfold NestedInnerAddrPins
                    rw [cs_nestedInnerAddrPins_noMutBorrow_emp wit.L env_exec.innerOrigin wit.placePin ℓ v_bor innerTy (fun _ => 0) hnom_vbor]
                    itrivial
                · simp only [↓reduceIte]
                  iexists a_in
                  isplitr; · ipureintro; exact ⟨hev_in, hbr_in⟩
                  · unfold NestedInnerAddrPins
                    rw [cs_nestedInnerAddrPins_noMutBorrow_emp wit.L env_exec.innerOrigin wit.placePin ℓ v_bor innerTy (fun _ => 0) hnom_vbor]
                    itrivial))
            iframe HP Horig)
          P_ctx (fun hnone => by
            have hn := hnone u C_b τ_u rfl ha hτ
            rw [SymState.getAnon?_setAnon_self] at hn; cases hn) $$ Hpl_e_opt Haddr_e HanonMut
        ihave #Hbdp' := cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hbor_mid hupd_b
          (by simp [boxDerefPtrPlacesInVal]) hvbor_bdp0 (Or.inl rfl) llbcLoc_mid llbcAnon'
          (Or.inr (Or.inl ⟨u, C_b, τ_u, τ_sub, v_sub, repl, v_bor_llbc', rfl,
            by simpa [hu_ll_eq] using CbReplShape.of_ownValCtxShape hsh hnotInBor.2, rfl, rfl⟩)) $$ hbdp_mid
        have Hloc_eq' : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid
            (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
          rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
            sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid hloc_eq]; exact Hloc_m
        imodintro; iframe Hframe_m Hpool''
        exact hrepack_fin F_in llbcLoc_mid llbcAnon' hF_t hF_f $$ Hloc_eq' Han' Hpoly' HanonMut' Hbdp'
      | some t_u =>
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? llbcAnon_mid Ω_mid hu).mp $$ Hpoly_m with
          ⟨Hu_pl, Hclose_poly⟩
        rw [OwnAnonPolySlot_eq sc.env γt llbcAnon_mid hτ ha] at Hu_pl
        icases Hu_pl with ⟨%hcomp_u, Hna⟩
        by_cases hC_hole : C_b = .hole
        · subst hC_hole
          have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (.borrowRes ℓ ty_bor) τ_u (llbcAnon_mid u) ⊢@{IProp GF}
              ⌜llbcAnon_mid u ≠ .bot⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
                (.borrowRes ℓ ty_bor) τ_u (llbcAnon_mid u) := by
            by_cases h1 : llbcAnon_mid u = .bot
            · iintro Hfr; iexfalso; rw [h1] at Hfr
              icases hext_borrowRes_leaf (wit.F_anon u) τ_u .bot $$ Hfr with ⟨_, _, _, _, %⟨_, hf, _⟩, _⟩
              cases hf
            · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
          icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
          irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
          have htgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u .hole) = some τ_u := by
            simp [csHoleTargetTy?, csCtxTargetTy?, hτ]
          imod (hrun_act (wit.F_anon u) τ_u (llbcAnon_mid u) htgt rfl $$
              Hu_fr He_tok Hsn_mid Hpool_m) with
            ⟨%ρ, %innerTy, %v', %v_bor_llbc', %F_in, %⟨hst, heq_ty, hv_eq_s, hF_t, hF_f, hvb_u, hvb_s⟩,
              Hfr_bm, Hpl_e_opt, Hpool''⟩
          have Hna_out : (evalTyAppPreds sc.env.hκ.toInstCtx t_u).ownNoAddr γt v_bor_llbc' $$ [Hna Hpl_e_opt]
          · cases huns : isUnsizedTarget sc.env innerTy
            · rw [hvb_s huns]; rw [huns] at Hpl_e_opt; dsimp only at Hpl_e_opt
              rw [hv_eq_s huns] at Hna
              exact cs_ownNoAddr_borrowRes_to_borrowMut γt e_in.place e_in.polyTy (wit.L ℓ) v'
                hst hcomp_u heq_ty hown_conv.1 $$ Hna (hL_eq ▸ Haddr_e) Hpl_e_opt
            · rw [hvb_u huns]; exact Hna
          have hnbot' : v_bor_llbc' ≠ .bot := by
            cases huns : isUnsizedTarget sc.env innerTy
            · rw [hvb_s huns]; intro h; cases h
            · rw [hvb_u huns]; exact hnbot
          let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
          let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then (wit.F_anon u).plugCtx .hole F_bor' else wit.F_anon w
          let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_bor_llbc' else llbcAnon_mid w
          have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon'
              (Ω_mid.setAnon u (.borrowMut ℓ v_bor)) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon'
              llbcAnon_mid llbcAnon' Ω_mid hu (fun w hw => by dsimp only [F_anon']; simp [hw])
              (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
            isplitl [Han_m]; · iexact Han_m
            unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte, BorShrFracMap.plugCtx_hole]
            exact Hfr_bm
          have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
              (Ω_mid.setAnon u (.borrowMut ℓ v_bor)) := by
            iapply (Hclose_poly $$ %(.borrowMut ℓ v_bor) %v_bor_llbc')
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon', ↓reduceIte]
            rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot']; exact Hna_out
          ihave HanonMut' := cs_activateResBor_anonMut_upd sc γt wit hloan hbor hnotInShrLoan hnotInBor.2 hnotInBor.1
            hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hev_congr hanon_mA_loan llbcAnon'
            (fun w hb hl => by dsimp only [llbcAnon']; simp [hb u .hole rfl]; exact hll_ne_m w hl)
            (fun w C_l τ_w hw_eq hτ_w ha_w => by
              have hne_w : w ≠ u := fun heq => hdisj_an u w .hole C_l rfl (heq ▸ hw_eq) rfl
              dsimp only [llbcAnon']; simp only [hne_w, ↓reduceIte]
              exact hloan_slot_m w C_l τ_w hw_eq hτ_w ha_w)
            (fun u₀ _ _ h_eq _ ha₀ => by injection h_eq with rfl _; rw [ha] at ha₀; cases ha₀)
            iprop(emp) (fun _ => .rfl) $$ [] Haddr_e HanonMut
          · itrivial
          ihave #Hbdp' := cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hbor_mid hupd_b
            (by simp [boxDerefPtrPlacesInVal]) hvbor_bdp0 (Or.inl rfl) llbcLoc_mid llbcAnon'
            (Or.inr (Or.inr (Or.inl ⟨u, v_bor_llbc', rfl, rfl, rfl⟩))) $$ hbdp_mid
          have Hloc_eq' : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid
              (Ω_mid.setAnon u (.borrowMut ℓ v_bor)) := by
            rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid hloc_eq]; exact Hloc_m
          imodintro; iframe Hframe_m Hpool''
          exact hrepack_fin F_in llbcLoc_mid llbcAnon' hF_t hF_f $$ Hloc_eq' Han' Hpoly' HanonMut' Hbdp'
        · have hnbot_peek : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
              (C_b.plug (.borrowRes ℓ ty_bor)) τ_u (llbcAnon_mid u) ⊢@{IProp GF}
              ⌜llbcAnon_mid u ≠ .bot⌝ ∗
              OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u)
                (C_b.plug (.borrowRes ℓ ty_bor)) τ_u (llbcAnon_mid u) := by
            by_cases h1 : llbcAnon_mid u = .bot
            · iintro Hfr; iexfalso; rw [h1] at Hfr
              iapply (cs_ownValLoanFrac_ne_bot_of_ne_hole sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
                (wit.F_anon u) hC_hole hnotInBor.2 (.borrowRes ℓ ty_bor) τ_u); iexact Hfr
            · iintro Hfr; isplitr; · { ipureintro; exact h1 }; iexact Hfr
          icases hnbot_peek $$ Hu_fr with ⟨%hnbot, Hu_fr⟩
          icases (cb_extract_symCtxTraversesSized_of_noBorrowMut sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            hnotInBor.1 hnotInBor.2 hno_bs_b) $$ Hu_fr with ⟨%hsz, Hu_fr⟩
          irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot]; iintro Hna
          icases (OwnValNoAddr_hole_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
            hnotInBor.2 hsz hcomp_u rfl) $$ [Hna Hu_fr] with
            ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hcomp', hsh⟩, _, Hown_p?, Hfr_sub, Hw⟩
          · iframe Hna Hu_fr
          have hτ_tgt : csCtxTargetTy? sc.env.krate C_b τ_u = some τ_sub :=
            (cs_ctxTargetTy?_eq_cbCtxTargetTy?_shr sc.env.krate C_b τ_u).trans
              (cb_ctxTargetTy?_of_ownValCtxShape hsh hnotInBor.2)
          have htgt : csHoleTargetTy? sc.env.krate sc.localTy? wit.anonTy? (.anonHole u C_b) = some τ_sub := by
            simp only [csHoleTargetTy?, hτ, Option.bind_some, hτ_tgt]
          imod (hrun_act ((wit.F_anon u).atCtx C_b) τ_sub v_sub htgt rfl $$
              Hfr_sub He_tok Hsn_mid Hpool_m) with
            ⟨%ρ, %innerTy, %v', %v_bor_llbc', %F_in, %⟨hst, heq_ty, hv_eq_s, hF_t, hF_f, hvb_u, hvb_s⟩,
              Hfr_bm, Hpl_e_opt, Hpool''⟩
          have Hown_p_out : OwnValAtPlaceOrNoAddr sc.env.hκ.toInstCtx γt t' p? v_bor_llbc' $$ [Hown_p? Hpl_e_opt]
          · cases p? with
            | some p' =>
              dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p? ⊢
              cases huns : isUnsizedTarget sc.env innerTy
              · rw [hvb_s huns]; rw [huns] at Hpl_e_opt; dsimp only at Hpl_e_opt
                rw [hv_eq_s huns] at Hown_p?
                exact cs_ownPlace_borrowRes_to_borrowMut γt p' e_in.place e_in.polyTy (wit.L ℓ) v'
                  hst hcomp' heq_ty hown_conv.1 $$ Hown_p? (hL_eq ▸ Haddr_e) Hpl_e_opt
              · rw [hvb_u huns]; exact Hown_p?
            | none =>
              dsimp only [OwnValAtPlaceOrNoAddr] at Hown_p? ⊢
              cases huns : isUnsizedTarget sc.env innerTy
              · rw [hvb_s huns]; rw [huns] at Hpl_e_opt; dsimp only at Hpl_e_opt
                rw [hv_eq_s huns] at Hown_p?
                exact cs_ownNoAddr_borrowRes_to_borrowMut γt e_in.place e_in.polyTy (wit.L ℓ) v'
                  hst hcomp' heq_ty hown_conv.1 $$ Hown_p? (hL_eq ▸ Haddr_e) Hpl_e_opt
              · rw [hvb_u huns]; exact Hown_p?
          let F_bor' := BorShrFracMap.empty.plugCtx (.borrowMut ℓ .hole) F_in
          let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then (wit.F_anon u).plugCtx C_b F_bor' else wit.F_anon w
          icases Hw $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %F_bor' %(.borrowMut ℓ v_bor) %v_bor_llbc'
            %(hctx_pres_refl C_b) Hown_p_out Hfr_bm with ⟨Hna_out, Hfr_out⟩
          let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl v_bor_llbc' else llbcAnon_mid w
          have hnbot' : repl v_bor_llbc' ≠ .bot := by
            have hrec : ∀ {C₀ : SymValCtx} {τ₀ τ_s : SymTy} {v₀ v_s : LLBCVal} {r₀ : LLBCVal → LLBCVal},
                OwnValCtxShape sc.env wit.L wit.S C₀ τ₀ v₀ τ_s v_s r₀ → C₀ ≠ .hole → r₀ v_bor_llbc' ≠ .bot := by
              intro C₀ τ₀ τ_s v₀ v_s r₀ hs
              induction hs with
              | hole => exact fun h => absurd rfl h
              | pattern _ _ _ ih => exact ih
              | tuple | struct | variant | array | slice | box | borrowMut | loanShrUnpinned =>
                exact fun _ h => by cases h
            exact hrec hsh hC_hole
          have Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? F_anon' llbcAnon'
              (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
            iapply (cs_ownAnonSlots_setAnon_F sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon F_anon'
              llbcAnon_mid llbcAnon' Ω_mid hu (fun w hw => by dsimp only [F_anon']; simp [hw])
              (fun w hw => by dsimp only [llbcAnon']; simp [hw]))
            isplitl [Han_m]; · iexact Han_m
            unfold OwnAnonSlot; rw [hτ]; dsimp only [F_anon', llbcAnon']; simp only [↓reduceIte]; exact Hfr_out
          have Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon'
              (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
            iapply (Hclose_poly $$ %(C_b.plug (.borrowMut ℓ v_bor)) %(repl v_bor_llbc'))
            rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ ha]
            isplitr; · ipureintro; exact hcomp_u
            simp only [llbcAnon', ↓reduceIte]
            rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hnbot']; exact Hna_out
          ihave HanonMut' := cs_activateResBor_anonMut_upd sc γt wit hloan hbor hnotInShrLoan hnotInBor.2 hnotInBor.1
            hupd_l hupd_b hbor_mid hdisj_loc hdisj_an hev_congr hanon_mA_loan llbcAnon'
            (fun w hb hl => by dsimp only [llbcAnon']; simp [hb u C_b rfl]; exact hll_ne_m w hl)
            (fun w C_l τ_w hw_eq hτ_w ha_w => by
              have hne_w : w ≠ u := fun heq => hdisj_an u w C_b C_l rfl (heq ▸ hw_eq) rfl
              dsimp only [llbcAnon']; simp only [hne_w, ↓reduceIte]
              exact hloan_slot_m w C_l τ_w hw_eq hτ_w ha_w)
            (fun u₀ _ _ h_eq _ ha₀ => by injection h_eq with rfl _; rw [ha] at ha₀; cases ha₀)
            iprop(emp) (fun _ => .rfl) $$ [] Haddr_e HanonMut
          · itrivial
          ihave #Hbdp' := cs_boxDerefPtrCoherence_of_hole_write sc.env fr sc.localPty? hbor_mid hupd_b
            (by simp [boxDerefPtrPlacesInVal]) hvbor_bdp0 (Or.inl rfl) llbcLoc_mid llbcAnon'
            (Or.inr (Or.inl ⟨u, C_b, τ_u, τ_sub, v_sub, repl, v_bor_llbc', rfl,
              by simpa [hu_ll_eq] using CbReplShape.of_ownValCtxShape hsh hnotInBor.2, rfl, rfl⟩)) $$ hbdp_mid
          have Hloc_eq' : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid
              (Ω_mid.setAnon u (C_b.plug (.borrowMut ℓ v_bor))) := by
            rw [OwnLocalSlots_absPerm sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
              sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc_mid hloc_eq]; exact Hloc_m
          imodintro; iframe Hframe_m Hpool''
          exact hrepack_fin F_in llbcLoc_mid llbcAnon' hF_t hF_f $$ Hloc_eq' Han' Hpoly' HanonMut' Hbdp'

end ActivateResBorTransport

/-! ## Section 5 (`Nested`): Concrete Nested `endShrLoan` (`h_loan.insideLoanShr = true`) -/

section NestedEndShrLoanTransport

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem cs_plug_hasLoans_true (C : SymValCtx) (v : SymVal) (hv : v.hasLoans = true) :
    (C.plug v).hasLoans = true := by
  induction C with
  | hole => exact hv
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.hasLoans] using ih
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.hasLoans, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨_, by simp, ih⟩

/-- Concrete Phase-2 transport for nested `ReorgOneWithEnv.endShrLoan` (`h_loan.insideLoanShr = true`):
    discharged unconditionally by contradiction against `delta.absEntriesNoNestedLoans` (`.absHole`)
    and `delta.localLedger_snap_ty_align` (`.symHole`). -/
theorem borrows_endShrLoan_nested_transport
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_loan : SymLoanTarget) (ℓ : LLBC.Loan) (snap : SymVal)
    (hlook : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hInShr : h_loan.insideLoanShr = true)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) := by
  iintro Hbody
  icases delta.absEntriesNoNestedLoans $$ Hbody with ⟨%habs_flat, Hbody⟩
  icases delta.localLedger_snap_ty_align $$ Hbody with ⟨%hloc_align, Hbody⟩
  have hwf_peek : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      ⌜StateWF krate sc.opaqueAdts sc.ext Ω⌝ := by
    unfold CharonStateInterpBody; iintro ⟨%hwf, _⟩; ipureintro; exact hwf
  icases hwf_peek $$ Hbody with %hwf
  iexfalso
  ipureintro
  rcases SymLoanTarget.read?_insideLoanShr_cases hlook hInShr hupd with
    ⟨h, h_out, C_in, ℓ_out, rfl, _, _, hr_out, _⟩ |
    ⟨aid, idx, C, C_out, C_in, ℓ_out, A, e, v_root, rfl, hfa, he, hlv, _, _, hv_root, _⟩
  · obtain ⟨e_anc, he_anc_mem, he_anc_root⟩ := wit.ledger.covers ℓ_out ⟨h_out, _, hr_out⟩
    obtain ⟨h_anc, hr_anc⟩ := e_anc.hosted
    have hsn_eq : e_anc.snap = C_in.plug (.loanShr ℓ snap) :=
      cs_symHole_read?_loanShr_unique hwf (he_anc_root ▸ hr_anc) hr_out
    have hhl : e_anc.snap.hasLoans = true :=
      hsn_eq ▸ cs_plug_hasLoans_true C_in (.loanShr ℓ snap) (by simp [SymVal.hasLoans])
    rw [(hloc_align he_anc_mem).2.1] at hhl; cases hhl
  · have hA_mem := List.mem_of_find?_eq_some hfa
    have hhl : v_root.hasLoans = true :=
      hv_root ▸ cs_plug_hasLoans_true C_out (.loanShr ℓ_out (C_in.plug (.loanShr ℓ snap))) (by simp [SymVal.hasLoans])
    cases e with
    | borrowMut ℓ₀ v_b =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hlv; subst hlv
      rw [(habs_flat A hA_mem).2 ℓ₀ v_b (List.mem_of_getElem? he)] at hhl; cases hhl
    | loanShr ℓ₀ v_b =>
      simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hlv; subst hlv
      rw [(habs_flat A hA_mem).1 ℓ₀ v_b (List.mem_of_getElem? he)] at hhl; cases hhl
    | _ => simp [AbsProjEntry.loanVal?] at hlv

end NestedEndShrLoanTransport

/-! ## Section 6: Silent Kernel Sanity Canaries (`private example`) -/

section SharedBorrowTransportCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : BorrowsUpstreamDelta sc) :
    NestedEndShrB3aHooks GF sc where
  endShrLoanNestedTransport := borrows_endShrLoan_nested_transport sc delta

private example (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac) (bswf : BorrowsStaticWf sc) (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h : SymHole) (ℓ : LLBC.Loan) (snap : SymVal)
    (hlook : h.read? Ω = some (.loanShr ℓ snap)) (hnotInShr : h.insideLoanShr = false)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (hupd : h.write? Ω snap = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  borrows_endShrLoan_symHole_transport sc hwf_st bswf delta extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    h ℓ snap hlook hnotInShr hnoBor hnoSelf hupd hExtPin

private example (sc : CharonStateCtx T GF Eff pc krate fd) (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (aid : AbsId) (idx : Nat) (C : SymValCtx) (ℓ : LLBC.Loan) (snap : SymVal)
    (hloan : (SymLoanTarget.absHole aid idx C).read? Ω = some (.loanShr ℓ snap))
    (hnotInShr : C.insideLoanShr = false)
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : Ω.UniqueAbsAt aid)
    (hupd : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω snap = some Ω')
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1 ∧
        (r ∉ wit.extShrRetired → S'.get? r.2.1 = some r.2.2.2)) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∀ id p, p ∈ shrReqs' id → p ∈ wit.shrReqs id) →
      (∀ r ∈ wit.extShrRetired, r ∈ extRet') →
      ((∃ A₀ ∈ Ω.abs, A₀.id = aid ∧ A₀.canEnd = false ∧ C = .hole) →
        ∃ (q_tot : Qp) (pin : ShrLoanPinEntry T GF Eff pc),
          wit.S.get? (wit.L ℓ) = some pin ∧
          (pin.isScaledHi = true → q_tot = 1) ∧
          ((ℓ, wit.L ℓ, q_tot, pin) ∈ extRet' ∨ pin.isCallRetHi = true)) →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    NaPool γt (↑unsyncN) -∗
    |={⊤}=> (NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  borrows_endShrLoan_absHole_transport sc delta extPin₁ extPin₂ γt γf fr Ω Ω' env_exec wit
    aid idx C ℓ snap hloan hnotInShr hnoBor hnoSelf huniqLoan hupd hExtPin

private example (sc : CharonStateCtx T GF Eff pc krate fd)
    {ac : AstFunCtx T GF pc SemCtx.empty}
    (hwf_st : CharonFunStaticWf sc ac) (bswf : BorrowsStaticWf sc) (delta : BorrowsUpstreamDelta sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ Ω₂ Ω₃ Ω' : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (h_loan h_bor : SymHole) (ℓ : LLBC.Loan) (ty_bor ty_loan : SymTy) (v v_bor : SymVal)
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v)) (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty_bor))
    (hnotInShrLoan : h_loan.insideLoanShr = false) (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hactCompat : (ty_loan = ty_bor ∧ v_bor = v) ∨
      (∃ elemTy elemTy' elemTy₀ es, ty_bor = .slice elemTy' ∧ ty_loan = .array elemTy es.length ∧
        v = .array elemTy₀ es ∧ v_bor = .slice elemTy₀ es ∧ elemTy'.eqUpToRegions elemTy = true))
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty_bor .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂) (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v_bor) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty_loan) = some Ω')
    (hnoShr : ¬ SymStateContainsBorrowShr Ω ℓ) (hnoRes₁ : ¬ Ω₁.containsBorrowShrRes ℓ)
    (hnoFin : ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsBorrowShrRes ℓ)
    (hhostFin : SymHoleHostedLoanMut Ω' ℓ)
    (hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      L' = wit.L →
      (∀ ℓ_p, ℓ_p ≠ wit.L ℓ → S'.get? ℓ_p = wit.S.get? ℓ_p) →
      (∀ ℓ_b, (∃ B ∈ Ω'.abs, B.canEnd = false ∧ ∃ ty, .borrowShr ℓ_b ty ∈ B.entries) →
        S'.get? (wit.L ℓ_b) = wit.S.get? (wit.L ℓ_b)) →
      (∀ ℓ_now, (∃ A ∈ Ω'.abs, A.canEnd = false ∧ ∃ sn, .loanShr ℓ_now sn ∈ A.entries) →
        S'.get? (wit.L ℓ_now) = wit.S.get? (wit.L ℓ_now)) →
      (∀ r ∈ extRet', S'.get? r.2.1 = wit.S.get? r.2.1) →
      slotRes' = wit.slotRes → U' = wit.U → edges' = wit.edges → ectx' = wit.ectx →
      F_abs' = wit.F_abs → shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
      extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      (CharonStateInterp sc γt γf fr Ω' env_exec extPin₂) :=
  borrows_activateResBor_transport sc hwf_st bswf delta extPin₁ extPin₂ γt γf fr Ω Ω₁ Ω₂ Ω₃ Ω' env_exec wit
    h_loan h_bor ℓ ty_bor ty_loan v v_bor hloan hbor hnotInShrLoan hnotInBor hvalid hactCompat
    hclear₁ hclear₂ hfresh hupd₁ hupd₂ hnoShr hnoRes₁ hnoFin hhostFin hExtPin

end SharedBorrowTransportCanaries

end Aeneas.IrisWP